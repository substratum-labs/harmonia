import Harmonia.Distributed.Semantics.Bounded
import Harmonia.CS.Execution.Finite
import Harmonia.Distributed.Coordination.Fencing

namespace HarmoniaTests.Platform.FreshService
open Harmonia.CS Harmonia.Distributed Harmonia.Distributed.Ballots.Fencing
open Harmonia.Distributed.Semantics.Bounded

abbrev Key := Nat × Nat
structure Call where
  key : Key
  body : Bool
  actor : Bool
  epoch : Nat

structure Store where
  fence : Local Nat Nat
  owner : Bool
  untilTime : Nat
  log : Key → Option Bool

/-- now is sampled by the resource. rotate is a trusted environment event.
    The session/key namespace is global to this service across owners. -/
inductive Event where
  | ask (now : Nat) (c : Call)
  | down | up
  | rotate (owner : Bool) (expiry : Nat)

inductive Reply where
  | applied (key : Key)
  | replay | conflict | refused | admin
  deriving DecidableEq

def permits (s : Store) (now : Nat) (c : Call) :=
  s.fence.status = .running ∧ c.epoch = s.fence.durable ∧
  c.actor = s.owner ∧ now < s.untilTime

instance (s : Store) (n : Nat) (c : Call) : Decidable (permits s n c) := by
  unfold permits
  infer_instance

def answer (s : Store) (n : Nat) (c : Call) : Reply :=
  if permits s n c then
    match s.log c.key with
    | none => .applied c.key
    | some p => if p = c.body then .replay else .conflict
  else .refused

def record (s : Store) (c : Call) : Store :=
  {s with log := fun k => if k = c.key then some c.body else s.log k}

def step (s : Store) : Event → Reply → Store → Prop
  | .ask n c, o, t => o = answer s n c ∧
      t = if o = .applied c.key then record s c else s
  | .down, o, t => o = .admin ∧ t = {s with fence := crash s.fence}
  | .up, o, t => o = .admin ∧ t = {s with fence := recover s.fence}
  | .rotate b e, o, t => o = .admin ∧ s.fence.status = .running ∧
      t = {s with owner := b, untilTime := e, fence := applyRequest s.fence (s.fence.durable+1)}

def service : TransitionSystem Store Event Reply := ⟨fun s => ∀ k, s.log k = none,step⟩

theorem grant (s : Store) (n : Nat) (c : Call) (h : permits s n c) :
    Allows s.fence c.epoch := ⟨h.1,Nat.le_of_eq h.2.1.symm⟩

theorem fresh_iff (s : Store) (n : Nat) (c : Call) (k : Key) :
    answer s n c = .applied k ↔ permits s n c ∧ s.log c.key = none ∧ c.key = k := by
  unfold answer
  split
  · next h =>
    cases s.log c.key with
    | none => simp [h]
    | some b => by_cases e : b = c.body <;> simp [h,e]
  · next h => simp [h]

theorem total_call (s : Store) (n : Nat) (c : Call) :
    ∃ t, service.step s (.ask n c) (answer s n c) t := ⟨_,rfl,rfl⟩

def base : Store := ⟨⟨1,1,.running⟩,true,2,fun _ => none⟩
def req : Call := ⟨(0,0),true,true,1⟩
def paid := record base req
def reboot (s : Store) : Store := {s with fence := recover (crash s.fence)}

structure Attempt where
  state : Store
  now : Nat
  call : Call

def fresh (a : Attempt) :=
  permits a.state a.now a.call ∧ a.state.log a.call.key = none

def success : Spec Key Reply :=
  ⟨fun _ => True,fun k o => ∀ j, o = .applied j → j = k,fun k o => o = .applied k⟩

/-- All authorized fresh attempts are required. The model chooses neither
    the post-state nor the observation by filtering out unsuccessful calls. -/
def calls : Reading Unit Attempt Key Reply :=
  ⟨⟨fresh,fun _ a o => ∃ t, service.step a.state (.ask a.now a.call) o t⟩,
   fun a => a.call.key⟩

theorem fresh_service : Pass success calls () := by
  constructor
  · refine ⟨⟨(0,0),trivial⟩,fun k => ⟨fun _ => ?_,fun _ => trivial⟩⟩
    exact ⟨⟨base,0,{req with key := k}⟩,⟨⟨rfl,rfl,rfl,show 0 < 2 by decide⟩,rfl⟩,rfl⟩
  · intro a ha
    refine ⟨⟨_,total_call a.state a.now a.call⟩,?_⟩
    rintro o ⟨t,step⟩
    have eq : o = .applied a.call.key :=
      step.1.trans ((fresh_iff _ _ _ _).mpr ⟨ha.1,ha.2,rfl⟩)
    exact ⟨fun j h => (Reply.applied.inj (eq.symm.trans h)).symm,eq⟩
end HarmoniaTests.Platform.FreshService
