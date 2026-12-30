import Harmonia.CS.Concurrency
import Harmonia.Distributed.Theory.CausalCuts
import Harmonia.Distributed.Theory.Reordering
import Harmonia.Theorems.FLP

namespace HarmoniaTests.OrderLaws
open Harmonia.CS Harmonia.CS

example (t : Harmonia.Causal.Trace) (C : Harmonia.Causal.Event → Prop) [DecidablePred C] :
    Harmonia.Causal.Cut t C ↔ ∃ r k, Harmonia.Causal.Linearization t r ∧
      Harmonia.Causal.Initial t C r k := Harmonia.Causal.cut_iff_initial t C

section FLP
open Harmonia.FLP

def proto : Protocol Bool Unit Unit where
  update _ _ _ := ()
  decide _ _ _ := none
  send a _ _ b _ := if a = false ∧ b = true then 1 else 0

def mailbox (n : Nat) : Config Bool Unit Unit :=
  ⟨fun _ => (), fun b _ => if b then n else 0, fun _ => none⟩

def produce : Event Bool Unit := ⟨false, none⟩
def consume : Event Bool Unit := ⟨true, some ()⟩

theorem first_enables_second :
    produce.target ≠ consume.target ∧
    Enabled (mailbox 0) produce ∧
    Enabled (advance proto (mailbox 0) produce) consume ∧
    step proto (mailbox 0) consume = none := by decide

theorem coenabled_square :
    Enabled (mailbox 1) produce ∧ Enabled (mailbox 1) consume ∧
    Enabled (advance proto (mailbox 1) produce) consume ∧
    Enabled (advance proto (mailbox 1) consume) produce ∧
    advance proto (advance proto (mailbox 1) produce) consume =
      advance proto (advance proto (mailbox 1) consume) produce :=
  ⟨by decide, by decide, by decide, by decide,
    flp_lemma1_diamond proto _ _ _ (by decide)⟩

def machine : TransitionSystem (Config Bool Unit Unit) (Event Bool Unit) Unit where
  init _ := True
  step s a _ t := step proto s a = some t

theorem consume_disabled : ¬ Move.Enabled machine (mailbox 0) (consume, ()) := by
  rintro ⟨t, h⟩
  change step proto (mailbox 0) consume = some t at h
  rw [first_enables_second.2.2.2] at h
  contradiction

example (x y) : ¬ CommutingSquare machine Eq (mailbox 0) (produce, ()) (consume, ()) x y :=
  fun sq => consume_disabled sq.enabled.2

example : ∃ t, CommutingSquare machine Eq (mailbox 1) (produce, ()) (consume, ()) t t := by
  obtain ⟨a, b, c, d, eq⟩ := coenabled_square
  refine ⟨advance proto (advance proto (mailbox 1) produce) consume,
    ⟨?_, ?_, ?_, ?_, ?_, ?_, rfl⟩⟩
  · exact advance proto (mailbox 1) produce
  · exact advance proto (mailbox 1) consume
  · simp [machine, step, a]
  · simp [machine, step, b]
  · simp [machine, step, c]
  · simp [machine, step, d, eq]
end FLP

open Harmonia.Distributed
namespace AsyncSends
def cfg : Config Bool := ⟨[false, true], by decide⟩
abbrev Peer := Member cfg
def left : Peer := ⟨false, by decide⟩
def right : Peer := ⟨true, by decide⟩
def out : Outgoing Peer Unit Unit := ⟨right, (), ()⟩
def msg (i : Nat) (m : Peer) : Transmission Peer Unit Unit := ⟨i, ⟨m, right, (), ()⟩⟩
def send (m : Peer) : Label Peer Unit Unit Unit Unit := .process m (.local ()) [out]
def protocol : Protocol Peer Unit Unit Unit Unit Unit Unit where
  initial _ _ _ := True
  react _ _ _ _ _ _ os := os = [out]
  crashReset _ _ := ()
  recover _ := ()
def live : Local Unit Unit := ⟨(), (), .running⟩
def st (xs : List (Transmission Peer Unit Unit)) (n : Nat) : State Peer Unit Unit Unit Unit :=
  ⟨fun _ => live, xs, n⟩
def AB := st [msg 0 left, msg 1 right] 2
def BA := st [msg 0 right, msg 1 left] 2

theorem emits (xs : List (Transmission Peer Unit Unit)) (n : Nat) (m : Peer) :
    Step cfg protocol .omission (st xs n) (send m) (st (xs ++ [msg n m]) (n+1)) := by
  have h : setNode (st xs n).nodes m live = (st xs n).nodes := by
    funext i
    simp [setNode, st]
  have hs : Step cfg protocol .omission (st xs n) (send m)
      ⟨setNode (st xs n).nodes m live, xs ++ [msg n m], n+1⟩ :=
    Step.process (d:=()) (v:=()) (outs:=[out]) rfl rfl (List.Perm.refl _)
  rw [h] at hs
  exact hs

def flip01 (k : Nat) : Nat := match k with
  | 0 => 1
  | 1 => 0
  | n+2 => n+2

theorem flip01_involutive (k : Nat) : flip01 (flip01 k) = k := by
  cases k with
  | zero => rfl
  | succ n => cases n <;> rfl

theorem sends_square :
    (system cfg protocol .omission).init (st [] 0) ∧
    Step cfg protocol .omission (st [] 0) (send left) (st [msg 0 left] 1) ∧
    Step cfg protocol .omission (st [msg 0 left] 1) (send right) AB ∧
    Step cfg protocol .omission (st [] 0) (send right) (st [msg 0 right] 1) ∧
    Step cfg protocol .omission (st [msg 0 right] 1) (send left) BA ∧
    ¬ PoolEq AB BA ∧ PoolEq (renameState flip01 AB) BA ∧ FixFrom flip01 AB.next := by
  refine ⟨⟨rfl, rfl, fun _ => ⟨rfl, True.intro⟩⟩, emits _ _ _, emits _ _ _,
    emits _ _ _, emits _ _ _, ?_, ⟨rfl, rfl, List.Perm.swap _ _ _⟩, ?_⟩
  · intro eq
    have mem : msg 0 left ∈ BA.pending := eq.2.2.mem_iff.mp (List.Mem.head _)
    exact (by decide : msg 0 left ∉ BA.pending) mem
  · intro k h
    change 2 ≤ k at h
    cases k with
    | zero => contradiction
    | succ n => cases n with
      | zero => omega
      | succ => rfl

abbrev network := system cfg protocol .omission

theorem sendSwap : CommutingSquare network (RenamedPool flip01) (st [] 0)
    (send left, send left) (send right, send right) AB BA := by
  obtain ⟨_, a, b, c, d, _, eq, fix⟩ := sends_square
  exact ⟨_, _, ⟨a, rfl⟩, ⟨c, rfl⟩, ⟨b, rfl⟩, ⟨d, rfl⟩, fix, eq⟩

example : PoolIso AB BA ∧ PoolIso BA AB := by
  obtain ⟨_, _, _, _, _, _, eq, fix⟩ := sends_square
  have iso : PoolIso AB BA :=
    ⟨flip01, flip01, flip01_involutive, flip01_involutive, fix, eq⟩
  exact ⟨iso, poolIso_equivalence.symm iso⟩

def lost (n : Nat) : Label Peer Unit Unit Unit Unit := .drop (msg n left)

example : ∃ v, Execution network (st [] 0)
    [(send right, send right), (send left, send left), (lost 1, lost 1)] v ∧
    RenamedPool flip01 (st [msg 1 right] 2) v := by
  have tail : Execution network AB [(lost 0, lost 0)] (st [msg 1 right] 2) :=
    .cons ⟨.drop rfl (List.Perm.refl _), rfl⟩ .nil
  exact sendSwap.swapSuffix (renameMoves flip01) transportStep tail

end AsyncSends

inductive Event where | a | b | c deriving DecidableEq
open Event

/-- If either a or b enables c, no precedence relation describes exactly the legal orders. -/
example (r : Event → Event → Prop)
    (h : ∀ x y z, x ≠ y → x ≠ z → y ≠ z → (ExtendsOrder r x y z ↔ x ≠ c)) : False := by
  have forced := noSingleOrder r ((h a b c (by decide) (by decide) (by decide)).mpr (by decide))
    ((h a c b (by decide) (by decide) (by decide)).mpr (by decide))
    ((h b a c (by decide) (by decide) (by decide)).mpr (by decide))
    ((h b c a (by decide) (by decide) (by decide)).mpr (by decide))
  exact (h c a b (by decide) (by decide) (by decide)).mp forced.1 rfl

end HarmoniaTests.OrderLaws
