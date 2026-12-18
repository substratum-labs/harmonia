import Harmonia.Core.WeakSimulation

/-!
# Finite FIFO safety

One sender durably accepts packets with consecutive, unbounded sequence
numbers. A receiver commits an expected staged packet and its durable record
in one step. Crashes preserve both histories but discard the receiver's stage.
The network can lose, reorder and duplicate packets without forging them.

Only acceptance and durable delivery are visible. Retries are unrestricted
for accepted packets while the sender runs, so no acknowledgement protocol,
eventual delivery, or exactly-once external side effect is assumed or proved.
-/

namespace Harmonia.Distributed.FIFO
open Harmonia.Foundation

variable {α : Type}

inductive Event (α : Type) where
  | accept (item : α)
  | deliver (item : α)

inductive QueueStep : List α → Event α → List α → Prop where
  | accept : QueueStep q (.accept x) (q ++ [x])
  | deliver : QueueStep (x :: q) (.deliver x) q

def ideal : TransitionSystem (List α) Unit (Event α) :=
  ⟨(· = []), fun q _ => QueueStep q⟩

structure Packet (α : Type) where
  seq : Nat
  payload : α
  deriving DecidableEq

structure State (α : Type) where
  accepted : List (Packet α)
  delivered : List (Packet α)
  pending : List (Packet α)
  stage : List (Packet α)
  txUp : Bool
  rxUp : Bool

def initial : State α := ⟨[], [], [], [], true, true⟩

inductive Step (s : State α) : Option (Event (Packet α)) → State α → Prop where
  | accept (x : α) (up : s.txUp = true) :
      Step s (some (.accept ⟨s.accepted.length, x⟩))
        { s with accepted := s.accepted ++ [⟨s.accepted.length, x⟩],
                 pending := s.pending ++ [⟨s.accepted.length, x⟩] }
  | retry (p) (up : s.txUp = true) (sent : p ∈ s.accepted) :
      Step s none { s with pending := s.pending ++ [p] }
  | duplicate (p) (present : p ∈ s.pending) :
      Step s none { s with pending := s.pending ++ [p] }
  | drop (l r p) (atNet : s.pending = l ++ p :: r) :
      Step s none { s with pending := l ++ r }
  | receive (l r p) (up : s.rxUp = true) (atNet : s.pending = l ++ p :: r) :
      Step s none { s with pending := l ++ r, stage := s.stage ++ [p] }
  | commit (l r p) (up : s.rxUp = true) (staged : s.stage = l ++ p :: r)
      (next : p.seq = s.delivered.length) :
      Step s (some (.deliver p)) { s with stage := l ++ r, delivered := s.delivered ++ [p] }
  | discard (l r p) (up : s.rxUp = true) (staged : s.stage = l ++ p :: r)
      (old : p.seq < s.delivered.length) :
      Step s none { s with stage := l ++ r }
  | txCrash (up : s.txUp = true) : Step s none { s with txUp := false }
  | txRecover (down : s.txUp = false) : Step s none { s with txUp := true }
  | rxCrash (up : s.rxUp = true) : Step s none { s with rxUp := false, stage := [] }
  | rxRecover (down : s.rxUp = false) : Step s none { s with rxUp := true }

def concrete : TransitionSystem (State α) Unit (Option (Event (Packet α))) :=
  ⟨(· = initial), fun s _ => Step s⟩

def Indexed (log xs : List (Packet α)) : Prop :=
  ∀ p ∈ xs, log[p.seq]? = some p

namespace Indexed
variable {log xs l r : List (Packet α)} {p : Packet α}

theorem snoc (h : Indexed log xs) (hp : log[p.seq]? = some p) :
    Indexed log (xs ++ [p]) := by
  intro a ha
  rcases List.mem_append.mp ha with ha | ha
  · exact h a ha
  · exact List.mem_singleton.mp ha ▸ hp

theorem extend (h : Indexed log xs) (a : Packet α) : Indexed (log ++ [a]) xs := by
  intro b hb
  have e := h b hb
  obtain ⟨bound, _⟩ := List.getElem?_eq_some_iff.mp e
  rw [List.getElem?_append_left bound, e]

theorem remove (h : Indexed log xs) (e : xs = l ++ p :: r) :
    log[p.seq]? = some p ∧ Indexed log (l ++ r) := by
  subst xs
  refine ⟨h p (List.mem_append.mpr (.inr (.head _))), ?_⟩
  intro a ha
  apply h
  apply List.mem_append.mpr
  exact (List.mem_append.mp ha).imp_right (List.Mem.tail p)

end Indexed

structure Related (s : State α) (q : List (Packet α)) : Prop where
  balance : s.delivered ++ q = s.accepted
  sent : Indexed s.accepted s.accepted
  network : Indexed s.accepted s.pending
  staged : Indexed s.accepted s.stage

theorem Related.head {s : State α} {q : List (Packet α)} {p : Packet α}
    (h : Related s q) (hp : s.accepted[p.seq]? = some p) (next : p.seq = s.delivered.length) :
    ∃ tail, q = p :: tail := by
  rw [← h.balance, next, List.getElem?_append_right (Nat.le_refl _), Nat.sub_self] at hp
  cases q with
  | nil => cases hp
  | cons a tail =>
    have he : a = p := Option.some.inj hp
    exact ⟨tail, he ▸ rfl⟩

theorem simulation : WeakForwardSimulation (concrete (α := α)) ideal Related id some where
  initial := by
    intro s hs
    change s = initial at hs
    subst s
    have empty : Indexed (α := α) [] [] := by intro p hp; cases hp
    exact ⟨[], rfl, rfl, empty, empty, empty⟩
  matchStep := by
    intro s a o t q h step
    change Step s o t at step
    cases step with
    | accept x _ =>
      let p : Packet α := ⟨s.accepted.length, x⟩
      have fresh : (s.accepted ++ [p])[p.seq]? = some p := List.getElem?_concat_length
      refine ⟨q ++ [p], [((), .accept p)], .cons QueueStep.accept .nil,
        ⟨?_, (h.sent.extend p).snoc fresh, (h.network.extend p).snoc fresh,
          h.staged.extend p⟩, rfl⟩
      exact (List.append_assoc _ _ [p]).symm.trans (congrArg (· ++ [p]) h.balance)
    | commit l r p _ e next =>
      obtain ⟨hp, rest⟩ := h.staged.remove e
      obtain ⟨tail, rfl⟩ := h.head hp next
      exact ⟨tail, [((), .deliver p)], .cons QueueStep.deliver .nil,
        ⟨(List.append_assoc _ [p] tail).trans h.balance, h.sent, h.network, rest⟩, rfl⟩
    | retry p _ hp =>
      exact ⟨q, [], .nil, ⟨h.balance, h.sent, h.network.snoc (h.sent p hp), h.staged⟩, rfl⟩
    | duplicate p hp =>
      exact ⟨q, [], .nil, ⟨h.balance, h.sent, h.network.snoc (h.network p hp), h.staged⟩, rfl⟩
    | drop _ _ _ e =>
      exact ⟨q, [], .nil, ⟨h.balance, h.sent, (h.network.remove e).2, h.staged⟩, rfl⟩
    | receive _ _ _ _ e =>
      obtain ⟨hp, rest⟩ := h.network.remove e
      exact ⟨q, [], .nil, ⟨h.balance, h.sent, rest, h.staged.snoc hp⟩, rfl⟩
    | discard _ _ _ _ e _ =>
      exact ⟨q, [], .nil, ⟨h.balance, h.sent, h.network, (h.staged.remove e).2⟩, rfl⟩
    | rxCrash _ =>
      exact ⟨q, [], .nil, ⟨h.balance, h.sent, h.network, by intro p hp; cases hp⟩, rfl⟩
    | txCrash _ | txRecover _ | rxRecover _ =>
      exact ⟨q, [], .nil, ⟨h.balance, h.sent, h.network, h.staged⟩, rfl⟩

theorem trace_inclusion {w : List (Event (Packet α))} (h : VisibleTrace concrete id w) :
    VisibleTrace ideal some w := simulation.visibleTrace_inclusion h

theorem delivered_prefix {s : State α} (h : Reachable concrete s) :
    s.delivered <+: s.accepted := by
  obtain ⟨q, _, hr⟩ := simulation.liftReachable h
  exact ⟨q, hr.balance⟩

structure Serial (α : Type) where
  up : List α
  down : List α

inductive SerialStep : Serial α → Option (Event α) → Serial α → Prop where
  | accept : SerialStep ⟨u, d⟩ (some (.accept x)) ⟨u ++ [x], d⟩
  | pass : SerialStep ⟨x :: u, d⟩ none ⟨u, d ++ [x]⟩
  | deliver : SerialStep ⟨u, x :: d⟩ (some (.deliver x)) ⟨u, d⟩

def serialSystem : TransitionSystem (Serial α) Unit (Option (Event α)) :=
  ⟨(· = ⟨[], []⟩), fun s _ => SerialStep s⟩

def SerialRelated (s : Serial α) (q : List α) : Prop := s.down ++ s.up = q

theorem serialSimulation :
    WeakForwardSimulation (serialSystem (α := α)) ideal SerialRelated id some where
  initial := by
    intro s hs
    change s = ⟨[], []⟩ at hs
    subst s
    exact ⟨[], rfl, rfl⟩
  matchStep := by
    intro s a o t q h step
    unfold SerialRelated at h
    subst q
    change SerialStep s o t at step
    cases step with
    | @accept u d x =>
      exact ⟨(d ++ u) ++ [x], [((), .accept x)], .cons QueueStep.accept .nil,
        (List.append_assoc d u [x]).symm, rfl⟩
    | @pass x u d =>
      exact ⟨d ++ x :: u, [], .nil, List.append_assoc d [x] u, rfl⟩
    | @deliver u x d =>
      exact ⟨d ++ u, [((), .deliver x)], .cons QueueStep.deliver .nil, rfl, rfl⟩

theorem serial_trace_inclusion {w : List (Event α)} (h : VisibleTrace serialSystem id w) :
    VisibleTrace ideal some w := serialSimulation.visibleTrace_inclusion h

end Harmonia.Distributed.FIFO
