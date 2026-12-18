import Harmonia.Verification.Safety
import Harmonia.Models.Cases

/-!
Use `route` and `replay` for decoded steps. `replay_spec` separates legality
from the two path predicates. `replayCounterexample` checks scope separately.
`leaseReplay` specializes this interface to the request-response service.
`earlyRoute` reconstructs a fixed one-round schedule without state equality.
-/

namespace Harmonia.Verification

open Foundation Models

variable {S A O : Type}

/-- Decode a raw route without dropping the source of any step. -/
def route (s : S) : List (A × O × S) → History S A O
  | [] => .nil s
  | (a, o, t) :: xs => .cons s a o (route t xs)

/-- A clear path says nothing about other executions. Unknown is reserved
for callers unable to run a check. State failures take priority on ties. -/
inductive Verdict where
  | invalid | stateViolation | edgeViolation | clear | unknown
  deriving DecidableEq, Repr

/-- Only the last two constructors carry proofs about the scoped claim. -/
inductive Evidence {I E D : Type} {M : Model I E D S A O} (C : Claim M) where
  | unknown
  | limited (bound : Nat)
  | verified (proof : C.Holds)
  | refuted (proof : C.Counterexample)

private def allSteps (Q : S → A → O → S → Prop) [∀ s a o t, Decidable (Q s a o t)] :
    (h : History S A O) → Decidable (h.Every Q)
  | .nil _ => isTrue trivial
  | .cons s a o h =>
    letI := allSteps Q h
    inferInstanceAs (Decidable (Q s a o h.first ∧ h.Every Q))

variable (T : TransitionSystem S A O) (P : S → Prop) (Q : S → A → O → S → Prop)
  [∀ s, Decidable (T.init s)] [∀ s a o t, Decidable (T.step s a o t)]
  [∀ s, Decidable (P s)] [∀ s a o t, Decidable (Q s a o t)]

private def scan : History S A O → Bool × Bool
  | .nil s => (decide (P s), true)
  | .cons s a o h =>
    let rest := scan h
    (decide (P s) && rest.1, decide (Q s a o h.first) && rest.2)

private theorem scan_spec (h : History S A O) :
    ((scan P Q h).1 = true ↔ h.Always P) ∧ ((scan P Q h).2 = true ↔ h.Every Q) := by
  induction h with
  | nil => simp [scan, History.Always, History.first, History.Every]
  | cons s a o h ih =>
    simp only [scan, Bool.and_eq_true, decide_eq_true_eq, ih.1, ih.2, History.Always,
      History.Every]
    exact ⟨Iff.rfl, trivial⟩

/-- Validate the entire route before scanning both predicates on the path. -/
def replay (h : History S A O) : Verdict :=
  letI := allSteps T.step h
  if T.init h.first ∧ h.Every T.step then
    let checks := scan P Q h
    if checks.1 then
      if checks.2 then .clear else .edgeViolation
    else .stateViolation
  else .invalid

/-- Exact interpretation of each executable result. -/
def Result (h : History S A O) : Verdict → Prop
  | .invalid => ¬ h.Valid T
  | .stateViolation => h.Valid T ∧ ¬ h.Always P
  | .edgeViolation => h.Valid T ∧ h.Always P ∧ ¬ h.Every Q
  | .clear => h.Valid T ∧ h.Always P ∧ h.Every Q
  | .unknown => False

/-- The checker cannot report a violation on an invalid suffix. -/
theorem replay_spec (h : History S A O) : Result T P Q h (replay T P Q h) := by
  have checks := scan_spec P Q h
  unfold replay
  split
  · rename_i valid
    dsimp only
    split
    · rename_i states
      split
      · exact ⟨valid, checks.1.mp states, checks.2.mp (by assumption)⟩
      · exact ⟨valid, checks.1.mp states, mt checks.2.mpr (by assumption)⟩
    · exact ⟨valid, mt checks.1.mpr (by assumption)⟩
  · assumption

omit [∀ s, Decidable (T.init s)] [∀ s a o t, Decidable (T.step s a o t)] in
private theorem badStep (h : History S A O) (r : Reachable T h.first)
    (steps : h.Every T.step) (bad : ¬ h.Every Q) :
    ∃ s a o t, Reachable T s ∧ T.step s a o t ∧ ¬ Q s a o t := by
  induction h with
  | nil => exact False.elim (bad trivial)
  | cons s a o h ih =>
    by_cases good : Q s a o h.first
    · exact ih (.step r steps.1) steps.2 (fun rest => bad ⟨good, rest⟩)
    · exact ⟨s, a, o, h.first, r, steps.1, good⟩

/-- Extract a reachable offending state, including a possible bad start. -/
theorem badState (h : History S A O) (hit : replay T P Q h = .stateViolation) :
    ∃ s, Reachable T s ∧ ¬ P s := by
  have spec := replay_spec T P Q h
  rw [hit] at spec
  obtain ⟨⟨i, steps⟩, bad⟩ := spec
  by_cases good : P h.first
  · obtain ⟨_, _, _, t, r, st, fail⟩ :=
      badStep T (fun _ _ _ t => P t) h (.init i) steps (fun rest => bad ⟨good, rest⟩)
    exact ⟨t, .step r st, fail⟩
  · exact ⟨_, .init i, good⟩

/-- The witness retains the request, reply and both states. -/
theorem badEdge (h : History S A O) (hit : replay T P Q h = .edgeViolation) :
    ∃ s a o t, Reachable T s ∧ T.step s a o t ∧ ¬ Q s a o t := by
  have spec := replay_spec T P Q h
  rw [hit] at spec
  exact badStep T Q h (.init spec.1.1) spec.1.2 spec.2.2

/-- Reuse a checked history only at an allowed instance satisfying the
original assumption. The goal must imply the property that failed. -/
theorem counterexample {I E D : Type} {M : Model I E D S A O} (C : Claim M)
    (i : I) (e : E) (h : History S A O) (allowed : M.allowed i e)
    (hyp : C.assumption i e h) (valid : h.Valid (M.build i e C.candidate.algorithm))
    {R : Prop} (requires : C.goal i e h → R) (bad : ¬ R) : C.Counterexample :=
  ⟨i, e, h, ⟨allowed, valid, hyp⟩, fun ok => bad (requires ok)⟩

/-- A path failure refutes a claim only when its goal requires both checks.
Use a constantly true predicate for a dimension outside the goal. -/
theorem replayCounterexample {I E D : Type} {M : Model I E D S A O} (C : Claim M)
    (i : I) (e : E) (h : History S A O) (system : T = M.build i e C.candidate.algorithm)
    (allowed : M.allowed i e) (hyp : C.assumption i e h)
    (requires : C.goal i e h → h.Always P ∧ h.Every Q)
    (hit : replay T P Q h = .stateViolation ∨ replay T P Q h = .edgeViolation) :
    C.Counterexample := by
  have spec := replay_spec T P Q h
  rcases hit with hit | hit <;> rw [hit] at spec
  · exact counterexample C i e h allowed hyp (system ▸ spec.1) requires (fun ok => spec.2 ok.1)
  · exact counterexample C i e h allowed hyp (system ▸ spec.1) requires (fun ok => spec.2.2 ok.2)

section
open FloodSet FloodSet.Three

/-- Reconstruct the single crash round from its two free delivery bits.
This checks the early decision scope only. The second round has a different goal. -/
def earlyRoute (x y : Bool) : History (State 3 Nat) (Action 3) Unit :=
  route start [(first x y, (), after x y)]

/-- Both surviving nodes decide. Unequal delivery bits give distinct values. -/
theorem earlyCounterexample (x y : Bool) (hit : disagree (x, y) = true) :
    earlyClaim.Counterexample := by
  refine counterexample earlyClaim () () (earlyRoute x y) trivial ⟨x, y, rfl⟩
    ⟨rfl, first_legal x y, trivial⟩ (R := Agree (after x y)) id ?_
  intro agree
  cases x <;> cases y
  · contradiction
  · exact Nat.zero_ne_one (agree 1 0 0 1 (by decide) (by decide))
  · exact Nat.zero_ne_one (agree 0 1 0 1 (by decide) (by decide))
  · contradiction

end

section
open Lease

private def stateEq : DecidableEq State := by
  intro s t
  cases s; cases t
  exact decidable_of_iff _ (iff_of_eq (State.mk.injEq ..)).symm

private def legal (p : Policy) (s : State) (a : Call) (o : Reply) (t : State) :
    Decidable ((service p).step s a o t) := by
  letI := stateEq
  cases a with
  | environment => exact inferInstanceAs (Decidable
      (s.current = .first ∧ o = .transferred ∧ t = {s with current := .second}))
  | worker q =>
    cases q with
    | read => exact inferInstanceAs (Decidable
        (True ∧ o = .observed s.current ∧ t = {s with cached := some s.current}))
    | commit g =>
      change Decidable (s.cached = some g ∧ (if check p g s.current then
        o = .accepted ∧ t = {s with cached := none, written := true}
        else o = .refused ∧ t = s))
      infer_instance

private def currentDecision (s : State) (a : Call) (o : Reply) (t : State) :
    Decidable (Current s a o t) :=
  decidable_of_iff
    ((a = .worker (.commit .first) → o = .accepted → Grant.first = s.current) ∧
     (a = .worker (.commit .second) → o = .accepted → Grant.second = s.current))
    ⟨fun h g => by cases g; exact h.1; exact h.2, fun h => ⟨h _, h _⟩⟩

private def initial (p : Policy) (s : State) : Decidable ((service p).init s) :=
  stateEq s start

/-- Replay the composed service's actual policy, including worker permission. -/
def leaseReplay (p : Policy) (h : History State Call Reply) : Verdict :=
  @replay State Call Reply (service p) (fun _ => True) Current
    (initial p) (legal p) (fun _ => isTrue trivial) currentDecision h

/-- Interpret a service replay against the exact composed relation. -/
theorem leaseReplay_spec (p : Policy) (h : History State Call Reply) :
    Result (service p) (fun _ => True) Current h (leaseReplay p h) :=
  @replay_spec State Call Reply (service p) (fun _ => True) Current
    (initial p) (legal p) (fun _ => isTrue trivial) currentDecision h

/-- A checked stale grant refutes write safety independently of useful service. -/
theorem leaseCounterexample (p : Policy) (h : History State Call Reply)
    (hit : leaseReplay p h = .edgeViolation) : (writeClaim p).Counterexample := by
  have spec := leaseReplay_spec p h
  rw [hit] at spec
  exact counterexample (writeClaim p) () p h rfl trivial spec.1 id spec.2.2

end
end Harmonia.Verification
