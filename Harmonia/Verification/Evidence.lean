import Harmonia.Verification.Replay
import Harmonia.Models.Cases

/-!
`leaseReplay` specializes the generic replay interface to the request-response service.
`earlyRoute` reconstructs a fixed one-round schedule without state equality.
-/

namespace Harmonia.Verification
open Foundation Models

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
