import Harmonia.CS.Guarantees
import Harmonia.Models.Cases.FloodSet.Solvability
import Harmonia.Models.Cases.Lease.Solvability
import Harmonia.Verification.FloodReplay
import Harmonia.CS.Behavior.Projection

namespace HarmoniaTests.Platform.Guarantees

open Harmonia.CS Harmonia.CS.Guarantees Harmonia.CS.Challenges Harmonia.Models

section Flood
open FloodSet FloodSet.Three Harmonia.Verification

example : (Challenges.finite boundedProblem).Solves (finiteTest boundedProblem)
    deadlineClaim.candidate :=
  (finite_solves boundedProblem _).mpr bounded_solves

example : (Challenges.finite earlyProblem).Impossible (finiteTest earlyProblem) :=
  (finite_impossible earlyProblem).mpr early_impossible

example : ¬ (Challenges.finite earlyProblem).Solves (finiteTest earlyProblem)
    earlyClaim.candidate :=
  finite_refute earlyProblem earlyClaim.candidate
    (projectedCounterexample true false 0 1 (by decide))
end Flood

section LeaseCases
open Lease

example : (Challenges.finite (problem .cached)).Impossible (finiteTest (problem .cached)) :=
  (finite_impossible _).mpr cached_impossible

example : (Challenges.finite (problem .strict)).Realizable (finiteTest (problem .strict)) :=
  (finite_realizable _).mpr strict_realizable

example : (Challenges.finite (problem .strict)).Solves (finiteTest (problem .strict))
    (writeClaim .strict).candidate :=
  (finite_solves _ _).mpr strict_solves
end LeaseCases

section Liveness

-- A path at one input cannot discharge the obligation at the other.
example (system : Unit → Bool → TransitionSystem Unit Unit Unit) :
    ¬ (execution (fun _ => True) system (fun _ _ => True)).Solves
      (fairTest (fun i _ => i = true) (fun _ _ => True)
        (fun _ _ _ => False) (fun _ _ _ => True)) () := by
  intro win
  obtain ⟨_, _, h⟩ := (win false trivial).1
  contradiction

-- Even with an inhabited fair domain, an unanswered trigger rules out a solution.
example (system : Unit → Unit → TransitionSystem Unit Unit Unit)
    (p : Execution.Path Unit Unit Unit) (maximal : p.Maximal (system () ())) :
    ¬ (execution (fun _ => True) system (fun _ _ => True)).Solves
      (fairTest (fun _ _ => True) (fun _ _ => True)
        (fun _ _ _ => True) (fun _ _ _ => False)) () := by
  intro win
  have progress := ((fair_solves ..).mp win () trivial).2.2
  obtain ⟨_, _, impossible⟩ := progress p maximal trivial trivial 0 trivial
  exact impossible

end Liveness

section Tapes
open Probability

private def law := uniform [fun _ => false] (by simp)
private def sample (_ : Unit) : System Unit Bool := fun _ t => t 0

-- The exceptional tape is ignored for progress, but still counts for safety.
example : (randomized sample).Solves (randomTest law (fun _ => True) (· = false)) () ∧
    ¬ (randomized sample).Solves (randomTest law (· = false) (fun _ => True)) () := by
  constructor
  · apply (random_solves ..).mpr
    refine ⟨fun _ _ => trivial, fun _ => ?_⟩
    exact ⟨fun t => t 0 = true, by simp [law, uniform], fun t h => by
      change t 0 = false
      cases e : t 0
      · rfl
      · exact False.elim (h e)⟩
  · intro win
    have bad := ((random_solves ..).mp win).1 (fun _ => ()) (fun _ => true)
    contradiction
end Tapes

namespace Budget

-- The first visible step chooses a finite budget. Each later step spends one.
def T : TransitionSystem (Option Nat) Unit Unit where
  init s := s = none
  step s _ _ t := match s with
    | none => ∃ n, t = some n
    | some 0 => False
    | some (n + 1) => t = some n

theorem branch (n : Nat) :
    ∃ xs, Execution T (some n) xs (some 0) ∧
      projectedObservations some xs = List.replicate n () := by
  induction n with
  | zero => exact ⟨[], .nil, rfl⟩
  | succ n ih =>
    obtain ⟨xs, run, vis⟩ := ih
    exact ⟨((), ()) :: xs, .cons rfl run,
      (congrArg (List.cons ()) vis).trans (List.replicate_succ ..).symm⟩

theorem all_lengths (n : Nat) : VisibleTrace T some (List.replicate n ()) := by
  cases n with
  | zero => exact ⟨none, [], none, rfl, .nil, rfl⟩
  | succ n =>
    obtain ⟨xs, run, vis⟩ := branch n
    exact ⟨none, ((), ()) :: xs, some 0, rfl, .cons ⟨n, rfl⟩ run,
      (congrArg (List.cons ()) vis).trans (List.replicate_succ ..).symm⟩

/-- Each finite observation is possible, but the witnesses need not be coherent. -/
theorem prefixes_without_path :
    (∀ n, VisibleTrace T some (List.replicate n ())) ∧
    ¬ ∃ p : Harmonia.CS.Execution.Path (Option Nat) Unit Unit, p.Valid T ∧ p.Infinite := by
  refine ⟨all_lengths, ?_⟩
  rintro ⟨p, valid, infinite⟩
  have step (i : Nat) : T.step (p.st i) () () (p.st (i + 1)) := by
    obtain ⟨⟨a, o, t⟩, event⟩ := infinite i
    rw [Harmonia.CS.Execution.Path.st, event]
    exact valid.2 i (Nat.zero_le _) a o t event
  have stuck (n i : Nat) (atN : p.st i = some n) : False := by
    induction n generalizing i with
    | zero =>
      have next := step i
      rw [atN] at next
      exact next
    | succ n ih =>
      have next := step i
      rw [atN] at next
      exact ih (i + 1) next
  have first := step 0
  rw [show p.st 0 = none from valid.1] at first
  obtain ⟨n, hn⟩ := first
  exact stuck n 1 hn

end Budget
end HarmoniaTests.Platform.Guarantees
