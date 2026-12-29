import Harmonia.Models.Cases.FloodSet.Solvability

namespace HarmoniaTests.Platform.FloodSolvability

open Harmonia.Models Harmonia.Models.FloodSet Harmonia.Models.FloodSet.Three

theorem early_contract : earlyProblem.task.claim earlyClaim.candidate = earlyClaim := rfl
theorem deadline_contract : deadlineProblem.task.claim deadlineClaim.candidate = deadlineClaim := rfl
theorem early_failure : earlyProblem.Impossible := early_impossible
theorem deadline_solution : deadlineProblem.Realizable := deadline_realizable

theorem early_schedules (x y : Bool) :
    (earlyProblem.task.claim earlyClaim.candidate).Admits () ()
      (.cons start (first x y) () (.nil (after x y))) := early_witness x y

theorem same_assumption : boundedProblem.task.assumption = deadlineClaim.assumption := rfl
theorem allowed_pair : boundedProblem.InScope := bounded_in_scope
theorem bounded_solution : boundedProblem.Realizable := bounded_realizable
theorem bounded_live : (boundedProblem.task.claim deadlineClaim.candidate).Nonvacuous :=
  bounded_solves.nonvacuous bounded_in_scope

-- Every pair of delivery bits has its own legal, on-time history.
theorem all_schedules (x y : Bool) : ∃ h,
    (boundedProblem.task.claim deadlineClaim.candidate).Admits () () h ∧
    h.labels = [(first x y, ()), (later, ())] ∧
    boundedProblem.task.obs () () h = (2, verdict 2 x y) ∧
    deadlineDecision.Accepts 2 (verdict 2 x y) :=
  bounded_coverage x y

theorem exact_answers (x y : Bool) :
    verdict 2 x y 0 = some (if x || y then 0 else 1) ∧
    verdict 2 x y 1 = some (if x || y then 0 else 1) ∧ verdict 2 x y 2 = none :=
  deadline_answers x y

-- A stopped voter supplied the only zero input. It need not decide.
theorem stopped_input : verdict 2 true false 2 = none ∧ verdict 2 true false 0 = some 0 ∧
    deadlineDecision.InputOrigin (verdict 2 true false) :=
  ⟨by decide, by decide, (bounded_verdict true false).1⟩

-- Requiring the stopped voter would invalidate even the all-delivered schedule.
theorem completion_requires_answers : ¬ { deadlineDecision with required := fun _ => True }.BoundedCompletion
    2 (verdict 2 true true) := by
  intro complete
  obtain ⟨_, h⟩ := complete.2.2 2 trivial
  cases h

theorem prefix_excluded : ¬ (boundedProblem.task.claim deadlineClaim.candidate).Admits () ()
    (.cons start (first false true) () (.nil (after false true))) := by
  rintro ⟨_, _, x, y, shape⟩
  simp [History.labels] at shape

end HarmoniaTests.Platform.FloodSolvability
