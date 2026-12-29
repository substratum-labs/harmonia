import Harmonia.CS.Solvability
import Harmonia.Distributed.Models.Decision
import Harmonia.Models.Cases.FloodSet

namespace Harmonia.Models.FloodSet.Three

open CS Distributed.Core

private def answers (_ _ : Unit) (h : History (State 3 Nat) (Action 3) Unit) :=
  decision (singleton 0) h.last

private def agreementProblem (scope : Predicate Unit Unit (State 3 Nat) (Action 3) Unit) :
    FiniteProblem (built (model false 1)) (Fin 3 → Option Nat) where
  task := ⟨scope, answers, fun _ _ => DecisionTask.Agreement⟩

/-- The fixed three-node system has no algorithm parameter beyond Unit. -/
def earlyProblem := agreementProblem earlyClaim.assumption

def deadlineProblem := agreementProblem deadlineClaim.assumption

theorem early_impossible : earlyProblem.Impossible := by
  apply earlyProblem.impossible_of_counterexample
  intro a _
  exact earlyBad

theorem deadline_solves : deadlineProblem.Solves deadlineClaim.candidate := by
  apply (deadlineProblem.solves_iff _).mpr
  exact ⟨deadline_safe, fun _ _ _ _ => ⟨_, deadline_witness true false, trivial⟩⟩

theorem deadline_realizable : deadlineProblem.Realizable :=
  ⟨deadlineClaim.candidate, deadline_solves⟩

/-- All three nodes supply inputs. Only the two survivors must answer by round two. -/
def deadlineDecision : DecisionTask (Fin 3) Nat where
  input := input
  participates _ := True
  required i := i ≠ 2
  deadline := 2

def boundedProblem : FiniteProblem (built (model false 1)) (Nat × (Fin 3 → Option Nat)) where
  task := decisionByStep deadlineClaim.assumption answers (fun _ _ => deadlineDecision)

theorem bounded_in_scope : boundedProblem.InScope := ⟨(), (), trivial, trivial⟩

/-- The common value is the zero input if either crash send reached a survivor,
and the one input otherwise. The crashed voter abstains in all four cases. -/
theorem deadline_answers (x y : Bool) :
    verdict 2 x y 0 = some (if x || y then 0 else 1) ∧
    verdict 2 x y 1 = some (if x || y then 0 else 1) ∧ verdict 2 x y 2 = none := by
  cases x <;> cases y <;> decide

theorem bounded_verdict (x y : Bool) : deadlineDecision.Accepts 2 (verdict 2 x y) := by
  have agree : DecisionTask.Agreement (verdict 2 x y) :=
    deadline_safe () () _ (deadline_witness x y)
  obtain ⟨firstAnswer, secondAnswer, _⟩ := deadline_answers x y
  have survivor : (0 : Fin 3) ≠ 2 := by decide
  refine ⟨?_, agree, fun _ _ _ => trivial, ⟨0, survivor⟩, Nat.le_refl _, ?_⟩
  · intro i v decided
    have value := agree i 0 v _ decided firstAnswer
    rw [value]
    split
    · exact ⟨2, trivial, rfl⟩
    · exact ⟨0, trivial, rfl⟩
  · intro i required
    change i ≠ 2 at required
    have split : i = 0 ∨ i = 1 := by omega
    rcases split with rfl | rfl
    · exact ⟨_, firstAnswer⟩
    · exact ⟨_, secondAnswer⟩

/-- Each choice of both delivery bits has its own admitted history and observation. -/
theorem bounded_coverage (x y : Bool) : ∃ h,
    (boundedProblem.task.claim deadlineClaim.candidate).Admits () () h ∧
    h.labels = [(first x y, ()), (later, ())] ∧
    boundedProblem.task.obs () () h = (2, verdict 2 x y) ∧
    deadlineDecision.Accepts 2 (verdict 2 x y) :=
  ⟨_, deadline_witness x y, rfl, rfl, bounded_verdict x y⟩

theorem bounded_solves : boundedProblem.Solves deadlineClaim.candidate := by
  apply (boundedProblem.solves_iff _).mpr
  refine ⟨?_, fun _ _ _ _ => ⟨_, deadline_witness true false, trivial⟩⟩
  rintro _ _ h ⟨_, valid, x, y, shape⟩
  change deadlineDecision.Accepts h.labels.length (decision (singleton 0) h.last)
  rw [deadline_result valid shape, shape]
  exact bounded_verdict x y

theorem bounded_realizable : boundedProblem.Realizable :=
  ⟨deadlineClaim.candidate, bounded_solves⟩

end Harmonia.Models.FloodSet.Three
