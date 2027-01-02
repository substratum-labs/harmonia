import Harmonia.Distributed.Algorithms.FloodSet.Bounded

namespace HarmoniaTests.Platform.FloodOutcomes
open Harmonia.Models.FloodSet Harmonia.Models.FloodSet.Three Harmonia.CS.Challenges Harmonia.Distributed.Semantics.Bounded Harmonia.Models.FloodSet.Three.Bounded
theorem policy_iff (g : Bool) :
    Pass spec (reading g) (singleton 0) ↔ g = true := by
  rw [step_iff]
  constructor
  · exact fun h => (first_agreement_iff g).mp (fun m t st => (h m t st).1)
  · rintro rfl m t step
    have same : m 2 0 = m 2 1 := step.1.1.2 rfl
    rw [classify step,same]
    cases m 2 1
    · exact ⟨by rfl,0,by decide,by decide⟩
    · exact ⟨by rfl,2,by decide,by decide⟩

/-- The experiment separates this rule's guarantees, not realizability. -/
theorem constant_wins (g : Bool) : Pass spec (reading g) (fun _ => 1) := by
  apply (step_iff _ _).mpr
  intro m t step
  rw [classify step]
  cases m 2 0 <;> cases m 2 1 <;> exact ⟨by rfl,0,by decide,by decide⟩

theorem different : Pass spec (reading true) (singleton 0) ∧
    ¬ Pass spec (reading false) (singleton 0) :=
  ⟨(policy_iff _).mpr rfl,fun h => Bool.noConfusion ((policy_iff _).mp h)⟩
def dissent (i : Fin 3) : Option Nat := some (input i)
theorem hidden_vote :
    ok spec () (dissent 0,dissent 1) ∧ ¬ (dueAt 1).Accepts 1 dissent := by
  refine ⟨⟨rfl,0,rfl,rfl⟩,fun h => ?_⟩
  exact (by decide : (1:Nat) ≠ 0) (h.2.1 0 2 1 0 rfl rfl)

theorem existing_scope : boundedProblem.InScope ∧
    (finite boundedProblem).Solves (finiteTest boundedProblem) deadlineClaim.candidate :=
  ⟨bounded_in_scope,(finite_solves _ _).mpr bounded_solves⟩
end HarmoniaTests.Platform.FloodOutcomes
