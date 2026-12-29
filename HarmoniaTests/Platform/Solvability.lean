import Harmonia.CS.Solvability

namespace HarmoniaTests.Platform.Solvability

open Harmonia.CS Harmonia.Models

universe u

variable {I E D S A O : Type} {V : Type u} {M : Model I E D S A O}
    (p : FiniteProblem M V) (a : Candidate M)

theorem solution_contract : p.Solves a ↔ (p.task.claim a).Holds ∧
    (p.task.claim a).Serves p.useful p.success :=
  p.solves_iff a

theorem scope_witness (s : p.Solutions) (scope : p.InScope) : (p.task.claim s.val).Nonvacuous :=
  s.property.nonvacuous scope

theorem bad_history (bad : (p.task.claim a).Counterexample) : ¬ p.Solves a :=
  p.not_solves_of_counterexample a bad

theorem no_choice : p.Realizable ↔ Nonempty p.Solutions := p.realizable_iff_nonempty

-- An impossible assumption makes safety vacuous, but cannot supply service.
theorem empty_assumption (scope : p.InScope) (empty : ∀ i e h, ¬ p.task.assumption i e h) : p.Impossible := by
  rintro ⟨c, solves⟩
  obtain ⟨i, e, h, _, _, hyp⟩ := solves.nonvacuous scope
  exact empty i e h hyp

end HarmoniaTests.Platform.Solvability
