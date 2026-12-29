import Harmonia.CS.Problem

namespace Harmonia.CS

open Models

universe u

/-- Fix the task and the service obligation before selecting a candidate.
By default every allowed pair needs at least one admitted history. -/
structure FiniteProblem {I E D S A O : Type} (M : Model I E D S A O) (V : Type u) where
  task : FiniteTask I E S A O V
  useful : I → E → Prop := fun _ _ => True
  success : Predicate I E S A O := fun _ _ _ => True

namespace FiniteProblem

variable {I E D S A O : Type} {V : Type u} {M : Model I E D S A O}
    (p : FiniteProblem M V) (a : Candidate M)

/-- An independently inhabited service scope rules out vacuous service. -/
def InScope : Prop := ∃ i e, M.allowed i e ∧ p.useful i e

/-- Safety covers every admitted history, including those outside useful service. -/
def Solves : Prop :=
  p.task.Safe a ∧ (p.task.claim a).Serves p.useful p.success

def Solutions := {a : Candidate M // p.Solves a}

def Realizable : Prop := ∃ a, p.Solves a

def Impossible : Prop := ¬ p.Realizable

theorem solves_iff : p.Solves a ↔
    (p.task.claim a).Holds ∧ (p.task.claim a).Serves p.useful p.success :=
  and_congr_left' (p.task.safe_iff_holds a)

theorem realizable_iff_nonempty : p.Realizable ↔ Nonempty p.Solutions :=
  ⟨fun ⟨c, h⟩ => ⟨⟨c, h⟩⟩, fun ⟨s⟩ => ⟨s.val, s.property⟩⟩

theorem Solves.nonvacuous {p : FiniteProblem M V} {a : Candidate M}
    (solves : p.Solves a) (scope : p.InScope) : (p.task.claim a).Nonvacuous := by
  obtain ⟨i, e, allowed, useful⟩ := scope
  obtain ⟨h, ok, _⟩ := solves.2 i e allowed useful
  exact ⟨i, e, h, ok⟩

theorem not_solves_of_counterexample (bad : (p.task.claim a).Counterexample) : ¬ p.Solves a :=
  fun solves => bad.refute ((p.solves_iff a).mp solves).1

/-- It suffices to refute each candidate that can actually provide service. -/
theorem impossible_of_counterexample
    (bad : ∀ c : Candidate M, (p.task.claim c).Serves p.useful p.success →
      (p.task.claim c).Counterexample) : p.Impossible := by
  rintro ⟨c, solves⟩
  exact p.not_solves_of_counterexample c (bad c solves.2) solves

end FiniteProblem
end Harmonia.CS
