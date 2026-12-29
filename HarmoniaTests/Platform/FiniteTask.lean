import Harmonia.CS.Problem

namespace HarmoniaTests.Platform.FiniteTask

open Harmonia.CS Harmonia.Models Harmonia.Foundation

variable {I E D S A O V : Type} {M : Model I E D S A O} (c : Candidate M)
    (H : Predicate I E S A O) (obs : I → E → History S A O → V) (goal : I → E → V → Prop)

example : (FiniteTask.mk H obs goal).Safe c ↔
    (Claim.mk c H (fun i e h => goal i e (obs i e h))).Holds :=
  FiniteTask.safe_iff_holds _ _

example : (FiniteTask.mk H obs goal).Safe c ↔
    ∀ i e, M.allowed i e → ∀ v,
      (∃ h : History S A O, (h.Valid (M.build i e c.algorithm) ∧ H i e h) ∧ obs i e h = v) →
        goal i e v :=
  Iff.rfl

-- An impossible assumption permits safety even with an impossible goal.
example : (FiniteTask.mk (fun _ _ _ => False) obs (fun _ _ _ => False)).Safe c := by
  apply (FiniteTask.safe_iff_holds _ _).mpr
  exact fun _ _ _ admitted => admitted.2.2

-- The zero-step history is a real outcome whenever its start is in scope.
example (i : I) (e : E) (s : S) (allowed : M.allowed i e)
    (init : (M.build i e c.algorithm).init s) (hyp : H i e (.nil s))
    (bad : ¬ goal i e (obs i e (.nil s))) : ¬ (FiniteTask.mk H obs goal).Safe c :=
  fun safe => bad (safe i e allowed _ ⟨.nil s, ⟨⟨init, trivial⟩, hyp⟩, rfl⟩)

end HarmoniaTests.Platform.FiniteTask
