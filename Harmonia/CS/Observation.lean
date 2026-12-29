import Harmonia.CS.Information

/-! Observations of a common world. Restrict the world type to the domain of
interest when only admissible worlds should be compared. -/

namespace Harmonia.CS.Observation

open Distributed.Information

universe u v w

variable {W : Type u} {V : Type v} {view : W → V} {P : W → Prop}

/-- The image of a predicate under a view, with a witness in the source. -/
def Possible (P : W → Prop) (view : W → V) (v : V) : Prop :=
  ∃ x, P x ∧ view x = v

/-- The truth of the predicate can be read from the view alone. -/
def Sufficient (view : W → V) (P : W → Prop) : Prop :=
  ∃ test : V → Prop, ∀ x, P x ↔ test (view x)

/-- Use the image of the true worlds as the test. This also works for views
with empty fibers, without choosing representatives. -/
theorem sufficient_iff : Sufficient view P ↔
    ∀ ⦃x y⦄, SameView view Eq x y → (P x ↔ P y) := by
  constructor
  · rintro ⟨test, correct⟩ x y same
    exact (correct x).trans ((iff_of_eq (congrArg test same)).trans (correct y).symm)
  · intro constant
    refine ⟨Possible P view, fun x => ⟨fun h => ⟨x, h, rfl⟩, ?_⟩⟩
    rintro ⟨y, h, same⟩
    exact (constant same).mp h

variable {I : Type v} {Views : I → Type w} {views : ∀ i, W → Views i} {x y : W}

/-- Each observer can have its own result type. All observe one world. -/
def joint (views : ∀ i, W → Views i) (x : W) (i : I) := views i x

theorem sameView_joint_iff : SameView (joint views) Eq x y ↔
    ∀ i, SameView (views i) Eq x y :=
  ⟨fun same i => congrFun same i, fun same => funext same⟩

/-- Joint feasibility requires a common witness for every component. -/
theorem possible_joint_iff {v : ∀ i, Views i} :
    Possible P (joint views) v ↔ ∃ x, P x ∧ ∀ i, views i x = v i := by
  constructor
  · rintro ⟨x, h, eq⟩
    exact ⟨x, h, congrFun eq⟩
  · rintro ⟨x, h, eq⟩
    exact ⟨x, h, funext eq⟩

end Harmonia.CS.Observation
