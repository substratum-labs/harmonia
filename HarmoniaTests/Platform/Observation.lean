import Harmonia.CS.Observation

namespace HarmoniaTests.Platform.Observation

open Harmonia.CS.Observation Harmonia.Distributed.Information

universe u v w

example {W : Type u} {V : Type v} (view : W → V) (P : W → Prop) :
    (∃ test : V → Prop, ∀ x, P x ↔ test (view x)) ↔
      ∀ ⦃x y⦄, SameView view Eq x y → (P x ↔ P y) :=
  sufficient_iff

example : ¬ Sufficient (fun _ : Bool => ()) (fun b => b = true) :=
  fun h => Bool.noConfusion ((sufficient_iff.mp h (x := true) (y := false) rfl).mp rfl)

example {W : Type u} {I : Type v} {V : I → Type w} (views : ∀ i, W → V i) (x y : W) :
    SameView (joint views) Eq x y ↔ ∀ i, SameView (views i) Eq x y :=
  sameView_joint_iff

-- Both bits occur separately, but the two observers see the same bit.
example : ¬ Possible (fun _ => True) (joint (Views := fun _ : Bool => Bool) (fun _ => id)) id := by
  rintro ⟨b, _, e⟩
  have l : b = false := congrFun e false
  have r : b = true := congrFun e true
  exact Bool.noConfusion (l.symm.trans r)

end HarmoniaTests.Platform.Observation
