import Harmonia.Core.Information

/-! Decisions determined by an observer's view. -/

namespace Harmonia.Composition

open Distributed.Information

universe u v w

variable {W : Type u} {V : Type v} {D : Type w} {R F : W → W → Prop} {f : W → D}

/-- A decision is constant across alternatives, including any decision to abstain. -/
def Respects (R : W → W → Prop) (f : W → D) : Prop :=
  ∀ ⦃x y⦄, R x y → f x = f y

/-- A rule computed from visible data respects equality of views. -/
theorem respects_view (view : W → V) (rule : V → D) :
    Respects (SameView view Eq) (rule ∘ view) :=
  fun _ _ h => congrArg rule h

/-- More information preserves the admissibility of a decision. -/
theorem Respects.refine (h : Respects R f) (sub : Refines F R) : Respects F f :=
  fun _ _ related => h (sub related)

theorem Respects.knows (h : Respects R f) (x : W) :
    Knows R (fun y => f x = f y) x :=
  fun _ related => h related

/-- Every decision region is closed under the observer's alternatives. -/
theorem respects_iff_closed : Respects R f ↔
    ∀ x d, f x = d → Knows R (fun y => f y = d) x :=
  ⟨fun h _ _ hd _ rel => (h rel).symm.trans hd,
   fun h x y rel => (h x (f x) rfl y rel).symm⟩

/-- No visible decision can always recover a bit that varies within a view. -/
theorem no_unseen_bit {view : W → V} {bit : W → Bool} {x y : W}
    (same : SameView view Eq x y) (diff : bit x ≠ bit y) :
    ¬ ∃ choose : W → Bool, Respects (SameView view Eq) choose ∧ ∀ z, choose z = bit z := by
  rintro ⟨choose, visible, correct⟩
  exact diff ((correct x).symm.trans ((visible same).trans (correct y)))

end Harmonia.Composition
