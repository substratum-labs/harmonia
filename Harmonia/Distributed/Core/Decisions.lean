import Harmonia.CS.Control

namespace Harmonia.Distributed.Core

open CS Composition CS.Information

universe u v w z

variable {I : Type u} {W : Type v} {V : I → Type w} {D : I → Type z}

/-- A participant's decision, including any abstention, depends only on its own view. -/
def Uniform (view : ∀ i, W → V i) (act : ∀ i, W → D i) : Prop :=
  ∀ i, Respects (SameView (view i) Eq) (act i)

theorem uniform_of_strategies {view : ∀ i, W → V i} {legal : ∀ i, W → D i → Prop}
    (σ : ∀ i, Strategy (view i) (legal i)) :
    Uniform view (fun i => (σ i).choose ∘ view i) :=
  fun i => (σ i).respects

/-- If the left observer cannot distinguish the first two worlds and the right
observer cannot distinguish the last two, agreement in the middle identifies
the endpoint answers. -/
theorem two_observer_obstruction {A : Type w} {L R : W → W → Prop} {left right : W → A}
    (l : Respects L left) (r : Respects R right) {x y z : W}
    (xy : L x y) (yz : R y z) (different : left x ≠ right z) :
    left y ≠ right y :=
  fun agree => different ((l xy).trans (agree.trans (r yz)))

end Harmonia.Distributed.Core
