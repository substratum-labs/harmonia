import Harmonia.Distributed.Core

namespace HarmoniaTests.Platform.DistributedCore

open Harmonia Harmonia.CS Harmonia.Distributed.Core

def observe (i : Bool) (x : Bool × Bool) : Bool := if i then x.2 else x.1

/-- The middle world looks like the all-false world on the left and the
all-true world on the right. The two forced answers cannot agree there. -/
theorem middle_disagreement (act : Bool → Bool × Bool → Bool)
    (uniform : Uniform observe act)
    (zero : act false (false, false) = false) (one : act true (true, true) = true) :
    act false (false, true) ≠ act true (false, true) :=
  two_observer_obstruction (uniform false) (uniform true)
    (x := (false, false)) (z := (true, true)) rfl rfl (by rw [zero, one]; decide)

example : observe false (false, true) ≠ observe true (false, true) :=
  middle_disagreement observe (fun i => Composition.respects_view (observe i) id) rfl rfl

universe u v w z

example {I : Type u} {W : Type v} {V : I → Type w} {D : I → Type z}
    (view : ∀ i, W → V i) (legal : ∀ i, W → D i → Prop)
    (σ : ∀ i, Strategy (view i) (legal i)) :
    Uniform view (fun i => (σ i).choose ∘ view i) :=
  uniform_of_strategies σ

def Coord : Bool → Type
  | false => Nat
  | true => Bool

def coupled : Joint Coord := fun x => x false = (0 : Nat) ↔ x true = true

def pair (n : Nat) (b : Bool) : ∀ i, Coord i
  | false => n
  | true => b

example : ¬ Joint.Rectangular coupled := by
  intro complete
  have bad := complete (pair 0 false) (by
    intro i
    cases i
    · exact ⟨pair 0 true, ⟨fun _ => rfl, fun _ => rfl⟩, rfl⟩
    · exact ⟨pair 1 false, by change (1 : Nat) = 0 ↔ false = true; decide, rfl⟩)
  exact Bool.noConfusion (bad.mp rfl)

example {I : Type u} {X : I → Type v} (p : ∀ i, X i → Prop) :
    Joint.Rectangular (fun x : ∀ i, X i => ∀ i, p i (x i)) :=
  Joint.rectangular_iff.mpr ⟨p, fun _ => Iff.rfl⟩

end HarmoniaTests.Platform.DistributedCore
