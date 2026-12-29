import Harmonia.Composition.Interface

open Harmonia.Composition Harmonia.Distributed Harmonia.Distributed.Information

universe u v w

example (M L P : Type u) : Type u := Envelope M L P
example {M L P : Type u} :
    M → Nat → List (Outgoing M L P) → List (Transmission M L P) :=
  allocate

example {W : Type u} {V : Type v} :
    (W → V) → (V → V → Prop) → W → W → Prop :=
  SameView

example {W : Type u} {D : Type w} : (W → W → Prop) → (W → D) → Prop :=
  Respects

example {W : Type u} {V : Type v} {D : Type w} (view : W → V) (f : V → D) :
    Respects (SameView view Eq) (f ∘ view) :=
  respects_view view f
