import Harmonia.CS

open Harmonia.Composition Harmonia.Distributed.Information

universe u v w

example {I : Type u} {A : Type v} (i : I) (a : A) :
    (Occurrence.mk i a).action = a := rfl

example {A : Type u} (roles : RoleMap A) (a : A) (h : roles a = .internal) :
    LocallyControlled roles a := Or.inr h

example {W : Type u} {V : Type v} {D : Type w} (view : W → V) (f : V → D)
    (R : W → W → Prop) (sub : Refines R (SameView view Eq)) (x : W) :
    Knows R (fun y => f (view x) = f (view y)) x :=
  ((respects_view view f).refine sub).knows x
