import Harmonia.Core.TransitionSystem
import Harmonia.CS.Respects
import Mathlib.Logic.Function.Basic
import Mathlib.Logic.Relation
import Mathlib.Order.Setoid.Basic

namespace Harmonia.Mathlib
open Harmonia.Foundation Relation
open Harmonia.Composition Harmonia.Distributed.Information

variable {W V D : Type*}

/-- Equality of observations is the kernel relation of the observer. -/
theorem sameView_iff_ker (obs : W → V) (x y : W) :
    SameView obs Eq x y ↔ Setoid.ker obs x y := Iff.rfl

/-- A decision respects the view exactly when it is constant on each fiber. -/
theorem respects_iff_factorsThrough (obs : W → V) (d : W → D) :
    Respects (SameView obs Eq) d ↔ Function.FactorsThrough d obs := Iff.rfl

/-- Mathlib's extension theorem supplies a total rule, including on unseen views. -/
theorem respects_iff_exists_rule (obs : W → V) (d : W → D) [Nonempty D] :
    Respects (SameView obs Eq) d ↔ ∃ rule : V → D, d = rule ∘ obs :=
  (respects_iff_factorsThrough obs d).trans (Function.factorsThrough_iff d)

variable (T : TransitionSystem S A O)

/-- A legal step with its request and response existentially hidden. -/
def edge (s t : S) : Prop := ∃ a o, T.step s a o t

/-- Reachability starts at some initial state and allows zero steps. -/
theorem reachable_iff_closure (t : S) :
    Reachable T t ↔ ∃ i, T.init i ∧ ReflTransGen (edge T) i t := by
  constructor
  · intro h
    induction h with
    | init hi => exact ⟨_, hi, .refl⟩
    | step _ hs ih =>
      obtain ⟨i, hi, path⟩ := ih
      exact ⟨i, hi, path.tail ⟨_, _, hs⟩⟩
  · rintro ⟨i, hi, path⟩
    induction path with
    | refl => exact .init hi
    | tail _ e ih =>
      obtain ⟨a, o, hs⟩ := e
      exact .step ih hs

/-- Transport paths when each source step maps to zero or more target steps.
No initial-state condition is needed for this endpoint correspondence. -/
theorem map_closure (B : TransitionSystem S' A' O') (f : S → S')
    (matchStep : ∀ s a o t, T.step s a o t → ReflTransGen (edge B) (f s) (f t))
    {s t : S} (path : ReflTransGen (edge T) s t) :
    ReflTransGen (edge B) (f s) (f t) := by
  refine ReflTransGen.lift' (p := edge B) f ?_ s t path
  rintro x y ⟨a, o, hs⟩
  exact matchStep x a o y hs

end Harmonia.Mathlib
