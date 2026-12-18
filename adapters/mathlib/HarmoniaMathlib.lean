import Harmonia.Core.TransitionSystem
import Mathlib.Logic.Relation

namespace Harmonia.Mathlib
open Harmonia.Foundation Relation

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
