import Harmonia.Adapters.FloodSet.Projection

namespace HarmoniaTests.Platform.ProjectionScope
open Harmonia.Models.FloodSet.Three Harmonia.Models.FloodSet.Three.Bounded
open Harmonia.Adapters.FloodSet

def extra : M := fun _ _ => true

/-- The stopped column distinguishes the labels even though reports agree. -/
theorem distinct_labels :
    (reading false).game.required extra ∧
    extra ≠ (first true true).2 ∧ representative extra = representative (first true true).2 := by
  have legal : (protocol false 1).Legal start crash extra := by
    refine ⟨⟨?_,fun h => Bool.noConfusion h⟩,fun _ _ => trivial⟩
    decide
  refine ⟨legal,?_,rfl⟩
  intro e
  have bad : true = false := congrFun (congrFun e 2) 2
  cases bad
end HarmoniaTests.Platform.ProjectionScope
