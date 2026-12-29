import Harmonia.Distributed.Algorithms.FloodSet.Three
import Harmonia.Distributed.RandomProgress

namespace Harmonia.Models.FloodSet.Three

open Distributed.RandomProgress

/-- Illustrative equally weighted draws of the two crash sends. Repetition
gives both experiments the same denominator. -/
def draws (grouped : Bool) : Sample (Bool × Bool) :=
  if grouped then ⟨[(false,false), (false,false), (true,true), (true,true)], by decide⟩
  else ⟨[(false,false), (false,true), (true,false), (true,true)], by decide⟩

/-- The support consists exactly of legal first-round bit pairs. -/
theorem support (g x y : Bool) :
    (x, y) ∈ (draws g).draws ↔ (model g 1).step start (first x y) () (after x y) := by
  cases g
  · exact ⟨fun _ => first_legal x y, fun _ => by cases x <;> cases y <;> decide⟩
  · have diag : (x, y) ∈ (draws true).draws ↔ x = y := by
      cases x <;> cases y <;> decide
    rw [diag]
    exact ⟨fun eq => by subst y; exact grouped_legal x, grouped_equal⟩

theorem marginals (g : Bool) :
    mass (draws g) Prod.fst = (2, 4) ∧ mass (draws g) Prod.snd = (2, 4) := by
  cases g <;> decide

theorem disagreement_mass :
    mass (draws true) disagree = (0, 4) ∧ mass (draws false) disagree = (2, 4) := by
  decide

end Harmonia.Models.FloodSet.Three
