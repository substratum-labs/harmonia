import Harmonia.CS.Keyed
import Harmonia.Distributed.Algorithms.FloodSet.Three

namespace Harmonia.Models.FloodSet.Three.Keyed

open Harmonia.CS.Keyed

/-- Fixed round and fixed crash. The environment supplies the mask. -/
def BitPair (g x y : Bool) := ∃ t, (model g 1).step start (first x y) () t

theorem grouped : Exact (BitPair true) id id := by
  apply factor _ _ _ (fun _ => True) (fun _ => True)
  intro x y
  constructor
  · rintro ⟨_,h⟩
    exact ⟨trivial,trivial,grouped_equal h⟩
  · rintro ⟨_,_,e⟩
    change x = y at e
    subst y
    exact ⟨_,grouped_legal x⟩

theorem independent : Exact (BitPair false) (fun _ => ()) (fun _ => ()) := by
  apply factor _ _ _ (fun _ => True) (fun _ => True)
  exact fun x y => ⟨fun _ => ⟨trivial,trivial,rfl⟩, fun _ => ⟨_, first_legal x y⟩⟩

/-- For the fixed crash and start, every grouped successor arises by
    reconstructing the two observed bits. Does not recover the entire label. -/
theorem all_grouped_successors (t : Harmonia.Models.FloodSet.State 3 Nat) :
    (∃ m, (model true 1).step start (crash,m) () t) ↔
    ∃ x y, Rebuild (BitPair true) id id x y ∧ t = after x y := by
  constructor
  · rintro ⟨m,allowed⟩
    have e : m 2 0 = m 2 1 := allowed.1.1.2 rfl
    have pair : BitPair true (m 2 0) (m 2 1) := by
      rw [← e]
      exact ⟨_, grouped_legal _⟩
    exact ⟨m 2 0, m 2 1, (grouped _ _).mp pair, classify allowed⟩
  · rintro ⟨x,y,ok,rfl⟩
    have eq : x = y := ok.2.2
    subst y
    exact ⟨_,grouped_legal x⟩

end Harmonia.Models.FloodSet.Three.Keyed
