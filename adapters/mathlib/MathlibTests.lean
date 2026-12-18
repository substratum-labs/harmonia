import HarmoniaMathlib

open Harmonia.Foundation Harmonia.Mathlib Relation

def counter : TransitionSystem Nat Unit Unit where
  init n := n = 0
  step n _ _ m := m = n + 1

example : Reachable counter 2 :=
  (reachable_iff_closure counter 2).mpr
    ⟨0, rfl, .tail (.tail .refl ⟨(), (), rfl⟩) ⟨(), (), rfl⟩⟩

example (n : Nat) (h : ReflTransGen (edge counter) 0 n) :
    ReflTransGen (edge counter) 0 (n * 2) := by
  refine map_closure counter counter (· * 2) ?_ h
  intro s _ _ t hs
  change t = s + 1 at hs
  subst t
  rw [Nat.add_mul, Nat.one_mul]
  exact .tail (.tail .refl ⟨(), (), rfl⟩) ⟨(), (), rfl⟩

example (T : TransitionSystem Nat Unit Unit) (empty : ∀ n, ¬ T.init n) :
    ¬ Reachable T 0 := by
  intro h
  obtain ⟨i, hi, _⟩ := (reachable_iff_closure T 0).mp h
  exact empty i hi

#print axioms Harmonia.Mathlib.reachable_iff_closure
#print axioms Harmonia.Mathlib.map_closure
