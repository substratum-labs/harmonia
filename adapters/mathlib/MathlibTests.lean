import HarmoniaMathlib

run_cmd do
  if (← Lean.getEnv).header.moduleNames.any (`Cslib).isPrefixOf then
    throwError "Unexpected CSLib import"

open Harmonia.Foundation Harmonia.Mathlib Relation
open Harmonia.Composition Harmonia.Distributed.Information

section
variable {W V D : Type*} (obs : W → V) (d : W → D)

example (x y : W) : SameView obs Eq x y ↔ Setoid.ker obs x y :=
  sameView_iff_ker obs x y

example : Respects (SameView obs Eq) d ↔ Function.FactorsThrough d obs :=
  respects_iff_factorsThrough obs d

example [Nonempty D] (h : Respects (SameView obs Eq) d) :
    ∃ rule : V → D, d = rule ∘ obs :=
  (respects_iff_exists_rule obs d).mp h

-- An unobserved view can prevent a total rule when the decision type is empty.
example (view : Empty → Unit) (decision : Empty → Empty) :
    Respects (SameView view Eq) decision ∧ ¬ ∃ rule : Unit → Empty, decision = rule ∘ view :=
  ⟨fun x => x.elim, fun ⟨rule, _⟩ => (rule ()).elim⟩
end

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
#print axioms Harmonia.Mathlib.sameView_iff_ker
#print axioms Harmonia.Mathlib.respects_iff_factorsThrough
#print axioms Function.factorsThrough_iff
#print axioms Harmonia.Mathlib.respects_iff_exists_rule
