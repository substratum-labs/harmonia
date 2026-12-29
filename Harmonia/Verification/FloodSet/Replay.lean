import Harmonia.Verification.FloodSet.Evidence

/-! One round with inputs 1, 1, 0 and a partial broadcast by node two.
Only the two sends to survivors are retained in the projection. -/

namespace Harmonia.Verification

open Models.FloodSet Models.FloodSet.Three

/-- Check the proposed outputs against the delivery bits for the sole zero input. -/
def checkMinimum (x y : Bool) (a b : Nat) : Bool :=
  (a == (if x then 0 else 1)) && (b == (if y then 0 else 1)) && a != b

/-- A valid history with distinct minimum decisions by nodes zero and one. -/
def MinimumWitness (x y : Bool) (a b : Nat) : Prop :=
  (earlyRoute x y).Valid (model false 1) ∧
  decision (minimum 0) (after x y) 0 = some a ∧
  decision (minimum 0) (after x y) 1 = some b ∧ a ≠ b

/-- Recompute both decisions from the reachable successor of the initial snapshot. -/
theorem minimumReplay (x y : Bool) (a b : Nat) (hit : checkMinimum x y a b = true) :
    MinimumWitness x y a b := by
  simp [checkMinimum] at hit
  obtain ⟨⟨rfl, rfl⟩, ne⟩ := hit
  refine ⟨⟨rfl, first_legal x y, trivial⟩, ?_, ?_, ne⟩ <;> cases x <;> cases y <;> decide

/-- The same asymmetric sends also refute the one-round singleton/default claim.
This implication is specific to the fixed inputs and the default zero. -/
theorem projectedCounterexample (x y : Bool) (a b : Nat)
    (hit : checkMinimum x y a b = true) : earlyClaim.Counterexample := by
  apply earlyCounterexample x y
  cases x <;> cases y <;> first | decide | simp [checkMinimum] at hit <;> omega

end Harmonia.Verification
