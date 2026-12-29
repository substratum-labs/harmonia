import Harmonia.Verification.Replay
import Harmonia.Models.Cases.FloodSet

namespace Harmonia.Verification

open Foundation Models
open FloodSet FloodSet.Three

/-- Reconstruct the single crash round from its two free delivery bits.
This checks the early decision scope only. The second round has a different goal. -/
def earlyRoute (x y : Bool) : History (State 3 Nat) (Action 3) Unit :=
  route start [(first x y, (), after x y)]

/-- Both surviving nodes decide. Unequal delivery bits give distinct values. -/
theorem earlyCounterexample (x y : Bool) (hit : disagree (x, y) = true) :
    earlyClaim.Counterexample := by
  refine counterexample earlyClaim () () (earlyRoute x y) trivial ⟨x, y, rfl⟩
    ⟨rfl, first_legal x y, trivial⟩ (R := Agree (after x y)) id ?_
  intro agree
  cases x <;> cases y
  · contradiction
  · exact Nat.zero_ne_one (agree 1 0 0 1 (by decide) (by decide))
  · exact Nat.zero_ne_one (agree 0 1 0 1 (by decide) (by decide))
  · contradiction

end Harmonia.Verification
