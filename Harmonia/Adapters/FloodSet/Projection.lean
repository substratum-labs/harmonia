import Harmonia.Adapters.FloodSet
import Harmonia.Distributed.Algorithms.FloodSet.Bounded

/-! The representative keeps the two survivor deliveries, not the stopped column. -/
namespace Harmonia.Adapters.FloodSet
open Harmonia.Models Harmonia.Models.FloodSet Harmonia.Models.FloodSet.Three
open Harmonia.Models.FloodSet.Three.Bounded Harmonia.Verification

def representative (m : M) := earlyRoute (bits m).1 (bits m).2

/-- Every full step of the fixed independent round has a canonical history
with the same poststate, hence the same two reports for every local rule. -/
theorem represents {m : M} {t : State 3 Nat}
    (h : (model false 1).step start (crash,m) () t) :
    earlyClaim.Admits () () (representative m) ∧
    t = (representative m).last ∧
    ∀ a : Rule, observe a t = observe a (representative m).last := by
  have eq : t = (representative m).last := classify h
  exact ⟨early_witness _ _,eq,fun a => congrArg (observe a) eq⟩

/-- Coverage for the exact canonical scope, not all full action labels. -/
theorem lift_representative (h : History (State 3 Nat) (Action 3) Unit)
    (adm : earlyClaim.Admits () () h) :
    ∃ m : M, (model false 1).step start (crash,m) () h.last ∧ representative m = h := by
  obtain ⟨x,y,rfl⟩ := canonical h adm
  exact ⟨(first x y).2,first_legal x y,rfl⟩

theorem refutation_iff {m : M} {t : State 3 Nat}
    (h : (model false 1).step start (crash,m) () t) :
    ¬ Agree t ↔ ∃ p : Packet, check p = true ∧
      representative m = earlyRoute p.x p.y := by
  rw [(represents h).2.1, ← replay_iff]
  exact ⟨fun bad => ⟨(represents h).1,bad⟩,fun bad => bad.2⟩

end Harmonia.Adapters.FloodSet
