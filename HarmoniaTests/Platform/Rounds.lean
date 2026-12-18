import Harmonia.Models.Rounds

namespace HarmoniaTests.Platform.Rounds

open Harmonia.Models Harmonia.Models.FloodSet Harmonia.Models.FloodSet.Three
open Harmonia.Foundation Harmonia.Distributed.RandomProgress

example : Reachable (model false 1) (after true false) :=
  .step (.init disagreement.1) disagreement.2.1

example : ∃ t, (model false 1).step start (first true false) () t ∧
    decision (singleton 0) t 0 = some 0 ∧ decision (singleton 0) t 1 = some 1 :=
  ⟨_, disagreement.2⟩

example : (∀ j, (protocol true 1).Local start crash j (after true false j)) ∧
    ¬ ∃ m, (protocol true 1).Legal start crash m ∧
      ∀ j, after true false j = (protocol true 1).next start (crash, m) j := by
  refine ⟨fun j => (same_local _ _).mpr ((protocol false 1).project (first_legal true false) j),
    fun h => no_grouped_replay (((protocol true 1).step_iff _ _ _).mpr h)⟩

example {m : Mask (Fin 3)} {t : State 3 Nat}
    (h : (model true 1).step start (crash, m) () t) :
    decision (singleton 0) t 0 = decision (singleton 0) t 1 := by
  have eq : m 2 0 = m 2 1 := h.1.1.2 rfl
  rw [classify h, eq]
  cases m 2 1 <;> decide

example : ¬ (model false 0).step start (first false true) () (after false true) :=
  fun h => (by decide : ¬ Allowed 0 start crash (first false true).2) h.1.1.1

example : ¬ Allowed 1 start crash (fun _ _ => false) := by decide
example : ¬ Allowed 1 (after true true) later.1 (fun _ _ => true) := by decide
example : ¬ Allowed 1 (after true false) (fun i => decide (i = 0)) later.2 := by decide
example : Allowed 2 (after true false) (fun i => decide (i = 0)) later.2 := by decide

-- Node one cannot learn zero through node zero within the same round.
example : (after true false 0).view = [1, 0] ∧ (after true false 1).view = [1] ∧
    (after true false 2).view = [0] ∧ verdict 1 true false 2 = none := by decide

example (x y : Bool) :
    Reachable (model false 1) ((protocol false 1).run start (schedule x y) 2) :=
  .step (.step (.init rfl) (first_legal x y)) (second_legal x y)

example (x y : Bool) : verdict 2 x y 0 = verdict 2 x y 1 ∧
    verdict 2 x y 0 = some (if x || y then 0 else 1) ∧ verdict 2 x y 2 = none := by
  refine ⟨repaired x y, ?_⟩
  cases x <;> cases y <;> decide

example : singleton 0 [3, 1] = 0 ∧ minimum 0 [3, 1] = 1 := by decide

example : (receive (0 : Fin 3) ⟨false, [9]⟩ later.1
    (fun i => some [i.val, 9])).view = [9, 0, 1, 2] := by decide

example : mass (draws true) Prod.fst = mass (draws false) Prod.fst ∧
    mass (draws true) Prod.snd = mass (draws false) Prod.snd ∧
    mass (draws true) disagree ≠ mass (draws false) disagree := by
  rw [(marginals true).1, (marginals false).1, (marginals true).2, (marginals false).2,
    disagreement_mass.1, disagreement_mass.2]
  decide

end HarmoniaTests.Platform.Rounds
