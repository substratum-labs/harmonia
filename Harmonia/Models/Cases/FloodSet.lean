import Harmonia.Models.Problem
import Harmonia.Distributed.Algorithms.FloodSet.Three

namespace Harmonia.Models

namespace FloodSet.Three

/-- Compare all actual decisions at this point, including any node that may stop later. -/
def Agree (s : State 3 Nat) :=
  ∀ i j v w, decision (singleton 0) s i = some v →
    decision (singleton 0) s j = some w → v = w

/-- Node two crashes in round one. Both first-round delivery bits remain free. -/
def earlyClaim := direct (model false 1)
  (fun h => ∃ x y, h.labels = [(first x y, ())]) (History.Terminal Agree)

theorem earlyBad : earlyClaim.Counterexample := by
  refine ⟨(), (), .cons start (first true false) () (.nil (after true false)),
    ⟨trivial, ⟨disagreement.1, disagreement.2.1, trivial⟩, true, false, rfl⟩, ?_⟩
  intro agree
  exact Nat.zero_ne_one (agree 0 1 0 1 disagreement.2.2.1 disagreement.2.2.2)

/-- Only the four two-round schedules with the specified second broadcast.
This makes no assertion about other crash patterns or longer histories. -/
def deadlineClaim := direct (model false 1)
  (fun h => ∃ x y, h.labels = [(first x y, ()), (later, ())]) (History.Terminal Agree)

theorem deadline_witness (x y : Bool) :
    deadlineClaim.Admits () () (.cons start (first x y) ()
      (.cons (after x y) later () (.nil ((protocol false 1).run start (schedule x y) 2)))) :=
  ⟨trivial, ⟨rfl, first_legal x y, second_legal x y, trivial⟩, x, y, rfl⟩

theorem deadline_live : deadlineClaim.Nonvacuous :=
  ⟨(), (), _, deadline_witness true false⟩

private theorem agree_two (x y : Bool) :
    Agree ((protocol false 1).run start (schedule x y) 2) := by
  have common (i : Fin 3) (v : Nat) (hv : verdict 2 x y i = some v) :
      verdict 2 x y 0 = some v := by
    have split : i = 0 ∨ i = 1 ∨ i = 2 := by omega
    rcases split with rfl | rfl | rfl
    · exact hv
    · exact (repaired x y).trans hv
    · cases x <;> cases y <;> cases hv
  intro i j v w hv hw
  exact Option.some.inj ((common i v hv).symm.trans (common j w hw))

theorem deadline_safe : deadlineClaim.Holds := by
  apply (direct_iff _ _ _).2
  rintro h ⟨init, steps⟩ ⟨x, y, shape⟩
  match h with
  | .nil _ | .cons _ _ _ (.nil _) | .cons _ _ _ (.cons _ _ _ (.cons ..)) =>
    simp [History.labels] at shape
  | .cons s a _ (.cons m b _ (.nil t)) =>
    simp only [History.labels, List.cons.injEq, Prod.mk.injEq] at shape
    obtain ⟨⟨rfl, _⟩, ⟨rfl, _⟩, _⟩ := shape
    change s = start at init
    subst s
    have mid : m = after x y := steps.1.2
    subst m
    have final : t = (protocol false 1).run start (schedule x y) 2 := steps.2.1.2
    subst t
    exact agree_two x y
end FloodSet.Three
end Harmonia.Models
