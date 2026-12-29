import Harmonia.Models.Problem
import Harmonia.Distributed.Core.DecisionTask
import Harmonia.Distributed.Algorithms.FloodSet.Three

namespace Harmonia.Models

namespace FloodSet.Three

/-- Compare all actual decisions at this point, including any node that may stop later. -/
def Agree (s : State 3 Nat) :=
  Distributed.Core.DecisionTask.Agreement (decision (singleton 0) s)

/-- Node two crashes in round one. Both first-round delivery bits remain free. -/
def earlyClaim := direct (model false 1)
  (fun h => ∃ x y, h.labels = [(first x y, ())]) (History.Terminal Agree)

theorem early_witness (x y : Bool) :
    earlyClaim.Admits () () (.cons start (first x y) () (.nil (after x y))) :=
  ⟨trivial, ⟨rfl, first_legal x y, trivial⟩, x, y, rfl⟩

theorem earlyBad : earlyClaim.Counterexample := by
  refine ⟨(), (), _, early_witness true false, ?_⟩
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

/-- The two specified broadcasts determine the terminal state of every legal replay. -/
theorem deadline_result {h : History (State 3 Nat) (Action 3) Unit} {x y : Bool}
    (valid : h.Valid (model false 1)) (shape : h.labels = [(first x y, ()), (later, ())]) :
    h.last = (protocol false 1).run start (schedule x y) 2 := by
  have path := History.execution valid.2
  rw [show h.first = start from valid.1, shape] at path
  cases path with
  | cons firstStep tail =>
    rw [show _ = after x y from firstStep.2] at tail
    cases tail with
    | cons secondStep rest =>
      cases rest
      exact secondStep.2

theorem deadline_safe : deadlineClaim.Holds := by
  apply (direct_iff _ _ _).2
  rintro h valid ⟨x, y, shape⟩
  unfold History.Terminal
  rw [deadline_result valid shape]
  exact agree_two x y
end FloodSet.Three
end Harmonia.Models
