import Harmonia.Distributed.Core.DecisionTask

namespace HarmoniaTests.Platform.DecisionTask

open Harmonia.Distributed.Core

private def vote : DecisionTask Bool Nat where
  input b := if b then 1 else 0
  participates _ := True
  required b := b = false
  deadline := 2

-- The only source of the chosen value abstains. It still supplied an input.
private def outcome (b : Bool) : Option Nat := if b then none else some 1

theorem abstaining_source : vote.Accepts 2 outcome := by
  refine ⟨?_, ?_, ?_, ⟨⟨false, rfl⟩, Nat.le_refl _, ?_⟩⟩
  · intro i v h
    cases i
    · cases h
      exact ⟨true, trivial, rfl⟩
    · cases h
  · intro i j v w hv hw
    cases i <;> cases j <;> cases hv <;> cases hw
    rfl
  · exact fun _ _ _ => trivial
  · rintro _ rfl
    exact ⟨1, rfl⟩

theorem missed_deadline : ¬ vote.BoundedCompletion 3 outcome := fun ok => (by decide : ¬ 3 ≤ 2) ok.2.1
theorem all_abstain : ¬ vote.BoundedCompletion 2 (fun _ => none) := by
  rintro ⟨_, _, complete⟩
  obtain ⟨_, h⟩ := complete false rfl
  cases h

theorem empty_required : ¬ { vote with required := fun _ => False }.BoundedCompletion 2 outcome := by
  rintro ⟨⟨_, h⟩, _⟩
  exact h

theorem outsider_answer : ¬ { vote with participates := fun b => b = true }.Participation outcome :=
  fun eligible => Bool.noConfusion (eligible false 1 rfl)

theorem outsider_input : ¬ { vote with participates := fun b => b = false }.InputOrigin outcome := by
  intro valid
  obtain ⟨i, rfl, h⟩ := valid false 1 rfl
  cases h

-- An optional voter who does decide is still bound by agreement.
theorem actual_disagreement : ¬ DecisionTask.Agreement (fun b : Bool => some (if b then 1 else 0 : Nat)) :=
  fun agree => Nat.zero_ne_one (agree false true 0 1 rfl rfl)

-- With mixed inputs unanimity alone cannot exclude an invented value.
theorem mixed_inputs : vote.Unanimity (fun _ => some 2) ∧ ¬ vote.InputOrigin (fun _ => some 2) := by
  constructor
  · intro v same
    exact False.elim (Nat.zero_ne_one ((same false trivial).trans (same true trivial).symm))
  · intro valid
    obtain ⟨i, _, h⟩ := valid false 2 rfl
    cases i <;> cases h

end HarmoniaTests.Platform.DecisionTask
