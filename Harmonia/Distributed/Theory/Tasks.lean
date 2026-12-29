import Harmonia.Distributed.Core.DecisionTask

namespace Harmonia.Distributed.Core.DecisionTask

/-- A nonempty required set supplies a decision. Its source may be a different
participant, and every other actual answer agrees with that input. -/
theorem Accepts.common_input {task : DecisionTask P V} {elapsed : Nat} {answer : P → Option V}
    (ok : task.Accepts elapsed answer) :
    ∃ j, task.participates j ∧ (∀ i, task.required i → answer i = some (task.input j)) ∧
      ∀ i v, answer i = some v → v = task.input j := by
  obtain ⟨valid, agree, _, ⟨⟨k, required⟩, _, complete⟩⟩ := ok
  obtain ⟨v, decided⟩ := complete k required
  obtain ⟨j, voter, rfl⟩ := valid k v decided
  refine ⟨j, voter, ?_, fun i w d => agree i k w _ d decided⟩
  intro i req
  obtain ⟨w, d⟩ := complete i req
  exact d.trans (congrArg some (agree i k w _ d decided))

end Harmonia.Distributed.Core.DecisionTask
