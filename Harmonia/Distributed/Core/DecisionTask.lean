namespace Harmonia.Distributed.Core

universe u v

/-- Inputs belong to participating voters, including those who later abstain.
The task fixes who must answer before any decisions are observed. -/
structure DecisionTask (P : Type u) (V : Type v) where
  input : P → V
  participates : P → Prop
  required : P → Prop
  deadline : Nat

namespace DecisionTask

variable {P : Type u} {V : Type v} (task : DecisionTask P V) (answer : P → Option V)

/-- Input-origin validity permits only values proposed by participating voters. -/
def InputOrigin : Prop :=
  ∀ i v, answer i = some v → ∃ j, task.participates j ∧ task.input j = v

/-- Unanimity alone leaves mixed inputs unconstrained. -/
def Unanimity : Prop :=
  ∀ v, (∀ j, task.participates j → task.input j = v) →
    ∀ i w, answer i = some w → w = v

theorem InputOrigin.unanimity {task : DecisionTask P V} {answer : P → Option V}
    (valid : task.InputOrigin answer) : task.Unanimity answer := by
  intro v same i w decided
  obtain ⟨j, voter, input⟩ := valid i w decided
  exact input.symm.trans (same j voter)

/-- Compare all actual answers, even from voters exempt from completion. -/
def Agreement : Prop :=
  ∀ i j v w, answer i = some v → answer j = some w → v = w

def Participation : Prop :=
  ∀ i v, answer i = some v → task.participates i

/-- The observation must be on time and cover a nonempty required set. -/
def BoundedCompletion (elapsed : Nat) (answer : P → Option V) : Prop :=
  (∃ i, task.required i) ∧ elapsed ≤ task.deadline ∧
    ∀ i, task.required i → ∃ v, answer i = some v

/-- The validity requirement here is input origin, which implies unanimity. -/
def Accepts (elapsed : Nat) (answer : P → Option V) : Prop :=
  task.InputOrigin answer ∧ Agreement answer ∧ task.Participation answer ∧
    task.BoundedCompletion elapsed answer

end DecisionTask
end Harmonia.Distributed.Core
