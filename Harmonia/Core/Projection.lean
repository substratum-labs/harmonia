import Harmonia.Core.Execution
namespace Harmonia.Foundation

/-- Erase hidden observations, retaining visible values in execution order. -/
def projectedObservations (p : O → Option V) (xs : List (A × O)) : List V :=
  (observations xs).filterMap p

theorem projectedObservations_nil (p : O → Option V) :
    projectedObservations (A := A) p [] = [] := rfl

theorem projectedObservations_singleton (p : O → Option V) (a : A) (o : O) :
    projectedObservations p [(a, o)] = (p o).toList := by
  simp [projectedObservations, observations, List.filterMap_cons]
  cases p o <;> rfl

theorem projectedObservations_append (p : O → Option V) (xs ys : List (A × O)) :
    projectedObservations p (xs ++ ys) =
      projectedObservations p xs ++ projectedObservations p ys := by
  rw [projectedObservations, observations_append, List.filterMap_append]
  rfl

theorem projectedObservations_cons (p : O → Option V) (x : A × O) (xs : List (A × O)) :
    projectedObservations p (x :: xs) = (p x.2).toList ++ projectedObservations p xs := by
  exact (projectedObservations_append p [x] xs).trans
    (congrArg (· ++ projectedObservations p xs) (projectedObservations_singleton p x.1 x.2))

theorem projectedObservations_some (xs : List (A × O)) :
    projectedObservations some xs = observations xs := by
  simp [projectedObservations]

/-- A finite visible word witnessed by an initialized execution. -/
def VisibleTrace (T : TransitionSystem S A O) (p : O → Option V) (w : List V) : Prop :=
  ∃ s xs t, T.init s ∧ Execution T s xs t ∧ projectedObservations p xs = w

end Harmonia.Foundation
