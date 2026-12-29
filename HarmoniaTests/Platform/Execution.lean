import Harmonia.CS.Behavior

namespace HarmoniaTests.Platform.Execution

open Harmonia.Foundation Harmonia.Models

variable {S A O V : Type} {T : TransitionSystem S A O} {s t : S} {xs : List (A × O)}

example : Execution T s xs t ↔
    ∃ h : History S A O, h.Every T.step ∧ h.first = s ∧ h.labels = xs ∧ h.last = t :=
  execution_iff_history

example : T.init s ∧ Execution T s xs t ↔
    ∃ h : History S A O, h.Valid T ∧ h.first = s ∧ h.labels = xs ∧ h.last = t :=
  initialized_iff_history

example (p : O → Option V) (w : List V) :
    VisibleTrace T p w ↔
      ∃ h : History S A O, h.Valid T ∧ projectedObservations p h.labels = w :=
  visibleTrace_iff_history

-- An empty execution still needs an initial state to produce an empty trace.
example (empty : ∀ s, ¬ T.init s) (p : O → Option V) : ¬ VisibleTrace T p [] := by
  intro trace
  obtain ⟨h, ok, _⟩ := visibleTrace_iff_history.mp trace
  exact empty h.first ok.1

-- Matching endpoints and labels cannot validate a particular intermediate state.
def flip : TransitionSystem Bool Unit Unit where
  init b := b = false
  step b _ _ t := t = !b

def skipped : History Bool Unit Unit :=
  .cons false () () (.cons false () () (.nil false))

example : Execution flip skipped.first skipped.labels skipped.last ∧ ¬ skipped.Valid flip :=
  ⟨.cons rfl (.cons rfl .nil), fun ok => Bool.noConfusion ok.2.1⟩

end HarmoniaTests.Platform.Execution
