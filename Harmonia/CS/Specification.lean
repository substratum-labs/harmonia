import Harmonia.Core.Invariant
import Harmonia.CS.Execution.History

namespace Harmonia.Verification

open Foundation Models

variable {S A O : Type} (T : TransitionSystem S A O)
  (P : S → Prop) (Q : S → A → O → S → Prop)

/-- Includes every initial state, even when it has no outgoing steps. -/
def StateSafe := ∀ s, Reachable T s → P s

/-- Quantifies over all legal labels at each reachable source. -/
def EdgeSafe := ∀ s a o t, Reachable T s → T.step s a o t → Q s a o t

/-- Lift reachable edge safety to each occurrence in an initialized history. -/
theorem every_of_safe (safe : EdgeSafe T Q) (h : History S A O) (ok : h.Valid T) :
    h.Every Q := by
  obtain ⟨start, steps⟩ := ok
  have reach : Reachable T h.first := .init start
  clear start
  induction h with
  | nil => trivial
  | cons _ _ _ _ ih =>
    exact ⟨safe _ _ _ _ reach steps.1, ih steps.2 (.step reach steps.1)⟩

/-- State safety along a history includes both endpoints. -/
theorem always_of_safe (safe : StateSafe T P) (h : History S A O) (ok : h.Valid T) :
    h.Always P :=
  ⟨safe _ (.init ok.1), every_of_safe T (fun _ _ _ t => P t)
    (fun _ _ _ _ r step => safe _ (.step r step)) h ok⟩

end Harmonia.Verification
