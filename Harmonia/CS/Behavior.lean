import Harmonia.CS.Execution
import Harmonia.CS.Projection

namespace Harmonia.Foundation

open Models

/-- Project the labels of one initialized history, retaining their order. -/
theorem visibleTrace_iff_history {S A O : Type} {T : TransitionSystem S A O}
    {p : O → Option V} {w : List V} :
    VisibleTrace T p w ↔
      ∃ h : History S A O, h.Valid T ∧ projectedObservations p h.labels = w := by
  constructor
  · rintro ⟨s, xs, t, start, path, visible⟩
    obtain ⟨h, valid, rfl, rfl, rfl⟩ := initialized_iff_history.mp ⟨start, path⟩
    exact ⟨h, valid, visible⟩
  · rintro ⟨h, valid, visible⟩
    exact ⟨h.first, h.labels, h.last, valid.1, History.execution valid.2, visible⟩

end Harmonia.Foundation
