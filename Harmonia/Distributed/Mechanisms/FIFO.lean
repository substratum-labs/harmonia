import Harmonia.Distributed.FIFO.Service
import Harmonia.Distributed.Mechanisms.Service

namespace Harmonia.Distributed.FIFO

open Foundation

variable {α : Type}

def acceptedItems (w : List (Event α)) : List α :=
  w.filterMap fun | .accept x => some x | .deliver _ => none

def deliveredItems (w : List (Event α)) : List α :=
  w.filterMap fun | .accept _ => none | .deliver x => some x

/-- The final queue accounts for exactly the undelivered suffix. -/
theorem queue_balance {q r : List α} {xs : List (Unit × Event α)}
    (path : Execution ideal q xs r) :
    deliveredItems (observations xs) ++ r = q ++ acceptedItems (observations xs) := by
  induction path with
  | nil => simp [observations, deliveredItems, acceptedItems]
  | cons step _ ih =>
    change QueueStep _ _ _ at step
    cases step with
    | accept =>
      simpa [observations, deliveredItems, acceptedItems, List.append_assoc] using ih
    | deliver =>
      simp [observations, deliveredItems, acceptedItems] at ih ⊢
      exact ih

theorem ideal_delivery_prefix {w : List (Event α)} (trace : contract w) :
    deliveredItems w <+: acceptedItems w := by
  obtain ⟨q, xs, r, start, path, rfl⟩ := trace
  change q = [] at start
  subst q
  rw [projectedObservations_some]
  exact ⟨r, (queue_balance path).trans (List.nil_append _)⟩

end Harmonia.Distributed.FIFO
