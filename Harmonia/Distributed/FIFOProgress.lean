import Harmonia.Distributed.FIFO

/-! Infinite FIFO executions. An idle ideal step preserves the whole queue.
Reception fairness schedules the head task, independently of new arrivals. -/
namespace Harmonia.Distributed.FIFO.Progress
open Harmonia.Foundation
variable {α : Type}

/-- Allow arbitrary starting queues for continuations of finite executions. -/
structure QueueRun (α : Type) where
  queue : Nat → List α
  event : Nat → Option (Event α)
  legal : ∀ t, match event t with
    | none => queue (t+1) = queue t
    | some e => QueueStep (queue t) e (queue (t+1))

/-- Every suffix contains a disabled state or a receive action. -/
def ReceiveFair (r : QueueRun α) : Prop :=
  ∀ t, ∃ u ≥ t, r.queue u = [] ∨ ∃ x, r.event u = some (.deliver x)

/-- Number of deliveries strictly before a step. -/
def received (r : QueueRun α) : Nat → Nat
  | 0 => 0
  | t+1 => match r.event t with
    | some (.deliver _) => received r t + 1
    | _ => received r t

private theorem first_receive (r : QueueRun α) (f : ReceiveFair r)
    (t : Nat) (x : α) (xs : List α) (h : r.queue t = x :: xs) :
    ∃ u ≥ t, r.event u = some (.deliver x) ∧ received r u = received r t ∧
      ∃ ys, r.queue (u+1) = xs ++ ys := by
  obtain ⟨u, le, hu⟩ := f t
  suffices ∀ n t, u = t+n → ∀ zs, r.queue t = x :: (xs ++ zs) →
      ∃ v ≥ t, r.event v = some (.deliver x) ∧ received r v = received r t ∧
        ∃ ys, r.queue (v+1) = xs ++ ys by
    exact this (u-t) t (by omega) [] (by simpa using h)
  intro n
  induction n with
  | zero =>
    intro t eq zs ht
    rw [Nat.add_zero] at eq
    subst u
    rcases hu with he | ⟨a, ha⟩
    · simp [ht] at he
    · have s := r.legal t
      simp [ha, ht] at s
      generalize hv : r.queue (t+1) = v at s
      cases s
      exact ⟨t, Nat.le_refl _, ha, rfl, zs, hv⟩
  | succ n ih =>
    intro t eq zs ht
    have s := r.legal t
    have advance : (∃ ws, r.queue (t+1) = x :: (xs ++ ws)) →
        received r (t+1) = received r t → ∃ v ≥ t, r.event v = some (.deliver x) ∧
          received r v = received r t ∧ ∃ ys, r.queue (v+1) = xs ++ ys := by
      rintro ⟨ws, hw⟩ same
      obtain ⟨v, hv, a, b, c⟩ := ih (t+1) (by omega) ws hw
      exact ⟨v, Nat.le_of_succ_le hv, a, b.trans same, c⟩
    cases he : r.event t with
    | none =>
      simp [he, ht] at s
      exact advance ⟨zs, s⟩ (by simp [received, he])
    | some e =>
      simp [he, ht] at s
      generalize hv : r.queue (t+1) = v at s
      cases s with
      | deliver => exact ⟨t, Nat.le_refl _, he, rfl, zs, hv⟩
      | @accept _ a =>
        exact advance ⟨zs ++ [a], by simpa using hv⟩ (by simp [received, he])

/-- The finite list ahead of an occurrence shrinks at each first receive. -/
theorem queued_delivery (r : QueueRun α) (f : ReceiveFair r) (x : α)
    (front back : List α) (t : Nat) (h : r.queue t = front ++ x :: back) :
    ∃ u ≥ t, r.event u = some (.deliver x) ∧ received r u = received r t + front.length := by
  induction front generalizing t back with
  | nil =>
    obtain ⟨u, le, e, c, _⟩ := first_receive r f t x back h
    exact ⟨u, le, e, c⟩
  | cons y ys ih =>
    obtain ⟨v, le, e, c, zs, hv⟩ := first_receive r f t y (ys ++ x :: back) h
    obtain ⟨u, lu, d, count⟩ := ih (back ++ zs) (v+1) (by simpa using hv)
    exact ⟨u, by omega, d, by rw [count, received, e, List.length_cons]; simp [c]; omega⟩

/-- The delivery ordinal distinguishes even equal payloads. -/
theorem queue_delivery (r : QueueRun α) (f : ReceiveFair r) (t : Nat) (x : α)
    (h : r.event t = some (.accept x)) :
    ∃ u > t, r.event u = some (.deliver x) ∧
      received r u = received r t + (r.queue t).length := by
  have s := r.legal t
  simp [h] at s
  generalize hv : r.queue (t+1) = v at s
  generalize hq : r.queue t = q at s
  cases s
  rw [← hq] at hv
  obtain ⟨u, le, e, c⟩ := queued_delivery r f x (r.queue t) [] (t+1) hv
  exact ⟨u, le, e, by simpa [received, h, hq] using c⟩

private def prepend (r : QueueRun α) (q : List α) (e : Event α)
    (s : QueueStep q e (r.queue 0)) : QueueRun α where
  queue := fun t => Nat.casesOn t q r.queue
  event := fun t => Nat.casesOn t (some e) r.event
  legal := by intro t; cases t with
              | zero => exact s
              | succ n => exact r.legal n

private theorem drain (q : List α) :
    ∃ r : QueueRun α, r.queue 0 = q ∧ ∃ n, ∀ t ≥ n, r.queue t = [] := by
  induction q with
  | nil => exact ⟨⟨fun _ => [], fun _ => none, fun _ => rfl⟩, rfl, 0, fun _ _ => rfl⟩
  | cons x xs ih =>
    obtain ⟨r, eq, n, h⟩ := ih
    refine ⟨prepend r (x :: xs) (.deliver x) (by rw [eq]; constructor), rfl, n+1, ?_⟩
    intro t le
    cases t with
    | zero => omega
    | succ t => exact h t (by omega)

/-- Machine closure by replaying the prefix, draining and then idling. -/
theorem fair_extension {w : List (Unit × Event α)} {q z : List α}
    (h : Execution ideal z w q) :
    ∃ r : QueueRun α, r.queue 0 = z ∧ ReceiveFair r ∧
      ∀ i e, w[i]? = some e → r.event i = some e.2 := by
  induction h with
  | @nil start =>
    obtain ⟨r, eq, n, hn⟩ := drain start
    exact ⟨r, eq, fun t => ⟨t+n, by omega, .inl (hn _ (by omega))⟩, by simp⟩
  | @cons z a e m w q s _ ih =>
    obtain ⟨r, eq, f, matchTail⟩ := ih
    refine ⟨prepend r z e (by rw [eq]; exact s), rfl, ?_, ?_⟩
    · intro t
      obtain ⟨u, le, hu⟩ := f t
      exact ⟨u+1, by omega, hu⟩
    · intro i b hb
      cases i with
      | zero => cases Option.some.inj hb; rfl
      | succ i => exact matchTail i b hb

end Harmonia.Distributed.FIFO.Progress
