import Init

namespace Harmonia.Distributed.Timing

/-- Physical time ranges over all natural ticks. Multiple deliveries of a
single send are allowed, including out-of-order copies. -/
structure Heartbeats where
  send : Nat → Prop
  receive : Nat → Nat → Prop
  causal : ∀ s r, receive s r → send s ∧ s ≤ r

/-- Every closed interval of width gap after stabilization contains a send.
One timely copy suffices. Earlier sends have no delivery deadline. -/
def Stabilizes (h : Heartbeats) (gap delay : Nat) : Prop :=
  ∃ start, (∀ t ≥ start, ∃ s, t ≤ s ∧ s ≤ t + gap ∧ h.send s) ∧
    (∀ s ≥ start, h.send s → ∃ r, h.receive s r ∧ r ≤ s + delay)

/-- Absolute error at each reading. The clock may be corrected backwards. -/
def Bounded (clock : Nat → Nat) (error : Nat) : Prop :=
  ∀ t, clock t ≤ t + error ∧ t ≤ clock t + error

/-- The detector retains the greatest local receipt reading so far.
It suspects initially and expires a reading only strictly past its deadline. -/
def Suspect (h : Heartbeats) (clock : Nat → Nat) (timeout now : Nat) : Prop :=
  ∀ s r, h.receive s r → r ≤ now → clock r + timeout < clock now

/-- Both the receipt and observation readings can contribute clock error. -/
def threshold (gap delay error : Nat) := gap + delay + 2 * error

variable {h : Heartbeats} {c : Nat → Nat} {g d e last : Nat}

/-- The timeout uses known bounds only. The unknown stabilization tick
appears in the proof of convergence. -/
theorem eventual_accuracy (sync : Stabilizes h g d) (err : Bounded c e) :
    ∃ t, ∀ u ≥ t, ¬ Suspect h c (threshold g d e) u := by
  obtain ⟨start, sends, timely⟩ := sync
  refine ⟨start + g + d, ?_⟩
  intro u hu suspect
  obtain ⟨s, lo, hi, sent⟩ := sends (u - (g + d)) (by omega)
  obtain ⟨r, received, bound⟩ := timely s (by omega) sent
  have order := (h.causal s r received).2
  have expired := suspect s r received (by omega)
  have := (err r).2
  have upper := (err u).1
  unfold threshold at expired
  omega

/-- Observations may skip physical ticks or repeat them. Divergence means
that every fixed physical deadline is eventually behind the observer. -/
def Diverges (observe : Nat → Nat) : Prop :=
  ∀ deadline, ∃ n, ∀ m ≥ n, deadline ≤ observe m

/-- Transport either detector guarantee to an unbounded observation run. -/
theorem along_observations {observe : Nat → Nat} {P : Nat → Prop}
    (time : Diverges observe) (stable : ∃ t, ∀ u ≥ t, P u) :
    ∃ n, ∀ m ≥ n, P (observe m) := by
  obtain ⟨t, h⟩ := stable
  obtain ⟨n, later⟩ := time t
  exact ⟨n, fun m hm => h _ (later m hm)⟩

/-- A bound on all receipts includes delayed copies of pre-failure sends.
No receipt is required if the sender failed before sending. -/
theorem eventual_suspicion (err : Bounded c e)
    (stop : ∀ s r, h.receive s r → r ≤ last) (timeout : Nat) :
    ∃ t, ∀ u ≥ t, Suspect h c timeout u := by
  refine ⟨last + timeout + 2 * e + 1, ?_⟩
  intro u hu s r received _
  have := stop s r received
  have upper := (err r).1
  have lower := (err u).2
  omega

/-- A stopped sender has finitely many possible send ticks. Each may
have its own unknown cutoff for late copies. -/
theorem after_failure (err : Bounded c e) (failure : Nat)
    (halt : ∀ s, h.send s → s < failure)
    (drain : ∀ s, ∃ endTime, ∀ r, h.receive s r → r ≤ endTime)
    (timeout : Nat) : ∃ t, ∀ u ≥ t, Suspect h c timeout u := by
  have finite : ∀ n, ∃ k, ∀ s < n, ∀ r, h.receive s r → r ≤ k := by
    intro n
    induction n with
    | zero => exact ⟨0, fun s hs => by omega⟩
    | succ n ih =>
      obtain ⟨k, old⟩ := ih
      obtain ⟨l, bound⟩ := drain n
      refine ⟨max k l, ?_⟩
      intro s hs r hr
      by_cases eq : s = n
      · subst s
        exact Nat.le_trans (bound r hr) (Nat.le_max_right _ _)
      · exact Nat.le_trans (old s (by omega) r hr) (Nat.le_max_left _ _)
  obtain ⟨k, bound⟩ := finite failure
  exact eventual_suspicion (last := k) err
    (fun s r hr => bound s (halt s (h.causal s r hr).1) r hr) timeout

/-- A strict margin between inclusive local windows orders the corresponding
physical events, even on different clocks. -/
theorem windows_ordered {a b : Nat → Nat} {ea eb s t finish start : Nat}
    (ha : Bounded a ea) (hb : Bounded b eb)
    (x : a s ≤ finish) (y : start ≤ b t) (margin : finish + ea + eb < start) :
    s < t := by
  have := (ha s).2
  have upper := (hb t).1
  omega

/-- Instantaneous delivery every fourth tick. -/
def periodic : Heartbeats where
  send s := s % 4 = 0
  receive s r := s % 4 = 0 ∧ s = r
  causal _ _ hr := ⟨hr.1, Nat.le_of_eq hr.2⟩

theorem periodic_bounds : Stabilizes periodic 3 0 := by
  refine ⟨0, ?_, fun s _ hs => ⟨s, ⟨hs, rfl⟩, Nat.le_refl _⟩⟩
  intro t _
  refine ⟨(t + 3) / 4 * 4, ?_, ?_, ?_⟩
  · omega
  · omega
  · exact Nat.mul_mod_left _ _

/-- A one-tick reduction causes false suspicions arbitrarily late. -/
theorem recurring_suspicion (n : Nat) : Suspect periodic id 2 (4 * n + 3) := by
  intro s r hr le
  change s % 4 = 0 ∧ s = r at hr
  change r + 2 < 4 * n + 3
  omega

theorem short_timeout : Suspect periodic id 2 3 := recurring_suspicion 0

end Harmonia.Distributed.Timing
