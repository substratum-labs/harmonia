import Harmonia.Distributed.FIFO

/-! Progress after recovery. Fairness concerns actions on concrete states,
including the hidden network transitions. -/
namespace Harmonia.Distributed.FIFO.Progress
open Harmonia.Foundation
variable {α : Type}

/-- A full execution, retaining every hidden step. -/
structure Run (α : Type) where
  state : Nat → State α
  event : Nat → Option (Event (Packet α))
  start : state 0 = initial
  legal : ∀ t, Step (state t) (event t) (state (t+1))

def Stable (r : Run α) : Prop :=
  ∃ t, ∀ u ≥ t, (r.state u).txUp = true ∧ (r.state u).rxUp = true

/-- A retry transition. Duplicating the same pending packet can have
identical endpoints and supplies the same additional transmission. -/
def Attempt (r : Run α) (p : Packet α) (t : Nat) : Prop :=
  (r.state t).txUp = true ∧ p ∈ (r.state t).accepted ∧ r.event t = none ∧
    r.state (t+1) = { r.state t with pending := (r.state t).pending ++ [p] }

/-- An outstanding accepted packet eventually gets a retry or the task
becomes disabled by a sender outage or a durable delivery. -/
def RetryFair (r : Run α) : Prop :=
  ∀ t p, p ∈ (r.state t).accepted → ∃ u ≥ t,
    (r.state u).txUp = false ∨ p.seq < (r.state u).delivered.length ∨ Attempt r p u

/-- On each receiver-up suffix, a packet reaches the volatile stage or
its transmissions cease. This positive formulation gives a cutoff witness
in the finite-transmission case. -/
def LinkFair (r : Run α) : Prop :=
  ∀ t p, (∀ u ≥ t, (r.state u).rxUp = true) →
    (∃ u ≥ t, p ∈ (r.state u).stage) ∨ ∃ n ≥ t, ∀ u ≥ n, ¬ Attempt r p u

def Enabled (s : State α) (p : Packet α) : Prop :=
  s.rxUp = true ∧ p ∈ s.stage ∧ p.seq = s.delivered.length

/-- Every suffix contains a disabled state or a commit of this packet. -/
def CommitFair (r : Run α) : Prop :=
  ∀ t p, ∃ u ≥ t, ¬ Enabled (r.state u) p ∨ r.event u = some (.deliver p)

theorem reachable (r : Run α) (t : Nat) : Reachable concrete (r.state t) := by
  induction t with
  | zero => exact .init r.start
  | succ t ih => exact .step (a := ()) ih (r.legal t)

/-- Both durable histories grow by suffix extension, including across crashes. -/
theorem histories (r : Run α) {t u : Nat} (le : t ≤ u) :
    (r.state t).accepted <+: (r.state u).accepted ∧
    (r.state t).delivered <+: (r.state u).delivered := by
  induction le with
  | refl => exact ⟨⟨[], by simp⟩, ⟨[], by simp⟩⟩
  | @step u _ ih =>
    refine ⟨ih.1.trans ?_, ih.2.trans ?_⟩ <;>
      have s := r.legal u <;> generalize r.state (u+1) = v at s ⊢ <;>
      generalize r.event u = e at s <;> cases s <;> simp

private theorem keep {xs ys : List α} {i : Nat} {a : α}
    (h : xs <+: ys) (e : xs[i]? = some a) : ys[i]? = some a := by
  obtain ⟨zs, rfl⟩ := h
  obtain ⟨bound, _⟩ := List.getElem?_eq_some_iff.mp e
  rw [List.getElem?_append_left bound, e]

/-- With no receiver crash and no change of head, a staged head persists.
A discard can remove only an older sequence number. -/
private theorem persists {s v : State α} {e} {p : Packet α} (step : Step s e v)
    (h : Enabled s p) (up : v.rxUp = true) (same : p.seq = v.delivered.length) :
    Enabled v p := by
  refine ⟨up, ?_, same⟩
  obtain ⟨_, mem, next⟩ := h
  cases step with
  | receive => exact List.mem_append_left _ mem
  | commit => simp at same; exfalso; omega
  | rxCrash => contradiction
  | discard l b a _ eq old =>
    rw [eq, List.mem_append, List.mem_cons] at mem
    apply List.mem_append.mpr
    rcases mem with h | rfl | h
    · exact .inl h
    · exfalso; omega
    · exact .inr h
  | _ => exact mem

private theorem commit_progress (r : Run α) (fair : CommitFair r) (t : Nat)
    (up : ∀ u ≥ t, (r.state u).rxUp = true) (p : Packet α)
    (head : p.seq ≤ (r.state t).delivered.length) (stage : p ∈ (r.state t).stage) :
    ∃ u ≥ t, p.seq < (r.state u).delivered.length := by
  obtain ⟨u, le, hu⟩ := fair t p
  have lower := (histories r le).2.length_le
  by_cases done : p.seq < (r.state u).delivered.length
  · exact ⟨u, le, done⟩
  have active : ∀ v, t ≤ v → v ≤ u → Enabled (r.state v) p := by
    intro v tv vu
    induction tv with
    | refl => exact ⟨up _ (Nat.le_refl _), stage, by omega⟩
    | @step v tv ih =>
      have a := (histories r vu).2.length_le
      have b := (histories r (Nat.le.step tv)).2.length_le
      exact persists (r.legal v) (ih (by omega)) (up (v+1) (Nat.le.step tv)) (by omega)
  rcases hu with off | act
  · exact False.elim (off (active u le (Nat.le_refl _)))
  · have s := r.legal u
    rw [act] at s
    refine ⟨u+1, by omega, ?_⟩
    generalize r.state (u+1) = w at s ⊢
    cases s
    simp
    omega

private theorem advance (r : Run α) (retry : RetryFair r) (link : LinkFair r)
    (commit : CommitFair r) (t : Nat)
    (up : ∀ u ≥ t, (r.state u).txUp = true ∧ (r.state u).rxUp = true)
    (p : Packet α) (mem : p ∈ (r.state t).accepted)
    (head : p.seq ≤ (r.state t).delivered.length) :
    ∃ u ≥ t, p.seq < (r.state u).delivered.length := by
  rcases link t p (fun u le => (up u le).2) with ⟨v, le, stage⟩ | ⟨n, le, stop⟩
  · obtain ⟨u, vu, done⟩ := commit_progress r commit v
      (fun u vu => (up u (Nat.le_trans le vu)).2) p
      (Nat.le_trans head (histories r le).2.length_le) stage
    exact ⟨u, Nat.le_trans le vu, done⟩
  · obtain ⟨u, nu, down | done | act⟩ := retry n p ((histories r le).1.subset mem)
    · simp [(up u (Nat.le_trans le nu)).1] at down
    · exact ⟨u, Nat.le_trans le nu, done⟩
    · exact False.elim (stop u nu act)

/-- Fresh accepts use the old length as their permanent sequence number. -/
theorem sequence_index {s : State α} (h : Reachable concrete s) :
    ∀ i (hi : i < s.accepted.length), (s.accepted[i]).seq = i := by
  induction h with
  | init h =>
    change _ = initial at h
    subst_vars
    simp [initial]
  | @step s a e v _ step ih =>
    change Step s e v at step
    cases step with
    | accept x _ =>
      intro i hi
      simp only [List.length_append, List.length_cons, List.length_nil] at hi
      by_cases lt : i < s.accepted.length
      · rw [List.getElem_append_left lt]
        exact ih i lt
      · have eq : i = s.accepted.length := by omega
        subst i
        simp
    | _ => exact ih

/-- Induct on the requested prefix length. Later accepts never change
the packet at an earlier position. -/
theorem prefix_progress (r : Run α) (stable : Stable r) (retry : RetryFair r)
    (link : LinkFair r) (commit : CommitFair r) (t n : Nat)
    (bound : n ≤ (r.state t).accepted.length) :
    ∃ u ≥ t, n ≤ (r.state u).delivered.length := by
  induction n with
  | zero => exact ⟨t, Nat.le_refl _, Nat.zero_le _⟩
  | succ n ih =>
    obtain ⟨v, tv, hv⟩ := ih (by omega)
    obtain ⟨b, up⟩ := stable
    let m := max v b
    have vm : v ≤ m := Nat.le_max_left _ _
    have tm := Nat.le_trans tv vm
    let p := (r.state t).accepted[n]'bound
    have mem : p ∈ (r.state t).accepted := List.getElem_mem _
    have seq : p.seq = n := sequence_index (reachable r t) n bound
    obtain ⟨u, mu, done⟩ := advance r retry link commit m
      (fun u le => up u (by unfold m at le; omega)) p ((histories r tm).1.subset mem)
      (by rw [seq]; exact Nat.le_trans hv (histories r vm).2.length_le)
    exact ⟨u, Nat.le_trans tm mu, by omega⟩

/-- Delivery of the exact accepted occurrence, by durable prefix safety. -/
theorem eventual_delivery (r : Run α) (stable : Stable r) (retry : RetryFair r)
    (link : LinkFair r) (commit : CommitFair r) (t i : Nat) (p : Packet α)
    (h : (r.state t).accepted[i]? = some p) :
    ∃ u ≥ t, (r.state u).delivered[i]? = some p := by
  obtain ⟨bound, _⟩ := List.getElem?_eq_some_iff.mp h
  obtain ⟨u, le, len⟩ := prefix_progress r stable retry link commit t (i+1) bound
  have e := keep (histories r le).1 h
  obtain ⟨q, eq⟩ := delivered_prefix (reachable r u)
  rw [← eq, List.getElem?_append_left (show i < _ from len)] at e
  exact ⟨u, le, e⟩

private def lossState (x : α) : Nat → State α
  | 0 => initial
  | n+1 => ⟨[⟨0,x⟩], [], if n % 2 = 0 then [⟨0,x⟩] else [], [], true, true⟩

private def lossRun (x : α) : Run α where
  state := lossState x
  event := fun t => if t = 0 then some (.accept ⟨0,x⟩) else none
  start := rfl
  legal := by
    intro t
    cases t with
    | zero => exact Step.accept x rfl
    | succ n =>
      by_cases even : n % 2 = 0
      · have odd : (n+1) % 2 ≠ 0 := by omega
        simp [lossState, even, odd]
        exact Step.drop [] [] ⟨0,x⟩ rfl
      · have next : (n+1) % 2 = 0 := by omega
        simp [lossState, even, next]
        exact Step.retry ⟨0,x⟩ rfl (by simp)

/-- Endless alternating drops and retries preserve safety and both local
fairness conditions while violating the link assumption. -/
theorem endless_loss (x : α) : ∃ r : Run α, Stable r ∧ RetryFair r ∧ CommitFair r ∧
    ¬ LinkFair r ∧ (r.state 1).accepted = [⟨0,x⟩] ∧
    ∀ t, (r.state t).delivered = [] := by
  let r := lossRun x
  have up : ∀ t, (r.state t).txUp = true ∧ (r.state t).rxUp = true := by
    intro t; cases t <;> exact ⟨rfl, rfl⟩
  have empty : ∀ t, (r.state t).stage = [] := by intro t; cases t <;> rfl
  have repeatAttempt : ∀ t, ∃ u ≥ t, Attempt r ⟨0,x⟩ u := by
    intro t
    refine ⟨2*t+1+1, by omega, ?_⟩
    have b : (2*t+1+1) % 2 = 0 := by omega
    simp [Attempt, r, lossRun, lossState, b]
  refine ⟨r, ⟨0, fun t _ => up t⟩, ?_, ?_, ?_, rfl, by intro t; cases t <;> rfl⟩
  · intro t p mem
    have eq : p = ⟨0,x⟩ := by
      cases t with
      | zero => cases mem
      | succ => exact List.mem_singleton.mp mem
    subst p
    obtain ⟨u, le, act⟩ := repeatAttempt t
    exact ⟨u, le, .inr (.inr act)⟩
  · intro t p
    exact ⟨t, Nat.le_refl _, .inl (by simp [Enabled, empty])⟩
  · intro link
    rcases link 0 ⟨0,x⟩ (fun u _ => (up u).2) with ⟨u, _, mem⟩ | ⟨n, _, stop⟩
    · simp [empty] at mem
    · obtain ⟨u, le, act⟩ := repeatAttempt n
      exact stop u le act

end Harmonia.Distributed.FIFO.Progress
