import Init

namespace Harmonia.Distributed.CommitProgress

/-- One transaction with two participants indexed by Bool. Each tick may
offer several independent tasks. A task reads the state before the tick.
An unavailable coordinator cannot collect votes or broadcast a decision. -/
structure Schedule where
  vote : Bool → Nat → Prop
  collect : Bool → Nat → Prop
  decide : Nat → Prop
  deliver : Bool → Nat → Prop
  alive : Nat → Prop

/-- A durable bit, initially clear, set by the first enabled scheduled step.
Repeated opportunities model idempotent processing. -/
def Latched (step : Nat → Prop) (t : Nat) := ∃ k < t, step k

theorem latch_step (step : Nat → Prop) (t : Nat) :
    Latched step (t+1) ↔ Latched step t ∨ step t := by
  constructor
  · rintro ⟨k, hk, h⟩
    by_cases eq : k = t
    · exact .inr (eq ▸ h)
    · exact .inl ⟨k, by omega, h⟩
  · rintro (⟨k, hk, h⟩ | h)
    · exact ⟨k, by omega, h⟩
    · exact ⟨t, by omega, h⟩

/-- Each participant has a fixed input vote. A yes voter becomes prepared
when it sends its vote and cannot unilaterally abort. -/
def Voted (r : Schedule) (v : Bool → Bool) (i : Bool) (t : Nat) (b : Bool) :=
  Latched (fun k => r.vote i k ∧ v i = b) t

def Prepared (r : Schedule) (v : Bool → Bool) (i : Bool) (t : Nat) :=
  Voted r v i t true

/-- Reliable vote processing requires both a pending vote and a live receiver. -/
def Collected (r : Schedule) (v : Bool → Bool) (i : Bool) (t : Nat) (b : Bool) :=
  Latched (fun k => r.collect i k ∧ r.alive k ∧ Voted r v i k b) t

/-- The coordinator waits for both messages and broadcasts their conjunction.
A broadcast remains available even if the coordinator subsequently fails. -/
def Broadcast (r : Schedule) (v : Bool → Bool) (t : Nat) (b : Bool) :=
  Latched (fun k => r.decide k ∧ r.alive k ∧ ∃ x y,
    Collected r v false k x ∧ Collected r v true k y ∧ (x && y) = b) t

/-- Participant learning is a separate network step after the broadcast. -/
def Outcome (r : Schedule) (v : Bool → Bool) (i : Bool) (t : Nat) (b : Bool) :=
  Latched (fun k => r.deliver i k ∧ Broadcast r v k b) t

/-- The terminal bit is determined by the two inputs on every schedule. -/
theorem outcome_valid {r : Schedule} {v : Bool → Bool} {i b : Bool} {t : Nat}
    (h : Outcome r v i t b) : (v false && v true) = b := by
  obtain ⟨_, _, _, _, _, _, _, x, y, left, right, result⟩ := h
  obtain ⟨_, _, _, _, _, _, _, hx⟩ := left
  obtain ⟨_, _, _, _, _, _, _, hy⟩ := right
  exact hx.symm ▸ hy.symm ▸ result

def Recurs (task : Nat → Prop) := ∀ t, ∃ k ≥ t, task k

/-- Fairness concerns opportunities only. No vote, decision, or outcome
is assumed to have been produced. -/
structure Fair (r : Schedule) : Prop where
  votes : ∀ i, Recurs (r.vote i)
  inbound : ∀ i, Recurs (r.collect i)
  coordinator : Recurs r.decide
  outbound : ∀ i, Recurs (r.deliver i)

def Survives (r : Schedule) := ∀ k, r.alive k

variable (r : Schedule) (v : Bool → Bool)

private theorem collect_progress (fair : Fair r) (up : Survives r) (i : Bool) :
    ∃ t, ∀ u ≥ t, Collected r v i u (v i) := by
  obtain ⟨a, _, ha⟩ := fair.votes i 0
  obtain ⟨b, hb, recv⟩ := fair.inbound i (a+1)
  exact ⟨b+1, fun _ hu => ⟨b, hu, recv, up b, a, hb, ha, rfl⟩⟩

/-- Scheduling first transfers the votes to the coordinator, then a decision
to both participants. All later states retain the same terminal outcome. -/
theorem termination (fair : Fair r) (up : Survives r) :
    ∃ t, ∀ u ≥ t, ∀ i, Outcome r v i u (v false && v true) := by
  obtain ⟨a, left⟩ := collect_progress r v fair up false
  obtain ⟨b, right⟩ := collect_progress r v fair up true
  obtain ⟨k, hk, scheduled⟩ := fair.coordinator (max a b)
  have sent : ∀ u > k, Broadcast r v u (v false && v true) := by
    intro u hu
    exact ⟨k, hu, scheduled, up k, _, _, left k (by omega), right k (by omega), rfl⟩
  obtain ⟨p, hp, first⟩ := fair.outbound false (k+1)
  obtain ⟨q, hq, second⟩ := fair.outbound true (k+1)
  refine ⟨max p q + 1, ?_⟩
  intro u hu i
  cases i
  · exact ⟨p, by omega, first, sent p hp⟩
  · exact ⟨q, by omega, second, sent q hq⟩

/-- Both participants vote at tick zero and both votes arrive at tick one.
The coordinator crashes just before its first possible decision. -/
def interrupted : Schedule where
  vote _ _ := True
  collect _ _ := True
  decide _ := True
  deliver _ _ := True
  alive k := k < 2

theorem interrupted_fair : Fair interrupted :=
  ⟨fun _ t => ⟨t, Nat.le_refl _, trivial⟩, fun _ t => ⟨t, Nat.le_refl _, trivial⟩,
   fun t => ⟨t, Nat.le_refl _, trivial⟩, fun _ t => ⟨t, Nat.le_refl _, trivial⟩⟩

theorem interrupted_collected (i : Bool) :
    Collected interrupted (fun _ => true) i 2 true :=
  ⟨1, by decide, trivial, (show 1 < 2 by decide), 0, by decide, trivial, rfl⟩

theorem interrupted_waits (t : Nat) (i b : Bool) :
    ¬ Outcome interrupted (fun _ => true) i t b := by
  rintro ⟨_, _, _, k, _, _, alive, _, _, left, _⟩
  obtain ⟨j, hj, _, _, a, ha, _⟩ := left
  change k < 2 at alive
  omega

/-- Even recurring task opportunities and unanimous preparation cannot
force termination without coordinator availability. -/
theorem blocking : ∃ s : Schedule, Fair s ∧ (∃ t, ∀ i, Prepared s (fun _ => true) i t) ∧
    (∀ t i b, ¬ Outcome s (fun _ => true) i t b) :=
  ⟨interrupted, interrupted_fair, ⟨1, fun _ => ⟨0, by decide, trivial, rfl⟩⟩,
    interrupted_waits⟩

end Harmonia.Distributed.CommitProgress
