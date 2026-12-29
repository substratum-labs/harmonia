import Init

/-! Qualitative probability on infinite bit tapes. Only the null ideal of a
law is needed here. No numeric measure or countable closure is inferred. -/

namespace Harmonia.CS.Probability

abbrev Tape := Nat → Bool
abbrev Event := Tape → Prop

/-- The null events of a law form a proper ideal. -/
structure Law where
  null : Event → Prop
  empty : null (fun _ => False)
  smaller : ∀ {p q}, null q → (∀ t, p t → q t) → null p
  union : ∀ {p q}, null p → null q → null (fun t => p t ∨ q t)
  proper : ¬ null (fun _ => True)

/-- Outside a specified null event the property holds positively. -/
def AlmostSure (μ : Law) (p : Event) : Prop :=
  ∃ bad : Event, μ.null bad ∧ ∀ t, ¬ bad t → p t

variable {μ ν : Law} {p q : Event}

theorem AlmostSure.mono (h : AlmostSure μ p) (imp : ∀ t, p t → q t) :
    AlmostSure μ q := by
  obtain ⟨bad, ne, ok⟩ := h
  exact ⟨bad, ne, fun t ht => imp t (ok t ht)⟩

theorem AlmostSure.and (hp : AlmostSure μ p) (hq : AlmostSure μ q) :
    AlmostSure μ (fun t => p t ∧ q t) := by
  obtain ⟨a, ha, pa⟩ := hp
  obtain ⟨b, hb, qb⟩ := hq
  exact ⟨_, μ.union ha hb, fun t ht =>
    ⟨pa t (fun h => ht (.inl h)), qb t (fun h => ht (.inr h))⟩⟩

theorem almostSure_all (h : ∀ t, p t) : AlmostSure μ p :=
  ⟨_, μ.empty, fun t _ => h t⟩

theorem almostSure_finite (events : List Event)
    (h : ∀ e ∈ events, AlmostSure μ e) :
    AlmostSure μ (fun t => ∀ e ∈ events, e t) := by
  induction events with
  | nil => exact almostSure_all (by simp)
  | cons e es ih =>
    have tail := ih (fun a ha => h a (List.mem_cons_of_mem _ ha))
    apply ((h e (by simp)).and tail).mono
    intro t ht a ha
    rcases List.mem_cons.mp ha with rfl | mem
    · exact ht.1
    · exact ht.2 a mem

/-- Pull a target event back along a tape map preserving null preimages,
then reflect it into the desired source event. -/
theorem AlmostSure.transport (h : AlmostSure ν q) (f : Tape → Tape)
    (preimage : ∀ e, ν.null e → μ.null (fun t => e (f t)))
    (reflect : ∀ t, q (f t) → p t) : AlmostSure μ p := by
  obtain ⟨bad, ne, ok⟩ := h
  exact ⟨_, preimage bad ne, fun t ht => reflect t (ok _ ht)⟩

/-- Null ideal for uniform sampling of a nonempty list of tapes.
Repetitions change weights but leave the null events unchanged. -/
def uniform (xs : List Tape) (positive : xs ≠ []) : Law where
  null e := ∀ t ∈ xs, ¬ e t
  empty := fun _ _ h => h
  smaller := fun h sub t mem ht => h t mem (sub t ht)
  union := fun a b t mem h => h.elim (a t mem) (b t mem)
  proper := by
    intro h
    cases xs with
    | nil => exact positive rfl
    | cons t ts => exact h t (by simp) trivial

/-- For decidable observations, checking each support point suffices.
The decidability concerns the event, never equality of infinite tapes. -/
theorem uniform_iff [DecidablePred p] {xs : List Tape} {positive : xs ≠ []} :
    AlmostSure (uniform xs positive) p ↔ ∀ t ∈ xs, p t := by
  constructor
  · rintro ⟨_, ne, ok⟩ t mem
    exact ok t (ne t mem)
  · intro h
    exact ⟨fun t => ¬ p t, fun t mem no => no (h t mem),
      fun t ht => Decidable.byContradiction ht⟩

/-- The scheduler receives only the earlier bits, newest first. -/
abbrev Scheduler (A : Type) := List Bool → A

def past (t : Tape) : Nat → List Bool
  | 0 => []
  | n + 1 => t n :: past t n

variable {A R : Type}

def act (s : Scheduler A) (t : Tape) (n : Nat) : A := s (past t n)

theorem nonanticipating (s : Scheduler A) {t u : Tape} {n : Nat}
    (agree : ∀ i, i < n → t i = u i) : act s t n = act s u n := by
  apply congrArg s
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [past, past, agree n (Nat.lt_succ_self _), ih (fun i hi =>
      agree i (Nat.lt_succ_of_lt hi))]

/-- A system consumes the scheduled actions and the random tape. -/
abbrev System (A R : Type) := (Nat → A) → Tape → R

def Safe (sys : System A R) (safe : R → Prop) : Prop :=
  ∀ (s : Scheduler A) t, safe (sys (act s t) t)

/-- The scheduler is fixed before choosing the null exceptional set. -/
def AlmostSureProgress (μ : Law) (sys : System A R) (goal : R → Prop) : Prop :=
  ∀ s : Scheduler A, AlmostSure μ (fun t => goal (sys (act s t) t))

/-- Each source scheduler induces one target scheduler before sampling.
The coupling of tapes may depend on that scheduler. -/
theorem AlmostSureProgress.pullback {B S : Type} {src : System A R} {dst : System B S}
    {goal : R → Prop} {goal' : S → Prop} (h : AlmostSureProgress ν dst goal')
    (policy : Scheduler A → Scheduler B) (mapTape : Scheduler A → Tape → Tape)
    (preimage : ∀ s e, ν.null e → μ.null (fun t => e (mapTape s t)))
    (reflect : ∀ s t, goal' (dst (act (policy s) (mapTape s t)) (mapTape s t)) →
      goal (src (act s t) t)) : AlmostSureProgress μ src goal :=
  fun s => (h (policy s)).transport (mapTape s) (preimage s) (reflect s)

end Harmonia.CS.Probability
