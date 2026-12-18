import Harmonia.Distributed.History

/-! Single-writer registers with natural values. Reads have input `none`,
writes carry `some value` and acknowledge by echoing the value. -/
namespace Harmonia.Distributed.Register
open History

abbrev Operation := Op (Option Nat) Nat

/-- A single object and a single writer, with arbitrary readers. -/
def SWMR (xs : List Operation) :=
  WellFormed xs ∧ ∃ key writer : Nat, ∀ x ∈ xs,
    x.object = key ∧ (∀ v, x.input = some v → x.client = writer ∧ x.output = v)

/-- The sequential register specification. -/
def step (s : Nat) (_ : Nat) (i : Option Nat) (o t : Nat) :=
  match i with
  | none => o = s ∧ t = s
  | some v => o = v ∧ t = v

def Atomic (init : Nat) (xs : List Operation) := SWMR xs ∧ Linearizable step init xs

/-- No write overlaps the read. -/
def Quiet (xs : List Operation) (r : Operation) :=
  ∀ w ∈ xs, w.input ≠ none → Before w r ∨ Before r w

/-- The initial value if no write finished before invocation, or the value
of the latest such write. The writer's calls are ordered by real time. -/
def Latest (init : Nat) (xs : List Operation) (r : Operation) :=
  (r.output = init ∧ ∀ w ∈ xs, w.input ≠ none → ¬ Before w r) ∨
  ∃ w ∈ xs, w.input = some r.output ∧ Before w r ∧
    ∀ v ∈ xs, v.input ≠ none → Before v r → ¬ Before w v

/-- An overlapping write can also supply a regular read. -/
def Allowed (init : Nat) (xs : List Operation) (r : Operation) :=
  Latest init xs r ∨ ∃ w ∈ xs, w.input = some r.output ∧ ¬ Before w r ∧ ¬ Before r w

def Safe (init : Nat) (xs : List Operation) :=
  SWMR xs ∧ ∀ r ∈ xs, r.input = none → Quiet xs r → Latest init xs r

def Regular (init : Nat) (xs : List Operation) :=
  SWMR xs ∧ ∀ r ∈ xs, r.input = none → Allowed init xs r

variable {init : Nat} {xs : List Operation} {r : Operation}

theorem regular_safe (h : Regular init xs) : Safe init xs := by
  refine ⟨h.1, fun r hr read quiet => ?_⟩
  rcases h.2 r hr read with latest | ⟨w, hw, write, left, right⟩
  · exact latest
  · exact False.elim ((quiet w hw (by simp [write])).elim left right)

/-- Inspect the last write before a read in replay order. Removing the head
either leaves its source intact or exposes the head as its source. -/
theorem replay_allowed (valid : ∀ x ∈ xs, x.invoke < x.response) (ord : Extends Before xs) (legal : Replay step init xs)
    (hr : r ∈ xs) (read : r.input = none) : Allowed init xs r := by
  induction xs generalizing init with
  | nil => contradiction
  | cons x rest ih =>
    obtain ⟨t, move, tail⟩ := legal
    obtain ⟨first, ordered⟩ := List.pairwise_cons.mp ord
    rcases List.mem_cons.mp hr with eq | mem
    · subst x
      simp only [step, read] at move
      refine .inl (.inl ⟨move.1, fun w hw write => ?_⟩)
      rcases List.mem_cons.mp hw with eq | hw
      · exact False.elim (write (eq ▸ read))
      · exact first w hw
    rcases ih (fun y hy => valid y (List.mem_cons_of_mem _ hy)) ordered tail mem with (⟨val, prior⟩ | ⟨w, hw, write, early, last⟩) |
        ⟨w, hw, write, left, right⟩
    · cases hx : x.input with
      | none =>
        simp only [step, hx] at move
        refine .inl (.inl ⟨val.trans move.2, fun w hw write => ?_⟩)
        rcases List.mem_cons.mp hw with eq | hw
        · exact False.elim (write (eq ▸ hx))
        · exact prior w hw write
      | some v =>
        simp only [step, hx] at move
        have write : x.input = some r.output := by rw [val, move.2, hx]
        rcases Decidable.em (x.response < r.invoke) with early | early
        · refine .inl (.inr ⟨x, by simp, write, early, fun w hw isWrite before => ?_⟩)
          rcases List.mem_cons.mp hw with eq | hw
          · subst w
            have bounds := valid x (by simp)
            exact Nat.not_lt_of_ge (Nat.le_of_lt bounds)
          · exact False.elim (prior w hw isWrite before)
        · exact .inr ⟨x, by simp, write, early, first r mem⟩
    · refine .inl (.inr ⟨w, List.mem_cons_of_mem _ hw, write, early, fun v hv isWrite prev => ?_⟩)
      rcases List.mem_cons.mp hv with eq | hv
      · subst v
        exact first w hw
      · exact last v hv isWrite prev
    · exact .inr ⟨w, List.mem_cons_of_mem _ hw, write, left, right⟩

/-- Real-time replay constrains each read even when writes overlap it. -/
theorem atomic_regular (h : Atomic init xs) : Regular init xs := by
  obtain ⟨shape, wf, ys, p, ord, legal⟩ := h
  refine ⟨shape, fun r hr read => ?_⟩
  have result := replay_allowed (fun x hx => wf.1 x (p.mem_iff.mpr hx))
    ord legal (p.mem_iff.mp hr) read
  simpa only [Allowed, Latest, p.mem_iff] using result

/-- A single long write surrounds two disjoint read intervals. -/
def writeOne : Operation := ⟨0, 0, 0, 0, 5, some 1, 1⟩
def newRead : Operation := ⟨1, 1, 0, 1, 2, none, 1⟩
def oldRead : Operation := ⟨2, 2, 0, 3, 4, none, 0⟩
def strayRead : Operation := ⟨3, 1, 0, 1, 2, none, 7⟩

def garbage := [writeOne, strayRead]
def inversion := [writeOne, newRead, oldRead]

/-- Safety leaves an overlapping read unconstrained, including unwritten values. -/
theorem garbage_separation : Safe 0 garbage ∧ ¬ Regular 0 garbage := by
  constructor
  · constructor
    · refine ⟨?_, 0, 0, ?_⟩ <;>
        simp [WellFormed, Separate, garbage, writeOne, strayRead]
    · intro r hr read quiet
      rcases List.mem_cons.mp hr with eq | hr
      · subst r; contradiction
      · have eq := List.mem_singleton.mp hr
        subst r
        have q := quiet writeOne (by simp [garbage]) (by simp [writeOne])
        simp [Before, writeOne, strayRead] at q
  · intro h
    have bad := h.2 strayRead (by simp [garbage]) rfl
    simp [Allowed, Latest, garbage, strayRead, writeOne] at bad

/-- Once the state is one, a suffix containing only writes of one cannot
return zero. -/
theorem stable_one (legal : Replay step 1 xs)
    (writes : ∀ x ∈ xs, x.input = none ∨ x.input = some 1) (hr : r ∈ xs) :
    r.output = 1 := by
  induction xs with
  | nil => contradiction
  | cons x rest ih =>
    obtain ⟨t, move, tail⟩ := legal
    have both : x.output = 1 ∧ t = 1 := by
      rcases writes x (by simp) with hx | hx <;> simpa [step, hx] using move
    rw [both.2] at tail
    rcases List.mem_cons.mp hr with eq | mem
    · exact eq ▸ both.1
    · exact ih tail (fun y hy => writes y (List.mem_cons_of_mem _ hy)) mem

/-- The new read completes before the old read starts. Each is individually
regular, but no common legal order can explain both results. -/
theorem inversion_separation : Regular 0 inversion ∧ ¬ Atomic 0 inversion := by
  constructor
  · constructor
    · refine ⟨?_, 0, 0, ?_⟩ <;>
        simp [WellFormed, Separate, inversion, writeOne, newRead, oldRead]
    · intro r hr read
      simp only [inversion, List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with eq | eq | eq <;> subst r
      · contradiction
      · exact .inr ⟨writeOne, by simp [inversion], rfl, by unfold Before; decide, by unfold Before; decide⟩
      · refine .inl (.inl ⟨rfl, ?_⟩)
        simp [inversion, writeOne, newRead, oldRead, Before]
  · rintro ⟨_, _, ys, p, ord, legal⟩
    have hn : newRead ∈ ys := p.mem_iff.mp (by simp [inversion])
    have ho : oldRead ∈ ys := p.mem_iff.mp (by simp [inversion])
    cases ys with
    | nil => contradiction
    | cons x rest =>
      obtain ⟨t, move, tail⟩ := legal
      have hx : x ∈ inversion := p.mem_iff.mpr (by simp)
      simp only [inversion, List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with eq | eq | eq <;> subst x
      · simp [step, writeOne] at move
        rw [move] at tail
        have mem : oldRead ∈ rest := (List.mem_cons.mp ho).resolve_left (by
          intro e; have := congrArg Op.id e; contradiction)
        have bad := stable_one tail (fun y hy => by
          have h := p.mem_iff.mpr (List.mem_cons_of_mem _ hy)
          simp only [inversion, List.mem_cons, List.not_mem_nil, or_false] at h
          rcases h with e | e | e <;> subst y <;> simp [writeOne, newRead, oldRead]) mem
        contradiction
      · simp [step, newRead] at move
      · have mem : newRead ∈ rest := (List.mem_cons.mp hn).resolve_left (by
          intro e; have := congrArg Op.id e; contradiction)
        exact (List.pairwise_cons.mp ord).1 newRead mem (by unfold Before; decide)

end Harmonia.Distributed.Register
