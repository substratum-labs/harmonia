import Harmonia.Theorems.Causal

/-! Causal cuts and rankings of a finite trace. Rankings may have gaps.
These order properties alone do not guarantee executable schedules. -/

namespace Harmonia.Causal

variable (t : Trace)

/-- A cut contains the causal predecessors of every event it contains. -/
def Cut (C : Event → Prop) :=
  ∀ ⦃i j⦄, HappensBefore t i j → C j → C i

/-- An injective ranking of trace events that respects causality. -/
def Linearization (rank : Event → Nat) :=
  (∀ i ∈ t.events, ∀ j ∈ t.events, rank i = rank j → i = j) ∧
  ∀ ⦃i j⦄, HappensBefore t i j → rank i < rank j

/-- Membership on the trace is determined by a strict rank threshold. -/
def Initial (C : Event → Prop) (rank : Event → Nat) (k : Nat) :=
  ∀ i ∈ t.events, C i ↔ rank i < k

private def bound : List Nat → Nat
  | [] => 0
  | i :: is => max (i+1) (bound is)

private theorem lt_bound {i : Nat} {xs : List Nat} (h : i ∈ xs) : i < bound xs := by
  induction xs with
  | nil => contradiction
  | cons x xs ih =>
    rw [List.mem_cons] at h
    rw [bound]
    rcases h with rfl | h
    · exact Nat.le_max_left ..
    · exact Nat.lt_of_lt_of_le (ih h) (Nat.le_max_right ..)

/-- Stable partition: keep the old order inside the cut and in its complement. -/
private def place (C : Event → Prop) [DecidablePred C] (i : Event) :=
  if C i then i else bound t.events + i

theorem cut_iff_initial (C : Event → Prop) [DecidablePred C] :
    Cut t C ↔ ∃ rank k, Linearization t rank ∧ Initial t C rank k := by
  constructor
  · intro cut
    refine ⟨place t C, bound t.events, ⟨?_, ?_⟩, ?_⟩
    · intro i hi j hj eq
      have bi := lt_bound hi
      have bj := lt_bound hj
      unfold place at eq
      split at eq <;> split at eq
      · exact eq
      · exact False.elim ((Nat.ne_of_lt (Nat.lt_of_lt_of_le bi (Nat.le_add_right _ j))) eq)
      · exact False.elim ((Nat.ne_of_lt (Nat.lt_of_lt_of_le bj (Nat.le_add_right _ i))) eq.symm)
      · exact Nat.add_left_cancel eq
    · intro i j hb
      have bi := lt_bound (happensBefore_source hb)
      have ij := happensBefore_forward hb
      by_cases cj : C j
      · simpa only [place, ite_eq_left cj, ite_eq_left (cut hb cj)] using ij
      · unfold place
        rw [ite_eq_right cj]
        split
        · exact Nat.lt_of_lt_of_le bi (Nat.le_add_right _ j)
        · exact Nat.add_lt_add_left ij _
    · intro i hi
      have bi := lt_bound hi
      by_cases ci : C i
      · simp [place, ci, bi]
      · simp [place, ci]
  · rintro ⟨r, k, lin, init⟩ i j hb hj
    exact (init i (happensBefore_source hb)).mpr
      (Nat.lt_trans (lin.2 hb) ((init j (happensBefore_target hb)).mp hj))

theorem happensBefore_iff_all_cuts {i j : Event} (ne : i ≠ j) :
    HappensBefore t i j ↔ ∀ C, Cut t C → C j → C i := by
  constructor
  · exact fun hb _ cut => cut hb
  · intro h
    let past := fun x => x = j ∨ HappensBefore t x j
    have closed : Cut t past := by
      intro a b hab hb
      rcases hb with rfl | hbj
      · exact Or.inr hab
      · exact Or.inr (.trans hab hbj)
    exact (h past closed (Or.inl rfl)).resolve_left ne

/-- A decision procedure for the past of j suffices for the separating ranking. -/
theorem happensBefore_iff_all_linearizations {i j : Event} (hi : i ∈ t.events)
    (hj : j ∈ t.events) (ne : i ≠ j)
    [DecidablePred (fun e => e = j ∨ HappensBefore t e j)] :
    HappensBefore t i j ↔ ∀ r, Linearization t r → r i < r j := by
  constructor
  · exact fun hb _ lin => lin.2 hb
  · intro h
    let past := fun x => x = j ∨ HappensBefore t x j
    have closed : Cut t past := by
      intro a b hab hb
      rcases hb with rfl | hbj
      · exact Or.inr hab
      · exact Or.inr (.trans hab hbj)
    obtain ⟨r, k, lin, init⟩ := (cut_iff_initial t past).mp closed
    have hjk := (init j hj).mp (Or.inl rfl)
    exact ((init i hi).mpr (Nat.lt_trans (h r lin) hjk)).resolve_left ne

end Harmonia.Causal
