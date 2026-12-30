import Init

namespace Harmonia.CS.Timed

universe u

/-- Adjacent observations may have equal timestamps for zero-delay steps. -/
structure Execution (α : Type u) where
  observe : Nat → α
  time : Nat → Nat
  mono : ∀ {i j}, i ≤ j → time i ≤ time j

variable {α : Type u}

/-- Time eventually stays above each finite bound. -/
def Diverges (x : Execution α) : Prop :=
  ∀ b, ∃ n, ∀ i ≥ n, b < x.time i

/-- Infinitely many observations fit within a bounded time interval. -/
def Zeno (x : Execution α) : Prop := ∃ b, ∀ i, x.time i ≤ b

theorem Zeno.not_diverges {x : Execution α} (h : Zeno x) : ¬ Diverges x := by
  obtain ⟨b, hb⟩ := h
  intro d
  obtain ⟨n, hn⟩ := d b
  exact Nat.not_lt_of_ge (hb n) (hn n (Nat.le_refl _))

/-- Even a changing observation at every position need not advance time. -/
def frozen : Execution Nat := ⟨id, fun _ => 0, fun _ => Nat.le_refl _⟩

theorem frozen_zeno : Zeno frozen := ⟨0, fun _ => Nat.le_refl _⟩

/-- Keep positions zero through n inclusive, then append the entire suffix
with its original timestamps. The boundary may have zero delay. -/
def splice (x y : Execution α) (n : Nat) (boundary : x.time n ≤ y.time 0) :
    Execution α where
  observe i := if i ≤ n then x.observe i else y.observe (i - (n + 1))
  time i := if i ≤ n then x.time i else y.time (i - (n + 1))
  mono := by
    intro i j le
    by_cases hj : j ≤ n
    · rw [ite_eq_left (Nat.le_trans le hj), ite_eq_left hj]
      exact x.mono le
    rw [ite_eq_right hj]
    split
    next hi => exact Nat.le_trans (x.mono hi) (Nat.le_trans boundary (y.mono (Nat.zero_le _)))
    next => exact y.mono (Nat.sub_le_sub_right le _)

theorem splice_diverges (x y : Execution α) (n : Nat) (boundary : x.time n ≤ y.time 0)
    (d : Diverges y) : Diverges (splice x y n boundary) := by
  intro b
  obtain ⟨k, hk⟩ := d b
  refine ⟨n + 1 + k, ?_⟩
  intro i hi
  simp only [splice, ite_eq_right (show ¬ i ≤ n by omega)]
  exact hk _ (by omega)

end Harmonia.CS.Timed
