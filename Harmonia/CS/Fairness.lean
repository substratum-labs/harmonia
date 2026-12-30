import Init

/-! Fairness and response properties for runs with natural-number positions.
A run may carry its own legality proof and separate state and event traces. -/

namespace Harmonia.CS.Temporal

universe u v

variable {R : Type u} {S : Type v}

/-- Every suffix contains an occurrence. -/
def Often (p : Nat → Prop) : Prop := ∀ t, ∃ u ≥ t, p u

/-- Continuous enablement on any suffix requires a response on that suffix. -/
def WeakFair (enabled occurs : R → Nat → Prop) (r : R) : Prop :=
  ∀ t, (∀ u ≥ t, enabled r u) → ∃ u ≥ t, occurs r u

/-- Recurrent enablement requires recurrent occurrences. -/
def StrongFair (enabled occurs : R → Nat → Prop) (r : R) : Prop :=
  Often (enabled r) → Often (occurs r)

theorem StrongFair.weak {enabled occurs : R → Nat → Prop} {r : R}
    (h : StrongFair enabled occurs r) : WeakFair enabled occurs r := by
  intro t on
  exact h (fun n => ⟨max n t, Nat.le_max_left _ _, on _ (Nat.le_max_right _ _)⟩) t

/-- Each trigger has a response, possibly at the same position. -/
def LeadsTo (p q : Nat → Prop) : Prop := ∀ t, p t → ∃ u ≥ t, q u

/-- Run assumptions can be combined by conjunction or quantified over tasks. -/
def Progress (fair : R → Prop) (p q : R → Nat → Prop) : Prop :=
  ∀ r, fair r → LeadsTo (p r) (q r)

theorem Progress.trans {fair : R → Prop} {p q s : R → Nat → Prop}
    (h : Progress fair p q) (k : Progress fair q s) : Progress fair p s := by
  intro r hr t ht
  obtain ⟨u, tu, hu⟩ := h r hr t ht
  obtain ⟨v, uv, hv⟩ := k r hr u hu
  exact ⟨v, Nat.le_trans tu uv, hv⟩

/-- A clock may pause but must eventually reach or pass every target index. -/
structure Clock where
  atTime : Nat → Nat
  mono : ∀ {i j}, i ≤ j → atTime i ≤ atTime j
  cofinal : ∀ j, ∃ i, j ≤ atTime i

/-- Pull back progress along a fair run map. Reflection covers the entire
source suffix, even when the target responds at the trigger index during a
clock plateau. A response seen only before the source trigger does not count.
Skipped target positions also require a witness if they carry a response. -/
theorem Progress.pullback {fair : R → Prop} {fair' : S → Prop}
    {p q : R → Nat → Prop} {p' q' : S → Nat → Prop}
    (h : Progress fair' p' q') (f : R → S) (clock : R → Clock)
    (preserve : ∀ r, fair r → fair' (f r))
    (trigger : ∀ r t, fair r → p r t → p' (f r) ((clock r).atTime t))
    (reflect : ∀ r t j, fair r → (clock r).atTime t ≤ j → q' (f r) j →
      ∃ u ≥ t, q r u) : Progress fair p q := by
  intro r hr t ht
  obtain ⟨j, le, hj⟩ := h (f r) (preserve r hr) _ (trigger r t hr ht)
  exact reflect r t j hr le hj

/-- Persistent responses need only be reflected at sampled positions. -/
theorem Clock.reflectPersistent (c : Clock) {q q' : Nat → Prop}
    (stable : ∀ i j, i ≤ j → q' i → q' j)
    (sample : ∀ u, q' (c.atTime u) → q u)
    (t j : Nat) (hj : q' j) : ∃ u ≥ t, q u := by
  obtain ⟨i, hi⟩ := c.cofinal j
  exact ⟨max t i, Nat.le_max_left _ _, sample _
    (stable j _ (Nat.le_trans hi (c.mono (Nat.le_max_right t i))) hj)⟩

end Harmonia.CS.Temporal
