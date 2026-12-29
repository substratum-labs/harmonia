import Harmonia.Distributed.Ballots

namespace Harmonia.Distributed.Ballots
variable {N : Type} {P A : List N → Prop}

namespace Tags
/-- Durable tag at a replica and logical time. -/
abbrev Store (N : Type) := N → Nat → Nat

def Durable (D : Store N) := ∀ n s t, s ≤ t → D n s ≤ D n t

/-- A write or write-back has acknowledgments by the completion time. -/
def Publish (A : List N → Prop) (D : Store N) (finish tag : Nat) :=
  ∃ a, A a ∧ a ≠ [] ∧ ∀ n ∈ a, ∃ t ≤ finish, tag ≤ D n t

/-- Replies can be sampled at different times. The result is their maximum. -/
def Sample (P : List N → Prop) (D : Store N) (start tag : Nat) (time : N → Nat) :=
  ∃ p, P p ∧ (∀ n ∈ p, start ≤ time n ∧ D n (time n) ≤ tag) ∧
    ∃ m ∈ p, D m (time m) = tag

def Query (P : List N → Prop) (D : Store N) (start tag : Nat) :=
  ∃ time, Sample P D start tag time

variable {D : Store N} {s t u x y : Nat}

theorem publish_query (m : Durable D) (i : Cross P A) (w : Publish A D s x)
    (q : Query P D t y) (order : s ≤ t) : x ≤ y := by
  obtain ⟨a, ha, _, ack⟩ := w
  obtain ⟨time, p, hp, samples, _⟩ := q
  obtain ⟨n, hn, mem⟩ := i p a hp ha
  obtain ⟨r, early, bound⟩ := ack n mem
  obtain ⟨late, upper⟩ := samples n hn
  exact Nat.le_trans bound (Nat.le_trans
    (m n r _ (Nat.le_trans early (Nat.le_trans order late))) upper)

/-- The read publishes the exact tag observed, after collecting its replies. -/
def Read (P A : List N → Prop) (D : Store N) (start finish tag : Nat) :=
  ∃ time cut, Sample P D start tag time ∧ (∀ n, time n ≤ cut) ∧
    ∃ a, A a ∧ a ≠ [] ∧ ∀ n ∈ a, ∃ r, cut ≤ r ∧ r ≤ finish ∧ tag ≤ D n r

theorem write_back (read : Read P A D u s x) : Publish A D s x := by
  obtain ⟨_, _, _, _, a, ha, ne, ack⟩ := read
  refine ⟨a, ha, ne, fun n hn => ?_⟩
  obtain ⟨r, _, early, bound⟩ := ack n hn
  exact ⟨r, early, bound⟩

theorem read_query (m : Durable D) (i : Cross P A) (read : Read P A D u s x)
    (q : Query P D t y) (order : s ≤ t) : x ≤ y :=
  publish_query m i (write_back read) q order

/-- A partial write reached replica zero only. Two intersecting queries
sample in strict time order and see different maxima without repair. -/
theorem without_write_back : ∃ (Q : List Nat → Prop) (D : Store Nat),
    Cross Q Q ∧ Durable D ∧ Query Q D 0 1 ∧ Query Q D 1 0 ∧ ¬ Publish Q D 0 1 := by
  let Q : List Nat → Prop := fun q => q = [0,1] ∨ q = [1,2]
  let D : Store Nat := fun n _ => if n = 0 then 1 else 0
  have cross : Cross Q Q := by
    intro p a hp ha
    exact ⟨1, by rcases hp with rfl | rfl <;> decide, by rcases ha with rfl | rfl <;> decide⟩
  have durable : Durable D := fun _ _ _ _ => Nat.le_refl _
  have next : Query Q D 1 0 := by
    refine ⟨fun _ => 1, [1,2], .inr rfl, ?_, 1, by decide, rfl⟩
    simp [D]
  refine ⟨Q, D, cross, durable, ⟨fun _ => 0, [0,1], .inl rfl, ?_, 0, by decide, rfl⟩,
    next, fun w => Nat.not_succ_le_zero 0 (publish_query durable cross w next (by decide))⟩
  simp [D]

end Tags

end Harmonia.Distributed.Ballots
