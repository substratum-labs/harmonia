import Init

namespace Harmonia.Distributed.RandomProgress

variable {α β γ : Type}

/-- Each list position has weight one, so repeated values carry repeated mass. -/
structure Sample (α : Type) where
  draws : List α
  positive : 0 < draws.length

/-- Exact numerator and denominator, without rounding or cancellation. -/
def mass (x : Sample α) (event : α → Bool) : Nat × Nat :=
  ((x.draws.filter event).length, x.draws.length)

/-- Event fractions have positive denominator and lie in the unit interval. -/
theorem mass_bounds (x : Sample α) (e : α → Bool) :
    0 < (mass x e).2 ∧ (mass x e).1 ≤ (mass x e).2 :=
  ⟨x.positive, List.length_filter_le _ _⟩

/-- The whole space has unit mass. -/
theorem normalized (x : Sample α) :
    mass x (fun _ => true) = (x.draws.length, x.draws.length) := by
  simp [mass]

/-- Every projected draw must match one abstract draw, including multiplicities. -/
def Refines (x : Sample α) (y : Sample β) (f : α → β) : Prop :=
  (x.draws.map f).Perm y.draws

variable {x : Sample α} {y : Sample β} {z : Sample γ} {f : α → β} {g : β → γ}

/-- Projecting twice preserves the matching of positions. -/
theorem compose (h : Refines x y f) (j : Refines y z g) :
    Refines x z (g ∘ f) := by
  unfold Refines at *
  rw [← List.map_map]
  exact (h.map g).trans j

/-- Equality of event fractions by cross multiplication. -/
theorem event_preserved (h : Refines x y f) (e : β → Bool) :
    (mass x (e ∘ f)).1 * (mass y e).2 = (mass y e).1 * (mass x (e ∘ f)).2 := by
  unfold Refines at h
  have size := h.length_eq
  have hits := (h.filter e).length_eq
  rw [List.length_map] at size
  rw [List.filter_map, List.length_map] at hits
  simp only [mass, hits, size]

/-- An abstract event covering all concrete successes gives an upper bound. -/
theorem event_bound (h : Refines x y f) (a : α → Bool) (b : β → Bool)
    (covers : ∀ v, a v = true → b (f v) = true) :
    (mass x a).1 * (mass y b).2 ≤ (mass y b).1 * (mass x a).2 := by
  have inter : (x.draws.filter (b ∘ f)).filter a = x.draws.filter a := by
    rw [List.filter_filter]
    have eq : (fun v => a v && (b ∘ f) v) = a := by
      funext v
      cases ha : a v with
      | false => simp
      | true => simp [Function.comp, covers v ha]
    rw [eq]
  have le := List.length_filter_le a (x.draws.filter (b ∘ f))
  rw [inter] at le
  exact Nat.le_trans (Nat.mul_le_mul_right _ le) (Nat.le_of_eq (event_preserved h b))

/-- Even equal support and equal sample size can give different probabilities. -/
theorem support_gap : ∃ a b : Sample Bool, (∀ v, v ∈ a.draws ↔ v ∈ b.draws) ∧
    (mass a id).1 * (mass b id).2 < (mass b id).1 * (mass a id).2 := by
  refine ⟨⟨[false, false, true], by decide⟩, ⟨[false, true, true], by decide⟩, ?_, by decide⟩
  intro v
  cases v <;> decide

/-- Histories store the most recent toss first. Both children have equal weight. -/
def children (h : List Bool) : List (List Bool) := [false :: h, true :: h]

/-- All leaves at depth k, starting with the empty history. -/
def words : Nat → List (List Bool)
  | 0 => [[]]
  | k + 1 => (words k).flatMap children

private theorem children_length (l : List (List Bool)) :
    (l.flatMap children).length = l.length * 2 := by
  induction l with
  | nil => rfl
  | cons h t ih =>
    rw [List.flatMap_cons, List.length_append, ih, List.length_cons, Nat.succ_mul]
    exact Nat.add_comm 2 _

/-- The finite fair tree has exactly two choices per toss. -/
theorem words_length (k : Nat) : (words k).length = 2 ^ k := by
  induction k with
  | zero => rfl
  | succ k ih => rw [words, children_length, ih, Nat.pow_succ]

private theorem child_count (l : List (List Bool)) (b : Bool) (h : List Bool) :
    (l.flatMap children).count (b :: h) = l.count h := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    rw [List.flatMap_cons, List.count_append, ih, Nat.add_comm]
    cases b <;> simp [children, List.count_cons]

/-- Every prescribed sequence of k bits occurs exactly once. -/
theorem words_count (h : List Bool) : (words h.length).count h = 1 := by
  induction h with
  | nil => rfl
  | cons b h ih => rw [List.length_cons, words, child_count, ih]

/-- Equal weights on all leaves give a nonempty sample at every depth. -/
def fair (k : Nat) : Sample (List Bool) :=
  ⟨words k, by rw [words_length]; exact Nat.pow_pos (by decide)⟩

/-- A general target may inspect the new bit as well as the older history. -/
abbrev Target := List Bool → Bool → Bool

/-- A policy committed before the next toss can only inspect previous bits. -/
def blind (p : List Bool → Bool) : Target := fun h _ => p h

/-- An opponent seeing the new bit can always choose its complement. -/
def clairvoyant : Target := fun _ b => !b

/-- No toss in the history has matched its target. -/
def miss (q : Target) : List Bool → Bool
  | [] => true
  | b :: h => miss q h && (b != q h b)

/-- Read the first k tape entries, with entry k - 1 at the head when k is positive. -/
def history (t : Nat → Bool) : Nat → List Bool
  | 0 => []
  | k + 1 => t k :: history t k

/-- Extend the surviving history by choosing the opposite of the committed target. -/
def avoid (p : List Bool → Bool) (h : List Bool) : List Bool := (!p h) :: h

private theorem survivors (p : List Bool → Bool) (l : List (List Bool)) :
    (l.flatMap children).filter (miss (blind p)) =
      (l.filter (miss (blind p))).map (avoid p) := by
  induction l with
  | nil => rfl
  | cons h t ih =>
    rw [List.flatMap_cons, List.filter_append, ih]
    cases hm : miss (blind p) h <;> cases hp : p h <;>
      simp [children, miss, hm, avoid, show blind p h = (fun _ => p h) from rfl, hp]

/-- The surviving leaf is unique and extends the previous surviving leaf. -/
def survivor (p : List Bool → Bool) : Nat → List Bool
  | 0 => []
  | k + 1 => avoid p (survivor p k)

/-- Identify the entire failure event, including its multiplicity. -/
theorem miss_singleton (p : List Bool → Bool) (k : Nat) :
    (words k).filter (miss (blind p)) = [survivor p k] := by
  induction k with
  | zero => rfl
  | succ k ih => rw [words, survivors, ih]; rfl

/-- Exact finite miss probability 1 / 2^k, including the empty experiment. -/
theorem exact_tail (p : List Bool → Bool) (k : Nat) :
    ((words k).filter (miss (blind p))).length = 1 ∧ (words k).length = 2 ^ k :=
  ⟨by rw [miss_singleton]; rfl, words_length k⟩

/-- The finite failure event on tapes is a single prefix condition. -/
theorem tape_miss_iff (p : List Bool → Bool) (t : Nat → Bool) (k : Nat) :
    miss (blind p) (history t k) = true ↔ history t k = survivor p k := by
  have len : (history t k).length = k := by
    induction k with
    | zero => rfl
    | succ k ih => rw [history, List.length_cons, ih]
  have count := words_count (history t k)
  rw [len] at count
  have mem : history t k ∈ words k := List.count_pos_iff.mp (by rw [count]; decide)
  have eq := miss_singleton p k
  have iff := List.mem_filter (x := history t k) (as := words k) (p := miss (blind p))
  rw [eq, List.mem_singleton, and_iff_right mem] at iff
  exact iff.symm

/-- One tape avoids every target forever, despite the shrinking finite fractions. -/
theorem infinite_miss (p : List Bool → Bool) :
    ∃ t : Nat → Bool, ∀ k, miss (blind p) (history t k) = true := by
  let t := fun k => !p (survivor p k)
  refine ⟨t, fun k => ?_⟩
  apply (tape_miss_iff p t k).mpr
  induction k with
  | zero => rfl
  | succ k ih => rw [history, ih]; rfl

/-- With current-bit access every history misses. -/
theorem clairvoyant_miss (h : List Bool) : miss clairvoyant h = true := by
  induction h with
  | nil => rfl
  | cons b h ih => cases b <;> simp [miss, ih, clairvoyant]

/-- A clairvoyant target keeps the entire denominator as failure mass. -/
theorem clairvoyant_tail (k : Nat) :
    ((words k).filter (miss clairvoyant)).length = 2 ^ k := by
  rw [List.filter_eq_self.mpr (fun h _ => clairvoyant_miss h), words_length]

end Harmonia.Distributed.RandomProgress
