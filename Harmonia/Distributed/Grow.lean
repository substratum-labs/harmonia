import Init

/-! Grow-only sets with arbitrary delivery order and finite completed updates. -/
namespace Harmonia.Distributed.Grow

variable {α : Type}

/-- Union retains every element of each input. -/
def join (a b : α → Prop) (x : α) := a x ∨ b x

theorem join_comm (a b : α → Prop) : join a b = join b a :=
  funext fun _ => propext or_comm

theorem join_assoc (a b c : α → Prop) : join (join a b) c = join a (join b c) :=
  funext fun _ => propext or_assoc

theorem join_idem (a : α → Prop) : join a a = a :=
  funext fun x => or_self (a x)

/-- Each arrival merges a singleton delta into the local state. -/
def deliver (s : α → Prop) (xs : List α) :=
  xs.foldl (fun a y => join a (fun x => x = y)) s

theorem delivered (s : α → Prop) (xs : List α) (x : α) :
    deliver s xs x ↔ s x ∨ x ∈ xs := by
  induction xs generalizing s with
  | nil => simp [deliver]
  | cons y ys ih =>
    change deliver (join s (fun z => z = y)) ys x ↔ _
    rw [ih, List.mem_cons]
    exact or_assoc

/-- Equal support suffices even when multiplicities and order differ. -/
theorem delivery_eq (s : α → Prop) {xs ys : List α}
    (h : ∀ x, x ∈ xs ↔ x ∈ ys) : deliver s xs = deliver s ys := by
  funext x
  exact propext (by rw [delivered, delivered, h])

theorem reordered (s : α → Prop) {xs ys : List α} (p : xs.Perm ys) :
    deliver s xs = deliver s ys := delivery_eq s fun _ => p.mem_iff

theorem duplicate (s : α → Prop) (x : α) (l r : List α) :
    deliver s (l ++ x :: x :: r) = deliver s (l ++ x :: r) :=
  delivery_eq s (by simp [← or_assoc])

/-- After issuance stops, a replica contains only issued elements and
never forgets a received element. The list includes initial contents. -/
def Stable (u : List α) (a : Nat → α → Prop) :=
  ∃ cut, ∀ t ≥ cut, ∀ x, a t x → x ∈ u ∧ ∀ v ≥ t, a v x

/-- Every issued element occurs at this replica arbitrarily late. -/
def Propagates (u : List α) (a : Nat → α → Prop) :=
  ∀ x ∈ u, ∀ n, ∃ t ≥ n, a t x

variable {u : List α} {a b : Nat → α → Prop}

/-- Combine individual delivery times using finiteness of the issued set. -/
theorem caught_up (h : Stable u a) (p : Propagates u a) :
    ∃ n, ∀ t ≥ n, a t = (fun x => x ∈ u) := by
  obtain ⟨cut, stable⟩ := h
  have bound (l : List α) (sub : ∀ x ∈ l, x ∈ u) :
      ∃ n ≥ cut, ∀ t ≥ n, ∀ x ∈ l, a t x := by
    induction l with
    | nil => exact ⟨cut, Nat.le_refl _, by simp⟩
    | cons x xs ih =>
      obtain ⟨n, hn, all⟩ := ih fun y hy => sub y (List.mem_cons_of_mem _ hy)
      obtain ⟨m, hm, seen⟩ := p x (sub x (by simp)) n
      have late := Nat.le_trans hn hm
      refine ⟨m, late, fun t ht y hy => ?_⟩
      rcases List.mem_cons.mp hy with rfl | mem
      · exact (stable m late _ seen).2 t ht
      · exact all t (Nat.le_trans hm ht) y mem
  obtain ⟨n, hn, all⟩ := bound u fun _ hx => hx
  exact ⟨n, fun t ht => funext fun x => propext
    ⟨fun hx => (stable t (Nat.le_trans hn ht) x hx).1, all t ht x⟩⟩

/-- Pairwise eventual equality for replicas of the same finite update set. -/
theorem converge (ha : Stable u a) (hb : Stable u b)
    (pa : Propagates u a) (pb : Propagates u b) : ∃ n, ∀ t ≥ n, a t = b t := by
  obtain ⟨n, left⟩ := caught_up ha pa
  obtain ⟨m, right⟩ := caught_up hb pb
  exact ⟨max n m, fun t ht => (left t (Nat.le_trans (Nat.le_max_left _ _) ht)).trans
    (right t (Nat.le_trans (Nat.le_max_right _ _) ht)).symm⟩

/-- A delivery log may reorder or repeat entries. Its support grows,
all arrivals come from the final issued list, and each update arrives once
or more. No common delivery deadline is assumed. -/
structure Delivery (u : List α) (log : Nat → List α) : Prop where
  sound : ∀ t x, x ∈ log t → x ∈ u
  grows : ∀ t v, t ≤ v → ∀ x, x ∈ log t → x ∈ log v
  arrives : ∀ x ∈ u, ∃ t, x ∈ log t

def replica (log : Nat → List α) (t : Nat) := deliver (fun _ => False) (log t)

theorem replica_mem (log : Nat → List α) (t : Nat) (x : α) :
    replica log t x ↔ x ∈ log t := by simp [replica, delivered]

theorem delivery_bounds {log : Nat → List α} (d : Delivery u log) :
    Stable u (replica log) ∧ Propagates u (replica log) := by
  constructor
  · refine ⟨0, fun t _ x hx => ?_⟩
    have mem := (replica_mem log t x).mp hx
    exact ⟨d.sound t x mem, fun v hv =>
      (replica_mem log v x).mpr (d.grows t v hv x mem)⟩
  · intro x hx n
    obtain ⟨t, mem⟩ := d.arrives x hx
    exact ⟨max n t, Nat.le_max_left _ _, (replica_mem _ _ _).mpr
      (d.grows t _ (Nat.le_max_right _ _) x mem)⟩

/-- Independent logs converge after all finitely many updates arrive. -/
theorem replicas_converge {l r : Nat → List α} (dl : Delivery u l) (dr : Delivery u r) :
    ∃ n, ∀ t ≥ n, replica l t = replica r t := by
  obtain ⟨hl, pl⟩ := delivery_bounds dl
  obtain ⟨hr, pr⟩ := delivery_bounds dr
  exact converge hl hr pl pr

/-- A fixed authorization predicate is preserved by union. -/
def Authorized (allowed s : α → Prop) := ∀ x, s x → allowed x

theorem authorized_join {allowed s t : α → Prop}
    (hs : Authorized allowed s) (ht : Authorized allowed t) :
    Authorized allowed (join s t) := fun x hx => hx.elim (hs x) (ht x)

/-- At most one distinct holder for one resource. -/
def Exclusive (s : Nat → Prop) := ∀ x y, s x → s y → x = y

def empty : Nat → Prop := fun _ => False
def reserve (s : Nat → Prop) (i : Nat) := join s (fun x => x = i)

theorem valid_branch (i : Nat) : Exclusive (reserve empty i) := by
  simp [Exclusive, reserve, empty, join]

/-- Both branches commit independently from the same free resource. -/
theorem reservation_conflict :
    Exclusive empty ∧ Exclusive (reserve empty 1) ∧ Exclusive (reserve empty 2) ∧
    ¬ Exclusive (join (reserve empty 1) (reserve empty 2)) :=
  ⟨by simp [Exclusive, empty], valid_branch _, valid_branch _,
    fun h => (by decide : (1 : Nat) ≠ 2) (h 1 2 (.inl (.inr rfl)) (.inr (.inr rfl)))⟩

abbrev Merge := (Nat → Prop) → (Nat → Prop) → Nat → Prop

def Retains (merge : Merge) := ∀ a b x, join a b x → merge a b x

/-- Preservation is required only for independently valid reservations
from a common valid state. -/
def PreservesExclusive (merge : Merge) :=
  ∀ s i j, Exclusive s → Exclusive (reserve s i) → Exclusive (reserve s j) →
    Exclusive (merge (reserve s i) (reserve s j))

/-- Even adding extra elements cannot reconcile these two retained writes. -/
theorem no_retaining_merge : ¬ ∃ merge : Merge, Retains merge ∧ PreservesExclusive merge := by
  rintro ⟨merge, keep, safe⟩
  obtain ⟨free, left, right, conflict⟩ := reservation_conflict
  exact conflict fun x y hx hy =>
    safe empty 1 2 free left right x y (keep _ _ x hx) (keep _ _ y hy)

end Harmonia.Distributed.Grow
