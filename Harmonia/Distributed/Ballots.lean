import Harmonia.Theorems.Quorum

namespace Harmonia.Distributed.Ballots
variable {N V : Type} {P A : List N → Prop}

/-- Only quorums from opposite phases must intersect. -/
def Cross (P A : List N → Prop) :=
  ∀ p a, P p → A a → ∃ n ∈ p, n ∈ a

def Majority (u : List N) (f : Nat) (q : List N) :=
  q.Nodup ∧ (∀ n ∈ q, n ∈ u) ∧ f + 1 ≤ q.length

/-- The usual bounded population gives a symmetric specialization. -/
theorem majority_cross [DecidableEq N] {u : List N} {f : Nat} (size : u.length ≤ 2*f+1) :
    Cross (Majority u f) (Majority u f) := by
  intro p a hp ha
  have pos := Quorum.cft_intersection p a u f hp.1 ha.1 hp.2.1 ha.2.1 size hp.2.2 ha.2.2
  obtain ⟨n, hn⟩ := List.length_pos_iff_exists_mem.mp pos
  obtain ⟨left, right⟩ := List.mem_filter.mp hn
  exact ⟨n, left, of_decide_eq_true right⟩

/-- Immutable events for one decree. The final argument of a vote is its time. -/
structure Log (N V : Type) where
  proposal : Nat → V → Prop
  vote : N → Nat → V → Nat → Prop

variable {l : Log N V} {b c : Nat} {x y : V}

/-- A reply carries either silence about prior votes or an actual highest
acceptance. A promise applies at the reply instant and forever afterwards. -/
structure Prepare (l : Log N V) (p : List N) (b : Nat) (x : V) where
  time : N → Nat
  reply : N → Option (Nat × V)
  promise : ∀ n ∈ p, ∀ k v t, l.vote n k v t → time n ≤ t → b ≤ k
  sound : ∀ n ∈ p, ∀ k v, reply n = some (k,v) → k < b ∧ ∃ t < time n, l.vote n k v t
  highest : ∀ n ∈ p, ∀ k v t, l.vote n k v t → t < time n →
    ∃ j w, reply n = some (j,w) ∧ k ≤ j
  beforeVote : ∀ n ∈ p, ∀ m t, l.vote m b x t → time n < t
  inheritMax : (∃ n ∈ p, ∃ k v, reply n = some (k,v)) →
    ∃ m ∈ p, ∃ j, reply m = some (j,x) ∧
      ∀ n ∈ p, ∀ k v, reply n = some (k,v) → k ≤ j

/-- Even a vote found by inspecting the completed log cannot have slipped
in after the promise at an intersecting acceptor. -/
theorem Prepare.covers {p : List N} (r : Prepare l p c y) {n : N} {t : Nat}
    (hn : n ∈ p) (vote : l.vote n b x t) (lt : b < c) :
    ∃ j w, r.reply n = some (j,w) ∧ b ≤ j := by
  apply r.highest n hn b x t vote
  exact Nat.lt_of_not_ge fun ge => Nat.not_le_of_lt lt (r.promise n hn b x t vote ge)

structure Valid (P : List N → Prop) (l : Log N V) : Prop where
  unique : ∀ b x y, l.proposal b x → l.proposal b y → x = y
  proposed : ∀ n b x t, l.vote n b x t → l.proposal b x
  prepared : ∀ b x, l.proposal b x → ∃ p, P p ∧ Nonempty (Prepare l p b x)

/-- Nonempty accept certificates prevent vacuous decisions. -/
def Chosen (A : List N → Prop) (l : Log N V) (b : Nat) (x : V) :=
  ∃ a, A a ∧ a ≠ [] ∧ ∀ n ∈ a, ∃ t, l.vote n b x t

theorem chosen_proposed (h : Valid P l) (w : Chosen A l b x) : l.proposal b x := by
  obtain ⟨a, _, ne, votes⟩ := w
  obtain ⟨n, hn⟩ := List.exists_mem_of_ne_nil a ne
  obtain ⟨t, v⟩ := votes n hn
  exact h.proposed n b x t v

/-- The maximum reported ballot lies between the chosen ballot and the
new proposal. Intermediate proposals need never have been chosen. -/
theorem later (h : Valid P l) (i : Cross P A) (w : Chosen A l b x)
    (lt : b < c) (prop : l.proposal c y) : y = x := by
  induction c using Nat.strongRecOn generalizing y with
  | ind c ih =>
    obtain ⟨p, hp, ⟨r⟩⟩ := h.prepared c y prop
    obtain ⟨a, ha, _, votes⟩ := w
    obtain ⟨n, hn, mem⟩ := i p a hp ha
    obtain ⟨t, vote⟩ := votes n mem
    obtain ⟨k, v, rep, low⟩ := r.covers hn vote lt
    obtain ⟨m, hm, j, top, bound⟩ := r.inheritMax ⟨n, hn, k, v, rep⟩
    obtain ⟨high, s, _, accepted⟩ := r.sound m hm j y top
    have prior := h.proposed m j y s accepted
    have le := Nat.le_trans low (bound n hn k v rep)
    rcases Nat.eq_or_lt_of_le le with eq | smaller
    · subst j
      exact h.unique b y x prior (h.proposed n b x t vote)
    · exact ih j high smaller prior

theorem agreement (h : Valid P l) (i : Cross P A) (w : Chosen A l b x)
    (z : Chosen A l c y) : x = y := by
  have pb := chosen_proposed h w
  have pc := chosen_proposed h z
  rcases Nat.lt_trichotomy b c with lt | eq | gt
  · exact (later h i w lt pc).symm
  · subst c
    exact h.unique b x y pb pc
  · exact later h i z gt pb

/-- Two disjoint quorums in a single family. -/
def DisjointPair (P : List N → Prop) :=
  ∃ p q, P p ∧ P q ∧ p ≠ [] ∧ q ≠ [] ∧ ∀ n ∈ p, n ∉ q

/-- Rows prepare and columns accept. Both families contain disjoint pairs. -/
theorem grid_quorums : ∃ (P A : List (Bool × Bool) → Prop),
    Cross P A ∧ DisjointPair P ∧ DisjointPair A := by
  refine ⟨fun p => ∃ i, p = [(i,false),(i,true)],
    fun a => ∃ j, a = [(false,j),(true,j)], ?_, ?_, ?_⟩
  · rintro _ _ ⟨i, rfl⟩ ⟨j, rfl⟩
    exact ⟨(i,j), by cases j <;> simp, by cases i <;> simp⟩
  · refine ⟨_, _, ⟨false,rfl⟩, ⟨true,rfl⟩, by decide, by decide, ?_⟩
    simp
  · refine ⟨_, _, ⟨false,rfl⟩, ⟨true,rfl⟩, by decide, by decide, ?_⟩
    simp

/-- Each isolated acceptor prepares before its only vote. Neither has
prior votes to report, so the inheritance rule permits different values. -/
theorem split_decisions : ∃ (P A : List Bool → Prop) (l : Log Bool Bool),
    Valid P l ∧ ¬ Cross P A ∧ Chosen A l 0 false ∧ Chosen A l 1 true := by
  let q : List Bool → Prop := fun a => ∃ n, a = [n]
  let l : Log Bool Bool := ⟨fun b x => b = x.toNat,
    fun n b x t => n = x ∧ b = x.toNat ∧ t = b+1⟩
  refine ⟨q, q, l, ⟨?_, fun _ _ _ _ h => h.2.1, ?_⟩, ?_, ?_, ?_⟩
  · intro b x y hx hy
    have eq : x.toNat = y.toNat := hx.symm.trans hy
    cases x <;> cases y <;> trivial
  · intro b x prop
    change b = x.toNat at prop
    subst b
    refine ⟨[x], ⟨x,rfl⟩, ⟨⟨fun _ => x.toNat, fun _ => none, ?_, ?_, ?_, ?_, ?_⟩⟩⟩
    · intro n hn k v t vote _
      obtain ⟨rfl, rfl, rfl⟩ := vote
      simp at hn
      exact Nat.le_of_eq (congrArg Bool.toNat hn.symm)
    · simp
    · intro n hn k v t vote early
      obtain ⟨rfl, rfl, rfl⟩ := vote
      simp at hn
      subst n
      exact False.elim (Nat.not_lt_of_ge (Nat.le_succ _) early)
    · intro _ _ _ t vote
      exact vote.2.2.symm ▸ Nat.lt_succ_self _
    · simp
  · intro cross
    have bad := cross [false] [true] ⟨false,rfl⟩ ⟨true,rfl⟩
    simp at bad
  · exact ⟨[false], ⟨false,rfl⟩, by decide, fun _ hn => ⟨1, List.mem_singleton.mp hn,rfl,rfl⟩⟩
  · exact ⟨[true], ⟨true,rfl⟩, by decide, fun _ hn => ⟨2, List.mem_singleton.mp hn,rfl,rfl⟩⟩

end Harmonia.Distributed.Ballots
