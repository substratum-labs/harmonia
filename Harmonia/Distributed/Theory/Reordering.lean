import Harmonia.CS.Concurrency
import Harmonia.Distributed.Properties

/-! Transport across permutations of the pending pool and changes of transmission IDs.
Forward transport only requires that future allocations remain fixed. -/

namespace Harmonia.Distributed
open CS

variable {M D V L P C K : Type}
/-- Change the identity of a transmission while preserving its envelope. -/
def renameTransmission (r : Nat → Nat) (e : Transmission M L P) : Transmission M L P :=
  ⟨r e.tid, e.envelope⟩

def renameState (r : Nat → Nat) (s : State M D V L P) : State M D V L P :=
  ⟨s.nodes, s.pending.map (renameTransmission r), s.next⟩

def renameLabel (r : Nat → Nat) : Label M L P C K → Label M L P C K
  | .deliver e os => .deliver (renameTransmission r e) os
  | .drop e => .drop (renameTransmission r e)
  | .duplicate e => .duplicate (renameTransmission r e)
  | .process m a os => .process m a os
  | .crash a => .crash a
  | .recover a => .recover a

/-- Future IDs, including the next available ID, are unchanged. -/
def FixFrom (r : Nat → Nat) (n : Nat) := ∀ k, n ≤ k → r k = k

theorem allocate_fixed (r : Nat → Nat) (m : M) (os : List (Outgoing M L P))
    (n : Nat) (fix : FixFrom r n) :
    (allocate m n os).map (renameTransmission r) = allocate m n os := by
  induction os generalizing n with
  | nil => rfl
  | cons a os ih =>
    rw [allocate, List.map_cons, ih (n+1) (fun k hk => fix k (Nat.le_trans (Nat.le_succ _) hk))]
    simp [renameTransmission, fix n (Nat.le_refl _)]

theorem Publish.rename {m : M} {n : Nat} {os : List (Outgoing M L P)}
    {xs ys} {r : Nat → Nat} (fix : FixFrom r n) (h : Publish m n os xs ys) :
    Publish m n os (xs.map (renameTransmission r)) (ys.map (renameTransmission r)) := by
  unfold Publish at *
  have e := h.map (renameTransmission r)
  rw [List.map_append, allocate_fixed r m os n fix] at e
  exact e

variable {N : Type} [DecidableEq N] {c : Config N}
variable {p : Protocol (Member c) D V L P C K} {f : FaultProfile}
variable {s t u : State (Member c) D V L P}
variable {a : Label (Member c) L P C K} {r : Nat → Nat}

/-- Forward transport. For an actual renaming use a permutation fixing future IDs. -/
theorem Step.rename (fix : FixFrom r s.next) (h : Step c p f s a t) :
    Step c p f (renameState r s) (renameLabel r a) (renameState r t) := by
  cases h with
  | process hr hreact pub => exact .process hr hreact (Publish.rename fix pub)
  | deliver hr take react pub =>
    exact .deliver hr (List.Perm.map (renameTransmission r) take) react (Publish.rename fix pub)
  | drop ok take => exact .drop ok (List.Perm.map (renameTransmission r) take)
  | duplicate ok present copy =>
    apply Step.duplicate ok (List.mem_map_of_mem present)
    have e := copy.map (renameTransmission r)
    rw [List.map_cons] at e
    simpa only [renameState, renameTransmission, freshCopy, fix _ (Nat.le_refl _)] using e
  | crash ok hr => exact .crash ok hr
  | recover ok hr => exact .recover ok hr

theorem Step.transport (fix : FixFrom r s.next) (eq : PoolEq (renameState r s) u)
    (h : Step c p f s a t) :
    ∃ v, Step c p f u (renameLabel r a) v ∧ PoolEq (renameState r t) v ∧ FixFrom r t.next := by
  obtain ⟨v, step, post⟩ := Step.permutation_lift eq (Step.rename fix h)
  exact ⟨v, step, post, fun k hk => fix k (Nat.le_trans h.next_monotone hk)⟩

/-- Compare pools after a change of IDs that leaves future allocations untouched. -/
def RenamedPool (r : Nat → Nat) (s u : State M D V L P) : Prop :=
  FixFrom r s.next ∧ PoolEq (renameState r s) u

/-- Both the request and the observed reply carry transmission identities. -/
def renameMoves (r : Nat → Nat) (m : Move (Label M L P C K) (Label M L P C K)) :=
  (renameLabel r m.1, renameLabel r m.2)

theorem transportStep :
    Transports (system c p f) (RenamedPool r) (renameMoves r) := by
  rintro s u ⟨a, o⟩ t ⟨fix, eq⟩ ⟨step, reply⟩
  obtain ⟨v, hv, pool, fixed⟩ := Step.transport fix eq step
  exact ⟨v, ⟨hv, congrArg (renameLabel r) reply⟩, fixed, pool⟩

/-- Replay a finite suffix with renamed moves, retaining the relation for later steps. -/
theorem transportSuffix {xs} (rel : RenamedPool r s u)
    (run : Execution (system c p f) s xs t) :
    ∃ v, Execution (system c p f) u (xs.map (renameMoves r)) v ∧ RenamedPool r t v :=
  Transports.execution transportStep rel run

section Isomorphism
variable {x y z : State M D V L P} {g : Nat → Nat}

/-- Reversible changes of allocated IDs give a state equivalence. The inverse
is supplied explicitly so that both directions can replay finite suffixes. -/
def PoolIso (x y : State M D V L P) : Prop :=
  ∃ r g : Nat → Nat, (∀ n, g (r n) = n) ∧ (∀ n, r (g n) = n) ∧ RenamedPool r x y

theorem RenamedPool.inverse (h : RenamedPool r x y) (inv : ∀ n, g (r n) = n) :
    RenamedPool g y x := by
  obtain ⟨fix, nodes, next, perm⟩ := h
  change x.next = y.next at next
  refine ⟨?_, nodes.symm, next.symm, ?_⟩
  · intro k hk
    rw [← next] at hk
    simpa only [fix k hk] using inv k
  · have back := perm.symm.map (renameTransmission g)
    change (y.pending.map (renameTransmission g)).Perm
      ((x.pending.map (renameTransmission r)).map (renameTransmission g)) at back
    have cancel : renameTransmission (M := M) (L := L) (P := P) g ∘
        renameTransmission r = id := by
      funext e
      simp [renameTransmission, inv]
    rw [List.map_map, cancel, List.map_id] at back
    exact back

theorem RenamedPool.trans (h : RenamedPool r x y) (k : RenamedPool g y z) :
    RenamedPool (g ∘ r) x z := by
  obtain ⟨fix, nodes, next, perm⟩ := h
  obtain ⟨fix', nodes', next', perm'⟩ := k
  change x.next = y.next at next
  refine ⟨?_, nodes.trans nodes', next.trans next', ?_⟩
  · intro n hn
    rw [Function.comp_apply, fix n hn, fix' n (next ▸ hn)]
  · have both := (perm.map (renameTransmission g)).trans perm'
    simp only [renameState, List.map_map] at both
    exact both

theorem poolIso_equivalence : Equivalence (PoolIso (M := M) (D := D) (V := V) (L := L) (P := P)) where
  refl x := by
    refine ⟨id, id, fun _ => rfl, fun _ => rfl, fun _ _ => rfl, rfl, rfl, ?_⟩
    change (x.pending.map id).Perm x.pending
    rw [List.map_id]
  symm := by
    rintro x y ⟨r, g, left, right, h⟩
    exact ⟨g, r, right, left, h.inverse left⟩
  trans := by
    rintro x y z ⟨r, g, left, right, h⟩ ⟨a, b, l, k, e⟩
    exact ⟨a ∘ r, g ∘ b, fun n => by simp [l, left], fun n => by simp [right, k], h.trans e⟩

end Isomorphism
end Harmonia.Distributed
