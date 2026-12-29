import Harmonia.Distributed.Algorithms.Lease
import Harmonia.Distributed.History

namespace Harmonia.Models.Lease

open RequestResponse Distributed.History

variable {p : Policy} {t : State}

/-- Completed operations on object zero use exactly the composed service transitions. -/
def spec (p : Policy) (s : State) (k : Nat) (a : Action Request Unit) (r : Reply) (t : State) :=
  k = 0 ∧ (service p).step s a r t

/-- The worker has read already. The other client finishes handoff before commit starts. -/
def race (r : Reply) : List (Op (Action Request Unit) Reply) :=
  [⟨0, 0, 0, 0, 1, .environment (), .transferred⟩,
   ⟨1, 1, 0, 2, 3, .worker (.commit .first), r⟩]

private theorem legal {r : Reply}
    (h : (service p).step late (.worker (.commit .first)) r t) :
    Linearizable (spec p) ready (race r) := by
  refine ⟨?_, race r, .refl _, ?_, late, ⟨rfl, handoff⟩, t, ⟨rfl, h⟩, trivial⟩
  · simp [WellFormed, Separate, race]
  · simp [Extends, Before, race]

theorem refusal_legal : Linearizable (spec .strict) ready (race .refused) :=
  legal late_refusal

theorem cached_legal : Linearizable (spec .cached) ready (race .accepted) :=
  legal cached_success

private theorem ordered {I O : Type} {a b : Op I O} {ys : List (Op I O)}
    (before : Before a b) (perm : [a,b].Perm ys) (ord : Extends Before ys) :
    ys = [a,b] := by
  cases ys with
  | nil => cases perm.length_eq
  | cons x xs =>
    have hx := perm.symm.subset (List.mem_cons_self (a := x) (l := xs))
    rcases List.mem_cons.mp hx with rfl | hb
    · rw [perm.cons_inv.singleton_eq]
    · have eq := List.mem_singleton.mp hb
      subst x
      have tail := ((List.Perm.swap a b []).trans perm).cons_inv.singleton_eq
      subst xs
      -- Extends forbids a later list entry from preceding the head in real time.
      have noEarlier : ∀ z ∈ [a], ¬ Before z b := (List.pairwise_cons.mp ord).1
      have notBefore : ¬ Before a b := noEarlier a List.mem_cons_self
      exact False.elim (notBefore before)

/-- Real time rules out moving the successful stale call ahead of the transfer. -/
theorem strict_impossible : ¬ Linearizable (spec .strict) ready (race .accepted) := by
  rintro ⟨_, ys, perm, ord, replay⟩
  unfold race at perm
  rw [ordered (by unfold Before; decide) perm ord] at replay
  obtain ⟨u, ⟨_, move⟩, v, ⟨_, write⟩, _⟩ := replay
  have hu : u = late := move.2.2
  subst u
  have bad : Grant.first = Grant.second := current_of_success write
  cases bad

end Harmonia.Models.Lease
