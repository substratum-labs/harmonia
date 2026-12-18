import Harmonia.Composition.Interface
import Harmonia.Distributed.History

namespace Harmonia.Models

open Foundation Composition Distributed

namespace RequestResponse

/-- The scheduler selects a request or an external event, never the reply. -/
inductive Action (Q E : Type) where
  | worker (request : Q)
  | environment (event : E)
  deriving DecidableEq

variable {S V Q E R : Type}

/-- The view limits request selection. The store sees the state at the atomic call. -/
structure Contract (S V Q E R : Type) where
  initial : S → Prop
  view : S → V
  permit : V → Q → Prop
  store : S → Q → R → S → Prop
  external : S → E → R → S → Prop

def roles : RoleMap (Action Q E)
  | .worker _ => .output
  | .environment _ => .input

/-- External events may intervene between any two worker calls. -/
def compose (c : Contract S V Q E R) : TransitionSystem S (Action Q E) R where
  init := c.initial
  step s a r t := match a with
    | .worker q => c.permit (c.view s) q ∧ c.store s q r t
    | .environment e => c.external s e r t

theorem permission_respects (c : Contract S V Q E R) :
    Respects (Information.SameView c.view Eq) (c.permit ∘ c.view) :=
  respects_view _ _

/-- Token equality need only distinguish grants that can meet at a check. -/
def Separates {G T : Type} (meet : G → G → Prop) (token : G → T) :=
  ∀ g h, meet g h → g ≠ h → token g ≠ token h

theorem grant_eq_of_token {G T : Type} [DecidableEq G] {meet : G → G → Prop}
    {token : G → T} (safe : Separates meet token) {g h : G}
    (possible : meet g h) (same : token g = token h) : g = h := by
  by_cases eq : g = h
  · exact eq
  · exact False.elim (safe g h possible eq same)

end RequestResponse

namespace Lease

open RequestResponse Distributed.History

/-- Grant instances remain distinct even if a store reissues a token. -/
inductive Grant where
  | first | second
  deriving DecidableEq

inductive Request where
  | read
  | commit (grant : Grant)
  deriving DecidableEq

inductive Reply where
  | observed (grant : Grant)
  | transferred | accepted | refused
  deriving DecidableEq

inductive Policy where
  | strict | cached
  | token (value : Grant → Nat)

structure State where
  current : Grant
  cached : Option Grant
  written : Bool

/-- The worker may submit only the grant returned by its last read. -/
def permit (cache : Option Grant) : Request → Prop
  | .read => True
  | .commit g => cache = some g

/-- The cached contract trusts worker permission without revalidation. -/
def check : Policy → Grant → Grant → Bool
  | .strict, g, h => decide (g = h)
  | .cached, _, _ => true
  | .token value, g, h => decide (value g = value h)

/-- Successful writes consume the cached permission. Refusals leave the state intact. -/
def store (p : Policy) (s : State) : Request → Reply → State → Prop
  | .read, r, t => r = .observed s.current ∧ t = {s with cached := some s.current}
  | .commit g, r, t =>
    if check p g s.current then
      r = .accepted ∧ t = {s with cached := none, written := true}
    else r = .refused ∧ t = s

def start : State := ⟨.first, none, false⟩
def ready : State := ⟨.first, some .first, false⟩
def late : State := ⟨.second, some .first, false⟩
def committed : State := ⟨.second, none, true⟩

/-- A one-way handoff changes authority without updating the worker's view. -/
def contract (p : Policy) : Contract State (Option Grant) Request Unit Reply where
  initial s := s = start
  view := State.cached
  permit := permit
  store := store p
  external s _ r t :=
    s.current = .first ∧ r = .transferred ∧ t = {s with current := .second}

def service (p : Policy) := compose (contract p)

variable {p : Policy} {s t : State} {g : Grant}

theorem read_first : (service p).step start (.worker .read) (.observed .first) ready :=
  ⟨trivial, rfl, rfl⟩

theorem handoff : (service p).step ready (.environment ()) .transferred late :=
  ⟨rfl, rfl, rfl⟩

theorem normal_success : (service .strict).step ready (.worker (.commit .first))
    .accepted ⟨.first, none, true⟩ := ⟨rfl, rfl, rfl⟩

theorem late_refusal :
    (service .strict).step late (.worker (.commit .first)) .refused late :=
  ⟨rfl, rfl, rfl⟩

theorem cached_success :
    (service .cached).step late (.worker (.commit .first)) .accepted committed :=
  ⟨rfl, rfl, rfl⟩

theorem token_reuse :
    (service (.token fun _ => 0)).step late (.worker (.commit .first)) .accepted committed :=
  ⟨rfl, rfl, rfl⟩

/-- A fresh request can produce the very same reply and final state as cached_success. -/
theorem fresh_success : (service .strict).step ⟨.second, some .second, false⟩
    (.worker (.commit .second)) .accepted committed := ⟨rfl, rfl, rfl⟩

theorem check_of_success (h : (service p).step s (.worker (.commit g)) .accepted t) :
    check p g s.current = true := by
  have hs : store p s (.commit g) .accepted t := h.2
  simp only [store] at hs
  split at hs
  · assumption
  · cases hs.1

/-- The strict guard checks the grant at the write, even on unreachable states. -/
theorem current_of_success
    (h : (service .strict).step s (.worker (.commit g)) .accepted t) :
    g = s.current :=
  of_decide_eq_true (check_of_success h)

/-- A meeting relation can restrict token separation to relevant request/store pairs. -/
theorem current_of_token_success {value : Grant → Nat} {meet : Grant → Grant → Prop}
    (safe : Separates meet value) (possible : meet g s.current)
    (h : (service (.token value)).step s (.worker (.commit g)) .accepted t) :
    g = s.current :=
  grant_eq_of_token safe possible (of_decide_eq_true (check_of_success h))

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

end Lease
end Harmonia.Models
