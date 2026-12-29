import Harmonia.Distributed.Models.RequestResponse
import Harmonia.Distributed.Models.Storage

namespace Harmonia.Models.Lease

open RequestResponse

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

end Harmonia.Models.Lease
