import Harmonia.Models.Problem
import Harmonia.Distributed.Algorithms.Lease

namespace Harmonia.Models

namespace Lease

open RequestResponse

abbrev Call := Action Request Unit
abbrev Worker := Option Grant → Request → Prop

/-- The worker can restrict requests using only its cache. The environment
supplies the storage policy, and handoff remains open throughout. -/
def storage (policy : Policy) : Model Unit Policy Worker State Call Reply where
  allowed _ p := p = policy
  compatible _ _ worker := ∀ cache q, worker cache q → permit cache q
  build _ p worker := compose { contract p with permit := worker }

/-- The worker's submitted grant must be current immediately before acceptance. -/
def Current (s : State) (a : Call) (r : Reply) (_ : State) :=
  ∀ g, a = .worker (.commit g) → r = .accepted → g = s.current

/-- Observe the whole path, preserving each request and its own prestate.
No scheduling or reply assumption excludes a race. -/
def writeTask : CS.FiniteTask Unit Policy State Call Reply (History State Call Reply) where
  assumption _ _ _ := True
  obs _ _ h := h
  accepts _ _ := History.Every Current

def writeClaim (p : Policy) : Claim (storage p) :=
  writeTask.claim ⟨permit, fun _ _ _ _ _ h => h⟩

def stale : History State Call Reply :=
  .cons start (.worker .read) (.observed .first)
    (.cons ready (.environment ()) .transferred
      (.cons late (.worker (.commit .first)) .accepted (.nil committed)))

theorem staleBad : (writeClaim .cached).Counterexample := by
  refine ⟨(), .cached, stale, ⟨rfl, ⟨rfl, read_first (p := .cached),
    handoff (p := .cached), cached_success, trivial⟩, trivial⟩, ?_⟩
  intro ok
  exact Grant.noConfusion (ok.2.2.1 .first rfl rfl)

/-- Even within one store policy the same response and poststate can come
from a stale grant or a fresh grant. Keep the request and prestate. -/
theorem no_post_classifier :
    ¬ ∃ classify : Reply → State → Prop, ∀ s a r t,
      (service .cached).step s a r t → (classify r t ↔ Current s a r t) := by
  rintro ⟨classify, correct⟩
  have fresh : (service .cached).step ⟨.second, some .second, false⟩
      (.worker (.commit .second)) .accepted committed := ⟨rfl, rfl, rfl⟩
  have good : classify .accepted committed := by
    apply (correct _ _ _ _ fresh).2
    rintro g eq _
    cases eq
    rfl
  exact Grant.noConfusion ((correct _ _ _ _ cached_success).1 good .first rfl rfl)

theorem strict_safe : (writeClaim .strict).Holds := by
  rintro _ p h ⟨allowed, ⟨_, steps⟩, _⟩
  change p = Policy.strict at allowed
  subst p
  apply History.Every.mono steps
  rintro s a r t step g rfl rfl
  exact current_of_success step

/-- A normal read and successful write without handoff must be possible. -/
def Normal (h : History State Call Reply) :=
  h.labels = [(.worker .read, .observed .first), (.worker (.commit .first), .accepted)]

/-- An implementation that never accepts a commit cannot realize normal service,
even if it admits reads and explicit refusals. -/
theorem reject_all {T : Foundation.TransitionSystem State Call Reply}
    (reject : ∀ s g t, ¬ T.step s (.worker (.commit g)) .accepted t) :
    ¬ ∃ h, h.Valid T ∧ Normal h := by
  rintro ⟨h, valid, normal⟩
  have path := History.execution valid.2
  rw [show h.labels = _ from normal] at path
  cases path with
  | cons _ tail =>
    cases tail with
    | cons step _ => exact reject _ _ _ step

def Useful (p : Policy) := (writeClaim p).Serves (fun _ _ => True) (fun _ _ => Normal)

theorem normal_useful (p : Policy)
    (ok : (service p).step ready (.worker (.commit .first)) .accepted ⟨.first, none, true⟩) :
    Useful p := by
  intro i e allowed _
  change e = p at allowed
  subst e
  exact ⟨.cons start (.worker .read) (.observed .first)
    (.cons ready (.worker (.commit .first)) .accepted (.nil ⟨.first, none, true⟩)),
    ⟨rfl, ⟨rfl, read_first (p := p), ok, trivial⟩, trivial⟩, rfl⟩

theorem strict_useful : Useful .strict := normal_useful _ normal_success

theorem cached_useful : Useful .cached := normal_useful _ ⟨rfl, rfl, rfl⟩

theorem strict_live : (writeClaim .strict).Nonvacuous := by
  obtain ⟨h, ok, _⟩ := strict_useful () .strict rfl trivial
  exact ⟨(), .strict, h, ok⟩
end Lease
end Harmonia.Models
