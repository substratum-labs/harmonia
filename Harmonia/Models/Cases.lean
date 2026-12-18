import Harmonia.Models.Problem
import Harmonia.Models.Rounds
import Harmonia.Models.RequestResponse

namespace Harmonia.Models

namespace FloodSet.Three

/-- Compare all actual decisions at this point, including any node that may stop later. -/
def Agree (s : State 3 Nat) :=
  ∀ i j v w, decision (singleton 0) s i = some v →
    decision (singleton 0) s j = some w → v = w

/-- Node two crashes in round one. Both first-round delivery bits remain free. -/
def earlyClaim := direct (model false 1)
  (fun h => ∃ x y, h.labels = [(first x y, ())]) (History.Terminal Agree)

theorem earlyBad : earlyClaim.Counterexample := by
  refine ⟨(), (), .cons start (first true false) () (.nil (after true false)),
    ⟨trivial, ⟨disagreement.1, disagreement.2.1, trivial⟩, true, false, rfl⟩, ?_⟩
  intro agree
  exact Nat.zero_ne_one (agree 0 1 0 1 disagreement.2.2.1 disagreement.2.2.2)

/-- Only the four two-round schedules with the specified second broadcast.
This makes no assertion about other crash patterns or longer histories. -/
def deadlineClaim := direct (model false 1)
  (fun h => ∃ x y, h.labels = [(first x y, ()), (later, ())]) (History.Terminal Agree)

theorem deadline_witness (x y : Bool) :
    deadlineClaim.Admits () () (.cons start (first x y) ()
      (.cons (after x y) later () (.nil ((protocol false 1).run start (schedule x y) 2)))) :=
  ⟨trivial, ⟨rfl, first_legal x y, second_legal x y, trivial⟩, x, y, rfl⟩

theorem deadline_live : deadlineClaim.Nonvacuous :=
  ⟨(), (), _, deadline_witness true false⟩

private theorem agree_two (x y : Bool) :
    Agree ((protocol false 1).run start (schedule x y) 2) := by
  have common (i : Fin 3) (v : Nat) (hv : verdict 2 x y i = some v) :
      verdict 2 x y 0 = some v := by
    have split : i = 0 ∨ i = 1 ∨ i = 2 := by omega
    rcases split with rfl | rfl | rfl
    · exact hv
    · exact (repaired x y).trans hv
    · cases x <;> cases y <;> cases hv
  intro i j v w hv hw
  exact Option.some.inj ((common i v hv).symm.trans (common j w hw))

theorem deadline_safe : deadlineClaim.Holds := by
  apply (direct_iff _ _ _).2
  rintro h ⟨init, steps⟩ ⟨x, y, shape⟩
  match h with
  | .nil _ | .cons _ _ _ (.nil _) | .cons _ _ _ (.cons _ _ _ (.cons ..)) =>
    simp [History.labels] at shape
  | .cons s a _ (.cons m b _ (.nil t)) =>
    simp only [History.labels, List.cons.injEq, Prod.mk.injEq] at shape
    obtain ⟨⟨rfl, _⟩, ⟨rfl, _⟩, _⟩ := shape
    change s = start at init
    subst s
    have mid : m = after x y := steps.1.2
    subst m
    have final : t = (protocol false 1).run start (schedule x y) 2 := steps.2.1.2
    subst t
    exact agree_two x y

end FloodSet.Three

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

/-- No scheduling or reply assumption excludes a race. -/
def writeClaim (p : Policy) : Claim (storage p) :=
  ⟨⟨permit, fun _ _ _ _ _ h => h⟩, fun _ _ _ => True, fun _ _ => History.Every Current⟩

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
