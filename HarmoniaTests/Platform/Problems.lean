import Harmonia.Models.Cases

namespace HarmoniaTests.Platform.Problems

open Harmonia.Models Harmonia.Foundation

section
open FloodSet FloodSet.Three

example : ¬ earlyClaim.Holds := earlyBad.refute
example : deadlineClaim.Holds := deadline_safe
example : deadlineClaim.Nonvacuous := deadline_live

-- A partial schedule cannot stand in for the decision deadline.
example : ¬ deadlineClaim.Admits () ()
    (.cons start (first true false) () (.nil (after true false))) := by
  rintro ⟨_, _, x, y, shape⟩
  simp [History.labels] at shape

example : ¬ History.Always Agree
    (.cons start (first true false) ()
      (.cons (after true false) later () (.nil ((protocol false 1).run start (schedule true false) 2)))) :=
  fun ok => Nat.zero_ne_one (ok.2.1 0 1 0 1 disagreement.2.2.1 disagreement.2.2.2)

end

section
open Lease

example : ¬ (writeClaim .cached).Holds := staleBad.refute
example : (writeClaim .strict).Holds := strict_safe
example : Useful .cached := cached_useful
example : Useful .strict := strict_useful

-- Even a candidate that intends to use an impossible assumption must compose.
example : ¬ ∃ c : Candidate (storage .strict), c.algorithm none (.commit .first) := by
  rintro ⟨c, bad⟩
  have eq : none = some Grant.first := c.compatible () .strict rfl _ _ bad
  cases eq

example : ¬ (writeClaim .strict).Admits () .cached stale := by
  intro ok
  have eq : Policy.cached = .strict := ok.1
  cases eq

def emptyScope := { writeClaim .strict with assumption := fun _ _ _ => False }

example : emptyScope.Holds := strict_safe.strengthen (fun _ _ _ h => False.elim h)
example : ¬ emptyScope.Nonvacuous := by
  rintro ⟨_, _, _, _, _, bad⟩
  exact bad

def FirstCurrent (s : State) (a : Call) (r : Reply) (_ : State) :=
  a = .worker (.commit .first) → r = .accepted → Grant.first = s.current

example : ({ writeClaim .strict with goal := fun _ _ => History.Every FirstCurrent }).Holds :=
  strict_safe.weaken (fun _ _ _ ok => History.Every.mono ok (fun _ _ _ _ edge => edge .first))

-- A missing read disables the call entirely. A stale cache enables a refused call.
example (r : Reply) (t : State) :
    ¬ (service .strict).step start (.worker (.commit .first)) r t := by
  intro step
  have eq : none = some Grant.first := step.1
  cases eq

example : (writeClaim .strict).Admits () .strict
    (.cons start (.worker .read) (.observed .first)
      (.cons ready (.environment ()) .transferred
        (.cons late (.worker (.commit .first)) .refused (.nil late)))) :=
  ⟨rfl, ⟨rfl, read_first (p := .strict), handoff (p := .strict), late_refusal, trivial⟩, trivial⟩

-- Refreshing after transfer reaches the same poststate as stale acceptance.
example : (writeClaim .cached).Admits () .cached
    (.cons start (.worker .read) (.observed .first)
      (.cons ready (.environment ()) .transferred
        (.cons late (.worker .read) (.observed .second)
          (.cons ⟨.second, some .second, false⟩ (.worker (.commit .second))
            .accepted (.nil committed))))) :=
  ⟨rfl, ⟨rfl, read_first (p := .cached), handoff (p := .cached),
    ⟨trivial, rfl, rfl⟩, ⟨rfl, rfl, rfl⟩, trivial⟩, trivial⟩

def refusing : TransitionSystem State Call Reply :=
  RequestResponse.compose { contract .strict with
    store := fun s q r t => match q with
      | .read => store .strict s .read r t
      | .commit _ => r = .refused ∧ t = s }

example : (History.cons start (.worker .read) (.observed .first)
    (.cons ready (.worker (.commit .first)) .refused (.nil ready))).Valid refusing :=
  ⟨rfl, read_first (p := .strict), ⟨rfl, rfl, rfl⟩, trivial⟩

theorem no_accept (s : State) (g : Grant) (t : State) :
    ¬ refusing.step s (.worker (.commit g)) .accepted t :=
  fun step => Reply.noConfusion step.2.1

example : (direct refusing (fun _ => True) (History.Every Current)).Holds := by
  apply (direct_iff _ _ _).2
  intro _ valid _
  apply History.Every.mono valid.2
  rintro s a r t step g rfl rfl
  exact False.elim (no_accept s g t step)

example : ¬ ∃ h, h.Valid refusing ∧ Normal h :=
  reject_all no_accept

end
end HarmoniaTests.Platform.Problems
