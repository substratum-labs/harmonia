import Harmonia.CS.Execution.Path
import Harmonia.CS.Realization
import Harmonia.CS.Satisfaction
import Harmonia.CS.Challenges

namespace HarmoniaTests.Platform.SemanticLaws
open Harmonia.CS

#check Execution.Path.representation
#check Execution.Path.order_iff
#check Execution.Path.infinite_iff
#check Realization.finite_iff
#check Satisfaction.task_iff
#check Challenges.finite_solves
#check Challenges.finite_realizable
#check Challenges.finite_impossible
#check Challenges.per_view
#check Challenges.emulate
#check Challenges.Winning
#check Satisfaction.must_ref
#check Satisfaction.may_ref
#check Challenges.winning_iff

open Harmonia.CS (TransitionSystem)

private def idle : Execution.Path Unit Unit Unit :=
  ⟨(), fun _ => none, fun _ _ => rfl⟩

private def system (enabled : Prop) : TransitionSystem Unit Unit Unit where
  init _ := True
  step _ _ _ _ := enabled

private theorem idle_valid (enabled : Prop) : idle.Valid (system enabled) :=
  ⟨trivial, by intro i _ a o t h; cases h⟩

private theorem idle_stop : idle.StoppedAt 0 :=
  ⟨rfl, fun j h => False.elim (Nat.not_lt_zero j h)⟩

/-- Deadlock is maximal, but stopping with an enabled transition is not. -/
theorem deadlock :
    idle.Stopped ∧ idle.Maximal (system False) ∧ ¬ idle.Infinite ∧
      ¬ idle.Maximal (system True) := by
  refine ⟨⟨0, idle_stop⟩, ⟨idle_valid _, fun _ _ _ _ _ h => h⟩, ?_, ?_⟩
  · intro h
    obtain ⟨_, e⟩ := h 0
    cases e
  · exact fun h => h.2 0 idle_stop () () () trivial

private def forever : Execution.Path Unit Unit Unit where
  start := ()
  ev _ := some ((), (), ())
  stop _ h := by cases h

example : ∀ n i, i < n → ∃ x, Execution.Path.atEv (forever.fam n) i = some x :=
  forever.infinite_iff.mp (fun _ => ⟨_, rfl⟩)

open Realization

def parity : Machine Unit Bool Bool where
  init := false
  next b _ := !b
  emit b _ := !b

theorem parity_finite : FiniteReach parity := by
  refine ⟨[true, false], fun h => ?_⟩
  cases parity.mem h <;> simp

example : FiniteResiduals parity.act :=
  (finite_iff _).mp ⟨Bool, parity, parity_finite, rfl⟩

/-- Read push (true) and pop (false), saturating at zero. Report whether the
queue was empty immediately before each operation. -/
def counter : Machine Bool Bool Nat where
  init := 0
  next n b := if b then n + 1 else n - 1
  emit n _ := decide (n = 0)

theorem up (n start : Nat) :
    (List.replicate n true).foldl counter.next start = start + n := by
  induction n generalizing start with
  | zero => rfl
  | succ n ih =>
    rw [List.replicate_succ, List.foldl_cons, ih]
    change start + 1 + n = _
    omega

theorem down (n start : Nat) :
    (List.replicate n false).foldl counter.next start = start - n := by
  induction n generalizing start with
  | zero => rfl
  | succ n ih =>
    rw [List.replicate_succ, List.foldl_cons, ih]
    change start - 1 - n = _
    omega

theorem distinguish {n k : Nat} (lt : n < k) :
    residual counter.act (List.replicate n true) ≠
      residual counter.act (List.replicate k true) := by
  intro eq
  have he := congrArg (fun f : Policy Bool Bool => f (List.replicate n false) true) eq
  simp only [residual, Machine.act, Machine.mem, List.foldl_append, up, down] at he
  change decide (0 + n - n = 0) = decide (0 + k - n = 0) at he
  simp [show k - n ≠ 0 by omega] at he

theorem counter_infinite : ¬ FiniteResiduals counter.act := by
  rintro ⟨cover, all⟩
  let f := fun n : Nat => residual counter.act (List.replicate n true)
  have inj : ∀ ⦃i j⦄, f i = f j → i = j := by
    intro i j eq
    rcases Nat.lt_trichotomy i j with lt | same | gt
    · exact False.elim (distinguish lt eq)
    · exact same
    · exact False.elim (distinguish gt eq.symm)
  have avoid : ∀ l : List (Policy Bool Bool), ∀ b : Nat, (∀ n ≥ b, f n ∈ l) → False := by
    intro l
    induction l with
    | nil =>
      intro b hits
      exact List.not_mem_nil (hits b (Nat.le_refl _))
    | cons x xs ih =>
      intro b hits
      have no : ∀ n, f n ≠ x := by
        intro n eq
        apply ih (b + n + 1)
        intro k hk
        have bound := Nat.le_trans (Nat.le_add_right b (n + 1)) hk
        rcases List.mem_cons.mp (hits k bound) with h | h
        · have same := inj (h.trans eq.symm)
          have lt := Nat.lt_of_lt_of_le (Nat.lt_succ_of_le (Nat.le_add_left n b)) hk
          exact False.elim (Nat.ne_of_lt lt same.symm)
        · exact h
      apply ih b
      exact fun n hn => (List.mem_cons.mp (hits n hn)).resolve_left (no n)
  exact avoid cover 0 (fun _ _ => all _)

theorem no_finite_counter : ¬ ∃ (Q : Type) (m : Machine Bool Bool Q),
    FiniteReach m ∧ m.act = counter.act :=
  fun h => counter_infinite ((finite_iff _).mp h)

example : counter.act [true, false] true = true := by decide
example : counter.act [true, true, false] true = false := by decide
example : parity.act [(), ()] () = true := by decide


open Challenges

/-- Every candidate passes a nonempty hand-picked set of opponents.
The required domain also includes the opponent matching the candidate. -/
theorem filtered :
    (∀ a : Bool, (∃ e : Bool, e ≠ a) ∧ ∀ e : Bool, e ≠ a → a ≠ e) ∧
    (Semantics.mk (fun _ : Bool => True) (fun a : Bool => fun _ => a)).Impossible
      (fun e a => a ≠ e) := by
  constructor
  · intro a
    exact ⟨⟨!a, by cases a <;> decide⟩, fun _ h => Ne.symm h⟩
  · apply Semantics.counterexample_suffices
    exact fun a => ⟨a, trivial, fun h => h rfl⟩

private def legal (_ _ : Unit) : Prop := True
private def replies (_ : Unit) (_ : Bool) : Prop := True
private def resolve (_ _ : Unit) (reply outcome : Bool) := outcome = reply
private def goal (_ : Unit) (x : Bool) := x = true

/-- Giving the controller the reply as well as the action changes the winner. -/
theorem changesWinner :
    (∃ a r, legal () a ∧ replies () r ∧ (∃ x, resolve () a r x) ∧
      ∀ x, resolve () a r x → goal () x) ∧
    ¬ ∃ s : Strategy id legal, Winning s replies resolve goal := by
  refine ⟨⟨(), true, trivial, trivial, ⟨true, rfl⟩, fun _ h => h⟩, ?_⟩
  rintro ⟨s, win⟩
  cases (win () false trivial).2 false rfl

/-- Neither an unresolved reply nor one good outcome among many suffices. -/
example (s : Strategy id legal) :
    ¬ Winning s replies (fun _ _ _ _ => False) goal := by
  intro win
  obtain ⟨_, impossible⟩ := (win () true trivial).1
  exact impossible

example (s : Strategy id legal) :
    ¬ Winning s replies (fun _ _ _ _ => True) goal := by
  intro win
  cases (win () true trivial).2 false trivial

example : ¬ ∃ s : Strategy (fun _ : Bool => ()) (fun _ _ : Bool => True),
    ∀ b : Bool, s.choose () = b := by
  rintro ⟨s, h⟩
  exact Bool.noConfusion ((h false).symm.trans (h true))

end HarmoniaTests.Platform.SemanticLaws
