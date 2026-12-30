import Harmonia.CS.Control
import Harmonia.CS.Satisfaction

/-!
# Challenges and uniform strategies

The problem fixes the required domain before a candidate is chosen.
A single candidate must pass the test on that entire domain.
-/
namespace Harmonia.CS.Challenges
open Harmonia.Models Harmonia.CS.Satisfaction

universe u v w z

/-- A candidate is fixed before testing all required challenges.
The result type can be a set of histories, a law, or another semantic object. -/
structure Semantics (A : Type u) (E : Type v) (X : Type w) where
  required : E → Prop
  result : A → E → X

namespace Semantics

variable {A : Type u} {E : Type v} {X : Type w}
    (g : Semantics A E X) (test : E → X → Prop)

def Solves (a : A) := ∀ e, g.required e → test e (g.result a e)

def Realizable := ∃ a, g.Solves test a

def Impossible := ¬ g.Realizable test

def Solutions := {a : A // g.Solves test a}

theorem solution_iff : g.Realizable test ↔ Nonempty (g.Solutions test) :=
  ⟨fun ⟨a, h⟩ => ⟨⟨a, h⟩⟩, fun ⟨s⟩ => ⟨s.val, s.property⟩⟩

theorem counterexample_suffices
    (bad : ∀ a, ∃ e, g.required e ∧ ¬ test e (g.result a e)) :
    g.Impossible test := by
  rintro ⟨a, win⟩
  obtain ⟨e, allowed, fail⟩ := bad a
  exact fail (win e allowed)

/-- For a finite list the positive direction only needs checker soundness. -/
theorem synthesis_sound (xs : List A) (check : A → Bool)
    (sound : ∀ a, check a = true → g.Solves test a) {a : A}
    (hit : xs.find? check = some a) : g.Solves test a :=
  sound a (List.find?_some hit)

/-- Exhaustion implies full impossibility only with candidate coverage and completeness. -/
theorem exhaustion (xs : List A) (check : A → Bool)
    (covers : ∀ a, a ∈ xs)
    (complete : ∀ a, g.Solves test a → check a = true)
    (empty : xs.find? check = none) : g.Impossible test := by
  rintro ⟨a, win⟩
  exact (List.find?_eq_none.mp empty a (covers a)) (complete a win)
end Semantics

section FiniteBridge

variable {I E D S A O : Type} {M : Model I E D S A O} {V : Type u}
    (p : FiniteProblem M V)

/-- Challenge a candidate on each allowed input and environment pair. -/
def finite : Semantics (Candidate M) (I × E) (History S A O → Prop) where
  required z := M.allowed z.1 z.2
  result a z := (p.task.claim a).Admits z.1 z.2

/-- Safety and useful service inspect the same histories at the same pair. -/
def finiteTest (z : I × E) (runs : History S A O → Prop) : Prop :=
  Must runs (p.task.accepts z.1 z.2 ∘ p.task.obs z.1 z.2) ∧
  (p.useful z.1 z.2 → May runs (p.success z.1 z.2))

theorem finite_solves (a : Candidate M) :
    (finite p).Solves (finiteTest p) a ↔ p.Solves a := by
  rw [Satisfaction.task_iff]
  exact ⟨fun win i e => win (i, e), fun h z => h z.1 z.2⟩

theorem finite_realizable :
    (finite p).Realizable (finiteTest p) ↔ p.Realizable :=
  exists_congr (finite_solves p)

theorem finite_impossible :
    (finite p).Impossible (finiteTest p) ↔ p.Impossible :=
  not_congr (finite_realizable p)

/-- A replay violating safety refutes this candidate even outside useful service. -/
theorem finite_refute (a : Candidate M) (bad : (p.task.claim a).Counterexample) :
    ¬ (finite p).Solves (finiteTest p) a :=
  fun win => p.not_solves_of_counterexample a bad ((finite_solves p a).mp win)

end FiniteBridge

section LocalChoice

variable {W : Type u} {V : Type v} {D : Type w}
    (view : W → V) (legal : W → D → Prop) (goal : W → D → Prop)

/-- One decision per view must work everywhere that view can arise.
Total rules also need a default value at views with empty fibers. -/
theorem per_view :
    (∃ s : Strategy view legal, ∀ w, goal w (s.choose (view w))) ↔
    ∃ rule : V → D, ∀ v w, view w = v → legal w (rule v) ∧ goal w (rule v) := by
  constructor
  · rintro ⟨s, h⟩
    exact ⟨s.choose, fun _ w eq => eq ▸ And.intro (s.legal w) (h w)⟩
  · rintro ⟨r, h⟩
    exact ⟨⟨r, fun w => (h _ w rfl).1⟩, fun w => (h _ w rfl).2⟩

/-- Additional information can be ignored when the choice domain is unchanged. -/
theorem emulate {U : Type z} (richer : W → U) (forget : U → V)
    (obs : ∀ w, forget (richer w) = view w) (s : Strategy view legal) :
    ∃ r : Strategy richer legal, ∀ w, r.choose (richer w) = s.choose (view w) := by
  let rule := fun u => s.choose (forget u)
  have same (w : W) : rule (richer w) = s.choose (view w) := congrArg s.choose (obs w)
  exact ⟨⟨rule, fun w => (same w).symm ▸ s.legal w⟩, same⟩

end LocalChoice

section Resolution

universe t

variable {W : Type u} {V : Type v} {D : Type w} {R : Type z} {X : Type t}
    {view : W → V} {legal : W → D → Prop}

/-- A strategy controls only the action. Each required environment reply must
admit a resolution, and every possible resolution must meet the goal. -/
def Winning (s : Strategy view legal) (required : W → R → Prop)
    (resolve : W → D → R → X → Prop) (goal : W → X → Prop) : Prop :=
  ∀ w r, required w r →
    (∃ x, resolve w (s.choose (view w)) r x) ∧
    ∀ x, resolve w (s.choose (view w)) r x → goal w x

/-- The joint resolution relation supplies a set of outcomes for each
world and reply. Only the action is selected from the strategy's view. -/
def joint (view : W → V) (legal : W → D → Prop) (required : W → R → Prop)
    (resolve : W → D → R → X → Prop) :
    Semantics (Strategy view legal) (W × R) (X → Prop) where
  required z := required z.1 z.2
  result s z := resolve z.1 (s.choose (view z.1)) z.2

theorem winning_iff (s : Strategy view legal) (required : W → R → Prop)
    (resolve : W → D → R → X → Prop) (goal : W → X → Prop) :
    Winning s required resolve goal ↔
      (joint view legal required resolve).Solves
        (fun z outcomes => (∃ x, outcomes x) ∧ ∀ x, outcomes x → goal z.1 x) s :=
  ⟨fun win z => win z.1 z.2, fun solves w r => solves (w, r)⟩

end Resolution
end Harmonia.CS.Challenges
