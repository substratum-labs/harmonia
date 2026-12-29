import Harmonia.CS.Challenges
import Harmonia.CS.Satisfaction
import Harmonia.CS.Execution.Path
import Harmonia.CS.Fairness
import Harmonia.CS.Probability

/-!
# Guarantees as challenge tests

The challenge fixes the input or scheduler. The candidate determines the
behaviors on which safety and service are tested.
-/

namespace Harmonia.CS.Guarantees

open Harmonia.Models Harmonia.CS Satisfaction

universe u v

section Execution

open Execution

variable {C : Type u} {I : Type v} {S A O : Type}
    (required : I → Prop) (system : C → I → TransitionSystem S A O)
    (admissible fair safe : I → Path S A O → Prop)
    (trigger response : I → Path S A O → Nat → Prop)

/-- Admissibility restricts maximal executions without changing the required inputs. -/
def execution : Challenges.Semantics C I (Path S A O → Prop) where
  required := required
  result c i p := p.Maximal (system c i) ∧ admissible i p

/-- Safety holds even on unfair runs. Fair runs must exist and answer every trigger. -/
def fairTest (i : I) (runs : Path S A O → Prop) : Prop :=
  May runs (fair i) ∧ Must runs (safe i) ∧
  Temporal.Progress (fun p => runs p ∧ fair i p) (trigger i) (response i)

theorem fair_solves (c : C) :
    (execution required system admissible).Solves (fairTest fair safe trigger response) c ↔
      ∀ i, required i →
        (∃ p : Path S A O, p.Maximal (system c i) ∧ admissible i p ∧ fair i p) ∧
        (∀ p : Path S A O, p.Maximal (system c i) → admissible i p → safe i p) ∧
        ∀ p : Path S A O, p.Maximal (system c i) → admissible i p → fair i p →
          Temporal.LeadsTo (trigger i p) (response i p) := by
  constructor
  · intro win i hi
    obtain ⟨⟨p, ⟨hm, ha⟩, hf⟩, safety, progress⟩ := win i hi
    exact ⟨⟨p, hm, ha, hf⟩, fun q m a => safety q ⟨m, a⟩,
      fun q m a f => progress q ⟨⟨m, a⟩, f⟩⟩
  · intro h i hi
    obtain ⟨⟨p, hm, ha, hf⟩, safety, progress⟩ := h i hi
    exact ⟨⟨p, ⟨hm, ha⟩, hf⟩, fun q hq => safety q hq.1 hq.2,
      fun q hq => progress q hq.1.1 hq.1.2 hq.2⟩

end Execution

section Random

open Probability

variable {C : Type u} {A R : Type} (build : C → System A R)
    (μ : Law) (safe goal : R → Prop)

/-- Each challenge fixes a scheduler whose actions see only earlier bits. -/
def randomized : Challenges.Semantics C (Scheduler A) (Tape → R) where
  required _ := True
  result c s t := build c (act s t) t

/-- Only progress may exclude a null event under the given law. -/
def randomTest (_ : Scheduler A) (run : Tape → R) : Prop :=
  (∀ t, safe (run t)) ∧ AlmostSure μ (fun t => goal (run t))

theorem random_solves (c : C) :
    (randomized build).Solves (randomTest μ safe goal) c ↔
      Probability.Safe (build c) safe ∧ Probability.AlmostSureProgress μ (build c) goal :=
  ⟨fun win => ⟨fun s => (win s trivial).1, fun s => (win s trivial).2⟩,
    fun h s _ => ⟨h.1 s, h.2 s⟩⟩

end Random
end Harmonia.CS.Guarantees
