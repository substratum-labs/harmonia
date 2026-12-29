import Harmonia.Verification.FloodSet.Replay

open Harmonia Harmonia.Models Harmonia.Models.FloodSet Harmonia.Models.FloodSet.Three
open Harmonia.Distributed.Core Harmonia.Verification

example : ¬ Joint.Rectangular ((protocol true 1).successors start crash) :=
  fun independent => asymmetric.2 (independent _ asymmetric.1)

example (g : Bool) :
    (∀ m t, (model g 1).step start (crash, m) () t →
      decision (singleton 0) t 0 = decision (singleton 0) t 1) ↔ g = true :=
  first_agreement_iff g

example : (after true false 2).view = (start 2).view ∧
    decision (singleton 0) start 2 = some 0 ∧ decision (singleton 0) (after true false) 2 = none :=
  ⟨rfl, rfl, rfl⟩

example : ¬ Composition.Respects
    (Distributed.Information.SameView (fun s : State 3 Nat => (s 2).view) Eq)
    (fun s => decision (singleton 0) s 2) :=
  stopped_observer.2

example : MinimumWitness true false 0 1 ∧ ¬ earlyClaim.Holds :=
  ⟨minimumReplay _ _ _ _ (by decide), (projectedCounterexample true false 0 1 (by decide)).refute⟩

example : (CS.FiniteTask.mk deadlineClaim.assumption (fun _ _ h => h.last)
    (fun _ _ => Agree)).Safe deadlineClaim.candidate :=
  (CS.FiniteTask.safe_iff_holds _ _).mpr deadline_safe
