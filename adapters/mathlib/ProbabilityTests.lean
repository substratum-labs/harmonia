import HarmoniaProbability
import Mathlib.MeasureTheory.Measure.Dirac.Basic

open MeasureTheory Harmonia.CS.Probability

example (t : Tape) (p : Event) :
    AlmostSure (Law.ofMeasure (Measure.dirac t)) p ↔ p t := by
  rw [almostSure_iff_ae, ae_dirac_eq, Filter.eventually_pure]

example (μ : Measure Tape) [IsProbabilityMeasure μ] (p : Nat → Event)
    (h : ∀ n, AlmostSure (Law.ofMeasure μ) (p n)) :
    AlmostSure (Law.ofMeasure μ) (fun t => ∀ n, p n t) :=
  almostSure_countable μ p h

example (t : Tape) :
    AlmostSureProgress (Law.ofMeasure (Measure.dirac t))
      (fun (a : Nat → Nat) u => u (a 0)) (fun b => ∃ n, t n = b) := by
  rw [almostSureProgress_iff_ae]
  intro s
  rw [ae_dirac_eq, Filter.eventually_pure]
  exact ⟨act s t 0, rfl⟩

example (t : Tape) :
    ¬ AlmostSure (Law.ofMeasure (Measure.dirac t)) (fun u => u 0 ≠ t 0) := by
  rw [almostSure_iff_ae, ae_dirac_eq, Filter.eventually_pure]
  exact fun h => h rfl
