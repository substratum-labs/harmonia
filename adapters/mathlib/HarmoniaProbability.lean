import Harmonia.CS.Probability
import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
import Mathlib.MeasureTheory.MeasurableSpace.Constructions

/-! Probability measures on infinite bit tapes induce qualitative laws. -/

open MeasureTheory

namespace Harmonia.CS.Probability

variable (μ : Measure Tape) [IsProbabilityMeasure μ]

/-- A tape event is null when its outer measure is zero, even if it is not measurable. -/
def Law.ofMeasure : Law where
  null e := μ {t | e t} = 0
  empty := measure_empty
  smaller := fun h sub => measure_mono_null (fun t ht => sub t ht) h
  union := fun ha hb => measure_union_null ha hb
  proper := by simp

/-- Qualitative almost certainty agrees with Mathlib's almost-everywhere filter. -/
theorem almostSure_iff_ae (p : Event) :
    AlmostSure (Law.ofMeasure μ) p ↔ ∀ᵐ t ∂μ, p t := by
  constructor
  · rintro ⟨bad, hbad, hp⟩
    apply ae_iff.mpr
    exact measure_mono_null (fun t ht => Classical.byContradiction (fun hn => ht (hp t hn))) hbad
  · intro h
    exact ⟨fun t => ¬ p t, ae_iff.mp h, fun _ ht => Classical.byContradiction ht⟩

/-- Each scheduler may have its own null set of tapes on which progress fails. -/
theorem almostSureProgress_iff_ae {A R : Type} (sys : System A R) (goal : R → Prop) :
    AlmostSureProgress (Law.ofMeasure μ) sys goal ↔
      ∀ s : Scheduler A, ∀ᵐ t ∂μ, goal (sys (act s t) t) :=
  forall_congr' fun _ => almostSure_iff_ae μ _

/-- A countable family of almost sure tape events holds simultaneously almost surely. -/
theorem almostSure_countable {ι : Type*} [Countable ι] (p : ι → Event)
    (h : ∀ i, AlmostSure (Law.ofMeasure μ) (p i)) :
    AlmostSure (Law.ofMeasure μ) (fun t => ∀ i, p i t) :=
  (almostSure_iff_ae μ _).mpr (ae_all_iff.mpr fun i => (almostSure_iff_ae μ _).mp (h i))

end Harmonia.CS.Probability
