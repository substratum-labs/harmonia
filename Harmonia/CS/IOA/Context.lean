import Harmonia.CS.IOA
import Harmonia.CS.Satisfaction

namespace Harmonia.Composition.Context
open Harmonia.CS.Satisfaction Harmonia.Composition

variable {W V E : Type}

/-- An evidence obligation per challenge. A bounded success is existential. -/
def Meets (runs safe : W → Prop) (need : E → Prop) (goal : E → W → Prop) :=
  Must runs safe ∧ ∀ e, need e → May runs (goal e)

theorem substitute {con abs safe : W → Prop} {need : E → Prop} {goal : E → W → Prop}
    (forward : ∀ w, con w → abs w)
    (supply : ∀ e, need e → ∀ w, abs w → goal e w → May con (goal e))
    (good : Meets abs safe need goal) : Meets con safe need goal := by
  refine ⟨fun w h => good.1 w (forward w h),fun e he => ?_⟩
  obtain ⟨w,hw,ok⟩ := good.2 e he
  exact supply e he w hw ok

/-- A fixed context constrains global words. view extracts the synchronized
    local word. No closure or implementability is required of the predicate. -/
def residual (context safe : W → Prop) (view : W → V) (v : V) :=
  ∀ w, context w → view w = v → safe w

theorem residual_iff (context safe : W → Prop) (view : W → V) (localRuns : V → Prop) :
    Must (fun w => context w ∧ localRuns (view w)) safe ↔
      Must localRuns (residual context safe view) := by
  constructor
  · rintro h _ yes w ctx rfl
    exact h w ⟨ctx,yes⟩
  · exact fun h w hw => h _ hw.2 w hw.1 rfl

variable {A S T U B : Type}
def language (L : IOA S A) (w : List A) := ∃ s t, L.init s ∧ L.Schedule s w t
def partner (L : IOA S A) (R : IOA T A) (w : List A) :=
  (∀ a ∈ w, L.roles a ≠ .absent ∨ R.roles a ≠ .absent) ∧ language R (R.project w)

theorem synchronize (L : IOA S A) (R : IOA T A) (c : Compatible L.roles R.roles)
    (w : List A) :
    language (L.product R c) w ↔ partner L R w ∧ language L (L.project w) := by
  constructor
  · rintro ⟨s,t,init,h⟩
    obtain ⟨cover,l,r⟩ := (L.product_schedule_iff R c s w t).mp h
    exact ⟨⟨cover,_,_,init.2,r⟩,_,_,init.1,l⟩
  · rintro ⟨⟨cover,u,v,hu,hv⟩,s,t,hs,ht⟩
    exact ⟨(s,u),(t,v),⟨hs,hu⟩,(L.product_schedule_iff R c _ _ _).mpr ⟨cover,ht,hv⟩⟩

theorem product_residual (L : IOA S A) (R : IOA T A) (c : Compatible L.roles R.roles)
    (safe : List A → Prop) :
    Must (language (L.product R c)) safe ↔
      Must (language L) (residual (partner L R) safe L.project) := by
  have eq := funext (fun w => propext (synchronize L R c w))
  rw [eq]
  exact residual_iff _ _ _ _

/-- A service witness needs one global word admitted by both components. -/
theorem witness (L : IOA S A) (R : IOA T A) (c : Compatible L.roles R.roles)
    (goal : List A → Prop) :
    May (language (L.product R c)) goal ↔
      ∃ w, partner L R w ∧ language L (L.project w) ∧ goal w := by
  constructor
  · rintro ⟨w,h,g⟩
    obtain ⟨r,l⟩ := (synchronize L R c w).mp h
    exact ⟨w,r,l,g⟩
  · rintro ⟨w,r,l,g⟩
    exact ⟨w,(synchronize L R c w).mpr ⟨r,l⟩,g⟩

theorem replace {L : IOA S A} {R : IOA T A} {X : IOA U A} {Y : IOA B A}
    (p : L.Simulation X) (q : R.Simulation Y)
    (c : Compatible L.roles R.roles) (d : Compatible X.roles Y.roles)
    (safe : List A → Prop) (need : E → Prop) (goal : E → List A → Prop)
    (supply : ∀ e, need e → ∀ w, (X.product Y d).Trace w → goal e w →
      May (L.product R c).Trace (goal e))
    (good : Meets (X.product Y d).Trace safe need goal) :
    Meets (L.product R c).Trace safe need goal :=
  substitute (fun _ => (p.product q c d).trace) supply good

end Harmonia.Composition.Context
