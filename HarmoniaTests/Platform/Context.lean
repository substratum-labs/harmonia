import Harmonia.CS.IOA.Context

namespace HarmoniaTests.Platform.Context.Client
open Harmonia.Composition Harmonia.CS.Satisfaction Harmonia.Composition.Context

def source (ready : Bool) : IOA Unit Unit where
  roles _ := .output
  init _ := True
  initial := ⟨(),trivial⟩
  step _ _ _ := ready = true
  present _ := by decide
  inputEnabled _ _ h := by cases h

def sink : IOA Unit Unit where
  roles _ := .input
  init _ := True
  initial := ⟨(),trivial⟩
  step _ _ _ := True
  present _ := by decide
  inputEnabled _ _ _ := ⟨(),trivial⟩

theorem sync (b : Bool) : Compatible (source b).roles sink.roles :=
  by simp [Compatible,source,sink]

def network (b : Bool) := (source b).product sink (sync b)
def forward : (source false).Simulation (source true) where
  same := rfl
  rel _ _ := True
  start _ := ⟨(),trivial,trivial⟩
  matchStep _ _ := ⟨(),rfl,trivial⟩
def keep : sink.Simulation sink where
  same := rfl
  rel _ _ := True
  start _ := ⟨(),trivial,trivial⟩
  matchStep _ _ := ⟨(),trivial,trivial⟩

theorem one (b : Bool) : language (network b) [()] ↔ b = true := by
  constructor
  · rintro ⟨s,t,_,run⟩
    obtain ⟨m,e,_⟩ := ((network b).schedule_cons s () [] t).mp run
    exact e.2.1
  · intro h
    exact ⟨((),()),((),()),⟨trivial,trivial⟩,
      .cons (m := ((),())) ⟨.inl (by simp [source]),h,trivial⟩ .nil⟩

theorem gap :
    (∀ w, (network false).Trace w → (network true).Trace w) ∧
    (network true).Trace [()] ∧ ¬ (network false).Trace [()] := by
  refine ⟨fun _ => (forward.product keep (sync false) (sync true)).trace,?_,?_⟩
  · obtain ⟨s,t,init,run⟩ := (one true).mpr rfl
    exact ⟨s,[()],t,init,run,rfl⟩
  · rintro ⟨s,w,t,_,run,vis⟩
    cases w with
    | nil => cases vis
    | cons a w =>
      obtain ⟨_,e,_⟩ := ((network false).schedule_cons s a w t).mp run
      exact Bool.noConfusion (show false = true from e.2.1)
end HarmoniaTests.Platform.Context.Client

namespace HarmoniaTests.Platform.Context.Prefixes
open Harmonia.CS Harmonia.CS.Satisfaction Harmonia.Composition Harmonia.Composition.Context

variable {A S T : Type}
def closed (p : List A → Prop) := ∀ u v, p (u ++ v) → p u
def interior (p : List A → Prop) (w : List A) := ∀ u v, w = u ++ v → p u

theorem stays (p : List A → Prop) : closed (interior p) ∧ Must (interior p) p := by
  constructor
  · intro u v h a b e
    exact h a (b ++ v) (by rw [e,List.append_assoc])
  · exact fun w h => h w [] (List.append_nil w).symm

theorem greatest {q : List A → Prop} (p : List A → Prop) (h : closed q) :
    Must q p ↔ Must q (interior p) := by
  constructor
  · intro sub w ok a b eq
    subst w
    exact sub a (h a b ok)
  · exact fun sub w ok => (stays p).2 w (sub w ok)

theorem schedules (L : IOA S A) : closed (language L) := by
  rintro u v ⟨s,t,init,path⟩
  unfold IOA.Schedule at path
  rw [List.map_append] at path
  obtain ⟨m,first,_⟩ := Execution.split path
  exact ⟨s,m,init,first⟩

/-- The fixed-context safety check can use the largest prefix-closed
    sublanguage. This does not enforce input-enabledness or realizability. -/
theorem prefix_test (L : IOA S A) (R : IOA T A) (c : Compatible L.roles R.roles)
    (safe : List A → Prop) :
    Must (language (L.product R c)) safe ↔
    Must (language L) (interior (residual (partner L R) safe L.project)) :=
  (product_residual L R c safe).trans (greatest _ (schedules L))

/-- A prefix-closed residual may fail even the always-enabled input test. -/
theorem no_input_language (L : IOA S A) (a : A) (role : L.roles a = .input) :
    ¬ Must (language L) (interior (fun w => w = [])) := by
  obtain ⟨s,init⟩ := L.initial
  obtain ⟨t,h⟩ := L.inputEnabled s a role
  intro pass
  have bad : [a] = [] := (stays _).2 [a] (pass [a] ⟨s,t,init,.cons h .nil⟩)
  cases bad
end HarmoniaTests.Platform.Context.Prefixes

namespace HarmoniaTests.Platform.Context.Gap
open Harmonia.Composition.Context
/-- Both global predicates are prefix closed. A longer local word has no
    extension in this environment. It passes vacuously, its prefix fails. -/
theorem residual_gap :
    let q := residual (fun w : List Bool => w.length ≤ 1) (fun w => w = []) id
    q [true,true] ∧ ¬ q [true] := by
  constructor
  · intro w hw e
    change w = [true,true] at e
    subst w
    contradiction
  · exact fun h => (by decide : [true] ≠ []) (h [true] (by decide) rfl)
end HarmoniaTests.Platform.Context.Gap
