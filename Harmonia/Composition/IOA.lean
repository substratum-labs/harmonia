import Harmonia.Composition.Interface
import Harmonia.Core.Execution

/-! Open I/O automata with finite action schedules and synchronous shared actions. -/

namespace Harmonia.Composition

open Foundation

universe u v w x y

/-- Every input is accepted in every state. Outputs and private actions may block. -/
structure IOA (S : Type u) (A : Type v) where
  roles : RoleMap A
  init : S → Prop
  initial : ∃ s, init s
  step : S → A → S → Prop
  present : ∀ {s a t}, step s a t → roles a ≠ .absent
  inputEnabled : ∀ s a, roles a = .input → ∃ t, step s a t

namespace IOA

variable {S : Type u} {A : Type v} {T : Type w} {U : Type x} {V : Type y}
variable (L : IOA S A) (R : IOA T A)

/-- An action records the entire event, so its response carries no extra data. -/
def system : TransitionSystem S A Unit where
  init := L.init
  step s a _ t := L.step s a t

/-- A finite path between given states, without an initialization requirement. -/
def Schedule (s : S) (word : List A) (t : S) : Prop :=
  Execution L.system s (word.map fun a => (a, ())) t

theorem execution_iff (s : S) (labels : List (A × Unit)) (t : S) :
    Execution L.system s labels t ↔ L.Schedule s (labels.map Prod.fst) t := by
  simp [Schedule, List.map_map, Function.comp_def]

theorem schedule_cons (s : S) (a : A) (w : List A) (t : S) :
    L.Schedule s (a :: w) t ↔ ∃ m, L.step s a m ∧ L.Schedule m w t := by
  unfold Schedule
  rw [List.map_cons]
  constructor
  · intro h
    cases h with
    | cons step tail => exact ⟨_, step, tail⟩
  · rintro ⟨_, step, tail⟩
    exact .cons step tail

/-- Retain exactly the actions in the local signature, including private ones. -/
def project (w : List A) := w.filter fun a => L.roles a != .absent

/-- The visible word contains only inputs and outputs. -/
def external (w : List A) := w.filter fun a => L.roles a == .input || L.roles a == .output

/-- A finite external trace starts at some initial state. -/
def Trace (v : List A) : Prop :=
  ∃ s w t, L.init s ∧ L.Schedule s w t ∧ L.external w = v

/-- A producer owns a shared input. Unmatched and shared inputs remain open. -/
def jointRole : Role → Role → Role
  | .absent, r => r
  | .input, .absent => .input
  | .input, r => r
  | r, _ => r

theorem joint_present (l r : Role) :
    jointRole l r ≠ .absent ↔ l ≠ .absent ∨ r ≠ .absent := by
  cases l <;> cases r <;> decide

/-- A participant must step. An absent component must keep its state. -/
def LocalStep (s : S) (a : A) (t : S) : Prop :=
  if L.roles a = .absent then s = t else L.step s a t

private theorem local_enabled (s : S) (a : A)
    (h : L.roles a = .absent ∨ L.roles a = .input) : ∃ t, L.LocalStep s a t := by
  rcases h with h | h
  · exact ⟨s, by simp [LocalStep, h]⟩
  · simpa [LocalStep, h] using L.inputEnabled s a h

/-- Compatible components synchronize on each common name, including shared inputs. -/
def product (_ : Compatible L.roles R.roles) : IOA (S × T) A where
  roles a := jointRole (L.roles a) (R.roles a)
  init s := L.init s.1 ∧ R.init s.2
  initial := by
    obtain ⟨s, hs⟩ := L.initial
    obtain ⟨t, ht⟩ := R.initial
    exact ⟨(s,t), hs, ht⟩
  step s a t := (L.roles a ≠ .absent ∨ R.roles a ≠ .absent) ∧
    L.LocalStep s.1 a t.1 ∧ R.LocalStep s.2 a t.2
  present h := (joint_present _ _).mpr h.1
  inputEnabled s a h := by
    have inputs : (L.roles a = .absent ∨ L.roles a = .input) ∧
        (R.roles a = .absent ∨ R.roles a = .input) := by
      revert h
      cases L.roles a <;> cases R.roles a <;> decide
    obtain ⟨l, hl⟩ := L.local_enabled s.1 a inputs.1
    obtain ⟨r, hr⟩ := R.local_enabled s.2 a inputs.2
    exact ⟨(l,r), (joint_present _ _).mp (by rw [h]; decide), hl, hr⟩

private theorem project_cons (s : S) (a : A) (w : List A) (t : S) :
    L.Schedule s (L.project (a :: w)) t ↔
      ∃ m, L.LocalStep s a m ∧ L.Schedule m (L.project w) t := by
  by_cases h : L.roles a = .absent
  · simp [project, LocalStep, h]
  · simp [project, LocalStep, h, schedule_cons]

/-- A single covered word determines both local schedules, with their exact endpoints.
Conversely, the two paths for those projections reconstruct a product path. -/
theorem product_schedule_iff (c : Compatible L.roles R.roles) (s : S × T)
    (w : List A) (t : S × T) :
    (product L R c).Schedule s w t ↔
      (∀ a ∈ w, L.roles a ≠ .absent ∨ R.roles a ≠ .absent) ∧
      L.Schedule s.1 (L.project w) t.1 ∧ R.Schedule s.2 (R.project w) t.2 := by
  induction w generalizing s with
  | nil => simp [Schedule, project, Execution.nil_iff, Prod.ext_iff]
  | cons a w ih =>
    rw [schedule_cons, project_cons, project_cons, List.forall_mem_cons]
    constructor
    · rintro ⟨m, ⟨ha, hl, hr⟩, tail⟩
      obtain ⟨hw, l, r⟩ := (ih m).mp tail
      exact ⟨⟨ha, hw⟩, ⟨_, hl, l⟩, ⟨_, hr, r⟩⟩
    · rintro ⟨⟨ha, hw⟩, ⟨l, hl, pl⟩, ⟨r, hr, pr⟩⟩
      exact ⟨(l,r), ⟨ha, hl, hr⟩, (ih _).mpr ⟨hw, pl, pr⟩⟩

/-- Hide selected outputs without changing the transition relation or input obligations. -/
def hide (f : A → Bool) : IOA S A where
  roles a := if f a && L.roles a == .output then .internal else L.roles a
  init := L.init
  initial := L.initial
  step := L.step
  present h := by
    split
    · decide
    · exact L.present h
  inputEnabled s a h := by
    split at h
    · contradiction
    · exact L.inputEnabled s a h

theorem hide_external (f : A → Bool) (w : List A) :
    (L.hide f).external w =
      (L.external w).filter (fun a => !(f a && L.roles a == .output)) := by
  unfold external
  rw [List.filter_filter]
  apply List.filter_congr
  intro a _
  simp only [hide]
  cases L.roles a <;> cases f a <;> rfl

theorem hide_schedule (f : A → Bool) (s : S) (w : List A) (t : S) :
    (L.hide f).Schedule s w t ↔ L.Schedule s w t := Iff.rfl

/-- Hiding removes precisely the selected outputs from initialized traces. -/
theorem hide_trace_iff (f : A → Bool) (v : List A) :
    (L.hide f).Trace v ↔ ∃ w, L.Trace w ∧
      w.filter (fun a => !(f a && L.roles a == .output)) = v := by
  constructor
  · rintro ⟨s, w, t, hi, path, rfl⟩
    exact ⟨_, ⟨s, w, t, hi, path, rfl⟩, (L.hide_external f w).symm⟩
  · rintro ⟨_, ⟨s, w, t, hi, path, rfl⟩, rfl⟩
    exact ⟨s, w, t, hi, path, L.hide_external f w⟩

/-- A strong forward simulation matches every action, including private actions,
with a single target step under the same signature. The successor need not be unique. -/
structure Simulation (X : IOA U A) where
  same : L.roles = X.roles
  rel : S → U → Prop
  start : ∀ {s}, L.init s → ∃ u, X.init u ∧ rel s u
  matchStep : ∀ {s u a t}, rel s u → L.step s a t → ∃ v, X.step u a v ∧ rel t v

namespace Simulation

variable {L R} {X : IOA U A} {Y : IOA V A} (p : Simulation L X)

theorem schedule {s u w t} (h : p.rel s u) (path : L.Schedule s w t) :
    ∃ v, X.Schedule u w v ∧ p.rel t v := by
  induction w generalizing s u with
  | nil =>
    have e : s = t := Execution.nil_iff.mp path
    exact ⟨u, Execution.nil, e ▸ h⟩
  | cons a w ih =>
    obtain ⟨m, step, tail⟩ := (schedule_cons ..).mp path
    obtain ⟨n, next, related⟩ := p.matchStep h step
    obtain ⟨v, rest, last⟩ := ih related tail
    exact ⟨v, (schedule_cons ..).mpr ⟨n, next, rest⟩, last⟩

include p in
/-- Every initialized visible word transfers with the same underlying action word. -/
theorem trace {w} (h : L.Trace w) : X.Trace w := by
  obtain ⟨s, word, t, hi, path, rfl⟩ := h
  obtain ⟨u, hu, related⟩ := p.start hi
  obtain ⟨v, run, _⟩ := p.schedule related path
  exact ⟨u, word, v, hu, run, by unfold external; rw [p.same]⟩

private theorem localStep {s u a t} (h : p.rel s u) (step : L.LocalStep s a t) :
    ∃ v, X.LocalStep u a v ∧ p.rel t v := by
  unfold LocalStep at *
  rw [← p.same]
  split at step <;> rename_i ha
  · exact ⟨u, by simp [ha], step ▸ h⟩
  · simp only [ha, ↓reduceIte]
    exact p.matchStep h step

include p in
/-- Signature preservation transports compatibility to the target pair. -/
theorem compatible (q : Simulation R Y) (c : Compatible L.roles R.roles) :
    Compatible X.roles Y.roles := by
  rwa [← p.same, ← q.same]

/-- Componentwise strong simulations compose by matching the same joint event. -/
def product (q : Simulation R Y) (c : Compatible L.roles R.roles)
    (d : Compatible X.roles Y.roles) : Simulation (IOA.product L R c) (IOA.product X Y d) where
  same := by
    change (fun a => jointRole (L.roles a) (R.roles a)) =
      fun a => jointRole (X.roles a) (Y.roles a)
    rw [p.same, q.same]
  rel s u := p.rel s.1 u.1 ∧ q.rel s.2 u.2
  start h := by
    obtain ⟨l, hl, pl⟩ := p.start h.1
    obtain ⟨r, hr, pr⟩ := q.start h.2
    exact ⟨(l,r), ⟨hl, hr⟩, pl, pr⟩
  matchStep h step := by
    obtain ⟨l, hl, pl⟩ := p.localStep h.1 step.2.1
    obtain ⟨r, hr, pr⟩ := q.localStep h.2 step.2.2
    have covered := step.1
    rw [p.same, q.same] at covered
    exact ⟨(l,r), ⟨covered, hl, hr⟩, pl, pr⟩

end Simulation
end IOA
end Harmonia.Composition
