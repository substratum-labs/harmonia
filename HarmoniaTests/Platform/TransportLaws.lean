import Harmonia.Verification.Transport

namespace HarmoniaTests.TransportLaws
open Harmonia.CS Harmonia.Models Harmonia.Verification

/-- false refuses all work. true allows one acknowledged request, then stops. -/
def sys (b : Bool) : TransitionSystem Bool Unit Unit where
  init s := s = false
  step s _ _ t := b = true ∧ s = false ∧ t = true

def model : Model Unit Unit Bool Bool Unit Unit :=
  ⟨fun _ _ => True, fun _ _ _ => True, fun _ _ b => sys b⟩
def candidate (b : Bool) : Candidate model := ⟨b, fun _ _ _ => trivial⟩

def task : FiniteTask Unit Unit Bool Unit Unit Nat :=
  ⟨fun _ _ _ => True, fun _ _ h => h.labels.length, fun _ _ k => k ≤ 1⟩
def problem : FiniteProblem model Nat where
  task := task
  success _ _ h := h.labels = [((), ())]

theorem refusal_sim : ForwardSimulation (sys false) (sys true) Eq id where
  initial s hs := ⟨s, hs, rfl⟩
  matchStep := by
    intro s a o t u rel e
    exact Bool.noConfusion e.1

theorem safe (b : Bool) : (task.claim (candidate b)).Holds := by
  rintro _ _ h ⟨_, ⟨_, steps⟩, _⟩
  change h.labels.length ≤ 1
  cases h with
  | nil => exact Nat.zero_le _
  | cons s a o h =>
    cases h with
    | nil => exact Nat.le_refl _
    | cons t c d k =>
      have e : t = true := steps.1.2.2
      have f : t = false := steps.2.1.2.1
      exact Bool.noConfusion (e.symm.trans f)

theorem success_solves : problem.Solves (candidate true) := by
  apply (problem.solves_iff _).mpr
  refine ⟨safe true, ?_⟩
  intro i e _ _
  exact ⟨.cons false () () (.nil true), ⟨trivial, ⟨rfl, ⟨rfl, rfl, rfl⟩, trivial⟩, trivial⟩, rfl⟩

theorem refusal_nonvacuous : (task.claim (candidate false)).Nonvacuous :=
  ⟨(), (), .nil false, trivial, ⟨rfl, trivial⟩, trivial⟩

theorem refusal_fails : ¬ problem.Solves (candidate false) := by
  intro h
  obtain ⟨k, ok, done⟩ := h.2 () () trivial trivial
  cases k with
  | nil => contradiction
  | cons => exact Bool.noConfusion ok.2.1.2.1.1

theorem separation :
    TraceInclusion (sys false) some (sys true) some ∧
    (task.claim (candidate false)).Holds ∧
    (task.claim (candidate false)).Nonvacuous ∧
    problem.Solves (candidate true) ∧ ¬ problem.Solves (candidate false) :=
  ⟨fun _ h => (refusal_sim.toWeak (pB := some) (pC := some)
    (fun _ => rfl)).visibleTrace_inclusion h, safe false, refusal_nonvacuous,
    success_solves, refusal_fails⟩

/-- Even exact history coverage in the safety direction cannot supply a request. -/
theorem refusal_covered : Covers (problem.task.claim (candidate false))
    (problem.task.claim (candidate true)) (fun _ _ h _ _ k => h = k) := by
  rintro i e h ⟨_, ⟨start, steps⟩, _⟩
  cases h with
  | nil s => exact ⟨i, e, .nil s, ⟨trivial, ⟨start, trivial⟩, trivial⟩, rfl⟩
  | cons => exact Bool.noConfusion steps.1.1

example : ¬ ServiceCoverage problem problem (candidate false) (candidate true) := by
  intro cover
  apply refusal_fails
  refine solves_of_transport refusal_covered ?_ cover success_solves
  rintro i e h j f k rfl goal
  exact goal

end HarmoniaTests.TransportLaws
