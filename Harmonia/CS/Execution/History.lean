import Harmonia.Core.Execution

namespace Harmonia.Models

open Foundation

variable {S A O : Type}

/-- A finite history stores each state once, including the final state. -/
inductive History (S A O : Type) where
  | nil (state : S)
  | cons (state : S) (action : A) (reply : O) (rest : History S A O)

namespace History

def first : History S A O → S
  | .nil s | .cons s _ _ _ => s

def last : History S A O → S
  | .nil s => s
  | .cons _ _ _ h => h.last

def labels : History S A O → List (A × O)
  | .nil _ => []
  | .cons _ a o h => (a, o) :: h.labels

/-- Test each occurrence with its own prestate and poststate. -/
def Every (f : S → A → O → S → Prop) : History S A O → Prop
  | .nil _ => True
  | .cons s a o h => f s a o h.first ∧ h.Every f

def Terminal (p : S → Prop) (h : History S A O) := p h.last

/-- State safety includes the initial state even for an empty word. -/
def Always (p : S → Prop) (h : History S A O) :=
  p h.first ∧ h.Every (fun _ _ _ t => p t)

/-- Initialization and exact step replay are independent of any assumptions. -/
def Valid (T : TransitionSystem S A O) (h : History S A O) :=
  T.init h.first ∧ h.Every T.step

theorem execution {T : TransitionSystem S A O} {h : History S A O}
    (steps : h.Every T.step) : Execution T h.first h.labels h.last := by
  induction h with
  | nil => exact .nil
  | cons _ _ _ _ ih => exact .cons steps.1 (ih steps.2)

theorem Every.mono {f g : S → A → O → S → Prop} {h : History S A O}
    (steps : h.Every f) (lift : ∀ s a o t, f s a o t → g s a o t) : h.Every g := by
  induction h with
  | nil => trivial
  | cons _ _ _ _ ih => exact ⟨lift _ _ _ _ steps.1, ih steps.2⟩

end History

end Harmonia.Models

namespace Harmonia.Foundation

open Models

variable {S A O : Type} {T : TransitionSystem S A O} {s t : S} {xs : List (A × O)}

/-- Reconstruct intermediate states without fixing a path for each word.
The same endpoints and labels can have several realizations. -/
theorem execution_iff_history : Execution T s xs t ↔
    ∃ h : History S A O, h.Every T.step ∧ h.first = s ∧ h.labels = xs ∧ h.last = t := by
  constructor
  · intro path
    induction path with
    | nil => exact ⟨.nil _, trivial, rfl, rfl, rfl⟩
    | cons step _ ih =>
      obtain ⟨h, steps, rfl, rfl, rfl⟩ := ih
      exact ⟨.cons _ _ _ h, ⟨step, steps⟩, rfl, rfl, rfl⟩
  · rintro ⟨h, steps, rfl, rfl, rfl⟩
    exact History.execution steps

/-- Initialization constrains the first state, including for the empty word. -/
theorem initialized_iff_history : T.init s ∧ Execution T s xs t ↔
    ∃ h : History S A O, h.Valid T ∧ h.first = s ∧ h.labels = xs ∧ h.last = t := by
  constructor
  · rintro ⟨start, path⟩
    obtain ⟨h, steps, rfl, rfl, rfl⟩ := execution_iff_history.mp path
    exact ⟨h, ⟨start, steps⟩, rfl, rfl, rfl⟩
  · rintro ⟨h, valid, rfl, rfl, rfl⟩
    exact ⟨valid.1, History.execution valid.2⟩

end Harmonia.Foundation
