import Harmonia.Core.Execution

namespace Harmonia.Models

open Foundation

variable {S A O I E D : Type}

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

/-- Inputs, external components and algorithms may have arbitrary cardinality.
The resulting transition relation retains all unresolved choices. -/
structure Model (I E D S A O : Type) where
  allowed : I → E → Prop
  compatible : I → E → D → Prop
  build : I → E → D → TransitionSystem S A O

/-- A candidate must compose throughout the scope, before filtering histories. -/
structure Candidate (M : Model I E D S A O) where
  algorithm : D
  compatible : ∀ i e, M.allowed i e → M.compatible i e algorithm

abbrev Predicate (I E S A O : Type) := I → E → History S A O → Prop

/-- A fixed candidate, independent history assumption and target property. -/
structure Claim {I E D S A O : Type} (M : Model I E D S A O) where
  candidate : Candidate M
  assumption : Predicate I E S A O
  goal : Predicate I E S A O

namespace Claim

variable {M : Model I E D S A O} (C : Claim M)

/-- All scoped, initialized executions satisfying the assumption. -/
def Admits (i : I) (e : E) (h : History S A O) :=
  M.allowed i e ∧ h.Valid (M.build i e C.candidate.algorithm) ∧ C.assumption i e h

def Holds := ∀ i e h, C.Admits i e h → C.goal i e h

def Nonvacuous := ∃ i e h, C.Admits i e h

/-- Require a positive witness for each designated allowed environment. -/
def Serves (useful : I → E → Prop) (success : Predicate I E S A O) :=
  ∀ i e, M.allowed i e → useful i e → ∃ h, C.Admits i e h ∧ success i e h

def Counterexample := ∃ i e h, C.Admits i e h ∧ ¬ C.goal i e h

variable {C}

theorem Counterexample.refute (bad : C.Counterexample) : ¬ C.Holds := by
  obtain ⟨i, e, h, ok, fail⟩ := bad
  exact fun safe => fail (safe i e h ok)

theorem Holds.strengthen (safe : C.Holds) {H : Predicate I E S A O}
    (stronger : ∀ i e h, H i e h → C.assumption i e h) :
    ({ C with assumption := H } : Claim M).Holds :=
  fun i e h ok => safe i e h ⟨ok.1, ok.2.1, stronger i e h ok.2.2⟩

theorem Holds.weaken (safe : C.Holds) {P : Predicate I E S A O}
    (weaker : ∀ i e h, C.goal i e h → P i e h) :
    ({ C with goal := P } : Claim M).Holds :=
  fun i e h ok => weaker i e h (safe i e h ok)

end Claim

/-- Direct entry for an existing system, with no additional choices. -/
def built (T : TransitionSystem S A O) : Model Unit Unit Unit S A O :=
  ⟨fun _ _ => True, fun _ _ _ => True, fun _ _ _ => T⟩

def direct (T : TransitionSystem S A O) (H P : History S A O → Prop) : Claim (built T) :=
  ⟨⟨(), fun _ _ _ => trivial⟩, fun _ _ => H, fun _ _ => P⟩

theorem direct_iff (T : TransitionSystem S A O) (H P : History S A O → Prop) :
    (direct T H P).Holds ↔ ∀ h, h.Valid T → H h → P h :=
  ⟨fun safe h ok hyp => safe () () h ⟨trivial, ok, hyp⟩,
   fun safe _ _ h ok => safe h ok.2.1 ok.2.2⟩

end Harmonia.Models
