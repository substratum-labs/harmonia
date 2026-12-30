import Harmonia.CS.Dynamics.Invariant
import Cslib.Foundations.Semantics.LTS.Basic
import Cslib.Foundations.Semantics.LTS.OmegaExecution

namespace Harmonia.Cslib
open Harmonia.CS
open _root_.Cslib (ωSequence)

variable (T : TransitionSystem S A O)

/-- Retain both components of each label. Initialization remains external. -/
def asLTS : _root_.Cslib.LTS S (A × O) := ⟨fun s l t => T.step s l.1 l.2 t⟩

/-- An LTS and its external initialization predicate retain the bare system.
An LTS label records the response, without assigning control of it. -/
def ofLTS (start : S → Prop) (L : _root_.Cslib.LTS S (A × O)) : TransitionSystem S A O :=
  ⟨start, fun s a o t => L.Tr s (a, o) t⟩

theorem ofLTS_asLTS : ofLTS T.init (asLTS T) = T := rfl

theorem asLTS_ofLTS (start : S → Prop) (L : _root_.Cslib.LTS S (A × O)) :
    (ofLTS start L).init = start ∧ asLTS (ofLTS start L) = L :=
  ⟨rfl, rfl⟩

/-- The endpoints and the entire ordered label list agree in both semantics. -/
theorem execution_iff_mTr (s : S) (xs : List (A × O)) (t : S) :
    Execution T s xs t ↔ (asLTS T).MTr s xs t := by
  constructor
  · intro h
    induction h with
    | nil => exact .refl
    | cons hs _ ih => exact .stepL hs ih
  · intro h
    induction h with
    | refl => exact .nil
    | stepL hs _ ih => exact .cons hs ih

/-- An infinite execution checks every request and response. The initial-state
condition `T.init (s 0)` is a separate obligation. -/
theorem omegaExecution_iff_steps (s : Nat → S) (l : Nat → A × O) :
    (asLTS T).OmegaExecution s l ↔ ∀ i, T.step (s i) (l i).1 (l i).2 (s (i + 1)) :=
  Iff.rfl

/-- The labels in the half-open interval `[i, j)` give a path from `s i` to `s j`. -/
theorem execution_of_omegaExecution {s : ωSequence S} {l : ωSequence (A × O)}
    (h : (asLTS T).OmegaExecution s l) {i j : Nat} (hij : i ≤ j) :
    Execution T (s i) (l.extract i j) (s j) :=
  (execution_iff_mTr T _ _ _).mpr (h.extract_mTr hij)

/-- Both preservation predicates cover all legal successors of every state. -/
theorem preserved_iff_trInv (I : S → Prop) : Preserved T I ↔ (asLTS T).TrInv I :=
  ⟨fun hp s l t hs hi => hp s l.1 l.2 t hi hs,
   fun hp s a o t hi hs => hp s (a, o) t hs hi⟩

/-- Transfer single-step preservation along any execution from a state satisfying I. -/
theorem preserved_execution {I : S → Prop} (hp : Preserved T I)
    {s t : S} {xs : List (A × O)} (h : Execution T s xs t) : I s → I t := by
  have step := (preserved_iff_trInv T I).mp hp
  have path := (execution_iff_mTr T s xs t).mp h
  clear h
  induction path with
  | refl => exact id
  | stepL hs _ ih => exact fun hi => ih (step _ _ _ hs hi)

/-- A fixed state and request determine both the response and the next state, if enabled. -/
def RequestDeterministic : Prop :=
  ∀ s a o t o' t', T.step s a o t → T.step s a o' t' → o = o' ∧ t = t'

/-- Fixing the response as well gives the weaker per-label uniqueness property. -/
theorem deterministic_of_request (h : RequestDeterministic T) : (asLTS T).Deterministic :=
  ⟨fun s l t u ht hu => (h s l.1 l.2 t l.2 u ht hu).2⟩

end Harmonia.Cslib
