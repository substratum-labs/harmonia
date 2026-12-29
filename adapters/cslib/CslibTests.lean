import HarmoniaCslib

open Harmonia.CS Harmonia.Cslib

def toggle : TransitionSystem Bool Bool Bool where
  init s := s = false
  step s a o t := a = s ∧ o = !s ∧ t = o

example : (asLTS toggle).MTr false [(false, true), (true, false)] false :=
  (execution_iff_mTr toggle _ _ _).mp
    (.cons ⟨rfl, rfl, rfl⟩ (.cons ⟨rfl, rfl, rfl⟩ .nil))

example : ¬ (asLTS toggle).MTr false [(true, false), (false, true)] false := by
  intro h
  cases (execution_iff_mTr toggle _ _ _).mpr h with
  | cons hs _ => exact Bool.noConfusion hs.1

-- A legal infinite path can start outside the initial states.
private def state : Nat → Bool
  | 0 => true
  | n + 1 => !state n

private def label (n : Nat) := (state n, state (n + 1))

private theorem toggles : (asLTS toggle).OmegaExecution state label :=
  (omegaExecution_iff_steps toggle state label).mpr fun _ => ⟨rfl, rfl, rfl⟩

example : ¬ toggle.init (state 0) := by
  change true ≠ false
  decide

example : Execution toggle false [(false, true), (true, false)] false :=
  execution_of_omegaExecution toggle toggles (show 1 ≤ 3 by decide)

example : Execution toggle true [] true :=
  execution_of_omegaExecution toggle toggles (Nat.le_refl 2)

example (T : TransitionSystem S A O) (s : Nat → S) (l : Nat → A × O)
    (h : (asLTS T).OmegaExecution s l) (hi : T.init (s 0)) (n : Nat) : Reachable T (s n) :=
  execution_reachable hi (execution_of_omegaExecution T h (Nat.zero_le n))

def coin : TransitionSystem Unit Unit Bool where
  init _ := True
  step _ _ _ _ := True

example : (asLTS coin).Deterministic := ⟨fun _ _ _ _ _ _ => rfl⟩

example : ¬ RequestDeterministic coin := by
  intro h
  exact Bool.noConfusion (h () () false () true () trivial trivial).1

example (T : TransitionSystem Nat Unit Unit) (I : Nat → Prop)
    (hp : (asLTS T).TrInv I) (s t : Nat) (h : (asLTS T).MTr s xs t) : I s → I t :=
  preserved_execution T ((preserved_iff_trInv T I).mpr hp) ((execution_iff_mTr T s xs t).mpr h)

#print axioms Harmonia.Cslib.execution_iff_mTr
#print axioms Harmonia.Cslib.preserved_iff_trInv
#print axioms Harmonia.Cslib.preserved_execution
#print axioms Harmonia.Cslib.deterministic_of_request
#print axioms Cslib.LTS.OmegaExecution
#print axioms Harmonia.Cslib.omegaExecution_iff_steps
#print axioms Cslib.LTS.OmegaExecution.extract_mTr
#print axioms Harmonia.Cslib.execution_of_omegaExecution

example : ofLTS toggle.init (asLTS toggle) = toggle := ofLTS_asLTS toggle

#print axioms Harmonia.Cslib.ofLTS_asLTS
#print axioms Harmonia.Cslib.asLTS_ofLTS
