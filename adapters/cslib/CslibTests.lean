import HarmoniaCslib

open Harmonia.Foundation Harmonia.Cslib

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
