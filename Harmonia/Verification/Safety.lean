import Harmonia.Models.Problem
import Harmonia.CS.Specification

namespace Harmonia.Verification

open Foundation Models

variable {S A O : Type}

/-- The enumeration contract is proved against the relation, independently of
the proposed invariant. Multiple labels can lead to the same state. -/
structure Enumeration (T : TransitionSystem S A O) where
  initials : List S
  outgoing : S → List (A × O × S)
  initial_iff : ∀ s, s ∈ initials ↔ T.init s
  step_iff : ∀ s a o t, (a, o, t) ∈ outgoing s ↔ T.step s a o t

/-- Check initiation, state safety, every labeled edge and successor closure.
Extra invariant states are permitted. Rejection need not imply reachability. -/
def certificate {T : TransitionSystem S A O} (E : Enumeration T) (states : List S)
    (P : S → Prop) (Q : S → A → O → S → Prop)
    [DecidableEq S] [∀ s, Decidable (P s)] [∀ s a o t, Decidable (Q s a o t)] : Bool :=
  E.initials.all (fun s => decide (s ∈ states)) &&
  states.all (fun s => decide (P s) && (E.outgoing s).all fun (a, o, t) =>
    decide (Q s a o t) && decide (t ∈ states))

/-- Induction on reachability discharges both safety obligations. -/
theorem certificate_sound {T : TransitionSystem S A O} (E : Enumeration T) (states : List S)
    (P : S → Prop) (Q : S → A → O → S → Prop)
    [DecidableEq S] [∀ s, Decidable (P s)] [∀ s a o t, Decidable (Q s a o t)]
    (ok : certificate E states P Q = true) : StateSafe T P ∧ EdgeSafe T Q := by
  simp only [certificate, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at ok
  have mem (s) (r : Reachable T s) : s ∈ states := by
    induction r with
    | init i => exact ok.1 _ ((E.initial_iff _).2 i)
    | step _ st ih => exact ((ok.2 _ ih).2 (_, _, _) ((E.step_iff _ _ _ _).2 st)).2
  exact ⟨fun s r => (ok.2 s (mem s r)).1,
    fun s a o t r st => ((ok.2 s (mem s r)).2 (a, o, t) ((E.step_iff _ _ _ _).2 st)).1⟩

section Transport
variable {I E D U B R J F G : Type}
  {M : Model I E D S A O} {N : Model J F G U B R}
  {C : Claim M} {L : Claim N}

/-- An observation relation may also constrain inputs and environments.
Coverage ranges over admitted histories, including their assumptions. -/
def Covers (C : Claim M) (L : Claim N)
    (rel : I → E → History S A O → J → F → History U B R → Prop) :=
  ∀ i e h, C.Admits i e h → ∃ j f k, L.Admits j f k ∧ rel i e h j f k

variable {rel : I → E → History S A O → J → F → History U B R → Prop}

/-- Abstract success transfers only with coverage and goal reflection. -/
theorem transport_safe (cover : Covers C L rel)
    (reflect : ∀ i e h j f k, rel i e h j f k → L.goal j f k → C.goal i e h)
    (safe : L.Holds) : C.Holds := by
  intro i e h ok
  obtain ⟨j, f, k, valid, related⟩ := cover i e h ok
  exact reflect i e h j f k related (safe j f k valid)

/-- A failing observation needs a matching admitted concrete realization. -/
theorem transport_bad (realize : Covers L C (fun j f k i e h => rel i e h j f k))
    (preserve : ∀ i e h j f k, rel i e h j f k → C.goal i e h → L.goal j f k)
    (bad : L.Counterexample) : C.Counterexample := by
  obtain ⟨j, f, k, ok, fail⟩ := bad
  obtain ⟨i, e, h, valid, related⟩ := realize j f k ok
  exact ⟨i, e, h, valid, fun good => fail (preserve i e h j f k related good)⟩

end Transport
end Harmonia.Verification
