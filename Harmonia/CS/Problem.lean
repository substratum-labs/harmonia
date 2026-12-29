import Harmonia.CS.Execution.History
import Harmonia.CS.Observation

namespace Harmonia.Models

open Foundation

variable {S A O I E D : Type}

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

namespace Harmonia.CS

open Models

universe u

/-- The assumption and observation are fixed independently of the candidate.
Only the observed value, input and environment enter the acceptance test. -/
structure FiniteTask (I E S A O : Type) (V : Type u) where
  assumption : Predicate I E S A O
  obs : I → E → History S A O → V
  accepts : I → E → V → Prop

namespace FiniteTask

variable {I E D S A O : Type} {V : Type u} {M : Model I E D S A O}
    (task : FiniteTask I E S A O V) (c : Candidate M)

/-- Check every observation produced under the assumption, including all
nondeterministic runs. Realizability is a separate obligation. -/
def Safe : Prop :=
  ∀ i e, M.allowed i e → ∀ v,
    Observation.Possible
      (fun h => History.Valid (M.build i e c.algorithm) h ∧ task.assumption i e h)
      (task.obs i e) v → task.accepts i e v

/-- Pull acceptance back along the observation, retaining the exact assumption. -/
def claim : Claim M :=
  ⟨c, task.assumption, fun i e h => task.accepts i e (task.obs i e h)⟩

theorem safe_iff_holds : task.Safe c ↔ (task.claim c).Holds := by
  constructor
  · rintro safe i e h ⟨allowed, valid, hyp⟩
    exact safe i e allowed _ ⟨h, ⟨valid, hyp⟩, rfl⟩
  · rintro holds i e allowed _ ⟨h, ⟨valid, hyp⟩, rfl⟩
    exact holds i e h ⟨allowed, valid, hyp⟩

end FiniteTask
end Harmonia.CS
