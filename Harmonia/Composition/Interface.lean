import Harmonia.Core.TransitionSystem
import Harmonia.Distributed.Information
import Harmonia.Distributed.Network

/-! Action ownership, visible decisions and communication edges. None selects a schedule. -/

namespace Harmonia.Composition

open Distributed Distributed.Information

universe u v w

/-- The role of an action name at one component boundary. -/
inductive Role where
  | input
  | output
  | internal
  | absent
  deriving DecidableEq

/-- Components classify names over a common action type. -/
abbrev RoleMap (A : Type u) := A → Role

variable {A : Type u} {S : Type v} {O : Type w}

/-- Outputs and private actions are controlled by the component. -/
def LocallyControlled (roles : RoleMap A) (a : A) : Prop :=
  roles a = .output ∨ roles a = .internal

/-- Only inputs are supplied by the environment. -/
def ExternallySupplied (roles : RoleMap A) (a : A) : Prop :=
  roles a = .input

/-- Enabledness depends on the current state and the step relation alone. -/
def Enabled (T : Foundation.TransitionSystem S A O) (s : S) (a : A) : Prop :=
  ∃ o t, T.step s a o t

/-- Shared names have at most one producer. Internal names must be private on both sides. -/
def Compatible (left right : RoleMap A) : Prop :=
  ∀ a, (left a = .output → right a ≠ .output) ∧
    (left a = .internal → right a = .absent) ∧
    (right a = .internal → left a = .absent)

theorem Compatible.symm {left right : RoleMap A} (h : Compatible left right) :
    Compatible right left :=
  fun a => ⟨fun r l => (h a).1 l r, (h a).2.2, (h a).2.1⟩

variable {W : Type u} {V : Type v} {D : Type w} {R F : W → W → Prop} {f : W → D}

/-- A decision is constant across alternatives, including any decision to abstain. -/
def Respects (R : W → W → Prop) (f : W → D) : Prop :=
  ∀ ⦃x y⦄, R x y → f x = f y

/-- A rule computed from visible data respects equality of views. -/
theorem respects_view (view : W → V) (rule : V → D) :
    Respects (SameView view Eq) (rule ∘ view) :=
  fun _ _ h => congrArg rule h

/-- More information preserves the admissibility of a decision. -/
theorem Respects.refine (h : Respects R f) (sub : Refines F R) : Respects F f :=
  fun _ _ related => h (sub related)

theorem Respects.knows (h : Respects R f) (x : W) :
    Knows R (fun y => f x = f y) x :=
  fun _ related => h related

/-- Every decision region is closed under the observer's alternatives. -/
theorem respects_iff_closed : Respects R f ↔
    ∀ x d, f x = d → Knows R (fun y => f y = d) x :=
  ⟨fun h _ _ hd _ rel => (h rel).symm.trans hd,
   fun h x y rel => (h x (f x) rfl y rel).symm⟩

/-- No visible decision can always recover a bit that varies within a view. -/
theorem no_unseen_bit {view : W → V} {bit : W → Bool} {x y : W}
    (same : SameView view Eq x y) (diff : bit x ≠ bit y) :
    ¬ ∃ choose : W → Bool, Respects (SameView view Eq) choose ∧ ∀ z, choose z = bit z := by
  rintro ⟨choose, visible, correct⟩
  exact diff ((correct x).symm.trans ((visible same).trans (correct y)))

/-- Label event identities separately from any dependency or conflict relations on them. -/
structure Occurrence (Actor : Type u) (Action : Type v) where
  actor : Actor
  action : Action

variable {M L P : Type u}

/-- A transmission retains its identity even when two sends carry identical envelopes. -/
def sendOccurrence (e : Transmission M L P) : Occurrence M (Transmission M L P) :=
  ⟨e.envelope.sender, e⟩

/-- Checking outgoing destinations suffices for every allocated send, regardless of its id. -/
theorem allocate_permitted {edge : M → M → Prop} {actor : M} {n : Nat}
    {outs : List (Outgoing M L P)} {e : Transmission M L P}
    (allowed : ∀ out ∈ outs, edge actor out.recipient) (he : e ∈ allocate actor n outs) :
    edge (sendOccurrence e).actor (sendOccurrence e).action.envelope.recipient := by
  induction outs generalizing n with
  | nil => cases he
  | cons out tail ih =>
    simp only [allocate, List.mem_cons] at he
    rcases he with rfl | rest
    · exact allowed out List.mem_cons_self
    · exact ih (fun o ho => allowed o (List.mem_cons_of_mem _ ho)) rest

end Harmonia.Composition
