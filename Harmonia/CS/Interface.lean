import Harmonia.Core.TransitionSystem

/-! Action ownership and enabledness at a component boundary. -/

namespace Harmonia.Composition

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

end Harmonia.Composition
