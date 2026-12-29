import Harmonia.Core.TransitionSystem
import Harmonia.Distributed.Core.Participation

namespace Harmonia.Models

open Foundation Distributed.Core

/-- Delivery bits are indexed by sender, then receiver. -/
abbrev Mask (I : Type) := I → I → Bool

/-- A round event selects a joint mask. Each receiver sees its own state and
the delivered messages computed from the old snapshot. -/
structure Round (I S E M : Type) where
  initial : (I → S) → Prop
  edge : I → I → Prop
  allowed : (I → S) → E → Mask I → Prop
  send : I → S → M
  update : I → S → E → (I → Option M) → S

namespace Round

variable {I S E M : Type} (R : Round I S E M)

/-- Each delivered occurrence must follow a directed edge. -/
def Legal (s : I → S) (e : E) (m : Mask I) : Prop :=
  R.allowed s e m ∧ Follows R.edge (fun a => m a.actor a.action = true)

/-- All columns read the same pre-round state. -/
def next (s : I → S) (a : E × Mask I) (j : I) : S :=
  R.update j (s j) a.1 (fun i => if a.2 i j then some (R.send i (s i)) else none)

/-- Retain the full delivery label for checking individual transitions. -/
def system : TransitionSystem (I → S) (E × Mask I) Unit where
  init := R.initial
  step s a _ t := R.Legal s a.1 a.2 ∧ t = R.next s a

/-- A local projection may forget the other receivers' delivery choices. -/
def Local (s : I → S) (e : E) (j : I) (v : S) : Prop :=
  ∃ m, R.Legal s e m ∧ v = R.next s (e, m) j

theorem project {s t : I → S} {e : E} {m : Mask I}
    (h : R.system.step s (e, m) () t) (j : I) : R.Local s e j (t j) :=
  ⟨m, h.1, congrFun h.2 j⟩

/-- Reconstruction requires a single admissible mask for all receivers. -/
theorem step_iff (s t : I → S) (e : E) :
    (∃ m, R.system.step s (e, m) () t) ↔
    ∃ m, R.Legal s e m ∧ ∀ j, t j = R.next s (e, m) j := by
  constructor
  · rintro ⟨m, h, eq⟩
    exact ⟨m, h, congrFun eq⟩
  · rintro ⟨m, h, eq⟩
    exact ⟨m, h, funext eq⟩

/-- Evaluate a supplied schedule for a deadline of r rounds, starting at index zero.
Legality is checked separately by the transition relation. -/
def run (s : I → S) (schedule : Nat → E × Mask I) : Nat → I → S
  | 0 => s
  | r + 1 => R.next (run s schedule r) (schedule r)

end Round
end Harmonia.Models
