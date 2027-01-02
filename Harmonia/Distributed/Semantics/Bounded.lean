import Harmonia.CS.Challenges

namespace Harmonia.Distributed.Semantics.Bounded
open Harmonia.CS Harmonia.CS.Challenges Harmonia.CS.Satisfaction

/-- Bounded, demonic, observable terminal outcomes only. A refusal or
    missed deadline must appear as an observation if it is possible. -/
structure Spec (I O : Type) where
  domain : I → Prop
  safe : I → O → Prop
  due : I → O → Prop

structure Reading (A E I O : Type) where
  game : Semantics A E (O → Prop)
  index : E → I

variable {A E I O : Type} (t : Spec I O) (r : Reading A E I O)

/-- Coverage compares required inputs with challenge indices. It does not
certify the completeness of a supplied outcome set. -/
def Covered := (∃ i, t.domain i) ∧
  ∀ i, t.domain i ↔ ∃ e, r.game.required e ∧ r.index e = i

def ok (i : I) (o : O) := t.safe i o ∧ t.due i o
def test (e : E) (runs : O → Prop) :=
  (∃ o, runs o) ∧ Must runs (ok t (r.index e))

/-- Every required challenge has an outcome, and every such outcome must
meet both obligations. This test alone says nothing about infinite progress. -/
def Pass (a : A) := Covered t r ∧ r.game.Solves (test t r) a
end Harmonia.Distributed.Semantics.Bounded
