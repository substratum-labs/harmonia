import Harmonia.CS.Problem
import Harmonia.Distributed.Core.DecisionTask

namespace Harmonia.Models

open CS Distributed.Core

universe u v

/-- At the selected observation points, measure elapsed steps from the
initialized history. The decision rule reports only the actual answers. -/
def decisionByStep {I E S A O : Type} {P : Type u} {V : Type v}
    (assumption : Predicate I E S A O)
    (answers : I → E → History S A O → P → Option V)
    (requirement : I → E → DecisionTask P V) :
    FiniteTask I E S A O (Nat × (P → Option V)) where
  assumption := assumption
  obs i e h := (h.labels.length, answers i e h)
  accepts i e view := (requirement i e).Accepts view.1 view.2

end Harmonia.Models
