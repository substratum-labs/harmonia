import Harmonia.CS.Interface
import Harmonia.CS.Respects

namespace Harmonia.Models

open Foundation Composition Distributed

namespace RequestResponse

/-- The scheduler selects a request or an external event, never the reply. -/
inductive Action (Q E : Type) where
  | worker (request : Q)
  | environment (event : E)
  deriving DecidableEq

variable {S V Q E R : Type}

/-- The view limits request selection. The store sees the state at the atomic call. -/
structure Contract (S V Q E R : Type) where
  initial : S → Prop
  view : S → V
  permit : V → Q → Prop
  store : S → Q → R → S → Prop
  external : S → E → R → S → Prop

def roles : RoleMap (Action Q E)
  | .worker _ => .output
  | .environment _ => .input

/-- External events may intervene between any two worker calls. -/
def compose (c : Contract S V Q E R) : TransitionSystem S (Action Q E) R where
  init := c.initial
  step s a r t := match a with
    | .worker q => c.permit (c.view s) q ∧ c.store s q r t
    | .environment e => c.external s e r t

theorem permission_respects (c : Contract S V Q E R) :
    Respects (Information.SameView c.view Eq) (c.permit ∘ c.view) :=
  respects_view _ _

end RequestResponse
end Harmonia.Models
