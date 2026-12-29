import Harmonia.Core.Projection

namespace Harmonia.Distributed.Mechanisms

open Foundation

/-- Every finite visible word of the provider satisfies the service contract.
The provider may hide steps and need not realize every permitted word. -/
def Implements (T : TransitionSystem S A O) (observe : O → Option V)
    (contract : List V → Prop) : Prop :=
  ∀ ⦃w⦄, VisibleTrace T observe w → contract w

/-- A client may have private state. Its proof must use the service only through
the visible word, and the actual interaction must project to a provider trace. -/
theorem Implements.substitute {T : TransitionSystem S A O} {observe : O → Option V}
    {contract : List V → Prop} (impl : Implements T observe contract)
    {view : H → List V} {runs safe : H → Prop}
    (client : ∀ h, runs h → contract (view h) → safe h)
    (uses : ∀ h, runs h → VisibleTrace T observe (view h)) :
    ∀ h, runs h → safe h :=
  fun h run => client h run (impl (uses h run))

end Harmonia.Distributed.Mechanisms
