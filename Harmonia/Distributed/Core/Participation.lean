import Harmonia.CS.Occurrence

namespace Harmonia.Distributed.Core

universe u v w

variable {I : Type u} {E : Type v} {X : I → Type w}

/-- Only participating coordinates can change during the event. -/
def Supported (participates : E → I → Prop) (e : E) (before after : ∀ i, X i) : Prop :=
  ∀ i, ¬ participates e i → after i = before i

/-- Each communication occurrence must use a permitted directed edge. -/
def Follows (edge : I → I → Prop) (delivered : Composition.Occurrence I I → Prop) : Prop :=
  ∀ a, delivered a → edge a.actor a.action

end Harmonia.Distributed.Core
