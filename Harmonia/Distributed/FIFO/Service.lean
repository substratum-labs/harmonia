import Harmonia.Core.Projection

namespace Harmonia.Distributed.FIFO

variable {α : Type}

inductive Event (α : Type) where
  | accept (item : α)
  | deliver (item : α)

inductive QueueStep : List α → Event α → List α → Prop where
  | accept : QueueStep q (.accept x) (q ++ [x])
  | deliver : QueueStep (x :: q) (.deliver x) q

def ideal : Foundation.TransitionSystem (List α) Unit (Event α) :=
  ⟨(· = []), fun q _ => QueueStep q⟩

/-- An initialized finite queue trace, with every acceptance and delivery visible. -/
def contract (w : List (Event α)) : Prop :=
  Foundation.VisibleTrace ideal some w

end Harmonia.Distributed.FIFO
