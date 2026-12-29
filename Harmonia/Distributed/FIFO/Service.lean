import Harmonia.CS.Behavior.Projection

namespace Harmonia.Distributed.FIFO

variable {α : Type}

inductive Event (α : Type) where
  | accept (item : α)
  | deliver (item : α)

inductive QueueStep : List α → Event α → List α → Prop where
  | accept : QueueStep q (.accept x) (q ++ [x])
  | deliver : QueueStep (x :: q) (.deliver x) q

def ideal : CS.TransitionSystem (List α) Unit (Event α) :=
  ⟨(· = []), fun q _ => QueueStep q⟩

/-- An initialized finite queue trace, with every acceptance and delivery visible. -/
def contract (w : List (Event α)) : Prop :=
  CS.VisibleTrace ideal some w

end Harmonia.Distributed.FIFO
