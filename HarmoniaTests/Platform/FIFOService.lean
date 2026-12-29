import Harmonia.Distributed.Mechanisms.FIFO

/-- error: Unknown identifier `Harmonia.Distributed.FIFO.Packet` -/
#guard_msgs in
#check Harmonia.Distributed.FIFO.Packet

/-- error: Unknown identifier `Harmonia.Distributed.FIFO.concrete` -/
#guard_msgs in
#check Harmonia.Distributed.FIFO.concrete

namespace HarmoniaTests.Platform.FIFOService

open Harmonia.Foundation Harmonia.Distributed.FIFO

-- A client can reason about queue contents without choosing a sender or receiver.
theorem no_unsolicited_delivery {α : Type} (x : α) :
    ¬ contract [.deliver x] := by
  intro trace
  have bad := ideal_delivery_prefix trace
  simp [deliveredItems, acceptedItems] at bad

example (x : Nat) : contract [.accept x, .deliver x] :=
  ⟨[], [((), .accept x), ((), .deliver x)], [], rfl,
    .cons QueueStep.accept (.cons QueueStep.deliver .nil), rfl⟩

end HarmoniaTests.Platform.FIFOService
