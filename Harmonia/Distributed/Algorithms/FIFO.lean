import Harmonia.Distributed.Mechanisms.FIFO
import Harmonia.Distributed.FIFO

namespace Harmonia.Distributed.FIFO

open Foundation Mechanisms

variable {α : Type}

/-- Sequence numbers remain visible at the packet boundary. -/
theorem implements : Implements (concrete (α := α)) id contract :=
  fun _ trace => simulation.visibleTrace_inclusion trace

theorem serial_implements : Implements (serialSystem (α := α)) id contract :=
  fun _ trace => serialSimulation.visibleTrace_inclusion trace

/-- A payload consumer may erase the sequence numbers, even for repeated values. -/
theorem payload_delivery_prefix {w : List (Event (Packet α))} (trace : VisibleTrace concrete id w) :
    (deliveredItems w).map Packet.payload <+: (acceptedItems w).map Packet.payload := by
  apply implements.substitute (view := id) (runs := VisibleTrace concrete id)
    (safe := fun xs => (deliveredItems xs).map Packet.payload <+:
      (acceptedItems xs).map Packet.payload) _ (fun _ run => run) w trace
  exact fun _ _ h => (ideal_delivery_prefix h).map Packet.payload

end Harmonia.Distributed.FIFO
