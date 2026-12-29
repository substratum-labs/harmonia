import Harmonia.Distributed.Algorithms.FIFO

namespace HarmoniaTests.Platform.FIFOImplementation

open Harmonia.Foundation Harmonia.Distributed.Mechanisms Harmonia.Distributed.FIFO

variable {α : Type}

example : Implements (concrete (α := α)) id contract := implements
example : Implements (serialSystem (α := α)) id contract := serial_implements

example {w : List (Event (Packet α))} (run : VisibleTrace concrete id w) :
    (deliveredItems w).map Packet.payload <+: (acceptedItems w).map Packet.payload :=
  payload_delivery_prefix run

-- The client keeps its own history. Only its projection must be a provider trace.
example {H : Type} {runs : H → Prop} (view : H → List (Event α))
    (uses : ∀ h, runs h → VisibleTrace serialSystem id (view h)) :
    ∀ h, runs h → deliveredItems (view h) <+: acceptedItems (view h) :=
  serial_implements.substitute (view := view) (fun _ _ => ideal_delivery_prefix) uses

-- A sender can accept a packet and the medium can drop it before any delivery.
example (x : α) : VisibleTrace concrete id [.accept (Packet.mk 0 x)] :=
  ⟨initial, [((), some (.accept ⟨0, x⟩)), ((), none)], _, rfl,
    .cons (.accept x rfl) (.cons (.drop [] [] ⟨0, x⟩ rfl) .nil), rfl⟩

end HarmoniaTests.Platform.FIFOImplementation
