import Harmonia.Adapters.FloodSet
import Harmonia.Verification.Lease.Evidence

namespace HarmoniaTests.Platform.Packets
open Harmonia.Adapters.FloodSet
def bad : Packet := ⟨.earlyIndependent,true,false,some 0,some 1⟩

theorem attacks :
    check bad = true ∧ check {bad with tag := .deadline} = false ∧
    check {bad with tag := .earlyGrouped} = false ∧
    check {bad with x := false} = false ∧ check {bad with left := none} = false ∧
    check ⟨.earlyIndependent,true,true,some 0,some 0⟩ = false ∧
    check ⟨.earlyIndependent,false,true,some 1,some 0⟩ = true := by decide
end HarmoniaTests.Platform.Packets

namespace HarmoniaTests.Platform.Packets.Store
open Harmonia.Verification Harmonia.Models.Lease

def changed : Harmonia.Models.History State Call Reply := route start [(.worker .read,.observed .first,ready),
  (.environment (),.transferred,ready),(.worker (.commit .first),.accepted,committed)]

theorem replay_cases :
    leaseReplay .cached stale = .edgeViolation ∧
    leaseReplay .strict stale = .invalid ∧
    leaseReplay .cached changed = .invalid := by decide

theorem stale_refuted : (writeClaim .cached).Counterexample :=
  leaseCounterexample _ stale replay_cases.1
end HarmoniaTests.Platform.Packets.Store
