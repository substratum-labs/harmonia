import Harmonia.CS
import HarmoniaTests.Platform.Keyed
import HarmoniaTests.Platform.Packets
import Harmonia.Adapters
import HarmoniaTests.Platform.ProjectionScope
import HarmoniaTests.Platform.JoinExamples
import HarmoniaTests.Platform.FloodOutcomes
import HarmoniaTests.Platform.Context
import HarmoniaTests.Platform.Expansion
import HarmoniaTests.Platform.Delivery
import HarmoniaTests.Platform.Consensus
import HarmoniaTests.Platform.Bounded
import HarmoniaTests.Platform.FreshService
import Harmonia.Composition
import Harmonia.Models
import Harmonia.Verification
import HarmoniaTests.AuditPolicy
import HarmoniaTests.Platform.Buffered
import HarmoniaTests.Platform.Control
import HarmoniaTests.Platform.Coordination
import HarmoniaTests.Platform.DecisionTask
import HarmoniaTests.Platform.DistributedCore
import HarmoniaTests.Platform.DistributedRounds
import HarmoniaTests.Platform.Evidence
import HarmoniaTests.Platform.Execution
import HarmoniaTests.Platform.FIFOImplementation
import HarmoniaTests.Platform.FIFOService
import HarmoniaTests.Platform.FiniteTask
import HarmoniaTests.Platform.FloodReplay
import HarmoniaTests.Platform.FloodSet
import HarmoniaTests.Platform.FloodSolvability
import HarmoniaTests.Platform.IOA
import HarmoniaTests.Platform.Interface
import HarmoniaTests.Platform.Lease
import HarmoniaTests.Platform.LeaseSolvability
import HarmoniaTests.Platform.Observation
import HarmoniaTests.Platform.Problems
import HarmoniaTests.Platform.ProtocolSafety
import HarmoniaTests.Platform.RequestResponse
import HarmoniaTests.Platform.Rounds
import HarmoniaTests.Platform.Services
import HarmoniaTests.Platform.Simulation
import HarmoniaTests.Platform.Solvability
import HarmoniaTests.Platform.Specification
import HarmoniaTests.Platform.Theory
import HarmoniaTests.Platform.Guarantees
import HarmoniaTests.Platform.OrderLaws
import HarmoniaTests.Platform.ProgressLaws
import HarmoniaTests.Platform.SemanticLaws
import HarmoniaTests.Platform.TransportLaws

open Lean HarmoniaAudit

def distributedPlatformRoots : Array Name := #[
  `Harmonia.Distributed.Core, `Harmonia.Distributed.Models, `Harmonia.Distributed.Theory,
  `Harmonia.Distributed.Mechanisms, `Harmonia.Distributed.Algorithms,
  `Harmonia.Distributed.Semantics.Rounds, `Harmonia.Distributed.Semantics.Buffered,
  `Harmonia.Distributed.Semantics.Bounded]

-- Select by source, even when a theorem lives outside the expected namespace.
run_cmd do
  let env ← getEnv
  let roots := #[`Harmonia.CS, `Harmonia.Composition, `Harmonia.Models, `Harmonia.Verification,
                 `HarmoniaTests.Platform, `Harmonia.Adapters]
  for root in roots ++ distributedPlatformRoots do
    auditSelected (fun n => root.isPrefixOf (sourceModule env n))
      root.toString true (root.toString ++ " PASS") false
