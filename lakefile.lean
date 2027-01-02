import Lake
open Lake DSL

package "harmonia" where
  version := v!"0.3.0"
  keywords := #["distributed-systems", "formal-methods", "lean4", "consensus"]

@[default_target]
lean_lib «Harmonia» where
  -- Certified root library for Harmonia formal specification and verification

-- Proof elaboration targets; certified audit and adversarial fixtures are separate.
lean_lib foundationsTest where
  roots := #[`HarmoniaTests.Foundations, `HarmoniaTests.InvariantProbes,
    `HarmoniaTests.RefinementProbes]

lean_lib foundationsAudit where
  roots := #[`HarmoniaTests.AuditPolicy, `HarmoniaTests.AxiomAudit]

-- Deliberate axiom/sorryAx fixtures: never a root of foundationsAudit.
lean_lib foundationsAuditRejection where
  roots := #[`HarmoniaTests.AuditRejection]

lean_lib distributedTest where
  roots := #[`HarmoniaTests.DistributedMembership, `HarmoniaTests.DistributedNetwork, `HarmoniaTests.DistributedSteps, `HarmoniaTests.DistributedTraces]

lean_lib distributedAudit where
  roots := #[`HarmoniaTests.AuditPolicy, `HarmoniaTests.DistributedAxiomAudit]

lean_lib distributedAuditRejection where
  roots := #[`HarmoniaTests.DistributedRejection.Unused, `HarmoniaTests.DistributedRejection.Unsafe, `HarmoniaTests.DistributedAuditRejection]

lean_lib quorumTest where
  roots := #[`HarmoniaTests.QuorumTest]

lean_lib quorumAudit where
  roots := #[`HarmoniaTests.AuditPolicy, `HarmoniaTests.QuorumAxiomAudit]

lean_lib quorumAuditRejection where
  roots := #[`HarmoniaTests.QuorumRejection]

lean_lib capTest where
  roots := #[`HarmoniaTests.CAPTest]

lean_lib capAudit where
  roots := #[`HarmoniaTests.AuditPolicy, `HarmoniaTests.CAPAxiomAudit]

lean_lib capAuditRejection where
  roots := #[`HarmoniaTests.CAPRejection]

lean_lib flpTest where
  roots := #[`HarmoniaTests.FLPTest]

lean_lib flpAudit where
  roots := #[`HarmoniaTests.AuditPolicy, `HarmoniaTests.FLPAxiomAudit]

lean_lib flpAuditRejection where
  roots := #[`HarmoniaTests.FLPRejection]

lean_lib causalTest where
  roots := #[`HarmoniaTests.CausalTest]

lean_lib causalAudit where
  roots := #[`HarmoniaTests.AuditPolicy, `HarmoniaTests.CausalAxiomAudit]

lean_lib causalAuditRejection where
  roots := #[`HarmoniaTests.CausalRejection]

lean_lib verifiedProtocolsTest where
  roots := #[`HarmoniaTests.VerifiedProtocolsTest]

lean_lib verifiedProtocolsAudit where
  roots := #[`HarmoniaTests.AuditPolicy, `HarmoniaTests.VerifiedProtocolsAxiomAudit]

lean_lib verifiedProtocolsAuditRejection where
  roots := #[`HarmoniaTests.VerifiedProtocolsRejection]

lean_lib platformAudit where
  roots := #[`HarmoniaTests.AuditPolicy,
    `HarmoniaTests.Platform.Buffered,
    `HarmoniaTests.Platform.Control,
    `HarmoniaTests.Platform.Coordination,
    `HarmoniaTests.Platform.DecisionTask,
    `HarmoniaTests.Platform.DistributedCore,
    `HarmoniaTests.Platform.DistributedRounds,
    `HarmoniaTests.Platform.Evidence,
    `HarmoniaTests.Platform.Execution,
    `HarmoniaTests.Platform.FIFOImplementation,
    `HarmoniaTests.Platform.FIFOService,
    `HarmoniaTests.Platform.FiniteTask,
    `HarmoniaTests.Platform.FloodReplay,
    `HarmoniaTests.Platform.FloodSet,
    `HarmoniaTests.Platform.FloodSolvability,
    `HarmoniaTests.Platform.IOA,
    `HarmoniaTests.Platform.Interface,
    `HarmoniaTests.Platform.Lease,
    `HarmoniaTests.Platform.LeaseSolvability,
    `HarmoniaTests.Platform.Observation,
    `HarmoniaTests.Platform.Problems,
    `HarmoniaTests.Platform.ProtocolSafety,
    `HarmoniaTests.Platform.RequestResponse,
    `HarmoniaTests.Platform.Rounds,
    `HarmoniaTests.Platform.Services,
    `HarmoniaTests.Platform.Simulation,
    `HarmoniaTests.Platform.Solvability,
    `HarmoniaTests.Platform.Specification,
    `HarmoniaTests.Platform.Theory,
    `HarmoniaTests.Platform.Guarantees,
    `HarmoniaTests.Platform.OrderLaws,
    `HarmoniaTests.Platform.ProgressLaws,
    `HarmoniaTests.Platform.SemanticLaws,
    `HarmoniaTests.Platform.TransportLaws,
    `HarmoniaTests.Platform.Keyed,
    `HarmoniaTests.Platform.Consensus,
    `HarmoniaTests.Platform.Bounded,
    `HarmoniaTests.Platform.FreshService,
    `HarmoniaTests.Platform.JoinExamples,
    `HarmoniaTests.Platform.FloodOutcomes,
    `HarmoniaTests.Platform.Context,
    `HarmoniaTests.Platform.Expansion,
    `HarmoniaTests.Platform.Delivery,
    `HarmoniaTests.Platform.Packets,
    `HarmoniaTests.Platform.ProjectionScope,
    `HarmoniaTests.PlatformAudit]

lean_lib compatibilityTest where
  roots := #[`HarmoniaTests.Compatibility.Inspect,
    `Harmonia.CS.Keyed,
    `Harmonia.Distributed.Core.Consensus,
    `Harmonia.Distributed.Semantics.Bounded.Histories,
    `Harmonia.Distributed.Semantics.Bounded.Laws,
    `Harmonia.CS.IOA.Context,
    `Harmonia.Distributed.Algorithms.FloodSet.Bounded,
    `Harmonia.Distributed.Algorithms.FIFO.Expansion,
    `Harmonia.Distributed.Semantics.Buffered.Keyed,
    `Harmonia.Adapters,
    `Harmonia.Adapters.FloodSet.Projection,
    `Harmonia.Distributed.Theory.CausalCuts,
    `Harmonia.Distributed.Theory.Reordering,
    `Harmonia.Verification.Transport,

    `HarmoniaTests.Compatibility.Default,
    `HarmoniaTests.Compatibility.Distributed,
    `HarmoniaTests.Compatibility.VerifiedProtocols,
    `HarmoniaTests.Compatibility.Implementations,
    `HarmoniaTests.Compatibility.CS,
    `HarmoniaTests.Compatibility.IOA,
    `HarmoniaTests.Compatibility.Composition,
    `HarmoniaTests.Compatibility.Models,
    `HarmoniaTests.Compatibility.Verification,
    `HarmoniaTests.Compatibility.Interface,
    `HarmoniaTests.Compatibility.Protocol,
    `HarmoniaTests.Compatibility.Examples]
