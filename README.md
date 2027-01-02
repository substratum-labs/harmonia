# Harmonia (Ἁρμονία)

Harmonia is an open-source Lean 4 library for modeling distributed protocols and proving that their safety properties hold. It provides reusable definitions for state machines, asynchronous message passing, and crash recovery, along with machine-checked theorems and protocol proofs.

The library builds with Lean's bundled libraries and has no external package dependencies. See the [architecture guide](ARCHITECTURE.md) for the model boundaries and proof assumptions.

[Project website](https://substratumlabs.ai/harmonia/) · [Try a fenced quorum lease](#-example-fenced-quorum-lease) · [Browse the proofs](#-whats-inside) · [Verify locally](#-quick-start)

## 🧭 Start here

| If you want to… | Start here |
| --- | --- |
| See what Harmonia does | [Open the project website](https://substratumlabs.ai/harmonia/) |
| Work through one example | [Read the three-node lease model in Lean](site/FencedLeaseExample.lean) |
| Model your own protocol | [Explore transition systems](Harmonia/CS/Dynamics/TransitionSystem.lean) and [inductive invariants](Harmonia/CS/Dynamics/Invariant.lean) |
| Compare task outcomes or replay a disagreement | [Use the optional proof modules](docs/decision-and-service.md) |
| Inspect the proof layers | [Read the architecture guide](ARCHITECTURE.md) |
| See how another project uses Harmonia | [Browse the Kadmos formal development](https://github.com/substratum-labs/kadmos/tree/main/formal) |

## 🔍 Example: fenced quorum lease

A group of three nodes uses two votes to certify a leader for an epoch. If each voter records at most one leader per epoch and retains that record across restarts, any two certificates for that epoch must agree on the leader. The [small Lean example](site/FencedLeaseExample.lean) proves this by showing that votes persist along executions and that the two quorums share a voter.

The [full protocol model](Harmonia/VerifiedProtocols/Implementation/QuorumLease.lean) goes further. Its `fenced_commit_safety` theorem proves that any two durable commits recorded for the same epoch in a reachable state agree on both the leader and the value, under the model's fault assumptions.

[Walk through the example on the website](https://substratumlabs.ai/harmonia/) · [Read the full Lean proof](Harmonia/VerifiedProtocols/Implementation/QuorumLease.lean)

## 📚 What's inside

| Area | Models and results |
| --- | --- |
| State machines | [Transition systems](Harmonia/CS/Dynamics/TransitionSystem.lean), finite executions, inductive invariants, and [forward simulation](Harmonia/CS/Simulation/Forward.lean). |
| Distributed systems | An [asynchronous message-passing model](Harmonia/Distributed.lean) with configurable fault profiles, including message loss, duplication, arbitrary delivery order, and crash recovery with durable and volatile state. |
| Classical results | [Crash- and Byzantine-fault quorum intersection](Harmonia/Theorems/Quorum.lean), [CAP](Harmonia/Theorems/CAP.lean), [the FLP result on uniform decision bounds](docs/FLP-proof-status.md), and [Lamport and vector clocks](docs/causal-clocks.md). |
| Verified protocols | [Fenced quorum lease](Harmonia/VerifiedProtocols/Implementation/QuorumLease.lean), [two-phase commit](Harmonia/VerifiedProtocols/Implementation/TwoPhaseCommit.lean), and [single-shot Byzantine quorum commit](Harmonia/VerifiedProtocols/Implementation/BFTQuorumCommit.lean). Each includes safety theorems and a forward simulation to an abstract specification. |

## Execution and guarantees

Generic transition-system declarations now live in `Harmonia.CS`. See the
[import migration table](ARCHITECTURE.md#moving-to-the-cs-modules) for the
seven changed paths. The default import still loads only the small foundation
and the distributed library built on it.

For full histories, policies, fairness and probability, import the optional
semantic interfaces. The finite correspondence preserves both universal safety
and the existence of service for each required case.

```lean
import Harmonia.CS
open Harmonia.CS

#check Execution.Path.representation
#check Challenges.finite_solves
#check Guarantees.fair_solves
#check Guarantees.random_solves
```

[Runnable examples](HarmoniaTests/Platform/Guarantees.lean) include a failed
early FloodSet decision, an expired lease, and a system with arbitrarily long
visible traces but no infinite path.

## Open systems and finite evidence

In this checkout, import [Harmonia.CS.IOA](Harmonia/CS/IOA.lean) for input-enabled automata, [Harmonia.Composition](Harmonia/Composition.lean) for automata and network operations, [Harmonia.Models](Harmonia/Models.lean) for rounds, request-response, buffered delivery and finite claims, or [Harmonia.Verification](Harmonia/Verification.lean) for checked evidence. These opt-in modules are separate from the default import.

In the following example, a node with the only zero input sends to one of two survivors before stopping. They choose different minima after one round.

```lean
import Harmonia.Verification

open Harmonia.Verification

example : MinimumWitness true false 0 1 := minimumReplay true false 0 1 (by decide)
```

Run `lake build platformAudit` to check these modules and tests. See [external model checking](adapters/veil/README.md) for the two supported FloodSet queries and [optional Lean adapters](adapters/README.md) for Mathlib and CSLib.

### Finite decisions and service contracts

For a smaller import, choose a module under `Harmonia.Distributed`. The imports below reuse the original definitions and theorem namespaces.

| Import suffix | What it provides |
| --- | --- |
| [`Theory.Tasks`](Harmonia/Distributed/Theory/Tasks.lean) | `Core.DecisionTask` checks input origin, agreement, participation and completion for a nonempty required set by a fixed deadline. |
| [`Theory.Solvability`](Harmonia/Distributed/Theory/Solvability.lean) | `Harmonia.CS.FiniteProblem` separates safety on all admitted finite histories from the existence of a successful history for each useful, allowed input and environment. |
| `Theory.CAP`, `Theory.Consistency`, `Theory.Merging`, `Theory.FLP` | Partition replay, register and causal consistency, grow-only merge laws and the absence of a uniform finite decision bound. |
| `Mechanisms.Quorum`, `Mechanisms.Ballots`, `Mechanisms.Commit`, `Mechanisms.Tags`, `Mechanisms.Fencing` | Quorum intersection, ballot agreement, commit certificates, tag write-back and durable epoch checks. |

[`Models.Decision`](Harmonia/Distributed/Models/Decision.lean) connects these decision requirements to finite histories. The [three-node FloodSet example](Harmonia/Models/Cases/FloodSet/Solvability.lean) proves that both survivors answer by round two under its stated schedule assumptions.

Import [`Mechanisms.FIFO`](Harmonia/Distributed/Mechanisms/FIFO.lean) to prove a client property using only the ideal queue. [`Algorithms.FIFO`](Harmonia/Distributed/Algorithms/FIFO.lean) adds the packet implementation and its weak simulation. For example, a consumer can erase sequence numbers and retain delivery order.

```lean
import Harmonia.Distributed.Algorithms.FIFO

open Harmonia.CS Harmonia.Distributed.FIFO

example {α : Type} {w : List (Event (Packet α))} (run : VisibleTrace concrete id w) :
    (deliveredItems w).map Packet.payload <+: (acceptedItems w).map Packet.payload :=
  payload_delivery_prefix run
```

The result permits an undelivered suffix. Trace inclusion transfers no fairness or eventual delivery. The [protocol imports](ARCHITECTURE.md#protocol-safety) reuse the agreement predicate for recorded decisions. They make no completion claim.

## ⚡ Quick start

Install [Elan](https://github.com/leanprover/elan) and run these commands from the repository root. The [toolchain file](lean-toolchain) pins Lean 4.35.0.

```sh
lake build
lake env lean site/FencedLeaseExample.lean
```

The second command checks the worked example and prints the type of `FencedLeaseExample.noConflictingLeaders`. To run the verified-protocol axiom audit and check that a clean downstream package can import the library, run:

```sh
python3 scripts/check_verified_protocols_audit.py
python3 -B scripts/check_external_consumer.py
```

The smoke test builds a fresh copy of the working tree and a separate local consumer without downloading dependencies.

## 🧩 Use Harmonia in a Lean project

Pin `leanprover/lean4:v4.35.0` in your `lean-toolchain`. Replace `REVIEWED_COMMIT` below with the full 40-character commit ID you have reviewed. In a `lakefile.lean`, add:

```lean
require harmonia from git
  "https://github.com/substratum-labs/harmonia" @ "REVIEWED_COMMIT"
```

For a `lakefile.toml`, use:

```toml
[[require]]
name = "harmonia"
git = "https://github.com/substratum-labs/harmonia"
rev = "REVIEWED_COMMIT"
```

Run `lake update`, then import the library and inspect these example theorems:

```lean
import Harmonia

#check Harmonia.Quorum.cft_intersection_at_least
#check Harmonia.VerifiedProtocols.QuorumLease.fenced_commit_safety
#check Harmonia.VerifiedProtocols.TwoPhaseCommit.twoPC_atomic_agreement
#check Harmonia.VerifiedProtocols.BFTQuorumCommit.bft_commit_safety
```

Harmonia can also be imported in a project that uses Mathlib. [Kadmos](https://github.com/substratum-labs/kadmos/tree/main/formal) uses it in its Lean formalization of a state-machine interpreter and a compiler syntax bridge.

## 🤝 Contributing

Use [GitHub Issues](https://github.com/substratum-labs/harmonia/issues) to report an issue or suggest a formalization. For a new proof, identify the model, state the assumptions, and include the Lean check that verifies the result. The [source library](Harmonia/) contains the definitions and proofs. [HarmoniaTests](HarmoniaTests/) and the [audit scripts](scripts/) check the library and its proof dependencies.

## 📄 License

Harmonia is licensed under the [Apache License 2.0](LICENSE).
