# Harmonia Architecture

## Moving to the CS modules

Use the following import paths in place of the former `Harmonia.Core`
modules. Replace the declaration prefix `Harmonia.Foundation` with
`Harmonia.CS` and `Harmonia.Distributed.Information` with
`Harmonia.CS.Information`. Both information import facades load the same
definitions. No declaration aliases are required.

| Former suffix | Current import |
|---|---|
| TransitionSystem | `Harmonia.CS.Dynamics.TransitionSystem` |
| Execution | `Harmonia.CS.Execution.Finite` |
| Invariant | `Harmonia.CS.Dynamics.Invariant` |
| Refinement | `Harmonia.CS.Simulation.Forward` |
| Projection | `Harmonia.CS.Behavior.Projection` |
| WeakSimulation | `Harmonia.CS.Simulation.Weak` |
| Information | `Harmonia.CS.Information.Basic` |

The default closure contains 49 modules including exactly these seven CS
modules. The [migration map](scripts/cs_migration.py) checks their source
digests and maps the historical contract before comparison. The Lean extractor
normalizes references to renamed constants while preserving binders and
argument order. Existing imports keep their previous public declarations
under this mapping.

## Independent imports

[Decision and service examples](docs/decision-and-service.md) list the imports
for supported joins, binary consensus, bounded outcomes and finite substitution.
These modules do not extend the default import. The optional `Harmonia.Adapters`
entry replays a specific FloodSet counterexample. Its stronger projection
theorems require a separate import. Core definitions do not depend on adapters.

## Choosing an execution and a guarantee

- `Harmonia.CS.Execution.Path` stores an initial state and optional
  action, reply and successor triples. A missing event ends the path permanently.
  A compatible family of complete truncations determines a unique path.
  A finite path is maximal only at a deadlock. Visible words alone can lose
  the consistency of the hidden states.
- `Harmonia.CS.Satisfaction` defines refinement relative to a family of tests.
  `Must` and `May` run in opposite directions under behavior inclusion.
  `Harmonia.CS.Challenges` fixes required inputs independently of the candidate.
  Each required reply in a joint interaction needs an outcome and all such
  outcomes must be safe. A model with an empty scope needs an independent
  witness before drawing a nonvacuity conclusion.
- `Harmonia.CS.Guarantees` checks safety on all admitted maximal paths,
  requires at least one fair path for each required challenge and evaluates
  progress on all fair paths. For finite paths predicates on natural-number
  indices must specify how to treat indices after the last event.
  `Harmonia.CS.Fairness` gives weak and strong fairness and progress transfer
  along a cofinal clock with explicit reflection of responses.
- `Harmonia.CS.Time` treats monotone natural timestamps, zero-delay events,
  splicing and divergence. Legal transitions across a splice are a separate
  obligation. `Harmonia.CS.Probability` fixes a scheduler reading past bits
  before testing almost-sure progress. Its null-event laws support finite
  unions. The [Mathlib adapter](adapters/README.md) obtains countable closure
  from a probability measure.
- `Harmonia.CS.Realization` characterizes finite reachable memory for total
  deterministic local reactions by finitely many residual policies. The proof
  stores functions and does not extract a computable implementation.

Three extensions have explicit imports to avoid enlarging the dependency
closure of existing clients. `Harmonia.Distributed.Theory.CausalCuts` relates
finite cuts to linearizations. `Harmonia.Distributed.Theory.Reordering`
transports executions across changes in message identifiers. The generic
`Harmonia.CS.Concurrency` square witnesses particular enabled paths at a state.
`Harmonia.Verification.Transport` requires service witnesses in addition to
the correspondence used for safety.

## Opt-in models

The following modules extend the transition system used by the default library. They can be imported independently of the umbrella import.

* [Harmonia.CS.IOA](Harmonia/CS/IOA.lean) synchronizes shared actions of compatible automata. Reconstruction in `product_schedule_iff` needs a single covered word whose projections each component can execute. Hiding removes selected outputs from the visible trace.
* [Harmonia.CS](Harmonia/CS.lean) also exports [roles](Harmonia/CS/Interface.lean), [view-based decisions](Harmonia/CS/Respects.lean) and [occurrences](Harmonia/CS/Occurrence.lean). These modules keep the `Harmonia.Composition` namespace and need no network model. The original composition imports also expose [send occurrences and allocation](Harmonia/Composition/Network.lean).
* [Models](Harmonia/Models.lean) keeps joint round schedules, request handling and buffered delivery explicit. A [claim](Harmonia/Models/Problem.lean) fixes a candidate, an assumption and a goal. It ranges over allowed instances and valid finite histories satisfying the assumption. Nonvacuity and successful service have separate definitions.
* [Replay](Harmonia/Verification/Replay.lean) validates the initial state and every labeled step before checking state and edge predicates. Import `Harmonia.Verification.Replay` for the generic checker without the example protocols. A clear route covers that execution alone. [Finite certificates](Harmonia/Verification/Safety.lean) require coverage of the initial states and labeled successors, plus closure of the proposed state set. [Examples](Harmonia/Verification/Evidence.lean) connect witnesses to scoped claims.

The [external adapter](adapters/veil/README.md) supplies data for a projected witness. A bounded report alone leaves the corresponding Lean proof obligation open.

### Finite decisions

The [theory imports](Harmonia/Distributed/Theory.lean) are independent of algorithms and verification checkers. Import `Harmonia.Distributed.Theory.Tasks` for [`Harmonia.Distributed.Core.DecisionTask`](Harmonia/Distributed/Core/DecisionTask.lean). Agreement compares all actual answers, including answers from participants exempt from completion. `Accepts` also requires that every answer come from a participant's input, that every respondent participate and that a nonempty required set answer by the deadline. `Accepts.common_input` identifies a participant whose input agrees with all answers. That participant may abstain.

[`Harmonia.Distributed.Models.Decision`](Harmonia/Distributed/Models/Decision.lean) supplies `Harmonia.Models.decisionByStep`. It measures elapsed steps by the length of the initialized history and uses the supplied answer observation. Import `Harmonia.Distributed.Theory.Solvability` for [`Harmonia.CS.FiniteProblem`](Harmonia/CS/Solvability.lean). A candidate must be compatible for every allowed input and environment. `Solves` requires safety on every admitted history and a successful admitted history for each useful allowed pair. `InScope` separately requires at least one allowed pair in the useful scope. `Realizable` quantifies over candidates in that model, and `Impossible` rules them all out. These finite witnesses imply no termination guarantee on arbitrary runs.

For example, [FloodSet](Harmonia/Models/Cases/FloodSet/Solvability.lean) fixes a three-node system and checks one-round disagreement and two-round bounded completion. In the [storage example](Harmonia/Models/Cases/Lease/Solvability.lean), a worker that only sees its cached grant cannot provide the required normal service and exclude stale writes under the cached policy. The strict policy can satisfy both obligations.

### Service contracts and coordination

[`Harmonia.Distributed.Mechanisms.Service`](Harmonia/Distributed/Mechanisms/Service.lean) defines `Implements T observe contract` by inclusion of initialized finite visible traces in a predicate on words. For `Implements.substitute`, prove the client property for each client run assuming its projected word meets the contract. Then show that every actual client run projects to a trace of the chosen provider. The client may retain private state. This rule supplies no progress or fairness premise.

* [`FIFO.Service`](Harmonia/Distributed/FIFO/Service.lean) owns `Event`, `QueueStep`, `ideal` and `contract`. Its only project dependencies are transition systems, executions and projection. [`Mechanisms.FIFO`](Harmonia/Distributed/Mechanisms/FIFO.lean) derives the delivered-prefix property from the ideal queue balance without importing a provider.
* [`Algorithms.FIFO`](Harmonia/Distributed/Algorithms/FIFO.lean) uses the existing weak simulations. The retrying sender and recovering receiver expose packet events. The serial queue exposes item events. `payload_delivery_prefix` applies substitution and erases packet sequence numbers. Repeated payloads are allowed, and an accepted packet may remain undelivered.
* [`Mechanisms.Commit`](Harmonia/Distributed/Mechanisms/Commit.lean) and [`Mechanisms.Tags`](Harmonia/Distributed/Mechanisms/Tags.lean) use abstract ballot and quorum rules. [`Mechanisms.Fencing`](Harmonia/Distributed/Mechanisms/Fencing.lean) uses distributed crash and recovery steps. The legacy `Harmonia.Distributed.Coordination` import reexports all three sets of rules.

### Protocol safety

Each `Harmonia.Distributed.Algorithms` import below exposes one protocol implementation and a theorem in its existing `Harmonia.VerifiedProtocols` namespace. The theorems apply `DecisionTask.Agreement` to optional durable records at any reachable state. Missing records are allowed. They establish neither input-origin validity for a consensus task nor bounded completion.

| Import suffix | Theorem | Scope and additional guarantee |
| --- | --- | --- |
| [`QuorumLease`](Harmonia/Distributed/Algorithms/QuorumLease.lean) | `QuorumLease.epoch_safety` | For a fixed epoch, commits agree on leader and value, and at most one member currently holds a quorum lease. |
| [`TwoPhaseCommit`](Harmonia/Distributed/Algorithms/TwoPhaseCommit.lean) | `TwoPhaseCommit.transaction_safety` | For a fixed coordinator and transaction, recorded outcomes agree. A commit requires every member's durable yes vote. |
| [`BFTQuorumCommit`](Harmonia/Distributed/Algorithms/BFTQuorumCommit.lean) | `BFTQuorumCommit.view_safety` | For one view under `FaultyBounded`, commits agree on proposer and value. Each commit has a durable certificate. |

## Default import

Harmonia is structured as a layered formal verification stack in Lean 4. Each layer builds on the one below it so that abstract mathematical proofs (like quorum intersection) connect directly to operational distributed protocol executions and state-machine refinements.

```
┌───────────────────────────────────────────────────────────────────┐
│                   Downstream Applications                         │
│            (e.g., Kadmos, custom consensus protocols)             │
└─────────────────────────────────┬─────────────────────────────────┘
                                  │
┌─────────────────────────────────▼─────────────────────────────────┐
│        Layer 4: Verified Protocols (Harmonia.VerifiedProtocols)   │
│   QuorumLease (CFT), TwoPhaseCommit (N-of-N atomic commit),       │
│   BFTQuorumCommit (3f+1 BFT QC) + ForwardSimulation refinements   │
└──────────────────┬──────────────────────────────┬─────────────────┘
                   │                              │
┌──────────────────▼─────────────────┐ ┌──────────▼─────────────────┐
│  Layer 3: Classical Meta-Theorems  │ │ Layer 2: Distributed Model │
│        (Harmonia.Theorems)         │ │   (Harmonia.Distributed)   │
│  • Quorum (CFT / BFT intersection) │ │  • Durable / volatile RAM  │
│  • CAP and finite FLP result       │ │  • Unordered network pool  │
│  • Causal / Lamport / Vector Clock │ │  • Crash, recovery, drop   │
└──────────────────┬─────────────────┘ └──────────┬─────────────────┘
                   └──────────────┬───────────────┘
                                  │
┌─────────────────────────────────▼─────────────────────────────────┐
│          Layer 1: Transition systems (Harmonia.CS)                │
│   TransitionSystem • Execution • Reachable • Invariant            │
│   ForwardSimulation (observation-preserving safety transfer)      │
└───────────────────────────────────────────────────────────────────┘
```

---

## 1. Core Design Principles

1. **Zero-Dependency Core (`Init`-only)**
   Harmonia relies solely on Lean 4's standard library (`Init`). Avoiding heavyweight dependencies like Mathlib or external SMT solvers keeps clean compilation times **in seconds** and prevents fragile version lock-in for downstream users.
2. **Audited proof dependencies**
   The classical theorem, verified protocol and opt-in model audits allow `propext` and `Quot.sound`. The compatibility manifest records eight existing declaration signatures that depend on `Classical.choice`. The compatibility check rejects new dependencies on choice and all proof holes.
3. **Mechanism vs. Application Separation**
   Harmonia provides reusable transition-system mechanics and distributed network semantics. Application-specific schemas, runtime code generators, and I/O wrappers belong in downstream repositories (such as [Kadmos](https://github.com/substratum-labs/kadmos)).

---

## 2. Architectural Layers

### Layer 1: Transition systems (`Harmonia/CS/`)

Exported under `Harmonia.CS`, this layer defines the minimal vocabulary for state machines:
- **`Dynamics/TransitionSystem.lean`**: Universe-polymorphic relational state machines defined by an `init` predicate and a labeled `step : State → Action → Obs → State → Prop` relation, along with inductive `Reachable` states.
- **`Execution/Finite.lean`** records a finite word of action and observation pairs between two states. Initialization is a separate condition.
- **`Dynamics/Invariant.lean`**: Inductive invariant framework (`Initially`, `Preserved`, `invariant`) for proving safety properties across all reachable states.
- **`Simulation/Forward.lean`**: Observation-preserving **`ForwardSimulation`**. If a concrete system $C$ simulates an abstract specification $B$ through a coupling relation $R$, any safety invariant proved on $B$ transfers automatically to $C$ (`ForwardSimulation.transfer_invariant`).

The default import also exposes `Behavior.Projection`, `Simulation.Weak` and `Information.Basic` under `Harmonia.CS`. Those seven modules are the full CS dependency of `Harmonia`. Both `Harmonia.Distributed.Information` and `Harmonia.CS.Information` reexport `Harmonia.CS.Information.Basic`. Only the distributed entry point belongs to the default import. Import `Harmonia.CS` explicitly for the broader collection.

### Layer 2: Distributed Execution Model (`Harmonia/Distributed/`)

Exported under `Harmonia.Distributed`, this layer embeds an asynchronous message-passing cluster into a `TransitionSystem`:
- **Node State Split (`Protocol.lean`)**: Every node separates **durable state** (survives crashes, e.g., disk/WAL) from **volatile state** (lost on crash and reconstructed from durable state upon recovery).
- **Locality Constraint**: A node's transition function sees only its own identity, its local durable/volatile state, and a single incoming message or timeout—never global cluster state.
- **Unordered Network (`Network.lean`)**: In-flight messages live in an unordered multiset of unique transmission occurrences, supporting arbitrary reordering, packet drop, and packet duplication.
- **Fault Profiles (`Semantics.lean`)**: A single parameterized step relation models local processing, message delivery, drop, duplication, node crash, and node recovery, gated by a configurable `FaultProfile` (`reliable`, `omission`, or `crashRecovery`).

### Layer 3: Classical Meta-Theorems (`Harmonia/Theorems/`)

Self-contained, mechanized proofs of foundational distributed systems results using finite duplicate-free lists (`List.Nodup`):
- **Quorum Intersection (`Quorum.lean`)**: Proves that any two CFT majorities ($N \ge 2f+1$, $N \le |Q| + f$) intersect in at least one node (`cft_intersection_at_least`), and any two BFT quorums ($N \ge 3f+1$, $N \le |Q| + f$, i.e., $|Q| \ge N - f$) intersect in at least $f+1$ nodes (`bft_intersection_at_least`) containing at least one honest node when at most $f$ nodes are faulty (`bft_honest_exists_at_least`).
- **Impossibility results**
  - [**Gilbert–Lynch CAP**](Harmonia/Theorems/CAP.lean). With two distinct register values, `cap_impossibility` rules out linearizability together with availability under the modeled partition. The proof replays a completed read with and without a preceding write on the other side.
  - [**Finite FLP result**](Harmonia/Theorems/FLPBounds.lean). Under the binary validity, locality, finite one-crash deciding, agreement and persistence hypotheses, `flp_impossibility` gives an input with no uniform finite event bound for decision. The proof supplies arbitrarily long finite bivalent schedules. Constructing a fair infinite nondeciding execution lies outside this result.
- **Logical Time (`Causal.lean`, `Lamport.lean`, `VectorClock.lean`)**: Formalizes Lamport's happened-before relation ($\prec$), scalar clock monotonicity ($a \prec b \implies C(a) < C(b)$), and the Mattern/Fidge canonical Vector Clock isomorphism ($a \prec b \iff V(a) < V(b)$).

### Layer 4: Verified Protocols (`Harmonia/VerifiedProtocols/`)

Import `Harmonia.VerifiedProtocols.Implementation.QuorumLease`, `Harmonia.VerifiedProtocols.Implementation.TwoPhaseCommit` or `Harmonia.VerifiedProtocols.Implementation.BFTQuorumCommit` for a single protocol over `Harmonia.Distributed.Properties`. The original per-protocol imports also reexport all of `Harmonia.Distributed`.

Combines Layers 1, 2, and 3 into end-to-end verified protocol implementations across three canonical distributed coordination regimes:
- **Fenced Quorum Lease (`QuorumLease.lean`)**: Models a multi-node cluster electing epoch leaders and committing values with epoch fencing over `Harmonia.Distributed`:
  - **Durable Votes & Volatile Tallies**: Nodes persist at most one vote per epoch to durable storage; leaders collect vote grants in volatile memory (which is wiped on crash).
  - **Mutual Exclusion (`quorum_lease_mutual_exclusion`)**: Uses Layer 3's CFT quorum intersection to prove at most one leader can acquire a lease per epoch.
  - **Fenced Commit Safety (`fenced_commit_safety`)**: Proves that even under arbitrary crashes, recoveries, and message drops/duplications, all committed values in a given epoch agree.
  - **Refinement (`quorum_lease_refines_spec`)**: Uses Layer 1's `ForwardSimulation` to prove the multi-node distributed protocol refines a simple sequential write-once-per-epoch register.
- **Two-Phase Commit (`TwoPhaseCommit.lean`)**: Models coordinator-driven unanimous (`N`-of-`N`) atomic commit across crash/recovery and message loss/duplication:
  - **Unanimous Commit Certificate (`IsAllMembers`)**: The coordinator can decide `true` only after collecting duplicate-free `voteYes` responses covering the full cluster (`c.members.length ≤ (voters.map Subtype.val).length`, from which `all_members_of_unanimous` derives `∀ m : Member c, m ∈ voters`); any non-coordinator participant may unilaterally abort (`castVoteNo`), and the coordinator may abort before deciding (`coordAbort` or `recvVoteNo`).
  - **Atomic Agreement & Validity (`twoPC_atomic_agreement`, `twoPC_commit_validity`, `twoPC_prepared_no_abort_without_coord`)**: Proves that no two nodes ever record conflicting outcomes (`true` vs. `false`), any committed transaction has durable `voteYes` from all members, and a prepared (`voted = some true`) participant never records `outcome = some false` unless the coordinator durably decided `false`.
  - **Refinement (`twoPC_refines_spec`, `twoPC_safety_via_refinement`)**: Proves forward simulation to a write-once sequential transaction table (`sequentialTwoPCSpec`) and transports coordinator decision uniqueness through the simulation.
- **BFT Quorum Commit (`BFTQuorumCommit.lean`)**: Models single-shot Byzantine quorum certificate (`commitQC`) formation under $N \ge 3f+1$ with up to $f$ equivocating Byzantine nodes:
  - **Explicit Byzantine Equivocation (`byzantineEquivocate`)**: Nodes in `faulty` (`FaultyBounded c f faulty`, i.e., `|F| ≤ f`) can send conflicting `.vote view proposer val` messages for arbitrary proposers and values in the same view without durable vote locks, while honest nodes (`actor ∉ faulty`) persist at most one `(proposer, val)` pair per view (`castHonestVote`).
  - **QC Uniqueness & Commit Safety (`bft_qc_unique`, `bft_commit_safety`)**: Instantiates Layer 3's `Harmonia.Quorum.bft_honest_exists_at_least` to prove that any two duplicate-free BFT quorums satisfying $N \ge 3f+1$ and $N \le |Q| + f$ (i.e., $|Q| \ge N - f$) under $|F| \le f$ share at least one honest voter, forcing both proposer identity and committed value to agree (`leader₁ = leader₂ ∧ val₁ = val₂`).
  - **Refinement (`bft_commit_refines_spec`, `bft_safety_via_refinement`)**: Proves forward simulation to a sequential write-once per-view register (`sequentialBFTSpec`) and transfers cross-node commit agreement through refinement.

---

## 3. Repository Layout & Axiom Auditing

Harmonia strictly separates the **certified library** from **test and audit harnesses**:

```
Harmonia/                  # Certified library (compiled by `lake build`)
├── CS/                    # State machines, executions, simulations and opt-in interfaces
├── Distributed/           # Layer 2: Membership, Network, Protocol, Semantics, Properties
├── Theorems/              # Layer 3: Quorum, CAP, FLP, Causal, Lamport, VectorClock
├── VerifiedProtocols/     # Layer 4: QuorumLease, TwoPhaseCommit, BFTQuorumCommit
└── Examples/              # Reference witnesses for CS and Distributed models

HarmoniaTests/             # Regression probes, axiom audits, and negative fixtures
scripts/                   # Automated CI audit runners and external-consumer checks
```

Every theorem in `Harmonia/` is checked in CI by `HarmoniaTests/AuditPolicy.lean` and the Python audit runners in `scripts/`. These checks traverse the full Lean declaration DAG to ensure:
1. No `sorryAx`, custom axioms, or `unsafe` declarations appear anywhere in the transitive dependency closure.
2. The [compatibility baseline](scripts/compatibility.json) restricts choice dependencies by exact name and signature. The seven public exceptions in `Harmonia.Distributed` are `allocate_bounds`, `allocate_fresh`, `PoolWF.publish`, `wf_preserved`, `reachable_wf`, `Step.deliver_tid_absent` and `Step.no_replay_reachable`. The eighth recorded dependency is a generated proof for `allocate_bounds`.
3. Adversarial rejection fixtures (`*Rejection.lean`) are verified separately to confirm that the audit gates actively catch violations.

---

## 4. Model Scope & Boundaries

To read Harmonia's theorems accurately, keep two boundaries in mind:
- **Safety vs. Liveness**: The core models and `VerifiedProtocols` (`QuorumLease`, `TwoPhaseCommit`, `BFTQuorumCommit`) prove **safety** (invariants and simulation refinement over arbitrary finite executions under crash/recovery, message loss, and bounded Byzantine equivocation). They do not claim physical-time lease expiration, non-blocking 2PC termination under coordinator failure, multi-phase BFT view-change liveness, or network fairness.
- **Abstract Atomicity vs. Physical I/O**: In `Harmonia.Distributed`, a node's local state transition and durable write are modeled as an atomic step. Physical disk flush (`fsync`), cryptographic signature verification, and wire serialization are responsibilities of the concrete runtime layer.
