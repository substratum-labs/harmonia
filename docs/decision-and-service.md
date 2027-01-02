# Decisions, service and evidence

All examples use explicit imports. The default library and earlier umbrella
imports keep their existing declarations. The following interfaces are
independently importable. Names used by examples are not a release guarantee.

## Reconstruct a joint relation

```lean
import Harmonia.CS.Keyed
open Harmonia.CS.Keyed

example : Exact (fun x y : Bool => x = y) id id :=
  factor _ _ _ (fun _ => True) (fun _ => True)
    (fun _ _ => ⟨fun e => ⟨trivial, trivial, e⟩, fun e => e.2.2⟩)
```

For a relation R, Rebuild admits a pair only if each endpoint occurs
in R and the two keys match. Exact equates that test with membership in R.
The criterion theorem requires equal keys on each edge and closure under
crossing two edges whenever the new endpoints have equal keys.
For example, constant keys and just the two diagonal edges on Booleans
fail closure. The theorem does not supply a way to learn a key locally.

## Separate decisions from the outcome test

```lean
import Harmonia.Distributed.Core.Consensus
open Harmonia.Distributed.Core.Consensus

example (x : Input 3) (correct : Fin 3 → Prop) (a : Fin 3 → Option Bool) :
    (Harmonia.Distributed.Core.DecisionTask.mk x (fun _ => True) correct 2).Accepts 2 a ↔
      Task x correct (atCut a) :=
  decision_iff x correct a 2
```

All participants contribute an input. Safety compares every decision,
including decisions made before a crash. Completion requires a nonempty
correct set and a decision from each correct participant. The model supplies
the correct set. A single snapshot need not preserve a history of outputs.

| Import under Harmonia.Distributed.Semantics | What it checks |
|---|---|
| Bounded | A nonempty input domain exactly indexed by required challenges. At least one outcome per challenge, with safety and due on every outcome |
| Bounded.Laws | Reindexing with challenge coverage and equal outcome sets |
| Bounded.Histories | The image of all admitted histories. The strict finite problem replaces acceptance by safety and due and requires service on every allowed pair |

A reporter can cover every input but omit a bad result. The bridge applies
to the canonical image. A different reading needs its own correspondence
proof. Count a possible refusal as an outcome. A terminal test cannot establish
unbounded progress.

## Match a client to a provider

| Import | Scope |
|---|---|
| Harmonia.Distributed.Algorithms.FloodSet.Keyed | First-round survivor bits under a fixed crash |
| Harmonia.Distributed.Semantics.Buffered.Keyed | A fixed prestate, compatible actor and medium, and unchanged node frame |
| Harmonia.Distributed.Algorithms.FloodSet.Bounded | The three-node case with an explicit decision rule |
| Harmonia.CS.IOA.Context | Finite synchronization with a compatible signature and a separate supply obligation |
| Harmonia.Distributed.Algorithms.FIFO.Expansion | Equal finite visible languages for an ideal queue and two initially empty unbounded serial queues |

Safety transfers by trace inclusion. Existence of a successful trace also
needs a witness. A queue that only accepts can have a safe language and
never deliver. See [the repeated payload tests](../HarmoniaTests/Platform/Delivery.lean)
for the distinction between stopping within six transitions and taking six
transitions with exactly two acceptances. The bound excludes idle steps.

## Replay a disagreement

```lean
import Harmonia.Adapters
open Harmonia.Adapters.FloodSet

def sample : Packet := ⟨.earlyIndependent, true, false, some 0, some 1⟩
example : check sample = true := by decide
example := same_history sample (by decide)
```

A rejected packet yields unknown. A checked packet refutes the designated
early decision claim. It does not attest to the origin of the packet.
Import `Harmonia.Adapters.FloodSet.Projection` for the relation to full masks.
Different masks may have the same survivor observations.

Run `lake build platformAudit` for these modules and their regression proofs.
