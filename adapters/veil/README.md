# FloodSet replay

Run from the Harmonia root with Python 3.10 or later, Git, and both Lean
toolchains already installed. Supply a trusted, prebuilt Veil 2.0 checkout at
`d618dab314bf67d96f78e1ef226e9b2eb45f9080` with Lean 4.36.0 and the cvc5,
Qq, Auto and Smt shared libraries in their Lake package build directories.
The adapter checks HEAD and the tutorial bytes. It trusts the remaining
checkout, Lake configuration and compiled plugins to match that revision.

```sh
lake build Harmonia.Verification.FloodReplay
lake env lean HarmoniaTests/Platform/FloodReplay.lean
python3 -B adapters/veil/test_flood.py
python3 -B adapters/veil/flood.py "$VEIL_ROOT"
```

Set `VEIL_ROOT` to the checkout directory. The last command runs two
independent interpreted, sequential queries in temporary files on macOS or
Linux. Both use three nodes, two values and one allowed crash. The adapter
defers verification condition generation and stops before interactive
invariant discovery. Only the decision guard changes between queries.

* At round `f + 1`, the expected response is a limited external report of
  578 explored states with no violation. The text gives no depth or
  completeness guarantee. No safety theorem follows.
* At round `f`, the expected response is an agreement failure. The decoder
  reconstructs both supported transcripts and requires an exact byte match,
  including the diagnostic location and all choices and state fields.
  Initial values are 1, 1, 0. Node two crashes at round zero and sends to
  itself and exactly one survivor. Both survivors broadcast to all nodes.
  The decoder updates views from the previous snapshot and records minimum
  decisions in node order, zero then one.

Harmonia's Lean 4.35 process checks the two survivor delivery bits and their
outputs with `minimumReplay`. The projection combines the crash and broadcast
into one legal round, drops the send to the stopped receiver and observes
both decisions at the deadline. `projectedCounterexample` separately checks
the existing singleton/default claim for these inputs. The rules can differ
on other views. Neither theorem verifies Veil, the decoder or a general
correspondence between systems.

To save a checked diagnostic and replay it on a machine with only the
Harmonia toolchain, use the following commands after building the module.

```sh
python3 -B adapters/veil/flood.py "$VEIL_ROOT" --save-early early.log
python3 -B adapters/veil/flood.py --replay early.log
```

The save option never overwrites an existing file. Offline input loses
only the temporary directory on the first diagnostic line. A matching
diagnostic can be manufactured. Successful replay establishes the
projected witness independently of its origin.

Live mode requires both queries and local replay before reporting results. Other output
formats, traces, statuses, stderr, timeouts (120 seconds per process) and
output over 64 KiB fail with a nonzero exit. No raw diagnostic becomes Lean
source. The tool has no service or deployment integration.
