#!/usr/bin/env python3
"""Check two pinned FloodSet queries and replay the early projection locally."""

import argparse
import hashlib
import json
import os
from pathlib import Path
import selectors
import signal
import subprocess
import sys
import tempfile
import time

PIN = "d618dab314bf67d96f78e1ef226e9b2eb45f9080"
SHA = "c86de6a5703959400d917605c72d21836ea5e09881e7b73df934fec248fe1b84"
MODULE = "veil module FloodSet"
STOP = "/-! ## Verification: Interactive Invariant Discovery"
GUARD = "require round = f + 1"
QUERY = "#model_check interpreted { node := Fin 3, value := Fin 2 } { f := 1 } (sequential := true)"
ROOT = Path(__file__).resolve().parents[2]
LIMIT = 65536


def run(args, cwd, timeout=120):
    """Bound the entire process group and reject unexpected diagnostics."""
    deadline = time.monotonic() + timeout
    with subprocess.Popen(args, cwd=cwd, start_new_session=True, stdin=subprocess.DEVNULL,
                          stdout=subprocess.PIPE, stderr=subprocess.PIPE) as proc, \
            selectors.DefaultSelector() as streams:
        try:
            out = bytearray()
            for stream in (proc.stdout, proc.stderr):
                streams.register(stream, selectors.EVENT_READ)
            while streams.get_map():
                left = deadline - time.monotonic()
                if left <= 0 or not (events := streams.select(left)):
                    raise TimeoutError("process timeout")
                for key, _ in events:
                    chunk = os.read(key.fd, 8192)
                    if not chunk:
                        streams.unregister(key.fd)
                    elif key.fileobj is proc.stderr or len(out) + len(chunk) > LIMIT:
                        raise ValueError("unexpected stderr or oversized output")
                    else:
                        out.extend(chunk)
            return proc.wait(timeout=deadline - time.monotonic()), bytes(out)
        except BaseException:
            try:
                os.killpg(proc.pid, signal.SIGKILL)
            except ProcessLookupError:
                pass
            raise


def prefix(root):
    if run(["git", "rev-parse", "HEAD"], root) != (0, (PIN + "\n").encode()):
        raise ValueError("unsupported Veil revision")
    with (root / "Examples/Tutorial/FloodSet.lean").open("rb") as file:
        data = file.read(LIMIT + 1)
    if len(data) > LIMIT or hashlib.sha256(data).hexdigest() != SHA:
        raise ValueError("unsupported tutorial")
    text = data.decode()
    body = text.partition(STOP)[0]
    if text.count(STOP) != 1 or body.count(MODULE) != 1 or body.count(GUARD) != 1:
        raise ValueError("unexpected tutorial structure")
    return body.replace(MODULE, MODULE + "\nset_option veil.deferVCGeneration true")


def transcript(path, x):
    """Generate one canonical member of the two-trace language from its sends."""
    inputs = (1, 1, 0)
    nodes = range(3)
    delivery = {(i, j) for i in (0, 1) for j in nodes} | {(2, 0 if x else 1), (2, 2)}
    views = {(i, inputs[i]) for i in nodes}
    decisions = set()
    lines = [f"{path}:249:0: error: ❌ Violation: safety_failure (violates: agreement)",
             "  Theory:", "    f = 1"]

    def relation(pairs):
        return "{" + ", ".join(map(str, sorted(pairs))) + "}"

    def mapping(values):
        return "{" + ", ".join(f"{i} ↦ {str(v).lower()}" for i, v in enumerate(values)) + "}"

    for step, action in enumerate(("init", "crash(n=2)", "advanceRound",
                                   "nodeDecide(n=0)", "nodeDecide(n=1)")):
        lines.append(f"  State {step} (via {action}):")
        if step == 0:
            lines.append("    choices: initialValue = " + mapping(inputs))
        elif step == 2:
            lines.append("    choices: delivery = " + relation(delivery))
            received = {(j, v) for i, v in views for j in (0, 1) if (i, j) in delivery}
            views |= received
        elif step >= 3:
            actor = step - 3
            value = min(v for i, v in views if i == actor)
            decisions.add((actor, value))
            lines.append(f"    choices: v = {value}")
        lines.extend([f"    round = {int(step >= 2)}", "    initialValue = " + mapping(inputs),
                      "    W = " + relation(views), "    decision = " + relation(decisions),
                      "    crashed = " + mapping((False, False, step > 0)),
                      "    crashedInRound = " + mapping((0, 0, 0)),
                      f"    numCrashed = {int(step > 0)}"])
    a, b = (dict(decisions)[i] for i in (0, 1))
    return ("\n".join(lines) + "\n").encode(), (x, not x, a, b)


def decode(query, path, status, output):
    if query == "normal" and status == 0 and output == "✅ No violation (explored 578 states)\n".encode():
        return None
    if query == "early" and status == 1:
        for x in (False, True):
            expected, witness = transcript(path, x)
            if output == expected:
                return witness
    raise ValueError(f"unsupported {query} result (exit {status})")


def replay(directory, witness):
    literals = {(True, False, 0, 1): "true false 0 1",
                (False, True, 1, 0): "false true 1 0"}
    if tuple(map(type, witness)) != (bool, bool, int, int) or witness not in literals:
        raise ValueError("unsupported projection")
    args = literals[witness]
    path = directory / "Replay.lean"
    path.write_text(f"""import Harmonia.Verification.FloodReplay
open Harmonia.Verification Harmonia.Models.FloodSet.Three
example : MinimumWitness {args} := minimumReplay {args} (by decide)
example : earlyClaim.Counterexample := projectedCounterexample {args} (by decide)
""")
    if run(["lake", "env", "lean", str(path)], ROOT) != (0, b""):
        raise ValueError("local Lean replay failed")


def replay_saved(source, directory):
    """A saved diagnostic is an untrusted claim, never an attestation of origin."""
    with source.open("rb") as file:
        raw = file.read(LIMIT + 1)
    if len(raw) > LIMIT:
        raise ValueError("oversized trace")
    # The transient work directory is not part of the mathematical claim.
    # Strip only a filename on the first line. Compare every remaining byte.
    label, sep, _ = raw.partition(b":249:0: error:")
    if not sep or not label or any(byte < 32 or byte == 127 for byte in label):
        raise ValueError("invalid diagnostic")
    if label.split(b"/")[-1] not in (b"early.lean", b"Early.lean"):
        raise ValueError("unsupported trace")
    witness = decode("early", Path("early.lean"), 1, b"early.lean" + raw[len(label):])
    replay(directory, witness)
    return {"scope": "one round, three nodes, inputs 1 1 0, crash of node 2",
            "result": "projected minimum disagreement checked",
            "sends_to_survivors": witness[:2], "decisions": witness[2:]}


def check(root, directory, save=None):
    body = prefix(root)
    ext = {"darwin": "dylib", "linux": "so"}.get(sys.platform)
    if not ext:
        raise ValueError("unsupported platform")
    plugins = []
    for pkg, name in (("cvc5", "cvc5"), ("Qq", "Qq"), ("auto", "Auto"), ("smt", "Smt")):
        lib = root / f".lake/packages/{pkg}/.lake/build/lib/lib{pkg}_{name}.{ext}"
        if not lib.is_file():
            raise ValueError(f"missing plugin {pkg}")
        plugins.append(f"--plugin={lib}")
    report = {"revision": PIN, "tutorial_sha256": SHA, "query": QUERY}
    for query, guard in (("normal", GUARD), ("early", "require round = f")):
        path = directory / f"{query}.lean"
        source = body.replace(GUARD, guard) + f"\n#gen_spec\n{QUERY}\nend FloodSet\n"
        path.write_bytes(source.encode())
        result = run(["lake", "env", "lean", *plugins, str(path)], root)
        witness = decode(query, path, *result)
        entry = {"guard": guard, "source_sha256": hashlib.sha256(source.encode()).hexdigest()}
        if witness is None:
            entry.update(result="limited external report: no violation", explored=578)
        else:
            replay(directory, witness)
            if save is not None:
                with save.open("xb") as file:
                    file.write(b"early.lean" + result[1][len(str(path).encode()):])
            entry.update(result="projected one-round minimum disagreement checked",
                         sends_to_survivors=witness[:2], decisions=witness[2:])
        report[query] = entry
    return report


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("veil", type=Path, nargs="?", help="trusted prebuilt Veil checkout")
    parser.add_argument("--save-early", type=Path, help="write a new diagnostic file after replay")
    parser.add_argument("--replay", type=Path, help="check a saved early diagnostic without Veil")
    options = parser.parse_args()
    if (options.veil is None) == (options.replay is None) or (options.replay and options.save_early):
        parser.error("supply a checkout or --replay FILE")
    try:
        with tempfile.TemporaryDirectory() as work:
            directory = Path(work).resolve()
            report = (replay_saved(options.replay, directory) if options.replay
                      else check(options.veil.resolve(), directory, options.save_early))
            print(json.dumps(report, indent=2))
    except (ValueError, OSError, subprocess.SubprocessError) as error:
        kind = "unsupported" if str(error).startswith("unsupported") else "unknown"
        print(json.dumps({"result": kind, "reason": str(error)}), file=sys.stderr)
        sys.exit(2 if kind == "unsupported" else 1)
