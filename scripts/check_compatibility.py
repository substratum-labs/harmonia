#!/usr/bin/env python3
"""Check every legacy import and audit the entire library with Lean 4.35.0.

Run python3 -B scripts/check_compatibility.py. The checked-in JSON factors the
old surface into direct export edges and one signature per source declaration.
For a deliberate new baseline, review --snapshot output separately. Ordinary
additions and moves preserving visibility need no snapshot update.
"""

import argparse
from hashlib import sha256
import json
from pathlib import Path
import re
import subprocess
import sys

from check_distributed_audit import PLATFORM_DISTRIBUTED, scrub
from check_model_modules import check_boundaries

ROOT = Path(__file__).resolve().parents[1]
BASELINE = ROOT / "scripts/compatibility.json"
OPTIONAL = ("Harmonia.CS", "Harmonia.Composition", "Harmonia.Models", "Harmonia.Verification")
ROOTS = ("Harmonia", *OPTIONAL, "Harmonia.Examples.Foundation", "Harmonia.Examples.Distributed")
GENERIC = ("Harmonia.Verification.Safety", "Harmonia.Verification.Replay")
# Extend explicitly when a new generic dependency is introduced. Concrete
# verification and network modules must not enter through a shared helper.
CORE_MODULES = {
    "Harmonia.Core.Information", "Harmonia.Core.TransitionSystem",
    "Harmonia.Core.Execution", "Harmonia.Core.Invariant", "Harmonia.Core.Refinement",
    "Harmonia.Core.Projection", "Harmonia.Core.WeakSimulation",
}
GENERIC_MODULES = {*GENERIC, "Harmonia.Models.Problem", *CORE_MODULES}
PROTOCOL_DISTRIBUTED = {
    "Harmonia.Distributed.Membership", "Harmonia.Distributed.Protocol",
    "Harmonia.Distributed.Network", "Harmonia.Distributed.Semantics",
    "Harmonia.Distributed.Properties",
}
FORBIDDEN = re.compile(r"\b(?:sorry|admit|sorryAx|axiom|native_decide|unsafe|Classical\.choice)\b")


def sources(root):
    files = [root / "Harmonia.lean", *(root / "Harmonia").rglob("*.lean")]
    modules = set()
    for file in files:
        name = ".".join(file.relative_to(root).with_suffix("").parts)
        if not file.is_file() or file != root / (name.replace(".", "/") + ".lean"):
            raise ValueError(f"missing or ambiguous module path {file}")
        # Anonymous examples do not survive in the imported environment.
        token = FORBIDDEN.search(scrub(file.read_text()))
        if token:
            raise ValueError(f"forbidden source token {token.group()} in {name}")
        modules.add(name)
    return modules


def run(command, **kwargs):
    result = subprocess.run(command, capture_output=True, text=True, **kwargs)
    if result.returncode:
        raise ValueError(f"{' '.join(command)} failed\n{(result.stderr + result.stdout)[-1800:]}")
    return result.stdout


def inspect(root=ROOT, roots=ROOTS, env=None):
    # Always run the extractor afresh, even if Lake replayed a cached build.
    program = "".join(f"import {name}\n" for name in roots) + """
import HarmoniaTests.Compatibility.Inspect
set_option maxHeartbeats 0 in
run_cmd HarmoniaTests.Compatibility.inspect
"""
    command = ["lean", "--stdin"] if env else ["lake", "env", "lean", "--stdin"]
    output = run(command, input=program, cwd=root, env=env)
    rows = {}
    for line in output.splitlines():
        row = json.loads(line)
        rows[row["name"]] = row
    return rows


def under(name, root):
    return name == root or name.startswith(root + ".")


def closure(graph, root):
    seen, todo = set(), [root]
    while todo:
        name = todo.pop()
        if name not in seen:
            if name not in graph:
                raise ValueError(f"missing module {name} under {root}")
            seen.add(name)
            todo.extend(graph[name])
    return seen


def inventory(rows, disk):
    imports = {}
    for name, row in rows.items():
        imports[name] = set()
        for dep in row["imports"]:
            if under(dep, "Init"):
                continue
            if dep not in disk:
                raise ValueError(f"forbidden import {name} -> {dep}")
            imports[name].add(dep)
    covered = set().union(*(closure(imports, root) for root in ROOTS))
    if disk != covered or disk != rows.keys():
        raise ValueError(f"uncovered sources {sorted(disk - covered)}, "
                         f"unexpected modules {sorted(rows.keys() - disk)}")
    for dep in closure(imports, "Harmonia"):
        if any(under(dep, opt) for opt in (*OPTIONAL, *PLATFORM_DISTRIBUTED)):
            raise ValueError(f"forbidden import Harmonia -> {dep}")
    # Check the lower layers independently, even when no generic checker imports them.
    # Report a Core violation at its source before checking the CS reexports.
    for root in sorted(m for m in imports if under(m, "Harmonia.Core")):
        for dep in closure(imports, root) - {root}:
            if dep not in CORE_MODULES:
                raise ValueError(f"forbidden import {root} -> {dep}")
    for root in (*GENERIC, *sorted(m for m in imports if under(m, "Harmonia.CS"))):
        allowed = GENERIC_MODULES if root in GENERIC else CORE_MODULES
        for dep in closure(imports, root):
            concrete = {"Cases", "Distributed", "Examples", "Models", "Network",
                        "Verification"}.intersection(dep.split("."))
            if dep not in allowed and (not under(dep, "Harmonia.CS") or concrete):
                raise ValueError(f"forbidden import {root} -> {dep}")
    for root in sorted(m for m in imports if under(m, "Harmonia.VerifiedProtocols.Implementation")):
        if "Harmonia.Distributed.Properties" not in imports[root]:
            raise ValueError(f"missing import {root} -> Harmonia.Distributed.Properties")
        for dep in closure(imports, root) - {root}:
            if ((under(dep, "Harmonia.Distributed") and dep not in PROTOCOL_DISTRIBUTED)
                    or under(dep, "Harmonia.VerifiedProtocols")
                    or any(under(dep, opt) for opt in OPTIONAL)):
                raise ValueError(f"forbidden import {root} -> {dep}")
    check_boundaries(imports, lambda name: closure(imports, name))


def digest(signature):
    return sha256(signature.encode()).hexdigest()[:32]


def snapshot(rows):
    return {
        "exports": {m: sorted({n for n in r["exports"] if under(n, "Harmonia")})
                    for m, r in rows.items()},
        "declarations": {m: {n: digest(t) for n, t in r["signatures"]} for m, r in rows.items()},
        "choice": {n: digest(t) for r in rows.values() for n, t in r["choice"]},
    }


def load_baseline():
    return json.loads(BASELINE.read_text())


def check(rows, disk, baseline):
    inventory(rows, disk)
    current = snapshot(rows)
    for module, row in rows.items():
        if row["violations"]:
            raise ValueError(f"forbidden dependency in {module}: {row['violations'][:5]}")
        for name, signature in row["choice"]:
            if baseline["choice"].get(name) != digest(signature):
                raise ValueError(f"unexpected Classical.choice in {module}: {name}")
    # Name and type identify a declaration. Its original module need not own it
    # anymore, but every old importing module must still expose it.
    owners = {}
    for module, declarations in current["declarations"].items():
        for name in declarations:
            if name in owners:
                raise ValueError(f"duplicate declaration {name}")
            owners[name] = module
    for declarations in baseline["declarations"].values():
        for name, key in declarations.items():
            if name not in owners:
                raise ValueError(f"missing declaration {name}")
            if current["declarations"][owners[name]][name] != key:
                raise ValueError(f"changed signature {name} in {owners[name]}")
    for root in baseline["exports"]:
        visible = closure(current["exports"], root)
        for module in sorted(closure(baseline["exports"], root)):
            for name in baseline["declarations"][module]:
                if owners[name] not in visible:
                    raise ValueError(f"{root} lost reexport {name} from {module}")
    return current


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--snapshot", action="store_true", help="print the checked candidate manifest")
    args = parser.parse_args()
    run(["lake", "build", "compatibilityTest"], cwd=ROOT)
    rows = inspect()
    current = check(rows, sources(ROOT), load_baseline())
    if args.snapshot:
        print(json.dumps(current, sort_keys=True, indent=2, ensure_ascii=False))
    else:
        def total(field):
            return sum(r[field] for r in rows.values())
        print(f"Compatibility passed for {len(rows)} modules, "
              f"{sum(map(len, current['declarations'].values()))} public signatures, "
              f"{total('theorems')} theorems, {total('declarations')} declarations, "
              f"{len(current['choice'])} existing choice dependencies")


if __name__ == "__main__":
    try:
        main()
    except (ValueError, OSError) as error:
        sys.exit(f"Compatibility check failed: {error}")
