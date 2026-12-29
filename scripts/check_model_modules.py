"""Verify coverage of opt-in sources and isolate the default import graph."""
from pathlib import Path
import re
from check_distributed_audit import (import_closure, module_name, module_path, parse_imports,
                                     platform_distributed, scrub)

ROOT = Path(__file__).resolve().parents[1]


def modules(root, name):
    return {module_name(root, path) for path in (root / name.replace(".", "/")).rglob("*.lean")}


def check_boundaries(sources, dependencies):
    """Apply the same transitive limits to source imports and to Lean's imported graph."""
    static = {"Core.Information", "CS.Information", "CS.Control", "CS.Respects",
              "CS.Observation", "CS.Occurrence"}
    rounds = {"Core.TransitionSystem", "CS.Occurrence", "Distributed.Core.Participation"}
    contract = {"Core.TransitionSystem", "Core.Information", "CS.Interface", "CS.Respects"}
    problem = {"Core.TransitionSystem", "Core.Execution", "Core.Information", "CS.Execution.History",
               "CS.Information", "CS.Observation", "CS.Problem"}
    limits = {
        "CS.Solvability": problem,
        "Distributed.Core.DecisionTask": set(),
        "Distributed.Core": static | {"Distributed.Core.Decisions", "Distributed.Core.DecisionTask",
                                      "Distributed.Core.Joint", "Distributed.Core.Participation"},
        "Distributed.Models.Decision": problem | {"Distributed.Core.DecisionTask"},
        "Distributed.Models.Rounds": rounds,
        "Distributed.Models.RequestResponse": contract,
        "Distributed.Models.Storage": set(),
        "Distributed.Semantics.Rounds": rounds | {"Distributed.Models.Rounds", "Core.Information",
            "CS.Information", "CS.Observation", "Distributed.Core.Joint"},
        "Distributed.Algorithms.FloodSet": rounds | {"Distributed.Models.Rounds"},
        "Distributed.Algorithms.Lease": contract | {"Distributed.Models.RequestResponse",
                                                    "Distributed.Models.Storage"},
    }
    for name, allowed in limits.items():
        source = "Harmonia." + name
        for dep in dependencies(source) - {source}:
            if dep.removeprefix("Harmonia.") not in allowed:
                raise ValueError(f"forbidden import {source} -> {dep}")

    cases = {"FloodSet", "Lease"}
    for source in sorted(sources):
        parts = source.split(".")
        semantic = len(parts) > 1 and parts[1] in {"Models", "Distributed"}
        own_case = cases.intersection(parts)
        if not semantic and not own_case:
            continue
        buffered = source in {"Harmonia.Models.Buffered", "Harmonia.Distributed.Semantics.Buffered"}
        for dep in dependencies(source) - {source}:
            if semantic and (dep == "Harmonia.Verification" or dep.startswith("Harmonia.Verification.")):
                raise ValueError(f"forbidden import {source} -> {dep}")
            if (own_case or buffered) and (cases - own_case).intersection(dep.split(".")):
                raise ValueError(f"forbidden import {source} -> {dep}")
            if own_case and "Draws" not in parts and dep == "Harmonia.Distributed.RandomProgress":
                raise ValueError(f"forbidden import {source} -> {dep}")


def check(root):
    entries = ("Harmonia.CS", "Harmonia.Composition", "Harmonia.Models", "Harmonia.Verification")
    production = set()
    production_closure = set()
    for entry in entries:
        sources = modules(root, entry)
        closure = import_closure(root, entry)
        if not sources or not sources <= closure:
            raise ValueError(f"incomplete entry point {entry}")
        production_closure.update(closure)
        production.update(sources | {entry})
    distributed = {m for m in modules(root, "Harmonia.Distributed") if platform_distributed(m)}
    if not distributed <= import_closure(root, "Harmonia.Models"):
        raise ValueError("incomplete distributed model imports")
    production.update(distributed)
    tests = modules(root, "HarmoniaTests.Platform")
    if not tests or not (production | tests) <= import_closure(root, "HarmoniaTests.PlatformAudit"):
        raise ValueError("uncovered module or test")
    if production & import_closure(root, "Harmonia"):
        raise ValueError("optional module reached through default import")
    for name in production | tests:
        source = scrub(module_path(root, name).read_text())
        if re.search(r"\b(?:sorry|admit|axiom|sorryAx|native_decide)\b", source):
            raise ValueError(f"forbidden declaration in {name}")
    # The closure contains only local sources, so inspect imports for toolchain names too.
    for name in production_closure:
        for dep in parse_imports(module_path(root, name).read_text()):
            if dep != "Init" and not dep.startswith(("Harmonia.", "Init.")):
                raise ValueError(f"unexpected import by {name}: {dep}")
    replay = import_closure(root, "Harmonia.Verification.Replay")
    if "Harmonia.Models.Cases" in replay:
        raise ValueError("generic replay imports concrete cases")
    check_boundaries(production, lambda name: import_closure(root, name))
    print(f"Model inventory passed for {len(production)} modules and {len(tests)} tests")


if __name__ == "__main__":
    check(ROOT)
