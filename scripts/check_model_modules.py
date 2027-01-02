"""Verify coverage of opt-in sources and isolate the default import graph."""
from pathlib import Path
import re

from cs_migration import FOUNDATIONS, check_default
from check_distributed_audit import (import_closure, module_name, module_path, parse_imports,
                                     platform_distributed, scrub)

ROOT = Path(__file__).resolve().parents[1]


def modules(root, name):
    return {module_name(root, path) for path in (root / name.replace(".", "/")).rglob("*.lean")}


def check_boundaries(sources, dependencies):
    """Apply the same transitive limits to source imports and to Lean's imported graph."""
    static = {"CS.Information.Basic", "CS.Information", "CS.Control", "CS.Respects",
              "CS.Observation", "CS.Occurrence"}
    rounds = {"CS.Dynamics.TransitionSystem", "CS.Occurrence", "Distributed.Core.Participation"}
    contract = {"CS.Dynamics.TransitionSystem", "CS.Information.Basic", "CS.Interface", "CS.Respects"}
    problem = {"CS.Dynamics.TransitionSystem", "CS.Execution.Finite", "CS.Information.Basic", "CS.Execution.History",
               "CS.Information", "CS.Observation", "CS.Problem"}
    execution = {"CS.Dynamics.TransitionSystem", "CS.Execution.Finite"}
    projection = execution | {"CS.Behavior.Projection"}
    semantics = execution | {"CS.Dynamics.Invariant", "Distributed.Membership", "Distributed.Protocol",
                             "Distributed.Network", "Distributed.Semantics"}
    ballots = {"Theorems.Quorum", "Distributed.Ballots"}
    queue = projection | {"Distributed.FIFO.Service", "Distributed.Mechanisms.Service"}
    limits = {
        "CS.Solvability": problem,
        "Distributed.Core.DecisionTask": set(),
        "Distributed.Core": static | {"Distributed.Core.Decisions", "Distributed.Core.DecisionTask",
                                      "Distributed.Core.Joint", "Distributed.Core.Participation"},
        "Distributed.Theory.Tasks": {"Distributed.Core.DecisionTask"},
        "Distributed.Theory.Solvability": problem | {"CS.Solvability"},
        "Distributed.Theory.CAP": execution | {"Theorems.CAP"},
        "Distributed.Theory.FLP": execution | {"Theorems.FLP" + part for part in
            ("", "Initial", "Indistinguishability", "Extension", "Inputs", "Bounds")},
        "Distributed.Theory.Consistency": {"Distributed.History", "Distributed.Register", "Distributed.Weak"},
        "Distributed.Theory.Merging": {"Distributed.Grow"},
        "Distributed.Coordination.Commit": ballots,
        "Distributed.Coordination.Tags": ballots,
        "Distributed.Coordination.Fencing": semantics,
        "Distributed.Mechanisms.Quorum": {"Theorems.Quorum"},
        "Distributed.Mechanisms.Ballots": ballots,
        "Distributed.Mechanisms.Commit": ballots | {"Distributed.Coordination.Commit"},
        "Distributed.Mechanisms.Tags": ballots | {"Distributed.Coordination.Tags"},
        "Distributed.Mechanisms.Fencing": semantics | {"Distributed.Coordination.Fencing"},
        "Distributed.FIFO.Service": projection,
        "Distributed.Mechanisms.Service": projection,
        "Distributed.Mechanisms.FIFO": queue,
        "Distributed.Algorithms.FIFO": queue | {"CS.Simulation.Weak", "CS.Simulation.Forward",
            "CS.Dynamics.Invariant", "Distributed.FIFO", "Distributed.Mechanisms.FIFO"},
        "Distributed.Core.Consensus": {"Distributed.Core.DecisionTask"},
        "Distributed.Models.Decision": problem | {"Distributed.Core.DecisionTask"},
        "Distributed.Models.Rounds": rounds,
        "Distributed.Models.RequestResponse": contract,
        "Distributed.Models.Storage": set(),
        "Distributed.Semantics.Rounds": rounds | {"Distributed.Models.Rounds", "CS.Information.Basic",
            "CS.Information", "CS.Observation", "Distributed.Core.Joint"},
        "Distributed.Algorithms.FloodSet": rounds | {"Distributed.Models.Rounds"},
        "Distributed.Algorithms.Lease": contract | {"Distributed.Models.RequestResponse",
                                                    "Distributed.Models.Storage"},
    }
    for protocol in ("QuorumLease", "TwoPhaseCommit", "BFTQuorumCommit"):
        limits["Distributed.Algorithms." + protocol] = semantics | {
            "CS.Simulation.Forward", "Theorems.Quorum", "Distributed.Properties",
            "Distributed.Core.DecisionTask", "Distributed.Theory.Tasks",
            "VerifiedProtocols.Implementation." + protocol,
        }
    for name, allowed in limits.items():
        source = "Harmonia." + name
        for dep in dependencies(source) - {source}:
            if dep.removeprefix("Harmonia.") not in allowed:
                raise ValueError(f"forbidden import {source} -> {dep}")

    cases = {"FloodSet", "Lease"}
    providers = ("Harmonia.Distributed.Algorithms.", "Harmonia.Models.Cases.",
                 "Harmonia.VerifiedProtocols.")
    for source in sorted(sources):
        if not source.startswith("Harmonia.Adapters.") and source != "Harmonia.Adapters":
            for dep in dependencies(source):
                if dep == "Harmonia.Adapters" or dep.startswith("Harmonia.Adapters."):
                    raise ValueError(f"forbidden import {source} -> {dep}")
        parts = source.split(".")
        semantic = len(parts) > 1 and parts[1] in {"Models", "Distributed"}
        own_case = cases.intersection(parts)
        if not semantic and not own_case:
            continue
        buffered = source in {"Harmonia.Models.Buffered", "Harmonia.Distributed.Semantics.Buffered"}
        generic = (source + ".").startswith(("Harmonia.Distributed.Theory.",
                                             "Harmonia.Distributed.Mechanisms."))
        for dep in dependencies(source) - {source}:
            if generic and (dep == "Harmonia.Distributed.FIFO" or (dep + ".").startswith(providers)):
                raise ValueError(f"forbidden import {source} -> {dep}")
            if semantic and (dep == "Harmonia.Verification" or dep.startswith("Harmonia.Verification.")):
                raise ValueError(f"forbidden import {source} -> {dep}")
            if (own_case or buffered) and (cases - own_case).intersection(dep.split(".")):
                raise ValueError(f"forbidden import {source} -> {dep}")
            if own_case and "Draws" not in parts and dep == "Harmonia.Distributed.RandomProgress":
                raise ValueError(f"forbidden import {source} -> {dep}")


# These have additional dependencies. Importing them via the old umbrellas
# would expand the historical declaration surface of existing clients.
STANDALONE = {
    "Harmonia.Adapters": ("Harmonia.Adapters.FloodSet.Projection",),
    "Harmonia.CS": ("Harmonia.CS.IOA.Context",
                    "Harmonia.CS.Keyed",),
    "Harmonia.Models": ("Harmonia.Distributed.Algorithms.FloodSet.Bounded",
                        "Harmonia.Distributed.Algorithms.FIFO.Expansion",
                        "Harmonia.Distributed.Semantics.Buffered.Keyed",
                        "Harmonia.Distributed.Core.Consensus",
                        "Harmonia.Distributed.Semantics.Bounded.Histories",
                        "Harmonia.Distributed.Semantics.Bounded.Laws",
                        "Harmonia.Distributed.Theory.CausalCuts",
                        "Harmonia.Distributed.Theory.Reordering"),
    "Harmonia.Verification": ("Harmonia.Verification.Transport",),
}


def check(root):
    entries = ("Harmonia.CS", "Harmonia.Composition", "Harmonia.Models", "Harmonia.Verification", "Harmonia.Adapters")
    production = set()
    production_closure = set()
    covered = {}
    for entry in entries:
        sources = modules(root, entry)
        closure = import_closure(root, entry)
        for independent in STANDALONE.get(entry, ()):
            closure = closure | import_closure(root, independent)
        covered[entry] = closure
        if not sources or not sources <= closure:
            raise ValueError(f"incomplete entry point {entry}")
        production_closure.update(closure)
        production.update(sources | {entry})
    distributed = {m for m in modules(root, "Harmonia.Distributed") if platform_distributed(m)}
    if not distributed <= covered["Harmonia.Models"]:
        raise ValueError("incomplete distributed model imports")
    production.update(distributed)
    tests = modules(root, "HarmoniaTests.Platform")
    if not tests or not (production | tests) <= import_closure(root, "HarmoniaTests.PlatformAudit"):
        raise ValueError("uncovered module or test")
    if (production - FOUNDATIONS) & import_closure(root, "Harmonia"):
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
    check_default(lambda name: import_closure(root, name))
    check_boundaries(production, lambda name: import_closure(root, name))
    print(f"Model inventory passed for {len(production)} modules and {len(tests)} tests")


if __name__ == "__main__":
    check(ROOT)
