"""The reviewed module and declaration bijections for the CS library."""

from hashlib import sha256
import json
from pathlib import Path

BASELINE = Path(__file__).with_name("compatibility.json")
MODULES = {
    "Harmonia.Core.TransitionSystem": "Harmonia.CS.Dynamics.TransitionSystem",
    "Harmonia.Core.Execution": "Harmonia.CS.Execution.Finite",
    "Harmonia.Core.Invariant": "Harmonia.CS.Dynamics.Invariant",
    "Harmonia.Core.Refinement": "Harmonia.CS.Simulation.Forward",
    "Harmonia.Core.Projection": "Harmonia.CS.Behavior.Projection",
    "Harmonia.Core.WeakSimulation": "Harmonia.CS.Simulation.Weak",
    "Harmonia.Core.Information": "Harmonia.CS.Information.Basic",
}
FOUNDATIONS = frozenset(MODULES.values())
NAMESPACES = {
    "Harmonia.Foundation": "Harmonia.CS",
    "Harmonia.Distributed.Information": "Harmonia.CS.Information",
}

# Digests of the original seven files after the import and namespace substitutions.
SOURCE_HASHES = {
    "Harmonia.CS.Dynamics.TransitionSystem": "179601699e5da8719320f3532566be70b589a147b2b001d40d8c337ee581f3d4",
    "Harmonia.CS.Execution.Finite": "ec4ceaba8d8c3b3c6c5d56f56fc9ba69c6e20eb66fe5009f326993c6027ccbbd",
    "Harmonia.CS.Dynamics.Invariant": "a06acad64240beeae1f952e31213a856814c245ab873b832b57beb6b87210aff",
    "Harmonia.CS.Simulation.Forward": "f506428c1726fd8b9cf0c0c3744bed9c702aa3534536a1af1ce6f91c2d7696ae",
    "Harmonia.CS.Behavior.Projection": "f6fc417046af69f97805749ea85b54e85a598857f3eeaa04fc4c9993f3071a84",
    "Harmonia.CS.Simulation.Weak": "39b800af9f590be3865da8ff02f2a7101eefd2d0bc59d833f97aa2ab1dfa402d",
    "Harmonia.CS.Information.Basic": "7c7dc3820cd824be33398d24ae3e6ee160549bc90e67fcf732388ffcd6802c13",
}


def symbol(name):
    for old, new in NAMESPACES.items():
        if name == old or name.startswith(old + "."):
            return new + name[len(old):]
    return name


def translate(data):
    """Keep the historical signature digests and translate only the lookup keys."""
    modules = {m: MODULES.get(m, m) for m in data["exports"]}
    names = [n for group in data["declarations"].values() for n in group]
    if len(set(modules.values())) != len(modules) or len(set(map(symbol, names))) != len(names):
        raise ValueError("migration collision")
    return {
        "exports": {modules[m]: sorted(modules[d] for d in deps)
                    for m, deps in data["exports"].items()},
        "declarations": {modules[m]: {symbol(n): t for n, t in group.items()}
                         for m, group in data["declarations"].items()},
        "choice": {symbol(n): t for n, t in data["choice"].items()},
    }


def original():
    raw = BASELINE.read_bytes()
    if sha256(raw).hexdigest() != "5b88aec67e3cdef1f7089a87fea023285947bbb76a187f6d39e40a711a207ee7":
        raise ValueError("changed historical API manifest")
    return json.loads(raw)


def load_baseline():
    return translate(original())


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


def check_default(dependencies):
    graph = load_baseline()["exports"]
    for root in [*sorted(FOUNDATIONS), "Harmonia"]:
        expected = closure(graph, root)
        actual = dependencies(root)
        if actual != expected:
            raise ValueError(f"forbidden import change under {root}: {sorted(actual ^ expected)}")


def check_sources(root):
    for module, expected in SOURCE_HASHES.items():
        path = root / (module.replace(".", "/") + ".lean")
        if sha256(path.read_bytes()).hexdigest() != expected:
            raise ValueError(f"changed foundational source {module}")
