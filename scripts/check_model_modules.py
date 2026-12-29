"""Verify coverage of opt-in sources and isolate the default import graph."""
from pathlib import Path
import re
from check_distributed_audit import import_closure, module_name, module_path, parse_imports, scrub

ROOT = Path(__file__).resolve().parents[1]


def modules(root, name):
    return {module_name(root, path) for path in (root / name.replace(".", "/")).rglob("*.lean")}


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
    print(f"Model inventory passed for {len(production)} modules and {len(tests)} tests")


if __name__ == "__main__":
    check(ROOT)
