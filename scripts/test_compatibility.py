"""Run with lake env python3 -B scripts/test_compatibility.py after building compatibilityTest."""

import copy
import os
from pathlib import Path
import tempfile
import unittest

import check_compatibility as gate

PROTOCOLS = ("QuorumLease", "TwoPhaseCommit", "BFTQuorumCommit")

# Compile hostile declarations only in a disposable module, outside every Lake target.
EXTRA = "Harmonia.Examples.Mutation"
FIXTURE = """
namespace Outside
def original.{u} {α : Type u} (x y : α) := x
def renamed.{u} {α : Type u} (a y : α) := a
def reordered.{u} {α : Type u} (y x : α) := x
def explicitArg.{u} (α : Type u) (x y : α) := x
def strictArg.{u} ⦃α : Type u⦄ (x y : α) := x
def instanceArg.{u} {α : Type u} [h : Inhabited α] := h.default
def implicitArg.{u} {α : Type u} {h : Inhabited α} := h.default
def monomorphic {α : Type} (x y : α) := x
def changed.{u} {α : Type u} (x y : α) := (x, y)
private axiom postulate : False
private axiom unused : False
theorem indirect : True := postulate.elim
theorem choiceLeak (p : Prop) : p ∨ ¬p := Classical.em p
theorem downstream (p : Prop) : ¬¬p → p := fun h => (choiceLeak p).resolve_right h
unsafe def unchecked : Nat := 0
private theorem incomplete : True := by sorry
end Outside
"""


def compile_fixture():
    with tempfile.TemporaryDirectory(dir=gate.ROOT / ".lake") as directory:
        root = Path(directory)
        path = Path("Harmonia/Examples/Mutation.lean")
        (root / path.parent).mkdir(parents=True)
        (root / path).write_text(FIXTURE)
        env = dict(os.environ, LEAN_PATH=directory + os.pathsep + os.environ["LEAN_PATH"])
        gate.run(["lean", "-o", str(path.with_suffix(".olean")), str(path)], cwd=root, env=env)
        return gate.inspect(root, (EXTRA,), env)[EXTRA]


class CompatibilityTest(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.reports = gate.inspect(env=os.environ)
        cls.baseline = gate.load_baseline()
        cls.sources = gate.sources(gate.ROOT)
        cls.extra = compile_fixture()

    def setUp(self):
        self.rows = copy.deepcopy(self.reports)

    def check(self):
        gate.check(self.rows, self.sources, self.baseline)

    def remove(self, name):
        for row in self.rows.values():
            for entry in row["signatures"]:
                if entry[0] == name:
                    row["signatures"].remove(entry)
                    return row, entry
        self.fail(f"missing test declaration {name}")

    def test_orphan_example(self):
        with tempfile.TemporaryDirectory(dir=gate.ROOT / ".lake") as directory:
            root = Path(directory)
            (root / "Harmonia.lean").touch()
            path = root / "Harmonia/Examples/Unused.lean"
            path.parent.mkdir(parents=True)
            path.write_text('def sample := "sorry" /- axiom -/')
            with self.assertRaisesRegex(ValueError, "uncovered.*Examples.Unused"):
                gate.check(self.rows, self.sources | gate.sources(root), self.baseline)
            path.write_text("example : True := by sorry")
            with self.assertRaisesRegex(ValueError, "forbidden source token sorry"):
                gate.sources(root)

    def test_lost_reexport_while_declaration_still_exists(self):
        root = "Harmonia.Composition.Interface"
        # Preserve the surface of every downstream module independently.
        for row in self.rows.values():
            if root in row["exports"]:
                row["exports"].extend(self.rows[root]["exports"])
        self.rows[root]["exports"].clear()
        with self.assertRaisesRegex(ValueError, "Composition.Interface lost reexport"):
            self.check()

    def test_moved_and_extended(self):
        # The network now lies in the closed import sets for fencing and protocols.
        # Use an independent module for the legal move to a fresh source.
        old, entry = self.remove("Harmonia.Distributed.Timing.threshold")
        self.rows[EXTRA] = dict(self.extra, choice=[], violations=[],
                                signatures=[entry, *self.extra["signatures"]])
        old["imports"].append(EXTRA)
        old["exports"].append(EXTRA)
        gate.check(self.rows, self.sources | {EXTRA}, self.baseline)
        old["exports"].pop()
        with self.assertRaisesRegex(ValueError, "lost reexport Harmonia.Distributed.Timing.threshold"):
            gate.check(self.rows, self.sources | {EXTRA}, self.baseline)

    def test_missing_declaration(self):
        self.remove("Harmonia.version")
        with self.assertRaisesRegex(ValueError, "missing.*Harmonia.version"):
            self.check()

    def test_changed_signature(self):
        types = dict(self.extra["signatures"])
        self.assertNotEqual(types["Outside.instanceArg"], types["Outside.implicitArg"])
        for variant in ("renamed", "reordered", "explicitArg", "strictArg",
                        "monomorphic", "changed"):
            with self.subTest(variant=variant):
                baseline = copy.deepcopy(self.baseline)
                baseline["declarations"]["Harmonia"]["Outside.original"] = gate.digest(
                    types["Outside.original"])
                signatures = self.rows["Harmonia"]["signatures"]
                signatures.append(["Outside.original", types["Outside." + variant]])
                with self.assertRaisesRegex(ValueError, "changed signature Outside.original"):
                    gate.check(self.rows, self.sources, baseline)
                signatures.pop()

    def test_new_path_and_indirect_axioms(self):
        violations = dict(self.extra["violations"])
        self.assertTrue(any(n.endswith(".unused") for n in violations))
        self.assertTrue(violations["Outside.indirect"].endswith(".postulate"))
        self.assertEqual(violations["Outside.unchecked"], "unsafe")
        self.assertIn("sorryAx", violations.values())
        self.assertIn("Outside.downstream", dict(self.extra["choice"]))
        self.rows["Harmonia.Examples.Foundation"]["imports"].append(EXTRA)
        self.rows[EXTRA] = dict(self.extra, choice=[])
        with self.assertRaisesRegex(ValueError, "forbidden dependency.*Examples.Mutation"):
            gate.check(self.rows, self.sources | {EXTRA}, self.baseline)
        self.rows[EXTRA] = dict(self.extra, violations=[])
        with self.assertRaisesRegex(ValueError, "unexpected Classical.choice.*Outside"):
            gate.check(self.rows, self.sources | {EXTRA}, self.baseline)

    def test_choice_exception_requires_exact_name_and_signature(self):
        old = "Harmonia.Distributed.allocate_bounds"
        for name in (old, old + ".newProof"):
            with self.subTest(name=name):
                row = self.rows["Harmonia.Distributed.Network"]
                row["choice"].append([name, "different type"])
                with self.assertRaisesRegex(ValueError, "unexpected Classical.choice"):
                    self.check()
                row["choice"].pop()

    def test_import_boundaries(self):
        for module, dep in [
            ("Harmonia.Examples.Foundation", "Std"),
            ("Harmonia.Distributed.Network", "Lean.Elab"),
            ("Harmonia.Distributed.Network", "Harmonia.Examples.Foundation"),
            ("Harmonia", "Harmonia.Models.Problem"),
            ("Harmonia", "Harmonia.CS.Occurrence"),
            ("Harmonia.CS.IOA", "Harmonia.Distributed.Network"),
            ("Harmonia.CS.Interface", "Harmonia.Verification.Safety"),
            ("Harmonia.CS.Occurrence", "Harmonia.Models.Problem"),
            ("Harmonia.CS.Respects", "Harmonia.Distributed.Information"),
            ("Harmonia.CS.Solvability", "Harmonia.CS.IOA"),
            ("Harmonia.Core.Information", "Harmonia.Distributed.Network"),
            ("Harmonia.Models.Problem", "Harmonia.Distributed.Network"),
            ("Harmonia.Core.Execution", "Harmonia.Examples.Foundation"),
            ("Harmonia.Verification.Replay", "Harmonia.Models.Cases"),
            ("Harmonia.Distributed", "Harmonia.Distributed.Models.Storage"),
            ("Harmonia.Distributed", "Harmonia.Distributed.Theory.Tasks"),
            ("Harmonia.Distributed", "Harmonia.Distributed.Mechanisms.FIFO"),
            ("Harmonia.Distributed.FIFO.Service", "Harmonia.Distributed.FIFO"),
            ("Harmonia.Distributed.Mechanisms.FIFO", "Harmonia.Distributed.Algorithms.FIFO"),
            ("Harmonia.Distributed.Mechanisms.Service", "Harmonia.Distributed.FIFO"),
            ("Harmonia.Distributed.Theory", "Harmonia.Distributed.Algorithms.FloodSet"),
            ("Harmonia.Distributed.Theory.CAP", "Harmonia.VerifiedProtocols.Implementation.QuorumLease"),
            ("Harmonia.Distributed.Theory.Tasks", "Harmonia.CS.Problem"),
            ("Harmonia.Distributed.Theory.Solvability", "Harmonia.Models.Cases.Lease"),
            ("Harmonia.Distributed.Coordination.Commit", "Harmonia.Distributed.Semantics"),
            ("Harmonia.Distributed.Coordination.Tags", "Harmonia.Distributed.Coordination.Fencing"),
            ("Harmonia.Distributed.Algorithms.QuorumLease", "Harmonia.Distributed.Algorithms.TwoPhaseCommit"),
            ("Harmonia.Distributed.Algorithms.BFTQuorumCommit", "Harmonia.Verification.Replay"),
            ("Harmonia.Distributed.Algorithms.TwoPhaseCommit", "Harmonia.VerifiedProtocols.TwoPhaseCommit"),
            ("Harmonia.Distributed.Core", "Harmonia.Core.TransitionSystem"),
            ("Harmonia.Distributed.Core.DecisionTask", "Harmonia.Core.TransitionSystem"),
            ("Harmonia.Distributed.Core.Joint", "Harmonia.Distributed.Network"),
            ("Harmonia.Distributed.Models.Decision", "Harmonia.Distributed.Algorithms.FloodSet"),
            ("Harmonia.Distributed.Models.Rounds", "Harmonia.Distributed.Algorithms.FloodSet"),
            ("Harmonia.Distributed.Models.RequestResponse", "Harmonia.Distributed.Models.Storage"),
            ("Harmonia.Distributed.Semantics.Rounds", "Harmonia.Models.Rounds"),
            ("Harmonia.Distributed.Semantics.Buffered", "Harmonia.Verification.Replay"),
            ("Harmonia.Distributed.Semantics.Buffered", "Harmonia.Models.Cases.Lease"),
            ("Harmonia.Distributed.Algorithms.FloodSet", "Harmonia.Distributed.Algorithms.FloodSet.Three"),
            ("Harmonia.Distributed.Algorithms.FloodSet.Three", "Harmonia.Distributed.RandomProgress"),
            ("Harmonia.Distributed.Algorithms.Lease", "Harmonia.Distributed.History"),
            ("Harmonia.Models.Cases.Lease", "Harmonia.Distributed.Algorithms.FloodSet"),
            ("Harmonia.Models.Cases.FloodSet", "Harmonia.Distributed.Algorithms.Lease"),
            ("Harmonia.Models.Cases.FloodSet.Solvability", "Harmonia.Models.Cases.Lease"),
            ("Harmonia.Models.Cases.Lease.Solvability", "Harmonia.Verification.Lease.Evidence"),
            ("Harmonia.Verification.FloodSet.Replay", "Harmonia.Verification.Evidence"),
            ("Harmonia.Verification.FloodSet.Evidence", "Harmonia.Models.Cases.Lease"),
            ("Harmonia.Verification.Lease.Evidence", "Harmonia.Verification.FloodSet.Evidence"),
        ]:
            with self.subTest(module=module, dep=dep):
                self.rows[module]["imports"].append(dep)
                with self.assertRaisesRegex(ValueError, "forbidden import"):
                    self.check()
                self.rows[module]["imports"].pop()

    def test_generic_import_through_new_module(self):
        helper = "Harmonia.CS.Finite"
        self.rows[helper] = dict(self.extra, name=helper, imports=["Init"])
        # Check Safety independently, even if Replay stops importing it.
        self.rows["Harmonia.Verification.Replay"]["imports"] = ["Init"]
        self.rows["Harmonia.Verification.Safety"]["imports"].append(helper)
        gate.inventory(self.rows, self.sources | {helper})
        self.rows[helper]["imports"].append("Harmonia.Distributed.Information")
        with self.assertRaisesRegex(ValueError, "forbidden import Harmonia.Verification.Safety"):
            gate.inventory(self.rows, self.sources | {helper})

    def test_cs_import_through_new_module(self):
        helper = "Harmonia.CS.Helper"
        self.rows[helper] = dict(self.extra, name=helper, imports=["Init"])
        self.rows["Harmonia.Composition.Interface"]["imports"].append(helper)
        gate.inventory(self.rows, self.sources | {helper})
        self.rows[helper]["imports"].append("Harmonia.Distributed.Network")
        with self.assertRaisesRegex(ValueError, "forbidden import Harmonia.CS.Helper"):
            gate.inventory(self.rows, self.sources | {helper})

    def test_foundation_imports_network(self):
        self.rows["Harmonia.Core.WeakSimulation"]["imports"].append(
            "Harmonia.Distributed.Network")
        with self.assertRaisesRegex(ValueError, "forbidden import Harmonia.Core.WeakSimulation"):
            self.check()

    def test_protocol_imports(self):
        for protocol in PROTOCOLS:
            root = "Harmonia.VerifiedProtocols.Implementation." + protocol
            with self.subTest(root=root):
                self.rows[root]["imports"].append("Harmonia.Distributed")
                with self.assertRaisesRegex(ValueError, "forbidden import " + root):
                    self.check()
                self.rows[root]["imports"].pop()
        self.rows["Harmonia.Distributed.Properties"]["imports"].append(
            "Harmonia.Distributed.FIFO")
        with self.assertRaisesRegex(ValueError, "forbidden import Harmonia.VerifiedProtocols"):
            self.check()

    def test_isolated_imports(self):
        graph = {m: {d for d in r["imports"] if gate.under(d, "Harmonia")}
                 for m, r in self.rows.items()}
        transition = "Harmonia.Core.TransitionSystem"
        execution = "Harmonia.Core.Execution"
        information = "Harmonia.Core.Information"
        network = {"Harmonia.Distributed.Membership", "Harmonia.Distributed.Protocol"}
        projection = {transition, execution, "Harmonia.Core.Projection"}
        decision = "Harmonia.Distributed.Core.DecisionTask"
        tasks = "Harmonia.Distributed.Theory.Tasks"
        expected = {
            information: set(),
            "Harmonia.Distributed.Network": network,
            "Harmonia.Composition.Network": {*network, "Harmonia.Distributed.Network",
                                             "Harmonia.CS.Occurrence"},
            "Harmonia.CS.Interface": {transition},
            "Harmonia.CS.Occurrence": set(),
            "Harmonia.CS.Respects": {information},
            "Harmonia.CS.IOA": {transition, execution, "Harmonia.CS.Interface"},
            decision: set(),
            tasks: {decision},
            "Harmonia.Distributed.Theory.Solvability": {
                transition, execution, information, "Harmonia.CS.Execution.History",
                "Harmonia.CS.Information", "Harmonia.CS.Observation", "Harmonia.CS.Problem",
                "Harmonia.CS.Solvability"},
            "Harmonia.Distributed.FIFO.Service": projection,
            "Harmonia.Distributed.Mechanisms.Service": projection,
            "Harmonia.Distributed.Mechanisms.FIFO": {
                *projection, "Harmonia.Distributed.FIFO.Service", "Harmonia.Distributed.Mechanisms.Service"},
        }
        for protocol in PROTOCOLS:
            impl = "Harmonia.VerifiedProtocols.Implementation." + protocol
            expected[impl] = {
                *network, "Harmonia.Distributed.Network", "Harmonia.Distributed.Semantics",
                "Harmonia.Distributed.Properties", "Harmonia.Theorems.Quorum", transition,
                execution, "Harmonia.Core.Invariant", "Harmonia.Core.Refinement",
            }
            expected["Harmonia.Distributed.Algorithms." + protocol] = {
                *expected[impl], impl, tasks, decision}
        for root, deps in expected.items():
            with self.subTest(root=root):
                self.assertEqual(gate.closure(graph, root) - {root}, deps)

    def test_legacy_import_paths(self):
        # A facade still reexports the old modules even after their declarations move.
        old = self.baseline["exports"]
        current = gate.snapshot(self.rows)["exports"]
        for root in old:
            with self.subTest(root=root):
                self.assertLessEqual(gate.closure(old, root), gate.closure(current, root))

    def test_model_owners(self):
        declarations = gate.snapshot(self.rows)["declarations"]
        for module, names in {
            "CS.Solvability": ["CS.FiniteProblem", "CS.FiniteProblem.Solves"],
            "Distributed.Core.DecisionTask": ["Distributed.Core.DecisionTask"],
            "Distributed.Models.Decision": ["Models.decisionByStep"],
            "Distributed.Models.Rounds": ["Models.Round", "Models.Round.Local"],
            "Distributed.Algorithms.FloodSet": ["Models.FloodSet.rounds", "Models.FloodSet.decision"],
            "Distributed.Algorithms.FloodSet.Three": ["Models.FloodSet.Three.classify"],
            "Distributed.Algorithms.FloodSet.Draws": ["Models.FloodSet.Three.draws"],
            "Distributed.Models.RequestResponse": ["Models.RequestResponse.Contract"],
            "Distributed.Models.Storage": ["Models.RequestResponse.Separates"],
            "Distributed.Algorithms.Lease": ["Models.Lease.service"],
            "Models.Cases.FloodSet": ["Models.FloodSet.Three.earlyClaim", "Models.FloodSet.Three.deadlineClaim"],
            "Models.Cases.Lease": ["Models.Lease.writeClaim"],
            "Models.Cases.FloodSet.Solvability": ["Models.FloodSet.Three.bounded_coverage"],
            "Models.Cases.Lease.Solvability": ["Models.Lease.cached_impossible", "Models.Lease.strict_realizable"],
            "Verification.FloodSet.Evidence": ["Verification.earlyCounterexample"],
            "Verification.Lease.Evidence": ["Verification.leaseCounterexample"],
        }.items():
            with self.subTest(module=module):
                self.assertLessEqual({"Harmonia." + n for n in names}, declarations["Harmonia." + module].keys())

    def test_implementation_exports(self):
        # A compatibility facade alone must not supply any part of the narrow API.
        current = gate.snapshot(self.rows)
        moves = {
            "Harmonia.Composition.IOA": "Harmonia.CS.IOA",
            "Harmonia.Models.Buffered": "Harmonia.Distributed.Semantics.Buffered",
            "Harmonia.Verification.FloodReplay": "Harmonia.Verification.FloodSet.Replay",
            "Harmonia.Distributed.Information": "Harmonia.Core.Information",
            "Harmonia.Theorems.CAP": "Harmonia.Distributed.Theory.CAP",
            "Harmonia.Theorems.FLPBounds": "Harmonia.Distributed.Theory.FLP",
            "Harmonia.Distributed.Weak": "Harmonia.Distributed.Theory.Consistency",
            "Harmonia.Distributed.Grow": "Harmonia.Distributed.Theory.Merging",
            "Harmonia.Theorems.Quorum": "Harmonia.Distributed.Mechanisms.Quorum",
            "Harmonia.Distributed.Ballots": "Harmonia.Distributed.Mechanisms.Ballots",
        }
        for name in PROTOCOLS:
            moves[f"Harmonia.VerifiedProtocols.{name}"] = (
                f"Harmonia.VerifiedProtocols.Implementation.{name}")
        for legacy, narrow in moves.items():
            with self.subTest(narrow=narrow):
                visible = gate.closure(current["exports"], narrow)
                names = {n for m in visible for n in current["declarations"][m]}
                self.assertLessEqual(self.baseline["declarations"][legacy].keys(), names)
        for module, names in {
            "Harmonia.CS.Interface": ["Role", "RoleMap", "LocallyControlled", "ExternallySupplied",
                                      "Enabled", "Compatible", "Compatible.symm"],
            "Harmonia.CS.Occurrence": ["Occurrence", "Occurrence.mk", "Occurrence.actor",
                                       "Occurrence.action"],
            "Harmonia.CS.Respects": ["Respects", "respects_view", "Respects.refine",
                                     "Respects.knows", "respects_iff_closed", "no_unseen_bit"],
            "Harmonia.Composition.Network": ["sendOccurrence", "allocate_permitted"],
        }.items():
            with self.subTest(module=module):
                self.assertLessEqual({"Harmonia.Composition." + n for n in names},
                                     current["declarations"][module].keys())


if __name__ == "__main__":
    unittest.main()
