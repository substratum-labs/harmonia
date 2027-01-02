"""Regression tests for model dependency isolation."""
from pathlib import Path
import shutil
import tempfile
import unittest

from check_model_modules import ROOT, check


class ModelModuleTests(unittest.TestCase):
    def setUp(self):
        temp = tempfile.TemporaryDirectory()
        self.addCleanup(temp.cleanup)
        self.root = Path(temp.name)
        for directory in ("Harmonia", "HarmoniaTests"):
            shutil.copytree(ROOT / directory, self.root / directory)
        shutil.copyfile(ROOT / "Harmonia.lean", self.root / "Harmonia.lean")

    def add_import(self, source, module):
        path = self.root / source
        path.write_text(f"import {module}\n" + path.read_text())

    def test_adapter_cannot_flow_into_computation(self):
        self.add_import("Harmonia/CS/Keyed.lean", "Harmonia.Adapters")
        with self.assertRaisesRegex(ValueError, "forbidden import"):
            check(self.root)

    def test_consensus_does_not_assume_a_bounded_interpretation(self):
        self.add_import("Harmonia/Distributed/Core/Consensus.lean",
                        "Harmonia.Distributed.Semantics.Bounded")
        with self.assertRaisesRegex(ValueError, "forbidden import"):
            check(self.root)

    def test_provider_independence(self):
        for source, dep in [
            ("FIFO.Service", "FIFO"),
            ("Mechanisms.FIFO", "FIFO"),
            ("Mechanisms.Service", "Algorithms.FIFO"),
            ("Theory.Tasks", "Algorithms.FloodSet"),
            ("Theory.Solvability", "Algorithms.Lease"),
            ("Theory.Consistency", "Algorithms.TwoPhaseCommit"),
            ("Theory", "Algorithms.TwoPhaseCommit"),
            ("Mechanisms", "Algorithms.FIFO"),
            ("Coordination.Commit", "Semantics"),
            ("Coordination.Tags", "Coordination.Fencing"),
        ]:
            path = self.root / "Harmonia/Distributed" / (source.replace(".", "/") + ".lean")
            original = path.read_text()
            with self.subTest(source=source):
                try:
                    self.add_import(path, "Harmonia.Distributed." + dep)
                    with self.assertRaisesRegex(ValueError, "forbidden import"):
                        check(self.root)
                finally:
                    path.write_text(original)

    def test_fifo_rejects_indirect_provider(self):
        helper = self.root / "Harmonia/Distributed/Mechanisms/Helper.lean"
        helper.write_text("import Harmonia.Distributed.FIFO\n")
        self.add_import("Harmonia/Distributed/Mechanisms/Service.lean", "Harmonia.Distributed.Mechanisms.Helper")
        with self.assertRaisesRegex(ValueError, r"forbidden import Harmonia\.Distributed\.Mechanisms\.Service "):
            check(self.root)

    def test_direct_std_import(self):
        self.add_import("Harmonia/Models.lean", "Std")
        with self.assertRaisesRegex(ValueError, r"unexpected import by Harmonia\.Models: Std"):
            check(self.root)

    def test_transitive_lean_import(self):
        self.add_import("Harmonia/CS/Dynamics/TransitionSystem.lean", "Lean")
        with self.assertRaisesRegex(ValueError, r"unexpected import by Harmonia\.CS\.Dynamics\.TransitionSystem: Lean"):
            check(self.root)

    def test_init_imports_allowed(self):
        self.add_import("Harmonia/Models.lean", "Init")
        self.add_import("Harmonia/Models.lean", "Init.Data.List.Perm")
        check(self.root)

    def test_semantics_rejects_checker(self):
        self.add_import("Harmonia/Models/Buffered.lean", "Harmonia.Verification.Replay")
        with self.assertRaisesRegex(ValueError, "forbidden import"):
            check(self.root)

    def test_static_core_rejects_transition_system(self):
        self.add_import("Harmonia/Distributed/Core/Decisions.lean", "Harmonia.CS.Dynamics.TransitionSystem")
        with self.assertRaisesRegex(ValueError, "forbidden import"):
            check(self.root)

    def test_decision_requirements_stand_alone(self):
        self.add_import("Harmonia/Distributed/Core/DecisionTask.lean", "Harmonia.CS.Observation")
        with self.assertRaisesRegex(ValueError, r"forbidden import Harmonia\.Distributed\.Core\.DecisionTask "):
            check(self.root)

    def test_decision_history_rejects_provider(self):
        self.add_import("Harmonia/Distributed/Models/Decision.lean", "Harmonia.Distributed.Algorithms.FloodSet")
        with self.assertRaisesRegex(ValueError, r"forbidden import Harmonia\.Distributed\.Models\.Decision "):
            check(self.root)

    def test_solvability_rejects_concrete_case(self):
        self.add_import("Harmonia/CS/Solvability.lean", "Harmonia.Models.Cases.Lease")
        with self.assertRaisesRegex(ValueError, r"forbidden import Harmonia\.CS\.Solvability "):
            check(self.root)

    def test_missing_solvability_probe(self):
        audit = self.root / "HarmoniaTests/PlatformAudit.lean"
        audit.write_text(audit.read_text().replace("import HarmoniaTests.Platform.LeaseSolvability\n", ""))
        with self.assertRaisesRegex(ValueError, "uncovered module or test"):
            check(self.root)

    def test_evidence_rejects_transitive_case_import(self):
        self.add_import("Harmonia/Verification/FloodSet/Replay.lean", "Harmonia.Verification.Evidence")
        with self.assertRaisesRegex(ValueError, "forbidden import"):
            check(self.root)

    def test_buffered_rejects_concrete_cases(self):
        self.add_import("Harmonia/Distributed/Semantics/Buffered.lean", "Harmonia.Models.Cases.Lease")
        with self.assertRaisesRegex(ValueError, "forbidden import"):
            check(self.root)

    def test_default_root_rejects_opt_in_models(self):
        self.add_import("Harmonia.lean", "Harmonia.Models")
        with self.assertRaisesRegex(ValueError, "optional module reached through default import"):
            check(self.root)


if __name__ == "__main__":
    unittest.main()
