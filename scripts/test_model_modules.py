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

    def test_direct_std_import(self):
        self.add_import("Harmonia/Models.lean", "Std")
        with self.assertRaisesRegex(ValueError, r"unexpected import by Harmonia\.Models: Std"):
            check(self.root)

    def test_transitive_lean_import(self):
        self.add_import("Harmonia/Core/TransitionSystem.lean", "Lean")
        with self.assertRaisesRegex(ValueError, r"unexpected import by Harmonia\.Core\.TransitionSystem: Lean"):
            check(self.root)

    def test_init_imports_allowed(self):
        self.add_import("Harmonia/Models.lean", "Init")
        self.add_import("Harmonia/Models.lean", "Init.Data.List.Perm")
        check(self.root)

    def test_default_root_rejects_opt_in_models(self):
        self.add_import("Harmonia.lean", "Harmonia.Models")
        with self.assertRaisesRegex(ValueError, "optional module reached through default import"):
            check(self.root)


if __name__ == "__main__":
    unittest.main()
