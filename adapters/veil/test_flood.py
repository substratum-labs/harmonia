import sys
import tempfile
import unittest
from pathlib import Path
from unittest.mock import patch

import flood


class Boundary(unittest.TestCase):
    path = Path("early.lean")

    def setUp(self):
        self.trace, _ = flood.transcript(self.path, True)

    def test_projection(self):
        self.assertEqual(flood.decode("early", self.path, 1, self.trace), (True, False, 0, 1))
        other, _ = flood.transcript(self.path, False)
        self.assertEqual(flood.decode("early", self.path, 1, other), (False, True, 1, 0))

    def test_tamper(self):
        for old, new in [
            ("agreement", "strong_validity"), ("f = 1", "f = 2"),
            ("choices: initialValue = {0 ↦ 1", "choices: initialValue = {0 ↦ 0"),
            ("1 ↦ 1", "0 ↦ 1"), ("crash(n=2)", "crash(n=3)"),
            ("State 2", "State 3"), ("(2, 0), (2, 2)", "(2, 1), (2, 2)"),
            (", (2, 2)", ""), ("(1, 0), ", ""), ("round = 1", "round = 2"),
            ("crashedInRound = {0 ↦ 0", "crashedInRound = {0 ↦ 1"),
            ("numCrashed = 1", "numCrashed = 0"), ("2 ↦ true", "2 ↦ false"),
            ("W = {(0, 0), ", "W = {"), ("nodeDecide(n=1)", "nodeDecide(n=0)"),
            ("choices: v = 0", "choices: v = 1"), ("decision = {(0, 0)}", "decision = {}"),
            ("    decision = {}\n", ""), ("    round = 0", "    round = 0\n    round = 0"),
        ]:
            with self.subTest(old=old):
                bad = self.trace.replace(old.encode(), new.encode(), 1)
                self.assertNotEqual(bad, self.trace)
                with self.assertRaises(ValueError):
                    flood.decode("early", self.path, 1, bad)

    def test_status(self):
        ok = "✅ No violation (explored 578 states)\n".encode()
        self.assertIsNone(flood.decode("normal", self.path, 0, ok))
        for query, code, out in [
            ("normal", 1, ok), ("normal", 0, ok + ok), ("normal", 0, ok.replace(b"578", b"57")),
            ("early", 0, ok), ("early", -9, self.trace), ("early", 0, self.trace),
            ("early", 1, b"unknown"), ("early", 1, self.trace + b"error\n"),
            ("early", 1, b""), ("other", 1, self.trace), ("normal", 0, self.trace),
        ]:
            with self.assertRaises(ValueError):
                flood.decode(query, self.path, code, out)

    def test_untrusted_inputs(self):
        with patch.object(flood, "run", return_value=(0, b"wrong revision\n")):
            with self.assertRaises(ValueError):
                flood.prefix(Path.cwd())
        with self.assertRaises(ValueError):
            flood.replay(None, (True, False, "0\n#check Nat", 1))

    def test_saved_input(self):
        with tempfile.TemporaryDirectory() as tmp, patch.object(flood, "replay") as check:
            p = Path(tmp)/"saved"
            p.write_bytes(self.trace)
            result = flood.replay_saved(p, Path(tmp))
            self.assertEqual(result["decisions"], (0, 1))
            check.assert_called_once_with(Path(tmp), (True, False, 0, 1))
            for bad in (b"", b"extra\n" + self.trace, self.trace + b"!", b"x" * (flood.LIMIT+1),
                        self.trace.replace(b"early.lean",b"normal.lean"),
                        self.trace.replace(b"round = 1",b"round = 2")):
                p.write_bytes(bad)
                with self.assertRaises(ValueError):
                    flood.replay_saved(p, Path(tmp))
            self.assertEqual(check.call_count, 1)

    def test_process_limits(self):
        for source, limit in [("import time; time.sleep(5)", 0.1),
                              ("print('x' * 100000)", 5), ("import sys; print(1, file=sys.stderr)", 5)]:
            with self.assertRaises((ValueError, TimeoutError)):
                flood.run([sys.executable, "-c", source], Path.cwd(), limit)


if __name__ == "__main__":
    unittest.main()
