"""Run from the repository root with python3 -m unittest discover -s tests/infra -p test_monitor_evidence.py."""
import json
import subprocess
import sys
import tempfile
import unittest
from pathlib import Path

from tools.infra import monitor_evidence as m


class MonitorEvidenceTests(unittest.TestCase):
    def test_all_demo_views(self):
        for mask in range(16):
            with self.subTest(mask=mask):
                fields = [f for i, f in enumerate(m.DEMO_FIELDS) if mask & (1 << i)]
                result = m.evaluate(m.aggregate(m.demo(), fields), m.aggregate(m.demo(True), fields))
                complete = mask & 1 and mask & 10
                errors = 0 if complete else 4 if mask & 4 else 16
                hits = 32 if complete else 4 if mask & 4 else 16
                for key in ("historical", "holdout_refit"):
                    self.assertEqual(result[key]["minimum_errors"], errors)
                    self.assertEqual(result[key]["mandatory_review"], 0 if complete else 32)
                self.assertEqual(result["holdout_fixed"]["correct"], hits)

    def test_traffic(self):
        self.assertIsNone(m.traffic({}))
        for fields, d in [(["report"], "9/16"), (["answer", "grade"], "0"),
                          (["question", "answer"], "1")]:
            r = m.traffic(m.aggregate(m.demo(), fields))
            self.assertEqual(r["pearson_dependence"], d)
            self.assertEqual(r["supported_log_zero"], d != "9/16")
        constant = m.traffic({"A": [0, 2], "B": [0, 3]})
        self.assertTrue(constant["independent"] and constant["separated"])

    def test_small_weighted_cells(self):
        from itertools import product
        for a, b, c, d in product(range(5), repeat=4):
            fine = m.stats({i: pair for i, pair in enumerate([(a, b), (c, d)]) if sum(pair)})
            coarse = min(a + c, b + d)
            self.assertEqual(fine["minimum_errors"] < coarse, (a - b) * (c - d) < 0)
            if a + b + c + d:
                t = fine["binary_traffic"]
                self.assertEqual(t["independent"], a * d == b * c)
                self.assertEqual(t["separated"], a * b == c * d == 0)
                self.assertEqual(t["supported_log_zero"], t["pearson_dependence"] in ("0", "1"))

    def test_partial_review(self):
        rows = [{"v": "A", "ok": True, "n": 6}, {"v": "A", "ok": False, "n": 1},
                {"v": "B", "ok": False, "n": 4}, {"v": "B", "ok": True, "n": 0}]
        s = m.stats(m.aggregate(rows, ["v"], "ok", "n"))
        self.assertEqual((s["records"], s["minimum_errors"], s["mandatory_review"],
                          s["max_safe_decisions"]), (11, 1, 7, 4))

    def test_ties_and_unseen_predict_false(self):
        train = m.aggregate([{"truth": t, "v": None} for t in [True, False]], ["v"])
        test = m.aggregate([{"truth": False, "v": v} for v in [None, 1]], ["v"])
        s = m.evaluate(train, test)["holdout_fixed"]
        self.assertEqual((s["correct"], s["unseen_records"]), (2, 1))

    def test_no_positive_mass(self):
        r = m.evaluate({}, {})
        self.assertIsNone(r["historical"]["best_accuracy"])
        self.assertIsNone(r["holdout_fixed"]["accuracy"])
        self.assertEqual(r["historical"]["minimum_errors"], 0)

    def test_reject_invalid_rows(self):
        for bad in [{"truth": 1, "v": True}, {"truth": False}, {"truth": True, "v": []}]:
            with self.assertRaises(ValueError):
                m.aggregate([bad], ["v"])
        for weight in [True, -1, "1"]:
            with self.assertRaises(ValueError):
                m.aggregate([{"truth": True, "w": weight}], [], weight="w")
        with self.assertRaises(ValueError):
            m.aggregate(m.demo(), ["truth"])

    def test_file_cli(self):
        with tempfile.TemporaryDirectory() as folder:
            path = Path(folder) / "history.jsonl"
            path.write_text('{"truth":true,"v":true}\n{"truth":false,"v":1}\n'
                            '{"truth":true,"v":1.0}\n', encoding="utf-8")
            out = subprocess.check_output([sys.executable, m.__file__, str(path), "--fields", "v"])
            s = json.loads(out)["historical"]
            self.assertEqual((s["groups"], s["minimum_errors"], s["mandatory_review"]), (2, 1, 2))
            for bad in ['{"v":false,"v":true}', '{"v":NaN}', "[]x"]:
                path.write_text(bad, encoding="utf-8")
                with self.assertRaises(ValueError):
                    list(m.records(path))


if __name__ == "__main__":
    unittest.main()
