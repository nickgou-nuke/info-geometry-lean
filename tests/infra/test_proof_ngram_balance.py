"""Synthetic checks for the matched next-head ranking experiment."""
from __future__ import annotations

import io
import json
import math
import tempfile
import unittest
from contextlib import redirect_stdout
from pathlib import Path
from unittest.mock import patch

from tools.infra import proof_ngram as ng
from tools.infra import proof_ngram_balance as balance


class ProofNGramBalanceTests(unittest.TestCase):
    def test_rectangular_uniform_marginals_and_smoothed_odds(self):
        a, b = ("have", "have"), ("apply", "intro")
        table = {a: {"rw": 3, "rfl": 4}, b: {"exact": 2, "rfl": 1}}
        model = balance.fit(table)
        self.assertEqual(model.heads, ("exact", "rfl", "rw"))
        self.assertLessEqual(model.max_relative_error, balance.TOLERANCE)
        rows = [model.balanced[a], model.balanced[b]]
        for row in rows:
            self.assertGreater(min(row), 0)
            self.assertAlmostEqual(math.fsum(row), 1 / 2, places=12)
        for col in zip(*rows):
            self.assertAlmostEqual(math.fsum(col), 1 / 3, places=12)
        p, q = rows
        self.assertAlmostEqual(p[0] * q[2] / (p[2] * q[0]), 0.1 * 0.1 / (3.1 * 2.1))

    def test_ranking_blend_and_shared_unseen_fallback(self):
        a, b = ("have", "have"), ("apply", "intro")
        for count, expected in [(3, "rw"), (9, "have")]:
            table = {a: {"have": count, "rw": 1}, b: {"have": 99, "rw": 1},
                     (): {"simp": 1000}, ("intro",): {"simp": 1000}}
            model = balance.fit(table)
            self.assertEqual(model.rank(a, "empirical"), ["have", "rw"])
            self.assertEqual(model.rank(a, "balanced"), ["rw", "have"])
            self.assertEqual(model.rank(a, "blend")[0], expected)
            for policy in balance.POLICIES:
                self.assertEqual(model.rank(("ext", "intro"), policy), ["have", "rw"])
        with self.assertRaises(ValueError):
            model.rank(a, "unknown")

    def test_identical_rows_balance_to_ties(self):
        table = {("a", "b"): {"rw": 5, "intro": 1}, ("b", "c"): {"rw": 5, "intro": 1}}
        self.assertEqual(balance.fit(table).rank(("a", "b"), "balanced"), ["intro", "rw"])

    def test_invalid_fit(self):
        for epsilon in (0, -1, float("inf"), float("nan")):
            with self.subTest(epsilon=epsilon), self.assertRaises(ValueError):
                balance.fit({("a", "b"): {"rw": 1}}, epsilon)
        for table in ({}, {(): {"rw": 1}}, {("a", "b"): {"rw": 0}}):
            with self.subTest(table=table), self.assertRaises(ValueError):
                balance.fit(table)

    def test_weighted_training_entropy(self):
        rows = {("have", "have"): {"rw": 1, "simp": 1}, ("a", "b"): {"rw": 6}}
        stats = balance._training_stats(rows)
        self.assertAlmostEqual(stats["H(A)"], 3 - 7 / 8 * math.log2(7))
        self.assertEqual(stats["H(A|K)"], 0.25)
        self.assertEqual(stats["have_have"], {"windows": 2, "support": 2, "H(A|have,have)": 1})

    def test_tie_break_preserves_counts_and_uses_balanced_on_ties(self):
        # Context `a` has equal counts for "exact" and "rw", while `b` makes "exact" rare overall
        # so Sinkhorn balancing gives "exact" a higher balanced conditional probability than "rw".
        a, b = ("have", "have"), ("apply", "intro")
        table = {
            a: {"exact": 2, "rw": 2, "simp": 5},
            b: {"rw": 90, "simp": 10},
        }
        model = balance.fit(table)
        self.assertEqual(model.rank(a, "empirical"), ["simp", "exact", "rw"])
        self.assertEqual(model.rank(a, "balanced")[0], "exact")
        self.assertEqual(model.rank(a, "tie_break"), ["simp", "exact", "rw"])
        # Flip head names to confirm "tie_break" follows balanced probability, not alphabetical order.
        table_alpha = {
            a: {"apply": 2, "zebra": 2, "mid": 5},
            b: {"apply": 90, "mid": 10},
        }
        model_alpha = balance.fit(table_alpha)
        self.assertEqual(model_alpha.rank(a, "empirical"), ["mid", "apply", "zebra"])
        self.assertEqual(model_alpha.rank(a, "tie_break"), ["mid", "zebra", "apply"])

    def test_topic_cli_keeps_unknown_labels_and_excludes_unknown_histories(self):
        paths = [f"lean/InfoGeometry/T{i}/F.lean" for i in range(100)]
        train = next(p for p in paths if not ng.heldout(p, True))
        test = next(p for p in paths if ng.heldout(p, True))
        common = "  intro x\n  rw [h]\n  simp\n"
        novel = "  intro x\n  rw [h]\n  exact h\n"
        unseen = "  apply h\n  intro y\n  exact y\n"
        files = [(train, common), (test, common + "\n" + novel + "\n" + unseen)]
        _, index = ng.benchmark(files, "a" * 40, topic=True)
        out = io.StringIO()
        with tempfile.TemporaryDirectory() as directory, redirect_stdout(out):
            path = Path(directory) / "index.json"
            path.write_text(json.dumps(index), encoding="utf-8")
            with patch.object(ng, "sources", return_value=files):
                balance.main(["--index", str(path)])
        report = json.loads(out.getvalue())
        self.assertEqual(report["training"]["observed_heads"], 1)
        score = report["heldout"]
        self.assertEqual(score["windows"], 3)
        self.assertEqual(score["seen_history_windows"], 2)
        self.assertEqual(score["coverage_pct"], 66.667)
        for policy in balance.POLICIES:
            for k in balance.BUDGETS:
                self.assertEqual(score["seen_history_recall"][policy][f"top_{k}"], {"hits": 1, "pct": 50})
        with self.assertRaisesRegex(ValueError, "training split"):
            balance.benchmark(files, {("intro", "rw"): {"simp": 2}}, True)
        no_seen = balance.benchmark([(train, common), (test, unseen)],
                                    {("intro", "rw"): {"simp": 1}}, True)
        self.assertIsNone(no_seen["heldout"]["seen_history_recall"]["blend"]["top_1"]["pct"])


if __name__ == "__main__":
    unittest.main()
