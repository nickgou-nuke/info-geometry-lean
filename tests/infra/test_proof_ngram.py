"""Synthetic regression tests for the offline tactic-head prior."""
from __future__ import annotations

import io
import json
import tempfile
import unittest
from contextlib import redirect_stdout
from pathlib import Path

from tools.infra import proof_ngram as ng


def fixture():
    paths = [f"lean/InfoGeometry/Example/{i}.lean" for i in range(100)]
    train = next(p for p in paths if not ng.heldout(p, False))
    test = next(p for p in paths if ng.heldout(p, False))
    common = "  intro x\n  rw [h]\n  simp\n"
    unseen = "  intro y\n  rw [k]\n  exact h"
    return [(train, common), (test, common + "\n" + unseen)]


class ProofNGramTests(unittest.TestCase):
    def test_overlapping_windows_stop_at_boundaries(self):
        rows = ng.examples("  intro x\n  rw [h]\n  simp\n  rfl")
        self.assertEqual(
            [(history, label) for history, label, _ in rows],
            [(("intro", "rw"), "simp"), (("rw", "simp"), "rfl")],
        )
        for barrier in ("  · rw [h]", "  -- rw [h]", "    rw [h]", "  rw [h] <;> simp",
                        "  /- outer /- inner -/\n  rw [h]\n  simp\n  rfl\n  -/"):
            with self.subTest(barrier=barrier):
                self.assertEqual(list(ng.examples("  intro x\n" + barrier + "\n  simp")), [])

    def test_split_before_training_and_overlap_control(self):
        files = fixture()
        self.assertEqual(ng.heldout(files[0][0], True), ng.heldout(files[1][0], True))
        report, index = ng.benchmark(files, "example")
        self.assertEqual(report["train_windows"], 1)
        self.assertEqual(report["heldout"]["n"], 2)
        for title in ("global", "one_previous", "two_previous"):
            self.assertEqual(report["heldout"][title]["top_3"]["hits"], 1)
        filtered = report["heldout_without_exact_train_triples"]
        self.assertEqual(filtered["n"], 1)
        self.assertEqual(filtered["two_previous"]["in_context_support"]["hits"], 0)
        self.assertEqual(len(index["entries"]), 3)
        for entry in index["entries"]:
            self.assertEqual(entry["counts"], {"simp": 1})

    def test_rank_by_longest_suffix_then_count_then_name(self):
        table = {("intro", "rw"): {"rfl": 1}, ("rw",): {"rfl": 2, "simp": 2, "rw": 2},
                 (): {"exact": 7, "simp": 8, "apply": 3}}
        self.assertEqual(ng.ranking(table, ("skip", "intro", "rw")), ["rfl", "rw", "simp", "exact", "apply"])
        self.assertEqual(ng.ranking(table, ("other", "rw")), ng.ranking(table, ("rw",)))
        self.assertEqual(ng.ranking(table, ("other",)), ["simp", "exact", "apply"])

    def test_trace_provenance_and_exact_pre_state(self):
        goal = [{"target": "Eq x y", "context": ["h : x = y"]}]
        src = {"goalsBefore": goal, "history": ["intro x", "rw [h]"]}
        meta = {"environmentFingerprint": "E", "buildFingerprint": "B",
                "sessionId": "S", "edgeKeys": ["a", "b", "c"]}
        row = {"input": src, "provenance": meta, "label": "exact h"}
        rows = [row, row, {**row, "provenance": dict(meta, sessionId="T"), "label": "simp"}]
        hist = ("intro", "rw")
        self.assertEqual(ng.trace_counts(rows, "E", "B", goal, hist), {"exact": 1, "simp": 1})
        for env, build, goals, history in [
            ("E2", "B", goal, hist), ("E", "B2", goal, hist),
            ("E", "B", [{"target": "other"}], hist), ("E", "B", goal, hist[::-1]),
        ]:
            self.assertFalse(ng.trace_counts(rows, env, build, goals, history))
        with self.assertRaises(ValueError):
            ng.trace_counts(rows, "E", "B", [], hist)

    def test_invalid_or_conflicting_trace_rows(self):
        src = {"goalsBefore": ["P"], "history": ["intro", "apply"]}
        meta = {"environmentFingerprint": "E", "buildFingerprint": "B",
                "sessionId": "S", "edgeKeys": ["a", "b", "c"]}
        row = {"input": src, "provenance": meta, "label": "exact h"}
        for bad in (dict(row, input=dict(src, history="ab")),
                    dict(row, provenance=dict(meta, edgeKeys=["a", "a", "b"])),
                    dict(row, provenance=dict(meta, sessionId=" ")),
                    dict(row, label="exact other")):
            with self.subTest(bad=bad), self.assertRaises(ValueError):
                ng.trace_counts([row, bad], "E", "B", ["P"], ("intro", "apply"))

    def test_suggest_cli_roundtrip(self):
        _, index = ng.benchmark(fixture(), "example")
        output = io.StringIO()
        with tempfile.TemporaryDirectory() as directory, redirect_stdout(output):
            path = Path(directory) / "heads.json"
            path.write_text(json.dumps(index), encoding="utf-8")
            ng.main(["suggest", "--index", str(path), "intro", "rw", "-k", "1"])
        response = json.loads(output.getvalue())
        self.assertEqual(response["source_commit"], "example")
        self.assertEqual(response["source_ranking_with_backoff"], ["simp"])
        self.assertTrue(response["requires_lean_replay"])


if __name__ == "__main__":
    unittest.main()
