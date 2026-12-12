"""Small offline arithmetic and collective checks, with no weights or devices."""
from importlib.util import find_spec
from itertools import combinations
from pathlib import Path
import re
import unittest

if find_spec("numpy") is not None:
    from tools.infra import engram_v41 as ev


@unittest.skipUnless(find_spec("numpy") is not None, "optional NumPy experiment")
class EngramV41Tests(unittest.TestCase):
    def test_lean_constants_and_rows(self):
        root = Path(__file__).resolve().parents[2] / "lean" / "InfoGeometry" / "LLM"

        def literals(file, declaration):
            definition = (root / file).read_text().split("def " + declaration + " ", 1)[1]
            body = definition.split("if ", 1)[1].split("\n\n", 1)[0]
            return [int(n) for n in re.findall(r"\d+", body)]

        # The true branch (layer 14) precedes the false branch (layer 1).
        layouts = list(ev.layouts())[::-1]
        self.assertEqual(literals("EngramResidueCode.lean", "modulus"),
                         [p for _, sizes, _ in layouts for p in sizes])
        self.assertEqual(literals("EngramOverlap.lean", "taps"),
                         [m // 2 for _, _, mult in layouts for m in mult])
        first, second = ev.report()["layers"]
        self.assertEqual([d["addresses"][t][j] - d["offsets"][j] for d, t, j in
                          [(first, 0, 0), (first, 1, 8), (second, 0, 16), (second, 1, 23)]],
                         [1733082, 13784072, 11901343, 15065990])

    def test_any_three_heads_and_midpoint(self):
        for _, sizes, _ in ev.layouts():
            for start in (0, 8, 16):
                p = sizes[start:start+8]
                for live in combinations(range(8), 3):
                    obs = [(ev.LIMIT - 1) % q if i in live else None for i, q in enumerate(p)]
                    self.assertEqual(ev.candidates(p, obs, 0), [ev.LIMIT - 1])
                witness = ev.probe_band(p)
                self.assertTrue(set(witness["two_head_alias"]) <= set(witness["radius_three_candidates"]))

    def test_exact_integer_ids_and_crt(self):
        import numpy as np

        _, p, m = next(ev.layouts())
        with self.assertRaises(TypeError):
            ev.addresses([1, 2, 3, 4.5], p, m)
        moduli = np.array(p[:8], dtype=np.int64)
        residues = np.array([(ev.LIMIT - 1) % q for q in p[:8]], dtype=np.int64)
        self.assertEqual(ev.candidates(moduli, residues, 0), [ev.LIMIT - 1])
        sizes, mult = np.array(p), np.array(m)
        a = ev.addresses(np.array([1, 2, 3, 4]), sizes, mult)
        b = ev.addresses(np.array([2, 3, 4, 5]), sizes, mult)
        self.assertEqual(ev.recover_five(sizes, mult, np.array(a), np.array(b)), [1, 2, 3, 4, 5])

    def test_temporal_consistency(self):
        for _, p, m in ev.layouts():
            a = ev.addresses([1, 2, 3, 4], p, m)
            b = ev.addresses([2, 3, 4, 5], p, m)
            self.assertEqual(ev.recover_five(p, m, a, b), [1, 2, 3, 4, 5])
            with self.assertRaises(ValueError):
                ev.recover_five(p, m, b, a)
            with self.assertRaises(ValueError):
                ev.addresses([0, 0, 0, ev.VOCAB], p, m)

    def test_synthetic_source_layout(self):
        sizes = [97, 101, 103, 107, 109, 113, 127, 131]
        batches = [[[sum(sizes[:h]) + i + 10*r for h in range(8)] for i in range(n)]
                   for r, n in enumerate(ev.COUNTS)]
        result = ev.exchange(sizes, batches, 1)
        self.assertEqual(result["rows_per_rank"], [198, 210, 222, 258])
        self.assertEqual(result["live_values_checked"], 13 * 8)
        with self.assertRaises(ValueError):
            ev.exchange(sizes, [[]] * 5, 1)

    def test_payload_and_ragged_replay(self):
        result = ev.report()
        for x in result["layers"]:
            self.assertEqual(x["repaired"], result["compressed_ids"])
            self.assertEqual(x["tp2_dp4"]["live_values_checked"], 13 * 24)
            self.assertEqual(x["tp2_dp4"]["heads_per_shard"], 3)
            self.assertEqual(x["tail_case"]["trimmed_heads"], 1)
        for item in result["table_payload_bytes"].values():
            self.assertEqual(sum(item["tp2_dp4_by_rank"]), item["one_copy"])
            self.assertEqual(item["four_replicas"], 4 * item["one_copy"])
