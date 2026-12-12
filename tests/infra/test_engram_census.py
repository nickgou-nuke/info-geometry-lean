"""Small, offline cross-checks for the optional Engram address experiment."""
from collections import Counter
from importlib.util import find_spec
from itertools import product
import unittest

if find_spec("numpy") is not None:
    from tools.infra import engram_census as ec


@unittest.skipUnless(find_spec("numpy") is not None, "optional NumPy experiment")
class EngramCensusTests(unittest.TestCase):
    def test_demo_order_and_range(self):
        groups = list(ec.schedule())
        self.assertEqual([(g["layer"], g["width"]) for g in groups],
                         [(1, 2), (1, 3), (15, 2), (15, 3)])
        self.assertEqual(len({p for g in groups for p in g["moduli"]}), 32)
        self.assertEqual(groups[0]["product4"], 174600047994423772265539)
        for g in groups:
            z = g["product3"]
            self.assertLessEqual(z, ec.MAX)
            self.assertGreater(g["product4"], ec.MAX)
            self.assertEqual([z % p for p in g["moduli"][:3]], [0, 0, 0])
            self.assertNotEqual(z % g["moduli"][3], 0)

    def test_unreduced_alias_and_overflow(self):
        words = ec.histories(8, 3, [1, 3, 5])
        self.assertEqual(words[7 * 64 + 3], words[7 * 64 + 8])
        self.assertEqual(words[7 * 64 + 3], 3 ^ 35)
        with self.assertRaises(ValueError):
            ec.histories(3, 2, [ec.MAX, 1])

    def test_literal_joint_tuples(self):
        groups = list(ec.schedule())[:2]
        # Tiny coprime heads force collisions even in the residue stage.
        groups[0]["moduli"][:2], groups[1]["moduli"][:2] = [3, 5], [7, 11]
        result = ec.run(list(range(8)), groups, toy=True)[1]["joint_census"]
        for h in (1, 2):
            counts = Counter()
            for z, y, x in product(range(8), repeat=3):
                pair = x ^ (3 * y)
                triple = pair ^ (5 * z)
                key = tuple(w % p for w, g in zip((pair, triple), groups)
                            for p in g["moduli"][:h])
                counts[key] += 1
            actual = result[f"first_{h}"]
            self.assertEqual(actual["classes"], len(counts))
            self.assertEqual(actual["colliding_pairs"],
                             sum(n * (n - 1) // 2 for n in counts.values()))

    def test_support_and_frequency_are_different(self):
        rows = {0: {"a": 7, "b": 2}, 1: {"c": 1, "d": 5}}
        pooled = ec.traffic(rows, [0, 0, 0, 1], ["a", "b"])
        self.assertEqual(pooled["queries_with_changed_support"], 3)
        self.assertEqual(pooled["best_training_hits_at_3"], 14)
        self.assertEqual(pooled["complete_recall_budget"], 4)
        self.assertEqual(ec.traffic(rows, range(4), ["a", "b"])["best_training_hits_at_3"], 15)
