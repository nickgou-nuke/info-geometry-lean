"""Systematic slot and lattice reference tests. No model or GPU required."""

from collections import Counter
from fractions import Fraction
from math import inf, nextafter
import unittest

from tools.infra import engram_golay as legacy
from tools.infra import engram_systematic as gs


class SystematicSlotTests(unittest.TestCase):
    def test_basis_and_change_of_payload(self):
        self.assertEqual(gs.to_polynomial(1), 0xF25)
        for i, row in enumerate(gs.G):
            self.assertEqual(row & gs.MASK, 1 << i)
            self.assertEqual(gs.syndrome(row), 0)
            for j, other in enumerate(gs.G):
                self.assertEqual(((row >> 12) & (other >> 12)).bit_count() % 2, int(i == j))
        for u in range(4096):
            m = gs.to_polynomial(u)
            self.assertEqual(gs.from_polynomial(m), u)
            w = gs.encode(u)
            self.assertEqual(w, legacy.encode(m))
            self.assertEqual(w & gs.MASK, u)
            self.assertEqual(gs.decode(w), u)
            self.assertEqual(gs.decode_legacy(w), m)
            self.assertEqual(gs.decode23(gs.encode23(u)), u)

    def test_all_short_errors_and_every_extended_syndrome(self):
        u = 0x345
        w = gs.encode(u)
        counts = Counter()
        for weight in range(5):
            for e in legacy.error_masks(weight):
                s = gs.syndrome(w ^ e)
                self.assertEqual(s, gs.syndrome(e))
                self.assertEqual(gs.decode(w ^ e), u if weight <= 3 else None)
                self.assertEqual(gs.decode_legacy(w ^ e), legacy.decode(w ^ e))
                if weight == 4:
                    counts[s] += 1
                else:
                    self.assertEqual(gs.leaders()[s], e)
        self.assertEqual(len(gs.leaders()), 4096)
        self.assertEqual(set(counts), {i for i, e in enumerate(gs.leaders()) if e is None})
        self.assertEqual(Counter(counts.values()), {6: 1771})

    def test_correction_lists_and_trusted_location(self):
        w = gs.encode(0x345)
        for weight in range(5):
            for e in legacy.error_masks(weight):
                masks = gs.corrections(w ^ e)
                if weight < 4:
                    self.assertEqual(masks, (e,))
                else:
                    self.assertEqual(len(masks), 6)
                    self.assertIn(e, masks)
                    for i in range(24):
                        if e & (1 << i):
                            self.assertEqual(gs.corrections(w ^ e, known_flip=i), (e,))
        self.assertEqual(gs.corrections(w, known_flip=0), ())
        with self.assertRaises(ValueError):
            gs.corrections(w, known_flip=24)

    def test_all_five_sets_complete_to_octads(self):
        from itertools import combinations

        counts = Counter()
        for points in combinations(range(24), 5):
            f = sum(1 << i for i in points)
            o = gs.complete_octad(f)
            self.assertEqual(o.bit_count(), 8)
            self.assertEqual(f & o, f)
            self.assertEqual(gs.syndrome(o), 0)
            counts[o] += 1
        self.assertEqual(Counter(counts.values()), {56: 759})
        with self.assertRaises(ValueError):
            gs.complete_octad(0xF)

    def test_punctured_perfect_code(self):
        self.assertEqual(len(gs.leaders(23)), 2048)
        self.assertNotIn(None, gs.leaders(23))
        self.assertEqual(min(gs.encode23(m).bit_count() for m in range(1, 4096)), 7)
        for weight in range(5):
            for e in legacy.error_masks(weight):
                if e >= (1 << 23):
                    continue
                u = gs.decode23(gs.encode23(0xA65) ^ e)
                self.assertEqual(u == 0xA65, weight <= 3)

    def test_detection_is_separate_from_correction(self):
        for weight in range(1, 8):
            for e in legacy.error_masks(weight):
                self.assertNotEqual(gs.syndrome(e), 0)
                if weight <= 6 and e < (1 << 23):
                    self.assertNotEqual(gs.syndrome23(e), 0)
        self.assertIsNone(gs.decode(0x35))
        for e in (0x75, 0x475, 0xC75):
            self.assertEqual(gs.decode(e), 0xC75)
            self.assertEqual(gs.decode_legacy(e), 1)
        self.assertEqual(gs.syndrome(0x800C75), 0)
        self.assertEqual(gs.syndrome23(0xC75), 0)

    def test_two_block_rows_and_legacy_read(self):
        offset, size = 384006168, 16000001
        for x in (0, 1, 4095, 4096, size - 1):
            row = offset + x
            w = gs.encode_row(row, offset, size)
            self.assertEqual((w & gs.MASK) | (((w >> 24) & gs.MASK) << 12), x)
            old = legacy.encode_row(row, offset, size)
            for mask in (0, 0x15, 0x15000015, 0x35, 0x75, 0x35000000):
                self.assertEqual(gs.decode_row(old ^ mask, offset, size, polynomial=True),
                                 legacy.decode_row(old ^ mask, offset, size))
            self.assertEqual(gs.decode_row(w ^ 0x15000015, offset, size), row)
            self.assertIsNone(gs.decode_row(w ^ 0x35000000, offset, size))
        self.assertIsNone(gs.decode_row(gs.encode_row(size), offset, size))
        with self.assertRaises(ValueError):
            gs.encode_row(offset + size, offset, size)
        with self.assertRaises(ValueError):
            gs.decode_row(1 << 48)

    def test_bad_inputs(self):
        for f, n in ((gs.encode, 12), (gs.encode23, 12), (gs.to_polynomial, 12),
                     (gs.syndrome, 24), (gs.decode, 24), (gs.decode23, 23)):
            for x in (-1, 1 << n):
                with self.assertRaises(ValueError):
                    f(x)
        with self.assertRaises(ValueError):
            gs.leaders(22)
        for x in ([0] * 23, [0] * 25, [inf] * 24, [float("nan")] * 24):
            with self.assertRaises(ValueError):
                gs.decode_leech(x)


class LeechBallTests(unittest.TestCase):
    def test_minimal_shell(self):
        self.assertEqual(gs.shell_counts(), {
            "shapes": {"4^2": 1104, "2^8": 97152, "3^1 1^23": 98304},
            "distinct": 196560,
        })

    def test_strict_midpoint(self):
        m = [2, 2] + [0] * 22
        self.assertIsNone(gs.decode_leech(m, numerator=True))
        v = gs.nearest_leech(m, numerator=True)
        self.assertEqual(sum((a - b) ** 2 for a, b in zip(v, m)), 8)
        h = Fraction(1, 10**30)
        self.assertEqual(gs.decode_leech([2-h, 2-h] + m[2:], numerator=True), (0,) * 24)
        self.assertEqual(gs.decode_leech([2+h, 2+h] + m[2:], numerator=True),
                         (4, 4) + (0,) * 22)

    def test_continuous_slot_codebook(self):
        w = gs.encode(0xA51)
        v = [2 * ((w >> i) & 1) for i in range(24)]
        self.assertEqual(gs.decode_real_slot([x + Fraction(1, 2) for x in v],
                                             numerator=True), 0xA51)
        v[0] = 2 - v[0]
        self.assertEqual(gs.decode_real_slot(v, numerator=True), 0xA51)
        v[1] = 2 - v[1]
        self.assertIsNone(gs.decode_real_slot(v, numerator=True))
        self.assertIsNone(gs.decode_real_slot([-1] + [0.375] * 23))

    def test_physical_coordinates(self):
        self.assertEqual(gs.decode_leech([nextafter(1, 0)] + [0] * 23), (0,) * 24)
        self.assertIsNone(gs.decode_leech([1] + [0] * 23))
        self.assertIsNone(gs.decode_leech([nextafter(1, inf)] + [0] * 23))
        self.assertEqual(gs.decode_leech([-1.5, -1.5] + [0] * 22), (-4, -4) + (0,) * 22)
        self.assertEqual(gs.decode_leech([-1] + [0.375] * 23), (-3,) + (1,) * 23)

    def test_parity_repair(self):
        # Independent rounding would give (4, 0, ...), an invalid numerator.
        for sign in (-1, 1):
            y = [sign * Fraction(9, 4), sign * Fraction(19, 10)] + [0] * 22
            self.assertEqual(gs.decode_leech(y, numerator=True), (sign * 4,) * 2 + (0,) * 22)
            y[1] = 0
            self.assertEqual(gs.decode_leech(y, numerator=True), (0,) * 24)

    def test_arbitrary_code_cosets_and_large_translation(self):
        w = gs.encode(0x357)
        for eps in (0, 1):
            v = [eps + 2 * ((w >> i) & 1) for i in range(24)]
            v[3] -= 4 * eps
            v[10] += 8 * 10**30
            y = [x + Fraction(1, 2) for x in v]
            self.assertEqual(gs.decode_leech(y, numerator=True), tuple(v))


if __name__ == "__main__":
    unittest.main()
