"""Binary Golay decoder and optional Flash integration tests, CPU only."""

from collections import Counter
from importlib.util import find_spec
from math import comb
import unittest

from tools.infra import engram_golay as eg


class EngramGolayTests(unittest.TestCase):
    def test_all_messages_match_lean_convolution(self):
        # ExtendedBinaryGolay.generatorSupport, cyclicGolayWord and parityBit.
        support = {0, 2, 4, 5, 6, 10, 11}
        weights = Counter()
        for m in range(4096):
            bits = [i for i in range(12) if m & (1 << i)]
            coeff = [sum((j - i) % 23 in support for i in bits) % 2 for j in range(23)]
            coeff.append(sum(coeff) % 2)
            w = eg.encode(m)
            self.assertEqual(w, sum(bit << i for i, bit in enumerate(coeff)))
            self.assertEqual(eg.syndrome(w), 0)
            self.assertEqual(eg.decode(w), m)
            weights[w.bit_count()] += 1
        self.assertEqual(weights, {0: 1, 8: 759, 12: 2576, 16: 759, 24: 1})

    def test_every_mask_through_four_errors(self):
        # The syndrome is linear. Exercise every mask on three codewords.
        messages = (0, 0x345, 0xFFF)
        clean = [eg.encode(m) for m in messages]
        syndromes = set()
        for weight in range(5):
            seen = 0
            for mask in eg.error_masks(weight):
                s = eg.syndrome(mask)
                self.assertNotIn(s, syndromes)
                if weight <= 3:
                    syndromes.add(s)
                for m, w in zip(messages, clean):
                    self.assertEqual(eg.syndrome(w ^ mask), s)
                    self.assertEqual(eg.decode(w ^ mask), m if weight <= 3 else None)
                seen += 1
            self.assertEqual(seen, comb(24, weight))
        self.assertEqual(len(syndromes), 2325)

    def test_midpoint_and_wrong_decoding(self):
        self.assertEqual(eg.encode(1), 0x800C75)
        mid = 0x35  # positions 0, 2, 4 and 5
        self.assertEqual(mid.bit_count(), 4)
        self.assertEqual((mid ^ eg.encode(1)).bit_count(), 4)
        self.assertIsNone(eg.decode(mid))
        self.assertEqual(eg.decode(mid ^ (1 << 6)), 1)

    def test_local_row_bounds_and_per_half_budget(self):
        off, size = 368015793, 16000889
        for row in (off, off + 4095, off + 4096, off + size - 1):
            w = eg.encode_row(row, off, size)
            self.assertEqual(eg.decode_row(w, off, size), row)
            mask = 7 | (7 << 24)
            self.assertEqual(eg.decode_row(w ^ mask, off, size), row)
            for four in (15, 15 << 24):
                self.assertIsNone(eg.decode_row(w ^ four, off, size))
        self.assertEqual(eg.encode_row(1 << 12), eg.encode(1) << 24)
        self.assertIsNone(eg.decode_row(eg.encode_row(size), off, size))
        self.assertEqual(eg.decode_row(eg.encode_row((1 << 24) - 1)), (1 << 24) - 1)
        for f, limit in ((eg.encode, 1 << 12), (eg.decode, 1 << 24),
                         (eg.encode_row, 1 << 24), (eg.decode_row, 1 << 48)):
            for invalid in (-1, limit):
                with self.assertRaises(ValueError):
                    f(invalid)
        for invalid in (off - 1, off + size):
            with self.assertRaises(ValueError):
                eg.encode_row(invalid, off, size)
        for invalid in (0, (1 << 24) + 1):
            with self.assertRaises(ValueError):
                eg.decode_row(0, off, invalid)

    @unittest.skipUnless(find_spec("numpy") is not None, "optional NumPy experiment")
    def test_full_bit_distance_all_bands(self):
        from tools.infra import engram_v41 as ev

        for _, sizes, _ in ev.layouts():
            for start in (0, 8, 16):
                ps = sizes[start:start+8]
                # At zero, four inner decoders return one, four return zero.
                # Both words match four residues. Full bit distance breaks the tie.
                bad = [0x75] * 4 + [7, 0, 0, 0]
                hard = [eg.decode_row(w) for w in bad]
                self.assertEqual(hard, [1] * 4 + [0] * 4)
                self.assertTrue({0, 1} <= set(ev.candidates(ps, hard, errors=5)))
                self.assertEqual(eg.decode_band(ps, bad), 0)
                bad[4] ^= 8
                self.assertIsNone(eg.decode_band(ps, bad))
                for m in (0, 1, ev.LIMIT - 1):
                    encoded = eg.encode_band(ps, m)
                    # Five bad packets leave only three reliable heads.
                    masks = [0x75] * 3 + [0x35] * 2 + [0] * 3
                    damaged = [x ^ mask for x, mask in zip(encoded, masks)]
                    self.assertEqual(eg.decode_band(ps, damaged), m)
                    damaged[7] ^= 1 << 47
                    self.assertIsNone(eg.decode_band(ps, damaged))
                    self.assertIsNone(eg.decode_band(ps, [x ^ 15 for x in encoded]))
                with self.assertRaises(ValueError):
                    eg.decode_band(ps, [0] * 7)
                with self.assertRaises(ValueError):
                    eg.decode_band([ps[0]] * 8, [0] * 8)

    @unittest.skipUnless(find_spec("numpy") is not None, "optional NumPy experiment")
    def test_golay_then_residue_decoder(self):
        layers = eg.v41_report()
        self.assertEqual([r["layer"] for r in layers], [1, 14])
        for row in layers:
            self.assertEqual(row["inner_head_counts"], {"erased": 6, "wrong": 12, "repaired": 30})
            self.assertEqual(row["decoded"], [99091, 31, 0, 501, 893])
            self.assertEqual(row["distance_replay"]["decoded"], row["decoded"])
            self.assertTrue(row["distance_replay"]["rejects_24"])

    @unittest.skipUnless(find_spec("numpy") is not None, "optional NumPy experiment")
    def test_protected_history(self):
        tokens = [99091, 31, 0, 501, 893]
        for layer in (1, 14):
            bands = eg.protect_history(layer, tokens)
            masks = [0x75] * 4 + [7, 0, 0, 0]
            noisy = [[v ^ e for v, e in zip(b, masks)] for b in bands]
            self.assertEqual(eg.recover_history(layer, noisy), tokens)
            noisy[-1][-1] ^= 1
            self.assertIsNone(eg.recover_history(layer, noisy))
            other = eg.protect_history(layer, [77, 13, 80, 6, 2])
            self.assertIsNone(eg.recover_history(layer, bands[:3] + other[3:]))
        with self.assertRaises(ValueError):
            eg.protect_history(2, tokens)
        with self.assertRaises(ValueError):
            eg.protect_history(1, tokens[:-1])

    @unittest.skipUnless(find_spec("numpy") is not None, "optional NumPy experiment")
    def test_six_lean_midpoints(self):
        from pathlib import Path
        import re
        from tools.infra import engram_v41 as ev

        path = Path(__file__).resolve().parents[2] / "lean/InfoGeometry/LLM/EngramGolayRadius.lean"
        pairs = re.findall(r"\((\d{15,}), (\d{15,})\)", path.read_text())
        self.assertEqual(len(pairs), 6)
        for i, (layer, sizes, _) in enumerate(reversed(list(ev.layouts()))):
            for b in range(3):
                x, y = map(int, pairs[i*3+b])
                moduli = sizes[b*8:b*8+8]
                left, right = eg.encode_band(moduli, x), eg.encode_band(moduli, y)
                cut = 3 if (layer, b) == (1, 2) else 4
                mid = list(left[:cut] + right[cut:])
                for end in (left, right):
                    self.assertEqual(sum((a ^ c).bit_count() for a, c in zip(mid, end)), 24)
                self.assertIsNone(eg.decode_band(moduli, mid))
                # One further bit from the left puts the received band in the right ball.
                j = next(j for j in range(cut) if left[j] != right[j])
                diff = left[j] ^ right[j]
                mid[j] ^= diff & -diff
                self.assertEqual(eg.decode_band(moduli, mid), y)
