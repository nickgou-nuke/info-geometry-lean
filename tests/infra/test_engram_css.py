"""Regression tests for the ideal 22-sign CSS decoder."""

import unittest

from tools.infra import engram_css as css
from tools.infra import engram_systematic as code


class GolayCSSTests(unittest.TestCase):
    def test_check_basis(self):
        for i, row in enumerate(css.CHECKS):
            self.assertEqual(row >> 12, 1 << i)
            self.assertEqual(row.bit_count() % 2, 0)
            self.assertEqual(code.syndrome23(row), 0)
            self.assertEqual(css.signs(row, row), (1,) * 22)
        self.assertEqual(css.signs(css.ROW, css.ROW), (1,) * 22)

    def test_physical_eigenvalues_and_inverse(self):
        state = css.css(3, -4)
        x, z = 3, 6
        branch = css.act(x, z, state)
        signs = css.signs(x, z)
        for i, h in enumerate(css.CHECKS):
            for p, sign in [((0, h), signs[i]), ((h, 0), signs[i + 11])]:
                self.assertEqual(css.act(*p, branch), {w: sign*a for w, a in branch.items()})
        self.assertEqual(css.act(x, z, branch), {w: -a for w, a in state.items()})
        self.assertEqual(css.recover(signs, branch), state)

    def test_all_short_labels(self):
        data = css.report()
        self.assertEqual(data["correct_by_site_count"], [1, 69, 2277, 47817])
        self.assertEqual(data["total_correct"], 50164)
        self.assertEqual(data["example"]["restored_amplitudes"], [3, -4])

    def test_outside_radius_and_invalid_input(self):
        self.assertIsNone(css.recover(css.signs(3, 12), {}))
        self.assertEqual(css.decode(css.signs(7, 7)), (7, 7))
        self.assertEqual(css.decode(css.signs(0x35, 0)), (css.ROW ^ 0x35, 0))
        for values in [(1,) * 21, (1,) * 21 + (0,)]:
            with self.assertRaises(ValueError):
                css.decode(values)
        with self.assertRaises(ValueError):
            css.signs(0, 1 << 23)


if __name__ == "__main__":
    unittest.main()
