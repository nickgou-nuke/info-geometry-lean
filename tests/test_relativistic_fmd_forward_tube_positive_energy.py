from pathlib import Path
import unittest


ROOT = Path(__file__).resolve().parents[1]
OWNER = (
    ROOT
    / "lean"
    / "InfoGeometry"
    / "Physics"
    / "Candidates"
    / "RelativisticFMDForwardTube.lean"
)


class RelativisticFMDForwardTubePositiveEnergyTests(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.text = OWNER.read_text(encoding="utf-8")

    def test_x_boost_preserves_the_future_mass_shell(self):
        self.assertIn("theorem boostX_preserves_positiveMassShell", self.text)
        self.assertIn("PositiveMassShell (boostX φ p) mass", self.text)
        self.assertIn("Real.cosh_add_sinh", self.text)
        self.assertIn("Real.cosh_sub_sinh", self.text)
        self.assertIn("boostX_preserves_massShell φ p mass hp", self.text)

    def test_x_boost_preserves_the_strict_future_timelike_cone(self):
        self.assertIn("theorem boostX_preserves_futureTimelike", self.text)
        self.assertIn("0 < minkowskiSq y", self.text)
        self.assertIn("boostX_preserves_positiveMassShell φ y mass", self.text)


if __name__ == "__main__":
    unittest.main()
