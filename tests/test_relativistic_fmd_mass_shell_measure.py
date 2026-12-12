import unittest
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
MEASURE_OWNER = ROOT / "lean" / "InfoGeometry" / "Physics" / "RelativisticFMDMassShellMeasure.lean"

class RelativisticFMDMassShellMeasureTests(unittest.TestCase):
    def test_measure_owner_exists(self):
        self.assertTrue(MEASURE_OWNER.exists(), f"missing measure owner at {MEASURE_OWNER}")
        text = MEASURE_OWNER.read_text(encoding="utf-8")
        self.assertIn("def massShellMeasure", text)
        self.assertIn("theorem energy_pos_of_massive", text)
        self.assertIn("theorem measurable_massShell_density", text)
        self.assertIn("theorem massShellMeasure_isLocallyFinite", text)
        self.assertIn("Measure.withDensity", text)

    def test_energy_formula_matches_hamiltonian(self):
        text = MEASURE_OWNER.read_text(encoding="utf-8")
        self.assertIn("import InfoGeometry.Physics.RealDiracHamiltonian", text)
        self.assertIn("1 / (2 * energy p m c)", text)

if __name__ == "__main__":
    unittest.main()
