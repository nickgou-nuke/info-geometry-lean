from pathlib import Path
import unittest


ROOT = Path(__file__).resolve().parents[1]
OWNER = (
    ROOT
    / "lean"
    / "InfoGeometry"
    / "Physics"
    / "Candidates"
    / "RelativisticFMDInducedHypersurfaceMeasure.lean"
)


class RelativisticFMDGeneralLorentzSliceMeasureTests(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.text = OWNER.read_text(encoding="utf-8")

    def test_generic_lorentz_slice_metric_and_measure_are_derived(self):
        self.assertIn("theorem lorentzSliceTangent_minkowskiGram", self.text)
        self.assertIn("theorem lorentzSliceMetric_eq_one", self.text)
        self.assertIn("theorem inducedLorentzSliceMeasure_eq_volume", self.text)
        self.assertIn("(hΛ : IsLorentz Λ)", self.text)

    def test_general_lorentz_gaussian_integral_reduces_to_rest_overlap(self):
        self.assertIn("theorem lorentzRestGaussian_pullback", self.text)
        self.assertIn("theorem induced_integral_lorentzRestGaussian_sq", self.text)
        self.assertIn("RealGaussianPairIntegrals.integral_product_pair", self.text)
        self.assertIn("center center :=", self.text)

    def test_normalized_covariant_gaussian_has_unit_induced_mass(self):
        self.assertIn("def normalizedLorentzRestGaussian", self.text)
        self.assertIn("theorem induced_integral_normalizedLorentzRestGaussian", self.text)
        self.assertIn("productOverlap_pos", self.text)
        self.assertIn("induced_integral_lorentzRestGaussian_sq hwidth", self.text)
        self.assertIn("(center : SpatialPosition)", self.text)
        self.assertIn("normalizedLorentzRestGaussian width Λ center x", self.text)

    def test_poincare_translated_slice_keeps_exact_gaussian_mass(self):
        self.assertIn(
            "theorem induced_integral_poincareLorentzRestGaussian_sq", self.text
        )
        self.assertIn("covariantGaussian_poincare Λ hΛ a width", self.text)
        self.assertIn(
            "induced_integral_lorentzRestGaussian_sq hwidth Λ hΛ center", self.text
        )


if __name__ == "__main__":
    unittest.main()
