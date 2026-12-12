from pathlib import Path
import unittest


ROOT = Path(__file__).resolve().parents[1]
GAUSSIAN_OWNER = ROOT / "lean" / "InfoGeometry" / "Physics" / "RelativisticFMDGaussianCovariance.lean"
SPINOR_OWNER = ROOT / "lean" / "InfoGeometry" / "Physics" / "RelativisticDiracFMDLorentzBridge.lean"


class RelativisticGaussianSpinorPacketTests(unittest.TestCase):
    def test_scalar_envelope_owner_exposes_joint_lorentz_covariance(self):
        self.assertTrue(GAUSSIAN_OWNER.exists(), "missing covariant Gaussian envelope owner")
        text = GAUSSIAN_OWNER.read_text(encoding="utf-8")
        self.assertIn("def covariantGaussian", text)
        self.assertIn("theorem covariantGaussian_sl2c", text)
        self.assertIn("normal center x", text)

    def test_spinor_owner_transports_envelope_and_spinor_together(self):
        self.assertTrue(SPINOR_OWNER.exists(), "missing Gaussian-Dirac Lorentz owner")
        text = SPINOR_OWNER.read_text(encoding="utf-8")
        self.assertIn("import InfoGeometry.Physics.RelativisticFMDGaussianCovariance", text)
        self.assertIn("import InfoGeometry.Clifford.DaviauBertrandSpinorLorentzLift", text)
        self.assertIn("def hypersurfaceGaussianSpinorField", text)
        self.assertIn("theorem hypersurfaceGaussianSpinorField_sl2c", text)
        self.assertIn("lorentzDilationMat8 g.1 *ᵥ u", text)
        self.assertIn("IsFutureUnitTimelike (lorentzEvent", text)
        self.assertIn("does not assert that a spatial Gaussian remains Gaussian", text)

    def test_constructed_dirac_momentum_has_positive_mass_shell_readback(self):
        text = SPINOR_OWNER.read_text(encoding="utf-8")
        self.assertIn("theorem positiveMassShellMomentum_isPositiveMassShell", text)
        self.assertIn("PositiveMassShell", text)
        self.assertIn("positiveMassShellMomentum p m c 3", text)


if __name__ == "__main__":
    unittest.main()
