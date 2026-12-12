from pathlib import Path
import unittest


ROOT = Path(__file__).resolve().parents[1]
OWNER = (
    ROOT
    / "lean"
    / "InfoGeometry"
    / "Physics"
    / "Candidates"
    / "RelativisticFMDBicomplexKrein.lean"
)


class RelativisticFMDBicomplexBlockTransposeTests(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.text = OWNER.read_text(encoding="utf-8")

    def test_nested_block_transpose_facts_match_the_carrier(self):
        self.assertIn("theorem Jspin4_transpose : Jspin4ᵀ = Jspin4", self.text)
        self.assertIn("theorem Jspin8_transpose : Jspin8ᵀ = Jspin8", self.text)
        self.assertIn(
            "theorem twistInvolution_transpose : twistInvolutionᵀ = -twistInvolution",
            self.text,
        )

    def test_projector_transpose_swaps_complementary_projectors(self):
        self.assertIn(
            "theorem rightProjector_transpose : rightProjectorᵀ = leftProjector",
            self.text,
        )
        self.assertIn(
            "theorem leftProjector_transpose : leftProjectorᵀ = rightProjector",
            self.text,
        )
        self.assertNotIn("projectors are self-adjoint for the standard real matrix", self.text)

    def test_right_eigenspace_is_exactly_the_graph_sector(self):
        self.assertIn(
            "theorem twistInvolution_rightEigenspace_iff_graph",
            self.text,
        )

    def test_left_eigenspace_is_exactly_the_graph_sector(self):
        self.assertIn(
            "theorem twistInvolution_leftEigenspace_iff_graph",
            self.text,
        )


if __name__ == "__main__":
    unittest.main()
