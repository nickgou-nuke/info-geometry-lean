from pathlib import Path
import re
import unittest


ROOT = Path(__file__).resolve().parents[1]
OWNER = ROOT / "lean" / "InfoGeometry" / "Twistor" / "PerjesIncidencePairing.lean"
SOURCE_OWNER = ROOT / "src" / "InfoGeometry" / "Twistor" / "PerjesIncidencePairing.lean"


class PenroseForwardTubeIncidenceTests(unittest.TestCase):
    def test_self_pairing_reads_the_imaginary_hermitian_direction(self):
        text = OWNER.read_text(encoding="utf-8")
        declaration = re.search(
            r"(?ms)^theorem incidenceLinearMap_imaginary_shift_pairing\b"
            r"(.*?)(?=^theorem |^end )",
            text,
        )
        if declaration is None:
            self.fail("missing native same-point Penrose pairing theorem for X ± iY")
        body = declaration.group(0)
        statement, separator, proof = body.partition(":=")
        self.assertTrue(separator, "the declaration must contain a proof term")
        self.assertRegex(
            statement,
            r"incidenceLinearMap \(X \+ Complex\.I • Y\)[\s\S]*?=\s*-2 \*",
        )
        self.assertRegex(
            statement,
            r"incidenceLinearMap \(X - Complex\.I • Y\)[\s\S]*?=\s*2 \*",
        )
        for anchor in (
            "paperIncidence_imaginary_shift_pairing",
            "wittPair_incidenceSign",
            "hX",
            "hY",
        ):
            self.assertIn(anchor, statement + proof)

    def test_positive_definite_tube_gives_strictly_positive_paper_pairing(self):
        text = OWNER.read_text(encoding="utf-8")
        declaration = re.search(
            r"(?ms)^theorem paperIncidence_tube_pairing_positive_of_posDef\b"
            r"(.*?)(?=^theorem |^end )",
            text,
        )
        if declaration is None:
            self.fail("missing native positive-definite forward-tube pairing theorem")
        body = declaration.group(0)
        statement, separator, proof = body.partition(":=")
        self.assertTrue(separator, "the declaration must contain a proof term")
        self.assertIn("Y.PosDef", statement)
        self.assertIn("pi ≠ 0", statement)
        self.assertIn("paperIncidence (X + Complex.I • Y)", statement)
        self.assertIn("paperIncidence (X - Complex.I • Y)", statement)
        self.assertIn("paperIncidence_imaginary_shift_pairing", proof)
        self.assertIn("dotProduct_mulVec_pos", proof)

    def test_pairing_results_are_mirrored_in_source_owner(self):
        text = SOURCE_OWNER.read_text(encoding="utf-8")
        for theorem in (
            "paperIncidence_imaginary_shift_pairing",
            "incidenceLinearMap_imaginary_shift_pairing",
            "paperIncidence_tube_pairing_positive_of_posDef",
        ):
            with self.subTest(theorem=theorem):
                self.assertRegex(text, rf"(?m)^theorem {theorem}\b")


if __name__ == "__main__":
    unittest.main()
