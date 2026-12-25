from __future__ import annotations

import importlib.util
import tempfile
import unittest
from pathlib import Path

SCRIPT = Path(__file__).resolve().parents[1] / "tools" / "quality" / "grothendieck_taxonomy.py"
SPEC = importlib.util.spec_from_file_location("grothendieck_taxonomy", SCRIPT)
assert SPEC is not None and SPEC.loader is not None
TAXONOMY = importlib.util.module_from_spec(SPEC)
SPEC.loader.exec_module(TAXONOMY)


class GrothendieckTaxonomyTests(unittest.TestCase):
    def test_ignores_comments_and_strings(self) -> None:
        source = '''
/- GrothendieckRel
   /- nested K0 -/
-/
-- GrothendieckTopology
#check "GrothendieckGroup"
def ordinary : Nat := 0
'''
        self.assertIsNone(TAXONOMY.classify_source("Example.lean", source))

    def test_recognizes_additive_completion_instance_with_evidence(self) -> None:
        source = '''
def Grothendieck (M : Type) := Quotient (grothendieckSetoid M)
instance
    : AddCommGroup (Grothendieck M) where
  add := fun _ _ => 0
'''
        row = TAXONOMY.classify_source("Grothendieck.lean", source)
        self.assertIsNotNone(row)
        categories = {entry["category"] for entry in row["categories"]}
        self.assertIn("additive_completion_owner", categories)
        headers = row["declarationHeaders"]
        self.assertTrue(any(header["kind"] == "instance" for header in headers))
        owner = next(c for c in row["categories"] if c["category"] == "additive_completion_owner")
        self.assertTrue(all("line" in evidence for evidence in owner["evidence"]))

    def test_distinguishes_k0_ring_and_categorical_surfaces(self) -> None:
        cases = {
            "ring": ("instance : CommRing (Grothendieck M) := by infer_instance", "ring_completion_owner"),
            "projectives": ("def ProjectiveModuleClass := Unit\\nnoncomputable def K0 := Unit", "projective_module_k0"),
            "category": ("def grothendieckCompletionFunctor := 1", "categorical_completion_packaging"),
            "grr": ("import StacksFrontier.AlgebraicGeometry.Perfect.GrothendieckGroup", "coherent_sheaf_k0_or_grr"),
        }
        for path, (source, expected) in cases.items():
            with self.subTest(path=path):
                row = TAXONOMY.classify_source(path, source)
                self.assertIn(expected, {entry["category"] for entry in row["categories"]})

    def test_keeps_topology_separate_from_group_completion(self) -> None:
        row = TAXONOMY.classify_source(
            "Site.lean", "def J : GrothendieckTopology C := by exact ⟨by trivial⟩\n"
        )
        categories = {entry["category"] for entry in row["categories"]}
        self.assertIn("grothendieck_topology", categories)
        self.assertNotIn("additive_completion_owner", categories)

    def test_scan_is_source_root_bounded_and_deterministic(self) -> None:
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            owner = root / "lean" / "InfoGeometry" / "Algebra" / "Owner.lean"
            owner.parent.mkdir(parents=True)
            owner.write_text("def grothendieckMap := 1\n", encoding="utf-8")
            ignored = root / "external_refs" / "Example.lean"
            ignored.parent.mkdir(parents=True)
            ignored.write_text("def Grothendieck := 1\n", encoding="utf-8")
            first = TAXONOMY.scan_roots(root)
            second = TAXONOMY.scan_roots(root)
        self.assertEqual(first, second)
        self.assertEqual(first["fileCount"], 1)
        self.assertEqual(first["files"][0]["path"], "lean/InfoGeometry/Algebra/Owner.lean")
        self.assertEqual(first["sourceAuthority"], "checked_out_Lean_source_only")


if __name__ == "__main__":
    unittest.main()
