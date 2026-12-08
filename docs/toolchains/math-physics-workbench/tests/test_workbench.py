"""Tests for snapshot provenance, ownership boundaries, and failure behavior."""
import json
import subprocess
import sys
import tempfile
import unittest
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
import workbench as w


class WorkbenchTests(unittest.TestCase):
    def setUp(self):
        self.tmp = tempfile.TemporaryDirectory()
        self.root = Path(self.tmp.name)
        self.repo = self.root / "repo"
        self.repo.mkdir()
        self.run_git("init", "-q")
        self.write("lean-toolchain", "leanprover/lean4:v4.34.1\n")
        self.write("lake-manifest.json", json.dumps({"packages": [
            {"name": "mathlib", "rev": "a" * 40}]}))
        self.write("lakefile.toml", 'name = "Fixture"\n')
        self.write("lean/Test/A.lean", "import Test.B\nimport Mathlib.Algebra.Ring.Idempotent\n")
        self.write("lean/Test/B.lean", "import Mathlib.Algebra.Module.Defs\n")
        self.write("src/Test/A.lean", "import Test.C\n")
        self.write("src/Test/B.lean", "import Mathlib.Algebra.Module.Defs\n")
        self.write("tools/infra/run_locked_lake_build.py", "# fixture only\n")
        self.run_git("add", ".")
        self.run_git("-c", "user.name=Fixture", "-c", "user.email=fixture@example.invalid",
                     "commit", "-qm", "fixture")

    def tearDown(self):
        self.tmp.cleanup()

    def run_git(self, *args):
        return subprocess.run(["git", "-C", str(self.repo), *args], check=True,
                              capture_output=True, text=True).stdout.strip()

    def write(self, name, content):
        p = self.repo / name
        p.parent.mkdir(parents=True, exist_ok=True)
        p.write_text(content)

    def test_imports_ignore_nested_comments_and_after_header(self):
        text = '/- import False /- import Nested -/ -/\nmodule\npublic meta import Real.One\n'
        text += '-- import Bad\nimport Real.Two /- trailing -/\ndef s := "import Later"\nimport NotHeader\n'
        self.assertEqual(w.imports(text), ["Real.One", "Real.Two"])

    def test_selected_revision_ignores_dirty_source(self):
        before = w.packet(w.Snapshot(self.repo), "Test.A", "lean", 10)
        self.write("lean/Test/A.lean", "import Incorrect.Dirty\n")
        after = w.packet(w.Snapshot(self.repo), "Test.A", "lean", 10)
        self.assertEqual(before["packet_sha256"], after["packet_sha256"])
        self.assertTrue(w.doctor(w.Snapshot(self.repo))["dirty_tracked_state"])
        self.assertFalse(after["evidence"]["compiler_checked"])

    def test_root_ambiguity_is_reported_not_collapsed(self):
        inv = w.inventory(w.Snapshot(self.repo), ["lean", "src"])
        row = inv["root_comparisons"][0]
        self.assertEqual(row["matching_module_paths"], 2)
        self.assertEqual(row["same_blob"], 1)
        self.assertEqual(row["different_blob"], 1)
        self.assertEqual(row["different_examples"], ["Test.A"])

    def test_packet_follows_only_selected_owner_root(self):
        packet = w.packet(w.Snapshot(self.repo), "Test.A", "lean", 10)
        self.assertEqual([x["module"] for x in packet["modules"]], ["Test.A", "Test.B"])
        self.assertNotIn("Test.C", packet["boundary_imports"])
        self.assertEqual(len(packet["boundary_imports"]), 2)
        self.assertTrue(all(x["authority"] == "source_header" for x in packet["edges"]))

    def test_truncation_is_an_error_not_an_incomplete_success(self):
        with self.assertRaises(w.WorkbenchError):
            w.packet(w.Snapshot(self.repo), "Test.A", "lean", 1)

    def test_pin_mismatch_is_explicit(self):
        check = w.check_pins(w.Snapshot(self.repo), {"baseline": {
            "lean_toolchain": "leanprover/lean4:v4.36.0", "mathlib_rev": "b" * 40}})
        self.assertFalse(check["compatible_baseline_pins"])
        self.assertFalse(check["combined_imports_compiled"])

    def test_native_build_plan_uses_one_lock_owner_and_source_lane(self):
        plan = w.verify_plan(w.Snapshot(self.repo), "Test.A", "src")
        self.assertEqual(plan["owner_build_argv"], ["python3",
            "tools/infra/run_locked_lake_build.py", "--wait-for-build-lock",
            "--source-lane", "Test.A"])
        self.assertFalse(plan["executed"])

    def test_invalid_root_is_rejected(self):
        for root in ("../outside", "/absolute", "a/../../b"):
            with self.assertRaises(w.WorkbenchError):
                w.module_index(w.Snapshot(self.repo), root)

    def test_raw_strings_in_body_do_not_affect_header(self):
        text = 'import Real.One\ndef text := r#"" /- this is raw text"#\n'
        self.assertEqual(w.imports(text), ["Real.One"])

    def test_symlinks_are_not_source_modules(self):
        (self.repo / "lean/Test/Link.lean").symlink_to("A.lean")
        self.run_git("add", ".")
        self.run_git("-c", "user.name=Fixture", "-c", "user.email=fixture@example.invalid",
                     "commit", "-qm", "link")
        snap = w.Snapshot(self.repo)
        self.assertNotIn("Test.Link", w.module_index(snap, "lean"))
        self.assertIn("lean/Test/Link.lean", w.inventory(snap, ["lean"])["nonregular_lean_paths"])
        with self.assertRaises(w.WorkbenchError):
            w.packet(snap, "Test.Link", "lean", 10)

    def test_module_path_collisions_are_rejected(self):
        self.write("lean/Test.A.lean", "import Mathlib\n")
        self.run_git("add", ".")
        self.run_git("-c", "user.name=Fixture", "-c", "user.email=fixture@example.invalid",
                     "commit", "-qm", "collision")
        with self.assertRaises(w.WorkbenchError):
            w.module_index(w.Snapshot(self.repo), "lean")

    def test_output_will_not_overwrite_evidence(self):
        target = self.root / "evidence.json"
        target.write_text("existing\n")
        with self.assertRaises(FileExistsError):
            w.emit({"new": True}, str(target))
        self.assertEqual(target.read_text(), "existing\n")

    def test_missing_tracked_metadata_blob_is_not_silently_omitted(self):
        snap = w.Snapshot(self.repo)
        snap.entries["lean-toolchain"]["oid"] = "f" * 40
        with self.assertRaises(w.WorkbenchError):
            snap.read("lean-toolchain", optional=True)


if __name__ == "__main__":
    unittest.main()
