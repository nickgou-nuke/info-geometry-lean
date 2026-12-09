"""Boundary tests for admitting InfoTree observations; no Lean execution."""

from __future__ import annotations

import hashlib
import json
from pathlib import Path
import tempfile
import unittest
from unittest.mock import patch

from tools.infra.lean_trace_admission import RAW_SCHEMA, audit_trace
from tools.infra.pantograph_environment import manifest_fingerprint
from tools.infra.validate_raw_infotree_export import REQUIRED_FILES
from tools.repository_evolution.infotree_dna import capture_bundle_fingerprint, capture_file_digests


def sha(path: Path) -> str:
    return hashlib.sha256(path.read_bytes()).hexdigest()


class TraceAdmissionTests(unittest.TestCase):
    def setUp(self) -> None:
        self.temporary = tempfile.TemporaryDirectory()
        self.addCleanup(self.temporary.cleanup)
        self.root = Path(self.temporary.name) / "repo"
        self.capture = Path(self.temporary.name) / "capture"
        self.capture.mkdir()
        self.source = self.root / "lean/Sample.lean"
        self.source.parent.mkdir(parents=True)
        self.source.write_text("theorem sample : True := True.intro\n", encoding="utf-8")
        self.exporter = self.root / "lean/DAG/RawInfoTreeExport.lean"
        self.exporter.parent.mkdir()
        self.exporter.write_text("-- synthetic exporter identity for a data fixture\n", encoding="utf-8")
        for name, content in (
            ("lean-toolchain", "leanprover/lean4:v4.34.1\n"),
            ("lakefile.lean", "-- synthetic Lake identity\n"),
            ("lake-manifest.json", "{}\n"),
        ):
            (self.root / name).write_text(content, encoding="utf-8")
        for name in REQUIRED_FILES:
            if name.endswith(".jsonl"):
                (self.capture / name).write_text("", encoding="utf-8")
        self.write_rows("roots", [{"rootKey": "r0", "file": "lean/Sample.lean", "module": "Sample"}])
        self.write_rows("nodes", [{
            "nodeKey": "n0", "rootKey": "r0", "kind": "context",
            "parentKey?": None, "payloadKey?": None,
            "isLogical": False, "depth": 0, "branchingFactor": 0,
        }])
        context = {
            "schema": "info_geometry.lean_source_context.v1",
            "sourcePath": "lean/Sample.lean", "sourceSha256": sha(self.source),
            "toolchainSha256": sha(self.root / "lean-toolchain"),
            "lakefileSha256": sha(self.root / "lakefile.lean"),
            "lakeManifestSha256": sha(self.root / "lake-manifest.json"),
            "leanVersion": "synthetic fixture Lean", "lakeVersion": "synthetic fixture Lake",
            "sourceLeanOleans": [{
                "path": "project:.lake/build/lib/lean/Dependency.olean", "sha256": "0" * 64,
            }],
        }
        context["fingerprint"] = manifest_fingerprint(context)
        self.metadata = {
            "schema": "info_geometry.raw_infotree_export.v1",
            "stage": "stage_4_deep_semantic_audit",
            "file": "lean/Sample.lean", "module": "Sample",
            "root_count": 1, "node_count": 1, "edge_count": 0,
            "message_count": 0, "leakage_count": 0,
            "fully_lossless": False, "loss_audited": True,
            "sourceProvenance": {
                "sourcePath": context["sourcePath"], "sourceSha256": context["sourceSha256"],
                "leanContextFingerprint": context["fingerprint"], "leanContext": context,
                "exporterSourceSha256": sha(self.exporter),
            },
        }
        self.seal()

    def write_rows(self, family: str, rows: list[dict]) -> None:
        path = self.capture / f"raw_infotree_{family}.jsonl"
        path.write_text("".join(json.dumps({"schema": RAW_SCHEMA, **row}) + "\n" for row in rows), encoding="utf-8")

    def save_metadata(self) -> None:
        (self.capture / "metadata.json").write_text(json.dumps(self.metadata) + "\n", encoding="utf-8")

    def seal(self) -> None:
        self.metadata["sourceProvenance"]["rawCaptureSha256"] = capture_bundle_fingerprint(
            capture_file_digests(self.capture)
        )
        self.save_metadata()

    def audit(self) -> dict:
        # Any accidental compiler/dependency subprocess call fails the test.
        with patch("subprocess.run", side_effect=AssertionError("admission must not run subprocesses")):
            return audit_trace(self.capture, self.root)

    def test_elaboration_failure_is_negative_memory_even_with_valid_topology(self) -> None:
        self.write_rows("messages", [{
            "messageKey": "m0", "nodeKey?": None, "severity": "error",
            "text": "unsolved goals", "file": "lean/Sample.lean", "module": "Sample",
        }])
        self.metadata["message_count"] = 1
        self.seal()
        report = self.audit()
        self.assertTrue(report["topology"]["ok"])
        self.assertEqual(report["elaboration"]["error_message_count"], 1)
        self.assertEqual(report["status"], "admitted_negative_memory")
        self.assertTrue(report["eligibility"]["negative_memory"])
        self.assertFalse(report["eligibility"]["no_recorded_errors_memory"])
        self.assertFalse(report["eligibility"]["successful_proof"])
        self.assertEqual(report["proof_authority"], "none")

    def test_loss_audited_projection_is_never_replay_authority(self) -> None:
        report = self.audit()
        self.assertEqual(report["status"], "admitted_navigation")
        self.assertEqual(report["losses"]["status"], "loss_audited_projection")
        self.assertFalse(report["eligibility"]["replay"])
        self.assertFalse(report["losses"]["losslessness_verified"])
        self.assertEqual(report["source_provenance"]["live_imports_status"], "unchecked")
        self.assertEqual(report["source_provenance"]["current_source_status"], "matches_recorded_bytes")
        self.assertEqual(set(report["integrity"]["files_sha256"]), set(REQUIRED_FILES))

    def test_topology_failure_is_distinct_from_elaboration_messages(self) -> None:
        self.write_rows("edges", [{
            "edgeKey": "e0", "parentKey": "n0", "childKey": "missing", "siblingIndex": 0,
        }])
        self.metadata["edge_count"] = 1
        self.seal()
        report = self.audit()
        self.assertEqual(report["status"], "rejected")
        self.assertFalse(report["topology"]["ok"])
        self.assertEqual(report["elaboration"]["status"], "no_recorded_errors")
        self.assertFalse(report["eligibility"]["no_recorded_errors_memory"])

    def test_malformed_and_nonobject_rows_are_rejected_instead_of_skipped(self) -> None:
        for bad in ('{"nodeKey":', "[]\n", '{"nodeKey":"a","nodeKey":"b"}\n', '{"x":NaN}\n'):
            with self.subTest(bad=bad):
                (self.capture / "raw_infotree_nodes.jsonl").write_text(bad, encoding="utf-8")
                report = self.audit()
                self.assertEqual(report["status"], "rejected")
                self.assertEqual(report["input_format"]["status"], "failed")
                self.assertFalse(report["admitted"])

    def test_truncated_capture_with_missing_file_is_rejected(self) -> None:
        (self.capture / "raw_infotree_payloads.jsonl").unlink()
        report = self.audit()
        self.assertEqual(report["status"], "rejected")
        self.assertTrue(any("missing required file" in error for error in report["errors"]))

    def test_source_drift_rejects_an_otherwise_well_formed_capture(self) -> None:
        self.source.write_text("theorem different : True := True.intro\n", encoding="utf-8")
        report = self.audit()
        self.assertTrue(report["topology"]["ok"])
        self.assertEqual(report["status"], "rejected")
        self.assertEqual(report["source_provenance"]["current_source_status"], "failed")
        self.assertTrue(any("hash no longer matches" in error for error in report["errors"]))

    def test_false_lossless_claim_with_recorded_leakage_is_rejected(self) -> None:
        self.write_rows("projection_leakage", [{"field": "Environment", "reason": "not serialized"}])
        self.metadata.update(fully_lossless=True, leakage_count=1)
        self.seal()
        report = self.audit()
        self.assertTrue(report["topology"]["ok"])
        self.assertEqual(report["status"], "rejected")
        self.assertEqual(report["losses"]["status"], "inconsistent_claim")
        self.assertFalse(report["eligibility"]["replay"])

    def test_zero_leakage_lossless_claim_alone_cannot_authorize_replay(self) -> None:
        self.metadata["fully_lossless"] = True
        self.save_metadata()
        report = self.audit()
        self.assertEqual(report["losses"]["status"], "claimed_lossless_unverified")
        self.assertFalse(report["losses"]["losslessness_verified"])
        self.assertFalse(report["eligibility"]["replay"])
        self.assertEqual(report["proof_authority"], "none")

    def test_row_digest_drift_is_not_hidden_by_valid_json(self) -> None:
        self.write_rows("messages", [{"messageKey": "m0", "severity": "information", "text": "changed"}])
        self.metadata["message_count"] = 1
        self.save_metadata()  # Deliberately retain the old capture receipt.
        report = self.audit()
        self.assertTrue(report["topology"]["ok"])
        self.assertEqual(report["status"], "rejected")
        self.assertTrue(any("rawCaptureSha256" in error for error in report["errors"]))

    def test_context_fingerprint_must_be_self_consistent(self) -> None:
        self.metadata["sourceProvenance"]["leanContext"]["leanVersion"] = "changed context"
        self.save_metadata()
        report = self.audit()
        self.assertEqual(report["status"], "rejected")
        self.assertEqual(report["source_provenance"]["context_fingerprint_status"], "failed")

    def test_absent_receipt_is_quarantined_not_successful(self) -> None:
        del self.metadata["sourceProvenance"]
        self.save_metadata()
        report = self.audit()
        self.assertTrue(report["topology"]["ok"])
        self.assertEqual(report["status"], "quarantined_unbound")
        self.assertFalse(report["admitted"])
        self.assertFalse(report["eligibility"]["no_recorded_errors_memory"])

    def test_malformed_provenance_and_message_types_return_reports(self) -> None:
        self.metadata["sourceProvenance"] = ["not a receipt"]
        self.save_metadata()
        report = self.audit()
        self.assertEqual(report["status"], "rejected")
        self.assertEqual(report["source_provenance"]["status"], "failed")
        self.write_rows("messages", [{"severity": ["error"], "text": "bad type"}])
        self.metadata["message_count"] = 1
        self.save_metadata()
        report = self.audit()
        self.assertEqual(report["status"], "rejected")
        self.assertEqual(report["elaboration"]["status"], "invalid_messages")

    def test_source_path_traversal_is_rejected(self) -> None:
        self.metadata["sourceProvenance"]["sourcePath"] = "../outside.lean"
        self.save_metadata()
        report = self.audit()
        self.assertEqual(report["status"], "rejected")
        self.assertTrue(any("inside the repository" in error for error in report["errors"]))

    def test_capture_child_symlink_is_rejected_before_hashing(self) -> None:
        external = Path(self.temporary.name) / "outside.json"
        external.write_text('{"private":"outside capture"}')
        path = self.capture / "metadata.json"
        path.unlink()
        path.symlink_to(external)
        with patch("tools.infra.lean_trace_admission.capture_file_digests") as hasher:
            report = self.audit()
            hasher.assert_not_called()
        self.assertEqual(report["status"], "rejected")

    def test_unsupported_schema_and_mismatched_module_are_rejected(self) -> None:
        for schema in (None, "other.raw.v1"):
            self.metadata["schema"] = schema
            self.save_metadata()
            self.assertEqual(self.audit()["status"], "rejected")
        self.metadata["schema"] = RAW_SCHEMA
        self.metadata["module"] = "Different"
        self.save_metadata()
        report = self.audit()
        self.assertEqual(report["status"], "rejected")
        self.assertTrue(any("root module disagrees" in e for e in report["errors"]))

    def test_nonobject_metadata_and_invalid_directory_type_are_rejected(self) -> None:
        (self.capture / "metadata.json").write_text("[]\n", encoding="utf-8")
        self.assertEqual(self.audit()["status"], "rejected")
        self.assertEqual(audit_trace(None)["status"], "rejected")  # type: ignore[arg-type]


if __name__ == "__main__":
    unittest.main()
