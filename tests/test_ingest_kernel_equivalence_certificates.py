#!/usr/bin/env python3
"""Unit tests for fail-closed kernel equivalence certificate edge normalization."""

from __future__ import annotations

import hashlib
import json
from pathlib import Path
import sys
import tempfile
import unittest

REPO_ROOT = Path(__file__).resolve().parents[1]
if str(REPO_ROOT) not in sys.path:
    sys.path.insert(0, str(REPO_ROOT))
if str(REPO_ROOT / "src") not in sys.path:
    sys.path.insert(0, str(REPO_ROOT / "src"))

from tools.infra.ingest_kernel_equivalence_certificates import (
    DEFAULT_OUTPUT,
    materialize_edges,
    normalize_certificate_edge,
)


_TIER_BY_MODE = {
    "type": "lean_kernel_type_defeq",
    "value": "lean_kernel_value_defeq",
    "type-and-value": "lean_kernel_type_and_value_defeq",
}


def _certificate_row(
    source_decl: str,
    target_decl: str,
    *,
    mode: str,
    kernel_type_defeq: bool,
    kernel_value_defeq: bool,
    lean_verified: bool,
    safe_for_auto_rewrite: bool,
    source_found: bool = True,
    target_found: bool = True,
    source_has_value: bool = True,
    target_has_value: bool = True,
    verification_tier: str | None = None,
    proof_authority: str = "Lean.Meta.isDefEq",
    checker: str = "Lean.Meta.isDefEq",
    certificate_kind: str = "lean_kernel_equivalence",
    certificate_hash: str | None = None,
    error: str = "",
) -> dict:
    if verification_tier is None:
        verification_tier = _TIER_BY_MODE.get(mode, "lean_kernel_invalid_mode")
    if certificate_hash is None:
        payload = (
            f"lean-kernel-equivalence|{source_decl}|{target_decl}|{mode}|"
            f"{str(kernel_type_defeq).lower()}|{str(kernel_value_defeq).lower()}|"
            f"{str(lean_verified).lower()}"
        )
        certificate_hash = "lean-kernel-hash:" + hashlib.sha256(payload.encode("utf-8")).hexdigest()
    return {
        "sourceDecl": source_decl,
        "targetDecl": target_decl,
        "sourceKey": f"k_{source_decl}",
        "targetKey": f"k_{target_decl}",
        "mode": mode,
        "sourceFound": source_found,
        "targetFound": target_found,
        "sourceKind": "theorem" if source_found else "missing",
        "targetKind": "theorem" if target_found else "missing",
        "sameKind": source_found and target_found,
        "kernelTypeDefEq": kernel_type_defeq,
        "kernelValueDefEq": kernel_value_defeq,
        "sourceHasValue": source_has_value,
        "targetHasValue": target_has_value,
        "leanVerified": lean_verified,
        "safeForAutoRewrite": safe_for_auto_rewrite,
        "certificateKind": certificate_kind,
        "verificationTier": verification_tier,
        "proofAuthority": proof_authority,
        "checker": checker,
        "certificateHash": certificate_hash,
        "error": error,
    }


def write_jsonl(path: Path, rows: list[dict]) -> None:
    path.write_text(
        "".join(json.dumps(row, sort_keys=True) + "\n" for row in rows),
        encoding="utf-8",
    )


class IngestKernelEquivalenceCertificatesTests(unittest.TestCase):
    def test_kernel_certificate_edge_classifies_type_only_as_not_rewrite_safe(self) -> None:
        edge = normalize_certificate_edge(
            _certificate_row(
                "A.left",
                "A.right",
                mode="type",
                kernel_type_defeq=True,
                kernel_value_defeq=False,
                lean_verified=True,
                safe_for_auto_rewrite=False,
            )
        )

        self.assertEqual(edge["kind"], "kernel_equivalence_certificate")
        self.assertEqual(edge["status"], "verified_not_rewrite_safe")
        self.assertIs(edge["leanVerified"], True)
        self.assertIs(edge["kernelTypeDefEq"], True)
        self.assertIs(edge["kernelValueDefEq"], False)
        self.assertIs(edge["safeForAutoRewrite"], False)
        self.assertEqual(edge["graphUse"], "verified-equivalence-only")
        self.assertEqual(
            edge["tags"],
            [
                "kernel_type_defeq",
                "lean_verified",
                "rewrite_not_authorized",
            ],
        )

    def test_kernel_certificate_edge_classifies_type_and_value_as_rewrite_safe(self) -> None:
        edge = normalize_certificate_edge(
            _certificate_row(
                "A.left",
                "A.right",
                mode="type-and-value",
                kernel_type_defeq=True,
                kernel_value_defeq=True,
                lean_verified=True,
                safe_for_auto_rewrite=True,
            )
        )

        self.assertEqual(edge["status"], "rewrite_safe")
        self.assertEqual(edge["graphUse"], "rewrite-safe-scc")
        self.assertIn("kernel_type_defeq", edge["tags"])
        self.assertIn("kernel_value_defeq", edge["tags"])
        self.assertIn("rewrite_safe", edge["tags"])

    def test_kernel_certificate_edge_classifies_rejected_pair(self) -> None:
        edge = normalize_certificate_edge(
            _certificate_row(
                "A.left",
                "A.right",
                mode="type-and-value",
                kernel_type_defeq=True,
                kernel_value_defeq=False,
                lean_verified=False,
                safe_for_auto_rewrite=False,
            )
        )

        self.assertEqual(edge["status"], "rejected")
        self.assertEqual(edge["graphUse"], "rejected-candidate")
        self.assertIn("kernel_rejected", edge["tags"])
        self.assertIn("rewrite_not_authorized", edge["tags"])

    def test_materialize_kernel_certificate_edges_from_jsonl(self) -> None:
        with tempfile.TemporaryDirectory() as tmpdir:
            certs = Path(tmpdir) / "certs.jsonl"
            write_jsonl(
                certs,
                [
                    _certificate_row(
                        "A.left",
                        "A.right",
                        mode="type",
                        kernel_type_defeq=True,
                        kernel_value_defeq=False,
                        lean_verified=True,
                        safe_for_auto_rewrite=False,
                    ),
                    _certificate_row(
                        "A.left",
                        "A.clone",
                        mode="type-and-value",
                        kernel_type_defeq=True,
                        kernel_value_defeq=True,
                        lean_verified=True,
                        safe_for_auto_rewrite=True,
                    ),
                ],
            )

            edges = materialize_edges(certs)

        self.assertEqual(len(edges), 2)
        self.assertEqual(edges[0]["sourceDecl"], "A.left")
        self.assertEqual(edges[0]["targetDecl"], "A.right")
        self.assertEqual(edges[0]["graphUse"], "verified-equivalence-only")
        self.assertEqual(edges[1]["targetDecl"], "A.clone")
        self.assertEqual(edges[1]["graphUse"], "rewrite-safe-scc")
        self.assertTrue(all(edge["_from"].startswith("ig_decl_topologies/") for edge in edges))
        self.assertTrue(all(edge["_to"].startswith("ig_decl_topologies/") for edge in edges))

    def test_fail_closed_on_missing_or_invalid_provenance_schema_and_hashes(self) -> None:
        valid = _certificate_row(
            "A.left",
            "A.right",
            mode="type-and-value",
            kernel_type_defeq=True,
            kernel_value_defeq=True,
            lean_verified=True,
            safe_for_auto_rewrite=True,
        )
        invalid_cases: list[tuple[str, dict]] = [
            ("missing_proofAuthority", {k: v for k, v in valid.items() if k != "proofAuthority"}),
            ("stale_proofAuthority", {**valid, "proofAuthority": "lean-kernel-isDefEq"}),
            ("missing_checker", {k: v for k, v in valid.items() if k != "checker"}),
            ("untrusted_checker", {**valid, "checker": "external-oracle"}),
            ("missing_certificateKind", {k: v for k, v in valid.items() if k != "certificateKind"}),
            ("invalid_certificateKind", {**valid, "certificateKind": "heuristic_equivalence"}),
            ("missing_mode", {k: v for k, v in valid.items() if k != "mode"}),
            ("invalid_mode", {**valid, "mode": "alpha-only"}),
            ("mismatched_tier", {**valid, "verificationTier": "lean_kernel_type_defeq"}),
            ("missing_hash", {k: v for k, v in valid.items() if k != "certificateHash"}),
            ("tampered_hash", {**valid, "certificateHash": "lean-kernel-hash:" + "f" * 64}),
            (
                "inconsistent_lean_verified",
                _certificate_row(
                    "A.left",
                    "A.right",
                    mode="type-and-value",
                    kernel_type_defeq=True,
                    kernel_value_defeq=False,
                    lean_verified=True,
                    safe_for_auto_rewrite=False,
                ),
            ),
            (
                "type_mode_cannot_be_rewrite_safe",
                _certificate_row(
                    "A.left",
                    "A.right",
                    mode="type",
                    kernel_type_defeq=True,
                    kernel_value_defeq=True,
                    lean_verified=True,
                    safe_for_auto_rewrite=True,
                ),
            ),
            (
                "missing_source_claimed_verified",
                _certificate_row(
                    "A.left",
                    "A.right",
                    mode="type",
                    kernel_type_defeq=True,
                    kernel_value_defeq=False,
                    lean_verified=True,
                    safe_for_auto_rewrite=False,
                    source_found=False,
                    source_has_value=False,
                ),
            ),
            ("non_bool_sourceFound", {**valid, "sourceFound": 1}),
            ("missing_safeForAutoRewrite", {k: v for k, v in valid.items() if k != "safeForAutoRewrite"}),
            (
                "whitespace_sourceDecl",
                _certificate_row(
                    "   ",
                    "A.right",
                    mode="type-and-value",
                    kernel_type_defeq=True,
                    kernel_value_defeq=True,
                    lean_verified=True,
                    safe_for_auto_rewrite=True,
                ),
            ),
            (
                "tab_newline_targetDecl",
                _certificate_row(
                    "A.left",
                    "\t\n ",
                    mode="type-and-value",
                    kernel_type_defeq=True,
                    kernel_value_defeq=True,
                    lean_verified=True,
                    safe_for_auto_rewrite=True,
                ),
            ),
            (
                "padded_sourceDecl",
                _certificate_row(
                    " A.foo ",
                    "A.right",
                    mode="type-and-value",
                    kernel_type_defeq=True,
                    kernel_value_defeq=True,
                    lean_verified=True,
                    safe_for_auto_rewrite=True,
                ),
            ),
            (
                "padded_targetDecl",
                _certificate_row(
                    "A.left",
                    " A.right ",
                    mode="type-and-value",
                    kernel_type_defeq=True,
                    kernel_value_defeq=True,
                    lean_verified=True,
                    safe_for_auto_rewrite=True,
                ),
            ),
        ]
        for label, bad_row in invalid_cases:
            with self.subTest(case=label):
                with self.assertRaises(ValueError):
                    normalize_certificate_edge(bad_row)

    def test_default_kernel_edge_output_matches_wire_topology_ingest_dir(self) -> None:
        self.assertEqual(
            DEFAULT_OUTPUT,
            Path("artifacts/expr-graph/wire-topology/ig_kernel_equivalence_edges.jsonl"),
        )


if __name__ == "__main__":
    unittest.main()
