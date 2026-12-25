#!/usr/bin/env python3
"""Adversarial falsification tests for streaming E-Graph dedup, staged tactic gate, and build concurrency/memory caps."""

from __future__ import annotations

import hashlib
import io
import json
import os
from pathlib import Path
import sys
import tempfile
import unittest
from unittest.mock import patch

REPO_ROOT = Path(__file__).resolve().parents[1]
if str(REPO_ROOT) not in sys.path:
    sys.path.insert(0, str(REPO_ROOT))
if str(REPO_ROOT / "src") not in sys.path:
    sys.path.insert(0, str(REPO_ROOT / "src"))

from tools.dag import egraph_dedup
from tools.infra import build as infra_build
from tools.infra import ingest_kernel_equivalence_certificates as ingest_certs
from tools.quality import proof_proxy_staged_gate as staged_gate


_TIER_BY_MODE = {
    "type": "lean_kernel_type_defeq",
    "value": "lean_kernel_value_defeq",
    "type-and-value": "lean_kernel_type_and_value_defeq",
}


def _cert_row_dict(
    src: str,
    dst: str,
    *,
    mode: str = "type-and-value",
    source_found: bool = True,
    target_found: bool = True,
    type_defeq: bool = True,
    value_defeq: bool = True,
    source_has_value: bool = True,
    target_has_value: bool = True,
    verified: bool | None = None,
    safe_for_auto_rewrite: bool | None = None,
    authority: str = "Lean.Meta.isDefEq",
    checker: str = "Lean.Meta.isDefEq",
    certificate_kind: str = "lean_kernel_equivalence",
    verification_tier: str | None = None,
    certificate_hash: str | None = None,
) -> dict:
    if verified is None:
        if not source_found or not target_found:
            verified = False
        elif mode == "type":
            verified = type_defeq
        elif mode == "value":
            verified = value_defeq
        else:
            verified = type_defeq and value_defeq
    if safe_for_auto_rewrite is None:
        safe_for_auto_rewrite = (
            False
            if mode == "type"
            else (
                source_found
                and target_found
                and type_defeq
                and value_defeq
                and source_has_value
                and target_has_value
            )
        )
    if verification_tier is None:
        verification_tier = _TIER_BY_MODE.get(mode, "lean_kernel_invalid_mode")
    if certificate_hash is None:
        payload = (
            f"lean-kernel-equivalence|{src}|{dst}|{mode}|"
            f"{str(type_defeq).lower()}|{str(value_defeq).lower()}|{str(verified).lower()}"
        )
        certificate_hash = "lean-kernel-hash:" + hashlib.sha256(payload.encode("utf-8")).hexdigest()
    return {
        "sourceDecl": src,
        "targetDecl": dst,
        "sourceKey": f"k_{src}",
        "targetKey": f"k_{dst}",
        "mode": mode,
        "sourceFound": source_found,
        "targetFound": target_found,
        "sourceKind": "theorem" if source_found else "missing",
        "targetKind": "theorem" if target_found else "missing",
        "sameKind": source_found and target_found,
        "kernelTypeDefEq": type_defeq,
        "kernelValueDefEq": value_defeq,
        "sourceHasValue": source_has_value,
        "targetHasValue": target_has_value,
        "leanVerified": verified,
        "safeForAutoRewrite": safe_for_auto_rewrite,
        "certificateKind": certificate_kind,
        "verificationTier": verification_tier,
        "proofAuthority": authority,
        "checker": checker,
        "certificateHash": certificate_hash,
        "error": "",
    }


def _mk_rule(
    decl_key: str,
    decl_name: str,
    lhs_digest: str,
    rhs_digest: str,
    lhs_sexp: str = "a",
    rhs_sexp: str = "b",
    binder_count: int = 0,
    hyp_count: int = 0,
    open_term: bool = False,
    fuel_exhausted: bool = False,
) -> dict:
    return {
        "declKey": decl_key,
        "declName": decl_name,
        "moduleName": "AdvTest",
        "kind": "eq",
        "binderCount": binder_count,
        "hypCount": hyp_count,
        "lhsDigest": lhs_digest,
        "rhsDigest": rhs_digest,
        "lhsSExp": lhs_sexp,
        "rhsSExp": rhs_sexp,
        "openTerm": open_term,
        "fuelExhausted": fuel_exhausted,
        "isTrivialHashEq": lhs_digest == rhs_digest,
    }


class TestEGraphDedupAdversarial(unittest.TestCase):
    def test_cyclic_ground_rules_terminate_and_explain(self) -> None:
        rules = [
            _mk_rule("k1", "Cycle.ab", "dig_a", "dig_b", "alpha", "beta"),
            _mk_rule("k2", "Cycle.bc", "dig_b", "dig_c", "beta", "g"),
            _mk_rule("k3", "Cycle.ca", "dig_c", "dig_a", "g", "alpha"),
        ]
        stream = io.StringIO("\n".join(json.dumps(r) for r in rules) + "\n")
        with tempfile.TemporaryDirectory() as tmp:
            db = Path(tmp) / "cyc.sqlite"
            out = Path(tmp) / "out.jsonl"
            conn = egraph_dedup.init_db(db)
            try:
                n_rules, n_unions = egraph_dedup.ingest_stream(conn, stream, batch_size=2)
                self.assertEqual(n_rules, 3)
                self.assertEqual(n_unions, 2)  # 3rd closes cycle without new union
                n_ec, n_dups, skipped = egraph_dedup.materialize_eclasses_and_duplicates(conn)
                self.assertEqual(n_ec, 1)
                self.assertEqual(n_dups, 6)
                self.assertEqual(skipped, 0)
                n_out = egraph_dedup.stream_export_jsonl(conn, out)
                self.assertEqual(n_out, 3)
            finally:
                conn.close()
            rows = [json.loads(line) for line in out.read_text().splitlines() if line.strip()]
            self.assertEqual(len({r["lhs_eclass_id"] for r in rows}), 1)
            self.assertTrue(all(len(r["rewrite_chain"]) <= 2 for r in rows))

    def test_star_hub_respects_max_visited_bound(self) -> None:
        rules = [
            _mk_rule(f"k_{i}", f"Star.r{i}", "dig_hub", f"dig_leaf_{i}", "hub", f"l{i}")
            for i in range(300)
        ]
        stream = io.StringIO("\n".join(json.dumps(r) for r in rules) + "\n")
        with tempfile.TemporaryDirectory() as tmp:
            db = Path(tmp) / "star.sqlite"
            conn = egraph_dedup.init_db(db)
            try:
                egraph_dedup.ingest_stream(conn, stream, batch_size=50)
                cur = conn.cursor()
                hub_id = cur.execute(
                    "SELECT node_id FROM dag_egraph_nodes WHERE digest = 'dig_hub'"
                ).fetchone()[0]
                far_leaf_id = cur.execute(
                    "SELECT node_id FROM dag_egraph_nodes WHERE digest = 'dig_leaf_299'"
                ).fetchone()[0]
                # With max_visited=25 over a 300-fanout star hub, BFS stops cleanly at <=25 visited
                chain = egraph_dedup.db_explain(cur, hub_id, far_leaf_id, max_visited=25, batch_size=10)
                self.assertEqual(chain, [])
            finally:
                conn.close()

    def test_oversized_bucket_caps_quadratic_explosion(self) -> None:
        rules = [
            _mk_rule(f"k_{i}", f"Dup.d{i}", "dig_lhs", "dig_rhs", "x", "y", binder_count=1)
            for i in range(100)
        ]
        stream = io.StringIO("\n".join(json.dumps(r) for r in rules) + "\n")
        with tempfile.TemporaryDirectory() as tmp:
            db = Path(tmp) / "bucket.sqlite"
            conn = egraph_dedup.init_db(db)
            try:
                egraph_dedup.ingest_stream(conn, stream, batch_size=25)
                n_ec, n_dups, skipped = egraph_dedup.materialize_eclasses_and_duplicates(
                    conn, batch_size=25, max_bucket_size=10
                )
                self.assertEqual(n_ec, 2)
                self.assertEqual(skipped, 1)
                self.assertLessEqual(n_dups, 10 * 9)
            finally:
                conn.close()

    def test_reingestion_idempotency(self) -> None:
        rules = [
            _mk_rule("k1", "Idem.r1", "d1", "d2", "a", "b"),
            _mk_rule("k2", "Idem.r2", "d2", "d3", "b", "c"),
        ]
        payload = "\n".join(json.dumps(r) for r in rules) + "\n"
        with tempfile.TemporaryDirectory() as tmp:
            db = Path(tmp) / "idem.sqlite"
            conn = egraph_dedup.init_db(db)
            try:
                egraph_dedup.ingest_stream(conn, io.StringIO(payload))
                cur = conn.cursor()
                rules_1 = cur.execute("SELECT COUNT(*) FROM dag_eq_rules").fetchone()[0]
                edges_1 = cur.execute("SELECT COUNT(*) FROM dag_egraph_edges").fetchone()[0]

                egraph_dedup.ingest_stream(conn, io.StringIO(payload))
                rules_2 = cur.execute("SELECT COUNT(*) FROM dag_eq_rules").fetchone()[0]
                edges_2 = cur.execute("SELECT COUNT(*) FROM dag_egraph_edges").fetchone()[0]
                self.assertEqual((rules_1, edges_1), (rules_2, edges_2))
            finally:
                conn.close()

    def test_soundness_isolation_blocks_quantified_hyp_open_or_exhausted_unions(self) -> None:
        rules = [
            _mk_rule("k1", "Iso.binder", "da1", "db1", binder_count=1),
            _mk_rule("k2", "Iso.hyp", "da2", "db2", hyp_count=1),
            _mk_rule("k3", "Iso.open", "da3", "db3", open_term=True),
            _mk_rule("k4", "Iso.exhaust", "da4", "db4", fuel_exhausted=True),
        ]
        payload = "\n".join(json.dumps(r) for r in rules) + "\n"
        with tempfile.TemporaryDirectory() as tmp:
            db = Path(tmp) / "iso.sqlite"
            out = Path(tmp) / "out.jsonl"
            conn = egraph_dedup.init_db(db)
            try:
                n_rules, n_unions = egraph_dedup.ingest_stream(conn, io.StringIO(payload))
                self.assertEqual(n_rules, 4)
                self.assertEqual(n_unions, 0)
                egraph_dedup.materialize_eclasses_and_duplicates(conn)
                egraph_dedup.stream_export_jsonl(conn, out)
            finally:
                conn.close()
            for line in out.read_text().splitlines():
                obj = json.loads(line)
                self.assertNotEqual(obj["lhs_eclass_id"], obj["rhs_eclass_id"])

    def test_empty_and_malformed_jsonl_handling(self) -> None:
        with tempfile.TemporaryDirectory() as tmp:
            db = Path(tmp) / "edge.sqlite"
            conn = egraph_dedup.init_db(db)
            try:
                n_rules, n_unions = egraph_dedup.ingest_stream(conn, io.StringIO("\n   \n"))
                self.assertEqual((n_rules, n_unions), (0, 0))
                n_ec, n_dups, skipped = egraph_dedup.materialize_eclasses_and_duplicates(conn)
                self.assertEqual((n_ec, n_dups, skipped), (0, 0, 0))
                with self.assertRaises(json.JSONDecodeError):
                    egraph_dedup.ingest_stream(conn, io.StringIO("{not valid json\n"))
            finally:
                conn.close()

    def test_kernel_pairs_export_and_certificate_promotion_fail_closed(self) -> None:
        rules = [
            _mk_rule("k1", "Alpha.dup_b", "dig_l", "dig_r", "lhs", "rhs", binder_count=1),
            _mk_rule("k2", "Alpha.dup_a", "dig_l", "dig_r", "lhs", "rhs", binder_count=1),
            _mk_rule("k3", "Beta.dup_b", "dig_x", "dig_y", "x", "y", binder_count=1),
            _mk_rule("k4", "Beta.dup_a", "dig_x", "dig_y", "x", "y", binder_count=1),
        ]
        stream = io.StringIO("\n".join(json.dumps(r) for r in rules) + "\n")
        with tempfile.TemporaryDirectory() as tmpdir:
            tmp = Path(tmpdir)
            db = tmp / "promo.sqlite"
            pairs_path = tmp / "pairs.jsonl"
            certs_path = tmp / "certs.jsonl"
            bad_auth_path = tmp / "bad_auth.jsonl"
            bad_bool_path = tmp / "bad_bool.jsonl"
            bad_json_path = tmp / "bad_json.jsonl"

            conn = egraph_dedup.init_db(db)
            try:
                egraph_dedup.ingest_stream(conn, stream, batch_size=2)
                egraph_dedup.materialize_eclasses_and_duplicates(conn, batch_size=2)
                n_pairs = egraph_dedup.stream_export_kernel_pairs(conn, pairs_path, batch_size=1)
                self.assertEqual(n_pairs, 2)

                pairs = [
                    json.loads(line)
                    for line in pairs_path.read_text(encoding="utf-8").splitlines()
                    if line.strip()
                ]
                self.assertEqual(
                    pairs,
                    [
                        {"sourceDecl": "Alpha.dup_a", "targetDecl": "Alpha.dup_b"},
                        {"sourceDecl": "Beta.dup_a", "targetDecl": "Beta.dup_b"},
                    ],
                )
                self.assertTrue(all(p["sourceDecl"] < p["targetDecl"] for p in pairs))

                def _cert_row(
                    src: str,
                    dst: str,
                    verified: bool,
                    authority: str = "Lean.Meta.isDefEq",
                ) -> str:
                    return json.dumps(
                        _cert_row_dict(
                            src,
                            dst,
                            mode="type-and-value",
                            type_defeq=True,
                            value_defeq=verified,
                            verified=verified,
                            authority=authority,
                        )
                    )

                certs_path.write_text(
                    "\n".join(
                        [
                            _cert_row("Alpha.dup_a", "Alpha.dup_b", True),
                            _cert_row("Beta.dup_a", "Beta.dup_b", False),
                        ]
                    )
                    + "\n",
                    encoding="utf-8",
                )
                ver, rej = egraph_dedup.apply_kernel_certificates(conn, certs_path)
                self.assertEqual((ver, rej), (1, 1))

                rows = list(
                    conn.execute(
                        "SELECT decl_name, dup_decl_name, proof_anchor_status "
                        "FROM dag_duplicate_candidates ORDER BY decl_name, dup_decl_name"
                    )
                )
                self.assertEqual(
                    rows,
                    [
                        ("Alpha.dup_a", "Alpha.dup_b", "kernel_verified"),
                        ("Alpha.dup_b", "Alpha.dup_a", "kernel_verified"),
                        ("Beta.dup_a", "Beta.dup_b", "kernel_rejected"),
                        ("Beta.dup_b", "Beta.dup_a", "kernel_rejected"),
                    ],
                )

                bad_auth_row = _cert_row_dict("Alpha.dup_a", "Alpha.dup_b", authority="heuristic-only")
                bad_auth_path.write_text(json.dumps(bad_auth_row) + "\n", encoding="utf-8")
                with self.assertRaisesRegex(ValueError, "Untrusted checker provenance"):
                    egraph_dedup.apply_kernel_certificates(conn, bad_auth_path)

                bad_bool_row = _cert_row_dict("Alpha.dup_a", "Alpha.dup_b", verified=True)
                bad_bool_row["leanVerified"] = "yes"
                bad_bool_path.write_text(json.dumps(bad_bool_row) + "\n", encoding="utf-8")
                with self.assertRaisesRegex(ValueError, "Missing or non-bool leanVerified"):
                    egraph_dedup.apply_kernel_certificates(conn, bad_bool_path)

                bad_json_path.write_text("{corrupt\n", encoding="utf-8")
                with self.assertRaisesRegex(ValueError, "Malformed JSON"):
                    egraph_dedup.apply_kernel_certificates(conn, bad_json_path)
            finally:
                conn.close()

    def _setup_pending_db(self, tmp: Path) -> tuple[Path, egraph_dedup.sqlite3.Connection]:
        rules = [
            _mk_rule("k1", "Alpha.dup_b", "dig_l", "dig_r", "lhs", "rhs", binder_count=1),
            _mk_rule("k2", "Alpha.dup_a", "dig_l", "dig_r", "lhs", "rhs", binder_count=1),
            _mk_rule("k3", "Beta.dup_b", "dig_x", "dig_y", "x", "y", binder_count=1),
            _mk_rule("k4", "Beta.dup_a", "dig_x", "dig_y", "x", "y", binder_count=1),
        ]
        db = tmp / "adv_cert.sqlite"
        conn = egraph_dedup.init_db(db)
        egraph_dedup.ingest_stream(conn, io.StringIO("\n".join(json.dumps(r) for r in rules) + "\n"))
        egraph_dedup.materialize_eclasses_and_duplicates(conn)
        return db, conn

    def _pending_statuses(self, conn: egraph_dedup.sqlite3.Connection) -> list[tuple[str, str, str]]:
        return list(
            conn.execute(
                "SELECT decl_name, dup_decl_name, proof_anchor_status "
                "FROM dag_duplicate_candidates ORDER BY decl_name, dup_decl_name"
            )
        )

    def test_apply_kernel_certificates_fail_closed_matrix_and_atomic_rollback(self) -> None:
        cases: list[tuple[str, dict, str]] = [
            (
                "tampered_hash",
                _cert_row_dict("Beta.dup_a", "Beta.dup_b", certificate_hash="lean-kernel-hash:" + "0" * 64),
                "Invalid certificate hash",
            ),
            (
                "untrusted_checker",
                _cert_row_dict("Beta.dup_a", "Beta.dup_b", checker="external-llm"),
                "Untrusted checker provenance",
            ),
            (
                "invalid_mode",
                _cert_row_dict("Beta.dup_a", "Beta.dup_b", mode="structural", verification_tier="lean_kernel_type_defeq"),
                "Invalid verification mode",
            ),
            (
                "mismatched_lean_verified",
                _cert_row_dict("Beta.dup_a", "Beta.dup_b", type_defeq=True, value_defeq=False, verified=True),
                "Inconsistent verification result",
            ),
            (
                "invalid_certificate_kind",
                _cert_row_dict("Beta.dup_a", "Beta.dup_b", certificate_kind="heuristic_equivalence"),
                "certificateKind",
            ),
            (
                "missing_certificate_kind",
                {k: v for k, v in _cert_row_dict("Beta.dup_a", "Beta.dup_b").items() if k != "certificateKind"},
                "certificateKind",
            ),
            (
                "mismatched_verification_tier",
                _cert_row_dict("Beta.dup_a", "Beta.dup_b", mode="type", verification_tier="lean_kernel_type_and_value_defeq"),
                "verificationTier",
            ),
            (
                "type_mode_cannot_be_rewrite_safe",
                _cert_row_dict("Beta.dup_a", "Beta.dup_b", mode="type", value_defeq=True, safe_for_auto_rewrite=True),
                "safeForAutoRewrite",
            ),
            (
                "missing_value_cannot_be_rewrite_safe",
                _cert_row_dict(
                    "Beta.dup_a",
                    "Beta.dup_b",
                    mode="type-and-value",
                    source_has_value=False,
                    safe_for_auto_rewrite=True,
                ),
                "safeForAutoRewrite",
            ),
            (
                "missing_source_cannot_claim_verified",
                _cert_row_dict(
                    "Beta.dup_a",
                    "Beta.dup_b",
                    source_found=False,
                    source_has_value=False,
                    type_defeq=True,
                    value_defeq=True,
                    verified=True,
                    safe_for_auto_rewrite=True,
                ),
                "Unresolved declaration",
            ),
            (
                "non_bool_source_found",
                {**_cert_row_dict("Beta.dup_a", "Beta.dup_b"), "sourceFound": 1},
                "non-bool sourceFound",
            ),
            (
                "non_bool_safe_for_auto_rewrite",
                {**_cert_row_dict("Beta.dup_a", "Beta.dup_b"), "safeForAutoRewrite": "true"},
                "non-bool safeForAutoRewrite",
            ),
            (
                "whitespace_only_source_decl",
                _cert_row_dict("   ", "Beta.dup_b"),
                "Missing or invalid sourceDecl",
            ),
            (
                "tab_newline_target_decl",
                _cert_row_dict("Beta.dup_a", "\t\n "),
                "Missing or invalid targetDecl",
            ),
            (
                "padded_source_decl",
                _cert_row_dict(" A.foo ", "Beta.dup_b"),
                "Missing or invalid sourceDecl",
            ),
            (
                "padded_target_decl",
                _cert_row_dict("Beta.dup_a", " B.bar "),
                "Missing or invalid targetDecl",
            ),
        ]
        valid_first = _cert_row_dict("Alpha.dup_a", "Alpha.dup_b")

        with tempfile.TemporaryDirectory() as tmpdir:
            tmp = Path(tmpdir)
            _, conn = self._setup_pending_db(tmp)
            try:
                expected_initial = [
                    ("Alpha.dup_a", "Alpha.dup_b", "candidate_requires_kernel_check"),
                    ("Alpha.dup_b", "Alpha.dup_a", "candidate_requires_kernel_check"),
                    ("Beta.dup_a", "Beta.dup_b", "candidate_requires_kernel_check"),
                    ("Beta.dup_b", "Beta.dup_a", "candidate_requires_kernel_check"),
                ]
                self.assertEqual(self._pending_statuses(conn), expected_initial)

                for name, bad_row, expected_msg in cases:
                    with self.subTest(case=name):
                        cert_file = tmp / f"{name}.jsonl"
                        cert_file.write_text(
                            json.dumps(valid_first) + "\n" + json.dumps(bad_row) + "\n",
                            encoding="utf-8",
                        )
                        with self.assertRaisesRegex(ValueError, expected_msg):
                            egraph_dedup.apply_kernel_certificates(conn, cert_file)
                        # Atomic SAVEPOINT rollback must leave Alpha.dup_* untouched.
                        self.assertEqual(self._pending_statuses(conn), expected_initial)

                dup_pair_file = tmp / "duplicate_unordered_pair.jsonl"
                dup_pair_file.write_text(
                    json.dumps(valid_first)
                    + "\n"
                    + json.dumps(_cert_row_dict("Alpha.dup_b", "Alpha.dup_a"))
                    + "\n",
                    encoding="utf-8",
                )
                with self.assertRaisesRegex(ValueError, "Duplicate unordered candidate pair"):
                    egraph_dedup.apply_kernel_certificates(conn, dup_pair_file)
                self.assertEqual(self._pending_statuses(conn), expected_initial)

                missing_pair_file = tmp / "missing_pending_pair.jsonl"
                missing_pair_file.write_text(
                    json.dumps(valid_first)
                    + "\n"
                    + json.dumps(_cert_row_dict("Gamma.missing_a", "Gamma.missing_b"))
                    + "\n",
                    encoding="utf-8",
                )
                with self.assertRaisesRegex(ValueError, "no pending candidate pair"):
                    egraph_dedup.apply_kernel_certificates(conn, missing_pair_file)
                self.assertEqual(self._pending_statuses(conn), expected_initial)
            finally:
                conn.close()

    def test_ingest_kernel_equivalence_certificates_fail_closed(self) -> None:
        valid_type_only = _cert_row_dict(
            "A.left",
            "A.right",
            mode="type",
            type_defeq=True,
            value_defeq=False,
        )
        edge_type = ingest_certs.normalize_certificate_edge(valid_type_only)
        self.assertEqual(edge_type["status"], "verified_not_rewrite_safe")
        self.assertEqual(edge_type["graphUse"], "verified-equivalence-only")

        valid_rewrite = _cert_row_dict(
            "A.left",
            "A.clone",
            mode="type-and-value",
            type_defeq=True,
            value_defeq=True,
        )
        edge_rewrite = ingest_certs.normalize_certificate_edge(valid_rewrite)
        self.assertEqual(edge_rewrite["status"], "rewrite_safe")
        self.assertEqual(edge_rewrite["graphUse"], "rewrite-safe-scc")

        valid_missing_decl = _cert_row_dict(
            "A.left",
            "A.missing",
            mode="type-and-value",
            source_found=True,
            target_found=False,
            type_defeq=False,
            value_defeq=False,
            source_has_value=True,
            target_has_value=False,
        )
        edge_missing = ingest_certs.normalize_certificate_edge(valid_missing_decl)
        self.assertEqual(edge_missing["status"], "rejected")
        self.assertEqual(edge_missing["graphUse"], "rejected-candidate")

        base = _cert_row_dict("A.left", "A.right")
        invalid_rows: list[tuple[str, dict]] = [
            ("missing_proofAuthority", {k: v for k, v in base.items() if k != "proofAuthority"}),
            ("untrusted_proofAuthority", {**base, "proofAuthority": "lean-kernel-isDefEq"}),
            ("missing_checker", {k: v for k, v in base.items() if k != "checker"}),
            ("untrusted_checker", {**base, "checker": "heuristic"}),
            ("missing_certificateKind", {k: v for k, v in base.items() if k != "certificateKind"}),
            ("invalid_certificateKind", {**base, "certificateKind": "other"}),
            ("invalid_mode", {**base, "mode": "unknown"}),
            ("mismatched_tier", _cert_row_dict("A.left", "A.right", mode="type", verification_tier="lean_kernel_value_defeq")),
            ("missing_hash", {k: v for k, v in base.items() if k != "certificateHash"}),
            ("tampered_hash", _cert_row_dict("A.left", "A.right", certificate_hash="lean-kernel-hash:bad")),
            ("self_loop", _cert_row_dict("A.left", "A.left")),
            ("non_bool_leanVerified", {**base, "leanVerified": 1}),
            ("missing_source_claimed_verified", _cert_row_dict("A.left", "A.right", source_found=False, source_has_value=False, verified=True)),
            ("whitespace_source", _cert_row_dict("   ", "A.right")),
            ("whitespace_target", _cert_row_dict("A.left", "\t\n ")),
            ("padded_source", _cert_row_dict(" A.foo ", "A.right")),
            ("padded_target", _cert_row_dict("A.left", " A.right ")),
        ]
        for label, bad in invalid_rows:
            with self.subTest(case=label):
                with self.assertRaises(ValueError):
                    ingest_certs.normalize_certificate_edge(bad)


class TestStagedGateAdversarial(unittest.TestCase):
    def test_multiline_and_variant_bypass_attempts_rejected(self) -> None:
        hunk_fin_cases = [
            (10, "  fin_cases i <;>"),
            (11, "    fin_cases j <;>"),
            (12, "    decide"),
        ]
        self.assertTrue(staged_gate.check_exponential_tactics_hunk("lean/Bad.lean", hunk_fin_cases))

        hunk_revert = [
            (20, "  revert a b c d"),
            (21, "  decide"),
        ]
        self.assertTrue(staged_gate.check_exponential_tactics_hunk("lean/Bad.lean", hunk_revert))

        bad_singles = [
            "  simp_all!",
            "  aesop?",
            "  grind",
            "  native_decide",
            "set_option maxHeartbeats 0",
            "set_option maxHeartbeats 1_000_000",
            "import Mathlib",
            "import InfoGeometry.All",
        ]
        for line in bad_singles:
            hits = staged_gate.check_exponential_tactics_hunk("lean/Bad.lean", [(1, line)])
            self.assertTrue(hits, f"Expected violation for {line!r}")

    def test_nested_comments_strings_and_backticks_no_false_positives(self) -> None:
        safe_hunk = [
            (1, "/- outer /- simp_all -/ still comment"),
            (2, "   revert a b c d"),
            (3, "   decide -/"),
            (4, 'def msg := "simp_all; aesop?; import Mathlib"'),
            (5, "def nm := `simp_all"),
            (6, "  -- grind"),
        ]
        hits = staged_gate.check_exponential_tactics_hunk("lean/Clean.lean", safe_hunk)
        self.assertEqual(hits, [])

    def test_repo_new_and_refactored_lean_files_clean(self) -> None:
        for rel in (
            "lean/DAG/EqIffHarvester.lean",
            "lean/InfoGeometry/Algebra/OpAlgEGraph.lean",
            "lean/InfoGeometry/Algebra/VerifiedEGraphCore.lean",
        ):
            lines = list(enumerate((REPO_ROOT / rel).read_text(encoding="utf-8").splitlines(), 1))
            hits = staged_gate.check_exponential_tactics_hunk(rel, lines)
            self.assertEqual(hits, [], f"{rel} failed staged gate: {hits}")

        g2_all = (REPO_ROOT / "lean/InfoGeometry/Algebra/Zorn/G2TwoExplicitGenerators.lean").read_text(
            encoding="utf-8"
        ).splitlines()
        g2_refactored = [(idx, raw) for idx, raw in enumerate(g2_all[767:], 768)]
        hits = staged_gate.check_exponential_tactics_hunk(
            "lean/InfoGeometry/Algebra/Zorn/G2TwoExplicitGenerators.lean", g2_refactored
        )
        self.assertEqual(hits, [], f"Refactored G2 region failed: {hits}")


class TestInfraBuildAdversarial(unittest.TestCase):
    def test_invalid_jobs_and_memory_rejected(self) -> None:
        with self.assertRaises(ValueError):
            infra_build.resolve_lake_jobs(0)
        with self.assertRaises(ValueError):
            infra_build.resolve_lake_jobs(-2)
        for bad in ("0", "-3", "abc"):
            with patch.dict(os.environ, {"LAKE_MAX_JOBS": bad}):
                with self.assertRaises(ValueError):
                    infra_build.resolve_lake_jobs()

        with self.assertRaises(ValueError):
            infra_build.resolve_lake_memory_high_gb(-1)
        for bad in ("-5", "abc"):
            with patch.dict(os.environ, {"LAKE_MEMORY_HIGH_GB": bad}):
                with self.assertRaises(ValueError):
                    infra_build.resolve_lake_memory_high_gb()
        for off in ("0", "off", "false"):
            with patch.dict(os.environ, {"LAKE_MEMORY_HIGH_GB": off}):
                self.assertIsNone(infra_build.resolve_lake_memory_high_gb())

    def test_lake_build_command_wraps_systemd_and_taskset(self) -> None:
        cmd_scoped = infra_build.lake_build_command(
            ["DAG"], jobs=4, memory_high_gb=64, use_systemd_scope=True
        )
        self.assertEqual(
            cmd_scoped[:9],
            ["systemd-run", "--user", "--scope", "-q", "-p", "MemoryHigh=64G", "taskset", "-c", "0-3"],
        )
        self.assertEqual(cmd_scoped[9:], ["lake", "build", "DAG"])

        cmd_noscope = infra_build.lake_build_command(
            ["DAG"], jobs=4, memory_high_gb=64, use_systemd_scope=False
        )
        self.assertEqual(cmd_noscope, ["taskset", "-c", "0-3", "lake", "build", "DAG"])


if __name__ == "__main__":
    unittest.main()
