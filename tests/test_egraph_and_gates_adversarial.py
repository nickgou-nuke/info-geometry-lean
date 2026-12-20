#!/usr/bin/env python3
"""Adversarial falsification tests for streaming E-Graph dedup, staged tactic gate, and build concurrency/memory caps."""

from __future__ import annotations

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

from tools.dag import egraph_dedup
from tools.infra import build as infra_build
from tools.quality import proof_proxy_staged_gate as staged_gate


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

                import hashlib

                def _cert_row(
                    src: str,
                    dst: str,
                    verified: bool,
                    authority: str = "Lean.Meta.isDefEq",
                ) -> str:
                    mode = "type-and-value"
                    type_defeq = True
                    value_defeq = verified
                    payload = (
                        f"lean-kernel-equivalence|{src}|{dst}|{mode}|"
                        f"{str(type_defeq).lower()}|{str(value_defeq).lower()}|{str(verified).lower()}"
                    )
                    cert_hash = "lean-kernel-hash:" + hashlib.sha256(payload.encode("utf-8")).hexdigest()
                    return json.dumps(
                        {
                            "sourceDecl": src,
                            "targetDecl": dst,
                            "leanVerified": verified,
                            "proofAuthority": authority,
                            "checker": "Lean.Meta.isDefEq",
                            "mode": mode,
                            "kernelTypeDefEq": type_defeq,
                            "kernelValueDefEq": value_defeq,
                            "certificateHash": cert_hash,
                        }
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

                bad_auth_path.write_text(
                    json.dumps(
                        {
                            "sourceDecl": "Alpha.dup_a",
                            "targetDecl": "Alpha.dup_b",
                            "leanVerified": True,
                            "proofAuthority": "heuristic-only",
                        }
                    )
                    + "\n",
                    encoding="utf-8",
                )
                with self.assertRaises(ValueError):
                    egraph_dedup.apply_kernel_certificates(conn, bad_auth_path)

                bad_bool_path.write_text(
                    json.dumps(
                        {
                            "sourceDecl": "Alpha.dup_a",
                            "targetDecl": "Alpha.dup_b",
                            "leanVerified": "yes",
                            "proofAuthority": "lean-kernel-isDefEq",
                        }
                    )
                    + "\n",
                    encoding="utf-8",
                )
                with self.assertRaises(ValueError):
                    egraph_dedup.apply_kernel_certificates(conn, bad_bool_path)

                bad_json_path.write_text("{corrupt\n", encoding="utf-8")
                with self.assertRaises(ValueError):
                    egraph_dedup.apply_kernel_certificates(conn, bad_json_path)
            finally:
                conn.close()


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
