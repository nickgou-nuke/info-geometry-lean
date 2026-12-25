#!/usr/bin/env python3
"""Streaming SQLite WAL equivalence-graph deduplicator.

Processes JSONL rule streams emitted by `DAG.EqIffHarvester` record-by-record
into an indexed SQLite WAL database (`dag_eq_rules`, `dag_egraph_nodes`,
`dag_egraph_edges`, `dag_eclasses`, `dag_duplicate_candidates`), never holding
the full DAG or rule corpus in memory.

Notes on scope and soundness:
- Automatic union-find merges are restricted to closed, unconditional rules
  (`hypCount == 0`, `binderCount == 0`, `openTerm == False`, `fuelExhausted == False`)
  so universally quantified `(var k)` terms across unrelated types are never
  falsely unified; quantified rules still participate in `(lhs_eclass, rhs_eclass)`
  exact/alpha duplicate bucketing.
- Edge direction `'congr'` is reserved in the schema for future subterm congruence
  edges; this streaming pass records ground rule equivalences only.
- Outputs JSONL rows formatted for downstream schema alignment with
  `tools/dag/schema_pgvector.sql` and kernel verification via
  `DAG.KernelEquivalenceExport` (`proof_anchor_status = "candidate_requires_kernel_check"`).
"""

from __future__ import annotations

import argparse
from collections import deque
import hashlib
import json
from pathlib import Path
import sqlite3
import subprocess
import sys
import tempfile
from typing import Dict, List, Optional, Sequence, TextIO, Tuple


DDL_STATEMENTS = """
PRAGMA journal_mode=WAL;
PRAGMA synchronous=NORMAL;
PRAGMA temp_store=FILE;
PRAGMA foreign_keys=ON;

CREATE TABLE IF NOT EXISTS dag_eq_rules (
  decl_key TEXT PRIMARY KEY,
  decl_name TEXT NOT NULL,
  module_name TEXT NOT NULL,
  kind TEXT NOT NULL CHECK (kind IN ('eq', 'iff', 'def_eq')),
  binder_count INTEGER NOT NULL,
  hyp_count INTEGER NOT NULL,
  lhs_digest TEXT NOT NULL,
  rhs_digest TEXT NOT NULL,
  lhs_sexp TEXT NOT NULL,
  rhs_sexp TEXT NOT NULL,
  open_term INTEGER NOT NULL,
  fuel_exhausted INTEGER NOT NULL DEFAULT 0,
  is_trivial_hash_eq INTEGER NOT NULL,
  proof_anchor_status TEXT NOT NULL DEFAULT 'candidate_requires_kernel_check'
    CHECK (proof_anchor_status IN (
      'candidate_requires_kernel_check',
      'kernel_verified',
      'kernel_rejected'
    ))
);

CREATE INDEX IF NOT EXISTS idx_dag_eq_rules_decl_name ON dag_eq_rules (decl_name);
CREATE INDEX IF NOT EXISTS idx_dag_eq_rules_module_name ON dag_eq_rules (module_name);
CREATE INDEX IF NOT EXISTS idx_dag_eq_rules_lhs_digest ON dag_eq_rules (lhs_digest);
CREATE INDEX IF NOT EXISTS idx_dag_eq_rules_rhs_digest ON dag_eq_rules (rhs_digest);

CREATE TABLE IF NOT EXISTS dag_egraph_nodes (
  node_id INTEGER PRIMARY KEY AUTOINCREMENT,
  digest TEXT UNIQUE NOT NULL,
  sexp TEXT NOT NULL,
  parent_id INTEGER NOT NULL
);

CREATE INDEX IF NOT EXISTS idx_dag_egraph_nodes_parent_id ON dag_egraph_nodes (parent_id);

CREATE TABLE IF NOT EXISTS dag_egraph_edges (
  edge_id INTEGER PRIMARY KEY AUTOINCREMENT,
  src_id INTEGER NOT NULL REFERENCES dag_egraph_nodes(node_id) ON DELETE CASCADE,
  dst_id INTEGER NOT NULL REFERENCES dag_egraph_nodes(node_id) ON DELETE CASCADE,
  decl_name TEXT NOT NULL,
  direction TEXT NOT NULL CHECK (direction IN ('fwd', 'bwd', 'congr'))
);

CREATE INDEX IF NOT EXISTS idx_dag_egraph_edges_src ON dag_egraph_edges (src_id);
CREATE INDEX IF NOT EXISTS idx_dag_egraph_edges_dst ON dag_egraph_edges (dst_id);

CREATE TABLE IF NOT EXISTS dag_eclasses (
  root_id INTEGER PRIMARY KEY REFERENCES dag_egraph_nodes(node_id) ON DELETE CASCADE,
  eclass_id TEXT UNIQUE NOT NULL,
  canonical_rep TEXT NOT NULL,
  member_count INTEGER NOT NULL
);

CREATE INDEX IF NOT EXISTS idx_dag_eclasses_eclass_id ON dag_eclasses (eclass_id);

CREATE TABLE IF NOT EXISTS dag_duplicate_candidates (
  id INTEGER PRIMARY KEY AUTOINCREMENT,
  decl_name TEXT NOT NULL,
  dup_decl_name TEXT NOT NULL,
  lhs_eclass_id TEXT NOT NULL,
  rhs_eclass_id TEXT NOT NULL,
  rewrite_chain_json TEXT NOT NULL,
  proof_anchor_status TEXT NOT NULL DEFAULT 'candidate_requires_kernel_check'
    CHECK (proof_anchor_status IN (
      'candidate_requires_kernel_check',
      'kernel_verified',
      'kernel_rejected'
    ))
);

CREATE INDEX IF NOT EXISTS idx_dag_dup_candidates_decl ON dag_duplicate_candidates (decl_name);
CREATE INDEX IF NOT EXISTS idx_dag_dup_candidates_pair ON dag_duplicate_candidates (lhs_eclass_id, rhs_eclass_id);
"""


def init_db(db_path: Path) -> sqlite3.Connection:
    db_path.parent.mkdir(parents=True, exist_ok=True)
    conn = sqlite3.connect(str(db_path))
    conn.executescript(DDL_STATEMENTS)
    return conn


def ensure_node(cur: sqlite3.Cursor, digest: str, sexp: str) -> int:
    row = cur.execute(
        "SELECT node_id, sexp FROM dag_egraph_nodes WHERE digest = ?", (digest,)
    ).fetchone()
    if row is not None:
        if str(row[1]) != sexp:
            raise ValueError(
                f"structural digest collision or inconsistent record for {digest!r}"
            )
        return int(row[0])
    cur.execute(
        "INSERT INTO dag_egraph_nodes (digest, sexp, parent_id) VALUES (?, ?, 0)",
        (digest, sexp),
    )
    nid = int(cur.lastrowid)
    cur.execute(
        "UPDATE dag_egraph_nodes SET parent_id = ? WHERE node_id = ?",
        (nid, nid),
    )
    return nid


def db_find(cur: sqlite3.Cursor, x: int) -> int:
    curr = x
    while True:
        p = int(
            cur.execute(
                "SELECT parent_id FROM dag_egraph_nodes WHERE node_id = ?", (curr,)
            ).fetchone()[0]
        )
        if p == curr:
            return curr
        gp = int(
            cur.execute(
                "SELECT parent_id FROM dag_egraph_nodes WHERE node_id = ?", (p,)
            ).fetchone()[0]
        )
        if gp != p:
            cur.execute(
                "UPDATE dag_egraph_nodes SET parent_id = ? WHERE node_id = ?",
                (gp, curr),
            )
        curr = p


def db_union(cur: sqlite3.Cursor, a: int, b: int, decl_name: str) -> bool:
    if a != b:
        existing = cur.execute(
            "SELECT 1 FROM dag_egraph_edges WHERE src_id = ? AND dst_id = ? AND decl_name = ? AND direction = 'fwd' LIMIT 1",
            (a, b, decl_name),
        ).fetchone()
        if existing is None:
            cur.execute(
                "INSERT INTO dag_egraph_edges (src_id, dst_id, decl_name, direction) VALUES (?, ?, ?, 'fwd')",
                (a, b, decl_name),
            )
            cur.execute(
                "INSERT INTO dag_egraph_edges (src_id, dst_id, decl_name, direction) VALUES (?, ?, ?, 'bwd')",
                (b, a, decl_name),
            )
    ra = db_find(cur, a)
    rb = db_find(cur, b)
    if ra == rb:
        return False
    if ra < rb:
        cur.execute(
            "UPDATE dag_egraph_nodes SET parent_id = ? WHERE node_id = ?", (ra, rb)
        )
    else:
        cur.execute(
            "UPDATE dag_egraph_nodes SET parent_id = ? WHERE node_id = ?", (rb, ra)
        )
    return True


def db_explain(
    cur: sqlite3.Cursor,
    src_id: int,
    dst_id: int,
    max_visited: int = 2048,
    batch_size: int = 256,
) -> List[Dict[str, str]]:
    if src_id == dst_id:
        return []
    queue: deque[int] = deque([src_id])
    prev: Dict[int, Optional[Tuple[int, str, str]]] = {src_id: None}
    while queue and len(prev) < max_visited:
        node = queue.popleft()
        if node == dst_id:
            break
        cur.execute(
            "SELECT dst_id, decl_name, direction FROM dag_egraph_edges WHERE src_id = ?",
            (node,),
        )
        found_target = False
        while True:
            chunk = cur.fetchmany(batch_size)
            if not chunk:
                break
            for nxt, decl, direction in chunk:
                if len(prev) >= max_visited:
                    break
                nxt_id = int(nxt)
                if nxt_id not in prev:
                    prev[nxt_id] = (node, str(decl), str(direction))
                    if nxt_id == dst_id:
                        found_target = True
                        break
                    queue.append(nxt_id)
            if found_target or len(prev) >= max_visited:
                break
        if found_target:
            break
    if dst_id not in prev:
        return []
    chain: List[Dict[str, str]] = []
    curr = dst_id
    while curr != src_id:
        step = prev[curr]
        if step is None:
            break
        pnode, decl, direction = step
        chain.append({"decl": decl, "dir": direction})
        curr = pnode
    chain.reverse()
    return chain


def fallback_decl_key(decl_name: str) -> str:
    return "d_" + hashlib.sha256(decl_name.encode("utf-8")).hexdigest()[:40]


def ingest_stream(
    conn: sqlite3.Connection, stream: TextIO, batch_size: int = 500
) -> Tuple[int, int]:
    cur = conn.cursor()
    total_rules = 0
    unioned_edges = 0
    in_batch = 0

    for raw in stream:
        line = raw.strip()
        if not line:
            continue
        row = json.loads(line)
        decl_name = str(row["declName"])
        decl_key = str(row.get("declKey") or fallback_decl_key(decl_name))
        module_name = str(row.get("moduleName") or "")
        kind = str(row["kind"])
        binder_count = int(row.get("binderCount", 0))
        hyp_count = int(row.get("hypCount", 0))
        lhs_digest = str(row["lhsDigest"])
        rhs_digest = str(row["rhsDigest"])
        lhs_sexp = str(row["lhsSExp"])
        rhs_sexp = str(row["rhsSExp"])
        open_term = 1 if row.get("openTerm", False) else 0
        fuel_exhausted = 1 if row.get("fuelExhausted", False) else 0
        is_triv = 1 if row.get("isTrivialHashEq", False) else 0

        cur.execute(
            """
            INSERT OR REPLACE INTO dag_eq_rules (
              decl_key, decl_name, module_name, kind, binder_count, hyp_count,
              lhs_digest, rhs_digest, lhs_sexp, rhs_sexp, open_term,
              fuel_exhausted, is_trivial_hash_eq, proof_anchor_status
            ) VALUES (?, ?, ?, ?, ?, ?, ?, ?, ?, ?, ?, ?, ?, 'candidate_requires_kernel_check')
            """,
            (
                decl_key,
                decl_name,
                module_name,
                kind,
                binder_count,
                hyp_count,
                lhs_digest,
                rhs_digest,
                lhs_sexp,
                rhs_sexp,
                open_term,
                fuel_exhausted,
                is_triv,
            ),
        )
        lhs_id = ensure_node(cur, lhs_digest, lhs_sexp)
        rhs_id = ensure_node(cur, rhs_digest, rhs_sexp)
        # Only union closed, binder-free, unconditional ground rules so (var k)
        # slots from distinct binder types are never merged across theorems.
        if (
            hyp_count == 0
            and binder_count == 0
            and kind in ("eq", "iff", "def_eq")
            and open_term == 0
            and fuel_exhausted == 0
        ):
            if db_union(cur, lhs_id, rhs_id, decl_name):
                unioned_edges += 1
        total_rules += 1
        in_batch += 1
        if in_batch >= batch_size:
            conn.commit()
            in_batch = 0

    conn.commit()
    return total_rules, unioned_edges


def compress_all_parents(conn: sqlite3.Connection, batch_size: int = 500) -> None:
    rcur = conn.cursor()
    wcur = conn.cursor()
    last_id = 0
    while True:
        rows = rcur.execute(
            "SELECT node_id, parent_id FROM dag_egraph_nodes WHERE node_id > ? ORDER BY node_id LIMIT ?",
            (last_id, batch_size),
        ).fetchmany(batch_size)
        if not rows:
            break
        for nid, cur_parent in rows:
            nid_i = int(nid)
            root = db_find(wcur, nid_i)
            if root != int(cur_parent):
                wcur.execute(
                    "UPDATE dag_egraph_nodes SET parent_id = ? WHERE node_id = ?",
                    (root, nid_i),
                )
            last_id = nid_i
        conn.commit()


def materialize_eclasses_and_duplicates(
    conn: sqlite3.Connection,
    batch_size: int = 500,
    max_bucket_size: int = 64,
) -> Tuple[int, int, int]:
    compress_all_parents(conn, batch_size=batch_size)
    rcur = conn.cursor()
    mcur = conn.cursor()
    wcur = conn.cursor()

    wcur.execute("DELETE FROM dag_eclasses")
    wcur.execute("DELETE FROM dag_duplicate_candidates")
    conn.commit()

    eclass_count = 0
    last_root = 0
    while True:
        roots = rcur.execute(
            "SELECT DISTINCT parent_id FROM dag_egraph_nodes WHERE parent_id > ? ORDER BY parent_id LIMIT ?",
            (last_root, batch_size),
        ).fetchmany(batch_size)
        if not roots:
            break
        for (root_val,) in roots:
            root_id = int(root_val)
            last_root = root_id
            h = hashlib.sha256()
            first = True
            best_rep: Optional[str] = None
            count = 0
            mcur.execute(
                "SELECT digest, sexp FROM dag_egraph_nodes WHERE parent_id = ? ORDER BY digest",
                (root_id,),
            )
            while True:
                chunk = mcur.fetchmany(batch_size)
                if not chunk:
                    break
                for dig, sexp in chunk:
                    dig_s = str(dig)
                    sexp_s = str(sexp)
                    if not first:
                        h.update(b"|")
                    h.update(dig_s.encode("utf-8"))
                    first = False
                    if best_rep is None or (len(sexp_s), sexp_s) < (
                        len(best_rep),
                        best_rep,
                    ):
                        best_rep = sexp_s
                    count += 1
            eclass_id = "ec_" + h.hexdigest()[:32]
            wcur.execute(
                "INSERT INTO dag_eclasses (root_id, eclass_id, canonical_rep, member_count) VALUES (?, ?, ?, ?)",
                (root_id, eclass_id, best_rep or "", count),
            )
            eclass_count += 1
        conn.commit()

    # Stream rules grouped by (lhs_eclass_id, rhs_eclass_id) with hard bucket cap
    qcur = conn.cursor()
    ecur = conn.cursor()
    qcur.execute(
        """
        SELECT
          r.decl_name,
          ln.node_id,
          rn.node_id,
          le.eclass_id,
          re.eclass_id
        FROM dag_eq_rules r
        JOIN dag_egraph_nodes ln ON ln.digest = r.lhs_digest
        JOIN dag_egraph_nodes rn ON rn.digest = r.rhs_digest
        JOIN dag_eclasses le ON le.root_id = ln.parent_id
        JOIN dag_eclasses re ON re.root_id = rn.parent_id
        ORDER BY le.eclass_id, re.eclass_id, r.decl_name
        """
    )

    dup_rows = 0
    skipped_oversized = 0
    pending_inserts = 0
    cur_pair: Optional[Tuple[str, str]] = None
    bucket_decls: List[Tuple[str, int, int]] = []
    bucket_overflow = False

    def flush_bucket(
        pair: Optional[Tuple[str, str]],
        items: List[Tuple[str, int, int]],
        overflowed: bool,
    ) -> None:
        nonlocal dup_rows, skipped_oversized, pending_inserts
        if overflowed:
            skipped_oversized += 1
        if pair is None or len(items) < 2:
            return
        lhs_ec, rhs_ec = pair
        for decl_name, lid, rid in items:
            chain = (
                db_explain(ecur, lid, rid, batch_size=batch_size)
                if lhs_ec == rhs_ec
                else []
            )
            chain_json = json.dumps(chain, separators=(",", ":"))
            for dup_name, _, _ in items:
                if dup_name != decl_name:
                    wcur.execute(
                        """
                        INSERT INTO dag_duplicate_candidates (
                          decl_name, dup_decl_name, lhs_eclass_id, rhs_eclass_id,
                          rewrite_chain_json, proof_anchor_status
                        ) VALUES (?, ?, ?, ?, ?, 'candidate_requires_kernel_check')
                        """,
                        (decl_name, dup_name, lhs_ec, rhs_ec, chain_json),
                    )
                    dup_rows += 1
                    pending_inserts += 1
                    if pending_inserts >= batch_size:
                        conn.commit()
                        pending_inserts = 0

    while True:
        chunk = qcur.fetchmany(batch_size)
        if not chunk:
            break
        for decl_name, lid, rid, lhs_ec, rhs_ec in chunk:
            pair = (str(lhs_ec), str(rhs_ec))
            if cur_pair is not None and pair != cur_pair:
                flush_bucket(cur_pair, bucket_decls, bucket_overflow)
                bucket_decls = []
                bucket_overflow = False
            cur_pair = pair
            if len(bucket_decls) < max_bucket_size:
                bucket_decls.append((str(decl_name), int(lid), int(rid)))
            else:
                bucket_overflow = True
    flush_bucket(cur_pair, bucket_decls, bucket_overflow)
    conn.commit()
    return eclass_count, dup_rows, skipped_oversized


def stream_export_kernel_pairs(
    conn: sqlite3.Connection,
    pairs_path: Path,
    batch_size: int = 500,
) -> int:
    pairs_path.parent.mkdir(parents=True, exist_ok=True)
    rcur = conn.cursor()
    rcur.execute(
        """
        SELECT DISTINCT decl_name, dup_decl_name
        FROM dag_duplicate_candidates
        WHERE decl_name < dup_decl_name
        ORDER BY decl_name, dup_decl_name
        """
    )
    written = 0
    with pairs_path.open("w", encoding="utf-8") as fh:
        while True:
            chunk = rcur.fetchmany(batch_size)
            if not chunk:
                break
            for src, dst in chunk:
                obj = {"sourceDecl": str(src), "targetDecl": str(dst)}
                fh.write(json.dumps(obj, separators=(",", ":")) + "\n")
                written += 1
    return written


_EXPECTED_CERTIFICATE_KIND = "lean_kernel_equivalence"
_EXPECTED_AUTHORITY = "Lean.Meta.isDefEq"
_TIER_BY_MODE = {
    "type": "lean_kernel_type_defeq",
    "value": "lean_kernel_value_defeq",
    "type-and-value": "lean_kernel_type_and_value_defeq",
}


def apply_kernel_certificates(
    conn: sqlite3.Connection,
    cert_path: Path,
) -> Tuple[int, int]:
    """Apply locally produced Lean certificates atomically to candidate pairs."""
    cur = conn.cursor()
    verified_count = 0
    rejected_count = 0
    seen_pairs: set[Tuple[str, str]] = set()

    conn.execute("SAVEPOINT apply_lean_certificates")
    try:
        with cert_path.open("r", encoding="utf-8") as fh:
            for line_no, raw in enumerate(fh, 1):
                line = raw.strip()
                if not line:
                    continue
                try:
                    row = json.loads(line)
                except json.JSONDecodeError as exc:
                    raise ValueError(
                        f"Malformed JSON in kernel certificate at line {line_no}: {exc}"
                    ) from exc
                if not isinstance(row, dict):
                    raise ValueError(
                        f"Expected JSON object in kernel certificate at line {line_no}"
                    )
                src = row.get("sourceDecl")
                dst = row.get("targetDecl")
                verified = row.get("leanVerified")
                authority = row.get("proofAuthority")
                checker = row.get("checker")
                cert_kind = row.get("certificateKind")
                tier = row.get("verificationTier")
                mode = row.get("mode")
                source_found = row.get("sourceFound")
                target_found = row.get("targetFound")
                source_has_value = row.get("sourceHasValue")
                target_has_value = row.get("targetHasValue")
                type_defeq = row.get("kernelTypeDefEq")
                value_defeq = row.get("kernelValueDefEq")
                safe_for_auto_rewrite = row.get("safeForAutoRewrite")
                certificate_hash = row.get("certificateHash")
                if not isinstance(src, str) or not src.strip() or src != src.strip():
                    raise ValueError(
                        f"Missing or invalid sourceDecl in kernel certificate at line {line_no}"
                    )
                if not isinstance(dst, str) or not dst.strip() or dst != dst.strip():
                    raise ValueError(
                        f"Missing or invalid targetDecl in kernel certificate at line {line_no}"
                    )
                if src == dst:
                    raise ValueError(
                        f"Self-referential sourceDecl == targetDecl in kernel certificate at line {line_no}"
                    )
                pair_key = (src, dst) if src < dst else (dst, src)
                if pair_key in seen_pairs:
                    raise ValueError(
                        f"Duplicate unordered candidate pair in kernel certificate at line {line_no}"
                    )
                seen_pairs.add(pair_key)

                if authority != _EXPECTED_AUTHORITY or checker != _EXPECTED_AUTHORITY:
                    raise ValueError(
                        f"Untrusted checker provenance in kernel certificate at line {line_no}"
                    )
                if cert_kind != _EXPECTED_CERTIFICATE_KIND:
                    raise ValueError(
                        f"Missing or invalid certificateKind in kernel certificate at line {line_no}"
                    )
                if not isinstance(mode, str) or mode not in _TIER_BY_MODE:
                    raise ValueError(
                        f"Invalid verification mode in kernel certificate at line {line_no}"
                    )
                if tier != _TIER_BY_MODE[mode]:
                    raise ValueError(
                        f"Mismatched verificationTier in kernel certificate at line {line_no}"
                    )
                for field_name, val in (
                    ("sourceFound", source_found),
                    ("targetFound", target_found),
                    ("sourceHasValue", source_has_value),
                    ("targetHasValue", target_has_value),
                    ("kernelTypeDefEq", type_defeq),
                    ("kernelValueDefEq", value_defeq),
                    ("leanVerified", verified),
                    ("safeForAutoRewrite", safe_for_auto_rewrite),
                ):
                    if not isinstance(val, bool):
                        raise ValueError(
                            f"Missing or non-bool {field_name} in kernel certificate at line {line_no}"
                        )
                if not source_found and source_has_value:
                    raise ValueError(
                        f"Missing sourceDecl cannot have sourceHasValue=true at line {line_no}"
                    )
                if not target_found and target_has_value:
                    raise ValueError(
                        f"Missing targetDecl cannot have targetHasValue=true at line {line_no}"
                    )
                if (not source_found or not target_found) and (
                    verified or type_defeq or value_defeq or safe_for_auto_rewrite
                ):
                    raise ValueError(
                        f"Unresolved declaration cannot be verified or defeq at line {line_no}"
                    )
                expected_verified = (
                    type_defeq if mode == "type" else
                    value_defeq if mode == "value" else
                    type_defeq and value_defeq
                )
                if verified != expected_verified:
                    raise ValueError(f"Inconsistent verification result at line {line_no}")
                expected_safe = (
                    False
                    if mode == "type"
                    else (
                        type_defeq
                        and value_defeq
                        and source_has_value
                        and target_has_value
                    )
                )
                if safe_for_auto_rewrite != expected_safe:
                    raise ValueError(
                        f"Inconsistent safeForAutoRewrite in kernel certificate at line {line_no}"
                    )
                hash_payload = (
                    f"lean-kernel-equivalence|{src}|{dst}|{mode}|"
                    f"{str(type_defeq).lower()}|{str(value_defeq).lower()}|{str(verified).lower()}"
                )
                expected_hash = "lean-kernel-hash:" + hashlib.sha256(
                    hash_payload.encode("utf-8")
                ).hexdigest()
                if not isinstance(certificate_hash, str) or certificate_hash != expected_hash:
                    raise ValueError(f"Invalid certificate hash at line {line_no}")

                status = "kernel_verified" if verified else "kernel_rejected"
                cur.execute(
                    """
                    UPDATE dag_duplicate_candidates
                    SET proof_anchor_status = ?
                    WHERE ((decl_name = ? AND dup_decl_name = ?)
                       OR (decl_name = ? AND dup_decl_name = ?))
                      AND proof_anchor_status = 'candidate_requires_kernel_check'
                    """,
                    (status, src, dst, dst, src),
                )
                if cur.rowcount == 0:
                    raise ValueError(
                        f"Kernel certificate has no pending candidate pair at line {line_no}"
                    )
                if verified:
                    verified_count += 1
                else:
                    rejected_count += 1
        conn.execute("RELEASE apply_lean_certificates")
    except Exception:
        conn.execute("ROLLBACK TO apply_lean_certificates")
        conn.execute("RELEASE apply_lean_certificates")
        raise
    conn.commit()
    return verified_count, rejected_count


def verify_candidates_with_lean(
    conn: sqlite3.Connection,
    imports: str,
    mode: str,
    batch_size: int = 500,
) -> Tuple[int, int, int]:
    """Run the Lean checker directly; never promote an externally supplied JSON claim."""
    if mode not in ("type", "value", "type-and-value"):
        raise ValueError(f"unsupported Lean verification mode: {mode}")
    repo_root = Path(__file__).resolve().parents[2]
    with tempfile.TemporaryDirectory(prefix="dag-kernel-verify-") as temp_dir:
        pairs = Path(temp_dir) / "pairs.jsonl"
        certs = Path(temp_dir) / "certificates.jsonl"
        pair_count = stream_export_kernel_pairs(conn, pairs, batch_size=batch_size)
        if pair_count == 0:
            return 0, 0, 0
        command = [
            "lake", "env", "lean", "--run", "lean/DAG/KernelEquivalenceExport.lean",
            imports, str(pairs), str(certs), "--mode", mode,
        ]
        completed = subprocess.run(command, cwd=repo_root, check=False)
        if completed.returncode != 0:
            raise RuntimeError(
                f"Lean kernel equivalence exporter failed with exit code {completed.returncode}"
            )
        verified, rejected = apply_kernel_certificates(conn, certs)
        if verified + rejected != pair_count:
            raise RuntimeError(
                f"Lean certificate count mismatch: pairs={pair_count}, "
                f"certificates={verified + rejected}"
            )
        return pair_count, verified, rejected


def stream_export_jsonl(
    conn: sqlite3.Connection,
    out_path: Path,
    batch_size: int = 500,
    max_dups_per_row: int = 64,
) -> int:
    out_path.parent.mkdir(parents=True, exist_ok=True)
    rcur = conn.cursor()
    dcur = conn.cursor()
    ecur = conn.cursor()
    rcur.execute(
        """
        SELECT
          r.decl_key,
          r.decl_name,
          r.module_name,
          r.kind,
          r.binder_count,
          r.hyp_count,
          r.fuel_exhausted,
          r.lhs_digest,
          r.rhs_digest,
          ln.node_id,
          rn.node_id,
          le.eclass_id,
          re.eclass_id,
          le.canonical_rep,
          re.canonical_rep,
          r.proof_anchor_status
        FROM dag_eq_rules r
        JOIN dag_egraph_nodes ln ON ln.digest = r.lhs_digest
        JOIN dag_egraph_nodes rn ON rn.digest = r.rhs_digest
        JOIN dag_eclasses le ON le.root_id = ln.parent_id
        JOIN dag_eclasses re ON re.root_id = rn.parent_id
        ORDER BY r.decl_name
        """
    )
    written = 0
    with out_path.open("w", encoding="utf-8") as fh:
        while True:
            chunk = rcur.fetchmany(batch_size)
            if not chunk:
                break
            for (
                decl_key,
                decl_name,
                module_name,
                kind,
                binder_count,
                hyp_count,
                fuel_exhausted,
                lhs_digest,
                rhs_digest,
                lid,
                rid,
                lhs_ec,
                rhs_ec,
                can_lhs,
                can_rhs,
                status,
            ) in chunk:
                dups: List[str] = []
                dup_status: Dict[str, str] = {}
                dcur.execute(
                    "SELECT dup_decl_name, proof_anchor_status FROM dag_duplicate_candidates "
                    "WHERE decl_name = ? ORDER BY dup_decl_name LIMIT ?",
                    (decl_name, max_dups_per_row),
                )
                while True:
                    dchunk = dcur.fetchmany(batch_size)
                    if not dchunk:
                        break
                    for dup_name, pair_status in dchunk:
                        dup_name_s = str(dup_name)
                        dups.append(dup_name_s)
                        dup_status[dup_name_s] = str(pair_status)
                chain = (
                    db_explain(ecur, int(lid), int(rid), batch_size=batch_size)
                    if str(lhs_ec) == str(rhs_ec)
                    else []
                )
                obj = {
                    "declKey": decl_key,
                    "declName": decl_name,
                    "moduleName": module_name,
                    "kind": kind,
                    "binderCount": binder_count,
                    "hypCount": hyp_count,
                    "fuelExhausted": bool(fuel_exhausted),
                    "lhs_digest": lhs_digest,
                    "rhs_digest": rhs_digest,
                    "lhs_eclass_id": lhs_ec,
                    "rhs_eclass_id": rhs_ec,
                    "canonical_lhs": can_lhs,
                    "canonical_rhs": can_rhs,
                    "duplicate_decls": dups,
                    "duplicate_candidate_status": dup_status,
                    "rewrite_chain": chain,
                    "proof_anchor_status": status,
                }
                fh.write(json.dumps(obj, separators=(",", ":")) + "\n")
                written += 1
    return written


def run_self_test() -> int:
    synthetic = [
        {
            "declKey": "d_001",
            "declName": "Test.mul_one_left",
            "moduleName": "Test",
            "kind": "eq",
            "binderCount": 1,
            "hypCount": 0,
            "lhsDigest": "dig_mul_one_x",
            "rhsDigest": "dig_x",
            "lhsSExp": "(mul one (var 0))",
            "rhsSExp": "(var 0)",
            "openTerm": False,
            "fuelExhausted": False,
            "isTrivialHashEq": False,
        },
        {
            "declKey": "d_002",
            "declName": "Test.mul_one_left_dup",
            "moduleName": "Test",
            "kind": "eq",
            "binderCount": 1,
            "hypCount": 0,
            "lhsDigest": "dig_mul_one_x",
            "rhsDigest": "dig_x",
            "lhsSExp": "(mul one (var 0))",
            "rhsSExp": "(var 0)",
            "openTerm": False,
            "fuelExhausted": False,
            "isTrivialHashEq": False,
        },
        {
            "declKey": "d_003",
            "declName": "Test.ground_a_eq_b",
            "moduleName": "Test",
            "kind": "eq",
            "binderCount": 0,
            "hypCount": 0,
            "lhsDigest": "dig_ga",
            "rhsDigest": "dig_gb",
            "lhsSExp": "(f (mul one alpha))",
            "rhsSExp": "(f alpha)",
            "openTerm": False,
            "fuelExhausted": False,
            "isTrivialHashEq": False,
        },
        {
            "declKey": "d_004",
            "declName": "Test.ground_b_eq_c",
            "moduleName": "Test",
            "kind": "eq",
            "binderCount": 0,
            "hypCount": 0,
            "lhsDigest": "dig_gb",
            "rhsDigest": "dig_gc",
            "lhsSExp": "(f alpha)",
            "rhsSExp": "beta",
            "openTerm": False,
            "fuelExhausted": False,
            "isTrivialHashEq": False,
        },
    ]
    with tempfile.TemporaryDirectory() as tmpdir:
        tmp = Path(tmpdir)
        in_jsonl = tmp / "rules.jsonl"
        db_path = tmp / "egraph.sqlite"
        out_jsonl = tmp / "enriched.jsonl"
        with in_jsonl.open("w", encoding="utf-8") as fh:
            for row in synthetic:
                fh.write(json.dumps(row) + "\n")

        conn = init_db(db_path)
        try:
            with in_jsonl.open("r", encoding="utf-8") as fh:
                n_rules, n_unions = ingest_stream(conn, fh, batch_size=2)
            assert n_rules == 4, f"expected 4 rules, got {n_rules}"
            assert n_unions == 2, f"expected 2 closed ground unions, got {n_unions}"
            n_ec, n_dups, skipped = materialize_eclasses_and_duplicates(
                conn, batch_size=2, max_bucket_size=64
            )
            assert n_ec == 3, f"expected 3 eclasses (open lhs, open rhs, merged ground), got {n_ec}"
            assert n_dups == 4, f"expected 4 directed dup rows, got {n_dups}"
            assert skipped == 0
            n_out = stream_export_jsonl(conn, out_jsonl, batch_size=2)
            assert n_out == 4, f"expected 4 exported rows, got {n_out}"
            pairs_jsonl = tmp / "pairs.jsonl"
            certs_jsonl = tmp / "certs.jsonl"
            n_pairs = stream_export_kernel_pairs(conn, pairs_jsonl, batch_size=2)
            assert n_pairs == 2, f"expected 2 canonical unordered pairs, got {n_pairs}"
            pair_rows = [
                json.loads(line)
                for line in pairs_jsonl.read_text(encoding="utf-8").splitlines()
                if line.strip()
            ]
            assert all(r["sourceDecl"] < r["targetDecl"] for r in pair_rows)
            with certs_jsonl.open("w", encoding="utf-8") as cfh:
                for idx, pr in enumerate(pair_rows):
                    type_defeq = True
                    value_defeq = idx == 0
                    verified = type_defeq and value_defeq
                    mode = "type-and-value"
                    payload = (
                        f"lean-kernel-equivalence|{pr['sourceDecl']}|{pr['targetDecl']}|{mode}|"
                        f"{str(type_defeq).lower()}|{str(value_defeq).lower()}|{str(verified).lower()}"
                    )
                    cfh.write(
                        json.dumps(
                            {
                                "sourceDecl": pr["sourceDecl"],
                                "targetDecl": pr["targetDecl"],
                                "mode": mode,
                                "sourceFound": True,
                                "targetFound": True,
                                "kernelTypeDefEq": type_defeq,
                                "kernelValueDefEq": value_defeq,
                                "sourceHasValue": True,
                                "targetHasValue": True,
                                "leanVerified": verified,
                                "safeForAutoRewrite": verified,
                                "certificateKind": "lean_kernel_equivalence",
                                "verificationTier": "lean_kernel_type_and_value_defeq",
                                "proofAuthority": "Lean.Meta.isDefEq",
                                "checker": "Lean.Meta.isDefEq",
                                "certificateHash": "lean-kernel-hash:" + hashlib.sha256(payload.encode("utf-8")).hexdigest(),
                            }
                        )
                        + "\n"
                    )
            n_ver, n_rej = apply_kernel_certificates(conn, certs_jsonl)
            assert (n_ver, n_rej) == (1, 1), f"expected (1, 1) cert counts, got {(n_ver, n_rej)}"
            stream_export_jsonl(conn, out_jsonl, batch_size=2)
            statuses = sorted(
                r[0]
                for r in conn.execute("SELECT proof_anchor_status FROM dag_duplicate_candidates")
            )
            assert statuses == [
                "kernel_rejected",
                "kernel_rejected",
                "kernel_verified",
                "kernel_verified",
            ], f"unexpected statuses after cert apply: {statuses}"
            # Corrupt input must not alias distinct terms under one digest.
            try:
                ensure_node(conn.cursor(), "dig_ga", "(different term)")
            except ValueError:
                pass
            else:
                raise AssertionError("inconsistent digest/S-expression pair was accepted")
        finally:
            conn.close()

        rows = {
            json.loads(line)["declName"]: json.loads(line)
            for line in out_jsonl.read_text(encoding="utf-8").splitlines()
            if line.strip()
        }
        assert "Test.mul_one_left_dup" in rows["Test.mul_one_left"]["duplicate_decls"]
        # Quantified rule (binderCount=1) must NOT cross-type union LHS and RHS:
        assert rows["Test.mul_one_left"]["lhs_eclass_id"] != rows["Test.mul_one_left"]["rhs_eclass_id"]
        assert rows["Test.ground_a_eq_b"]["canonical_lhs"] == "beta"
        assert (
            rows["Test.ground_a_eq_b"]["lhs_eclass_id"]
            == rows["Test.ground_b_eq_c"]["rhs_eclass_id"]
        )
        assert (
            rows["Test.ground_a_eq_b"]["proof_anchor_status"]
            == "candidate_requires_kernel_check"
        )
        assert len(rows["Test.ground_a_eq_b"]["rewrite_chain"]) >= 1
        assert rows["Test.ground_a_eq_b"]["duplicate_candidate_status"]["Test.ground_b_eq_c"] == "kernel_verified"
    print("self-test OK (streaming SQLite WAL): 11/11 checks passed")
    return 0


def main(argv: Optional[Sequence[str]] = None) -> int:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--in", dest="in_path", help="Input JSONL path or '-' for stdin")
    parser.add_argument("--db", dest="db_path", help="SQLite WAL database path")
    parser.add_argument("--out", dest="out_path", help="Optional streamed enriched JSONL path")
    parser.add_argument(
        "--emit-kernel-pairs",
        dest="kernel_pairs_path",
        help="Optional streamed candidate pair JSONL for DAG.KernelEquivalenceExport",
    )
    parser.add_argument(
        "--verify-kernel",
        action="store_true",
        help="Run DAG.KernelEquivalenceExport locally on candidate pairs and apply its certificates",
    )
    parser.add_argument(
        "--kernel-imports",
        default="InfoGeometry.All",
        help="Comma-separated Lean modules loaded by the kernel equivalence verifier",
    )
    parser.add_argument(
        "--kernel-mode",
        choices=("type", "value", "type-and-value"),
        default="type-and-value",
        help="Definitional-equality checks required for promotion",
    )
    parser.add_argument("--batch-size", type=int, default=500, help="SQLite batch size")
    parser.add_argument(
        "--max-bucket-size",
        type=int,
        default=64,
        help="Cap per (lhs_eclass, rhs_eclass) bucket to prevent quadratic explosion",
    )
    parser.add_argument("--self-test", action="store_true", help="Run SQLite WAL self-test")
    args = parser.parse_args(argv)

    if args.self_test:
        return run_self_test()

    if not args.db_path or (not args.in_path and not args.verify_kernel):
        parser.error("--db and --in are required unless --self-test is given")
    if args.batch_size <= 0 or args.max_bucket_size <= 0:
        parser.error("--batch-size and --max-bucket-size must be positive")
    if args.verify_kernel and not args.in_path:
        parser.error("--verify-kernel requires --in so candidates are generated from this input")

    n_rules = 0
    n_unions = 0
    n_ec = 0
    n_dups = 0
    skipped = 0
    n_out = 0
    n_pairs = 0
    n_cert_verified = 0
    n_cert_rejected = 0

    conn = init_db(Path(args.db_path))
    try:
        if args.in_path:
            if args.in_path == "-":
                n_rules, n_unions = ingest_stream(conn, sys.stdin, batch_size=args.batch_size)
            else:
                with Path(args.in_path).open("r", encoding="utf-8") as fh:
                    n_rules, n_unions = ingest_stream(conn, fh, batch_size=args.batch_size)
            n_ec, n_dups, skipped = materialize_eclasses_and_duplicates(
                conn, batch_size=args.batch_size, max_bucket_size=args.max_bucket_size
            )
        if args.verify_kernel:
            n_pairs, n_cert_verified, n_cert_rejected = verify_candidates_with_lean(
                conn, args.kernel_imports, args.kernel_mode, batch_size=args.batch_size
            )
        if args.kernel_pairs_path:
            n_pairs = stream_export_kernel_pairs(
                conn, Path(args.kernel_pairs_path), batch_size=args.batch_size
            )
        if args.out_path:
            n_out = stream_export_jsonl(
                conn,
                Path(args.out_path),
                batch_size=args.batch_size,
                max_dups_per_row=args.max_bucket_size,
            )
    finally:
        conn.close()

    print(
        f"streamed_rules={n_rules} unioned_edges={n_unions} eclasses={n_ec} "
        f"duplicate_pairs={n_dups} skipped_oversized_buckets={skipped} "
        f"kernel_pairs={n_pairs} kernel_verified={n_cert_verified} kernel_rejected={n_cert_rejected} "
        f"exported={n_out} db={args.db_path}"
    )
    return 0


if __name__ == "__main__":
    sys.exit(main())
