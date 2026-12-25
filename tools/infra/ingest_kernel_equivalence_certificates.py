#!/usr/bin/env python3
"""Materialize Lean kernel-equivalence certificates as Arango edge documents.

This script is deliberately separate from candidate generation.  It consumes
JSONL rows emitted by ``lean/DAG/KernelEquivalenceExport.lean`` and creates a
certificate edge layer.  It does not infer equivalence from hashes, vectors, or
RDF topology; it only mirrors Lean/kernel certificate rows into graph form.
"""

from __future__ import annotations

import argparse
import hashlib
import subprocess
import sys
from pathlib import Path
from typing import Any, Iterable

ROOT = Path(__file__).resolve().parents[2]
_SRC = ROOT / "src"
if str(_SRC) not in sys.path:
    sys.path.insert(0, str(_SRC))
if str(ROOT) not in sys.path:
    sys.path.insert(0, str(ROOT))

from igf.common.json_io import iter_jsonl, write_jsonl
from tools.infra.arango_env import (
    arango_database,
    arango_endpoint,
    arango_password,
    arango_username,
    load_repo_arango_env,
)
from tools.infra.arango_raw_infotree_ingest import (
    ArangoTarget,
    CollectionSpec,
    collection_count,
    create_collection,
    ensure_database,
    ensure_index,
    import_rows,
    list_collections,
    truncate_collection,
)


DEFAULT_CERTS = Path("artifacts/expr-graph/translation-candidates/lean-kernel-equivalence.jsonl")
DEFAULT_OUTPUT = Path("artifacts/expr-graph/wire-topology/ig_kernel_equivalence_edges.jsonl")
DEFAULT_EDGE_COLLECTION = "ig_kernel_equivalence_edges"
DEFAULT_DECL_COLLECTION = "ig_decl_topologies"

INDEX_SPECS: list[list[str]] = [
    ["kind"],
    ["status"],
    ["mode"],
    ["sourceDecl"],
    ["targetDecl"],
    ["verificationTier"],
    ["proofAuthority"],
    ["leanVerified"],
    ["kernelTypeDefEq"],
    ["kernelValueDefEq"],
    ["safeForAutoRewrite"],
    ["graphUse"],
    ["candidatePairHash"],
    ["certificateHash"],
    ["_from", "kind"],
    ["_to", "kind"],
]


from igf.common.hashing import prefixed_hash as stable_hash, stable_key


def decl_ref(decl: str, *, decl_collection: str) -> str:
    return f"{decl_collection}/{stable_key('topo', decl)}"


def bool_field(row: dict[str, Any], field: str) -> bool:
    return bool(row.get(field, False))


def certificate_tags(row: dict[str, Any]) -> list[str]:
    tags: list[str] = []
    if bool_field(row, "kernelTypeDefEq"):
        tags.append("kernel_type_defeq")
    if bool_field(row, "kernelValueDefEq"):
        tags.append("kernel_value_defeq")
    if bool_field(row, "leanVerified"):
        tags.append("lean_verified")
    else:
        tags.append("kernel_rejected")
    if bool_field(row, "safeForAutoRewrite"):
        tags.append("rewrite_safe")
    else:
        tags.append("rewrite_not_authorized")
    return tags


def graph_use(row: dict[str, Any]) -> str:
    if bool_field(row, "safeForAutoRewrite"):
        return "rewrite-safe-scc"
    if bool_field(row, "leanVerified"):
        return "verified-equivalence-only"
    return "rejected-candidate"


def certificate_status(row: dict[str, Any]) -> str:
    if bool_field(row, "safeForAutoRewrite"):
        return "rewrite_safe"
    if bool_field(row, "leanVerified"):
        return "verified_not_rewrite_safe"
    return "rejected"


_EXPECTED_AUTHORITY = "Lean.Meta.isDefEq"
_EXPECTED_CERTIFICATE_KIND = "lean_kernel_equivalence"
_TIER_BY_MODE = {
    "type": "lean_kernel_type_defeq",
    "value": "lean_kernel_value_defeq",
    "type-and-value": "lean_kernel_type_and_value_defeq",
}


def _require_bool(row: dict[str, Any], field: str) -> bool:
    val = row.get(field)
    if not isinstance(val, bool):
        raise ValueError(f"kernel certificate row missing or non-bool {field}")
    return val


def normalize_certificate_edge(
    row: dict[str, Any],
    *,
    edge_collection: str = DEFAULT_EDGE_COLLECTION,
    decl_collection: str = DEFAULT_DECL_COLLECTION,
    certificate_file: str = "",
) -> dict[str, Any]:
    if not isinstance(row, dict):
        raise ValueError("kernel certificate row must be a JSON object")

    source = row.get("sourceDecl")
    target = row.get("targetDecl")
    if (
        not isinstance(source, str)
        or not source.strip()
        or source != source.strip()
        or not isinstance(target, str)
        or not target.strip()
        or target != target.strip()
    ):
        raise ValueError("kernel certificate row is missing or has invalid sourceDecl/targetDecl")
    if source == target:
        raise ValueError("kernel certificate row has identical sourceDecl/targetDecl")

    mode = row.get("mode")
    if not isinstance(mode, str) or mode not in _TIER_BY_MODE:
        raise ValueError(f"kernel certificate row has invalid mode: {mode!r}")

    cert_kind = row.get("certificateKind")
    if cert_kind != _EXPECTED_CERTIFICATE_KIND:
        raise ValueError(f"kernel certificate row has invalid certificateKind: {cert_kind!r}")

    verification_tier = row.get("verificationTier")
    if verification_tier != _TIER_BY_MODE[mode]:
        raise ValueError(
            f"kernel certificate row verificationTier {verification_tier!r} does not match mode {mode!r}"
        )

    proof_authority = row.get("proofAuthority")
    checker = row.get("checker")
    if proof_authority != _EXPECTED_AUTHORITY or checker != _EXPECTED_AUTHORITY:
        raise ValueError("kernel certificate row has untrusted proofAuthority/checker provenance")

    source_found = _require_bool(row, "sourceFound")
    target_found = _require_bool(row, "targetFound")
    source_has_value = _require_bool(row, "sourceHasValue")
    target_has_value = _require_bool(row, "targetHasValue")
    type_defeq = _require_bool(row, "kernelTypeDefEq")
    value_defeq = _require_bool(row, "kernelValueDefEq")
    lean_verified = _require_bool(row, "leanVerified")
    safe_for_auto_rewrite = _require_bool(row, "safeForAutoRewrite")

    if not source_found and source_has_value:
        raise ValueError("kernel certificate row has sourceHasValue=true with sourceFound=false")
    if not target_found and target_has_value:
        raise ValueError("kernel certificate row has targetHasValue=true with targetFound=false")
    if (not source_found or not target_found) and (
        lean_verified or type_defeq or value_defeq or safe_for_auto_rewrite
    ):
        raise ValueError("kernel certificate row claims verification/defeq for missing declaration")

    expected_verified = (
        type_defeq if mode == "type" else
        value_defeq if mode == "value" else
        type_defeq and value_defeq
    )
    if lean_verified != expected_verified:
        raise ValueError("kernel certificate row leanVerified is inconsistent with defeq fields")

    expected_safe = (
        False
        if mode == "type"
        else (type_defeq and value_defeq and source_has_value and target_has_value)
    )
    if safe_for_auto_rewrite != expected_safe:
        raise ValueError("kernel certificate row safeForAutoRewrite is inconsistent with mode/defeq/values")

    cert_hash = row.get("certificateHash")
    hash_payload = (
        f"lean-kernel-equivalence|{source}|{target}|{mode}|"
        f"{str(type_defeq).lower()}|{str(value_defeq).lower()}|{str(lean_verified).lower()}"
    )
    expected_hash = "lean-kernel-hash:" + hashlib.sha256(hash_payload.encode("utf-8")).hexdigest()
    if not isinstance(cert_hash, str) or cert_hash != expected_hash:
        raise ValueError("kernel certificate row is missing or has invalid certificateHash")

    pair_hash = stable_hash("kernel-equivalence-pair", source, target, mode)
    status = certificate_status(row)

    return {
        "_key": stable_key("kec", source, target, mode, cert_hash),
        "_from": decl_ref(source, decl_collection=decl_collection),
        "_to": decl_ref(target, decl_collection=decl_collection),
        "kind": "kernel_equivalence_certificate",
        "status": status,
        "sourceDecl": source,
        "targetDecl": target,
        "mode": mode,
        "sourceFound": source_found,
        "targetFound": target_found,
        "sourceKind": str(row.get("sourceKind", "") or ""),
        "targetKind": str(row.get("targetKind", "") or ""),
        "sameKind": bool_field(row, "sameKind"),
        "kernelTypeDefEq": type_defeq,
        "kernelValueDefEq": value_defeq,
        "sourceHasValue": source_has_value,
        "targetHasValue": target_has_value,
        "leanVerified": lean_verified,
        "safeForAutoRewrite": safe_for_auto_rewrite,
        "verificationTier": verification_tier,
        "proofAuthority": proof_authority,
        "checker": checker,
        "certificateKind": cert_kind,
        "certificateHash": cert_hash,
        "candidatePairHash": pair_hash,
        "certificateFile": certificate_file,
        "tags": certificate_tags(row),
        "graphUse": graph_use(row),
        "error": str(row.get("error", "") or ""),
        "edgeCollection": edge_collection,
    }


def materialize_edges(
    certs_path: Path,
    *,
    edge_collection: str = DEFAULT_EDGE_COLLECTION,
    decl_collection: str = DEFAULT_DECL_COLLECTION,
    certificate_file: str | None = None,
) -> list[dict[str, Any]]:
    cert_file = certificate_file if certificate_file is not None else str(certs_path)
    return [
        normalize_certificate_edge(
            row,
            edge_collection=edge_collection,
            decl_collection=decl_collection,
            certificate_file=cert_file,
        )
        for row in iter_jsonl(certs_path)
    ]


def ensure_certificate_collection(target: ArangoTarget, *, edge_collection: str, truncate: bool) -> dict[str, Any]:
    ensure_database(target)
    existing = list_collections(target)
    report: dict[str, Any] = {"created": False, "existing": edge_collection in existing, "truncated": False}
    if edge_collection not in existing:
        create_collection(target, CollectionSpec(edge_collection, edge=True))
        report["created"] = True
    if truncate:
        truncate_collection(target, edge_collection)
        report["truncated"] = True
    return report


def ensure_certificate_indexes(target: ArangoTarget, *, edge_collection: str) -> list[dict[str, Any]]:
    report: list[dict[str, Any]] = []
    for fields in INDEX_SPECS:
        result = ensure_index(target, edge_collection, fields)
        report.append(
            {
                "fields": fields,
                "error": bool(result.get("error")) if isinstance(result, dict) else False,
                "id": result.get("id") if isinstance(result, dict) else None,
                "isNewlyCreated": result.get("isNewlyCreated") if isinstance(result, dict) else None,
            }
        )
    return report


def ingest_edges(
    rows: list[dict[str, Any]],
    target: ArangoTarget,
    *,
    edge_collection: str,
    truncate: bool,
    skip_indexes: bool,
    batch_size: int,
) -> dict[str, Any]:
    report: dict[str, Any] = {
        "schema": "info_geometry.kernel_equivalence_certificates.v1",
        "truth_boundary": "Lean.Meta.isDefEq certificate rows only; no vector/hash promotion",
        "edge_collection": edge_collection,
        "collections": ensure_certificate_collection(target, edge_collection=edge_collection, truncate=truncate),
        "imports": import_rows(target, edge_collection, rows, batch_size=batch_size),
    }
    if not skip_indexes:
        report["indexes"] = ensure_certificate_indexes(target, edge_collection=edge_collection)
    report["live_count"] = collection_count(target, edge_collection)
    return report


def parse_args() -> argparse.Namespace:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--certs", type=Path, default=DEFAULT_CERTS)
    parser.add_argument("--jsonl-out", type=Path, default=DEFAULT_OUTPUT)
    parser.add_argument("--report-out", type=Path, default=Path("artifacts/expr-graph/translation-candidates/kernel_equivalence_ingest_report.json"))
    parser.add_argument("--edge-collection", default=DEFAULT_EDGE_COLLECTION)
    parser.add_argument("--decl-collection", default=DEFAULT_DECL_COLLECTION)
    parser.add_argument("--endpoint", default=None)
    parser.add_argument("--database", default=None)
    parser.add_argument("--username", default=None)
    parser.add_argument("--password", default=None)
    parser.add_argument("--truncate", action="store_true")
    parser.add_argument("--skip-indexes", action="store_true")
    parser.add_argument("--skip-arango", action="store_true")
    parser.add_argument("--batch-size", type=int, default=1000)
    return parser.parse_args()


def main() -> int:
    args = parse_args()
    try:
        rows = materialize_edges(
            args.certs,
            edge_collection=str(args.edge_collection),
            decl_collection=str(args.decl_collection),
        )
        written = write_jsonl(args.jsonl_out, rows)
        report: dict[str, Any] = {
            "schema": "info_geometry.kernel_equivalence_certificates.v1",
            "certs": str(args.certs),
            "jsonl_out": str(args.jsonl_out),
            "edges": written,
            "arango": None,
        }
        if not args.skip_arango:
            load_repo_arango_env()
            target = ArangoTarget(
                endpoint=args.endpoint or arango_endpoint(),
                database=args.database or arango_database(),
                username=args.username or arango_username(),
                password=args.password or arango_password(),
            )
            report["arango"] = ingest_edges(
                rows,
                target,
                edge_collection=str(args.edge_collection),
                truncate=bool(args.truncate),
                skip_indexes=bool(args.skip_indexes),
                batch_size=int(args.batch_size),
            )
        args.report_out.parent.mkdir(parents=True, exist_ok=True)
        args.report_out.write_text(json.dumps(report, indent=2, sort_keys=True) + "\n", encoding="utf-8")
        print(f"Kernel equivalence certificate report written: {args.report_out}")
        return 0
    except subprocess.CalledProcessError as exc:
        print(str(exc), file=sys.stderr)
        return exc.returncode or 1
    except Exception as exc:
        print(str(exc), file=sys.stderr)
        return 1


if __name__ == "__main__":
    raise SystemExit(main())
