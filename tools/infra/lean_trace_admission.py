#!/usr/bin/env python3
"""Admit source-bound raw InfoTree observations without granting proof authority.

This is a read-only gate. It runs no Lean, Lake, database, or network commands.
It reuses the repository's raw validator and capture/context fingerprint APIs,
but strictly parses inputs first: the validator's historical JSONL reader can
silently omit malformed rows. A passing topology check is not an elaboration,
losslessness, replay, axiom, or theorem certificate.

The batch driver's per-file receipt lives at metadata.json.sourceProvenance.
Its batch_report.json uses source_provenance only as a result-field mirror.
Merged captures do not have a receipt for their combined row bytes; audit their
per-file constituents instead. Live import closure is always unchecked here.
"""

from __future__ import annotations

import argparse
import hashlib
import json
from pathlib import Path
import re
import sys
from typing import Any


ROOT = Path(__file__).resolve().parents[2]
for _path in (ROOT, ROOT / "src"):
    if str(_path) not in sys.path:
        sys.path.insert(0, str(_path))

from tools.infra.pantograph_environment import manifest_fingerprint  # noqa: E402
from tools.infra.validate_raw_infotree_export import REQUIRED_FILES, validate  # noqa: E402
from tools.repository_evolution.infotree_dna import (  # noqa: E402
    capture_bundle_fingerprint,
    capture_file_digests,
)


SCHEMA = "info_geometry.lean_trace_admission.v1"
RAW_SCHEMA = "info_geometry.raw_infotree_export.v1"
SHA256 = re.compile(r"[0-9a-f]{64}\Z")
ROW_FILES = tuple(name for name in REQUIRED_FILES if name.endswith(".jsonl"))
COUNTERS = {
    "root_count": "roots", "node_count": "nodes", "edge_count": "edges",
    "context_count": "contexts", "payload_count": "payloads",
    "payload_field_count": "payload_fields", "decl_link_count": "decl_links",
    "env_ref_count": "env_refs", "mctx_ref_count": "mctx_refs",
    "mctx_decl_count": "mctx_decls", "lctx_ref_count": "lctx_refs",
    "lctx_decl_count": "lctx_decls", "goal_state_count": "goal_states",
    "fvar_lineage_count": "fvar_lineage", "tactic_argument_count": "tactic_arguments",
    "message_count": "messages", "leakage_count": "projection_leakage",
}


def _sha256_file(path: Path) -> str:
    digest = hashlib.sha256()
    with path.open("rb") as handle:
        for block in iter(lambda: handle.read(1024 * 1024), b""):
            digest.update(block)
    return digest.hexdigest()


def _reject_constant(value: str) -> None:
    raise ValueError(f"nonfinite JSON value: {value}")


def _unique_object(pairs: list[tuple[str, Any]]) -> dict[str, Any]:
    result: dict[str, Any] = {}
    for key, value in pairs:
        if key in result:
            raise ValueError(f"duplicate JSON object key: {key}")
        result[key] = value
    return result


def _object(text: str, label: str) -> dict[str, Any]:
    value = json.loads(text, parse_constant=_reject_constant, object_pairs_hook=_unique_object)
    if not isinstance(value, dict):
        raise ValueError(f"{label}: expected a JSON object")
    return value


def _scan_rows(path: Path, *, retain: bool = False) -> tuple[int, list[dict[str, Any]]]:
    count = 0
    rows: list[dict[str, Any]] = []
    with path.open("rt", encoding="utf-8", errors="strict") as handle:
        for number, line in enumerate(handle, 1):
            if not line.strip():
                continue
            try:
                row = _object(line, f"{path.name}:{number}")
                if row.get("schema") != RAW_SCHEMA:
                    raise ValueError("unsupported or missing raw InfoTree row schema")
            except (ValueError, TypeError, RecursionError) as exc:
                raise ValueError(f"{path.name}:{number}: invalid JSON object: {exc}") from exc
            count += 1
            if retain:
                rows.append(row)
    return count, rows


def _is_sha256(value: Any) -> bool:
    return isinstance(value, str) and SHA256.fullmatch(value) is not None


def _check_capture_paths(directory: Path) -> None:
    for filename in REQUIRED_FILES:
        path = directory / filename
        if path.is_symlink() or path.resolve().parent != directory:
            raise ValueError(f"capture child must be an ordinary in-directory file: {filename}")


def _relative_path(value: Any, label: str) -> Path:
    if not isinstance(value, str) or not value or "\x00" in value:
        raise ValueError(f"{label}: expected a nonempty relative source path")
    path = Path(value)
    if path.is_absolute() or ".." in path.parts or path == Path("."):
        raise ValueError(f"{label}: source path must stay inside the repository")
    return path


def _base_report(input_dir: Any) -> dict[str, Any]:
    return {
        "schema": SCHEMA,
        "input_dir": str(input_dir),
        "status": "rejected",
        "admitted": False,
        "proof_authority": "none",
        "input_format": {"status": "unchecked", "errors": []},
        "topology": {
            "status": "unchecked", "ok": False, "errors": [],
            "scope": "existing raw InfoTree validator; not full compiler-state reconstruction",
        },
        "elaboration": {
            "status": "unchecked", "error_message_count": None,
            "warning_message_count": None, "information_message_count": None,
            "kernel_check": "not_run",
        },
        "losses": {
            "status": "unchecked", "fully_lossless": None, "loss_audited": None,
            "leakage_count": None, "claim_consistent": None,
            "losslessness_verified": False, "errors": [],
        },
        "integrity": {
            "status": "unchecked", "capture_bundle_sha256": None,
            "files_sha256": {}, "errors": [],
            "authenticity": "not_attested; digests establish consistency, not origin",
        },
        "source_provenance": {
            "location": "metadata.json.sourceProvenance",
            "status": "missing", "receipt_present": False,
            "context_fingerprint_status": "unchecked",
            "current_source_status": "unchecked",
            "current_exporter_status": "unchecked",
            "current_lockfiles_status": "unchecked",
            "live_imports_status": "unchecked", "errors": [],
        },
        "eligibility": {
            "navigation": False, "negative_memory": False,
            "no_recorded_errors_memory": False, "successful_proof": False,
            "replay": False,
        },
        "replay": {
            "status": "blocked",
            "reasons": [
                "live Lean import closure and executable context were not checked",
                "compiler-state reconstruction and tactic replay were not performed",
            ],
        },
        "errors": [], "warnings": [],
    }


def _check_provenance(
    metadata: dict[str, Any], roots: list[dict[str, Any]], bundle_sha: str,
    repo_root: Path | None, result: dict[str, Any],
) -> None:
    receipt = metadata.get("sourceProvenance")
    if receipt is None:
        if "source_metadata" in metadata:
            result["status"] = "unbound_merged_capture"
        return
    result["receipt_present"] = True
    if not isinstance(receipt, dict):
        result["errors"].append("sourceProvenance must be a JSON object")
        result["status"] = "failed"
        return
    result["status"] = "checking"
    errors = result["errors"]
    try:
        source_relative = _relative_path(receipt.get("sourcePath"), "sourceProvenance.sourcePath")
    except ValueError as exc:
        errors.append(str(exc))
        source_relative = None
    result["recorded_source_path"] = receipt.get("sourcePath")
    result["recorded_source_sha256"] = receipt.get("sourceSha256")
    for key in ("sourceSha256", "leanContextFingerprint", "exporterSourceSha256", "rawCaptureSha256"):
        if not _is_sha256(receipt.get(key)):
            errors.append(f"sourceProvenance.{key} must be a SHA-256 digest")
    if receipt.get("rawCaptureSha256") != bundle_sha:
        errors.append("rawCaptureSha256 does not match the captured row-file bytes")
    context = receipt.get("leanContext")
    if not isinstance(context, dict):
        errors.append("sourceProvenance.leanContext must be a JSON object")
        context = {}
    if context.get("schema") != "info_geometry.lean_source_context.v1":
        errors.append("unsupported or missing Lean source context schema")
    for key in ("fingerprint", "sourceSha256", "toolchainSha256", "lakefileSha256", "lakeManifestSha256"):
        if not _is_sha256(context.get(key)):
            errors.append(f"leanContext.{key} must be a SHA-256 digest")
    for key in ("leanVersion", "lakeVersion"):
        if not isinstance(context.get(key), str) or not context[key]:
            errors.append(f"leanContext.{key} must be a nonempty string")
    olean_inputs = context.get("sourceLeanOleans")
    if not isinstance(olean_inputs, list) or not olean_inputs:
        errors.append("leanContext.sourceLeanOleans must be a nonempty recorded import list")
    else:
        seen: set[str] = set()
        for row in olean_inputs:
            if not isinstance(row, dict) or not isinstance(row.get("path"), str) or not row["path"]:
                errors.append("malformed recorded .olean identity")
                continue
            if row["path"] in seen or not _is_sha256(row.get("sha256")):
                errors.append("duplicate or malformed recorded .olean digest")
            seen.add(row["path"])
    try:
        calculated = manifest_fingerprint(context)
        if calculated != context.get("fingerprint") or calculated != receipt.get("leanContextFingerprint"):
            errors.append("Lean context fingerprint is not internally consistent")
            result["context_fingerprint_status"] = "failed"
        else:
            result["context_fingerprint_status"] = "self_consistent"
    except (TypeError, ValueError, RecursionError) as exc:
        errors.append(f"could not fingerprint recorded Lean context: {exc}")
        result["context_fingerprint_status"] = "failed"
    if context.get("sourcePath") != receipt.get("sourcePath"):
        errors.append("sourcePath disagrees between receipt and Lean context")
    if context.get("sourceSha256") != receipt.get("sourceSha256"):
        errors.append("sourceSha256 disagrees between receipt and Lean context")
    if source_relative is not None:
        for label, recorded_path in [("metadata.file", metadata.get("file"))] + [
            ("root.file", row.get("file")) for row in roots
        ]:
            if recorded_path is None:
                errors.append(f"{label} is missing for a per-file source receipt")
            elif not isinstance(recorded_path, str) or Path(recorded_path) != source_relative:
                errors.append(f"{label} disagrees with sourceProvenance.sourcePath")
    if repo_root is not None and source_relative is not None:
        checks = [
            (source_relative, receipt.get("sourceSha256"), "current_source_status"),
            (Path("lean/DAG/RawInfoTreeExport.lean"), receipt.get("exporterSourceSha256"), "current_exporter_status"),
            (Path("lean-toolchain"), context.get("toolchainSha256"), "current_lockfiles_status"),
            (Path("lakefile.lean"), context.get("lakefileSha256"), "current_lockfiles_status"),
            (Path("lake-manifest.json"), context.get("lakeManifestSha256"), "current_lockfiles_status"),
        ]
        root = repo_root.resolve()
        for relative, expected, status_key in checks:
            path = root / relative
            try:
                # Preserve the lexical module name, while refusing an out-of-root symlink read.
                if not path.resolve().is_relative_to(root):
                    raise ValueError("resolved file escapes the supplied repository")
                if not path.is_file():
                    raise ValueError("recorded file is unavailable")
                if _sha256_file(path) != expected:
                    raise ValueError("recorded source or build-input hash no longer matches")
                if result[status_key] != "failed":
                    result[status_key] = "matches_recorded_bytes"
            except (OSError, ValueError, RuntimeError) as exc:
                errors.append(f"{relative.as_posix()}: {exc}")
                result[status_key] = "failed"
    result["status"] = "failed" if errors else "receipt_self_consistent"


def audit_trace(input_dir: Path, repo_root: Path | None = None) -> dict[str, Any]:
    """Classify a per-file capture for memory admission, never as proof or replay.

    Passing ``repo_root`` additionally compares the current source, exporter and
    three Lean/Lake identity files with the receipt. This does not resolve or
    rebuild imports: ``live_imports_status`` deliberately remains ``unchecked``.
    A trace containing elaboration errors can enter negative memory only if its
    structure and provenance remain valid. Corrupt or mismatched evidence is
    rejected; an absent receipt leaves a trace quarantined.
    """
    report = _base_report(input_dir)
    try:
        directory = Path(input_dir).resolve()
        root = Path(repo_root).resolve() if repo_root is not None else None
        if not directory.is_dir():
            raise ValueError("capture directory does not exist")
        if root is not None and not root.is_dir():
            raise ValueError("supplied repository directory does not exist")
        _check_capture_paths(directory)
    except (TypeError, ValueError, OSError, RuntimeError) as exc:
        report["input_format"].update(status="failed", errors=[str(exc)])
        report["errors"] = [str(exc)]
        return report
    report["input_dir"] = str(directory)
    format_errors = report["input_format"]["errors"]
    initial_digests: dict[str, str] = {}
    metadata: dict[str, Any] = {}
    selected_rows: dict[str, list[dict[str, Any]]] = {}
    counts: dict[str, int] = {}
    try:
        initial_digests = capture_file_digests(directory)
        if (directory / "metadata.json").is_file():
            initial_digests["metadata.json"] = _sha256_file(directory / "metadata.json")
        report["integrity"]["files_sha256"] = dict(initial_digests)
        unhashable = sorted(set(ROW_FILES) - set(initial_digests))
        if unhashable:
            format_errors.append("required row-file identities are unavailable: " + ", ".join(unhashable))
    except OSError as exc:
        format_errors.append(f"cannot hash capture files: {exc}")
    for filename in REQUIRED_FILES:
        path = directory / filename
        try:
            if not path.is_file():
                raise ValueError(f"missing required file: {filename}")
            if filename == "metadata.json":
                metadata = _object(path.read_text(encoding="utf-8"), filename)
                if metadata.get("schema") != RAW_SCHEMA:
                    raise ValueError("unsupported or missing raw InfoTree metadata schema")
            else:
                retain = filename in {"raw_infotree_roots.jsonl", "raw_infotree_messages.jsonl"}
                counts[filename], rows = _scan_rows(path, retain=retain)
                if retain:
                    selected_rows[filename] = rows
        except (OSError, UnicodeError, ValueError, TypeError, RecursionError) as exc:
            format_errors.append(f"{filename}: {exc}")
    report["input_format"]["status"] = "failed" if format_errors else "valid"
    if not format_errors:
        module = metadata.get("module")
        if not isinstance(module, str) or not module:
            format_errors.append("metadata.module must identify the captured module")
        for row in selected_rows.get("raw_infotree_roots.jsonl", []):
            if row.get("module") != module:
                format_errors.append("root module disagrees with metadata.module")
        try:
            validation = validate(directory)
            if not isinstance(validation, dict) or not isinstance(validation.get("errors"), list):
                raise ValueError("raw validator returned an unexpected report")
            topology_ok = validation.get("topology_ok") is True and not validation["errors"]
            report["topology"].update(
                status="passed" if topology_ok else "failed", ok=topology_ok,
                errors=[str(error) for error in validation["errors"]],
                counts=validation.get("counts", {}),
            )
        except (OSError, ValueError, TypeError, AttributeError, KeyError, RecursionError) as exc:
            report["topology"].update(status="failed", ok=False, errors=[f"raw validator rejected input: {exc}"])
        for counter, family in COUNTERS.items():
            if counter in metadata:
                value = metadata[counter]
                if type(value) is not int or value < 0 or value != counts.get(f"raw_infotree_{family}.jsonl"):
                    format_errors.append(f"metadata.{counter} does not match the observed row count")
        message_counts = {"error": 0, "warning": 0, "information": 0}
        messages_valid = True
        for row in selected_rows.get("raw_infotree_messages.jsonl", []):
            severity = row.get("severity")
            if not isinstance(severity, str) or severity not in message_counts or not isinstance(row.get("text"), str):
                format_errors.append("message row has an invalid severity or non-string text")
                messages_valid = False
                continue
            message_counts[severity] += 1
        report["elaboration"].update(
            status="invalid_messages" if not messages_valid else "errors_present" if message_counts["error"] else "no_recorded_errors",
            error_message_count=message_counts["error"], warning_message_count=message_counts["warning"],
            information_message_count=message_counts["information"],
            message_scan_complete=messages_valid,
        )
        losses = report["losses"]
        fully_lossless = metadata.get("fully_lossless")
        loss_audited = metadata.get("loss_audited")
        leakage_count = counts["raw_infotree_projection_leakage.jsonl"]
        losses.update(fully_lossless=fully_lossless, loss_audited=loss_audited, leakage_count=leakage_count)
        for key in ("fully_lossless", "loss_audited"):
            if key in metadata and type(metadata[key]) is not bool:
                losses["errors"].append(f"metadata.{key} must be a JSON boolean")
        if fully_lossless is True and (leakage_count > 0 or loss_audited is not True):
            losses["errors"].append("fully_lossless claim contradicts leakage rows or lacks a loss audit")
        losses["claim_consistent"] = not losses["errors"]
        losses["status"] = (
            "inconsistent_claim" if losses["errors"] else
            "claimed_lossless_unverified" if fully_lossless is True else
            "loss_audited_projection" if loss_audited is True else "loss_scope_unknown"
        )
        if fully_lossless is not True:
            report["replay"]["reasons"].append("capture does not claim fully_lossless=true")
        if leakage_count:
            report["replay"]["reasons"].append("capture records omitted compiler-state fields")
        bundle_sha = capture_bundle_fingerprint({name: initial_digests[name] for name in ROW_FILES})
        report["integrity"]["capture_bundle_sha256"] = bundle_sha
        _check_provenance(
            metadata, selected_rows.get("raw_infotree_roots.jsonl", []), bundle_sha,
            root, report["source_provenance"],
        )
    # Detect ordinary concurrent capture writes across the multi-file read.
    try:
        _check_capture_paths(directory)
        final_digests = capture_file_digests(directory)
        if (directory / "metadata.json").is_file():
            final_digests["metadata.json"] = _sha256_file(directory / "metadata.json")
        if final_digests != initial_digests:
            report["integrity"]["errors"].append("capture files changed during admission audit")
    except (OSError, ValueError, RuntimeError) as exc:
        report["integrity"]["errors"].append(f"cannot recheck capture identities: {exc}")
    report["input_format"]["status"] = "failed" if format_errors else "valid"
    report["errors"] = [
        *format_errors, *report["topology"]["errors"], *report["losses"]["errors"],
        *report["integrity"]["errors"], *report["source_provenance"]["errors"],
    ]
    if report["errors"] or not report["topology"]["ok"]:
        report["integrity"]["status"] = "failed" if format_errors or report["integrity"]["errors"] or report["source_provenance"]["errors"] else "bytes_observed"
        return report
    if report["source_provenance"]["status"] != "receipt_self_consistent":
        report["status"] = "quarantined_unbound"
        report["integrity"]["status"] = "unbound_bytes_observed"
        report["warnings"].append("no verifiable per-file receipt binds these row bytes to a source context")
        return report
    report["integrity"]["status"] = "receipt_matches_bytes"
    report["admitted"] = True
    has_errors = report["elaboration"]["error_message_count"] > 0
    report["status"] = "admitted_negative_memory" if has_errors else "admitted_navigation"
    report["eligibility"].update(
        navigation=True, negative_memory=has_errors,
        no_recorded_errors_memory=not has_errors and counts.get("raw_infotree_nodes.jsonl", 0) > 0,
    )
    report["warnings"].append("absence of recorded elaboration errors is not a kernel, axiom or semantic certificate")
    return report


def main(argv: list[str] | None = None) -> int:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--input-dir", type=Path, required=True)
    parser.add_argument("--repo-root", type=Path)
    args = parser.parse_args(argv)
    report = audit_trace(args.input_dir, args.repo_root)
    print(json.dumps(report, indent=2, ensure_ascii=False))
    return 0 if report["admitted"] else 3 if report["status"] == "quarantined_unbound" else 2


if __name__ == "__main__":
    raise SystemExit(main())
