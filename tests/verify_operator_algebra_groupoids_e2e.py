#!/usr/bin/env python3
"""Requirement-driven E2E verification harness for Operator Algebras, Groupoids,
and Erlangen Correspondence Frameworks.

Pure Python 3 standard-library CLI runner validating:
- Tier 4: Literature archive (MANIFEST.tsv, PROVENANCE.json, SHA-256, %PDF- magic,
  gitignore hygiene) and tracked provenance / QMS archetype specifications.
- Tiers 1-3 & Tier 5: Static Lean gate checks on tests/OperatorAlgebraGroupoidsE2ETests.lean,
  theorem prefix coverage (t1_, t2_, t3_, t4_, t5_), M2-M6 module presence &
  lakefile.lean registration, OpenGauss screener, placeholder audit, staged gate,
  hollow theorem & semantic vacuity gates, locked Lean elaboration with
  E2E_AXIOM_AUDIT_PASS, and temporary .olean replay via tools/infra/axiom_check.lean.
"""

from __future__ import annotations

import argparse
import csv
import hashlib
import json
import re
import subprocess
import sys
import tempfile
import time
from dataclasses import asdict, dataclass, field
from pathlib import Path
from typing import Any

REPO_ROOT = Path(__file__).resolve().parents[1]
E2E_LEAN_REL = "tests/OperatorAlgebraGroupoidsE2ETests.lean"
E2E_LEAN_PATH = REPO_ROOT / E2E_LEAN_REL
LITERATURE_DIR_REL = "external_refs/literature/operator_algebra_groupoids"
LITERATURE_DIR = REPO_ROOT / LITERATURE_DIR_REL
MANIFEST_REL = f"{LITERATURE_DIR_REL}/MANIFEST.tsv"
PROVENANCE_REL = f"{LITERATURE_DIR_REL}/PROVENANCE.json"
BUILD_LOCK_PATH = Path("/tmp/info-geometry-build.lock")

REQUIRED_LEAN_COPYRIGHT_HEADER = (
    "/-\n"
    "Copyright (c) 2026 InfoGeometry Authors. All rights reserved.\n"
    "Released under Apache 2.0 license as described in the file LICENSE.\n"
    "Authors: InfoGeometry Engine Contributors\n"
    "-/\n"
)

TRACKED_DOCS: tuple[str, ...] = (
    "docs/OPERATOR_ALGEBRA_LITERATURE_PROVENANCE.md",
    "docs/R2_GROUPOID_PROJECTION_ARCHETYPE_SPEC.md",
    "docs/R3_ERLANGEN_CORRESPONDENCE_ARCHETYPE_SPEC.md",
)

M2_M6_MODULES: tuple[tuple[str, str, str], ...] = (
    ("M2", "lean/InfoGeometry/Categorical/ProjectionLatticeAndDye.lean", "InfoGeometry.Categorical.ProjectionLatticeAndDye"),
    ("M2", "lean/InfoGeometry/Categorical/GroupoidLayerSeparation.lean", "InfoGeometry.Categorical.GroupoidLayerSeparation"),
    ("M3", "lean/InfoGeometry/OperatorAlgebra/MeasuredGroupoidCocycle.lean", "InfoGeometry.OperatorAlgebra.MeasuredGroupoidCocycle"),
    ("M3", "lean/InfoGeometry/OperatorAlgebra/CartanWeylGroupoid.lean", "InfoGeometry.OperatorAlgebra.CartanWeylGroupoid"),
    ("M4", "lean/InfoGeometry/Canonical/GNSColimitRepresentation.lean", "InfoGeometry.Canonical.GNSColimitRepresentation"),
    ("M5", "lean/InfoGeometry/Algebra/Z2GradedKoszulTensor.lean", "InfoGeometry.Algebra.Z2GradedKoszulTensor"),
    ("M6", "lean/InfoGeometry/OperatorAlgebra/BimoduleCorrespondence.lean", "InfoGeometry.OperatorAlgebra.BimoduleCorrespondence"),
)

FOREIGN_SNAPSHOT_ALLOWLIST: frozenset[str] = frozenset(
    {
        "lean/InfoGeometry/Core/IdempotentGraphGrassmannian.lean",
        "lean/InfoGeometry/OperatorAlgebra/FiveGradedInformationLedger.lean",
        "lean/InfoGeometry/Canonical/UHFInductiveColimitBoundary.lean",
    }
)
FOREIGN_SNAPSHOT_LINE_RE = re.compile(
    r"^\s*-\s+([^:]+):\s+imported Lean source is not a consistent active-index snapshot:\s+"
    r"(\S+)\s+\(worktree differs from active index\)\s*$"
)

CONTROLLED_WORK_STATUSES: frozenset[str] = frozenset(
    {
        "downloaded",
        "acquired",
        "acquired_from_local_copy",
        "paywalled_metadata_only",
        "paywalled_with_oa_substitute",
        "gap_recorded",
        "exact_primary_downloaded",
        "exact_primary_cached",
        "substituted",
        "oa_translation_or_substitute",
    }
)
SUBSTITUTE_OR_GAP_STATUSES: frozenset[str] = frozenset(
    {
        "paywalled_metadata_only",
        "paywalled_with_oa_substitute",
        "gap_recorded",
        "substituted",
        "oa_translation_or_substitute",
    }
)
SHA256_HEX_RE = re.compile(r"^[0-9a-f]{64}$")

REQUIRED_LITERATURE_TOPICS: tuple[tuple[str, tuple[str, ...]], ...] = (
    ("Feldman-Moore I/II", ("feldman", "moore")),
    ("Renault W*-Cartan", ("renault", "w*", "von neumann", "2403.17621")),
    ("Renault C*-Cartan", ("renault", "c*", "0803.2284", "1703.10505")),
    ("Dye 1955 / OA proofs", ("dye", "projection", "1408.4597", "1811.04053", "2101.08302")),
    ("Haagerup 1975", ("haagerup", "standard form", "10.7146")),
    ("Takeda 1955", ("takeda", "inductive")),
    ("GNS inductive limits", ("gns", "inductive", "colimit", "directed")),
    ("Correspondences / Morita", ("correspondence", "bimodule", "morita", "rieffel")),
    ("Z2-graded tensors", ("graded", "koszul", "clifford", "z2", "super")),
)

THEOREM_DECL_RE = re.compile(
    r"(?m)^[ \t]*(?:@\[[^\]]*\]\s*)*(?:(?:private|protected|noncomputable)\s+)*"
    r"(?:theorem|lemma|example)\s+([A-Za-z_][A-Za-z0-9_'.«»]*)\b"
)
ANY_DECL_RE = re.compile(
    r"(?m)^[ \t]*(?:@\[[^\]]*\]\s*)*(?:(?:private|protected|noncomputable|unsafe|partial)\s+)*"
    r"(?:theorem|lemma|example|def|abbrev|structure|class|inductive|opaque|instance|axiom|run_cmd)\b"
)
NEW_CARRIER_DECL_RE = re.compile(
    r"(?m)^[ \t]*(?:@\[[^\]]*\]\s*)*(?:(?:private|protected|noncomputable|unsafe|partial)\s+)*"
    r"(structure|class|inductive|opaque|abbrev)\s+([A-Za-z_][A-Za-z0-9_'.«»]*)\b"
)


@dataclass
class CheckResult:
    name: str
    tier: str
    status: str  # PASS | FAIL | PENDING_IMPL | SKIPPED
    duration_s: float
    summary: str
    details: dict[str, Any] = field(default_factory=dict)


def _run(cmd: list[str], timeout: int = 120) -> subprocess.CompletedProcess[str]:
    return subprocess.run(
        cmd,
        cwd=REPO_ROOT,
        capture_output=True,
        text=True,
        timeout=timeout,
        check=False,
    )


def _strip_lean_comments_and_strings(source: str) -> str:
    """Strip Lean `--` line comments, nested `/- ... -/` block comments, and string literals."""
    out: list[str] = []
    i = 0
    n = len(source)
    block_depth = 0
    in_string = False
    while i < n:
        ch = source[i]
        nxt = source[i + 1] if i + 1 < n else ""
        if block_depth > 0:
            if ch == "/" and nxt == "-":
                block_depth += 1
                i += 2
            elif ch == "-" and nxt == "/":
                block_depth -= 1
                i += 2
            else:
                if ch == "\n":
                    out.append("\n")
                i += 1
        elif in_string:
            if ch == "\\" and i + 1 < n:
                i += 2
            elif ch == '"':
                in_string = False
                out.append('"')
                i += 1
            else:
                if ch == "\n":
                    out.append("\n")
                i += 1
        else:
            if ch == "/" and nxt == "-":
                block_depth = 1
                i += 2
            elif ch == "-" and nxt == "-":
                while i < n and source[i] != "\n":
                    i += 1
            elif ch == '"':
                in_string = True
                out.append('"')
                i += 1
            else:
                out.append(ch)
                i += 1
    return "".join(out)


def _sha256_file(path: Path) -> str:
    h = hashlib.sha256()
    with path.open("rb") as handle:
        for chunk in iter(lambda: handle.read(65536), b""):
            h.update(chunk)
    return h.hexdigest()


def _pending_or_fail(allow_pending: bool) -> str:
    return "PENDING_IMPL" if allow_pending else "FAIL"


def _check_tier4_literature_provenance(allow_pending: bool) -> list[CheckResult]:
    results: list[CheckResult] = []
    manifest_path = REPO_ROOT / MANIFEST_REL
    prov_path = REPO_ROOT / PROVENANCE_REL

    # 1. Gitignore hygiene for external_refs/literature/operator_algebra_groupoids/
    t0 = time.monotonic()
    ig_proc = _run(["git", "check-ignore", "-q", PROVENANCE_REL], timeout=30)
    ls_proc = _run(["git", "ls-files", f"{LITERATURE_DIR_REL}/"], timeout=30)
    tracked_lit = [ln for ln in ls_proc.stdout.splitlines() if ln.strip()]
    hygiene_ok = ig_proc.returncode == 0 and ls_proc.returncode == 0 and not tracked_lit
    results.append(
        CheckResult(
            name="tier4_literature_gitignore_hygiene",
            tier="4",
            status="PASS" if hygiene_ok else "FAIL",
            duration_s=round(time.monotonic() - t0, 3),
            summary="Gitignore rules exclude literature dir and 0 files tracked"
            if hygiene_ok
            else f"Gitignore/tracking violation (check-ignore rc={ig_proc.returncode}, tracked={tracked_lit})",
            details={"check_ignore_rc": ig_proc.returncode, "tracked_files": tracked_lit},
        )
    )

    # 2. MANIFEST.tsv & PROVENANCE.json presence and integrity
    t1 = time.monotonic()
    if not manifest_path.is_file() or not prov_path.is_file():
        missing = [p for p, exists in ((MANIFEST_REL, manifest_path.is_file()), (PROVENANCE_REL, prov_path.is_file())) if not exists]
        results.append(
            CheckResult(
                name="tier4_manifest_and_provenance",
                tier="4",
                status=_pending_or_fail(allow_pending),
                duration_s=round(time.monotonic() - t1, 3),
                summary=f"Missing literature metadata files: {missing}",
                details={"missing": missing},
            )
        )
        results.append(
            CheckResult(
                name="tier4_required_papers_coverage",
                tier="4",
                status=_pending_or_fail(allow_pending),
                duration_s=0.0,
                summary="Cannot audit required papers before PROVENANCE.json exists",
            )
        )
    else:
        errors: list[str] = []
        works: list[dict[str, Any]] = []
        try:
            prov_data = json.loads(prov_path.read_text(encoding="utf-8"))
            if not isinstance(prov_data, dict):
                errors.append("PROVENANCE.json root must be a JSON object")
            else:
                schema = prov_data.get("schema") or prov_data.get("schema_version")
                if not isinstance(schema, str) or not schema.strip():
                    errors.append("PROVENANCE.json missing non-empty 'schema'/'schema_version'")
                raw_works = prov_data.get("works")
                if raw_works is None:
                    raw_works = prov_data.get("entries")
                if not isinstance(raw_works, list) or not raw_works:
                    errors.append("PROVENANCE.json 'works'/'entries' must be a non-empty list")
                else:
                    works = [w for w in raw_works if isinstance(w, dict)]
                    if len(works) != len(raw_works):
                        errors.append("PROVENANCE.json 'works'/'entries' contains non-object entries")
        except Exception as exc:
            errors.append(f"Failed to parse PROVENANCE.json: {exc}")

        manifest_rows: list[dict[str, str]] = []
        try:
            with manifest_path.open(encoding="utf-8", newline="") as handle:
                reader = csv.DictReader(handle, delimiter="\t")
                if not reader.fieldnames or len(reader.fieldnames) < 3:
                    errors.append("MANIFEST.tsv must have a tab-separated header with >= 3 columns")
                else:
                    manifest_rows = [dict(r) for r in reader if any((v or "").strip() for v in r.values())]
                    if not manifest_rows:
                        errors.append("MANIFEST.tsv has 0 data rows")
        except Exception as exc:
            errors.append(f"Failed to parse MANIFEST.tsv: {exc}")

        lit_root_resolved = LITERATURE_DIR.resolve()
        prov_ids: set[str] = set()
        prov_status_by_id: dict[str, str] = {}
        prov_pdf_meta: dict[str, tuple[str, int]] = {}
        for idx, work in enumerate(works):
            wid = str(work.get("id") or work.get("work_id") or work.get("paper_id") or f"work_{idx}")
            prov_ids.add(wid)
            status = str(work.get("status") or work.get("acquisition_status") or "").strip()
            prov_status_by_id[wid] = status
            if status not in CONTROLLED_WORK_STATUSES:
                errors.append(f"{wid}: invalid status {status!r}")
            if status in SUBSTITUTE_OR_GAP_STATUSES:
                note = str(
                    work.get("gap_or_paywall_note")
                    or work.get("gap_reason")
                    or work.get("notes")
                    or ""
                ).strip()
                if len(note) < 20:
                    errors.append(f"{wid}: status={status!r} requires non-empty paywall/gap note (>=20 chars)")

            # Collect file entries: either flat {local_path, sha256, bytes} or nested files.{pdf, latex_source}
            file_specs: list[tuple[str, Any, Any, Any]] = []
            files_obj = work.get("files")
            if isinstance(files_obj, dict):
                for kind in ("pdf", "latex_source"):
                    sub = files_obj.get(kind)
                    if isinstance(sub, dict):
                        file_specs.append((kind, sub.get("relpath") or sub.get("local_path"), sub.get("sha256"), sub.get("bytes")))
            elif work.get("local_path") is not None:
                file_specs.append(("primary", work.get("local_path"), work.get("sha256"), work.get("bytes")))

            if status in ("gap_recorded", "paywalled_metadata_only") and not file_specs:
                continue
            if not file_specs:
                errors.append(f"{wid}: missing file provenance metadata")
                continue

            for kind, rel_local, sha_raw, bytes_expected in file_specs:
                sha_expected = str(sha_raw or "").strip()
                if not isinstance(rel_local, str) or not rel_local.strip():
                    errors.append(f"{wid} ({kind}): missing relpath/local_path")
                    continue
                local_p = Path(rel_local)
                if local_p.is_absolute() or ".." in local_p.parts:
                    errors.append(f"{wid} ({kind}): local_path must be relative without '..': {rel_local!r}")
                    continue
                if rel_local.startswith(LITERATURE_DIR_REL + "/"):
                    disk_path = REPO_ROOT / local_p
                else:
                    disk_path = LITERATURE_DIR / local_p

                try:
                    disk_resolved = disk_path.resolve()
                    disk_resolved.relative_to(lit_root_resolved)
                except Exception:
                    errors.append(f"{wid} ({kind}): local_path escapes literature root: {rel_local!r}")
                    continue
                if not disk_resolved.is_file():
                    errors.append(f"{wid} ({kind}): missing file on disk: {disk_path}")
                    continue

                actual_bytes = disk_resolved.stat().st_size
                if actual_bytes <= 0:
                    errors.append(f"{wid} ({kind}): file is empty (0 bytes): {rel_local}")
                if not isinstance(bytes_expected, int) or bytes_expected <= 0 or bytes_expected != actual_bytes:
                    errors.append(f"{wid} ({kind}): bytes mismatch (recorded={bytes_expected!r}, actual={actual_bytes})")

                if not SHA256_HEX_RE.fullmatch(sha_expected):
                    errors.append(f"{wid} ({kind}): invalid 64-hex sha256 {sha_expected!r}")
                else:
                    actual_sha = _sha256_file(disk_resolved)
                    if actual_sha != sha_expected:
                        errors.append(f"{wid} ({kind}): sha256 mismatch (recorded={sha_expected}, actual={actual_sha})")
                    elif kind in ("pdf", "primary") and isinstance(bytes_expected, int):
                        prov_pdf_meta[wid] = (sha_expected, bytes_expected)

                if kind == "pdf" or disk_resolved.suffix.lower() == ".pdf":
                    with disk_resolved.open("rb") as pf:
                        magic = pf.read(5)
                    if magic != b"%PDF-":
                        errors.append(f"{wid} ({kind}): PDF missing %PDF- magic header (got {magic!r})")

        if works and manifest_rows:
            manifest_ids = {
                str(r.get("id") or r.get("work_id") or r.get("paper_id") or "").strip()
                for r in manifest_rows
            }
            manifest_ids.discard("")
            if manifest_ids and manifest_ids != prov_ids:
                errors.append(
                    f"MANIFEST.tsv IDs differ from PROVENANCE.json IDs: "
                    f"only_manifest={sorted(manifest_ids - prov_ids)}, only_prov={sorted(prov_ids - manifest_ids)}"
                )
            elif len(manifest_rows) != len(works):
                errors.append(f"Row count mismatch: MANIFEST.tsv={len(manifest_rows)} vs PROVENANCE.json={len(works)}")
            for row in manifest_rows:
                rid = str(row.get("id") or row.get("work_id") or row.get("paper_id") or "").strip()
                r_sha = str(row.get("pdf_sha256") or row.get("sha256") or "").strip()
                r_status = prov_status_by_id.get(
                    rid,
                    str(row.get("acquisition_status") or row.get("status") or "").strip(),
                )
                if rid in prov_pdf_meta or r_status not in ("gap_recorded", "paywalled_metadata_only"):
                    if not r_sha or r_sha == "NONE":
                        errors.append(f"{rid}: MANIFEST.tsv missing pdf_sha256 (got {r_sha!r}) for status={r_status!r}")
                    elif rid in prov_pdf_meta:
                        exp_sha, _exp_bytes = prov_pdf_meta[rid]
                        if r_sha != exp_sha:
                            errors.append(f"{rid}: MANIFEST.tsv sha256 ({r_sha}) != PROVENANCE.json ({exp_sha})")

        results.append(
            CheckResult(
                name="tier4_manifest_and_provenance",
                tier="4",
                status="PASS" if not errors else "FAIL",
                duration_s=round(time.monotonic() - t1, 3),
                summary=f"Verified {len(works)} works across PROVENANCE.json and MANIFEST.tsv"
                if not errors
                else f"Literature provenance errors ({len(errors)}): {errors[:3]}",
                details={"works_count": len(works), "manifest_rows": len(manifest_rows), "errors": errors},
            )
        )

        # 3. Required papers / topics coverage
        t2 = time.monotonic()
        searchable = "\n".join(json.dumps(w, ensure_ascii=False).lower() for w in works)
        missing_topics: list[str] = []
        for topic_name, keywords in REQUIRED_LITERATURE_TOPICS:
            if topic_name.startswith("Feldman"):
                ok = "feldman" in searchable and "moore" in searchable
            elif topic_name == "Renault W*-Cartan":
                ok = "renault" in searchable and any(k in searchable for k in ("w*", "von neumann", "2403.17621", "wstar"))
            elif topic_name == "Renault C*-Cartan":
                ok = "renault" in searchable and any(k in searchable for k in ("c*", "0803.2284", "1703.10505", "cstar"))
            elif topic_name.startswith("Dye"):
                ok = "dye" in searchable
            else:
                ok = any(k in searchable for k in keywords)
            if not ok:
                missing_topics.append(topic_name)

        results.append(
            CheckResult(
                name="tier4_required_papers_coverage",
                tier="4",
                status="PASS" if not missing_topics else "FAIL",
                duration_s=round(time.monotonic() - t2, 3),
                summary="All 9 required literature topics covered in PROVENANCE.json"
                if not missing_topics
                else f"Missing required literature topics: {missing_topics}",
                details={"missing_topics": missing_topics},
            )
        )

    # 4. Tracked docs & QMS archetype specs
    t3 = time.monotonic()
    missing_docs = [doc for doc in TRACKED_DOCS if not (REPO_ROOT / doc).is_file()]
    if missing_docs:
        results.append(
            CheckResult(
                name="tier4_tracked_docs_and_specs",
                tier="4",
                status=_pending_or_fail(allow_pending),
                duration_s=round(time.monotonic() - t3, 3),
                summary=f"Missing tracked provenance/spec docs: {missing_docs}",
                details={"missing_docs": missing_docs},
            )
        )
    else:
        doc_errors: list[str] = []
        texts: dict[str, str] = {}
        for doc in TRACKED_DOCS:
            p = REPO_ROOT / doc
            content = p.read_text(encoding="utf-8", errors="replace")
            texts[doc] = content
            if len(content.strip()) < 100:
                doc_errors.append(f"{doc}: document is too short (<100 chars)")
            ig = _run(["git", "check-ignore", "-q", doc], timeout=30)
            if ig.returncode == 0:
                doc_errors.append(f"{doc}: must NOT be gitignored")

        prov_doc_lower = texts["docs/OPERATOR_ALGEBRA_LITERATURE_PROVENANCE.md"].lower()
        for tok in ("feldman", "moore", "renault", "dye", "haagerup", "takeda", "sha"):
            if tok not in prov_doc_lower:
                doc_errors.append(f"docs/OPERATOR_ALGEBRA_LITERATURE_PROVENANCE.md missing reference to {tok!r}")

        for spec_doc in (
            "docs/R2_GROUPOID_PROJECTION_ARCHETYPE_SPEC.md",
            "docs/R3_ERLANGEN_CORRESPONDENCE_ARCHETYPE_SPEC.md",
        ):
            spec_text = texts[spec_doc]
            spec_lower = spec_text.lower()
            if "scope" not in spec_lower or "mapping" not in spec_lower:
                doc_errors.append(f"{spec_doc}: missing Scope & Requirement/Feature Mapping section")
            for qms_heading in (
                "Formal Intent Envelopes",
                "BUCKET 1",
                "BUCKET 2",
                "BUCKET 3",
                "Verification Matrix",
            ):
                if qms_heading.lower() not in spec_lower:
                    doc_errors.append(f"{spec_doc}: missing required QMS section {qms_heading!r}")

        r2_lower = texts["docs/R2_GROUPOID_PROJECTION_ARCHETYPE_SPEC.md"].lower()
        if not any(k in r2_lower for k in ("i_2", "i₂", "type i2", "no-i2", "no i_2")):
            doc_errors.append("R2 spec missing no-I_2 summand hypothesis")
        if "cartan" not in r2_lower or not any(k in r2_lower for k in ("(m, a)", "(m,a)", "cartan pair")):
            doc_errors.append("R2 spec missing Cartan pair (M, A) dependence")
        if "jordan" not in r2_lower or "associative" not in r2_lower:
            doc_errors.append("R2 spec missing Jordan vs associative distinction")

        r3_lower = texts["docs/R3_ERLANGEN_CORRESPONDENCE_ARCHETYPE_SPEC.md"].lower()
        if not any(k in r3_lower for k in ("state-preserving", "state preserving", "compatiblestatefamily")):
            doc_errors.append("R3 spec missing state-preserving transition maps")
        if "density" not in r3_lower or "completion" not in r3_lower:
            doc_errors.append("R3 spec missing density and completion hypotheses")
        if "koszul" not in r3_lower:
            doc_errors.append("R3 spec missing Koszul sign specification")
        if not any(k in r3_lower for k in ("cl(1,1)", "cl11", "clifford")):
            doc_errors.append("R3 spec missing Cl(1,1) action specification")
        if not any(k in r3_lower for k in ("j m j", "jmj", "tomitadualitydata")):
            doc_errors.append("R3 spec missing J M J = M' standard-form right action")
        if "tracial" not in r3_lower and "rightmulmapgns" not in r3_lower:
            doc_errors.append("R3 spec missing tracial right-action specification")

        results.append(
            CheckResult(
                name="tier4_tracked_docs_and_specs",
                tier="4",
                status="PASS" if not doc_errors else "FAIL",
                duration_s=round(time.monotonic() - t3, 3),
                summary="All 3 tracked provenance/QMS archetype docs verified"
                if not doc_errors
                else f"Doc/QMS spec errors ({len(doc_errors)}): {doc_errors[:3]}",
                details={"errors": doc_errors},
            )
        )

        # 5. L4 Reviewer Rubric verification on R2/R3 archetype specs (+ optional M1 ledger note)
        t4 = time.monotonic()
        rubric_errors: list[str] = []
        for spec_doc in (
            "docs/R2_GROUPOID_PROJECTION_ARCHETYPE_SPEC.md",
            "docs/R3_ERLANGEN_CORRESPONDENCE_ARCHETYPE_SPEC.md",
        ):
            s_lower = texts[spec_doc].lower()
            for req_tok in ("verification matrix", "bucket 1", "bucket 2", "bucket 3", "non_theorem_claims"):
                if req_tok not in s_lower:
                    rubric_errors.append(f"{spec_doc}: L4 rubric missing {req_tok!r}")
        m1_rubric_notes: list[str] = []
        brain_root = Path.home() / ".gemini" / "antigravity-cli" / "brain"
        if brain_root.is_dir():
            for gate_file in sorted(brain_root.glob("*/scratch/.agents/teamwork/sub_orch_m1/GATE_STATUS.md")):
                gate_txt = gate_file.read_text(encoding="utf-8", errors="replace")
                if "Gate Result: **PASS**" in gate_txt and "APPROVE" in gate_txt:
                    m1_rubric_notes.append(f"{gate_file}: PASS/APPROVE")
        results.append(
            CheckResult(
                name="tier4_l4_reviewer_rubric",
                tier="4",
                status="PASS" if not rubric_errors else "FAIL",
                duration_s=round(time.monotonic() - t4, 3),
                summary="L4 Reviewer rubric verified across R2/R3 specs (Verification Matrix, BUCKET 1/2/3, non_theorem_claims)"
                if not rubric_errors
                else f"L4 Reviewer rubric violations ({len(rubric_errors)}): {rubric_errors[:3]}",
                details={
                    "errors": rubric_errors,
                    "m1_rubric_artifacts": m1_rubric_notes if m1_rubric_notes else ["external_or_absent_optional"],
                },
            )
        )

    return results


def _check_lean_static_and_counts(
    tier: str, allow_pending: bool, require_m7_wiring: bool = False
) -> tuple[list[CheckResult], list[Path]]:
    results: list[CheckResult] = []
    t0 = time.monotonic()

    if not E2E_LEAN_PATH.is_file():
        results.append(
            CheckResult(
                name="lean_test_suite_static_hygiene",
                tier=tier,
                status="FAIL",
                duration_s=round(time.monotonic() - t0, 3),
                summary=f"Missing required Lean E2E test file: {E2E_LEAN_REL}",
            )
        )
        return results, []

    raw_src = E2E_LEAN_PATH.read_text(encoding="utf-8")
    stripped_src = _strip_lean_comments_and_strings(raw_src)
    hygiene_errors: list[str] = []

    if not raw_src.startswith(REQUIRED_LEAN_COPYRIGHT_HEADER):
        hygiene_errors.append("Missing exact byte-0 5-line 2026 Apache 2.0 copyright header")

    m_auto = re.search(r"(?m)^[ \t]*set_option\s+autoImplicit\s+false\b", stripped_src)
    m_decl = ANY_DECL_RE.search(stripped_src)
    if m_auto is None:
        hygiene_errors.append("Missing `set_option autoImplicit false`")
    elif m_decl is not None and m_auto.start() > m_decl.start():
        hygiene_errors.append("`set_option autoImplicit false` must precede the first declaration")

    forbidden_code_checks = (
        ("sorry", re.compile(r"(?<!\.)(?<!\w)sorry(?!\w)")),
        ("admit", re.compile(r"(?<!\.)(?<!\w)admit(?!\w)")),
        ("sorryAx", re.compile(r"\bsorryAx\b")),
        ("native_decide", re.compile(r"\bnative_decide\b")),
        ("postulate", re.compile(r"(?m)^[ \t]*postulate\b")),
        ("standalone axiom", re.compile(r"(?m)^[ \t]*(?:@\[[^\]]*\]\s*)*(?:(?:private|protected|noncomputable|unsafe|partial)\s+)*axiom\b")),
        ("set_option linter.", re.compile(r"\bset_option\s+linter\.")),
        ("relaxedAutoImplicit", re.compile(r"\brelaxedAutoImplicit\b")),
        ("Paperproof", re.compile(r"\bPaperproof\b")),
        ("clear tactic", re.compile(r"(?m)(?:^|[;·])\s*clear\b")),
    )
    for label, rx in forbidden_code_checks:
        if rx.search(stripped_src):
            hygiene_errors.append(f"Forbidden token {label!r} found in Lean code")

    new_carriers = NEW_CARRIER_DECL_RE.findall(stripped_src)
    if new_carriers:
        hygiene_errors.append(f"Forbidden carrier declarations in E2E test file: {new_carriers[:5]}")

    results.append(
        CheckResult(
            name="lean_test_suite_static_hygiene",
            tier=tier,
            status="PASS" if not hygiene_errors else "FAIL",
            duration_s=round(time.monotonic() - t0, 3),
            summary="Header, autoImplicit false, zero forbidden tokens, zero new carriers verified"
            if not hygiene_errors
            else f"Static hygiene violations: {hygiene_errors}",
            details={"errors": hygiene_errors},
        )
    )

    # Count t1_, t2_, t3_, t4_, t5_ declarations
    decl_names = [m.group(1) for m in THEOREM_DECL_RE.finditer(stripped_src)]
    t1_names = [n for n in decl_names if n.startswith("t1_")]
    t2_names = [n for n in decl_names if n.startswith("t2_")]
    t3_names = [n for n in decl_names if n.startswith("t3_")]
    t4_names = [n for n in decl_names if n.startswith("t4_")]
    t5_names = [n for n in decl_names if n.startswith("t5_")]

    feature_tags = ("g1", "g2", "p1", "g3a", "g3b", "e1", "e2", "e3a", "e3b")
    t1_by_feat = {ft: len([n for n in t1_names if n.startswith(f"t1_{ft}_")]) for ft in feature_tags}
    t2_by_feat = {ft: len([n for n in t2_names if n.startswith(f"t2_{ft}_")]) for ft in feature_tags}

    if tier in ("1", "all"):
        low_t1 = {k: v for k, v in t1_by_feat.items() if v < 5}
        ok1 = len(t1_names) >= 45 and not low_t1
        results.append(
            CheckResult(
                name="tier1_lean_theorem_coverage",
                tier="1",
                status="PASS" if ok1 else "FAIL",
                duration_s=0.0,
                summary=f"t1_* count={len(t1_names)} across 9 Lean feature areas (min 5 each)",
                details={"count": len(t1_names), "by_feature": t1_by_feat, "below_min": low_t1},
            )
        )

    if tier in ("2", "all"):
        low_t2 = {k: v for k, v in t2_by_feat.items() if v < 5}
        ok2 = len(t2_names) >= 45 and not low_t2
        results.append(
            CheckResult(
                name="tier2_lean_boundary_coverage",
                tier="2",
                status="PASS" if ok2 else "FAIL",
                duration_s=0.0,
                summary=f"t2_* count={len(t2_names)} across 9 Lean feature areas (min 5 each)",
                details={"count": len(t2_names), "by_feature": t2_by_feat, "below_min": low_t2},
            )
        )

    if tier in ("3", "all"):
        ok3 = len(t3_names) >= 11
        results.append(
            CheckResult(
                name="tier3_lean_cross_feature_coverage",
                tier="3",
                status="PASS" if ok3 else "FAIL",
                duration_s=0.0,
                summary=f"t3_* cross-feature theorem count={len(t3_names)} (min 11 Lean + 3 Tier-4 bridges)",
                details={"count": len(t3_names), "names": t3_names},
            )
        )

    if tier in ("4", "all"):
        ok4 = len(t4_names) >= 5
        results.append(
            CheckResult(
                name="tier4_lean_application_workflows",
                tier="4",
                status="PASS" if ok4 else "FAIL",
                duration_s=0.0,
                summary=f"t4_* workflow theorem count={len(t4_names)} (min 5 Lean scenarios S3-S7)",
                details={"count": len(t4_names), "names": t4_names},
            )
        )

    if tier in ("5", "all"):
        if len(t5_names) >= 5:
            st5 = "PASS"
        elif len(t5_names) == 0 and allow_pending:
            st5 = "PENDING_IMPL"
        else:
            st5 = "FAIL"
        results.append(
            CheckResult(
                name="tier5_adversarial_hardening",
                tier="5",
                status=st5,
                duration_s=0.0,
                summary=f"t5_* adversarial theorem count={len(t5_names)}",
                details={"count": len(t5_names), "names": t5_names},
            )
        )

    # Check M2-M6 target modules and lakefile.lean registration
    present_m_files: list[Path] = []
    missing_m_files: list[str] = []
    unimported_m_mods: list[str] = []
    for _ms, rel_path, mod_name in M2_M6_MODULES:
        p = REPO_ROOT / rel_path
        if p.is_file():
            present_m_files.append(p)
            if not re.search(rf"(?m)^[ \t]*import\s+{re.escape(mod_name)}\b", stripped_src):
                unimported_m_mods.append(mod_name)
        else:
            missing_m_files.append(rel_path)

    lakefile_text = (REPO_ROOT / "lakefile.lean").read_text(encoding="utf-8", errors="replace")
    lake_registered = ".one `OperatorAlgebraGroupoidsE2ETests" in lakefile_text

    if tier in ("1", "2", "3", "5", "all"):
        if missing_m_files:
            results.append(
                CheckResult(
                    name="m2_m6_modules_presence",
                    tier=tier,
                    status=_pending_or_fail(allow_pending),
                    duration_s=0.0,
                    summary=f"Pending M2-M6 modules ({len(missing_m_files)}/{len(M2_M6_MODULES)} missing): {missing_m_files}",
                    details={
                        "present": [str(p.relative_to(REPO_ROOT)) for p in present_m_files],
                        "missing": missing_m_files,
                        "unimported": unimported_m_mods,
                    },
                )
            )
        else:
            results.append(
                CheckResult(
                    name="m2_m6_modules_presence",
                    tier=tier,
                    status="PASS" if not unimported_m_mods else "FAIL",
                    duration_s=0.0,
                    summary="All 7 M2-M6 target Lean modules exist and are imported by E2E suite"
                    if not unimported_m_mods
                    else f"Present M2-M6 modules not imported in E2E suite: {unimported_m_mods}",
                    details={
                        "present": [str(p.relative_to(REPO_ROOT)) for p in present_m_files],
                        "missing": [],
                        "unimported": unimported_m_mods,
                    },
                )
            )

        if lake_registered:
            lake_status = "PASS"
            lake_summary = "OperatorAlgebraGroupoidsE2ETests registered in InfoGeometryTestSuite.globs"
            lake_details: dict[str, Any] = {"registered": True, "m7_wiring_pending": False}
        elif require_m7_wiring:
            lake_status = "FAIL"
            lake_summary = "OperatorAlgebraGroupoidsE2ETests missing from lakefile.lean InfoGeometryTestSuite.globs (--require-m7-wiring)"
            lake_details = {"registered": False, "m7_wiring_pending": True}
        elif allow_pending:
            lake_status = "PENDING_IMPL"
            lake_summary = "OperatorAlgebraGroupoidsE2ETests not yet added to lakefile.lean (M7 wiring)"
            lake_details = {"registered": False, "m7_wiring_pending": True}
        else:
            lake_status = "SKIPPED"
            lake_summary = "OperatorAlgebraGroupoidsE2ETests not yet added to lakefile.lean (M7 wiring pending)"
            lake_details = {"registered": False, "m7_wiring_pending": True}

        results.append(
            CheckResult(
                name="lakefile_test_suite_registration",
                tier=tier,
                status=lake_status,
                duration_s=0.0,
                summary=lake_summary,
                details=lake_details,
            )
        )

    lean_files = [E2E_LEAN_PATH, *present_m_files]
    return results, lean_files


def _check_lean_quality_and_kernel(
    lean_files: list[Path],
    wait_for_build_lock: bool,
    timeout: int,
    require_m7_wiring: bool = False,
) -> list[CheckResult]:
    results: list[CheckResult] = []
    rel_files = [str(p.relative_to(REPO_ROOT)) for p in lean_files]

    # 1. OpenGauss Screener
    t0 = time.monotonic()
    og_proc = _run(
        [sys.executable, "tools/infra/opengauss_screener.py", "--strict", "--json", *rel_files],
        timeout=timeout,
    )
    og_ok = og_proc.returncode == 0
    results.append(
        CheckResult(
            name="gate_opengauss_screener_strict",
            tier="Q1",
            status="PASS" if og_ok else "FAIL",
            duration_s=round(time.monotonic() - t0, 3),
            summary="OpenGauss screener --strict passed" if og_ok else f"OpenGauss screener failed (rc={og_proc.returncode})",
            details={"stdout": og_proc.stdout[-1500:], "stderr": og_proc.stderr[-1000:]},
        )
    )

    # 2. Placeholder Audit
    t1 = time.monotonic()
    ph_proc = _run(
        [sys.executable, "tools/quality/placeholder_audit.py", "--strict", "--format", "json", *rel_files],
        timeout=timeout,
    )
    ph_ok = ph_proc.returncode == 0
    results.append(
        CheckResult(
            name="gate_placeholder_audit_strict",
            tier="Q1",
            status="PASS" if ph_ok else "FAIL",
            duration_s=round(time.monotonic() - t1, 3),
            summary="Placeholder audit --strict passed" if ph_ok else f"Placeholder audit failed (rc={ph_proc.returncode})",
            details={"stdout": ph_proc.stdout[-1500:], "stderr": ph_proc.stderr[-1000:]},
        )
    )

    # 3. Proof Proxy Staged Gate
    t2 = time.monotonic()
    pp_proc = _run(
        [sys.executable, "tools/quality/proof_proxy_staged_gate.py", "--strict", *rel_files],
        timeout=timeout,
    )
    foreign_snapshot_warnings: list[str] = []
    unexpected_pp_lines: list[str] = []
    if pp_proc.returncode == 0:
        pp_ok = True
        pp_summary = "proof_proxy_staged_gate --strict passed"
    else:
        rel_set = set(rel_files)
        raw_lines = [ln for ln in f"{pp_proc.stdout}\n{pp_proc.stderr}".splitlines() if ln.strip()]
        for ln in raw_lines:
            if ln.strip() == "proof_proxy_staged_gate: FAIL":
                continue
            m = FOREIGN_SNAPSHOT_LINE_RE.match(ln)
            if m and m.group(1) in rel_set and m.group(2) in FOREIGN_SNAPSHOT_ALLOWLIST:
                foreign_snapshot_warnings.append(ln.strip())
            else:
                unexpected_pp_lines.append(ln.strip())
        if not require_m7_wiring and foreign_snapshot_warnings and not unexpected_pp_lines:
            pp_ok = True
            pp_summary = (
                "proof_proxy_staged_gate --strict passed on owned files "
                f"(filtered {len(foreign_snapshot_warnings)} pre-existing foreign transitive snapshot warnings)"
            )
        else:
            pp_ok = False
            pp_summary = f"proof_proxy_staged_gate failed (rc={pp_proc.returncode})"

    results.append(
        CheckResult(
            name="gate_proof_proxy_staged_strict",
            tier="Q1",
            status="PASS" if pp_ok else "FAIL",
            duration_s=round(time.monotonic() - t2, 3),
            summary=pp_summary,
            details={
                "foreign_snapshot_warnings": foreign_snapshot_warnings,
                "unexpected_violations": unexpected_pp_lines,
                "stdout": pp_proc.stdout[-1500:],
                "stderr": pp_proc.stderr[-1000:],
            },
        )
    )

    # 4. Detect Hollow Theorems
    t3 = time.monotonic()
    dh_proc = _run(
        [sys.executable, "tools/quality/detect_hollow_theorems.py", "--strict", *rel_files],
        timeout=timeout,
    )
    dh_ok = dh_proc.returncode == 0
    results.append(
        CheckResult(
            name="gate_detect_hollow_theorems_strict",
            tier="Q1",
            status="PASS" if dh_ok else "FAIL",
            duration_s=round(time.monotonic() - t3, 3),
            summary="detect_hollow_theorems --strict passed" if dh_ok else f"detect_hollow_theorems failed (rc={dh_proc.returncode})",
            details={"stdout": dh_proc.stdout[-1500:], "stderr": dh_proc.stderr[-1000:]},
        )
    )

    # 5. Semantic Vacuity Gate
    t4 = time.monotonic()
    sv_proc = _run(
        [sys.executable, "tools/quality/semantic_vacuity_gate.py", "--fail-on", "error", *rel_files],
        timeout=timeout,
    )
    sv_ok = sv_proc.returncode == 0
    results.append(
        CheckResult(
            name="gate_semantic_vacuity",
            tier="Q1",
            status="PASS" if sv_ok else "FAIL",
            duration_s=round(time.monotonic() - t4, 3),
            summary="semantic_vacuity_gate passed" if sv_ok else f"semantic_vacuity_gate failed (rc={sv_proc.returncode})",
            details={"stdout": sv_proc.stdout[-1500:], "stderr": sv_proc.stderr[-1000:]},
        )
    )

    # 6. Locked Lean elaboration + E2E_AXIOM_AUDIT_PASS check
    wait_flag = "--wait-for-build-lock" if wait_for_build_lock else "--no-wait-for-build-lock"
    t5 = time.monotonic()
    try:
        lean_proc = _run(
            [sys.executable, "tools/infra/run_locked_lean.py", wait_flag, E2E_LEAN_REL],
            timeout=timeout,
        )
        combined = f"{lean_proc.stdout}\n{lean_proc.stderr}"
        has_pass_marker = "E2E_AXIOM_AUDIT_PASS" in combined
        lean_ok = lean_proc.returncode == 0 and has_pass_marker
        results.append(
            CheckResult(
                name="lean_locked_elaboration_and_self_audit",
                tier="Q1",
                status="PASS" if lean_ok else "FAIL",
                duration_s=round(time.monotonic() - t5, 3),
                summary="Locked Lean elaboration passed with E2E_AXIOM_AUDIT_PASS"
                if lean_ok
                else f"Locked Lean failed (rc={lean_proc.returncode}, marker={has_pass_marker})",
                details={"stdout": lean_proc.stdout[-2000:], "stderr": lean_proc.stderr[-1500:]},
            )
        )
    except subprocess.TimeoutExpired:
        results.append(
            CheckResult(
                name="lean_locked_elaboration_and_self_audit",
                tier="Q1",
                status="FAIL",
                duration_s=round(time.monotonic() - t5, 3),
                summary=f"run_locked_lean.py timed out after {timeout}s",
            )
        )

    # 7. Temp .olean compile + tools/infra/axiom_check.lean kernel replay
    t6 = time.monotonic()
    try:
        tmp_parent = REPO_ROOT / ".lake" / "build"
        tmp_parent.mkdir(parents=True, exist_ok=True)
        with tempfile.TemporaryDirectory(prefix="opalg_e2e_olean_", dir=str(tmp_parent)) as tmp_dir:
            tmp_olean = Path(tmp_dir) / "OperatorAlgebraGroupoidsE2ETests.olean"
            comp_proc = _run(
                [sys.executable, "tools/infra/run_locked_lean.py", wait_flag, E2E_LEAN_REL, "-o", str(tmp_olean)],
                timeout=timeout,
            )
            if comp_proc.returncode != 0 or not tmp_olean.is_file():
                results.append(
                    CheckResult(
                        name="lean_temp_olean_axiom_replay",
                        tier="Q1",
                        status="FAIL",
                        duration_s=round(time.monotonic() - t6, 3),
                        summary=f"Temp .olean compilation failed (rc={comp_proc.returncode})",
                        details={"stdout": comp_proc.stdout[-1500:], "stderr": comp_proc.stderr[-1500:]},
                    )
                )
            else:
                flock_cmd = ["flock"]
                if not wait_for_build_lock:
                    flock_cmd.append("-n")
                flock_cmd.extend(
                    ["-s", str(BUILD_LOCK_PATH), "lake", "env", "lean", "--run", "tools/infra/axiom_check.lean", str(tmp_olean)]
                )
                rep_proc = _run(flock_cmd, timeout=timeout)
                pass_marker = f"MODULE_RESULT:{tmp_olean}:PASS"
                rep_ok = rep_proc.returncode == 0 and pass_marker in rep_proc.stdout
                results.append(
                    CheckResult(
                        name="lean_temp_olean_axiom_replay",
                        tier="Q1",
                        status="PASS" if rep_ok else "FAIL",
                        duration_s=round(time.monotonic() - t6, 3),
                        summary="Temp .olean axiom_check.lean replay PASS"
                        if rep_ok
                        else f"Temp .olean axiom_check.lean replay FAIL (rc={rep_proc.returncode})",
                        details={"stdout": rep_proc.stdout[-1500:], "stderr": rep_proc.stderr[-1500:]},
                    )
                )
    except subprocess.TimeoutExpired:
        results.append(
            CheckResult(
                name="lean_temp_olean_axiom_replay",
                tier="Q1",
                status="FAIL",
                duration_s=round(time.monotonic() - t6, 3),
                summary=f"Temp .olean axiom replay timed out after {timeout}s",
            )
        )

    return results


def parse_args(argv: list[str] | None = None) -> argparse.Namespace:
    parser = argparse.ArgumentParser(
        description="E2E verification runner for Operator Algebras, Groupoids, and Erlangen Correspondences."
    )
    parser.add_argument(
        "--tier",
        choices=("1", "2", "3", "4", "5", "all"),
        default="all",
        help="Verification tier to execute (default: all).",
    )
    parser.add_argument(
        "--allow-pending-impl",
        action="store_true",
        help="Allow not-yet-implemented M1 literature or M2-M6 modules to report PENDING_IMPL with exit 0 if all present checks pass.",
    )
    parser.add_argument(
        "--skip-lean",
        action="store_true",
        help="Skip invoking Lean/Lake quality gates and Lean compiler checks.",
    )
    parser.add_argument(
        "--json",
        action="store_true",
        help="Emit machine-readable JSON report on stdout.",
    )
    parser.add_argument(
        "--wait-for-build-lock",
        dest="wait_for_build_lock",
        action="store_true",
        default=True,
        help="Wait for /tmp/info-geometry-build.lock (default: True).",
    )
    parser.add_argument(
        "--no-wait-for-build-lock",
        dest="wait_for_build_lock",
        action="store_false",
        help="Fail immediately if /tmp/info-geometry-build.lock is held.",
    )
    parser.add_argument(
        "--require-m7-wiring",
        action="store_true",
        default=False,
        help="Require M7 lakefile.lean registration and unfiltered proof_proxy_staged_gate.py --strict pass (default: False).",
    )
    parser.add_argument(
        "--timeout",
        type=int,
        default=900,
        help="Timeout in seconds per Lean/gate subprocess (default: 900).",
    )
    return parser.parse_args(argv)


def main(argv: list[str] | None = None) -> int:
    args = parse_args(argv)
    t_start = time.monotonic()
    results: list[CheckResult] = []
    lean_files: list[Path] = []

    if args.tier in ("4", "all"):
        results.extend(_check_tier4_literature_provenance(args.allow_pending_impl))

    if args.tier in ("1", "2", "3", "4", "5", "all"):
        static_res, lean_files = _check_lean_static_and_counts(
            args.tier, args.allow_pending_impl, args.require_m7_wiring
        )
        results.extend(static_res)

    if not args.skip_lean and lean_files:
        results.extend(
            _check_lean_quality_and_kernel(
                lean_files=lean_files,
                wait_for_build_lock=args.wait_for_build_lock,
                timeout=args.timeout,
                require_m7_wiring=args.require_m7_wiring,
            )
        )
    elif args.skip_lean:
        results.append(
            CheckResult(
                name="lean_gates_and_kernel_checks",
                tier="Q1",
                status="SKIPPED",
                duration_s=0.0,
                summary="Skipped Lean/gate invocations via --skip-lean",
            )
        )

    counts = {
        "PASS": sum(1 for r in results if r.status == "PASS"),
        "FAIL": sum(1 for r in results if r.status == "FAIL"),
        "PENDING_IMPL": sum(1 for r in results if r.status == "PENDING_IMPL"),
        "SKIPPED": sum(1 for r in results if r.status == "SKIPPED"),
    }
    overall_ok = counts["FAIL"] == 0 and (args.allow_pending_impl or counts["PENDING_IMPL"] == 0)

    payload = {
        "suite": "operator_algebra_groupoids_e2e",
        "tier": args.tier,
        "allow_pending_impl": args.allow_pending_impl,
        "require_m7_wiring": args.require_m7_wiring,
        "skip_lean": args.skip_lean,
        "overall_status": "PASS" if overall_ok else "FAIL",
        "duration_s": round(time.monotonic() - t_start, 3),
        "counts": counts,
        "checks": [asdict(r) for r in results],
    }

    if args.json:
        print(json.dumps(payload, indent=2))
    else:
        print(f"=== Operator Algebra & Groupoids E2E (tier={args.tier}, overall={payload['overall_status']}) ===")
        for r in results:
            print(f"[{r.status:12s}] ({r.tier}) {r.name}: {r.summary} ({r.duration_s}s)")
        print(f"Summary: {counts}")

    return 0 if overall_ok else 1


if __name__ == "__main__":
    raise SystemExit(main())
