#!/usr/bin/env python3
"""Opaque-box 4-tier + --self-test E2E verification harness for InfoGeometry (5,5) pillars."""

from __future__ import annotations

import argparse
from dataclasses import asdict
import json
from pathlib import Path
import sys
import tempfile
from typing import Any

# Ensure local sibling imports resolve regardless of cwd
_THIS_DIR = Path(__file__).resolve().parent
if str(_THIS_DIR) not in sys.path:
    sys.path.insert(0, str(_THIS_DIR))

from gates import (
    check_apache_header,
    check_preserved_files,
    run_detect_hollow_theorems,
    run_full_static_gate_suite,
    run_placeholder_audit,
    run_selftest_negative_fixtures,
    run_semantic_vacuity_gate,
)
from probes import (
    ResolvedContract,
    _parse_axiom_check_stdout,
    build_selftest_pos_probe,
    build_tier1_probe,
    build_tier2_axiom_probe,
    build_tier3_probe,
    build_tier4_probe,
    ephemeral_repo_probe_dir,
    extract_lean_declarations,
    parse_lean_error_lines,
    parse_print_axioms,
    resolve_contract_symbols,
    run_axiom_check_modules,
    run_locked_lake_build,
    run_locked_lean,
)
from specs import (
    BridgeSpec,
    DIMENSION_INVARIANTS,
    FEATURES,
    FEATURES_BY_ID,
    FeatureSpec,
    PILLAR_MODULES,
    PILLAR_MODULES_BY_NAME,
    REFERENCE_OWNERS,
    REPO_ROOT,
    SUPPORTING_OWNERS,
    TIER3_BRIDGES,
    TIER4_SCENARIOS,
    Tier4ScenarioSpec,
)


STATUS_PASS = "PASS"
STATUS_FAIL = "FAIL"
STATUS_PENDING = "PENDING_IMPL"
STATUS_SKIPPED = "SKIPPED"


def _olean_path_for_module(module: str) -> Path:
    return REPO_ROOT / ".lake" / "build" / "lib" / "lean" / Path(*module.split(".")).with_suffix(".olean")


def _summarize_checks(checks: list[dict[str, Any]]) -> dict[str, int]:
    counts = {
        STATUS_PASS: 0,
        STATUS_FAIL: 0,
        STATUS_PENDING: 0,
        STATUS_SKIPPED: 0,
    }
    for item in checks:
        st = item.get("status", STATUS_FAIL)
        counts[st] = counts.get(st, 0) + 1
    counts["total"] = len(checks)
    return counts


def _attribute_errors_to_sections(
    diag_errors: list[tuple[int, str]],
    section_spans: dict[str, tuple[int, int]],
) -> tuple[dict[str, list[str]], list[str]]:
    """Map `(line, msg)` diagnostics into section-specific buckets plus global unattributed errors."""
    by_section: dict[str, list[str]] = {sec: [] for sec in section_spans}
    global_errors: list[str] = []
    for line_no, msg in diag_errors:
        matched_sec: str | None = None
        for sec, (start_ln, end_ln) in section_spans.items():
            if start_ln <= line_no <= end_ln:
                matched_sec = sec
                break
        if matched_sec is not None:
            by_section[matched_sec].append(f"L{line_no}: {msg}")
        else:
            global_errors.append(f"L{line_no}: {msg}")
    return by_section, global_errors


def _run_selftest_part_e_probes_regression() -> dict[str, Any]:
    """Part E: Pure-Python regression checks for `probes.py` parser, resolver, and axiom checks."""
    subchecks: dict[str, bool] = {}
    failures: list[str] = []

    # 1. Proof-body truncation, Lean char literal '"', dotted namespace end, mutual ... end
    lean_sample = """
namespace Outer.Inner
def quoteChar : Char := '"'
theorem innocent (n : Nat) : n = n := by
  have h : 1920 < 3840 := by omega
  rfl
mutual
  def mutA : Nat := 1
  def mutB : Nat := 2
end
theorem after_mutual : True := trivial
end Inner
theorem outside_inner : True := trivial
"""
    _, decls = extract_lean_declarations(lean_sample)
    by_q = {d.qualified_name: d for d in decls}

    subchecks["char_literal_not_swallowing"] = "Outer.Inner.after_mutual" in by_q
    if not subchecks["char_literal_not_swallowing"]:
        failures.append(f"char literal swallowed declarations; got {list(by_q)}")

    innocent = by_q.get("Outer.Inner.innocent")
    subchecks["proof_body_truncated"] = (
        innocent is not None and "1920" not in innocent.signature and ":=" not in innocent.signature
    )
    if not subchecks["proof_body_truncated"]:
        failures.append(f"proof body leaked into signature: {innocent}")

    subchecks["mutual_end_preserves_ns"] = "Outer.Inner.after_mutual" in by_q
    subchecks["dotted_end_pops_inner"] = "Outer.outside_inner" in by_q
    if not subchecks["dotted_end_pops_inner"]:
        failures.append(f"dotted `end Inner` failed; got {list(by_q)}")

    # 2. resolve_contract_symbols: wrong namespace, wrong type on preferred_names, regex_fallback dedup
    with tempfile.TemporaryDirectory(prefix="cl55_probes_reg_") as tmp_dir:
        tmp_path = Path(tmp_dir)
        wrong_ns_file = tmp_path / "WrongNs.lean"
        wrong_ns_file.write_text(
            "namespace CompletelyWrongNamespace\n"
            "theorem H10_charpoly (k : Fin 5) : (H10 k).charpoly = X ^ 8 * (X - 1) * (X + 1) := by sorry\n"
            "end CompletelyWrongNamespace\n",
            encoding="utf-8",
        )
        f7 = FEATURES_BY_ID[7]
        res_wrong_ns = resolve_contract_symbols(wrong_ns_file, f7)
        subchecks["wrong_namespace_rejected"] = all(r.resolved is None for r in res_wrong_ns)
        if not subchecks["wrong_namespace_rejected"]:
            failures.append("resolve_contract_symbols matched wrong namespace")

        bogus_type_file = tmp_path / "BogusType.lean"
        bogus_type_file.write_text(
            f"namespace {f7.target_namespace}\n"
            "def H10_mulVec_wPlus (k : Fin 5) : Fin 5 := k\n"
            "theorem H10_mulVec_wMinus (k : Fin 5) : k = k := rfl\n"
            "def wittEigenBasis : Nat := 0\n"
            "theorem H10_charpoly (k : Fin 5) : k = k := rfl\n"
            "end InfoGeometry.Orthogonal.O55CartanCharPoly\n",
            encoding="utf-8",
        )
        res_bogus = resolve_contract_symbols(bogus_type_file, f7)
        subchecks["bogus_type_preferred_rejected"] = all(r.resolved is None for r in res_bogus)
        if not subchecks["bogus_type_preferred_rejected"]:
            failures.append(f"resolve_contract_symbols accepted bogus types: {res_bogus}")

        f2 = FEATURES_BY_ID[2]
        dedup_file = tmp_path / "DedupTest.lean"
        dedup_file.write_text(
            f"namespace {f2.target_namespace}\n"
            "def onlyOneHom : OrthogonalGroup55 →* ℤˣ := 1\n"
            "end InfoGeometry.Canonical.Orthogonal55FourComponents\n",
            encoding="utf-8",
        )
        res_dedup = resolve_contract_symbols(dedup_file, f2)
        det_plus_ok = res_dedup[0].resolved is not None
        det_minus_missing = res_dedup[1].resolved is None
        subchecks["regex_fallback_dedup"] = det_plus_ok and det_minus_missing
        if not subchecks["regex_fallback_dedup"]:
            failures.append("regex_fallback allowed one declaration to satisfy two contracts")

    # 3. parse_print_axioms: union repeated decls + fail on empty output / empty expected_decls
    dup_out = "'A.b' depends on axioms: [sorryAx]\n'A.b' depends on axioms: [propext]\n"
    dup_res = parse_print_axioms(dup_out, ["A.b"])
    subchecks["parse_axioms_unions_dups"] = (not dup_res.passed) and ("A.b" in dup_res.disallowed_by_decl)
    if not subchecks["parse_axioms_unions_dups"]:
        failures.append(f"parse_print_axioms failed to union duplicate decl: {dup_res}")

    empty_res = parse_print_axioms("", expected_decls=[])
    subchecks["parse_axioms_empty_fails"] = not empty_res.passed
    if not subchecks["parse_axioms_empty_fails"]:
        failures.append("parse_print_axioms passed on empty output with expected_decls=[]")

    # 4. _parse_axiom_check_stdout: ignores [tag] log noise before JSON array
    noisy_stdout = (
        "Checking 1 module(s)...\n"
        "  [warning] some non-json diagnostic [123]\n"
        '[\n  {"module": "InfoGeometry.Clifford.Clifford55", "passed": true}\n]\n'
        "Axiom check summary: 1 passed, 0 failed.\n"
    )
    parsed_arr, parse_err = _parse_axiom_check_stdout(noisy_stdout)
    subchecks["axiom_check_json_with_noise"] = (
        parse_err is None
        and len(parsed_arr) == 1
        and parsed_arr[0].get("module") == "InfoGeometry.Clifford.Clifford55"
    )
    if not subchecks["axiom_check_json_with_noise"]:
        failures.append(f"_parse_axiom_check_stdout failed on noisy stdout: err={parse_err}, arr={parsed_arr}")

    return {
        "id": "selftest_E_probes_parser_and_resolver",
        "part": "E",
        "description": "Regression checks for Lean declaration parser, namespace/type resolver, axiom unioning, and JSON parsing",
        "status": STATUS_PASS if not failures and all(subchecks.values()) else STATUS_FAIL,
        "subchecks": subchecks,
        "failures": failures,
    }


def run_self_test(
    *,
    skip_lean: bool = False,
    wait_for_lock: bool = True,
    timeout: int = 900,
) -> dict[str, Any]:
    """Validate the E2E harness against existing reference owners and synthetic negative fixtures."""
    checks: list[dict[str, Any]] = []

    # Part A1: Presence of .lean and .olean for all 8 reference + 12 supporting owners
    all_owners = list(REFERENCE_OWNERS) + list(SUPPORTING_OWNERS)
    missing_sources: list[str] = []
    missing_oleans: list[str] = []
    for owner in all_owners:
        if not (REPO_ROOT / owner.rel_path).is_file():
            missing_sources.append(owner.rel_path)
        if not _olean_path_for_module(owner.module).is_file():
            missing_oleans.append(owner.module)
    checks.append(
        {
            "id": "selftest_A1_owner_artifacts",
            "part": "A",
            "description": f"Source (.lean) and compiled (.olean) presence for {len(REFERENCE_OWNERS)} reference + {len(SUPPORTING_OWNERS)} supporting owners",
            "status": STATUS_PASS if (not missing_sources and not missing_oleans) else STATUS_FAIL,
            "missing_sources": missing_sources,
            "missing_oleans": missing_oleans,
        }
    )

    # Part A2: Static hygiene on 8 reference owners (distinguishing legacy notes)
    ref_paths = [REPO_ROOT / o.rel_path for o in REFERENCE_OWNERS if (REPO_ROOT / o.rel_path).is_file()]
    headered_ref_paths = [
        REPO_ROOT / o.rel_path
        for o in REFERENCE_OWNERS
        if o.has_2026_header and (REPO_ROOT / o.rel_path).is_file()
    ]
    legacy_header_absent = [o.rel_path for o in REFERENCE_OWNERS if not o.has_2026_header]

    hdr_failures: list[str] = []
    for p in headered_ref_paths:
        res = check_apache_header(p)
        if not res.passed:
            hdr_failures.extend(res.details)

    ph_res = run_placeholder_audit(ref_paths, strict=True)
    hollow_res = run_detect_hollow_theorems(ref_paths, strict=True)
    strict_vac_paths = [
        REPO_ROOT / o.rel_path
        for o in REFERENCE_OWNERS
        if o.known_legacy_vacuity_note is None and (REPO_ROOT / o.rel_path).is_file()
    ]
    vac_res = run_semantic_vacuity_gate(strict_vac_paths, fail_on="error")

    a2_passed = not hdr_failures and ph_res.passed and hollow_res.passed and vac_res.passed
    checks.append(
        {
            "id": "selftest_A2_reference_static_hygiene",
            "part": "A",
            "description": "Static quality hygiene across 8 reference owners (headers on headered owners, zero placeholders/hollows/vacuity errors)",
            "status": STATUS_PASS if a2_passed else STATUS_FAIL,
            "header_failures": hdr_failures,
            "legacy_unheadered_owners_info": legacy_header_absent,
            "placeholder_audit": asdict(ph_res),
            "detect_hollow_theorems": asdict(hollow_res),
            "semantic_vacuity_gate_7_clean_owners": asdict(vac_res),
            "known_legacy_vacuity_notes": [
                {"module": o.module, "note": o.known_legacy_vacuity_note}
                for o in REFERENCE_OWNERS
                if o.known_legacy_vacuity_note
            ],
        }
    )

    # Part A3 & Part B: Lean elaboration + collectAxioms + #print axioms + .olean kernel replay
    if skip_lean:
        checks.append(
            {
                "id": "selftest_A3_batched_lean_probe",
                "part": "A",
                "description": "Batched Lean probe importing all 20 reference/supporting owners with #print axioms",
                "status": STATUS_SKIPPED,
                "reason": "--skip-lean",
            }
        )
        checks.append(
            {
                "id": "selftest_B_olean_kernel_replay",
                "part": "B",
                "description": "axiom_check.py .olean kernel replay on all 8 reference owners",
                "status": STATUS_SKIPPED,
                "reason": "--skip-lean",
            }
        )
    else:
        probe_src, probe_modules, qual_decls = build_selftest_pos_probe()
        with ephemeral_repo_probe_dir("cl55_e2e_selftest_pos_") as probe_dir:
            probe_file = probe_dir / "SelftestPos.lean"
            probe_file.write_text(probe_src, encoding="utf-8")
            lean_res = run_locked_lean(probe_file, wait_for_lock=wait_for_lock, timeout=timeout)
        combined = f"{lean_res.stdout}\n{lean_res.stderr}"
        axiom_parse = parse_print_axioms(combined, qual_decls)
        audit_marker_ok = "CL55_E2E_AXIOM_AUDIT_PASS:" in combined
        a3_ok = lean_res.returncode == 0 and axiom_parse.passed and audit_marker_ok
        checks.append(
            {
                "id": "selftest_A3_batched_lean_probe",
                "part": "A",
                "description": f"Batched Lean probe over {len(probe_modules)} owners and {len(qual_decls)} verified declarations",
                "status": STATUS_PASS if a3_ok else STATUS_FAIL,
                "returncode": lean_res.returncode,
                "audit_marker_ok": audit_marker_ok,
                "checked_decls_count": len(qual_decls),
                "missing_decls": axiom_parse.missing_decls,
                "disallowed_by_decl": axiom_parse.disallowed_by_decl,
                "stderr_tail": lean_res.stderr.splitlines()[-20:] if not a3_ok else [],
                "stdout_tail": lean_res.stdout.splitlines()[-20:] if not a3_ok else [],
            }
        )

        # Part B: axiom_check.py called WITHOUT holding an outer lock
        ax_report = run_axiom_check_modules([o.module for o in REFERENCE_OWNERS], batch_size=16, timeout=timeout)
        checks.append(
            {
                "id": "selftest_B_olean_kernel_replay",
                "part": "B",
                "description": "tools/infra/axiom_check.py --quiet --json on all 8 reference owners",
                "status": STATUS_PASS if ax_report.passed else STATUS_FAIL,
                "returncode": ax_report.returncode,
                "error": ax_report.error,
                "modules": ax_report.results,
            }
        )

    # Part C: Negative detection fixtures
    neg_reports = run_selftest_negative_fixtures(
        skip_lean=skip_lean,
        wait_for_lock=wait_for_lock,
        timeout=timeout,
    )
    for rep in neg_reports:
        st = STATUS_SKIPPED if rep.get("skipped") else (STATUS_PASS if rep["passed"] else STATUS_FAIL)
        checks.append(
            {
                "id": f"selftest_C_{rep['fixture']}",
                "part": "C",
                "description": rep["description"],
                "status": st,
                **{k: v for k, v in rep.items() if k not in {"fixture", "description", "passed", "skipped"}},
            }
        )

    # Part D: Preserved-files baseline check
    pres_res = check_preserved_files(REPO_ROOT)
    checks.append(
        {
            "id": "selftest_D_preserved_files",
            "part": "D",
            "description": "Preserved files (lakefile.* untouched; InfoGeometry.lean / All.lean free of M1–M7 edits)",
            "status": STATUS_PASS if pres_res.passed else STATUS_FAIL,
            "details": pres_res.details,
            "warnings": pres_res.warnings,
            "files": pres_res.raw,
        }
    )

    # Part E: Parser, resolver, axiom-union, and JSON extraction regression checks
    checks.append(_run_selftest_part_e_probes_regression())

    return {
        "mode": "self-test",
        "summary": _summarize_checks(checks),
        "checks": checks,
    }


def _selected_features(feature_ids: list[int] | None) -> list[FeatureSpec]:
    if not feature_ids:
        return list(FEATURES)
    return [FEATURES_BY_ID[fid] for fid in feature_ids]


def run_tier1(
    *,
    feature_ids: list[int] | None = None,
    skip_lean: bool = False,
    wait_for_lock: bool = True,
    timeout: int = 300,
) -> dict[str, Any]:
    """Tier 1: Isolated per-feature verification (Features #1–#20)."""
    checks: list[dict[str, Any]] = []
    targets = [
        f for f in _selected_features(feature_ids)
        if f.feature_id <= 20 or (feature_ids and f.feature_id in feature_ids)
    ]

    ready_modules: list[str] = []
    ready_decls: list[str] = []
    ready_feature_checks: list[dict[str, Any]] = []
    ready_feature_pairs: list[tuple[FeatureSpec, list[ResolvedContract]]] = []

    for feat in targets:
        mod_spec = PILLAR_MODULES_BY_NAME[feat.target_module]
        lean_path = REPO_ROOT / mod_spec.rel_path
        if not lean_path.is_file():
            checks.append(
                {
                    "id": f"tier1_F{feat.feature_id:02d}_{feat.code}",
                    "feature_id": feat.feature_id,
                    "module": feat.target_module,
                    "description": feat.title,
                    "status": STATUS_PENDING,
                    "reason": f"Target module not yet implemented: {mod_spec.rel_path}",
                }
            )
            continue

        resolved = resolve_contract_symbols(lean_path, feat)
        missing_contracts = [r.contract.description for r in resolved if r.resolved is None]
        resolved_names = [r.resolved.qualified_name for r in resolved if r.resolved is not None]
        if missing_contracts:
            checks.append(
                {
                    "id": f"tier1_F{feat.feature_id:02d}_{feat.code}",
                    "feature_id": feat.feature_id,
                    "module": feat.target_module,
                    "description": feat.title,
                    "status": STATUS_FAIL,
                    "missing_contracts": missing_contracts,
                    "resolved_contracts": [
                        {
                            "qualified_name": r.resolved.qualified_name,
                            "mode": r.resolution_mode,
                        }
                        for r in resolved
                        if r.resolved is not None
                    ],
                }
            )
            continue

        ready_modules.append(feat.target_module)
        ready_decls.extend(resolved_names)
        ready_feature_pairs.append((feat, resolved))
        entry = {
            "id": f"tier1_F{feat.feature_id:02d}_{feat.code}",
            "feature_id": feat.feature_id,
            "module": feat.target_module,
            "description": feat.title,
            "status": STATUS_PASS,
            "resolved_contracts": [
                {
                    "qualified_name": r.resolved.qualified_name,
                    "mode": r.resolution_mode,
                    "line": r.resolved.line_number,
                }
                for r in resolved
                if r.resolved is not None
            ],
            "decl_names": resolved_names,
        }
        ready_feature_checks.append(entry)
        checks.append(entry)

    if ready_modules and not skip_lean:
        unique_mods = list(dict.fromkeys(ready_modules))
        build_res = run_locked_lake_build(unique_mods, wait_for_lock=wait_for_lock, timeout=max(timeout, 600))
        if build_res.returncode != 0:
            for item in ready_feature_checks:
                item["status"] = STATUS_FAIL
                item["build_error"] = f"run_locked_lake_build failed (rc={build_res.returncode})"
            checks.append(
                {
                    "id": "tier1_lake_build",
                    "description": f"Build ready Tier 1 modules ({len(unique_mods)})",
                    "status": STATUS_FAIL,
                    "returncode": build_res.returncode,
                    "stderr_tail": build_res.stderr.splitlines()[-25:],
                    "stdout_tail": build_res.stdout.splitlines()[-25:],
                }
            )
        else:
            unique_decls = list(dict.fromkeys(ready_decls))
            probe_src, section_spans = build_tier1_probe(ready_feature_pairs)
            with ephemeral_repo_probe_dir("cl55_e2e_tier1_") as probe_dir:
                probe_file = probe_dir / "Tier1Probe.lean"
                probe_file.write_text(probe_src, encoding="utf-8")
                lean_res = run_locked_lean(probe_file, wait_for_lock=wait_for_lock, timeout=timeout)
            combined = f"{lean_res.stdout}\n{lean_res.stderr}"
            axiom_parse = parse_print_axioms(combined, unique_decls)
            diag_errors = parse_lean_error_lines(combined)
            errors_by_sec, global_errors = _attribute_errors_to_sections(diag_errors, section_spans)
            audit_ok = "CL55_E2E_AXIOM_AUDIT_PASS:" in combined
            meta_ok = "CL55_E2E_META_CHECK_PASS:" in combined
            probe_ok = lean_res.returncode == 0 and axiom_parse.passed and audit_ok and meta_ok

            if not probe_ok:
                for item in ready_feature_checks:
                    sec_id = f"Tier1_F{item['feature_id']:02d}"
                    sec_errs = errors_by_sec.get(sec_id, [])
                    decls = item.get("decl_names", [])
                    bad_ax = [
                        d for d in decls
                        if d in axiom_parse.disallowed_by_decl or d in axiom_parse.missing_decls
                    ]
                    if sec_errs or global_errors or bad_ax or not audit_ok or not meta_ok:
                        item["status"] = STATUS_FAIL
                        if bad_ax:
                            item["axiom_failures"] = bad_ax
                        if sec_errs or global_errors:
                            item["lean_errors"] = sec_errs + global_errors

            checks.append(
                {
                    "id": "tier1_kernel_probe",
                    "description": f"Consolidated Tier 1 Lean kernel, Meta, example & #print axioms probe ({len(unique_decls)} declarations)",
                    "status": STATUS_PASS if probe_ok else STATUS_FAIL,
                    "returncode": lean_res.returncode,
                    "audit_marker_ok": audit_ok,
                    "meta_marker_ok": meta_ok,
                    "missing_decls": axiom_parse.missing_decls,
                    "disallowed_by_decl": axiom_parse.disallowed_by_decl,
                    "stderr_tail": lean_res.stderr.splitlines()[-25:] if not probe_ok else [],
                    "stdout_tail": lean_res.stdout.splitlines()[-25:] if not probe_ok else [],
                }
            )
    elif ready_modules and skip_lean:
        checks.append(
            {
                "id": "tier1_kernel_probe",
                "description": "Consolidated Tier 1 Lean kernel probe",
                "status": STATUS_SKIPPED,
                "reason": "--skip-lean",
            }
        )

    return {
        "tier": 1,
        "name": "Tier 1 — Feature Coverage",
        "summary": _summarize_checks(checks),
        "checks": checks,
    }


def run_tier2(
    *,
    feature_ids: list[int] | None = None,
    skip_lean: bool = False,
    wait_for_lock: bool = True,
    timeout: int = 300,
) -> dict[str, Any]:
    """Tier 2: Boundary, axiom, header, policy, preserved-file & non-triviality hygiene."""
    checks: list[dict[str, Any]] = []

    pres_res = check_preserved_files(REPO_ROOT)
    checks.append(
        {
            "id": "tier2_preserved_files",
            "description": "Preserved files (lakefile.* untouched; InfoGeometry.lean / All.lean free of M1–M7 edits)",
            "status": STATUS_PASS if pres_res.passed else STATUS_FAIL,
            "details": pres_res.details,
            "warnings": pres_res.warnings,
            "files": pres_res.raw,
        }
    )

    if feature_ids:
        target_mod_names = list(dict.fromkeys(FEATURES_BY_ID[fid].target_module for fid in feature_ids))
        target_specs = [PILLAR_MODULES_BY_NAME[m] for m in target_mod_names]
    else:
        target_specs = list(PILLAR_MODULES)

    existing_paths: list[Path] = []
    existing_modules: list[str] = []
    for spec in target_specs:
        full_path = REPO_ROOT / spec.rel_path
        if not full_path.is_file():
            checks.append(
                {
                    "id": f"tier2_pending_{spec.milestone}_{spec.module.rsplit('.', 1)[-1]}",
                    "milestone": spec.milestone,
                    "module": spec.module,
                    "description": f"Static & axiom hygiene for {spec.rel_path}",
                    "status": STATUS_PENDING,
                    "reason": f"Target file not yet created: {spec.rel_path}",
                }
            )
        else:
            existing_paths.append(full_path)
            existing_modules.append(spec.module)

    if existing_paths:
        suite = run_full_static_gate_suite(
            existing_paths,
            require_header=True,
            require_explicit_binders=True,
            strict=True,
        )
        for gate_name, res in suite.items():
            checks.append(
                {
                    "id": f"tier2_gate_{gate_name}",
                    "description": f"Static quality gate `{gate_name}` across {len(existing_paths)} task-owned file(s)",
                    "status": STATUS_PASS if res.passed else STATUS_FAIL,
                    "details": res.details,
                    "warnings": res.warnings,
                    "raw": res.raw,
                }
            )

        if not skip_lean:
            build_res = run_locked_lake_build(existing_modules, wait_for_lock=wait_for_lock, timeout=max(timeout, 600))
            if build_res.returncode != 0:
                checks.append(
                    {
                        "id": "tier2_lake_build",
                        "description": f"Lake build across {len(existing_modules)} existing M1–M7 module(s)",
                        "status": STATUS_FAIL,
                        "returncode": build_res.returncode,
                        "stderr_tail": build_res.stderr.splitlines()[-25:],
                    }
                )
            else:
                probe_src = build_tier2_axiom_probe(existing_modules)
                with ephemeral_repo_probe_dir("cl55_e2e_tier2_") as probe_dir:
                    probe_file = probe_dir / "Tier2AxiomProbe.lean"
                    probe_file.write_text(probe_src, encoding="utf-8")
                    lean_res = run_locked_lean(probe_file, wait_for_lock=wait_for_lock, timeout=timeout)
                combined = f"{lean_res.stdout}\n{lean_res.stderr}"
                ok = lean_res.returncode == 0 and "CL55_E2E_AXIOM_AUDIT_PASS:" in combined
                checks.append(
                    {
                        "id": "tier2_transitive_axiom_audit",
                        "description": f"Transitive Lean.collectAxioms audit across all constants in {len(existing_modules)} module(s)",
                        "status": STATUS_PASS if ok else STATUS_FAIL,
                        "returncode": lean_res.returncode,
                        "stderr_tail": lean_res.stderr.splitlines()[-25:] if not ok else [],
                        "stdout_tail": lean_res.stdout.splitlines()[-15:] if not ok else [],
                    }
                )
        else:
            checks.append(
                {
                    "id": "tier2_transitive_axiom_audit",
                    "description": "Transitive Lean.collectAxioms audit on M1–M7 modules",
                    "status": STATUS_SKIPPED,
                    "reason": "--skip-lean",
                }
            )

    return {
        "tier": 2,
        "name": "Tier 2 — Boundary, Axiom & Policy Hygiene",
        "summary": _summarize_checks(checks),
        "checks": checks,
    }


def run_tier3(
    *,
    feature_ids: list[int] | None = None,
    skip_lean: bool = False,
    wait_for_lock: bool = True,
    timeout: int = 300,
) -> dict[str, Any]:
    """Tier 3: Cross-feature integration bridges across M1–M6 and reference owners."""
    checks: list[dict[str, Any]] = []
    fset = set(feature_ids) if feature_ids else None
    bridges = [b for b in TIER3_BRIDGES if fset is None or fset.intersection(b.feature_ids)]

    ready_modules: list[str] = []
    ready_decls: list[str] = []
    ready_bridges: list[dict[str, Any]] = []
    ready_bridge_entries: list[tuple[BridgeSpec, dict[int, list[ResolvedContract]]]] = []

    for bridge in bridges:
        missing_mods = [
            m for m in bridge.required_modules
            if not (REPO_ROOT / PILLAR_MODULES_BY_NAME[m].rel_path).is_file()
        ]
        if missing_mods:
            checks.append(
                {
                    "id": f"tier3_{bridge.bridge_id}",
                    "description": bridge.title,
                    "status": STATUS_PENDING,
                    "missing_modules": missing_mods,
                }
            )
            continue

        bridge_decls: list[str] = []
        missing_contracts: list[str] = []
        resolved_by_feat: dict[int, list[ResolvedContract]] = {}
        for fid in bridge.feature_ids:
            feat = FEATURES_BY_ID[fid]
            lean_path = REPO_ROOT / PILLAR_MODULES_BY_NAME[feat.target_module].rel_path
            rc_list = resolve_contract_symbols(lean_path, feat)
            resolved_by_feat[fid] = rc_list
            for rc in rc_list:
                if rc.resolved is None:
                    missing_contracts.append(f"F{fid}: {rc.contract.description}")
                else:
                    bridge_decls.append(rc.resolved.qualified_name)

        if missing_contracts:
            checks.append(
                {
                    "id": f"tier3_{bridge.bridge_id}",
                    "description": bridge.title,
                    "status": STATUS_FAIL,
                    "missing_contracts": missing_contracts,
                }
            )
            continue

        all_bridge_decls = list(dict.fromkeys([*bridge_decls, *bridge.required_ref_decls]))
        ready_modules.extend(bridge.required_modules)
        ready_decls.extend(all_bridge_decls)
        ready_bridge_entries.append((bridge, resolved_by_feat))
        item = {
            "id": f"tier3_{bridge.bridge_id}",
            "bridge_id": bridge.bridge_id,
            "description": bridge.title,
            "status": STATUS_PASS,
            "decl_count": len(all_bridge_decls),
            "decl_names": all_bridge_decls,
        }
        ready_bridges.append(item)
        checks.append(item)

    if ready_bridges and not skip_lean:
        unique_mods = list(dict.fromkeys(ready_modules))
        unique_decls = list(dict.fromkeys(ready_decls))
        build_res = run_locked_lake_build(unique_mods, wait_for_lock=wait_for_lock, timeout=max(timeout, 600))
        if build_res.returncode != 0:
            for item in ready_bridges:
                item["status"] = STATUS_FAIL
            checks.append(
                {
                    "id": "tier3_lake_build",
                    "description": "Lake build for Tier 3 bridge modules",
                    "status": STATUS_FAIL,
                    "returncode": build_res.returncode,
                    "stderr_tail": build_res.stderr.splitlines()[-25:],
                }
            )
        else:
            probe_src, section_spans = build_tier3_probe(ready_bridge_entries)
            with ephemeral_repo_probe_dir("cl55_e2e_tier3_") as probe_dir:
                probe_file = probe_dir / "Tier3BridgeProbe.lean"
                probe_file.write_text(probe_src, encoding="utf-8")
                lean_res = run_locked_lean(probe_file, wait_for_lock=wait_for_lock, timeout=timeout)
            combined = f"{lean_res.stdout}\n{lean_res.stderr}"
            axiom_parse = parse_print_axioms(combined, unique_decls)
            diag_errors = parse_lean_error_lines(combined)
            errors_by_sec, global_errors = _attribute_errors_to_sections(diag_errors, section_spans)
            audit_ok = "CL55_E2E_AXIOM_AUDIT_PASS:" in combined
            meta_ok = "CL55_E2E_META_CHECK_PASS:" in combined
            ok = lean_res.returncode == 0 and axiom_parse.passed and audit_ok and meta_ok

            if not ok:
                for item in ready_bridges:
                    sec_id = f"Tier3_{item['bridge_id']}"
                    sec_errs = errors_by_sec.get(sec_id, [])
                    decls = item.get("decl_names", [])
                    bad_ax = [
                        d for d in decls
                        if d in axiom_parse.disallowed_by_decl or d in axiom_parse.missing_decls
                    ]
                    if sec_errs or global_errors or bad_ax or not audit_ok or not meta_ok:
                        item["status"] = STATUS_FAIL
                        if bad_ax:
                            item["axiom_failures"] = bad_ax
                        if sec_errs or global_errors:
                            item["lean_errors"] = sec_errs + global_errors

            checks.append(
                {
                    "id": "tier3_integration_kernel_probe",
                    "description": "Unified Tier 3 cross-pillar Lean integration, Meta, bridge assertions & #print axioms probe",
                    "status": STATUS_PASS if ok else STATUS_FAIL,
                    "returncode": lean_res.returncode,
                    "audit_marker_ok": audit_ok,
                    "meta_marker_ok": meta_ok,
                    "missing_decls": axiom_parse.missing_decls,
                    "disallowed_by_decl": axiom_parse.disallowed_by_decl,
                    "stderr_tail": lean_res.stderr.splitlines()[-25:] if not ok else [],
                    "stdout_tail": lean_res.stdout.splitlines()[-25:] if not ok else [],
                }
            )
    elif ready_bridges and skip_lean:
        checks.append(
            {
                "id": "tier3_integration_kernel_probe",
                "description": "Unified Tier 3 cross-pillar Lean integration probe",
                "status": STATUS_SKIPPED,
                "reason": "--skip-lean",
            }
        )

    return {
        "tier": 3,
        "name": "Tier 3 — Cross-Feature Integration Bridges",
        "summary": _summarize_checks(checks),
        "checks": checks,
    }


def _scenario_required_modules(sc: Tier4ScenarioSpec) -> list[str]:
    if sc.scenario_id == "S1_Unified_Audit_Replay":
        return [m.module for m in PILLAR_MODULES]
    mods: list[str] = []
    for fid in sc.feature_ids:
        if fid in FEATURES_BY_ID:
            mods.append(FEATURES_BY_ID[fid].target_module)
    return list(dict.fromkeys(mods))


def run_tier4(
    *,
    feature_ids: list[int] | None = None,
    skip_lean: bool = False,
    wait_for_lock: bool = True,
    timeout: int = 300,
) -> dict[str, Any]:
    """Tier 4: Full End-to-End certification, per-scenario independent evaluation & .olean kernel replay."""
    checks: list[dict[str, Any]] = []
    fset = set(feature_ids) if feature_ids else None
    scenarios = [s for s in TIER4_SCENARIOS if fset is None or fset.intersection(s.feature_ids)]

    all_pillar_mods = [m.module for m in PILLAR_MODULES]
    missing_pillar_files = [
        m.rel_path for m in PILLAR_MODULES if not (REPO_ROOT / m.rel_path).is_file()
    ]

    ready_scenarios: list[tuple[Tier4ScenarioSpec, dict[int, list[ResolvedContract]]]] = []
    ready_scenario_checks: list[dict[str, Any]] = []
    ready_modules: list[str] = []
    ready_decls: list[str] = []
    resolved_cache: dict[int, list[ResolvedContract]] = {}

    for sc in scenarios:
        req_mods = _scenario_required_modules(sc)
        sc_missing_mods = [
            PILLAR_MODULES_BY_NAME[m].rel_path
            for m in req_mods
            if not (REPO_ROOT / PILLAR_MODULES_BY_NAME[m].rel_path).is_file()
        ]
        if sc_missing_mods:
            checks.append(
                {
                    "id": f"tier4_{sc.scenario_id}",
                    "scenario_id": sc.scenario_id,
                    "description": sc.title,
                    "status": STATUS_PENDING,
                    "missing_modules": sc_missing_mods,
                }
            )
            continue

        sc_contract_failures: list[str] = []
        sc_resolved_by_feat: dict[int, list[ResolvedContract]] = {}
        sc_decls: list[str] = []
        for fid in sc.feature_ids:
            if fid not in FEATURES_BY_ID:
                continue
            feat = FEATURES_BY_ID[fid]
            if fid not in resolved_cache:
                lean_path = REPO_ROOT / PILLAR_MODULES_BY_NAME[feat.target_module].rel_path
                resolved_cache[fid] = resolve_contract_symbols(lean_path, feat)
            rc_list = resolved_cache[fid]
            sc_resolved_by_feat[fid] = rc_list
            for rc in rc_list:
                if rc.resolved is None:
                    sc_contract_failures.append(f"F{fid} ({feat.target_module}): {rc.contract.description}")
                else:
                    sc_decls.append(rc.resolved.qualified_name)

        if sc_contract_failures:
            checks.append(
                {
                    "id": f"tier4_{sc.scenario_id}",
                    "scenario_id": sc.scenario_id,
                    "description": sc.title,
                    "status": STATUS_FAIL,
                    "contract_failures": sc_contract_failures,
                }
            )
            continue

        ready_modules.extend(req_mods)
        ready_decls.extend(sc_decls)
        ready_scenarios.append((sc, sc_resolved_by_feat))
        entry = {
            "id": f"tier4_{sc.scenario_id}",
            "scenario_id": sc.scenario_id,
            "description": sc.title,
            "status": STATUS_SKIPPED if skip_lean else STATUS_PASS,
            "invariant_keys": list(sc.invariant_keys),
            **({"reason": "--skip-lean"} if skip_lean else {}),
        }
        ready_scenario_checks.append(entry)
        checks.append(entry)

    # Whole-suite .olean kernel replay check (requires all 10 M1-M7 modules)
    ax_report = None
    if missing_pillar_files:
        checks.append(
            {
                "id": "tier4_whole_suite_axiom_check",
                "description": "axiom_check.py .olean kernel replay across all 10 M1–M7 modules",
                "status": STATUS_PENDING,
                "missing_modules": missing_pillar_files,
            }
        )
    elif skip_lean:
        checks.append(
            {
                "id": "tier4_whole_suite_axiom_check",
                "description": "axiom_check.py .olean kernel replay across all 10 M1–M7 modules",
                "status": STATUS_SKIPPED,
                "reason": "--skip-lean",
            }
        )

    if ready_scenarios and not skip_lean:
        unique_mods = list(dict.fromkeys(ready_modules))
        build_res = run_locked_lake_build(unique_mods, wait_for_lock=wait_for_lock, timeout=max(timeout, 900))
        if build_res.returncode != 0:
            for item in ready_scenario_checks:
                item["status"] = STATUS_FAIL
                item["build_returncode"] = build_res.returncode
            checks.append(
                {
                    "id": "tier4_lake_build_all",
                    "description": f"Build ready Tier 4 modules ({len(unique_mods)}) via run_locked_lake_build.py",
                    "status": STATUS_FAIL,
                    "returncode": build_res.returncode,
                    "stderr_tail": build_res.stderr.splitlines()[-30:],
                }
            )
            if not missing_pillar_files:
                checks.append(
                    {
                        "id": "tier4_whole_suite_axiom_check",
                        "description": "tools/infra/axiom_check.py --quiet --json across all 10 M1–M7 modules",
                        "status": STATUS_FAIL,
                        "error": "Skipped due to Tier 4 build failure",
                    }
                )
        else:
            probe_src, section_spans, decls_by_scenario = build_tier4_probe(
                ready_scenarios,
                extra_modules=unique_mods,
            )
            all_expected_decls = list(
                dict.fromkeys(d for decls in decls_by_scenario.values() for d in decls)
            )
            with ephemeral_repo_probe_dir("cl55_e2e_tier4_") as probe_dir:
                probe_file = probe_dir / "Tier4UnifiedProbe.lean"
                probe_file.write_text(probe_src, encoding="utf-8")
                lean_res = run_locked_lean(probe_file, wait_for_lock=wait_for_lock, timeout=timeout)
            combined = f"{lean_res.stdout}\n{lean_res.stderr}"
            axiom_parse = parse_print_axioms(combined, all_expected_decls)
            diag_errors = parse_lean_error_lines(combined)
            errors_by_sec, global_errors = _attribute_errors_to_sections(diag_errors, section_spans)
            audit_ok = "CL55_E2E_AXIOM_AUDIT_PASS:" in combined
            meta_ok = "CL55_E2E_META_CHECK_PASS:" in combined

            if not missing_pillar_files:
                ax_report = run_axiom_check_modules(all_pillar_mods, batch_size=16, timeout=timeout)
                checks.append(
                    {
                        "id": "tier4_whole_suite_axiom_check",
                        "description": "tools/infra/axiom_check.py --quiet --json across all 10 M1–M7 modules",
                        "status": STATUS_PASS if ax_report.passed else STATUS_FAIL,
                        "returncode": ax_report.returncode,
                        "error": ax_report.error,
                        "modules": ax_report.results,
                    }
                )

            for item in ready_scenario_checks:
                sc_id = item["scenario_id"]
                sec_id = f"Tier4_{sc_id}"
                sec_errs = errors_by_sec.get(sec_id, [])
                sc_decls = decls_by_scenario.get(sc_id, [])
                sc_missing = [d for d in sc_decls if d in axiom_parse.missing_decls]
                sc_disallowed = {
                    d: axiom_parse.disallowed_by_decl[d]
                    for d in sc_decls
                    if d in axiom_parse.disallowed_by_decl
                }
                sc_ok = (
                    not sec_errs
                    and not global_errors
                    and not sc_missing
                    and not sc_disallowed
                    and audit_ok
                    and meta_ok
                    and lean_res.returncode == 0
                )
                if sc_id == "S1_Unified_Audit_Replay":
                    sc_ok = sc_ok and (not missing_pillar_files) and (ax_report is not None and ax_report.passed)

                item["status"] = STATUS_PASS if sc_ok else STATUS_FAIL
                item["returncode"] = lean_res.returncode
                if not sc_ok:
                    item["missing_decls"] = sc_missing
                    item["disallowed_by_decl"] = sc_disallowed
                    if sec_errs or global_errors:
                        item["lean_errors"] = sec_errs + global_errors

    return {
        "tier": 4,
        "name": "Tier 4 — Full End-to-End Pillar Certification",
        "expected_invariants": DIMENSION_INVARIANTS,
        "summary": _summarize_checks(checks),
        "checks": checks,
    }


def _parse_args(argv: list[str] | None = None) -> argparse.Namespace:
    parser = argparse.ArgumentParser(
        description="4-tier opaque-box E2E verification harness for InfoGeometry (5,5) pillars."
    )
    mode_group = parser.add_mutually_exclusive_group()
    mode_group.add_argument(
        "--tier",
        type=int,
        choices=(1, 2, 3, 4),
        help="Run a specific verification tier (1, 2, 3, or 4).",
    )
    mode_group.add_argument(
        "--all",
        action="store_true",
        help="Run all 4 tiers (default if no mode flag is given).",
    )
    mode_group.add_argument(
        "--self-test",
        action="store_true",
        help="Validate harness end-to-end against 8 existing reference owners + negative fixtures.",
    )
    parser.add_argument(
        "--feature",
        type=int,
        action="append",
        choices=tuple(range(1, 22)),
        help="Filter execution to specific feature ID(s) in 1..21 (repeatable).",
    )
    parser.add_argument(
        "--json",
        action="store_true",
        help="Emit machine-readable JSON report to stdout.",
    )
    parser.add_argument(
        "--allow-pending-impl",
        action="store_true",
        help="Treat missing/unimplemented M1–M7 modules as non-fatal (exit 0 if no FAIL).",
    )
    parser.add_argument(
        "--skip-lean",
        action="store_true",
        help="Skip Lean/Lake subprocess invocations (static/structural checks only).",
    )
    lock_group = parser.add_mutually_exclusive_group()
    lock_group.add_argument(
        "--wait-for-build-lock",
        dest="wait_for_build_lock",
        action="store_true",
        default=True,
        help="Wait in the FIFO build-lock queue if another Lean/Lake build holds the lock (default).",
    )
    lock_group.add_argument(
        "--no-wait-for-build-lock",
        dest="wait_for_build_lock",
        action="store_false",
        help="Fail immediately if the shared build lock is busy.",
    )
    parser.add_argument(
        "--timeout",
        type=int,
        default=900,
        help="Subprocess timeout in seconds for Lean probes (default: 900).",
    )
    return parser.parse_args(argv)


def _compute_overall_exit(
    summary: dict[str, int],
    *,
    allow_pending_impl: bool,
) -> tuple[bool, int]:
    fails = summary.get(STATUS_FAIL, 0)
    pending = summary.get(STATUS_PENDING, 0)
    ok = (fails == 0) and (allow_pending_impl or pending == 0)
    return ok, (0 if ok else 1)


def _print_human_report(report: dict[str, Any]) -> None:
    print(f"=== InfoGeometry (5,5) E2E Verification [{report['mode']}] ===")
    if "tiers" in report:
        for tier_rep in report["tiers"]:
            s = tier_rep["summary"]
            print(
                f"\n[{tier_rep['name']}] PASS={s['PASS']} FAIL={s['FAIL']} "
                f"PENDING_IMPL={s['PENDING_IMPL']} SKIPPED={s['SKIPPED']}"
            )
            for chk in tier_rep["checks"]:
                print(f"  - {chk['status']:12s} {chk['id']}: {chk['description']}")
                for warn in chk.get("warnings", [])[:3]:
                    print(f"      WARN: {warn}")
    else:
        for chk in report.get("checks", []):
            print(f"  - {chk['status']:12s} {chk['id']}: {chk['description']}")
            for warn in chk.get("warnings", [])[:3]:
                print(f"      WARN: {warn}")
    s = report["summary"]
    print(
        f"\nTOTAL: PASS={s['PASS']} FAIL={s['FAIL']} "
        f"PENDING_IMPL={s['PENDING_IMPL']} SKIPPED={s['SKIPPED']} -> "
        f"{'OVERALL PASS' if report['passed'] else 'OVERALL FAIL'}"
    )


def main(argv: list[str] | None = None) -> int:
    args = _parse_args(argv)

    if args.self_test:
        payload = run_self_test(
            skip_lean=args.skip_lean,
            wait_for_lock=args.wait_for_build_lock,
            timeout=args.timeout,
        )
        ok, rc = _compute_overall_exit(payload["summary"], allow_pending_impl=False)
        payload["passed"] = ok
        payload["exit_code"] = rc
        if args.json:
            print(json.dumps(payload, indent=2))
        else:
            _print_human_report(payload)
        return rc

    tiers_to_run = [args.tier] if args.tier is not None else [1, 2, 3, 4]
    tier_reports: list[dict[str, Any]] = []
    all_checks: list[dict[str, Any]] = []

    runners = {
        1: run_tier1,
        2: run_tier2,
        3: run_tier3,
        4: run_tier4,
    }
    for t in tiers_to_run:
        rep = runners[t](
            feature_ids=args.feature,
            skip_lean=args.skip_lean,
            wait_for_lock=args.wait_for_build_lock,
            timeout=args.timeout,
        )
        tier_reports.append(rep)
        all_checks.extend(rep["checks"])

    summary = _summarize_checks(all_checks)
    ok, rc = _compute_overall_exit(summary, allow_pending_impl=args.allow_pending_impl)
    payload = {
        "mode": f"tier-{args.tier}" if args.tier is not None else "all",
        "allow_pending_impl": args.allow_pending_impl,
        "skip_lean": args.skip_lean,
        "feature_filter": args.feature,
        "summary": summary,
        "passed": ok,
        "exit_code": rc,
        "tiers": tier_reports,
    }
    if args.json:
        print(json.dumps(payload, indent=2))
    else:
        _print_human_report(payload)
    return rc


if __name__ == "__main__":
    raise SystemExit(main())
