#!/usr/bin/env python3
"""Run the locked Lean 4 kernel audit and static sorry/admit/axiom scan."""

from __future__ import annotations

import argparse
import json
import os
import re
import shutil
import subprocess
import sys
import time
from pathlib import Path

ROOT = Path(__file__).resolve().parents[2]
AUDIT_LEAN_REL = Path("tests/EvaluationSuiteKernelAudit.lean")
BUILD_LOCK_PATH = os.environ.get("INFO_GEOMETRY_BUILD_LOCK", "/tmp/info-geometry-build.lock")
CACHED_ENV_PATH = ROOT / ".lake" / "cached_lean_env.json"

AUDITED_MODULES: list[str] = [
    "InfoGeometry.Algebraic.GoldstoneThoulessValatinDrazin",
    "InfoGeometry.Synthesis.DrazinCoreCartanNoetherBridge",
    "InfoGeometry.Synthesis.DrazinMoorePenroseCoreBridge",
    "InfoGeometry.Nuclear.ATDHFAdiabaticNeumannBridge",
    "InfoGeometry.PureMath.SingularSymplecticDrazin",
    "InfoGeometry.PureMath.ParabolicBoundaryDrazinLog",
    "InfoGeometry.PureMath.OzakiIIModularGEMM",
    "InfoGeometry.PureMath.ExactModularNoncommIdentities",
    "InfoGeometry.PureMath.OzakiNarainLeechCRT",
    "InfoGeometry.Singular.OzakiCrtDotProductExact",
    "InfoGeometry.Erlangen.ThompsonSymmetricConeMetric",
    "InfoGeometry.Convex.NemirovskiConicDualityDikin",
    "InfoGeometry.Thermodynamics.LandauerArrheniusMarkov",
    "InfoGeometry.Canonical.YangMillsSchurBootstrapDrazin",
    "InfoGeometry.Synthesis.FourStrokePredictorCorrectorCarnot",
    "InfoGeometry.PureMath.CantorBitwordLattice",
    "InfoGeometry.PureMath.NarainBitwordLattice",
    "InfoGeometry.PureMath.OrthogonalGrassmannianNarainCRT",
    "InfoGeometry.PureMath.GolayLeechNarain",
]

SORRY_RE = re.compile(r"\bsorry\b")
ADMIT_RE = re.compile(r"\badmit\b")
AXIOM_RE = re.compile(
    r"^\s*(?:@\[[^\]]*\]\s*)*(?:(?:private|protected|noncomputable|unsafe)\s+)*axiom\b"
)
CHAR_LITERAL_RE = re.compile(
    r"'(?:\\(?:x[0-9A-Fa-f]{2}|u[0-9A-Fa-f]{4}|.)|[^'\\\n])'"
)


def module_to_relpath(mod_name: str) -> Path:
    return Path("lean", *mod_name.split(".")).with_suffix(".lean")


def strip_lean_comments_and_strings(text: str) -> str:
    """Strip `--` comments, nested `/- ... -/` comments, and string literals while keeping newlines."""
    out: list[str] = []
    i = 0
    n = len(text)
    block_depth = 0
    in_string = False

    while i < n:
        ch = text[i]
        nxt = text[i + 1] if i + 1 < n else ""

        if block_depth > 0:
            if ch == "/" and nxt == "-":
                block_depth += 1
                out.append("  ")
                i += 2
                continue
            if ch == "-" and nxt == "/":
                block_depth -= 1
                out.append("  ")
                i += 2
                continue
            out.append("\n" if ch == "\n" else " ")
            i += 1
            continue

        if in_string:
            if ch == "\\" and i + 1 < n:
                nxt_ch = text[i + 1]
                out.append("\n" if nxt_ch == "\n" else " ")
                i += 2
                continue
            if ch == '"':
                in_string = False
                out.append(" ")
                i += 1
                continue
            out.append("\n" if ch == "\n" else " ")
            i += 1
            continue

        if ch == "/" and nxt == "-":
            block_depth += 1
            out.append("  ")
            i += 2
            continue

        if ch == "-" and nxt == "-":
            while i < n and text[i] != "\n":
                out.append(" ")
                i += 1
            continue

        if ch == '"':
            in_string = True
            out.append(" ")
            i += 1
            continue

        if ch == "'" and (
            i == 0 or not (text[i - 1].isalnum() or text[i - 1] in "_'")
        ):
            m = CHAR_LITERAL_RE.match(text, i)
            if m is not None:
                span = m.end() - i
                out.append(" " * span)
                i = m.end()
                continue

        out.append(ch)
        i += 1

    return "".join(out)


def static_scan_files(rel_paths: list[Path]) -> dict[str, object]:
    sorry_findings: list[dict[str, object]] = []
    admit_findings: list[dict[str, object]] = []
    axiom_findings: list[dict[str, object]] = []
    missing_files: list[str] = []

    for rel in rel_paths:
        full = ROOT / rel
        if not full.is_file():
            missing_files.append(str(rel))
            continue
        raw = full.read_text(encoding="utf-8", errors="replace")
        stripped = strip_lean_comments_and_strings(raw)
        for lineno, line in enumerate(stripped.splitlines(), start=1):
            if SORRY_RE.search(line):
                sorry_findings.append({"file": str(rel), "line": lineno, "text": line.strip()})
            if ADMIT_RE.search(line):
                admit_findings.append({"file": str(rel), "line": lineno, "text": line.strip()})
            if AXIOM_RE.search(line):
                axiom_findings.append({"file": str(rel), "line": lineno, "text": line.strip()})

    total_findings = len(sorry_findings) + len(admit_findings) + len(axiom_findings)
    return {
        "files_scanned": len(rel_paths),
        "missing_files": missing_files,
        "sorry_findings": sorry_findings,
        "admit_findings": admit_findings,
        "axiom_findings": axiom_findings,
        "total_findings": total_findings,
    }


def parse_lean_audit_output(stdout_text: str) -> dict[str, object]:
    module_counts: dict[str, int] = {}
    module_axioms: dict[str, list[str]] = {}
    axioms_observed: list[str] = []
    summary_parsed = False
    total_declarations = 0
    lean_custom_axiom_count = 0
    lean_sorry_count = 0
    lean_unsafe_count = 0

    for raw_line in stdout_text.splitlines():
        line = raw_line.strip()
        if line.startswith("AUDIT_MODULE|"):
            parts = line.split("|", 3)
            if len(parts) == 4:
                _, mod, count_str, axs_csv = parts
                module_counts[mod] = int(count_str)
                module_axioms[mod] = [a for a in axs_csv.split(",") if a]
        elif line.startswith("AUDIT_AXIOMS|"):
            _, axs_csv = line.split("|", 1)
            axioms_observed = [a for a in axs_csv.split(",") if a]
        elif line.startswith("AUDIT_SUMMARY|"):
            parts = line.split("|")
            if len(parts) == 5:
                _, total_str, custom_str, sorry_str, unsafe_str = parts
                total_declarations = int(total_str)
                lean_custom_axiom_count = int(custom_str)
                lean_sorry_count = int(sorry_str)
                lean_unsafe_count = int(unsafe_str)
                summary_parsed = True

    return {
        "summary_parsed": summary_parsed,
        "module_counts": module_counts,
        "module_axioms": module_axioms,
        "axioms_observed": axioms_observed,
        "total_declarations": total_declarations,
        "lean_custom_axiom_count": lean_custom_axiom_count,
        "lean_sorry_count": lean_sorry_count,
        "lean_unsafe_count": lean_unsafe_count,
    }


def _build_lean_invocation() -> tuple[list[str], dict[str, str] | None]:
    if CACHED_ENV_PATH.is_file() and shutil.which("flock"):
        try:
            cached = json.loads(CACHED_ENV_PATH.read_text(encoding="utf-8"))
        except (OSError, json.JSONDecodeError):
            cached = None
        if isinstance(cached, dict):
            lean_bin = cached.get("lean")
            if isinstance(lean_bin, str) and lean_bin and Path(lean_bin).is_file():
                merged_env = dict(os.environ)
                for key in ("LEAN_PATH", "LEAN_SRC_PATH", "LD_LIBRARY_PATH", "PATH"):
                    val = cached.get(key)
                    if isinstance(val, str) and val:
                        merged_env[key] = val
                return ["flock", BUILD_LOCK_PATH, lean_bin, str(AUDIT_LEAN_REL)], merged_env

    return [
        sys.executable,
        "tools/infra/run_locked_lean.py",
        "--wait-for-build-lock",
        str(AUDIT_LEAN_REL),
    ], None


def run_audit(json_out: Path | None = None) -> dict[str, object]:
    t0 = time.perf_counter()

    scan_paths = [module_to_relpath(m) for m in AUDITED_MODULES] + [AUDIT_LEAN_REL]
    t_scan0 = time.perf_counter()
    scan_res = static_scan_files(scan_paths)
    static_scan_elapsed_s = time.perf_counter() - t_scan0

    cmd, lean_env = _build_lean_invocation()
    t_lean0 = time.perf_counter()
    proc = subprocess.run(cmd, cwd=ROOT, env=lean_env, capture_output=True, text=True, check=False)
    lean_elapsed_s = time.perf_counter() - t_lean0

    parsed = parse_lean_audit_output(proc.stdout)
    module_counts: dict[str, int] = parsed["module_counts"]  # type: ignore[assignment]
    module_axioms: dict[str, list[str]] = parsed["module_axioms"]  # type: ignore[assignment]

    all_modules_audited = all(module_counts.get(m, 0) > 0 for m in AUDITED_MODULES)
    allowed_axioms = {"propext", "Classical.choice", "Quot.sound"}
    axioms_observed: list[str] = parsed["axioms_observed"]  # type: ignore[assignment]
    axioms_subset_ok = all(ax in allowed_axioms for ax in axioms_observed)

    static_sorry_count = len(scan_res["sorry_findings"])  # type: ignore[arg-type]
    static_admit_count = len(scan_res["admit_findings"])  # type: ignore[arg-type]
    static_axiom_count = len(scan_res["axiom_findings"])  # type: ignore[arg-type]

    sorry_count = int(parsed["lean_sorry_count"]) + static_sorry_count  # type: ignore[arg-type]
    admit_count = static_admit_count
    custom_axiom_count = int(parsed["lean_custom_axiom_count"]) + static_axiom_count  # type: ignore[arg-type]
    unsafe_count = int(parsed["lean_unsafe_count"])  # type: ignore[arg-type]

    passed = (
        proc.returncode == 0
        and bool(parsed["summary_parsed"])
        and all_modules_audited
        and int(parsed["total_declarations"]) > 0  # type: ignore[arg-type]
        and axioms_subset_ok
        and sorry_count == 0
        and admit_count == 0
        and custom_axiom_count == 0
        and unsafe_count == 0
        and len(scan_res["missing_files"]) == 0  # type: ignore[arg-type]
        and int(scan_res["total_findings"]) == 0  # type: ignore[arg-type]
    )

    total_elapsed_s = time.perf_counter() - t0
    modules_detail = [
        {
            "module": m,
            "decl_count": module_counts.get(m, 0),
            "axioms": module_axioms.get(m, []),
        }
        for m in AUDITED_MODULES
    ]

    report: dict[str, object] = {
        "passed": passed,
        "audit_file": str(AUDIT_LEAN_REL),
        "audited_modules": AUDITED_MODULES,
        "n_audited_modules": len(AUDITED_MODULES),
        "all_modules_nonzero": all_modules_audited,
        "modules": modules_detail,
        "module_counts": module_counts,
        "total_declarations": parsed["total_declarations"],
        "axioms_observed": axioms_observed,
        "allowed_axioms": sorted(allowed_axioms),
        "sorry_count": sorry_count,
        "admit_count": admit_count,
        "custom_axiom_count": custom_axiom_count,
        "unsafe_count": unsafe_count,
        "lean_sorry_count": parsed["lean_sorry_count"],
        "lean_custom_axiom_count": parsed["lean_custom_axiom_count"],
        "lean_unsafe_count": parsed["lean_unsafe_count"],
        "static_scan": scan_res,
        "lean_exit_code": proc.returncode,
        "lean_stdout": proc.stdout.strip(),
        "lean_stderr": proc.stderr.strip(),
        "lean_elapsed_s": round(lean_elapsed_s, 6),
        "static_scan_elapsed_s": round(static_scan_elapsed_s, 6),
        "elapsed_s": round(total_elapsed_s, 6),
    }

    if json_out is not None:
        json_out.parent.mkdir(parents=True, exist_ok=True)
        json_out.write_text(json.dumps(report, indent=2) + "\n", encoding="utf-8")

    return report


def main(argv: list[str] | None = None) -> int:
    parser = argparse.ArgumentParser(
        description="Run Lean 4 kernel axiom audit and static sorry/admit/axiom scan."
    )
    parser.add_argument(
        "--json-out",
        type=Path,
        default=None,
        help="Optional path to write structured JSON audit report.",
    )
    args = parser.parse_args(argv)

    report = run_audit(json_out=args.json_out)
    print(
        f"LEAN_KERNEL_AUDIT|passed={report['passed']}"
        f"|modules={report['n_audited_modules']}"
        f"|total_declarations={report['total_declarations']}"
        f"|axioms={','.join(report['axioms_observed'])}"  # type: ignore[arg-type]
        f"|sorry={report['sorry_count']}"
        f"|admit={report['admit_count']}"
        f"|custom_axioms={report['custom_axiom_count']}"
        f"|unsafe={report['unsafe_count']}"
        f"|elapsed_s={report['elapsed_s']}"
    )
    if not report["passed"]:
        if report["lean_stdout"]:
            print(report["lean_stdout"], file=sys.stderr)
        if report["lean_stderr"]:
            print(report["lean_stderr"], file=sys.stderr)
    return 0 if report["passed"] else 1


if __name__ == "__main__":
    raise SystemExit(main())
