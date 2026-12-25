#!/usr/bin/env python3
"""Static quality gates, header/preserved-file checks, anti-surrogate checks, and negative self-tests."""

from __future__ import annotations

from dataclasses import dataclass, field
import hashlib
import json
from pathlib import Path
import re
import subprocess
import sys
import tempfile
from typing import Any, Sequence

from probes import (
    REQUIRED_LEAN_COPYRIGHT_HEADER,
    _strip_comments_and_strings,
    build_selftest_neg_axioms_probe,
    ephemeral_repo_probe_dir,
    parse_print_axioms,
    run_locked_lean,
)
from specs import BANNED_IMPORTS, PILLAR_MODULES, PRESERVED_FILES, REPO_ROOT


def _ensure_repo_on_syspath() -> None:
    root_str = str(REPO_ROOT)
    if root_str not in sys.path:
        sys.path.insert(0, root_str)


@dataclass
class GateCheckResult:
    name: str
    passed: bool
    details: list[str] = field(default_factory=list)
    warnings: list[str] = field(default_factory=list)
    raw: dict[str, Any] = field(default_factory=dict)


def sha256_file(path: Path) -> str:
    h = hashlib.sha256()
    with path.open("rb") as f:
        for chunk in iter(lambda: f.read(65536), b""):
            h.update(chunk)
    return h.hexdigest()


def check_apache_header(path: Path, source: str | None = None) -> GateCheckResult:
    """Verify byte-0 5-line Apache 2.0 header required by proof_proxy_staged_gate."""
    _ensure_repo_on_syspath()
    from tools.quality.proof_proxy_staged_gate import REQUIRED_LEAN_COPYRIGHT_HEADER as GATE_HDR

    text = source if source is not None else path.read_text(encoding="utf-8")
    if not text.startswith(GATE_HDR):
        return GateCheckResult(
            name="apache_header",
            passed=False,
            details=[f"{path}: missing or malformed byte-0 5-line Apache 2.0 header"],
        )
    return GateCheckResult(name="apache_header", passed=True)


def run_proof_proxy_check_text(
    lean_path: Path,
    *,
    source: str | None = None,
    strict: bool = False,
    require_explicit_binders: bool = True,
    allow_unstaged_on_disk: bool = True,
) -> GateCheckResult:
    """Invoke `proof_proxy_staged_gate.check_text` directly on disk contents.

    This avoids the `git diff --cached`-only blindspot of `proof_proxy_staged_gate.py`'s CLI,
    while also running `opengauss_screener.screen_lean_content` against on-disk imports
    so unstaged/untracked M1–M7 files get full T17 transitive taint checking.
    """
    _ensure_repo_on_syspath()
    from tools.infra.opengauss_screener import screen_lean_content
    from tools.quality.proof_proxy_staged_gate import check_text

    text = source if source is not None else lean_path.read_text(encoding="utf-8")
    try:
        display_path = lean_path.resolve().relative_to(REPO_ROOT.resolve()).as_posix()
    except ValueError:
        display_path = str(lean_path)

    raw_failures = check_text(
        display_path,
        text,
        REPO_ROOT,
        strict=strict,
        require_explicit_binders=require_explicit_binders,
    )

    real_failures: list[str] = []
    index_warnings: list[str] = []
    index_noise_markers = (
        "(not present in active index)",
        "(worktree differs from active index)",
        "cannot build active-index import snapshot:",
    )
    for msg in raw_failures:
        if allow_unstaged_on_disk and any(marker in msg for marker in index_noise_markers):
            index_warnings.append(msg)
        else:
            real_failures.append(msg)

    # Also run on-disk screen_lean_content directly so untracked/unstaged imports are checked.
    disk_violations = screen_lean_content(
        text,
        filename=display_path,
        import_root=REPO_ROOT,
    )
    for v in disk_violations:
        if v.severity == "ERROR" or (strict and v.severity == "WARNING"):
            formatted = (
                f"{display_path}:{v.line_number}: OpenGauss {v.trap_id} "
                f"{v.trap_name}: {v.message} ({v.matched_text})"
            )
            if formatted not in real_failures:
                real_failures.append(formatted)

    return GateCheckResult(
        name="proof_proxy_check_text",
        passed=len(real_failures) == 0,
        details=real_failures,
        warnings=index_warnings,
    )


def run_opengauss_screener(
    paths: Sequence[Path],
    *,
    strict: bool = True,
    timeout: int = 120,
) -> GateCheckResult:
    if not paths:
        return GateCheckResult(name="opengauss_screener", passed=True)
    cmd = [
        sys.executable,
        str(REPO_ROOT / "tools" / "infra" / "opengauss_screener.py"),
        "--json",
    ]
    if strict:
        cmd.append("--strict")
    cmd.extend(str(p) for p in paths)
    try:
        proc = subprocess.run(cmd, cwd=REPO_ROOT, capture_output=True, text=True, timeout=timeout, check=False)
    except subprocess.TimeoutExpired:
        return GateCheckResult(
            name="opengauss_screener",
            passed=False,
            details=[f"opengauss_screener timed out after {timeout}s"],
        )

    details: list[str] = []
    warnings: list[str] = []
    parsed: dict[str, Any] = {}
    try:
        parsed = json.loads(proc.stdout)
    except json.JSONDecodeError as exc:
        return GateCheckResult(
            name="opengauss_screener",
            passed=False,
            details=[f"Failed to parse opengauss_screener JSON (rc={proc.returncode}): {exc}; stderr={proc.stderr.strip()}"],
        )

    violations = parsed.get("violations", {})
    for file_key, vlist in violations.items():
        for v in vlist:
            sev = v.get("severity", "ERROR")
            msg = f"{file_key}:{v.get('line_number')}: [{sev}] {v.get('trap_id')} {v.get('trap_name')}: {v.get('message')}"
            if sev == "ERROR" or strict:
                details.append(msg)
            else:
                warnings.append(msg)

    passed = proc.returncode == 0 and len(details) == 0
    return GateCheckResult(
        name="opengauss_screener",
        passed=passed,
        details=details,
        warnings=warnings,
        raw=parsed,
    )


def run_placeholder_audit(
    paths: Sequence[Path],
    *,
    strict: bool = True,
    timeout: int = 120,
) -> GateCheckResult:
    if not paths:
        return GateCheckResult(name="placeholder_audit", passed=True)
    cmd = [
        sys.executable,
        str(REPO_ROOT / "tools" / "quality" / "placeholder_audit.py"),
        "--format",
        "json",
    ]
    if strict:
        cmd.append("--strict")
    cmd.extend(str(p) for p in paths)
    try:
        proc = subprocess.run(cmd, cwd=REPO_ROOT, capture_output=True, text=True, timeout=timeout, check=False)
    except subprocess.TimeoutExpired:
        return GateCheckResult(
            name="placeholder_audit",
            passed=False,
            details=[f"placeholder_audit timed out after {timeout}s"],
        )

    try:
        parsed = json.loads(proc.stdout)
    except json.JSONDecodeError as exc:
        return GateCheckResult(
            name="placeholder_audit",
            passed=False,
            details=[f"Failed to parse placeholder_audit JSON (rc={proc.returncode}): {exc}"],
        )

    hard_count = int(parsed.get("summary", {}).get("hard_count", 0))
    soft_count = int(parsed.get("summary", {}).get("soft_count", 0))
    details: list[str] = []
    warnings: list[str] = []
    for mod in parsed.get("modules", []):
        for f in mod.get("findings", []):
            entry = f"{f.get('file')}:{f.get('line')}: [{f.get('severity')}] {f.get('finding')}: {f.get('detail')}"
            if f.get("severity") == "hard":
                details.append(entry)
            else:
                warnings.append(entry)

    passed = proc.returncode == 0 and hard_count == 0 and len(details) == 0
    return GateCheckResult(
        name="placeholder_audit",
        passed=passed,
        details=details,
        warnings=warnings if soft_count else [],
        raw=parsed.get("summary", {}),
    )


def run_detect_hollow_theorems(
    paths: Sequence[Path],
    *,
    strict: bool = True,
    timeout: int = 120,
) -> GateCheckResult:
    if not paths:
        return GateCheckResult(name="detect_hollow_theorems", passed=True)
    cmd = [
        sys.executable,
        str(REPO_ROOT / "tools" / "quality" / "detect_hollow_theorems.py"),
    ]
    if strict:
        cmd.append("--strict")
    cmd.extend(str(p) for p in paths)
    try:
        proc = subprocess.run(cmd, cwd=REPO_ROOT, capture_output=True, text=True, timeout=timeout, check=False)
    except subprocess.TimeoutExpired:
        return GateCheckResult(
            name="detect_hollow_theorems",
            passed=False,
            details=[f"detect_hollow_theorems timed out after {timeout}s"],
        )
    output = "\n".join(s for s in (proc.stdout.strip(), proc.stderr.strip()) if s)
    lines = [line for line in output.splitlines() if line.strip()]
    passed = proc.returncode == 0 and "[hollow]" not in output
    return GateCheckResult(
        name="detect_hollow_theorems",
        passed=passed,
        details=[] if passed else (lines or [f"detect_hollow_theorems exited with rc={proc.returncode}"]),
    )


def run_semantic_vacuity_gate(
    paths: Sequence[Path],
    *,
    fail_on: str = "error",
    timeout: int = 120,
) -> GateCheckResult:
    if not paths:
        return GateCheckResult(name="semantic_vacuity_gate", passed=True)
    cmd = [
        sys.executable,
        str(REPO_ROOT / "tools" / "quality" / "semantic_vacuity_gate.py"),
        "--fail-on",
        fail_on,
        *(str(p) for p in paths),
    ]
    try:
        proc = subprocess.run(cmd, cwd=REPO_ROOT, capture_output=True, text=True, timeout=timeout, check=False)
    except subprocess.TimeoutExpired:
        return GateCheckResult(
            name="semantic_vacuity_gate",
            passed=False,
            details=[f"semantic_vacuity_gate timed out after {timeout}s"],
        )
    output = "\n".join(s for s in (proc.stdout.strip(), proc.stderr.strip()) if s)
    findings = [line.strip() for line in output.splitlines() if line.strip().startswith("- ")]
    passed = proc.returncode == 0
    return GateCheckResult(
        name="semantic_vacuity_gate",
        passed=passed,
        details=[] if passed else (findings or [output or f"semantic_vacuity_gate exited with rc={proc.returncode}"]),
        warnings=findings if passed else [],
    )


_FORBIDDEN_TOKEN_PATTERNS: tuple[tuple[str, re.Pattern[str]], ...] = (
    ("sorry_or_admit", re.compile(r"\b(?:sorry|admit|sorryAx)\b")),
    ("native_decide", re.compile(r"\bnative_decide\b")),
    (
        "custom_axiom_or_postulate",
        re.compile(r"(?m)^\s*(?:@\[[^\]]*\]\s*)*(?:(?:private|protected|unsafe)\s+)*(?:axiom|postulate)\s+"),
    ),
    (
        "unsafe_or_partial_decl",
        re.compile(
            r"(?m)^\s*(?:@\[[^\]]*\]\s*)*(?:(?:private|protected|noncomputable)\s+)*"
            r"(?:unsafe|partial)\s+(?:def|abbrev|theorem|lemma|instance)\b"
        ),
    ),
)

_SCALAR_SURROGATE_PATTERNS: tuple[tuple[str, re.Pattern[str]], ...] = (
    ("scalar_proxy_carrier", re.compile(r"\b(?:ScalarProxy|DummyCarrier|TraceProxy)\b")),
    ("fin1_toy_carrier", re.compile(r"\bMatrix\s*\(\s*Fin\s+1\s*\)\s*\(\s*Fin\s+1\s*\)")),
)

_THM_STUB_START_RE = re.compile(
    r"^\s*(?:@\[[^\]]*\]\s*)*(?:(?:private|protected|noncomputable|unsafe|partial)\s+)*"
    r"(?:theorem|lemma|strict_theorem)\s+([A-Za-z_][A-Za-z0-9_'.«»]*)"
)
_THM_BOUNDARY_RE = re.compile(
    r"^(?:@\[|(?:(?:private|protected|noncomputable|unsafe|partial)\s+)*"
    r"(?:theorem|lemma|strict_theorem|def|abbrev|example|structure|class|inductive|instance|axiom|opaque)\b|"
    r"(?:namespace|section|end|open|variable|universe|attribute|set_option|#)\b)"
)
_TRIVIAL_STUB_RHS_RE = re.compile(
    r"^(?:by\s+)?(?:exact\s+)?(?:decide|rfl|omega|norm_num|trivial|True\.intro|⟨\s*⟩|simp(?:\s*\[[^\]]*\])?)\s*$"
)
_PURE_ARITH_EXPR_RE = re.compile(r"^[\w\s+\-*^()/:.=≠!<≤>≥]+$")
_BINDER_VAR_GROUP_RE = re.compile(r"[({\[⦃]\s*([A-Za-z_][A-Za-z0-9_'\s]*?)\s*:")
_BUILTIN_ARITH_IDENTIFIERS: frozenset[str] = frozenset(
    {"Nat", "ℕ", "Int", "ℤ", "Real", "ℝ", "Rat", "ℚ", "True", "False"}
)


def _split_top_level_assign(decl_text: str) -> tuple[str, str]:
    """Split a declaration slice at the first depth-0 `:=`."""
    depth = 0
    n = len(decl_text)
    i = 0
    while i < n:
        ch = decl_text[i]
        if ch in "([{⦃":
            depth += 1
        elif ch in ")]}⦄":
            depth = max(0, depth - 1)
        elif depth == 0 and decl_text.startswith(":=", i):
            return decl_text[:i], decl_text[i + 2 :]
        i += 1
    return decl_text, ""


def _split_top_level_colon(header: str) -> tuple[str, str]:
    """Split a declaration header at the first depth-0 `:` into `(telescope, result_type)`."""
    depth = 0
    for idx, ch in enumerate(header):
        if ch in "([{⦃":
            depth += 1
        elif ch in ")]}⦄":
            depth = max(0, depth - 1)
        elif depth == 0 and ch == ":":
            return header[:idx], header[idx + 1 :]
    return header, ""


def _find_trivial_arith_or_prop_stubs(code: str) -> list[tuple[int, str, str]]:
    """Balanced-delimiter detector for `: True := ...` and pure arithmetic stubs
    closed by `decide`/`rfl`/`omega`/`norm_num`/`simp` without domain symbols.
    """
    lines = code.splitlines()
    n = len(lines)
    findings: list[tuple[int, str, str]] = []
    i = 0
    while i < n:
        m = _THM_STUB_START_RE.match(lines[i])
        if not m:
            i += 1
            continue
        name = m.group(1)
        start = i
        j = i + 1
        while j < n and not _THM_BOUNDARY_RE.match(lines[j]):
            j += 1
        decl_text = "\n".join(lines[start:j])
        header, rhs = _split_top_level_assign(decl_text)
        rhs_s = rhs.strip()
        if rhs_s and _TRIVIAL_STUB_RHS_RE.match(rhs_s):
            telescope, rtype = _split_top_level_colon(header)
            rtype_s = rtype.strip()
            if rtype_s == "True":
                findings.append((start + 1, "trivial_prop_stub", f"{name} : True := {rhs_s}"))
            elif (
                rtype_s
                and "." not in rtype_s
                and _PURE_ARITH_EXPR_RE.match(rtype_s)
                and re.search(r"\d", rtype_s)
                and re.search(r"(?:!=|[=<>≤≥≠])", rtype_s)
            ):
                bound_vars: set[str] = set()
                for bm in _BINDER_VAR_GROUP_RE.finditer(telescope):
                    for tok in bm.group(1).split():
                        if re.fullmatch(r"[A-Za-z_][A-Za-z0-9_']*", tok):
                            bound_vars.add(tok)
                rtype_idents = re.findall(r"[A-Za-z_][A-Za-z0-9_']*", rtype_s)
                if all(tok in bound_vars or tok in _BUILTIN_ARITH_IDENTIFIERS for tok in rtype_idents):
                    findings.append((start + 1, "trivial_arith_stub", f"{name} : {rtype_s} := {rhs_s}"))
        i = j
    return findings


def check_cl55_policy_and_nontriviality(
    lean_path: Path,
    *,
    source: str | None = None,
) -> GateCheckResult:
    """Enforce FullO55MatrixLaws import ban, zero placeholders/native_decide, and anti-surrogate rules."""
    text = source if source is not None else lean_path.read_text(encoding="utf-8")
    code = _strip_comments_and_strings(text)
    details: list[str] = []

    for banned in BANNED_IMPORTS:
        if re.search(rf"(?m)^\s*(?:(?:public|private)\s+)?(?:meta\s+)?import\s+(?:all\s+)?{re.escape(banned)}\b", code):
            details.append(f"{lean_path}: forbidden import `{banned}` (contains native_decide debt)")

    for label, pat in _FORBIDDEN_TOKEN_PATTERNS:
        m = pat.search(code)
        if m:
            line_no = code[: m.start()].count("\n") + 1
            details.append(f"{lean_path}:{line_no}: forbidden token/construct ({label}): `{m.group(0).strip()}`")

    for label, pat in _SCALAR_SURROGATE_PATTERNS:
        m = pat.search(code)
        if m:
            line_no = code[: m.start()].count("\n") + 1
            details.append(f"{lean_path}:{line_no}: anti-surrogate/non-triviality violation ({label}): `{m.group(0).strip()}`")

    for line_no, label, snippet in _find_trivial_arith_or_prop_stubs(code):
        details.append(f"{lean_path}:{line_no}: anti-surrogate/non-triviality violation ({label}): `{snippet}`")

    return GateCheckResult(
        name="cl55_policy_and_nontriviality",
        passed=len(details) == 0,
        details=details,
    )


def check_preserved_files(repo_root: Path = REPO_ROOT) -> GateCheckResult:
    """Verify preserved files across BOTH working tree and Git index (`HEAD` + `--cached`):
    - `lakefile.lean` and `lakefile.toml` must remain 100% untouched (empty diffs + baseline SHA-256).
    - Shared root files (`lean/InfoGeometry.lean`, `Algebra/All.lean`, `Clifford/All.lean`) must have
      zero diff lines (unstaged or staged) referencing any M1–M7 pillar module, `cl55_pillars_e2e`,
      or `cl55_e2e`; external concurrent unrelated edits surface as warnings rather than false failures.
    """
    details: list[str] = []
    warnings: list[str] = []
    checked: dict[str, dict[str, Any]] = {}
    pillar_markers = tuple(m.module.rsplit(".", 1)[-1] for m in PILLAR_MODULES) + (
        "cl55_pillars_e2e",
        "cl55_e2e",
    )

    for rel_path, spec in PRESERVED_FILES.items():
        full_path = repo_root / rel_path
        if not full_path.is_file():
            details.append(f"Preserved file missing: {rel_path}")
            continue
        actual_sha = sha256_file(full_path)
        expected_sha = spec["sha256"]
        strictly_unchanged = bool(spec["must_be_strictly_unchanged"])

        proc_head = subprocess.run(
            ["git", "diff", "HEAD", "--", rel_path],
            cwd=repo_root,
            capture_output=True,
            text=True,
            check=False,
        )
        proc_cached = subprocess.run(
            ["git", "diff", "--cached", "--", rel_path],
            cwd=repo_root,
            capture_output=True,
            text=True,
            check=False,
        )
        diff_head_out = proc_head.stdout.strip()
        diff_cached_out = proc_cached.stdout.strip()

        changed_lines: list[str] = []
        seen_lines: set[str] = set()
        for raw_diff in (diff_head_out, diff_cached_out):
            for ln in raw_diff.splitlines():
                if (
                    (ln.startswith("+") or ln.startswith("-"))
                    and not ln.startswith("+++")
                    and not ln.startswith("---")
                    and ln not in seen_lines
                ):
                    seen_lines.add(ln)
                    changed_lines.append(ln)

        pillar_diff_lines = [
            ln for ln in changed_lines
            if any(marker in ln for marker in pillar_markers)
        ]

        git_failed = proc_head.returncode != 0 or proc_cached.returncode != 0
        if strictly_unchanged:
            if git_failed or diff_head_out or diff_cached_out:
                details.append(
                    f"{rel_path}: non-empty `git diff HEAD/--cached` or git error (must remain completely untouched)"
                )
            if actual_sha != expected_sha:
                details.append(
                    f"{rel_path}: SHA-256 mismatch! expected={expected_sha} actual={actual_sha}"
                )
        else:
            if git_failed:
                details.append(
                    f"{rel_path}: `git diff HEAD/--cached` failed "
                    f"(rc_head={proc_head.returncode}, rc_cached={proc_cached.returncode})"
                )
            if pillar_diff_lines:
                details.append(
                    f"{rel_path}: preserved root file modified with M1–M7 / cl55_e2e diff lines: "
                    + "; ".join(pillar_diff_lines[:5])
                )
            elif actual_sha != expected_sha:
                warnings.append(
                    f"{rel_path}: SHA-256 shifted externally (expected={expected_sha[:12]}..., "
                    f"actual={actual_sha[:12]}...) with zero M1–M7 diff lines"
                )

        checked[rel_path] = {
            "expected_sha256": expected_sha,
            "actual_sha256": actual_sha,
            "matches_baseline_sha256": actual_sha == expected_sha,
            "must_be_strictly_unchanged": strictly_unchanged,
            "empty_git_diff": (diff_head_out == "" and diff_cached_out == ""),
            "pillar_diff_lines": pillar_diff_lines,
        }

    return GateCheckResult(
        name="preserved_files",
        passed=len(details) == 0,
        details=details,
        warnings=warnings,
        raw=checked,
    )


def run_full_static_gate_suite(
    lean_paths: Sequence[Path],
    *,
    require_header: bool = True,
    require_explicit_binders: bool = True,
    strict: bool = True,
) -> dict[str, GateCheckResult]:
    """Run the full static quality-gate suite on a list of Lean files."""
    results: dict[str, GateCheckResult] = {}

    if require_header:
        hdr_failures: list[str] = []
        for p in lean_paths:
            res = check_apache_header(p)
            if not res.passed:
                hdr_failures.extend(res.details)
        results["apache_header"] = GateCheckResult("apache_header", len(hdr_failures) == 0, hdr_failures)

    proxy_failures: list[str] = []
    proxy_warnings: list[str] = []
    policy_failures: list[str] = []
    for p in lean_paths:
        pr = run_proof_proxy_check_text(
            p,
            strict=strict,
            require_explicit_binders=require_explicit_binders,
            allow_unstaged_on_disk=True,
        )
        proxy_failures.extend(pr.details)
        proxy_warnings.extend(pr.warnings)
        pol = check_cl55_policy_and_nontriviality(p)
        policy_failures.extend(pol.details)

    results["proof_proxy_check_text"] = GateCheckResult(
        "proof_proxy_check_text",
        len(proxy_failures) == 0,
        proxy_failures,
        proxy_warnings,
    )
    results["cl55_policy_and_nontriviality"] = GateCheckResult(
        "cl55_policy_and_nontriviality",
        len(policy_failures) == 0,
        policy_failures,
    )
    results["opengauss_screener"] = run_opengauss_screener(lean_paths, strict=strict)
    results["placeholder_audit"] = run_placeholder_audit(lean_paths, strict=strict)
    results["detect_hollow_theorems"] = run_detect_hollow_theorems(lean_paths, strict=strict)
    results["semantic_vacuity_gate"] = run_semantic_vacuity_gate(lean_paths, fail_on="error")
    return results


def _run_selftest_staged_preserved_file() -> dict[str, Any]:
    """Negative self-test: verify `check_preserved_files` catches staged (`git add`) M1–M7 edits."""
    with tempfile.TemporaryDirectory(prefix="cl55_selftest_git_") as tmp_dir:
        tmp_repo = Path(tmp_dir)
        subprocess.run(["git", "init"], cwd=tmp_repo, capture_output=True, text=True, check=True)
        subprocess.run(["git", "config", "user.email", "selftest@example.com"], cwd=tmp_repo, capture_output=True, text=True, check=True)
        subprocess.run(["git", "config", "user.name", "Selftest"], cwd=tmp_repo, capture_output=True, text=True, check=True)

        for rel_path in PRESERVED_FILES:
            src = REPO_ROOT / rel_path
            dst = tmp_repo / rel_path
            dst.parent.mkdir(parents=True, exist_ok=True)
            dst.write_bytes(src.read_bytes())

        subprocess.run(["git", "add", "."], cwd=tmp_repo, capture_output=True, text=True, check=True)
        subprocess.run(["git", "commit", "-m", "baseline"], cwd=tmp_repo, capture_output=True, text=True, check=True)

        target = tmp_repo / "lean/InfoGeometry.lean"
        target.write_text(
            target.read_text(encoding="utf-8") + "\nimport InfoGeometry.Canonical.Orthogonal55FourComponents\n",
            encoding="utf-8",
        )
        subprocess.run(["git", "add", "lean/InfoGeometry.lean"], cwd=tmp_repo, capture_output=True, text=True, check=True)

        res = check_preserved_files(tmp_repo)
        caught = (not res.passed) and any("lean/InfoGeometry.lean" in d for d in res.details)
        return {
            "fixture": "neg_staged_preserved_file",
            "description": "Staged (`git add`) unauthorized M1 import in lean/InfoGeometry.lean detected by check_preserved_files",
            "passed": caught,
            "details": res.details,
        }


def run_selftest_negative_fixtures(
    *,
    skip_lean: bool = False,
    wait_for_lock: bool = True,
    timeout: int = 180,
) -> list[dict[str, Any]]:
    """Run Part C negative-detection self-checks using ephemeral `/tmp` fixtures + `.lake/build` kernel probe."""
    fixture_defs: list[tuple[str, str, str]] = [
        (
            "neg_missing_header",
            "Missing 5-line Apache 2.0 header",
            "set_option autoImplicit false\n"
            "theorem missing_hdr_ok : ∀ n : Nat, n + 0 = n := fun n => Nat.add_zero n\n",
        ),
        (
            "neg_sorry",
            "Proof hole (`sorry`)",
            REQUIRED_LEAN_COPYRIGHT_HEADER
            + "set_option autoImplicit false\n"
            + "theorem bad_sorry (n : Nat) : n + 1 = n := by sorry\n",
        ),
        (
            "neg_native_decide",
            "Unsound compiler trust (`native_decide`)",
            REQUIRED_LEAN_COPYRIGHT_HEADER
            + "set_option autoImplicit false\n"
            + "theorem bad_native : 2 + 2 = 4 := by native_decide\n",
        ),
        (
            "neg_custom_axiom",
            "Custom `axiom` declaration",
            REQUIRED_LEAN_COPYRIGHT_HEADER
            + "set_option autoImplicit false\n"
            + "axiom bad_custom_ax : False\n"
            + "theorem use_bad_ax : False := bad_custom_ax\n",
        ),
        (
            "neg_trivial_true",
            "Hollow `: True := trivial` theorem",
            REQUIRED_LEAN_COPYRIGHT_HEADER
            + "set_option autoImplicit false\n"
            + "theorem bad_triv : True := trivial\n",
        ),
        (
            "neg_decide_scalar_surrogate",
            "Scalar proxy (`ScalarProxy`) & trivial `decide` stub",
            REQUIRED_LEAN_COPYRIGHT_HEADER
            + "set_option autoImplicit false\n"
            + "structure ScalarProxy where\n  x : Float\n"
            + "theorem bad_decide_stub : 1 + 1 = 2 := by decide\n",
        ),
    ]

    reports: list[dict[str, Any]] = []
    with tempfile.TemporaryDirectory(prefix="cl55_selftest_") as tmp_dir:
        tmp_root = Path(tmp_dir)
        for fid, desc, content in fixture_defs:
            fpath = tmp_root / f"{fid}.lean"
            fpath.write_text(content, encoding="utf-8")
            suite = run_full_static_gate_suite(
                [fpath],
                require_header=True,
                require_explicit_binders=True,
                strict=True,
            )
            triggered_gates = [name for name, res in suite.items() if not res.passed]
            caught = len(triggered_gates) > 0
            reports.append(
                {
                    "fixture": fid,
                    "description": desc,
                    "passed": caught,
                    "caught_by": triggered_gates,
                }
            )

        # Negative fixture testing `public import`, `private axiom`, and `by omega` / pure-var arithmetic stubs
        subcases = [
            (
                "public_import",
                REQUIRED_LEAN_COPYRIGHT_HEADER
                + "public import InfoGeometry.OperatorAlgebra.FullO55MatrixLaws\n"
                + "set_option autoImplicit false\n",
            ),
            (
                "private_axiom",
                REQUIRED_LEAN_COPYRIGHT_HEADER
                + "set_option autoImplicit false\n"
                + "private axiom hidden_ax : False\n",
            ),
            (
                "omega_const_stub",
                REQUIRED_LEAN_COPYRIGHT_HEADER
                + "set_option autoImplicit false\n"
                + "theorem bad_omega : 1 + 1 = 2 := by omega\n",
            ),
            (
                "omega_var_stub",
                REQUIRED_LEAN_COPYRIGHT_HEADER
                + "set_option autoImplicit false\n"
                + "theorem bad_var_omega (n : Nat) : n + 1920 < n + 3840 := by omega\n",
            ),
            (
                "true_intro_stub",
                REQUIRED_LEAN_COPYRIGHT_HEADER
                + "set_option autoImplicit false\n"
                + "theorem bad_true_intro : True := True.intro\n",
            ),
        ]
        sub_results: dict[str, list[str]] = {}
        for sub_name, sub_src in subcases:
            sub_path = tmp_root / f"neg_{sub_name}.lean"
            sub_path.write_text(sub_src, encoding="utf-8")
            pol_res = check_cl55_policy_and_nontriviality(sub_path)
            sub_results[sub_name] = pol_res.details
        all_sub_caught = all(len(msgs) > 0 for msgs in sub_results.values())
        reports.append(
            {
                "fixture": "neg_public_import_and_omega_stub",
                "description": "Policy & nontriviality rejection of public import, private axiom, by omega, and True.intro stubs",
                "passed": all_sub_caught,
                "caught_by": ["cl55_policy_and_nontriviality"] if all_sub_caught else [],
                "subcases": {k: len(v) > 0 for k, v in sub_results.items()},
            }
        )

    reports.append(_run_selftest_staged_preserved_file())

    if not skip_lean:
        probe_src, expected_bad = build_selftest_neg_axioms_probe()
        with ephemeral_repo_probe_dir("cl55_e2e_selftest_neg_") as probe_dir:
            probe_file = probe_dir / "SelftestNegAxioms.lean"
            probe_file.write_text(probe_src, encoding="utf-8")
            lean_res = run_locked_lean(probe_file, wait_for_lock=wait_for_lock, timeout=timeout)
            combined_out = f"{lean_res.stdout}\n{lean_res.stderr}"
            axiom_res = parse_print_axioms(combined_out, list(expected_bad.keys()))
            rejected_all = (
                not axiom_res.passed
                and all(decl in axiom_res.disallowed_by_decl for decl in expected_bad)
            )
            reports.append(
                {
                    "fixture": "neg_kernel_print_axioms",
                    "description": "Lean kernel `#print axioms` rejection of sorryAx, Lean.ofReduceBool, and custom axiom",
                    "passed": rejected_all,
                    "returncode": lean_res.returncode,
                    "disallowed_detected": axiom_res.disallowed_by_decl,
                    "kernel_flags": axiom_res.kernel_flags,
                }
            )
    else:
        reports.append(
            {
                "fixture": "neg_kernel_print_axioms",
                "description": "Lean kernel `#print axioms` negative probe (skipped via --skip-lean)",
                "passed": True,
                "skipped": True,
            }
        )

    return reports
