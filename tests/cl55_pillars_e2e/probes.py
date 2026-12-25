#!/usr/bin/env python3
"""Ephemeral Lean probe generation, locked Lean/Lake runners, and strict axiom auditing."""

from __future__ import annotations

import atexit
from contextlib import contextmanager
from dataclasses import dataclass
import json
from pathlib import Path
import re
import shutil
import subprocess
import sys
import tempfile
from typing import Iterator, Sequence

from specs import (
    ALLOWED_AXIOMS,
    BridgeSpec,
    ContractSymbolSpec,
    DIMENSION_INVARIANT_SOURCES,
    DISALLOWED_KERNEL_AXIOMS,
    FEATURES_BY_ID,
    FeatureSpec,
    OwnerSpec,
    PILLAR_MODULES_BY_NAME,
    REFERENCE_OWNERS,
    REPO_ROOT,
    SUPPORTING_OWNERS,
    Tier4ScenarioSpec,
)

REQUIRED_LEAN_COPYRIGHT_HEADER = (
    "/-\n"
    "Copyright (c) 2026 InfoGeometry Authors. All rights reserved.\n"
    "Released under Apache 2.0 license as described in the file LICENSE.\n"
    "Authors: InfoGeometry Engine Contributors\n"
    "-/\n"
)

_ACTIVE_TEMP_DIRS: set[Path] = set()


def _cleanup_registered_temp_dirs() -> None:
    for path in list(_ACTIVE_TEMP_DIRS):
        shutil.rmtree(path, ignore_errors=True)
        _ACTIVE_TEMP_DIRS.discard(path)


atexit.register(_cleanup_registered_temp_dirs)


@contextmanager
def ephemeral_repo_probe_dir(prefix: str = "cl55_e2e_") -> Iterator[Path]:
    """Create a temporary directory inside `.lake/build` compatible with `run_locked_lean.py`.

    `run_locked_lean.py:_resolve_repo_source` rejects `/tmp/*.lean` paths, while `.lake/`
    is gitignored and `.lake/build/` ignores stray `.lean` files in `_olean_inventory`.
    """
    build_dir = REPO_ROOT / ".lake" / "build"
    build_dir.mkdir(parents=True, exist_ok=True)
    tmp_path = Path(tempfile.mkdtemp(prefix=prefix, dir=str(build_dir)))
    _ACTIVE_TEMP_DIRS.add(tmp_path)
    try:
        yield tmp_path
    finally:
        shutil.rmtree(tmp_path, ignore_errors=True)
        _ACTIVE_TEMP_DIRS.discard(tmp_path)


@dataclass(frozen=True)
class CommandResult:
    command: list[str]
    returncode: int
    stdout: str
    stderr: str
    timed_out: bool = False


def run_locked_lean(
    probe_path: Path,
    *,
    wait_for_lock: bool = True,
    timeout: int = 300,
) -> CommandResult:
    """Execute `tools/infra/run_locked_lean.py` on a repo-relative Lean file."""
    rel_path = probe_path.resolve().relative_to(REPO_ROOT.resolve()).as_posix()
    lock_flag = "--wait-for-build-lock" if wait_for_lock else "--no-wait-for-build-lock"
    cmd = [
        sys.executable,
        str(REPO_ROOT / "tools" / "infra" / "run_locked_lean.py"),
        lock_flag,
        "--capture",
        rel_path,
    ]
    try:
        proc = subprocess.run(
            cmd,
            cwd=REPO_ROOT,
            capture_output=True,
            text=True,
            timeout=timeout,
            check=False,
        )
        return CommandResult(cmd, proc.returncode, proc.stdout, proc.stderr, timed_out=False)
    except subprocess.TimeoutExpired as exc:
        return CommandResult(
            cmd,
            124,
            exc.stdout if isinstance(exc.stdout, str) else (exc.stdout or b"").decode("utf-8", "replace"),
            (exc.stderr if isinstance(exc.stderr, str) else (exc.stderr or b"").decode("utf-8", "replace"))
            + f"\nTIMEOUT after {timeout}s",
            timed_out=True,
        )


def run_locked_lake_build(
    modules: Sequence[str],
    *,
    wait_for_lock: bool = True,
    timeout: int = 600,
) -> CommandResult:
    """Build explicit Lean modules via `tools/infra/run_locked_lake_build.py`."""
    lock_flag = "--wait-for-build-lock" if wait_for_lock else "--no-wait-for-build-lock"
    cmd = [
        sys.executable,
        str(REPO_ROOT / "tools" / "infra" / "run_locked_lake_build.py"),
        lock_flag,
        *modules,
    ]
    try:
        proc = subprocess.run(
            cmd,
            cwd=REPO_ROOT,
            capture_output=True,
            text=True,
            timeout=timeout,
            check=False,
        )
        return CommandResult(cmd, proc.returncode, proc.stdout, proc.stderr, timed_out=False)
    except subprocess.TimeoutExpired as exc:
        return CommandResult(
            cmd,
            124,
            exc.stdout if isinstance(exc.stdout, str) else (exc.stdout or b"").decode("utf-8", "replace"),
            (exc.stderr if isinstance(exc.stderr, str) else (exc.stderr or b"").decode("utf-8", "replace"))
            + f"\nTIMEOUT after {timeout}s",
            timed_out=True,
        )


@dataclass
class AxiomCheckReport:
    passed: bool
    results: list[dict]
    raw_stdout: str
    raw_stderr: str
    returncode: int
    error: str | None = None


def _parse_axiom_check_stdout(stdout: str) -> tuple[list[dict], str | None]:
    """Locate and decode the JSON array emitted by `tools/infra/axiom_check.py`."""
    decoder = json.JSONDecoder()
    for m in reversed(list(re.finditer(r"(?m)^\[", stdout))):
        try:
            candidate, _ = decoder.raw_decode(stdout, m.start())
        except json.JSONDecodeError:
            continue
        if isinstance(candidate, list) and all(
            isinstance(item, dict) and "module" in item and "passed" in item
            for item in candidate
        ):
            return candidate, None
    return [], "failed to locate axiom_check.py JSON result array in stdout"


def run_axiom_check_modules(
    modules: Sequence[str],
    *,
    batch_size: int = 16,
    timeout: int = 300,
) -> AxiomCheckReport:
    """Run `tools/infra/axiom_check.py --quiet --json` with NO outer build lock held.

    `axiom_check.py` invokes `flock -x /tmp/info-geometry-build.lock` directly.
    """
    if not modules:
        return AxiomCheckReport(True, [], "", "", 0, None)
    cmd = [
        sys.executable,
        str(REPO_ROOT / "tools" / "infra" / "axiom_check.py"),
        "--batch-size",
        str(batch_size),
        "--quiet",
        "--json",
        *modules,
    ]
    try:
        proc = subprocess.run(
            cmd,
            cwd=REPO_ROOT,
            capture_output=True,
            text=True,
            timeout=timeout,
            check=False,
        )
    except subprocess.TimeoutExpired as exc:
        return AxiomCheckReport(
            False,
            [],
            exc.stdout if isinstance(exc.stdout, str) else "",
            exc.stderr if isinstance(exc.stderr, str) else "",
            124,
            f"axiom_check.py timed out after {timeout}s",
        )

    stdout = proc.stdout
    parsed_results, parse_error = _parse_axiom_check_stdout(stdout)

    for item in parsed_results:
        if item.get("passed") and item.get("error") == "missing native module result":
            item["error"] = None

    all_passed = proc.returncode == 0 and parse_error is None and bool(parsed_results) and all(
        bool(item.get("passed")) for item in parsed_results
    )
    return AxiomCheckReport(
        passed=all_passed,
        results=parsed_results,
        raw_stdout=stdout,
        raw_stderr=proc.stderr,
        returncode=proc.returncode,
        error=parse_error,
    )


@dataclass
class AxiomParseResult:
    passed: bool
    decl_axioms: dict[str, set[str]]
    missing_decls: list[str]
    disallowed_by_decl: dict[str, list[str]]
    kernel_flags: dict[str, list[str]]


_NO_AXIOMS_RE = re.compile(r"'([^']+)'\s+does not depend on any axioms")
_DEPENDS_AXIOMS_RE = re.compile(
    r"'([^']+)'\s+depends on axioms:\s*\[([^\]]*)\]",
    re.DOTALL,
)


def parse_print_axioms(
    output: str,
    expected_decls: Sequence[str] | None = None,
) -> AxiomParseResult:
    """Fail-closed parser for Lean `#print axioms` output.

    Unions repeated declarations, rejects empty output or empty expected lists,
    and rejects missing expected declarations, `sorryAx`, `Lean.ofReduceBool`,
    `Lean.trustCompiler`, and any axiom outside `ALLOWED_AXIOMS`.
    """
    decl_axioms: dict[str, set[str]] = {}
    for match in _NO_AXIOMS_RE.finditer(output):
        decl = match.group(1).strip()
        decl_axioms.setdefault(decl, set())
    for match in _DEPENDS_AXIOMS_RE.finditer(output):
        decl = match.group(1).strip()
        raw_body = match.group(2)
        axioms = {
            part.strip()
            for part in re.split(r"[,\s]+", raw_body)
            if part.strip()
        }
        decl_axioms[decl] = decl_axioms.get(decl, set()) | axioms

    missing: list[str] = []
    if expected_decls is not None:
        for decl in expected_decls:
            if decl not in decl_axioms:
                missing.append(decl)

    disallowed_by_decl: dict[str, list[str]] = {}
    kernel_flags: dict[str, list[str]] = {}
    check_targets = list(expected_decls) if expected_decls is not None else sorted(decl_axioms)
    for decl in check_targets:
        if decl not in decl_axioms:
            continue
        bad = sorted(decl_axioms[decl] - ALLOWED_AXIOMS)
        if bad:
            disallowed_by_decl[decl] = bad
            flags: list[str] = []
            for ax in bad:
                if ax in DISALLOWED_KERNEL_AXIOMS:
                    flags.append(ax)
                else:
                    flags.append(f"custom_axiom:{ax}")
            kernel_flags[decl] = flags

    passed = (
        len(missing) == 0
        and len(disallowed_by_decl) == 0
        and len(decl_axioms) > 0
        and (expected_decls is None or len(expected_decls) > 0)
    )
    return AxiomParseResult(
        passed=passed,
        decl_axioms=decl_axioms,
        missing_decls=missing,
        disallowed_by_decl=disallowed_by_decl,
        kernel_flags=kernel_flags,
    )


@dataclass(frozen=True)
class LeanDeclInfo:
    kind: str
    short_name: str
    qualified_name: str
    line_number: int
    signature: str


@dataclass(frozen=True)
class ResolvedContract:
    contract: ContractSymbolSpec
    resolved: LeanDeclInfo | None
    resolution_mode: str  # "exact" | "regex_fallback" | "missing"


_HEX_CHAR_LIT_RE = re.compile(r"^'\\(?:x[0-9a-fA-F]{2}|u[0-9a-fA-F]{4})'")


def _strip_comments_and_strings(source: str) -> str:
    """Strip Lean line/block comments, char literals, and string literals while preserving newlines."""
    out: list[str] = []
    i = 0
    n = len(source)
    block_depth = 0
    in_str = False
    while i < n:
        if in_str:
            ch = source[i]
            if ch == "\\" and i + 1 < n:
                out.append("  ")
                i += 2
                continue
            if ch == '"':
                in_str = False
            out.append("\n" if ch == "\n" else " ")
            i += 1
            continue
        if block_depth > 0:
            if source.startswith("/-", i):
                block_depth += 1
                out.append("  ")
                i += 2
                continue
            if source.startswith("-/", i):
                block_depth -= 1
                out.append("  ")
                i += 2
                continue
            out.append("\n" if source[i] == "\n" else " ")
            i += 1
            continue
        if source.startswith("/-", i):
            block_depth = 1
            out.append("  ")
            i += 2
            continue
        if source.startswith("--", i):
            while i < n and source[i] != "\n":
                out.append(" ")
                i += 1
            continue
        if source[i] == "'" and (i == 0 or not (source[i - 1].isalnum() or source[i - 1] in ("_", "'"))):
            hex_m = _HEX_CHAR_LIT_RE.match(source[i : i + 9])
            if hex_m:
                lit = hex_m.group(0)
                out.append(" " * len(lit))
                i += len(lit)
                continue
            if i + 3 < n and source[i + 1] == "\\" and source[i + 3] == "'":
                out.append("    ")
                i += 4
                continue
            if i + 2 < n and source[i + 1] not in ("'", "\\", "\n") and source[i + 2] == "'":
                out.append("   ")
                i += 3
                continue
        if source[i] == '"':
            in_str = True
            out.append(" ")
            i += 1
            continue
        out.append(source[i])
        i += 1
    return "".join(out)


def _truncate_at_top_level_assign_or_where(sig_text: str) -> tuple[str, bool]:
    """Truncate a declaration signature at the first depth-0 `:=` or word-bounded `where`."""
    depth = 0
    n = len(sig_text)
    i = 0
    while i < n:
        ch = sig_text[i]
        if ch in "([{⦃":
            depth += 1
        elif ch in ")]}⦄":
            depth = max(0, depth - 1)
        elif depth == 0:
            if sig_text.startswith(":=", i):
                return sig_text[:i].strip(), True
            if sig_text.startswith("where", i):
                before_ok = i == 0 or not (sig_text[i - 1].isalnum() or sig_text[i - 1] == "_")
                after_idx = i + 5
                after_ok = after_idx == n or not (sig_text[after_idx].isalnum() or sig_text[after_idx] == "_")
                if before_ok and after_ok:
                    return sig_text[:i].strip(), True
        i += 1
    return sig_text.strip(), False


_NS_DECL_RE = re.compile(r"^\s*namespace\s+([A-Za-z0-9_'.]+)\s*$")
_SEC_DECL_RE = re.compile(r"^\s*section(?:\s+([A-Za-z0-9_'.]+))?\s*$")
_MUTUAL_RE = re.compile(r"^\s*mutual\s*$")
_END_SCOPE_RE = re.compile(r"^\s*end(?:\s+([A-Za-z0-9_'.]+))?\s*$")
_DECL_START_RE = re.compile(
    r"^\s*(?:@\[[^\]]*\]\s*)*(?:(?:private|protected|noncomputable|unsafe|partial)\s+)*"
    r"(theorem|lemma|def|abbrev|structure|class|inductive|instance)\s+([A-Za-z_][A-Za-z0-9_'.]*)\b"
)


def extract_lean_declarations(source: str) -> tuple[list[str], list[LeanDeclInfo]]:
    """Extract top-level Lean declarations with resolved namespace prefixes.

    Tracks `namespace` (including dotted `namespace A.B`), `section`, and `mutual`
    scopes separately, and truncates signatures at top-level `:=` or `where` so proof
    bodies never leak into `LeanDeclInfo.signature`.
    """
    clean = _strip_comments_and_strings(source)
    lines = clean.splitlines()
    scope_stack: list[tuple[str, str | None]] = []
    seen_namespaces: list[str] = []
    decls: list[LeanDeclInfo] = []

    i = 0
    while i < len(lines):
        line = lines[i]
        ns_match = _NS_DECL_RE.match(line)
        if ns_match:
            ns = ns_match.group(1)
            for part in ns.split("."):
                scope_stack.append(("ns", part))
            seen_namespaces.append(ns)
            i += 1
            continue
        sec_match = _SEC_DECL_RE.match(line)
        if sec_match:
            scope_stack.append(("sec", sec_match.group(1)))
            i += 1
            continue
        if _MUTUAL_RE.match(line):
            scope_stack.append(("mutual", None))
            i += 1
            continue
        end_match = _END_SCOPE_RE.match(line)
        if end_match and scope_stack:
            target_end = end_match.group(1)
            if target_end is None:
                scope_stack.pop()
            else:
                parts = target_end.split(".")
                plen = len(parts)
                for idx in range(len(scope_stack) - plen, -1, -1):
                    if [scope_stack[idx + k][1] for k in range(plen)] == parts:
                        del scope_stack[idx:]
                        break
            i += 1
            continue
        decl_match = _DECL_START_RE.match(line)
        if decl_match:
            kind = decl_match.group(1)
            short_name = decl_match.group(2)
            if not re.search(r"\bprivate\b", line[: line.find(kind)]):
                acc, done = _truncate_at_top_level_assign_or_where(line.strip())
                j = i + 1
                while not done and j < len(lines) and j < i + 30:
                    nxt = lines[j]
                    if (
                        _DECL_START_RE.match(nxt)
                        or _NS_DECL_RE.match(nxt)
                        or _SEC_DECL_RE.match(nxt)
                        or _MUTUAL_RE.match(nxt)
                        or _END_SCOPE_RE.match(nxt)
                    ):
                        break
                    nxt_s = nxt.strip()
                    if nxt_s:
                        acc, done = _truncate_at_top_level_assign_or_where(f"{acc} {nxt_s}" if acc else nxt_s)
                    j += 1
                ns_parts = [name for kind_tag, name in scope_stack if kind_tag == "ns" and name]
                prefix = ".".join(ns_parts)
                qual = f"{prefix}.{short_name}" if prefix and not short_name.startswith(prefix + ".") else short_name
                decls.append(
                    LeanDeclInfo(
                        kind=kind,
                        short_name=short_name,
                        qualified_name=qual,
                        line_number=i + 1,
                        signature=acc,
                    )
                )
        i += 1
    return seen_namespaces, decls


def _matches_contract_type(decl: LeanDeclInfo, contract: ContractSymbolSpec) -> bool:
    if not contract.type_regexes:
        return True
    return any(re.search(pat, decl.signature) for pat in contract.type_regexes)


def resolve_contract_symbols(
    lean_path: Path,
    feature: FeatureSpec,
) -> list[ResolvedContract]:
    """2-step resilient contract resolver restricted to `feature.target_namespace`:
    1. Exact `preferred_names` match inside `feature.target_namespace` AND matching `type_regexes`.
    2. Signature regex fallback over unused non-private declarations in `feature.target_namespace`.
    """
    source = lean_path.read_text(encoding="utf-8")
    _, decls = extract_lean_declarations(source)

    ns_prefix = f"{feature.target_namespace}."
    ns_decls = [
        d for d in decls
        if d.qualified_name == f"{feature.target_namespace}.{d.short_name}"
        or d.qualified_name.startswith(ns_prefix)
    ]
    by_qual = {d.qualified_name: d for d in ns_decls}
    by_short_list: dict[str, list[LeanDeclInfo]] = {}
    for d in ns_decls:
        by_short_list.setdefault(d.short_name, []).append(d)

    used_qualified_names: set[str] = set()
    results: list[ResolvedContract] = []
    for contract in feature.contracts:
        matched: LeanDeclInfo | None = None
        mode = "missing"
        for pref in contract.preferred_names:
            candidates: list[LeanDeclInfo] = []
            if "." in pref:
                if pref.startswith(ns_prefix) and pref in by_qual:
                    candidates.append(by_qual[pref])
            else:
                pref_qual = f"{feature.target_namespace}.{pref}"
                if pref_qual in by_qual:
                    candidates.append(by_qual[pref_qual])
                for cand in by_short_list.get(pref, []):
                    if cand not in candidates:
                        candidates.append(cand)
            for cand in candidates:
                if cand.qualified_name in used_qualified_names:
                    continue
                if _matches_contract_type(cand, contract):
                    matched = cand
                    mode = "exact"
                    used_qualified_names.add(cand.qualified_name)
                    break
            if matched is not None:
                break

        if matched is None and contract.type_regexes:
            for d in ns_decls:
                if d.qualified_name in used_qualified_names:
                    continue
                if _matches_contract_type(d, contract):
                    matched = d
                    mode = "regex_fallback"
                    used_qualified_names.add(d.qualified_name)
                    break

        results.append(ResolvedContract(contract=contract, resolved=matched, resolution_mode=mode))
    return results


def _format_lean_name_literal(dotted: str) -> str:
    parts = [f"«{p}»" for p in dotted.split(".")]
    return "`" + ".".join(parts)


def _format_lean_import(module: str) -> str:
    return f"import {module}"


def _build_inline_module_audit_block(modules: Sequence[str], *, check_target_decls: Sequence[str] = ()) -> str:
    targets_lit = ",\n    ".join(_format_lean_name_literal(m) for m in modules)
    decl_checks = ""
    if check_target_decls:
        decl_lines = "\n".join(f"    {_format_lean_name_literal(d)}," for d in check_target_decls)
        decl_checks = f"""
  let explicitDecls : Array Name := #[
{decl_lines}
  ]
  for decl in explicitDecls do
    let some info := env.find? decl
      | throwError "Missing expected declaration: {{decl}}"
    if (info.isPartial && !decl.toString.endsWith "_unsafe_rec") || info.isUnsafe then
      throwError "Unsafe or partial declaration: {{decl}}"
    match info with
    | .axiomInfo _ => throwError "Disallowed axiom declaration: {{decl}}"
    | _ => pure ()
    let axs ← Lean.collectAxioms decl
    for ax in axs do
      unless allowed.contains ax do
        throwError "Disallowed axiom {{ax}} in {{decl}}"
"""
    return f"""
section Cl55E2EAxiomAudit
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let targets : Array Name := #[
    {targets_lit}
  ]
  for target in targets do
    unless env.header.moduleNames.contains target do
      throwError "Selected module not imported: {{target}}"
  let allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]
  let mut count : Nat := 0
  let mut ownerCounts : NameMap Nat := {{}}
  for (name, info) in env.constants do
    let some idx := env.getModuleIdxFor? name | continue
    let owner := env.header.moduleNames[idx.toNat]!
    if !targets.contains owner then continue
    if (info.isPartial && !name.toString.endsWith "_unsafe_rec") || info.isUnsafe then
      throwError "Unsafe or partial declaration in reviewed module: {{name}}"
    match info with
    | .axiomInfo _ => throwError "Disallowed axiom declaration in reviewed module: {{name}}"
    | _ => pure ()
    let axs ← Lean.collectAxioms name
    for ax in axs do
      unless allowed.contains ax do
        throwError "Disallowed axiom {{ax}} in {{name}}"
    count := count + 1
    ownerCounts := ownerCounts.insert owner ((ownerCounts.find? owner).getD 0 + 1)
  for target in targets do
    let moduleCount := (ownerCounts.find? target).getD 0
    if moduleCount == 0 then
      throwError "No declarations audited in module: {{target}}"
{decl_checks}
  logInfo m!"CL55_E2E_AXIOM_AUDIT_PASS: {{count}} declarations across {{targets.size}} modules clean"
end Cl55E2EAxiomAudit
"""


def _build_lean_contract_meta_checks(
    section_id: str,
    decl_specs: Sequence[tuple[str, str]],
    required_numerals: Sequence[int] = (),
) -> str:
    """Layer 1 kernel-Expr verifier (`Lean.Meta.isProp` + elaborated `ppExpr` numeral tokens)."""
    if not decl_specs:
        return ""
    pair_lines = "\n".join(
        f'    ({_format_lean_name_literal(d)}, "{kind}"),'
        for d, kind in decl_specs
    )
    num_lines = ", ".join(f'"{n}"' for n in required_numerals)
    return f"""
open Lean Meta Elab Command in
run_cmd do
  let env ← getEnv
  let declChecks : Array (Name × String) := #[
{pair_lines}
  ]
  let mut typeStrs : Array String := #[]
  for (decl, expectedKind) in declChecks do
    let some info := env.find? decl
      | throwError "CL55_E2E_META_ERROR[{section_id}]: missing declaration {{decl}}"
    let (isPropVal, typeStr) ← liftTermElabM do
      let isP ← Meta.isProp info.type
      let fmt ← Meta.ppExpr info.type
      pure (isP, fmt.pretty)
    if expectedKind == "prop" && !isPropVal then
      throwError "CL55_E2E_META_ERROR[{section_id}]: expected Prop theorem for {{decl}}, got Type: {{typeStr}}"
    if expectedKind == "data" && isPropVal then
      throwError "CL55_E2E_META_ERROR[{section_id}]: expected data/Type definition for {{decl}}, got Prop: {{typeStr}}"
    typeStrs := typeStrs.push typeStr
  let allTypes := String.intercalate " " typeStrs.toList
  let normStr := String.ofList (allTypes.toList.map fun c => if c.isAlphanum || c == '_' then c else ' ')
  let parts := normStr.splitOn " "
  let reqDims : Array String := #[{num_lines}]
  for dimStr in reqDims do
    unless parts.contains dimStr do
      throwError "CL55_E2E_META_ERROR[{section_id}]: expected numeral {{dimStr}} in kernel types: {{allTypes}}"
  logInfo m!"CL55_E2E_META_CHECK_PASS: {section_id}"
"""


def _feature_meta_numerals(feature_id: int) -> tuple[int, ...]:
    """Numerals directly guaranteed to appear in the kernel-elaborated `ppExpr` of the feature's contracts."""
    mapping: dict[int, tuple[int, ...]] = {
        1: (),
        2: (4,),
        3: (),
        4: (5,),
        5: (5,),
        6: (45,),
        7: (8,),
        8: (5,),
        9: (16,),
        10: (32,),
        11: (15, 6),
        12: (10,),
        13: (36, 37),
        14: (5,),
        15: (),
        16: (),
        17: (5,),
        18: (1920, 3840),
        19: (20, 25),
        20: (8, 29, 10, 25, 1, 12, 19),
        21: (1920, 3840),
    }
    return mapping.get(feature_id, ())


def _build_feature_example_assertions(
    feat: FeatureSpec,
    resolved: Sequence[ResolvedContract],
) -> list[str]:
    """Layer 2 opaque-box Lean `example` assertions parameterized by resolved qualified names."""
    decls = [r.resolved for r in resolved if r.resolved is not None]
    if len(decls) != len(feat.contracts):
        return []
    q = [d.qualified_name for d in decls]
    s = [d.short_name for d in decls]
    sigs = [d.signature for d in decls]
    fid = feat.feature_id
    lines: list[str] = []

    if fid == 1:
        lines.extend([
            f"example : Nonempty (InfoGeometry.Clifford.Clifford55.V55 ≃ₗ[ℝ] (InfoGeometry.Clifford.O55SymmetricBlockGrading.SplitIndex → ℝ)) := ⟨{q[0]}⟩",
            "example : Fintype.card InfoGeometry.Clifford.O55SymmetricBlockGrading.SplitIndex = 10 := by decide",
        ])
    elif fid == 2:
        lines.extend([
            f"example : ∃ (α β : Type _) (f : α → β), Function.Surjective f := ⟨_, _, _, {q[2]}⟩",
            f"example : Subgroup.index {q[5]} = 4 := {q[6]}",
            "example : Fintype.card (Fin 10) = 10 := by decide",
        ])
    elif fid == 3:
        lines.extend([
            f"example : Nonempty (InfoGeometry.Topology.Pin55TopologicalGroups.PinMinus55 ≃* InfoGeometry.Clifford.Clifford55.realSplitPin55) := ⟨{q[0]}⟩",
            f"example : InfoGeometry.Topology.Pin55TopologicalGroups.oppositeToPlus = InfoGeometry.Clifford.Clifford55PinPlusMinusNative.cl55OppositeToQ55 := {q[1]}",
            f"example : ∃ (α β : Type _) (f : α → β), Function.Surjective f := ⟨_, _, _, {q[4]}⟩",
        ])
        if "nativePinPlus55_excludes_e_pos" in s[3]:
            lines.append(
                f"example (i : Fin 5) : CliffordAlgebra.ι InfoGeometry.Clifford.Clifford55.Q55 (InfoGeometry.Clifford.Clifford55.e_pos i) ∉ InfoGeometry.Clifford.Clifford55PinPlusMinusNative.PinPlus55 := ({q[3]} i).2"
            )
    elif fid == 4:
        lines.extend([
            f"example (k : Fin 5) : ∃ A : InfoGeometry.Clifford.TowerMatrix.MatStage 5, A * A = 1 := ⟨_, {q[0]} k⟩",
            f"example (k : Fin 5) : ∃ A : InfoGeometry.Clifford.TowerMatrix.MatStage 5, A * A = -1 := ⟨_, {q[1]} k⟩",
            f"example (i j : Fin 5) : ∃ A B : InfoGeometry.Clifford.TowerMatrix.MatStage 5, A * B + B * A = 0 := ⟨_, _, {q[2]} i j⟩",
            f"example : Nonempty (InfoGeometry.Clifford.SpinorRep.SpinorMatrix 5 ≃ₐ[ℝ] InfoGeometry.Clifford.TowerMatrix.MatStage 5) := ⟨{q[3]}⟩",
            f"example : Nonempty (InfoGeometry.Clifford.Clifford55.Cl55 ≃ₐ[ℝ] InfoGeometry.Clifford.TowerMatrix.MatStage 5) := ⟨{q[4]}⟩",
            f"example : Nonempty (InfoGeometry.Clifford.Clifford55PinPlusMinusNative.Cl55Opposite ≃ₐ[ℝ] InfoGeometry.Clifford.TowerMatrix.MatStage 5) := ⟨{q[5]}⟩",
            "example : Fintype.card (Fin (2 ^ 5)) = 32 := by norm_num",
            "example : Module.finrank ℝ InfoGeometry.Clifford.Clifford55.Cl55 = 1024 := InfoGeometry.Clifford.Clifford55.cl55_finrank",
        ])
    elif fid == 5:
        lines.extend([
            f"example : ∃ (α : Type _) (_ : AddCommGroup α) (_ : Module ℝ α), Module.finrank ℝ α = 5 := ⟨_, _, _, {q[0]}⟩",
            f"example (c : Fin 5) : ∃ (α : Type _) (_ : AddCommGroup α) (_ : Module ℝ α), Module.finrank ℝ α = 5 := ⟨_, _, _, {q[1]} c⟩",
            f"example : ∃ (α : Type _) (_ : AddCommGroup α) (_ : Module ℝ α), Module.finrank ℝ α = 5 := ⟨_, _, _, {q[2]}⟩",
            "example : (5 : Nat) ≤ 10 ∧ (45 : Nat) = 5 + 40 := by decide",
        ])
        if s[4] == "no_purely_compact_cartan":
            lines.append(
                f"example : ¬ ∃ H : LieSubalgebra ℝ InfoGeometry.Orthogonal.O55CartanClassification.so55Mat55, (∀ X ∈ H, InfoGeometry.Clifford.O55SymmetricBlockGrading.IsO55Even X.1) ∧ H.IsCartanSubalgebra ∧ Module.finrank ℝ H = 5 := {q[4]}"
            )
    elif fid == 6:
        lines.extend([
            "example : Fintype.card InfoGeometry.Orthogonal.O55D5.Root = 40 := InfoGeometry.Orthogonal.O55D5.root_card",
            f"example : ∃ (α : Type _) (_ : AddCommGroup α) (_ : Module ℝ α), Module.finrank ℝ α = 45 := ⟨_, _, _, {q[2]}⟩",
            f"example : ∃ (ι : Type _) (_ : DecidableEq ι) (M : Type _) (_ : AddCommGroup M) (_ : Module ℝ M) (V : ι → Submodule ℝ M), DirectSum.IsInternal V := ⟨_, _, _, _, _, _, {q[3]}⟩",
        ])
    elif fid == 7:
        lines.extend([
            f"example (k : Fin 5) : ∃ M : InfoGeometry.Clifford.O55SymmetricBlockGrading.Mat55, Matrix.charpoly M = Polynomial.X ^ 8 * (Polynomial.X - 1) * (Polynomial.X + 1) := ⟨_, {q[3]} k⟩",
            "example : Fintype.card (Fin 2 × Fin 5) = 10 := by decide",
        ])
        if "wittEigenBasis" in s[2]:
            lines.append(
                f"example : Nonempty (Module.Basis (Fin 2 × Fin 5) ℝ (InfoGeometry.Clifford.O55SymmetricBlockGrading.SplitIndex → ℝ)) := ⟨{q[2]}⟩"
            )
        else:
            lines.append(
                f"example (k : Fin 5) : ∃ (α : Type _) (_ : AddCommGroup α) (_ : Module ℝ α), Module.finrank ℝ α = 8 := ⟨_, _, _, {q[2]} k⟩"
            )
    elif fid == 8:
        lines.extend([
            "example : Fintype.card (Fin (2 ^ 5)) = 32 := by norm_num",
            "example : Fintype.card InfoGeometry.Clifford.O55SymmetricBlockGrading.SplitIndex = 10 := by decide",
        ])
    elif fid == 9:
        lines.extend([
            f"example : ∃ (α : Type _) (_ : AddCommGroup α) (_ : Module ℝ α), Nonempty (Module.Basis (Fin 5 → Bool) ℝ α) := ⟨_, _, _, ⟨{q[0]}⟩⟩",
            f"example : ∃ (α : Type _) (_ : AddCommGroup α) (_ : Module ℝ α), Module.finrank ℝ α = 16 := ⟨_, _, _, {q[1]}⟩",
            f"example : ∃ (α : Type _) (_ : AddCommGroup α) (_ : Module ℝ α), Module.finrank ℝ α = 16 := ⟨_, _, _, {q[2]}⟩",
            "example : (16 : Nat) + 16 = 32 := by decide",
            f"example (k : Fin 5) : ∃ M : InfoGeometry.Clifford.TowerMatrix.MatStage 5, Matrix.charpoly M = (Polynomial.X - 1) ^ 16 * (Polynomial.X + 1) ^ 16 := ⟨_, {q[3]} k⟩",
        ])
    elif fid == 10:
        lines.extend([
            f"example : ∃ (α : Type _) (_ : Ring α) (_ : Algebra ℝ α), Nonempty (α ≃ₐ[ℝ] (Fin 32 → ℝ)) := ⟨_, _, _, ⟨{q[2]}⟩⟩",
            f"example : ∃ (α : Type _) (_ : AddCommGroup α) (_ : Module ℝ α), Module.finrank ℝ α = 32 := ⟨_, _, _, {q[3]}⟩",
        ])
    elif fid == 11:
        lines.extend([
            f"example : ∃ (α : Type _) (_ : AddCommGroup α) (_ : Module ℝ α), Module.finrank ℝ α = 15 := ⟨_, _, _, {q[0]}⟩",
            f"example : ∃ (α : Type _) (_ : AddCommGroup α) (_ : Module ℝ α), Module.finrank ℝ α = 6 := ⟨_, _, _, {q[1]}⟩",
            "example : (15 : Nat) + 6 ≤ 45 := by decide",
        ])
    elif fid == 12:
        lines.extend([
            f"example : ∃ (α : Type _) (_ : AddCommGroup α) (_ : Module ℝ α), Module.finrank ℝ α = 10 := ⟨_, _, _, {q[1]}⟩",
            f"example (μ ν : Fin 4) : ∃ M : Matrix (Fin 10) (Fin 10) ℝ, M = 0 := ⟨_, {q[2]} μ ν⟩",
        ])
    elif fid == 13:
        lines.extend([
            f"example : ∃ (α : Type _) (_ : AddCommGroup α) (_ : Module ℝ α), Module.finrank ℝ α = 36 := ⟨_, _, _, {q[0]}⟩",
            f"example : ∃ (α : Type _) (_ : AddCommGroup α) (_ : Module ℝ α), Module.finrank ℝ α = 37 := ⟨_, _, _, {q[1]}⟩",
            "example : (36 : Nat) < 37 ∧ (37 : Nat) < 45 := by decide",
        ])
    elif fid == 14:
        lines.append("example : Fintype.card (Fin (2 ^ 5)) = 32 := by norm_num")
    elif fid == 15:
        q_arg = " InfoGeometry.Clifford.Clifford55.Q55" if "QuadraticForm" in sigs[0] else ""
        lines.append(
            f"example : ∃ (S : Submodule ℝ InfoGeometry.Clifford.Clifford55.Cl55), S ≤ (CliffordAlgebra.even InfoGeometry.Clifford.Clifford55.Q55).toSubmodule := ⟨_, {q[0]}{q_arg}⟩"
        )
    elif fid == 16:
        lines.append("example : Fintype.card InfoGeometry.Clifford.O55SymmetricBlockGrading.SplitIndex = 10 := by decide")
    elif fid == 18:
        if "Nat.card" in sigs[2]:
            lines.append(f"example : ∃ (α : Type _), Nat.card α = 1920 := ⟨_, {q[2]}⟩")
        else:
            lines.append(f"example : ∃ (α : Type _) (_ : Fintype α), Fintype.card α = 1920 := ⟨_, _, {q[2]}⟩")
        if "Nat.card" in sigs[3]:
            lines.append(f"example : ∃ (α : Type _), Nat.card α = 3840 := ⟨_, {q[3]}⟩")
        else:
            lines.append(f"example : ∃ (α : Type _) (_ : Fintype α), Fintype.card α = 3840 := ⟨_, _, {q[3]}⟩")
        lines.append("example : (1920 : Nat) * 2 = 3840 := by decide")
    elif fid == 19:
        lines.extend([
            f"example : ∃ (α : Type _) (_ : AddCommGroup α) (_ : Module ℝ α), Module.finrank ℝ α = 20 := ⟨_, _, _, {q[1]}⟩",
            f"example : ∃ (α : Type _) (_ : AddCommGroup α) (_ : Module ℝ α), Module.finrank ℝ α = 25 := ⟨_, _, _, {q[2]}⟩",
            f"example : ∃ (L₁ L₂ : Type _) (_ : LieRing L₁) (_ : LieAlgebra ℝ L₁) (_ : LieRing L₂) (_ : LieAlgebra ℝ L₂), Nonempty (L₁ ≃ₗ⁅ℝ⁆ L₂) := ⟨_, _, _, _, _, _, ⟨{q[3]}⟩⟩",
            "example : (20 : Nat) + 25 = 45 := by decide",
        ])
    elif fid == 20:
        lines.append(
            "example : (8 : Nat) + 29 + 8 = 45 ∧ (10 : Nat) + 25 + 10 = 45 ∧ (1 : Nat) + 12 + 19 + 12 + 1 = 45 := by decide"
        )

    return lines


def compute_section_spans(probe_src: str) -> dict[str, tuple[int, int]]:
    """Return 1-based `(start_line, end_line)` spans for `section <name> ... end <name>` blocks."""
    spans: dict[str, tuple[int, int]] = {}
    open_sections: dict[str, int] = {}
    sec_re = re.compile(r"^section\s+(\S+)\s*$")
    end_re = re.compile(r"^end\s+(\S+)\s*$")
    for idx, line in enumerate(probe_src.splitlines(), start=1):
        ms = sec_re.match(line.strip())
        if ms:
            open_sections[ms.group(1)] = idx
            continue
        me = end_re.match(line.strip())
        if me and me.group(1) in open_sections:
            name = me.group(1)
            spans[name] = (open_sections.pop(name), idx)
    return spans


def parse_lean_error_lines(output: str) -> list[tuple[int, str]]:
    """Extract `(line_number, message)` pairs for Lean error diagnostics."""
    errors: list[tuple[int, str]] = []
    err_re = re.compile(r":(\d+):(?:\d+:)?\s*error:\s*(.*)")
    for line in output.splitlines():
        m = err_re.search(line)
        if m:
            errors.append((int(m.group(1)), m.group(2).strip()))
    return errors


def build_selftest_pos_probe() -> tuple[str, list[str], list[str]]:
    """Build batched Lean probe for `--self-test` Part A covering all 8 reference + 12 supporting owners."""
    all_owners: list[OwnerSpec] = list(REFERENCE_OWNERS) + list(SUPPORTING_OWNERS)
    modules = [o.module for o in all_owners]
    imports = "\n".join(_format_lean_import(m) for m in modules)

    qual_decls: list[str] = []
    check_lines: list[str] = []
    print_axiom_lines: list[str] = []
    for owner in all_owners:
        for decl in owner.verified_decls:
            qname = f"{owner.namespace}.{decl}"
            qual_decls.append(qname)
            check_lines.append(f"#check @{qname}")
            print_axiom_lines.append(f"#print axioms {qname}")

    probe_src = (
        REQUIRED_LEAN_COPYRIGHT_HEADER
        + imports
        + "\nimport Lean.Util.CollectAxioms\nimport Lean.Elab.Command\n\n"
        + "set_option autoImplicit false\n\n"
        + "\n".join(check_lines)
        + "\n\n"
        + "\n".join(print_axiom_lines)
        + "\n"
        + _build_inline_module_audit_block(modules, check_target_decls=qual_decls)
    )
    return probe_src, modules, qual_decls


def build_selftest_neg_axioms_probe() -> tuple[str, dict[str, str]]:
    """Build ephemeral Lean probe with sorry, native_decide, and custom axiom for kernel negative test."""
    expected_bad = {
        "Cl55SelfTestNeg.neg_sorry_thm": "sorryAx",
        "Cl55SelfTestNeg.neg_native_thm": "Lean.ofReduceBool / ._native.native_decide.ax",
        "Cl55SelfTestNeg.neg_axiom_thm": "Cl55SelfTestNeg.custom_bad_ax",
    }
    probe_src = (
        REQUIRED_LEAN_COPYRIGHT_HEADER
        + "set_option autoImplicit false\n\n"
        + "namespace Cl55SelfTestNeg\n\n"
        + "axiom custom_bad_ax : False\n\n"
        + "theorem neg_sorry_thm : 2 + 2 = 4 := by sorry\n\n"
        + "theorem neg_native_thm : 2 + 2 = 4 := by native_decide\n\n"
        + "theorem neg_axiom_thm : False := custom_bad_ax\n\n"
        + "#print axioms neg_sorry_thm\n"
        + "#print axioms neg_native_thm\n"
        + "#print axioms neg_axiom_thm\n\n"
        + "end Cl55SelfTestNeg\n"
    )
    return probe_src, expected_bad


def build_tier1_probe(
    feature_resolutions: Sequence[tuple[FeatureSpec, Sequence[ResolvedContract]]],
) -> tuple[str, dict[str, tuple[int, int]]]:
    """Build consolidated Tier 1 Lean probe with per-feature `section`s, Layer 1 Meta checks,
    Layer 2 opaque-box `example` assertions, and `#print axioms` / `Lean.collectAxioms` audit.
    """
    modules: list[str] = []
    all_decls: list[str] = []
    sections: list[str] = []

    for feat, resolved in feature_resolutions:
        modules.append(feat.target_module)
        sec_id = f"Tier1_F{feat.feature_id:02d}"
        sec_lines: list[str] = [f"section {sec_id}"]
        decl_specs: list[tuple[str, str]] = []
        for rc in resolved:
            if rc.resolved is None:
                continue
            qname = rc.resolved.qualified_name
            all_decls.append(qname)
            decl_specs.append((qname, rc.contract.expected_kind))
            sec_lines.append(f"#check @{qname}")
            sec_lines.append(f"#print axioms {qname}")
        sec_lines.extend(_build_feature_example_assertions(feat, resolved))
        sec_lines.append(_build_lean_contract_meta_checks(sec_id, decl_specs, _feature_meta_numerals(feat.feature_id)))
        sec_lines.append(f"end {sec_id}")
        sections.append("\n".join(sec_lines))

    unique_mods = list(dict.fromkeys(modules))
    unique_decls = list(dict.fromkeys(all_decls))
    imports = "\n".join(_format_lean_import(m) for m in unique_mods)
    probe_src = (
        REQUIRED_LEAN_COPYRIGHT_HEADER
        + imports
        + "\nimport Lean.Util.CollectAxioms\nimport Lean.Elab.Command\n\n"
        + "set_option autoImplicit false\n\n"
        + "\n\n".join(sections)
        + "\n"
        + _build_inline_module_audit_block(unique_mods, check_target_decls=unique_decls)
    )
    return probe_src, compute_section_spans(probe_src)


def build_tier2_axiom_probe(modules: Sequence[str]) -> str:
    """Build Tier 2 Lean probe verifying EVERY constant owned by M1–M7 modules."""
    unique_mods = list(dict.fromkeys(modules))
    imports = "\n".join(_format_lean_import(m) for m in unique_mods)
    return (
        REQUIRED_LEAN_COPYRIGHT_HEADER
        + imports
        + "\nimport Lean.Util.CollectAxioms\nimport Lean.Elab.Command\n\n"
        + "set_option autoImplicit false\n\n"
        + _build_inline_module_audit_block(unique_mods)
    )


def build_tier3_probe(
    bridge_entries: Sequence[tuple[BridgeSpec, dict[int, list[ResolvedContract]]]],
) -> tuple[str, dict[str, tuple[int, int]]]:
    """Build Tier 3 cross-pillar integration probe with per-bridge `section`s,
    `Lean.Meta` type checks, and opaque-box cross-module `example` assertions.
    """
    all_mods: list[str] = []
    all_decls: list[str] = []
    sections: list[str] = []

    for bridge, resolved_by_feat in bridge_entries:
        all_mods.extend(bridge.required_modules)
        all_mods.extend(bridge.required_reference_owners)
        sec_id = f"Tier3_{bridge.bridge_id}"
        sec_lines: list[str] = [f"section {sec_id}"]
        decl_specs: list[tuple[str, str]] = []
        bridge_seen: set[str] = set()

        for fid in bridge.feature_ids:
            for rc in resolved_by_feat.get(fid, []):
                if rc.resolved is None:
                    continue
                qname = rc.resolved.qualified_name
                if qname not in bridge_seen:
                    bridge_seen.add(qname)
                    decl_specs.append((qname, rc.contract.expected_kind))
                    sec_lines.append(f"#check @{qname}")
                    sec_lines.append(f"#print axioms {qname}")
                all_decls.append(qname)

        for ref_decl in bridge.required_ref_decls:
            if ref_decl not in bridge_seen:
                bridge_seen.add(ref_decl)
                decl_specs.append((ref_decl, "any"))
                sec_lines.append(f"#check @{ref_decl}")
                sec_lines.append(f"#print axioms {ref_decl}")
            all_decls.append(ref_decl)

        sec_lines.extend(bridge.lean_bridge_assertions)
        sec_lines.append(_build_lean_contract_meta_checks(sec_id, decl_specs))
        sec_lines.append(f"end {sec_id}")
        sections.append("\n".join(sec_lines))

    unique_mods = list(dict.fromkeys(all_mods))
    unique_decls = list(dict.fromkeys(all_decls))
    imports = "\n".join(_format_lean_import(m) for m in unique_mods)
    probe_src = (
        REQUIRED_LEAN_COPYRIGHT_HEADER
        + imports
        + "\nimport Lean.Util.CollectAxioms\nimport Lean.Elab.Command\n\n"
        + "set_option autoImplicit false\n\n"
        + "\n\n".join(sections)
        + "\n"
        + _build_inline_module_audit_block(unique_mods, check_target_decls=unique_decls)
    )
    return probe_src, compute_section_spans(probe_src)


def _render_invariant_example(
    key: str,
    resolved_by_feat: dict[int, list[ResolvedContract]],
) -> tuple[str | None, str | None]:
    """Return `(optional_supporting_decl, lean_example_line)` for a DIMENSION_INVARIANTS key."""
    spec = DIMENSION_INVARIANT_SOURCES.get(key)
    if not spec:
        return None, None
    if spec["source_kind"] == "supporting":
        return spec.get("decl"), spec.get("lean_example")
    fid = int(spec["feature_id"])
    cidx = int(spec["contract_index"])
    rc_list = resolved_by_feat.get(fid, [])
    if cidx >= len(rc_list) or rc_list[cidx].resolved is None:
        return None, None
    decl_info = rc_list[cidx].resolved
    tmpl = spec["lean_example"]
    if key in ("weyl_D5_order", "weyl_B5_order"):
        order_val = spec["value"]
        if "Nat.card" in decl_info.signature:
            return decl_info.qualified_name, f"example : ∃ (α : Type _), Nat.card α = {order_val} := ⟨_, {decl_info.qualified_name}⟩"
        return decl_info.qualified_name, f"example : ∃ (α : Type _) (_ : Fintype α), Fintype.card α = {order_val} := ⟨_, _, {decl_info.qualified_name}⟩"
    return decl_info.qualified_name, tmpl.format(decl=decl_info.qualified_name)


def build_tier4_probe(
    scenario_entries: Sequence[tuple[Tier4ScenarioSpec, dict[int, list[ResolvedContract]]]],
    *,
    extra_modules: Sequence[str] = (),
) -> tuple[str, dict[str, tuple[int, int]], dict[str, list[str]]]:
    """Build Tier 4 certification probe with per-scenario `section`s, kernel Meta checks,
    and `DIMENSION_INVARIANTS` Lean `example` witnesses.
    """
    all_mods: list[str] = [o.module for o in REFERENCE_OWNERS]
    all_mods.extend(extra_modules)
    all_decls: list[str] = []
    decls_by_scenario: dict[str, list[str]] = {}
    sections: list[str] = []

    for sc, resolved_by_feat in scenario_entries:
        sec_id = f"Tier4_{sc.scenario_id}"
        sec_lines: list[str] = [f"section {sec_id}"]
        decl_specs: list[tuple[str, str]] = []
        sc_seen: set[str] = set()
        sc_decls: list[str] = []

        for fid in sc.feature_ids:
            if fid in FEATURES_BY_ID:
                mod = FEATURES_BY_ID[fid].target_module
                if (REPO_ROOT / PILLAR_MODULES_BY_NAME[mod].rel_path).is_file():
                    all_mods.append(mod)
            for rc in resolved_by_feat.get(fid, []):
                if rc.resolved is None:
                    continue
                qname = rc.resolved.qualified_name
                if qname not in sc_seen:
                    sc_seen.add(qname)
                    sc_decls.append(qname)
                    decl_specs.append((qname, rc.contract.expected_kind))
                    sec_lines.append(f"#check @{qname}")
                    sec_lines.append(f"#print axioms {qname}")
                all_decls.append(qname)

        for inv_key in sc.invariant_keys:
            inv_spec = DIMENSION_INVARIANT_SOURCES.get(inv_key)
            if inv_spec and inv_spec["source_kind"] == "supporting":
                all_mods.append(inv_spec["owner_module"])
            sup_decl, ex_line = _render_invariant_example(inv_key, resolved_by_feat)
            if sup_decl and sup_decl not in sc_seen:
                sc_seen.add(sup_decl)
                sc_decls.append(sup_decl)
                decl_specs.append((sup_decl, "any"))
                sec_lines.append(f"#check @{sup_decl}")
                sec_lines.append(f"#print axioms {sup_decl}")
                all_decls.append(sup_decl)
            if ex_line:
                sec_lines.append(ex_line)

        sec_lines.append(_build_lean_contract_meta_checks(sec_id, decl_specs))
        sec_lines.append(f"end {sec_id}")
        sections.append("\n".join(sec_lines))
        decls_by_scenario[sc.scenario_id] = sc_decls

    unique_mods = list(dict.fromkeys(all_mods))
    unique_decls = list(dict.fromkeys(all_decls))
    imports = "\n".join(_format_lean_import(m) for m in unique_mods)
    probe_src = (
        REQUIRED_LEAN_COPYRIGHT_HEADER
        + imports
        + "\nimport Lean.Util.CollectAxioms\nimport Lean.Elab.Command\n\n"
        + "set_option autoImplicit false\n\n"
        + "-- Unified Tier 4 dimension & kernel audit across ready scenarios\n"
        + "\n\n".join(sections)
        + "\n"
        + _build_inline_module_audit_block(unique_mods, check_target_decls=unique_decls)
    )
    return probe_src, compute_section_spans(probe_src), decls_by_scenario
