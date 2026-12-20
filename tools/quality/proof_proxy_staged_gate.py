#!/usr/bin/env python3
"""Pre-commit gate for staged Lean headers and OpenGauss proof-integrity traps."""

from __future__ import annotations

import argparse
import os
import re
import hashlib
import subprocess
import sys
import tempfile
from pathlib import Path
from typing import Sequence

_REPO_ROOT = Path(__file__).resolve().parents[2]
if str(_REPO_ROOT) not in sys.path:
    sys.path.insert(0, str(_REPO_ROOT))

TOP_ANY_DECL_RE = re.compile(
    r"^\s*(?:@\[[^\n]+\]\s*)?(axiom|theorem|lemma|def|abbrev|structure|class)\s+([A-Za-z_][A-Za-z0-9_'.]*)\b"
)
PROP_STRUCTURE_RE = re.compile(
    r"(?m)^[ \t]*(?:@\[[^\n]+\](?:[ \t]*\n[ \t]*|[ \t]+))*(?:(?:private|protected)[ \t]+)?structure[ \t]+"
    r"([A-Za-z_][A-Za-z0-9_'.]*)\b([^\n]*)\n((?:[ \t]*\n|[ \t]+[^\s\n][^\n]*\n)*)"
)
PROP_RESULT_RE = re.compile(
    r"(?m)^\s*(?:@\[[^\n]+\]\s*)*(?:(?:private|protected|noncomputable)\s+)*(?:theorem|lemma|def|abbrev|example)\b"
    r"[^\n]*?:\s*([A-Za-z_][A-Za-z0-9_'.]*)\b(?:[^\n]*?\b(where)\b|\s*:=)"
)
FIELD_ASSIGN_RE = re.compile(r"(?m)^\s+([A-Za-z_][A-Za-z0-9_']*)\s*:=\s*([^\n]+)")
DEBT_BURIAL_COMMENT_RE = re.compile(
    r"\b(DEBT|OPEN CLOSURE DEBT|missing proof|not a proof|removed|no Lean declaration|owner-side proof|not needed here|previous [^\n]*\binterface|contradictory [^\n]*\binterface)\b",
    re.IGNORECASE,
)
MAX_HEARTBEATS_RE = re.compile(r"\bset_option\s+maxHeartbeats\s+([0-9][0-9_]*)\b")
BANNED_BRUTE_TACTIC_RE = re.compile(r"\b(simp_all|grind|aesop|native_decide)(?![A-Za-z0-9_'])")
EXP_FIN_CASES_DECIDE_RE = re.compile(r"\bfin_cases\b[^\n]*<;>[^\n]*\bdecide\b")
EXP_MULTI_REVERT_DECIDE_RE = re.compile(r"\brevert\s+(?:\w+\s+){3,}\w+[^\n]*\bdecide\b")
MULTILINE_FIN_CASES_DECIDE_RE = re.compile(
    r"\bfin_cases\b[^\n]*(?:\n[ \t]*[^\s\n][^\n]*){0,5}?<;>[^\n]*(?:\n[ \t]*[^\s\n][^\n]*){0,3}?(?:[ \t]*|\n[ \t]*)\bdecide\b"
)
IMPORT_LINE_RE = re.compile(
    r"^\s*(?:public\s+|meta\s+)*import(?:\s+all)?\s+([A-Za-z0-9_. ]+)\s*$",
    re.MULTILINE,
)
MULTILINE_REVERT_DECIDE_RE = re.compile(
    r"\brevert\s+(?:[A-Za-z_][A-Za-z0-9_']*[ \t]+){3,}[A-Za-z_][A-Za-z0-9_']*(?:[ \t]*;[ \t]*|[ \t]*\n[ \t]*)\bdecide\b"
)
MONOLITH_IMPORT_RE = re.compile(r"^\s*import\s+(?:Mathlib|InfoGeometry\.All)\s*$")
MONOLITH_IMPORT_ALLOWLIST = frozenset({
    "lean/InfoGeometry.lean",
    "lean/InfoGeometry/All.lean",
    "lean/DAG/Indexer.lean",
})


def strip_lean_comments_and_strings(source: str) -> str:
    """Strip Lean nested `/- ... -/` comments, `--` line comments, strings, and
    backtick-quoted names while preserving newlines for exact line numbers."""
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
                out.extend((" ", " "))
                i += 2
            elif ch == "-" and nxt == "/":
                block_depth -= 1
                out.extend((" ", " "))
                i += 2
            else:
                out.append("\n" if ch == "\n" else " ")
                i += 1
        elif in_string:
            if ch == "\\" and i + 1 < n:
                out.append("\n" if nxt == "\n" else " ")
                i += 2
            elif ch == '"':
                in_string = False
                out.append('"')
                i += 1
            else:
                out.append("\n" if ch == "\n" else " ")
                i += 1
        else:
            if ch == "/" and nxt == "-":
                block_depth = 1
                out.extend((" ", " "))
                i += 2
            elif ch == "-" and nxt == "-":
                while i < n and source[i] != "\n":
                    out.append(" ")
                    i += 1
            elif ch == '"':
                in_string = True
                out.append('"')
                i += 1
            elif ch == "`":
                out.append(" ")
                i += 1
                while i < n and (source[i] == "`" or source[i].isalnum() or source[i] in "_'."):
                    out.append(" ")
                    i += 1
            else:
                out.append(ch)
                i += 1
    return "".join(out)


def check_exponential_tactics_line(
    path: str, line_no: int | None, code_only: str, raw_stripped: str
) -> list[str]:
    """Flag brute-force/exponential tactics, high maxHeartbeats, and monolith imports."""
    loc = f"{path}:{line_no}" if line_no is not None else path
    hits: list[str] = []
    for m in MAX_HEARTBEATS_RE.finditer(code_only):
        val = int(m.group(1).replace("_", ""))
        if val == 0 or val > 400000:
            hits.append(
                f"{loc}: staged unbounded/high maxHeartbeats ({val}; max allowed is 400000): `{raw_stripped}`"
            )
    for m in BANNED_BRUTE_TACTIC_RE.finditer(code_only):
        hits.append(
            f"{loc}: staged banned brute-force/non-kernel tactic `{m.group(1)}` in `{raw_stripped}`"
        )
    if EXP_FIN_CASES_DECIDE_RE.search(code_only) or EXP_MULTI_REVERT_DECIDE_RE.search(code_only):
        hits.append(
            f"{loc}: staged exponential brute-force decide pattern (`fin_cases ... <;> decide` or 4+ variable `revert ... decide`): `{raw_stripped}`"
        )
    if path not in MONOLITH_IMPORT_ALLOWLIST and MONOLITH_IMPORT_RE.match(code_only):
        hits.append(
            f"{loc}: staged monolith barrel import (`{code_only}`); import explicit narrow modules instead"
        )
    return hits


def check_exponential_tactics_hunk(
    path: str, hunk_lines: Sequence[tuple[int | None, str]]
) -> list[str]:
    """Run line + multi-line exponential-tactic checks over a contiguous added hunk."""
    if not hunk_lines:
        return []
    raw_block = "\n".join(raw for _, raw in hunk_lines)
    stripped_block = strip_lean_comments_and_strings(raw_block)
    stripped_lines = stripped_block.split("\n")
    hits: list[str] = []
    seen_exp_locs: set[int] = set()
    for idx, (line_no, raw_line) in enumerate(hunk_lines):
        code_line = re.sub(r"\btrace\[[^\]]*\]", "", stripped_lines[idx]).strip()
        if not code_line:
            continue
        line_hits = check_exponential_tactics_line(path, line_no, code_line, raw_line.strip())
        for h in line_hits:
            if "exponential brute-force decide pattern" in h:
                seen_exp_locs.add(idx)
            hits.append(h)
    clean_block = re.sub(r"\btrace\[[^\]]*\]", "", stripped_block)
    for pat in (MULTILINE_FIN_CASES_DECIDE_RE, MULTILINE_REVERT_DECIDE_RE):
        for m in pat.finditer(clean_block):
            start_idx = clean_block[:m.start()].count("\n")
            if start_idx in seen_exp_locs:
                continue
            seen_exp_locs.add(start_idx)
            line_no, raw_line = hunk_lines[start_idx]
            loc = f"{path}:{line_no}" if line_no is not None else path
            hits.append(
                f"{loc}: staged multi-line exponential brute-force decide pattern near `{raw_line.strip()}`"
            )
    return hits


def _strip_strings_backticks_and_line_comment(line: str) -> str:
    """Remove string literals, backtick-quoted Lean names, and trailing `--` comments."""
    no_strings = re.sub(r'"(?:\\.|[^"\\])*"', '""', line)
    no_comment = re.sub(r"--.*$", "", no_strings)
    no_trace = re.sub(r"\btrace\[[^\]]*\]", "", no_comment)
    return re.sub(r"`+[A-Za-z_][A-Za-z0-9_'.]*", "", no_trace)
REQUIRED_LEAN_COPYRIGHT_HEADER = (
    "/-\n"
    "Copyright (c) 2026 InfoGeometry Authors. All rights reserved.\n"
    "Released under Apache 2.0 license as described in the file LICENSE.\n"
    "Authors: InfoGeometry Engine Contributors\n"
    "-/\n"
)
EXECUTED_GATE_SOURCES = (
    "tools/quality/proof_proxy_staged_gate.py",
    "tools/infra/opengauss_screener.py",
)


class ActiveIndexCache:
    """Memoize imported-file reads for one stable staged-entry snapshot.

    In unscoped runs (e.g. git pre-commit with no path arguments), stability is
    measured over the full Git index via canonical stage-entry listing so stat
    refreshes are ignored while any staged change aborts mixed snapshots.

    In scoped runs (`scope_paths` non-empty), index inspection and stability
    checks stay proportional to the target files and their imported closure so
    concurrent staging of unrelated files in a multi-agent worktree does not
    cause O(whole-repo) scans or false-positive aborts.
    """

    def __init__(self, repo_root: Path, scope_paths: Sequence[str] | None = None):
        self.repo_root = repo_root
        self._tracked: dict[str, bool] = {}
        self._matches: dict[str, bool] = {}
        self._blobs: dict[str, tuple[int, bytes, str]] = {}
        self._imports: dict[str, list[str]] = {}
        self.checked_clean_imports: set[str] = set()
        self.materialized_imports: set[str] = set()
        self.t17_taint_memo: dict[str, tuple[set[str], set[str], set[str]]] = {}
        self._tracked_all: set[str] | None = None
        self._dirty_worktree_all: set[str] | None = None
        self._observed_stage_entries: dict[str, bytes] = {}
        if scope_paths:
            self._scoped = True
            self._index_signature = None
            self._scoped_valid = self._resolve_index_path() is not None
            if self._scoped_valid:
                resolved_root = self.repo_root.resolve()
                normalized: list[str] = []
                for raw in scope_paths:
                    p = Path(raw)
                    if p.is_absolute():
                        try:
                            rel = p.resolve().relative_to(resolved_root).as_posix()
                        except ValueError:
                            rel = p.as_posix()
                    else:
                        rel = p.as_posix()
                        while rel.startswith("./"):
                            rel = rel[2:]
                    candidate_disk = self.repo_root / rel
                    if rel and not candidate_disk.is_dir():
                        normalized.append(rel)
                if normalized:
                    self.observe_paths(normalized)
        else:
            self._scoped = False
            self._scoped_valid = True
            self._index_signature = self._read_index_signature(populate_sets=True)

    def _resolve_index_path(self) -> Path | None:
        configured = os.environ.get("GIT_INDEX_FILE")
        if configured:
            index_path = Path(configured)
            if not index_path.is_absolute():
                index_path = self.repo_root / index_path
        else:
            path_result = subprocess.run(
                ["git", "rev-parse", "--git-path", "index"],
                cwd=self.repo_root,
                capture_output=True,
                text=True,
                check=False,
            )
            if path_result.returncode != 0:
                return None
            index_path = Path(path_result.stdout.strip())
            if not index_path.is_absolute():
                index_path = self.repo_root / index_path
        return index_path if index_path.is_file() else None

    def _read_index_signature(self, populate_sets: bool = False) -> str | None:
        if self._resolve_index_path() is None:
            return None
        result = subprocess.run(
            ["git", "ls-files", "--stage", "-z"],
            cwd=self.repo_root,
            capture_output=True,
            check=False,
        )
        if result.returncode != 0:
            return None
        if populate_sets:
            tracked_set: set[str] = set()
            for entry in result.stdout.split(b"\0"):
                if not entry or b"\t" not in entry:
                    continue
                _meta, raw_path = entry.split(b"\t", 1)
                tracked_set.add(raw_path.decode("utf-8", errors="replace"))
            self._tracked_all = tracked_set
            diff_res = subprocess.run(
                ["git", "diff", "--ignore-submodules=all", "--name-only", "-z"],
                cwd=self.repo_root,
                capture_output=True,
                check=False,
            )
            if diff_res.returncode == 0:
                self._dirty_worktree_all = {
                    p.decode("utf-8", errors="replace")
                    for p in diff_res.stdout.split(b"\0")
                    if p
                }
        return hashlib.sha256(result.stdout).hexdigest()

    def _query_stage_map(self, paths: Sequence[str]) -> dict[str, bytes] | None:
        if not paths:
            return {}
        stage_map: dict[str, bytes] = {p: b"" for p in paths}
        # Import closures can include tens of thousands of files. Keep each
        # subprocess argument vector comfortably below the platform ARG_MAX.
        for start in range(0, len(paths), 256):
            batch = paths[start:start + 256]
            result = subprocess.run(
                ["git", "ls-files", "--stage", "-z", "--", *batch],
                cwd=self.repo_root,
                capture_output=True,
                check=False,
            )
            if result.returncode != 0:
                return None
            for entry in result.stdout.split(b"\0"):
                if not entry or b"\t" not in entry:
                    continue
                _meta, raw_path = entry.split(b"\t", 1)
                rel = raw_path.decode("utf-8", errors="replace")
                if rel in stage_map:
                    stage_map[rel] = stage_map[rel] + entry + b"\0"
        return stage_map

    def observe_paths(self, rel_paths: Sequence[str]) -> None:
        """Batch-populate tracked, worktree-clean, and stage-entry state in scoped mode."""
        if not self._scoped:
            return
        unseen = sorted({p for p in rel_paths if p and p not in self._observed_stage_entries})
        if not unseen:
            return
        stage_map = self._query_stage_map(unseen)
        if stage_map is None:
            self._scoped_valid = False
            for p in unseen:
                self._observed_stage_entries[p] = b""
                self._tracked.setdefault(p, False)
            return
        tracked_now: list[str] = []
        for p, stage_bytes in stage_map.items():
            self._observed_stage_entries[p] = stage_bytes
            is_tracked = bool(stage_bytes)
            self._tracked[p] = is_tracked
            if is_tracked and p not in self._matches:
                tracked_now.append(p)
        if tracked_now:
            dirty: set[str] = set()
            diff_ok = True
            for start in range(0, len(tracked_now), 256):
                batch = tracked_now[start:start + 256]
                diff_res = subprocess.run(
                    ["git", "diff", "--ignore-submodules=all", "--name-only", "-z", "--", *batch],
                    cwd=self.repo_root,
                    capture_output=True,
                    check=False,
                )
                if diff_res.returncode != 0:
                    diff_ok = False
                    break
                dirty.update(
                    item.decode("utf-8", errors="replace")
                    for item in diff_res.stdout.split(b"\0")
                    if item
                )
            if diff_ok:
                for p in tracked_now:
                    disk = self.repo_root / p
                    self._matches[p] = (p not in dirty) and disk.exists() and not disk.is_symlink()

    def still_current(self) -> bool:
        """Fail closed if index-backed reads crossed an active-index update."""
        if self._scoped:
            if not self._scoped_valid or self._resolve_index_path() is None:
                return False
            if not self._observed_stage_entries:
                return True
            current = self._query_stage_map(sorted(self._observed_stage_entries))
            return current is not None and current == self._observed_stage_entries
        return self._index_signature is not None and self._index_signature == self._read_index_signature()

    def tracked(self, relative_path: str) -> bool:
        if relative_path not in self._tracked:
            if self._tracked_all is not None:
                self._tracked[relative_path] = relative_path in self._tracked_all
            elif self._scoped:
                self.observe_paths([relative_path])
            else:
                result = subprocess.run(
                    ["git", "ls-files", "--error-unmatch", "--", relative_path],
                    cwd=self.repo_root,
                    capture_output=True,
                    text=True,
                    check=False,
                )
                self._tracked[relative_path] = result.returncode == 0
        return self._tracked[relative_path]

    def matches_worktree(self, relative_path: str) -> bool:
        if relative_path not in self._matches:
            if (
                self._dirty_worktree_all is not None
                and self._tracked_all is not None
                and relative_path in self._tracked_all
                and (self.repo_root / relative_path).exists()
            ):
                self._matches[relative_path] = relative_path not in self._dirty_worktree_all
            else:
                if self._scoped:
                    self.observe_paths([relative_path])
                if relative_path not in self._matches:
                    result = subprocess.run(
                        ["git", "diff", "--quiet", "--", relative_path],
                        cwd=self.repo_root,
                        capture_output=True,
                        check=False,
                    )
                    self._matches[relative_path] = result.returncode == 0
        return self._matches[relative_path]

    def blob(self, relative_path: str) -> tuple[int, bytes, str]:
        if relative_path not in self._blobs:
            disk_path = self.repo_root / relative_path
            is_clean_disk = False
            if (
                self._dirty_worktree_all is not None
                and self._tracked_all is not None
                and relative_path in self._tracked_all
                and relative_path not in self._dirty_worktree_all
            ):
                is_clean_disk = True
            elif self._scoped and self.tracked(relative_path) and self.matches_worktree(relative_path):
                is_clean_disk = True
            if is_clean_disk and disk_path.is_file() and not disk_path.is_symlink():
                try:
                    self._blobs[relative_path] = (0, disk_path.read_bytes(), "")
                    return self._blobs[relative_path]
                except OSError:
                    pass
            result = subprocess.run(
                ["git", "show", f":{relative_path}"],
                cwd=self.repo_root,
                capture_output=True,
                check=False,
            )
            detail = result.stderr.decode("utf-8", errors="replace").strip()
            self._blobs[relative_path] = (result.returncode, result.stdout, detail)
        return self._blobs[relative_path]

    def imports(self, source: str) -> list[str]:
        if source not in self._imports:
            try:
                from tools.infra.opengauss_screener import _strip_lean_comments_and_strings
            except ImportError:
                return []
            clean = _strip_lean_comments_and_strings(source)
            self._imports[source] = [
                module for line in IMPORT_LINE_RE.findall(clean) for module in line.split()
            ]
        # Callers consume their pending worklists with ``pop``. Return a copy
        # so one traversal cannot empty the memoized imports for another.
        return list(self._imports[source])


def git(args: list[str]) -> str:
    return subprocess.check_output(["git", *args], text=True)


def _main_index_env() -> dict[str, str]:
    """Environment whose git commands read the repository's main index.

    `git commit --only <paths>` runs hooks with `GIT_INDEX_FILE` pointing at a
    temporary index built from `HEAD` plus the named paths. Comparing checker
    sources against that temporary index would report every staged (but not yet
    committed) checker edit as unstaged. The requirement enforced here is that
    the executed checker equals what the user has staged, i.e. the main index.
    """
    env = dict(os.environ)
    env.pop("GIT_INDEX_FILE", None)
    return env


def checker_index_mismatches(repo_root: Path | None = None) -> list[str]:
    """Return gate source paths whose worktree contents differ from the index.

    The hook executes these files from the worktree while reading Lean payloads
    from stage-0 index blobs. Refuse that mixed snapshot if checker edits have
    not been staged (or unstaged) consistently. The comparison uses the main
    index, so partial commits (`git commit --only`) are judged by the same rule.
    """
    env = _main_index_env()
    result = subprocess.run(
        ["git", "diff", "--quiet", "--", *EXECUTED_GATE_SOURCES],
        cwd=repo_root,
        capture_output=True,
        text=True,
        check=False,
        env=env,
    )
    if result.returncode == 0:
        return []
    if result.returncode == 1:
        changed = subprocess.run(
            ["git", "diff", "--name-only", "--", *EXECUTED_GATE_SOURCES],
            cwd=repo_root,
            capture_output=True,
            text=True,
            check=True,
            env=env,
        ).stdout
        return [line for line in changed.splitlines() if line]
    detail = result.stderr.strip() or f"git diff exited {result.returncode}"
    return [f"gate-source-index-comparison-failed: {detail}"]


def _candidate_import_paths(module: str, repo_root: Path) -> list[Path]:
    relative = Path(*module.split("."))
    roots = (repo_root / "lean", repo_root / "proofs")
    if module.startswith("proofs."):
        relative = Path(*module.removeprefix("proofs.").split("."))
        roots = (repo_root / "proofs",)
    return [root / relative.with_suffix(".lean") for root in roots]


def imported_source_index_mismatches(
    source: str, repo_root: Path = _REPO_ROOT,
    index_cache: ActiveIndexCache | None = None,
) -> list[str]:
    """Require repo-local imports read by the screener to match the active index.

    The screener's T16/T17 import checks resolve Lean files from the worktree.
    This guard keeps those reads consistent with the staged declaration being
    screened, including `git commit --only`'s temporary commit index.
    """
    try:
        from tools.infra.opengauss_screener import _strip_lean_comments_and_strings
    except ImportError:
        return ["cannot load canonical QMS comment stripper for import consistency check"]

    def imports_of(text: str) -> list[str]:
        if index_cache is not None:
            return index_cache.imports(text)
        clean = _strip_lean_comments_and_strings(text)
        return [module for line in IMPORT_LINE_RE.findall(clean) for module in line.split()]

    wave = imports_of(source)
    seen: set[Path] = set()
    clean_visited: set[str] = set()
    mismatches: set[str] = set()
    while wave:
        modules_wave = wave
        wave = []
        if index_cache is not None and getattr(index_cache, "_scoped", False):
            batch_candidates = [
                cand.relative_to(repo_root).as_posix()
                for mod in modules_wave
                for cand in _candidate_import_paths(mod, repo_root)
            ]
            index_cache.observe_paths(batch_candidates)
        for module in modules_wave:
            candidates = _candidate_import_paths(module, repo_root)
            candidate = None
            for path in candidates:
                if path.is_file():
                    candidate = path
                    break
                relative_path = path.relative_to(repo_root).as_posix()
                if (
                    index_cache.tracked(relative_path)
                    if index_cache
                    else subprocess.run(
                        ["git", "ls-files", "--error-unmatch", "--", relative_path],
                        cwd=repo_root, capture_output=True, text=True, check=False,
                    ).returncode == 0
                ):
                    mismatches.add(
                        f"{relative_path} (present in active index but missing from worktree)"
                    )
            if candidate is None or candidate in seen:
                continue
            seen.add(candidate)
            relative_path = candidate.relative_to(repo_root).as_posix()
            if index_cache is not None and relative_path in index_cache.checked_clean_imports:
                continue
            if candidate.is_symlink():
                mismatches.add(f"{relative_path} (repo-local Lean imports may not be symlinks)")
                continue
            is_tracked = (
                index_cache.tracked(relative_path)
                if index_cache
                else subprocess.run(
                    ["git", "ls-files", "--error-unmatch", "--", relative_path],
                    cwd=repo_root, capture_output=True, text=True, check=False,
                ).returncode == 0
            )
            if not is_tracked:
                mismatches.add(f"{relative_path} (not present in active index)")
                continue
            matches_worktree = (
                index_cache.matches_worktree(relative_path)
                if index_cache
                else subprocess.run(
                    ["git", "diff", "--quiet", "--", relative_path],
                    cwd=repo_root, capture_output=True, check=False,
                ).returncode == 0
            )
            if not matches_worktree:
                mismatches.add(f"{relative_path} (worktree differs from active index)")
                continue
            clean_visited.add(relative_path)
            try:
                wave.extend(imports_of(candidate.read_text(encoding="utf-8")))
            except OSError as exc:
                mismatches.add(f"{relative_path} (cannot read imported source: {exc})")
    if not mismatches and index_cache is not None:
        index_cache.checked_clean_imports.update(clean_visited)
    return sorted(mismatches)


def materialize_indexed_imports(
    source: str, repo_root: Path, snapshot_root: Path,
    index_cache: ActiveIndexCache | None = None,
    materialized: set[str] | None = None,
) -> list[str]:
    """Materialize the transitive repo-local import closure from the active index."""
    try:
        from tools.infra.opengauss_screener import _strip_lean_comments_and_strings
    except ImportError:
        return ["cannot load canonical QMS comment stripper for indexed import snapshot"]

    def imports_of(text: str) -> list[str]:
        if index_cache is not None:
            return index_cache.imports(text)
        clean = _strip_lean_comments_and_strings(text)
        return [module for line in IMPORT_LINE_RE.findall(clean) for module in line.split()]

    pending = imports_of(source)
    seen: set[str] = (
        materialized
        if materialized is not None
        else (index_cache.materialized_imports if index_cache is not None else set())
    )
    errors: list[str] = []
    while pending:
        module = pending.pop()
        relative = Path(*module.split("."))
        roots = (Path("lean"), Path("proofs"))
        if module.startswith("proofs."):
            relative = Path(*module.removeprefix("proofs.").split("."))
            roots = (Path("proofs"),)
        candidates = [root / relative.with_suffix(".lean") for root in roots]
        indexed_path = None
        for candidate in candidates:
            relative_path = candidate.as_posix()
            tracked = index_cache.tracked(relative_path) if index_cache else subprocess.run(
                ["git", "ls-files", "--error-unmatch", "--", relative_path],
                cwd=repo_root,
                capture_output=True,
                text=True,
                check=False,
            ).returncode == 0
            if tracked:
                indexed_path = relative_path
                break
        if indexed_path is None or indexed_path in seen:
            continue
        seen.add(indexed_path)
        if index_cache is not None:
            blob_returncode, blob_stdout, detail = index_cache.blob(indexed_path)
        else:
            blob = subprocess.run(
                ["git", "show", f":{indexed_path}"],
                cwd=repo_root,
                capture_output=True,
                check=False,
            )
            blob_returncode, blob_stdout = blob.returncode, blob.stdout
            detail = blob.stderr.decode("utf-8", errors="replace").strip()
        if blob_returncode != 0:
            errors.append(f"{indexed_path} (cannot read active-index blob: {detail})")
            continue
        destination = snapshot_root / indexed_path
        destination.parent.mkdir(parents=True, exist_ok=True)
        try:
            if not destination.exists():
                destination.write_bytes(blob_stdout)
        except OSError as exc:
            errors.append(f"{indexed_path} (cannot materialize active-index blob: {exc})")
            continue
        pending.extend(imports_of(blob_stdout.decode("utf-8", errors="replace")))
    return errors


def aggregate_prop_constructors(source: str) -> list[tuple[str, str]]:
    """Find theorem/def constructors that merely bundle a Prop structure's fields.

    Predicate structures are allowed. This catches the aggregate theorem wrapper
    structurally, independent of names chosen for its type, theorem, or fields,
    across `where`, `{ ... }`, `⟨...⟩`, and `.mk` constructor styles.
    """
    try:
        from tools.infra.opengauss_screener import _strip_lean_comments_and_strings
        source = _strip_lean_comments_and_strings(source)
    except ImportError:
        pass
    found: list[tuple[str, str]] = []
    for structure in PROP_STRUCTURE_RE.finditer(source):
        type_name, header, body = structure.groups()
        if not re.search(r":\s*Prop\s+where\s*$", header):
            continue
        if type_name.startswith("Is") and re.search(r"[({\[⦃]", header[:header.rfind(":")]):
            continue
        fields = [
            item.group(1)
            for item in re.finditer(r"(?m)^\s+([A-Za-z_][A-Za-z0-9_']*)\s*:", body)
        ]
        field_set = set(fields)
        if len(field_set) < 2:
            continue
        for constructor in PROP_RESULT_RE.finditer(source):
            if constructor.group(1) != type_name:
                continue
            is_where = constructor.group(2) == "where"
            tail = source[constructor.end():]
            next_decl = re.search(r"(?m)^\S", tail)
            if next_decl:
                tail = tail[:next_decl.start()]
            if is_where:
                assignments = FIELD_ASSIGN_RE.findall(tail)
                selected = [(name, value.strip()) for name, value in assignments if name in field_set]
                if field_set <= {name for name, _ in selected} and all(
                    re.fullmatch(r"[A-Za-z_][A-Za-z0-9_'.]*(?:\s+[^\n]+)?", value)
                    for _, value in selected
                ):
                    found.append((type_name, constructor.group(0).strip()))
            else:
                rhs = tail.strip()
                brace_assignments = re.findall(
                    r"([A-Za-z_][A-Za-z0-9_']*)\s*:=\s*([^,}\n]+)", rhs
                )
                selected = [(name, value.strip()) for name, value in brace_assignments if name in field_set]
                if field_set <= {name for name, _ in selected}:
                    found.append((type_name, constructor.group(0).strip()))
                    continue
                anon = re.search(r"⟨([^⟩]+)⟩", rhs)
                if anon and len([p for p in anon.group(1).split(",") if p.strip()]) >= len(field_set):
                    found.append((type_name, constructor.group(0).strip()))
                    continue
                if re.search(rf"\b{re.escape(type_name)}\.mk\b", rhs):
                    found.append((type_name, constructor.group(0).strip()))
    return found


def check_text(
    lean_path: str, source: str, repo_root: Path = _REPO_ROOT,
    index_cache: ActiveIndexCache | None = None,
    snapshot_root: Path | None = None,
    materialized: set[str] | None = None,
    strict: bool = False,
) -> list[str]:
    """Check staged Lean source with the canonical OpenGauss source screener."""
    failures: list[str] = []
    if not source.startswith(REQUIRED_LEAN_COPYRIGHT_HEADER):
        failures.append(
            f"{lean_path}: missing or malformed required InfoGeometry copyright and license header"
        )
    for mismatch in imported_source_index_mismatches(source, repo_root, index_cache):
        failures.append(
            f"{lean_path}: imported Lean source is not a consistent active-index snapshot: {mismatch}"
        )
    try:
        from tools.infra.opengauss_screener import screen_lean_content

        def record_violations(violations) -> None:
            for violation in violations:
                if violation.severity == "ERROR" or (strict and violation.severity == "WARNING"):
                    failures.append(
                        f"{lean_path}:{violation.line_number}: OpenGauss {violation.trap_id} "
                        f"{violation.trap_name}: {violation.message} ({violation.matched_text})"
                    )

        def screen_with_snapshot(root: Path) -> None:
            for mismatch in materialize_indexed_imports(
                source, repo_root, root, index_cache, materialized=materialized,
            ):
                failures.append(
                    f"{lean_path}: cannot build active-index import snapshot: {mismatch}"
                )
            record_violations(
                screen_lean_content(
                    source,
                    filename=lean_path,
                    import_root=root,
                    taint_memo=(index_cache.t17_taint_memo if index_cache is not None else None),
                )
            )

        if snapshot_root is None and index_cache is not None:
            blob_errors_seen: set[str] = set()

            def import_source_reader(module: str) -> tuple[str, str] | None:
                for cand in _candidate_import_paths(module, repo_root):
                    rel = cand.relative_to(repo_root).as_posix()
                    if index_cache.tracked(rel):
                        rc, raw_bytes, detail = index_cache.blob(rel)
                        if rc != 0:
                            if rel not in blob_errors_seen:
                                blob_errors_seen.add(rel)
                                failures.append(
                                    f"{lean_path}: cannot build active-index import snapshot: {rel} "
                                    f"(cannot read active-index blob: {detail})"
                                )
                            return None
                        return rel, raw_bytes.decode("utf-8", errors="replace")
                return None

            record_violations(
                screen_lean_content(
                    source,
                    filename=lean_path,
                    import_root=repo_root,
                    import_source_reader=import_source_reader,
                    taint_memo=index_cache.t17_taint_memo,
                )
            )
        elif snapshot_root is not None:
            screen_with_snapshot(snapshot_root)
        else:
            with tempfile.TemporaryDirectory(prefix="opengauss-index-imports-") as temp_dir:
                screen_with_snapshot(Path(temp_dir))
    except ImportError:
        failures.append(
            f"{lean_path}: cannot load the canonical QMS source checker; refusing to certify this staged Lean file"
        )
    for type_name, constructor in aggregate_prop_constructors(source):
        failures.append(
            f"{lean_path}: `{constructor}` constructs Prop structure `{type_name}` by bundling field proofs; audit the owner theorems directly"
        )
    return failures


def main(argv: list[str] | None = None) -> int:
    ap = argparse.ArgumentParser(description="Pre-commit gate for staged Lean files.")
    ap.add_argument(
        "--strict",
        action="store_true",
        help="Fail on WARNING-level OpenGauss findings as well as ERRORs.",
    )
    ap.add_argument(
        "paths",
        nargs="*",
        help="Optional Lean file paths to scope the staged check (defaults to all staged *.lean files).",
    )
    args = ap.parse_args([] if argv is None else argv)
    pathspecs = args.paths if args.paths else ["*.lean"]

    repo_root = Path(git(["rev-parse", "--show-toplevel"]).strip())
    index_cache = ActiveIndexCache(repo_root, scope_paths=(args.paths if args.paths else None))
    out = git(["diff", "--cached", "--unified=0", "--", *pathspecs])
    failures: list[str] = []
    path = ""
    line_no: int | None = None
    block_comment_depth = 0
    removed_decl_files: set[str] = set()
    debt_comment_files: set[str] = set()
    hunk_lines: list[tuple[int | None, str]] = []

    def flush_hunk() -> None:
        nonlocal hunk_lines
        if hunk_lines:
            failures.extend(check_exponential_tactics_hunk(path, hunk_lines))
            hunk_lines = []

    for line in out.splitlines():
        if line.startswith("+++ b/"):
            flush_hunk()
            path = line[6:]
            block_comment_depth = 0
            continue
        if line.startswith("@@"):
            flush_hunk()
            m = re.search(r"\+(\d+)(?:,(\d+))?", line)
            line_no = int(m.group(1)) if m else None
            continue
        if line.startswith("-") and not line.startswith("---"):
            flush_hunk()
            if TOP_ANY_DECL_RE.match(line[1:].strip()):
                removed_decl_files.add(path)
            continue
        if not line.startswith("+") or line.startswith("+++"):
            flush_hunk()
            if line_no is not None:
                line_no += 1
            continue
        added = line[1:]
        hunk_lines.append((line_no, added))
        loc = f"{path}:{line_no}" if line_no is not None else path
        stripped = added.strip()
        opens = stripped.count("/-")
        closes = stripped.count("-/")
        in_comment = (
            block_comment_depth > 0
            or stripped.startswith(("--", "/-", "*"))
            or "--" in stripped
            or opens > 0
            or closes > 0
        )
        block_comment_depth = max(0, block_comment_depth + opens - closes)
        if in_comment and DEBT_BURIAL_COMMENT_RE.search(stripped):
            debt_comment_files.add(path)
        if block_comment_depth > 0 or stripped.startswith(("--", "/-", "*")):
            if line_no is not None:
                line_no += 1
            continue
        code_only = re.sub(
            r"/-.*?-/", "", _strip_strings_backticks_and_line_comment(stripped)
        ).strip()
        if not code_only:
            if line_no is not None:
                line_no += 1
            continue
        if re.search(
            r"^\s*(?:axiom|postulate)\s+(?:«[^»\n]+»|[^\W\d][\w'.]*)\s*:|^\s*(?:admit|sorry|sorryAx)\b",
            code_only,
        ):
            failures.append(f"{loc}: staged forbidden placeholder `{stripped}`")
        if line_no is not None:
            line_no += 1
    flush_hunk()
    staged_lean_paths = set(
        path
        for path in subprocess.check_output(
            ["git", "diff", "--cached", "--name-only", "-z", "--diff-filter=ACMRT", "--", *pathspecs]
        ).split(b"\0")
        if path and path.endswith(b".lean") and (args.paths or not path.startswith(b"scratch/"))
    )
    if index_cache._scoped and staged_lean_paths:
        index_cache.observe_paths([p.decode("utf-8", errors="replace") for p in staged_lean_paths])
    if staged_lean_paths:
        mismatches = checker_index_mismatches(repo_root)
        if mismatches:
            failures.append(
                "executed QMS gate source differs from staged index; stage or discard checker edits before committing: "
                + ", ".join(mismatches)
            )
    blob_by_path: dict[bytes, str] = {}
    if staged_lean_paths:
        staged_entries = subprocess.check_output(["git", "ls-files", "-s", "-z", "--", *pathspecs])
        for entry in staged_entries.split(b"\0"):
            if not entry:
                continue
            metadata, raw_path = entry.split(b"\t", 1)
            fields = metadata.decode("ascii").split()
            if len(fields) == 3 and fields[2] == "0":
                blob_by_path[raw_path] = fields[1]
    missing_stage_blobs = staged_lean_paths - blob_by_path.keys()
    for raw_path in sorted(missing_stage_blobs):
        failures.append(
            f"{raw_path.decode('utf-8', errors='replace')}: staged Lean path has no stage-0 index blob to validate"
        )
    paths_and_blobs = [
        (path, blob_by_path[path]) for path in sorted(staged_lean_paths) if path in blob_by_path
    ]
    blob_data = subprocess.run(
        ["git", "cat-file", "--batch"],
        input=("\n".join(blob for _, blob in paths_and_blobs) + "\n").encode(),
        capture_output=True,
        check=True,
    ).stdout
    cursor = 0
    staged_sources: list[tuple[str, str]] = []
    for raw_path, _blob in paths_and_blobs:
        header_end = blob_data.index(b"\n", cursor)
        header = blob_data[cursor:header_end].split()
        size = int(header[2])
        start = header_end + 1
        raw_bytes = blob_data[start:start + size]
        source = raw_bytes.decode("utf-8", errors="replace")
        cursor = start + size + 1
        lean_path = raw_path.decode("utf-8", errors="replace")
        index_cache._blobs[lean_path] = (0, raw_bytes, "")
        staged_sources.append((lean_path, source))
    for lean_path, source in staged_sources:
        failures.extend(check_text(
            lean_path,
            source,
            repo_root,
            index_cache=index_cache,
            strict=args.strict,
        ))
    for buried in sorted(removed_decl_files & debt_comment_files):
        failures.append(
            f"{buried}: staged deletion of Lean declarations with natural-language debt comments; keep open debt compiler-visible instead of burying it in prose"
        )

    if not index_cache.still_current():
        failures.append(
            "active Git index changed during staged proof-proxy scan; refusing mixed-snapshot certification"
        )

    if failures:
        print("proof_proxy_staged_gate: FAIL", file=sys.stderr)
        for failure in failures:
            print(f"  - {failure}", file=sys.stderr)
        return 1
    print("proof_proxy_staged_gate: ok")
    return 0


if __name__ == "__main__":
    raise SystemExit(main(sys.argv[1:]))
