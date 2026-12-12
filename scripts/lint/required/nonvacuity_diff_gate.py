#!/usr/bin/env python3
"""Diff-only gate for linter escape hatches on newly added Lean lines.

Carrier invention (new ``structure`` / ``class`` / ``inductive`` / ``abbrev``
and new or changed fields) is already enforced by
``tools/quality/proof_proxy_staged_gate.py --strict``. This gate deliberately
does not duplicate that check; it covers only the environment-sabotage surface
that gate does not inspect:

* ``set_option linter.`` suppression of any repository warning;
* ``set_option autoImplicit true`` / ``set_option relaxedAutoImplicit true``;
* ``import Paperproof``;
* ``clear`` inside a tactic block (unpacking a carrier and discarding fields).

Only added lines are inspected. By default this covers the working-tree diff
against HEAD plus untracked files; ``--staged`` restricts the scan to the
index diff, so unrelated unstaged edits cannot block a commit. Legacy debt
stays visible to the other audits but is not blocked here.

This is a policy/navigation check, not a proof authority. Lean owners and the
kernel remain authoritative for mathematical claims.
"""

from __future__ import annotations

import argparse
import ast
import re
import subprocess
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parents[3]

LINTER_OFF_RE = re.compile(r"^\s*set_option\s+linter\.")
AUTOIMPLICIT_ON_RE = re.compile(
    r"^\s*set_option\s+(?:relaxed)?autoImplicit\s+(?:true\b|:=\s*true\b)"
)
PAPERPROOF_RE = re.compile(r"^\s*import\s+Paperproof\b")
CLEAR_RE = re.compile(
    r"^\s*(?:(?:all_goals|any_goals|by|case\s+[^\s]+\s*=>|·)\s+)*clear\s+[A-Za-z_]"
)

EXCLUDED_PARTS = {"archive", "quarantine", "external_refs", ".lake", ".runtime", "artifacts", "reports"}


def git_output(args: list[str]) -> list[str]:
    result = subprocess.run(
        ["git", *args], cwd=ROOT, text=True, capture_output=True, check=True
    )
    return [line for line in result.stdout.splitlines() if line.strip()]


def active_root() -> Path:
    import os
    chosen = os.environ.get("LEAN_SOURCE_ROOT")
    if not chosen:
        # Ground the default in Lake's declared srcDir rather than directory
        # existence: this repository carries a `src/` mirror as well.
        lakefile = ROOT / "lakefile.lean"
        match = re.search(r"^\s*srcDir\s*:=\s*\"([^\"]+)\"", lakefile.read_text(encoding="utf-8"), re.M)
        chosen = match.group(1) if match else "lean"
    return ROOT / chosen


def in_active_root(path: Path, root: Path) -> bool:
    try:
        path.relative_to(root)
    except ValueError:
        return False
    return not (set(path.relative_to(ROOT).parts) & EXCLUDED_PARTS)


def changed_lean_files(root: Path, *, staged_only: bool = False) -> tuple[list[Path], set[Path]]:
    if staged_only:
        tracked = git_output(
            ["diff", "--cached", "--name-only", "--diff-filter=ACMRTUXB", "HEAD", "--", "*.lean"]
        )
        untracked_files: set[Path] = set()
    else:
        tracked = git_output(
            ["diff", "--name-only", "--diff-filter=ACMRTUXB", "HEAD", "--", "*.lean"]
        )
        untracked = git_output(["ls-files", "--others", "--exclude-standard", "--", "*.lean"])
        untracked_files = {ROOT / p for p in untracked}
    tracked_files = {ROOT / p for p in tracked}
    # The Git diff already bounds the candidate set. Walking the complete
    # source tree here is both unnecessary and expensive when Lake caches or
    # generated Lean files are present below the active source root.
    candidates = tracked_files | untracked_files
    return sorted(
        p for p in candidates
        if p.suffix == ".lean"
        and in_active_root(p, root)
        and p.is_file()
    ), untracked_files


def added_lines(
    path: Path, untracked: set[Path], *, staged_only: bool = False
) -> list[tuple[int, str]]:
    if path in untracked:
        return [
            (i, line)
            for i, line in enumerate(path.read_text(encoding="utf-8").splitlines(), 1)
        ]
    diff_args = ["git", "diff"]
    if staged_only:
        diff_args.append("--cached")
    diff = subprocess.run(
        [*diff_args, "--no-color", "--unified=0", "HEAD", "--", str(path.relative_to(ROOT))],
        cwd=ROOT, text=True, capture_output=True, check=True,
    ).stdout.splitlines()
    out: list[tuple[int, str]] = []
    line_no = 0
    for raw in diff:
        if raw.startswith("@@"):
            match = re.search(r"\+(\d+)", raw)
            line_no = int(match.group(1)) if match else 0
            continue
        if raw.startswith("+") and not raw.startswith("+++"):
            out.append((line_no, raw[1:]))
            line_no += 1
    return out


def staged_added_lines(paths: list[Path]) -> dict[Path, list[tuple[int, str]]]:
    """Read staged additions in batches instead of spawning Git once per file."""
    out: dict[Path, list[tuple[int, str]]] = {}
    for start in range(0, len(paths), 256):
        batch = paths[start : start + 256]
        diff = subprocess.run(
            [
                "git", "diff", "--cached", "--no-color", "--unified=0", "HEAD", "--",
                *(str(path.relative_to(ROOT)) for path in batch),
            ],
            cwd=ROOT, text=True, capture_output=True, check=True,
        ).stdout.splitlines()
        current: Path | None = None
        line_no = 0
        for raw in diff:
            if raw.startswith("+++ "):
                header_path = raw[4:]
                if header_path == "/dev/null":
                    current = None
                    continue
                if header_path.startswith('"'):
                    header_path = ast.literal_eval(header_path)
                if header_path.startswith("b/"):
                    header_path = header_path[2:]
                current = ROOT / header_path
                out.setdefault(current, [])
            elif raw.startswith("@@"):
                match = re.search(r"\+(\d+)", raw)
                line_no = int(match.group(1)) if match else 0
            elif raw.startswith("+") and not raw.startswith("+++"):
                if current is not None:
                    out.setdefault(current, []).append((line_no, raw[1:]))
                line_no += 1
        # A staged file with an empty diff is still represented by an empty list.
        for path in batch:
            out.setdefault(path, [])
    return out


def strip_line_comment(line: str) -> str:
    if line.lstrip().startswith("--"):
        return ""
    quote: str | None = None
    for i, ch in enumerate(line):
        if quote:
            if ch == quote:
                quote = None
        elif ch in ('"', "'"):
            quote = ch
        elif ch == "-" and i + 1 < len(line) and line[i + 1] == "-":
            return line[:i]
    return line


def audit(root: Path, *, staged_only: bool = False) -> list[str]:
    files, untracked = changed_lean_files(root, staged_only=staged_only)
    findings: list[str] = []
    staged_lines = staged_added_lines(files) if staged_only else {}
    for path in files:
        if not in_active_root(path, root):
            continue
        lines = staged_lines[path] if staged_only else added_lines(path, untracked)
        for line_no, raw in lines:
            line = strip_line_comment(raw)
            if not line.strip():
                continue
            where = f"{path.relative_to(ROOT)}:{line_no}"
            if LINTER_OFF_RE.match(line):
                findings.append(f"{where}: [LINTER_ESCAPE_HATCH] linter suppression")
            if AUTOIMPLICIT_ON_RE.match(line):
                findings.append(f"{where}: [LINTER_ESCAPE_HATCH] autoImplicit enabled")
            if PAPERPROOF_RE.match(line):
                findings.append(f"{where}: [LINTER_ESCAPE_HATCH] import Paperproof")
            if CLEAR_RE.search(line):
                findings.append(f"{where}: [DISCARDED_HYPOTHESES] clear in tactic block")
    return findings


def main() -> int:
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("--staged", action="store_true", help="inspect only added lines in the Git index")
    ns = ap.parse_args()
    findings = audit(active_root(), staged_only=ns.staged)
    if findings:
        print("\n".join(findings), file=sys.stderr)
        print(f"nonvacuity diff gate: {len(findings)} blocked added-line finding(s)", file=sys.stderr)
        return 1
    print("nonvacuity diff gate: passed (no added-line violations)")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
