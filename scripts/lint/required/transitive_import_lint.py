#!/usr/bin/env python3
"""Check the reachable Lean import closure for missing source modules."""
from __future__ import annotations

import argparse
import os
import re
import subprocess
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parents[3]
IMPORT = re.compile(r"^\s*(?:(?:public|meta)\s+)*import\s+(.+?)\s*$")
MODULE = re.compile(r"^(?:[^\W\d]|_)(?:\w|')*(?:\.(?:[^\W\d]|_)(?:\w|')*)*$")


def _strip_guillemets(name: str) -> str:
    return re.sub(r"«([^»\s]+)»", r"\1", name)


def source_for(module: str, source_roots: tuple[Path, ...]) -> Path | None:
    rel = Path(*module.split("."))
    candidates = [root / rel.with_suffix(".lean") for root in source_roots]
    candidates.extend(root / rel / "Basic.lean" for root in source_roots)
    return next((p for p in candidates if p.is_file()), None)


def strip_lean_comments(text: str) -> str:
    """Mask nested Lean comments and line comments without changing newlines."""
    out: list[str] = []
    depth = 0
    in_string = False
    i = 0
    while i < len(text):
        ch = text[i]
        nxt = text[i + 1] if i + 1 < len(text) else ""
        if depth:
            if ch == "/" and nxt == "-":
                depth += 1
                out.extend("  ")
                i += 2
            elif ch == "-" and nxt == "/":
                depth -= 1
                out.extend("  ")
                i += 2
            else:
                out.append("\n" if ch == "\n" else " ")
                i += 1
            continue
        if in_string:
            out.append("\n" if ch == "\n" else " ")
            if ch == "\\" and i + 1 < len(text):
                out.append("\n" if text[i + 1] == "\n" else " ")
                i += 2
            else:
                in_string = ch != '"'
                i += 1
            continue
        if ch == "-" and nxt == "-":
            end = text.find("\n", i)
            if end < 0:
                out.extend(" " for _ in text[i:])
                break
            out.extend(" " for _ in text[i:end])
            out.append("\n")
            i = end + 1
        elif ch == "/" and nxt == "-":
            depth = 1
            out.extend("  ")
            i += 2
        else:
            if ch == '"':
                in_string = True
            out.append(ch)
            i += 1
    return "".join(out)


def imported_modules(line: str) -> list[str]:
    match = IMPORT.match(line)
    if not match:
        return []
    names = [_strip_guillemets(name) for name in match.group(1).split()]
    # `import all M.N` is Lean's all-imports modifier, not a module named `all`.
    if names and names[0] == "all":
        names = names[1:]
    if not names or any(not MODULE.fullmatch(name) for name in names):
        raise ValueError(f"malformed import declaration: {line.strip()}")
    return names


def source_roots_for(path: Path, fallback: tuple[Path, ...]) -> tuple[Path, ...]:
    """Resolve repo imports in the source lane that owns the importing file.

    `lean/` and `src/` are independently built source lanes with duplicate
    module names. Falling back to the other lane would let a missing import in
    one lane be silently satisfied by an unrelated/stale copy in the other.
    """
    resolved = path.resolve()
    for lane in (ROOT / "src", ROOT / "lean"):
        if resolved.is_relative_to(lane):
            return (lane,)
    return fallback


def main() -> int:
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("files", nargs="*")
    ap.add_argument("--all", action="store_true")
    ap.add_argument("--source-root", choices=("src", "lean"),
                    default=os.environ.get("LEAN_SOURCE_ROOT") or ("src" if (ROOT / "src").is_dir() else "lean"),
                    help="Active repository Lean source root used to resolve local imports")
    ns = ap.parse_args()
    if ns.files:
        seeds = [Path(p) if Path(p).is_absolute() else ROOT / p for p in ns.files]
    elif ns.all:
        seeds = [*(ROOT / "src").rglob("*.lean")] if (ROOT / "src").is_dir() else []
        if (ROOT / "lean").is_dir():
            seeds.extend((ROOT / "lean").rglob("*.lean"))
    else:
        diff = subprocess.run(["git", "diff", "--name-only", "--diff-filter=ACMRTUXB", "HEAD", "--", "src", "lean"], cwd=ROOT, text=True, capture_output=True, check=True)
        seeds = [ROOT / p for p in diff.stdout.splitlines() if p.endswith(".lean")]
    if not seeds:
        print("no Lean source files selected; transitive import coverage is empty", file=sys.stderr)
        return 1
    missing_seeds = [path for path in seeds if not path.is_file()]
    if missing_seeds:
        print("missing import-lint seed(s): " + ", ".join(str(path) for path in missing_seeds), file=sys.stderr)
        return 1
    pending = list(seeds)
    visited: set[Path] = set()
    errors: list[str] = []
    source_roots = (ROOT / ns.source_root,)
    toolchain_roots = ("Init", "Lean", "Lake", "Std")
    repo_source_roots = tuple(root for root in (ROOT / "src", ROOT / "lean") if root.is_dir())
    known_module_roots = {
        child.stem if child.is_file() else child.name
        for root in repo_source_roots
        if root.is_dir()
        for child in root.iterdir()
        if child.is_dir() or child.suffix == ".lean"
    }
    while pending:
        path = pending.pop()
        path = path.resolve()
        if path in visited:
            continue
        visited.add(path)
        try:
            lines = strip_lean_comments(path.read_text(encoding="utf-8")).splitlines()
        except (OSError, UnicodeError) as exc:
            try:
                display_path = path.relative_to(ROOT)
            except ValueError:
                display_path = path
            errors.append(f"{display_path}: cannot read: {exc}")
            continue
        for line_no, line in enumerate(lines, 1):
            try:
                modules = imported_modules(line)
            except ValueError as exc:
                errors.append(f"{path}:{line_no}: {exc}")
                continue
            for module in modules:
                active_roots = source_roots_for(path, source_roots)
                imported = source_for(module, active_roots)
                if imported is None:
                    top_level = module.split(".", 1)[0]
                    if top_level in toolchain_roots or top_level not in known_module_roots:
                        continue
                    try:
                        display_path = path.relative_to(ROOT)
                    except ValueError:
                        display_path = path
                    errors.append(
                        f"{display_path}:{line_no}: unresolved transitive import `{module}` "
                        f"under active source roots `{', '.join(root.name for root in active_roots)}` "
                        "within the active repository source roots"
                    )
                else:
                    pending.append(imported)
    if errors:
        print("\n".join(errors), file=sys.stderr)
        return 1
    print(f"transitive import closure: passed ({len(visited)} source modules visited)")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
