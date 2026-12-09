#!/usr/bin/env python3
"""Revision-aware, offline preflight and contribution packets for Lean projects.

This program reads Git objects. It never runs Lean, changes a repository, updates
dependencies, accesses a database service, or publishes a contribution. Source
import edges are lexical evidence, not elaborated declaration dependencies.
Python 3.11+; standard library only.
"""
from __future__ import annotations

import argparse
import hashlib
import json
import re
import shutil
import subprocess
import sys
from collections import deque
from pathlib import Path, PurePosixPath
from typing import Any

SCHEMA = "math_physics.workbench.v1"
BASE = Path(__file__).resolve().parent
FOUNDATIONAL_AXIOMS = ["propext", "Classical.choice", "Quot.sound"]
ADAPTERS = {
    "owner_build": "tools/infra/run_locked_lake_build.py",
    "file_build": "tools/infra/run_locked_lean.py",
    "compiler_session": "tools/frontier/proof_session.py",
    "semantic_snapshot": "tools/frontier/semantic_snapshot.py",
    "infotree_export": "tools/infra/batch_raw_infotree_export.py",
    "infotree_validate": "tools/infra/validate_raw_infotree_export.py",
    "infotree_ingest": "tools/infra/arango_raw_infotree_ingest.py",
    "infotree_descent": "tools/infra/verify_raw_infotree_arango_descent.py",
    "agent_queue": "tools/infra/agent_orchestrator_queue.py",
    "context_preflight": "tools/infra/context_preflight.py",
    "opengauss_adapter": "tools/infra/opengauss_cli.py",
}


class WorkbenchError(Exception):
    pass


def digest(data: bytes) -> str:
    return hashlib.sha256(data).hexdigest()


def canonical(value: Any) -> bytes:
    return json.dumps(value, sort_keys=True, ensure_ascii=False,
                      separators=(",", ":")).encode("utf-8")


def git(repo: Path, *args: str, optional: bool = False) -> bytes | None:
    # No shell; GIT_NO_LAZY_FETCH prevents a partial clone from silently fetching.
    import os
    env = dict(os.environ, GIT_NO_LAZY_FETCH="1", GIT_TERMINAL_PROMPT="0",
               GIT_OPTIONAL_LOCKS="0", GIT_ALLOW_PROTOCOL="")
    p = subprocess.run(["git", "-c", "core.fsmonitor=false", "-C", str(repo), *args], env=env,
                       stdout=subprocess.PIPE, stderr=subprocess.PIPE)
    if p.returncode:
        if optional:
            return None
        raise WorkbenchError("Git read failed; the revision or its objects may not "
                             "be present locally: " + p.stderr.decode(errors="replace").strip())
    return p.stdout


def decode(value: bytes | None) -> str:
    return value.decode("utf-8", errors="replace") if value is not None else ""


class Snapshot:
    def __init__(self, path: str | Path, rev: str = "HEAD"):
        self.repo = Path(path).expanduser().resolve()
        root = git(self.repo, "rev-parse", "--show-toplevel")
        self.repo = Path(decode(root).strip()).resolve()
        self.commit = decode(git(self.repo, "rev-parse", "--verify",
                                 "--end-of-options", rev + "^{commit}")).strip()
        self.head = decode(git(self.repo, "rev-parse", "HEAD")).strip()
        self.entries: dict[str, dict[str, str]] = {}
        raw = git(self.repo, "ls-tree", "-r", "-z", self.commit)
        for item in (raw or b"").split(b"\0"):
            if not item:
                continue
            header, name = item.split(b"\t", 1)
            mode, kind, oid = header.decode().split()
            self.entries[name.decode("utf-8")] = {"mode": mode, "kind": kind, "oid": oid}

    def read(self, path: str, optional: bool = False) -> bytes | None:
        item = self.entries.get(path)
        if item is None:
            if optional:
                return None
            raise WorkbenchError(f"Not a regular tracked file at {self.commit[:12]}: {path}")
        if item["kind"] != "blob" or item["mode"] not in ("100644", "100755"):
            raise WorkbenchError(f"Nonregular tracked metadata/source is unsupported: {path}")
        return git(self.repo, "cat-file", "blob", item["oid"])

    def identity(self) -> dict[str, Any]:
        files = {}
        for path in ("lean-toolchain", "lake-manifest.json", "lakefile.lean", "lakefile.toml"):
            raw = self.read(path, optional=True)
            if raw is not None:
                files[path] = digest(raw)
        manifest_raw = self.read("lake-manifest.json", optional=True)
        manifest = json.loads(manifest_raw) if manifest_raw else {}
        packages = manifest.get("packages", [])
        mathlib = next((p for p in packages if p.get("name") == "mathlib"), {})
        pins = [{k: p[k] for k in ("name", "type", "rev", "inputRev", "dir", "path") if k in p}
                for p in packages]
        data = {"revision": self.commit,
                "lean_toolchain": decode(self.read("lean-toolchain", optional=True)).strip() or None,
                "mathlib_rev": mathlib.get("rev"), "file_sha256": files,
                "package_pins": pins}
        data["snapshot_fingerprint"] = digest(canonical(data))
        data["fingerprint_scope"] = "committed source identity; not a compiler or artifact receipt"
        return data

    def adapters(self) -> dict[str, Any]:
        return {name: {"path": path, "present": path in self.entries,
                       "git_blob": self.entries.get(path, {}).get("oid")}
                for name, path in ADAPTERS.items()}


def clean_comments(text: str, *, header_only: bool = False) -> str:
    """Remove nested Lean comments, preserving newlines and token boundaries.

    We only use the result for the initial module/import header. This is not a
    Lean parser and must not be used to audit proof terms or axiom dependencies.
    """
    out: list[str] = []
    i = depth = 0
    quoted = False
    line_has_code = False
    header_words = {"module", "prelude", "public", "private", "meta", "import"}
    while i < len(text):
        pair = text[i:i + 2]
        ch = text[i]
        if ch == "\n":
            line_has_code = False
        if header_only and not depth and not quoted and not line_has_code and not ch.isspace() and pair not in ("/-", "--"):
            match = re.match(r"[^\s]+", text[i:])
            token = match.group(0) if match else ""
            # A header keyword may touch a following comment delimiter.
            token = re.split(r"/-|--", token, maxsplit=1)[0]
            if token not in header_words:
                break
        if depth:
            if pair == "/-":
                depth += 1
                i += 2
            elif pair == "-/":
                depth -= 1
                i += 2
            else:
                out.append("\n" if ch == "\n" else " ")
                i += 1
        elif quoted:
            out.append(ch)
            i += 1
            if ch == "\\" and i < len(text):
                out.append(text[i])
                i += 1
            elif ch == '"':
                quoted = False
        elif pair == "/-":
            depth = 1
            out.append(" ")
            i += 2
        elif pair == "--":
            while i < len(text) and text[i] != "\n":
                i += 1
        else:
            out.append(ch)
            quoted = ch == '"'
            if not ch.isspace():
                line_has_code = True
            i += 1
    if depth:
        raise WorkbenchError("Unclosed source comment; import header cannot be inspected.")
    return "".join(out)


def imports(text: str) -> list[str]:
    result: list[str] = []
    for line in clean_comments(text, header_only=True).splitlines():
        line = line.strip()
        if not line or line in ("module", "prelude"):
            continue
        match = re.fullmatch(r"(?:(?:public|private|meta)\s+)*import\s+(.+)", line)
        if not match:
            break
        # Native module names in the audited pilot are ordinary dotted names.
        # Reject unsupported quoted identifiers rather than inventing edges.
        names = match.group(1).split()
        if any(not re.fullmatch(r"[^\W\d][\w'.]*(?:\.[^\W\d][\w'.]*)*", n,
                               re.UNICODE) for n in names):
            raise WorkbenchError("Unsupported import syntax; use Lean's native graph exporter.")
        result.extend(names)
    return list(dict.fromkeys(result))


def source_root(value: str) -> str:
    p = PurePosixPath(value)
    if p.is_absolute() or ".." in p.parts or ":" in value:
        raise WorkbenchError("Source root must be a relative directory inside the repository.")
    return "" if str(p) == "." else str(p).rstrip("/")


def module_index(snap: Snapshot, root: str) -> dict[str, str]:
    root = source_root(root)
    prefix = root + "/" if root else ""
    result: dict[str, str] = {}
    for path, e in snap.entries.items():
        if e["kind"] != "blob" or e["mode"] not in ("100644", "100755") or not path.startswith(prefix) or not path.endswith(".lean"):
            continue
        name = path[len(prefix):-5].replace("/", ".")
        if name in result:
            raise WorkbenchError(f"Ambiguous module name {name!r}: {result[name]} and {path}")
        result[name] = path
    return result


def inventory(snap: Snapshot, roots: list[str]) -> dict[str, Any]:
    scopes = {r: module_index(snap, r) for r in roots}
    counts = {r: len(index) for r, index in scopes.items()}
    pairs = []
    for n, left in enumerate(roots):
        for right in roots[n + 1:]:
            li, ri = scopes[left], scopes[right]
            common = sorted(li.keys() & ri.keys())
            different = [m for m in common if snap.entries[li[m]]["oid"] != snap.entries[ri[m]]["oid"]]
            pairs.append({"roots": [left, right], "matching_module_paths": len(common),
                          "same_blob": len(common) - len(different), "different_blob": len(different),
                          "left_only": len(li.keys() - ri.keys()), "right_only": len(ri.keys() - li.keys()),
                          "different_examples": different[:25]})
    return {"schema": SCHEMA, "kind": "inventory", "identity": snap.identity(),
            "tracked_lean_paths": sum(p.endswith(".lean") and e["kind"] == "blob"
                                      for p, e in snap.entries.items()),
            "nonregular_lean_paths": [p for p, e in snap.entries.items()
                                      if p.endswith(".lean") and e["mode"] not in ("100644", "100755")],
            "source_roots": counts, "root_comparisons": pairs,
            "adapters": snap.adapters(), "compiled": False,
            "scope": "Git source inventory, including files absent from sparse checkout"}


def packet(snap: Snapshot, module: str, root: str, max_modules: int) -> dict[str, Any]:
    index = module_index(snap, root)
    if module not in index:
        raise WorkbenchError(f"Module {module!r} is absent from the explicit source root {root!r}.")
    seen: set[str] = set()
    todo = deque([module])
    nodes, edges = [], []
    boundary: set[str] = set()
    while todo:
        current = todo.popleft()
        if current in seen:
            continue
        if len(seen) >= max_modules:
            raise WorkbenchError(f"Closure exceeds --max-modules {max_modules}; no partial packet emitted.")
        seen.add(current)
        path = index[current]
        raw = snap.read(path)
        assert raw is not None
        uses = imports(raw.decode("utf-8"))
        nodes.append({"module": current, "path": path, "git_blob": snap.entries[path]["oid"],
                      "source_sha256": digest(raw), "bytes": len(raw), "imports": uses})
        for dep in uses:
            internal = dep in index
            edges.append({"from": current, "to": dep, "kind": "imports",
                          "authority": "source_header", "inside_selected_root": internal})
            if internal:
                todo.append(dep)
            else:
                boundary.add(dep)
    data = {"schema": SCHEMA, "kind": "contribution_packet", "identity": snap.identity(),
            "source_root": root, "target_module": module,
            "modules": sorted(nodes, key=lambda x: x["module"]),
            "edges": sorted(edges, key=lambda x: (x["from"], x["to"])),
            "boundary_imports": sorted(boundary),
            "boundary_note": "Unresolved outside the selected root, possibly dependency packages or another project root.",
            "evidence": {"state": "source_inspected", "compiler_checked": False,
                         "axioms_checked": False, "semantic_reviewed": False,
                         "allowed_foundational_axioms": FOUNDATIONAL_AXIOMS},
            "adapters": snap.adapters()}
    data["packet_sha256"] = digest(canonical(data))
    return data


def check_pins(snap: Snapshot, catalog: dict[str, Any]) -> dict[str, Any]:
    actual, expected = snap.identity(), catalog["baseline"]
    checks = [{"field": k, "actual": actual.get(k), "expected": expected[k],
               "match": actual.get(k) == expected[k]}
              for k in ("lean_toolchain", "mathlib_rev")]
    return {"schema": SCHEMA, "kind": "pin_check", "revision": snap.commit,
            "checks": checks, "compatible_baseline_pins": all(x["match"] for x in checks),
            "combined_imports_compiled": False,
            "scope": "Lean/mathlib pin equality only; package coexistence and source migration require compilation"}


def doctor(snap: Snapshot) -> dict[str, Any]:
    # Do not include filenames from unrelated dirty work; just record state/count.
    raw_status = git(snap.repo, "status", "--porcelain=v1", "-z", "--untracked-files=no") or b""
    statuses = [x for x in raw_status.split(b"\0") if x]
    common = decode(git(snap.repo, "rev-parse", "--git-common-dir")).strip()
    gitdir = decode(git(snap.repo, "rev-parse", "--git-dir")).strip()
    return {"schema": SCHEMA, "kind": "doctor", "repository_path": str(snap.repo),
            "identity": snap.identity(), "checkout_head": snap.head,
            "selected_revision_is_checkout_head": snap.commit == snap.head,
            "dirty_tracked_state": bool(statuses),
            "linked_worktree": common != gitdir,
            "symlinked_lake_roots": [p for p in (".lake", ".lake/packages")
                                     if (snap.repo / p).is_symlink()],
            "executables": {t: shutil.which(t) for t in ("git", "python3", "elan", "lake", "lean",
                                                        "uv", "gh", "tauceti", "tauceti-review", "gauss", "agy")},
            "adapters": snap.adapters(), "lean_executed": False,
            "note": "Reads committed objects; uncommitted edits are not part of this snapshot. No service endpoints probed."}


def verify_plan(snap: Snapshot, module: str, root: str) -> dict[str, Any]:
    idx = module_index(snap, root)
    if module not in idx:
        raise WorkbenchError("Target module is absent from the selected root.")
    wrapper = ADAPTERS["owner_build"]
    present = wrapper in snap.entries
    argv = ["python3", wrapper, "--wait-for-build-lock"]
    if root == "src":
        argv.extend(["--source-lane", module])
    elif root == "lean":
        argv.append(module)
    else:
        argv = []
    return {"schema": SCHEMA, "kind": "verification_plan", "revision": snap.commit,
            "target_module": module, "path": idx[module],
            "owner_build_argv": argv if present else [], "executed": False,
            "preconditions": ["Use an independent checkout of the recorded revision.",
                              "Inspect that checkout's AGENTS.md and RUNBOOK.md.",
                              "Install its matching Lean and pinned dependencies by its own cache policy.",
                              "Let the repository wrapper acquire its shared lock; do not acquire it again outside.",
                              "A parent compiler session may hold the same lock; close it before a batch build."],
            "additional_evidence_required": ["compiled declaration axiom dependencies",
                                             "source-to-statement semantic review",
                                             "target project's lint/module/review checks"],
            "scope": "Command proposal based on audited InfoGeometry wrapper, not verification evidence"}


def emit(value: Any, path: str | None) -> None:
    text = json.dumps(value, indent=2, ensure_ascii=False, sort_keys=True) + "\n"
    if path:
        out = Path(path).expanduser()
        out.parent.mkdir(parents=True, exist_ok=True)
        # Refuse to overwrite any existing evidence or user file.
        with out.open("x", encoding="utf-8") as handle:
            handle.write(text)
        print(json.dumps({"written": str(out.resolve()), "sha256": digest(text.encode())}))
    else:
        print(text, end="")


def main(argv: list[str] | None = None) -> int:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--catalog", default=str(BASE / "catalog.json"))
    sub = parser.add_subparsers(dest="command", required=True)
    sub.add_parser("catalog", help="Show the source-verified compatibility catalog")
    for command in ("doctor", "inventory", "check-pins", "packet", "verify-plan"):
        p = sub.add_parser(command)
        p.add_argument("--repo", required=True)
        p.add_argument("--rev", default="HEAD", help="Committed revision; dirty edits are excluded")
        p.add_argument("--out", help="Create a new JSON file; existing files are never overwritten")
        if command == "inventory":
            p.add_argument("--root", action="append", dest="roots",
                           help="Source root; repeat for root comparison (default lean and src)")
        if command in ("packet", "verify-plan"):
            p.add_argument("--root", required=True)
            p.add_argument("--module", required=True)
        if command == "packet":
            p.add_argument("--max-modules", type=int, default=250)
    args = parser.parse_args(argv)
    try:
        if args.command == "catalog":
            emit(json.loads(Path(args.catalog).read_text()), None)
            return 0
        snap = Snapshot(args.repo, args.rev)
        if args.command == "doctor":
            result = doctor(snap)
        elif args.command == "inventory":
            roots = list(dict.fromkeys(source_root(r) for r in (args.roots or ["lean", "src"])))
            result = inventory(snap, roots)
        elif args.command == "packet":
            if args.max_modules < 1:
                raise WorkbenchError("--max-modules must be positive.")
            result = packet(snap, args.module, source_root(args.root), args.max_modules)
        elif args.command == "verify-plan":
            result = verify_plan(snap, args.module, source_root(args.root))
        else:
            result = check_pins(snap, json.loads(Path(args.catalog).read_text()))
        emit(result, args.out)
        return 2 if args.command == "check-pins" and not result["compatible_baseline_pins"] else 0
    except (WorkbenchError, OSError, ValueError, UnicodeError) as exc:
        print(json.dumps({"error": str(exc), "proof_verified": False}), file=sys.stderr)
        return 1


if __name__ == "__main__":
    raise SystemExit(main())
