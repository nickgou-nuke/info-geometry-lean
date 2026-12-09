#!/usr/bin/env python3
"""Offline inventory and pinned checkout planning for the Lean physics federation.

This is navigation/build-input evidence, never a proof or binary-cache certificate.
Only ``bootstrap --execute`` contacts Git remotes. No command invokes Lean/Lake,
changes a dependency pin, starts a worker, or publishes a branch.
"""
from __future__ import annotations

import argparse
import hashlib
import itertools
import json
import os
from pathlib import Path
import re
import subprocess
import sys
from typing import Any
from urllib.parse import urlsplit

ROOT = Path(__file__).resolve().parents[2]
if str(ROOT) not in sys.path:
    sys.path.insert(0, str(ROOT))

from tools.infra.pantograph_environment import canonical_json, sha256_bytes
from tools.infra.opengauss_screener import _strip_lean_comments_and_strings

DEFAULT_CATALOG = ROOT / "integrations/lean_federation/catalog.json"
SHA = re.compile(r"[0-9a-f]{40}\Z")
ID = re.compile(r"[a-z][a-z0-9-]*\Z")
MODULE = re.compile(r"[A-Za-z_][\w']*(?:\.[A-Za-z_][\w']*)*\Z")
GITHUB = re.compile(r"https://github\.com/[A-Za-z0-9_.-]+/[A-Za-z0-9_.-]+\Z")
IDENTITY_FILES = ("lean-toolchain", "lakefile.lean", "lakefile.toml", "lake-manifest.json")


def digest(value: Any) -> str:
    return sha256_bytes(canonical_json(value).encode())


def git(root: Path, *args: str) -> str:
    # Metadata reads must not turn a sparse checkout into a network request.
    env = dict(os.environ, GIT_NO_LAZY_FETCH="1", GIT_OPTIONAL_LOCKS="0")
    result = subprocess.run(["git", "-C", str(root), *args], env=env,
                            capture_output=True, text=True, timeout=60)
    if result.returncode:
        raise ValueError(f"Git read failed: {args[0]} (exit {result.returncode})")
    return result.stdout


def package_name(value: str) -> str:
    return value.removeprefix("«").removesuffix("»")


def public_url(value: str) -> str:
    """Normalize common GitHub spellings without returning embedded credentials."""
    if value.startswith("git@github.com:"):
        value = "https://github.com/" + value[len("git@github.com:"):]
    parsed = urlsplit(value)
    if parsed.hostname == "github.com":
        return ("https://github.com" + parsed.path).rstrip("/").removesuffix(".git")
    return "unresolved_non_github_remote"


def package_identity(row: dict[str, Any]) -> dict[str, Any]:
    name = row.get("name")
    if not isinstance(name, str) or not name:
        raise ValueError("Every dependency must have a nonempty name")
    base = {"name": package_name(name), "type": row.get("type", "git")}
    if base["type"] == "git":
        base.update(url=public_url(str(row.get("url", ""))), rev=row.get("rev"),
                    subDir=row.get("subDir") or "")
    elif base["type"] == "path":
        base.update(dir=row.get("dir"), resolution="unresolved_path_dependency")
    else:
        base["resolution"] = "unknown_dependency_type"
    return base


def dependency_map(rows: list[dict[str, Any]]) -> dict[str, dict[str, Any]]:
    result = {}
    for row in rows:
        identity = package_identity(row)
        if identity["name"] in result:
            raise ValueError(f"Duplicate dependency name: {identity['name']}")
        result[identity["name"]] = identity
    return result


def load_catalog(path: Path = DEFAULT_CATALOG) -> dict[str, Any]:
    data = json.loads(path.read_text(encoding="utf-8"))
    if data.get("schema") != "info_geometry.lean_federation_catalog.v1":
        raise ValueError("Unsupported federation catalog schema")
    ids = set()
    for row in data["repositories"]:
        if not ID.fullmatch(row["id"]) or row["id"] in ids:
            raise ValueError("Invalid or duplicate repository id")
        ids.add(row["id"])
        if not GITHUB.fullmatch(row["url"]) or not SHA.fullmatch(row["commit"]):
            raise ValueError(f"Repository {row['id']} needs a public GitHub URL and immutable commit")
        if not isinstance(row["root_package"], str) or not row["root_package"]:
            raise ValueError("Missing root package identity")
        if not isinstance(row["toolchain"], str) or not row["toolchain"].startswith("leanprover/lean4:"):
            raise ValueError("Missing Lean toolchain")
        for dep in dependency_map(row["dependencies"]).values():
            if dep["type"] == "git" and (not isinstance(dep["rev"], str) or
                    not SHA.fullmatch(dep["rev"]) or not GITHUB.fullmatch(dep["url"])):
                raise ValueError(f"Unpinned Git dependency in {row['id']}")
    for members in data["profiles"].values():
        if not isinstance(members, list) or not members or len(members) != len(set(members)):
            raise ValueError("Profiles need a nonempty unique list of repository ids")
        if any(member not in ids for member in members):
            raise ValueError("Profile references an unknown repository")
    return data


def snapshot(repo: Path) -> dict[str, Any]:
    """Hash current config bytes and dirty sources without executing project code."""
    root = Path(git(repo, "rev-parse", "--show-toplevel").strip()).resolve()
    head = git(root, "rev-parse", "HEAD").strip()
    contents = {}
    for name in IDENTITY_FILES:
        path = root / name
        if path.is_file():
            contents[name] = path.read_bytes()
    if "lean-toolchain" not in contents or "lake-manifest.json" not in contents:
        raise ValueError("Materialize lean-toolchain and lake-manifest.json before inventory")
    active = "lakefile.lean" if "lakefile.lean" in contents else "lakefile.toml"
    if active not in contents:
        raise ValueError("No materialized Lake configuration")
    manifest = json.loads(contents["lake-manifest.json"])
    dependencies = list(dependency_map(manifest.get("packages", [])).values())
    for dep in dependencies:
        if dep["type"] == "path":
            directory = dep.get("dir")
            dep["present"] = isinstance(directory, str) and (root / directory).is_dir()
    changed = set(filter(None, git(root, "diff", "--name-only", "-z", "HEAD", "--").split("\0")))
    changed.update(filter(None, git(root, "ls-files", "--others", "--exclude-standard", "-z").split("\0")))
    dirty_files = []
    for relative in sorted(changed):
        path = root / relative
        if path.is_symlink():
            identity = {"symlink": os.readlink(path)}
        elif path.is_file():
            # Stream hashes: never copy or print source contents or credentials.
            with path.open("rb") as handle:
                identity = {"sha256": hashlib.file_digest(handle, "sha256").hexdigest()}
        else:
            identity = {"missing_or_non_file": True}
        dirty_files.append({"path": relative, **identity})
    try:
        remote = public_url(git(root, "remote", "get-url", "origin").strip())
    except ValueError:
        remote = "unresolved_remote"
    problems = []
    if (root / ".git").is_file():
        problems.append("linked_worktree_rejected_by_repository_build_policy")
    for name in (".lake", ".lake/packages"):
        if (root / name).is_symlink():
            problems.append(f"symlinked_{name}_rejected_by_repository_build_policy")
    if any(dep["type"] != "git" for dep in dependencies):
        problems.append("path_dependencies_need_separate_source_identity")
    payload = {
        "schema": "info_geometry.lean_federation_inventory.v1",
        "commit": head, "url": remote,
        "root_package": package_name(manifest.get("name", root.name)),
        "toolchain": contents["lean-toolchain"].decode().strip(),
        "active_lakefile": active, "dependencies": dependencies,
        "input_sha256": {name: sha256_bytes(data) for name, data in contents.items()},
        "dirty_source_count": len(dirty_files), "dirty_source_sha256": digest(dirty_files),
        "build_policy_findings": problems,
    }
    payload["inventory_fingerprint"] = digest(payload)
    return {**payload, "root": str(root), "evidence": "inventory_only",
            "lean_executed": False, "build_verified": False,
            "binary_cache_compatibility": "not_checked"}


def compare(left: dict[str, Any], right: dict[str, Any]) -> dict[str, Any]:
    """Necessary pin checks, including a root package appearing in the other graph."""
    def graph(row: dict[str, Any]) -> dict[str, dict[str, Any]]:
        deps = dependency_map(row["dependencies"])
        root_name = package_name(row["root_package"])
        if root_name in deps:
            raise ValueError("Root package cannot also be its own dependency")
        deps[root_name] = package_identity({"name": root_name, "type": "git",
                                           "url": row["url"], "rev": row["commit"]})
        return deps
    lg, rg = graph(left), graph(right)
    conflicts = []
    if left["toolchain"] != right["toolchain"]:
        conflicts.append({"kind": "toolchain", "left": left["toolchain"], "right": right["toolchain"]})
    unknown = sorted({name for name, dep in list(lg.items()) + list(rg.items())
                      if dep["type"] != "git" or not isinstance(dep.get("rev"), str)
                      or not SHA.fullmatch(dep["rev"]) or not GITHUB.fullmatch(dep.get("url", ""))})
    dirty_inputs = [package_name(row["root_package"]) for row in (left, right)
                    if row.get("dirty_source_count", 0)]
    for name in sorted(lg.keys() & rg.keys()):
        if name not in unknown and lg[name] != rg[name]:
            conflicts.append({"kind": "package_identity", "package": name,
                              "left": lg[name], "right": rg[name]})
    return {"status": "conflict" if conflicts else "unresolved" if unknown or dirty_inputs else "candidate",
            "conflicts": conflicts, "unresolved_packages": unknown,
            "dirty_root_packages": dirty_inputs,
            "shared_packages": sorted(lg.keys() & rg.keys()),
            "build_verified": False, "binary_cache_compatibility": "not_checked",
            "meaning": "Matching pins are necessary, not a joint build or theorem certificate."}


def select_profile(catalog: dict[str, Any], profile: str) -> list[dict[str, Any]]:
    if profile not in catalog["profiles"]:
        raise ValueError(f"Unknown profile: {profile}")
    rows = {row["id"]: row for row in catalog["repositories"]}
    return [rows[key] for key in catalog["profiles"][profile]]


def profile_report(catalog: dict[str, Any], profile: str) -> dict[str, Any]:
    rows = select_profile(catalog, profile)
    comparisons = [{"left": left["id"], "right": right["id"], **compare(left, right)}
                   for left, right in itertools.combinations(rows, 2)]
    unresolved = [row["id"] for row in rows if any(d["type"] != "git" for d in row["dependencies"])]
    status = "conflict" if any(c["status"] == "conflict" for c in comparisons) else (
        "unresolved" if unresolved or any(c["status"] == "unresolved" for c in comparisons) else "candidate")
    return {"profile": profile, "status": status, "repositories": [r["id"] for r in rows],
            "comparisons": comparisons, "unresolved_repositories": unresolved,
            "build_verified": False, "observed_on": catalog["observed_on"]}


def plan(catalog: dict[str, Any], profile: str, workspace: Path) -> dict[str, Any]:
    root = workspace.expanduser().absolute()
    checkouts = []
    for row in select_profile(catalog, profile):
        target = root / row["id"]
        checkouts.append({"id": row["id"], "path": str(target), "commit": row["commit"],
                          "exists": target.exists() or target.is_symlink(), "commands": [
            ["git", "clone", "--filter=blob:none", "--no-checkout", row["url"], str(target)],
            ["git", "-C", str(target), "fetch", "origin", row["commit"]],
            ["git", "-C", str(target), "checkout", "--detach", row["commit"]],
        ]})
    return {"schema": "info_geometry.lean_federation_plan.v1", "profile": profile,
            "catalog_sha256": digest(catalog), "checkouts": checkouts,
            "compatibility": profile_report(catalog, profile), "executes_builds": False,
            "workspace": {"folders": [{"name": r["id"], "path": r["path"]} for r in checkouts],
                          "extensions": {"recommendations": ["leanprover.lean4"]}}}


def bootstrap(checkout_plan: dict[str, Any]) -> dict[str, Any]:
    """Create new independent clones only. Leave partial clones visible on failure."""
    for row in checkout_plan["checkouts"]:
        path = Path(row["path"])
        if path.exists() or path.is_symlink():
            raise ValueError(f"Refusing to overwrite existing checkout: {path}")
    completed = []
    for row in checkout_plan["checkouts"]:
        Path(row["path"]).parent.mkdir(parents=True, exist_ok=True)
        for command in row["commands"]:
            result = subprocess.run(command, stdout=sys.stderr, stderr=sys.stderr, check=False)
            if result.returncode:
                return {"status": "partial_failure", "completed": completed,
                        "failed_checkout": row["id"], "exit_code": result.returncode,
                        "cleanup_performed": False, "build_verified": False}
        actual = git(Path(row["path"]), "rev-parse", "HEAD").strip()
        if actual != row["commit"]:
            raise ValueError(f"Checkout pin differs for {row['id']}")
        completed.append(row["id"])
    return {"status": "checkouts_created", "completed": completed, "build_verified": False}


def module_report(repo: Path, module: str, *, limit: int = 200) -> dict[str, Any]:
    """Bounded lexical import inventory of committed lean/ sources, not Lean --deps."""
    if not MODULE.fullmatch(module) or not 1 <= limit <= 2000:
        raise ValueError("Invalid module name or closure limit (1..2000)")
    revision = git(repo, "rev-parse", "HEAD").strip()
    paths = set(git(repo, "ls-tree", "-r", "--name-only", revision, "--", "lean/").splitlines())
    available = {p[5:-5].replace("/", "."): p for p in paths if p.endswith(".lean")}
    if module not in available:
        raise ValueError(f"No committed lean/ owner for {module}")
    records, pending, external = {}, [module], set()
    while pending and len(records) < limit:
        name = pending.pop()
        if name in records:
            continue
        source = git(repo, "show", f"{revision}:{available[name]}")
        clean = _strip_lean_comments_and_strings(source)
        imports = []
        for match in re.finditer(r"(?m)^\s*(?:(?:public|private|meta)\s+)*import\s+([^\n]+)", clean):
            imports.extend(token for token in match[1].split() if MODULE.fullmatch(token))
        imports = sorted(set(imports))
        records[name] = {"path": available[name], "lines": len(source.splitlines()),
                         "sha256": sha256_bytes(source.encode()), "imports": imports,
                         "new_tauceti_file_limit_exceeded": len(source.splitlines()) > 1000,
                         "lexical_flags": sorted(set(re.findall(r"\b(?:sorry|admit|axiom|native_decide)\b", clean)))}
        pending.extend(dep for dep in imports if dep in available and dep not in records)
        external.update(dep for dep in imports if dep not in available)
    order, cycles, active, done = [], [], set(), set()
    stack = [(module, False)]
    while stack:
        name, exiting = stack.pop()
        if name not in records or name in done:
            continue
        if exiting:
            active.remove(name)
            done.add(name)
            order.append(name)
        elif name in active:
            cycles.append(name)
        else:
            active.add(name)
            stack.append((name, True))
            stack.extend((dep, False) for dep in reversed(records[name]["imports"]))
    return {"schema": "info_geometry.lean_federation_module_inventory.v1",
            "commit": revision, "module": module, "evidence": "committed_lexical_inventory",
            "recognized_lexical_closure_complete": not any(n not in records for n in pending),
            "parser_exclusions": ["quoted module identifiers", "general multiline import syntax"],
            "dependency_first": order, "cycle_nodes": sorted(set(cycles)),
            "modules": records, "external_imports": sorted(external),
            "semantic_review": "not_performed_by_this_command", "build_verified": False}


def main(argv: list[str] | None = None) -> int:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--catalog", type=Path, default=DEFAULT_CATALOG)
    sub = parser.add_subparsers(dest="command", required=True)
    inv = sub.add_parser("snapshot")
    inv.add_argument("--repo", type=Path, default=ROOT)
    comparison = sub.add_parser("compare")
    comparison.add_argument("left", help="Catalog repository id")
    comparison.add_argument("right", help="Catalog repository id")
    profile = sub.add_parser("profile")
    profile.add_argument("name")
    for name in ("plan", "bootstrap"):
        action = sub.add_parser(name)
        action.add_argument("--profile", default="stable-4.36")
        action.add_argument("--workspace", type=Path, required=True)
        if name == "bootstrap":
            action.add_argument("--execute", action="store_true", help="Create new clones; never build")
    mods = sub.add_parser("module")
    mods.add_argument("name")
    mods.add_argument("--repo", type=Path, default=ROOT)
    mods.add_argument("--limit", type=int, default=200)
    trace = sub.add_parser("trace")
    trace.add_argument("directory", type=Path)
    trace.add_argument("--repo", type=Path)
    args = parser.parse_args(argv)
    try:
        if args.command == "snapshot":
            result = snapshot(args.repo)
        elif args.command == "module":
            result = module_report(args.repo, args.name, limit=args.limit)
        elif args.command == "trace":
            from tools.infra.lean_trace_admission import audit_trace
            result = audit_trace(args.directory, args.repo)
        else:
            catalog = load_catalog(args.catalog)
            if args.command == "compare":
                rows = {row["id"]: row for row in catalog["repositories"]}
                result = compare(rows[args.left], rows[args.right])
            elif args.command == "profile":
                result = profile_report(catalog, args.name)
            else:
                result = plan(catalog, args.profile, args.workspace)
                if args.command == "bootstrap" and args.execute:
                    result = bootstrap(result)
        print(json.dumps(result, indent=2, ensure_ascii=False))
        if result.get("status") == "quarantined_unbound":
            return 3
        return 2 if result.get("status") in ("conflict", "partial_failure", "rejected") else 0
    except (ValueError, KeyError, TypeError, OSError, subprocess.TimeoutExpired) as exc:
        print(json.dumps({"status": "error", "error": str(exc)}), file=sys.stderr)
        return 2


if __name__ == "__main__":
    raise SystemExit(main())
