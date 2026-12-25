#!/usr/bin/env python3
"""Build selected Git revisions and capture compiler-derived declaration DNA.

Each revision is fetched into its own standalone shallow clone (never a linked
worktree), built sequentially under the repository-wide Lake lock, and indexed
only after that build succeeds. Workspaces and logs are retained so build
caches are never deleted. Failed revisions appear in the run report but never
in the DNA packet.

This records producer-attested build evidence. A SHA-256 receipt binds inputs
and output bytes, but is not a cryptographic signature or proof of theorem
equivalence.
"""
from __future__ import annotations

import argparse
from datetime import datetime, timezone
import hashlib
import json
import os
from pathlib import Path
import shlex
import subprocess
import sys
from typing import Any, Iterable

ROOT = Path(__file__).resolve().parents[2]
FULL_SHA = __import__("re").compile(r"[0-9a-f]{40}\Z")


def sha256_file(path: Path) -> str:
    digest = hashlib.sha256()
    with path.open("rb") as stream:
        for chunk in iter(lambda: stream.read(1024 * 1024), b""):
            digest.update(chunk)
    return digest.hexdigest()


def canonical_sha256(value: Any) -> str:
    return hashlib.sha256(
        json.dumps(value, sort_keys=True, separators=(",", ":"), ensure_ascii=False).encode("utf-8")
    ).hexdigest()


def git(repo: Path, *args: str, check: bool = True) -> subprocess.CompletedProcess[str]:
    env = dict(os.environ, GIT_NO_LAZY_FETCH="1", GIT_TERMINAL_PROMPT="0")
    return subprocess.run(
        ["git", "--no-replace-objects", "-C", str(repo), *args],
        check=check, capture_output=True, text=True, encoding="utf-8", errors="replace", env=env,
    )


def require_full_commit(repo: Path, commit: str) -> tuple[str, str]:
    if not FULL_SHA.fullmatch(commit):
        raise ValueError(f"commit must be a full 40-character SHA-1: {commit!r}")
    git(repo, "cat-file", "-e", f"{commit}^{{commit}}")
    tree = git(repo, "rev-parse", f"{commit}^{{tree}}").stdout.strip()
    return commit, tree


def gitlink_paths(repo: Path, commit: str) -> list[str]:
    rows = git(repo, "ls-tree", "-r", "--full-tree", "-z", commit).stdout
    result = []
    for entry in rows.split("\0"):
        if not entry:
            continue
        meta, path = entry.split("\t", 1)
        if meta.split()[0] == "160000":
            result.append(path)
    return result


def indexer_input_fingerprint(
    *, commit: str, tree: str, toolchain: str, lake_manifest_sha256: str,
    lakefile_sha256: str, build_target: str, import_root: str, namespace: str,
    indexer_sha256: str,
) -> str:
    return canonical_sha256({
        "schema": "info_geometry.historical_build_inputs.v1",
        "commit": commit,
        "tree": tree,
        "toolchain": toolchain,
        "lakeManifestSha256": lake_manifest_sha256,
        "lakefileSha256": lakefile_sha256,
        "buildTarget": build_target,
        "importRoot": import_root,
        "namespace": namespace,
        "indexerSha256": indexer_sha256,
    })


def write_dna_packet(output: Path, repository: str, snapshots: list[dict[str, Any]]) -> None:
    """Stream declaration rows into the consumer's repo-dna-snapshots/v1 shape."""
    output.parent.mkdir(parents=True, exist_ok=True)
    with output.open("w", encoding="utf-8") as stream:
        stream.write('{"schema":"repo-dna-snapshots/v1","repository":')
        json.dump(repository, stream, ensure_ascii=False)
        stream.write(',"producer":"capture_dna_snapshots.py/v1","snapshots":[')
        for snapshot_index, snapshot in enumerate(snapshots):
            if snapshot_index:
                stream.write(",")
            stream.write("{\"commit\":")
            json.dump(snapshot["commit"], stream)
            stream.write(",\"generation\":")
            json.dump(snapshot["generation"], stream)
            stream.write(",\"provenance\":")
            json.dump(snapshot["provenance"], stream, ensure_ascii=False, separators=(",", ":"))
            stream.write(',"declarations":[')
            first = True
            with Path(snapshot["decls_path"]).open("r", encoding="utf-8") as rows:
                for line_number, line in enumerate(rows, 1):
                    if not line.strip():
                        continue
                    row = json.loads(line)
                    if not isinstance(row, dict) or not isinstance(row.get("name"), str):
                        raise ValueError(f"invalid declaration row at {snapshot['decls_path']}:{line_number}")
                    if not first:
                        stream.write(",")
                    json.dump(row, stream, ensure_ascii=False, separators=(",", ":"))
                    first = False
            stream.write("]}")
        stream.write("]}\n")


def capture_one(
    repo: Path,
    commit: str,
    repository: str,
    workspaces_dir: Path,
    snapshot_dir: Path,
    *,
    build_target: str,
    import_root: str,
    namespace: str,
    wait_for_lock: bool,
) -> dict[str, Any]:
    commit, tree = require_full_commit(repo, commit)
    links = gitlink_paths(repo, commit)
    if links:
        return {"commit": commit, "tree": tree, "status": "unsupported_submodules", "gitlinks": links}

    workspace = workspaces_dir / commit
    artifacts = snapshot_dir / commit
    workspace.parent.mkdir(parents=True, exist_ok=True)
    artifacts.mkdir(parents=True, exist_ok=False)
    if workspace.exists():
        raise FileExistsError(f"snapshot workspace already exists; use a fresh output directory: {workspace}")
    workspace.mkdir(parents=True)

    # A standalone depth-one clone isolates source and Lake outputs without
    # creating a branch, linked worktree, or shared .lake cache.
    git(repo, "--version")
    subprocess.run(["git", "init", "--quiet", str(workspace)], check=True, capture_output=True)
    subprocess.run(
        ["git", "-C", str(workspace), "fetch", "--quiet", "--depth=1", "--no-tags",
         "--no-recurse-submodules", str(repo), commit],
        check=True, capture_output=True,
    )
    subprocess.run(
        ["git", "-C", str(workspace), "checkout", "--quiet", "--detach", "FETCH_HEAD"],
        check=True, capture_output=True,
    )
    checked_out = git(workspace, "rev-parse", "HEAD").stdout.strip()
    checked_out_tree = git(workspace, "rev-parse", "HEAD^{tree}").stdout.strip()
    if (checked_out, checked_out_tree) != (commit, tree):
        raise RuntimeError(f"materialized revision mismatch for {commit}")
    if git(workspace, "status", "--porcelain").stdout.strip():
        raise RuntimeError(f"fresh revision workspace is unexpectedly dirty: {workspace}")

    required = [workspace / "lean-toolchain", workspace / "lake-manifest.json", workspace / "lakefile.lean"]
    missing = [str(path) for path in required if not path.is_file()]
    if missing:
        return {"commit": commit, "tree": tree, "status": "missing_build_inputs", "missing": missing}
    toolchain = required[0].read_text(encoding="utf-8").strip()
    manifest_hash = sha256_file(required[1])
    lakefile_hash = sha256_file(required[2])
    indexer_source = workspace / "lean" / "DAG" / "Indexer.lean"
    if not indexer_source.is_file():
        return {"commit": commit, "tree": tree, "status": "missing_indexer_source"}
    indexer_hash = sha256_file(indexer_source)
    inputs_fingerprint = indexer_input_fingerprint(
        commit=commit, tree=tree, toolchain=toolchain,
        lake_manifest_sha256=manifest_hash, lakefile_sha256=lakefile_hash,
        build_target=build_target, import_root=import_root,
        namespace=namespace, indexer_sha256=indexer_hash,
    )

    build_log = artifacts / "lake-build.log"
    command = [
        sys.executable, str(ROOT / "tools/infra/run_locked_lake_build.py"),
        "--repo-root", str(workspace),
    ]
    if wait_for_lock:
        command.append("--wait-for-build-lock")
    command.extend(["dagIndexer", build_target])
    with build_log.open("w", encoding="utf-8") as log:
        log.write("$ " + shlex.join(command) + "\n")
        log.flush()
        build_result = subprocess.run(command, cwd=ROOT, stdout=log, stderr=subprocess.STDOUT, check=False)
    receipt: dict[str, Any] = {
        "commit": commit,
        "tree": tree,
        "workspace": str(workspace),
        "status": "build_failed" if build_result.returncode else "export_failed",
        "build_target": build_target,
        "build_exit_code": build_result.returncode,
        "build_log": str(build_log),
        "build_log_sha256": sha256_file(build_log),
        "build_inputs_fingerprint": inputs_fingerprint,
    }
    if build_result.returncode:
        return receipt

    index_dir = artifacts / "index"
    graph_out = artifacts / "full_graph.json"
    structure_out = artifacts / "structural-topology.json"
    executable = workspace / ".lake/build/bin/dagIndexer"
    if not executable.is_file():
        receipt["status"] = "missing_indexer_executable"
        return receipt
    index_command = [
        "lake", "env", str(executable), import_root, namespace,
        str(index_dir), str(graph_out), str(structure_out),
    ]
    index_log = artifacts / "indexer.log"
    with index_log.open("w", encoding="utf-8") as log:
        log.write("$ " + shlex.join(index_command) + "\n")
        log.flush()
        index_result = subprocess.run(index_command, cwd=workspace, stdout=log, stderr=subprocess.STDOUT, check=False)
    receipt["indexer_exit_code"] = index_result.returncode
    receipt["indexer_log"] = str(index_log)
    receipt["indexer_log_sha256"] = sha256_file(index_log)
    decls = index_dir / "decls.jsonl"
    if index_result.returncode or not decls.is_file():
        return receipt

    declaration_count = sum(1 for line in decls.open("r", encoding="utf-8") if line.strip())
    output_hash = sha256_file(decls)
    generation = "sha256:" + canonical_sha256({
        "inputs": inputs_fingerprint, "declarationsSha256": output_hash,
    })
    provenance = {
        "binding": "source-verified",
        "source_commit": commit,
        "source_tree": tree,
        "repository": repository,
        "workspace_kind": "standalone_depth_one_clone",
        "working_tree_clean": True,
        "build_fingerprint": inputs_fingerprint,
        "generation_fingerprint": generation,
        "toolchain": toolchain,
        "lake_manifest_sha256": manifest_hash,
        "lakefile_sha256": lakefile_hash,
        "indexer_source_sha256": indexer_hash,
        "build_target": build_target,
        "build_exit_code": 0,
        "indexer_exit_code": 0,
        "declarations_sha256": output_hash,
        "declaration_count": declaration_count,
        "build_log_sha256": receipt["build_log_sha256"],
        "indexer_log_sha256": receipt["indexer_log_sha256"],
        "attestation": "local_producer_receipt; not cryptographically signed",
    }
    receipt.update({
        "status": "build_verified",
        "generation": generation,
        "declaration_count": declaration_count,
        "declarations_sha256": output_hash,
        "dna_eligible": True,
    })
    receipt["dna_snapshot"] = {
        "commit": commit,
        "generation": generation,
        "provenance": provenance,
        "decls_path": str(decls),
    }
    return receipt


def main(argv: Iterable[str] | None = None) -> int:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--repo", type=Path, default=ROOT)
    parser.add_argument("--repository-id", required=True, help="Stable repository URL/identity used by the DNA consumer.")
    parser.add_argument("--commit", action="append", required=True, help="Full commit SHA; repeat for selected snapshots.")
    parser.add_argument("--output-dir", type=Path, required=True, help="New directory; existing paths are never overwritten.")
    parser.add_argument("--build-target", default="InfoGeometry.All")
    parser.add_argument("--import-root", default="InfoGeometry.All")
    parser.add_argument("--namespace", default="InfoGeometry")
    parser.add_argument("--wait-for-build-lock", action="store_true")
    args = parser.parse_args(argv)
    repo = args.repo.resolve()
    out = args.output_dir.resolve()
    if out.exists():
        parser.error(f"output directory already exists: {out}")
    if not args.repository_id.strip():
        parser.error("--repository-id must be nonempty")
    commits = list(dict.fromkeys(args.commit))
    for commit in commits:
        if not FULL_SHA.fullmatch(commit):
            parser.error(f"--commit requires full 40-character SHA-1 IDs: {commit!r}")
    out.mkdir(parents=True, exist_ok=False)
    workspaces = out / "workspaces"
    snapshots = out / "snapshots"
    workspaces.mkdir()
    snapshots.mkdir()
    results: list[dict[str, Any]] = []
    dna_snapshots: list[dict[str, Any]] = []
    for index, commit in enumerate(commits, 1):
        print(f"capture {index}/{len(commits)} {commit}", flush=True)
        result = capture_one(
            repo, commit, args.repository_id, workspaces, snapshots,
            build_target=args.build_target,
            import_root=args.import_root,
            namespace=args.namespace,
            wait_for_lock=bool(args.wait_for_build_lock),
        )
        results.append({key: value for key, value in result.items() if key != "dna_snapshot"})
        if result.get("dna_snapshot"):
            dna_snapshots.append(result["dna_snapshot"])
        print(f"{result['status']}: {commit}", flush=True)

    dna_path = out / "repo-dna-snapshots.json"
    write_dna_packet(dna_path, args.repository_id, dna_snapshots)
    run_report = {
        "schema": "info_geometry.historical_dna_capture_report.v1",
        "repository": args.repository_id,
        "source_repository": str(repo),
        "selection": {"kind": "explicit_commit_list", "commits": commits},
        "build_target": args.build_target,
        "import_root": args.import_root,
        "namespace": args.namespace,
        "created_at": datetime.now(timezone.utc).isoformat().replace("+00:00", "Z"),
        "status": "complete_for_selection" if all(row["status"] == "build_verified" for row in results) else "partial",
        "selected_commit_count": len(commits),
        "build_verified_count": sum(row["status"] == "build_verified" for row in results),
        "failed_count": sum(row["status"] != "build_verified" for row in results),
        "dna_packet": str(dna_path),
        "dna_packet_sha256": sha256_file(dna_path),
        "results": results,
        "provenance_boundary": "producer-attested; report hashes are not signatures",
    }
    report_path = out / "capture_report.json"
    report_path.write_text(json.dumps(run_report, indent=2, ensure_ascii=False) + "\n", encoding="utf-8")
    print(f"DNA packet: {dna_path}")
    print(f"Capture report: {report_path}")
    return 0 if run_report["status"] == "complete_for_selection" else 2


if __name__ == "__main__":
    raise SystemExit(main())
