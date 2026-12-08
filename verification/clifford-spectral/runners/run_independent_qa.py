#!/usr/bin/env python3
"""Fresh selected-owner QA using explicitly verified dependency checkpoints.

This is a composed validation route, not a run of verification/clifford-spectral/check.py.
Only previously PASSed, source-identical non-owner dependency artifacts are reused.
Every selected owner and the native declaration audit is freshly elaborated.
"""
from __future__ import annotations

import argparse
import hashlib
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
import sys


def sha(path: Path) -> str:
    return hashlib.sha256(path.read_bytes()).hexdigest()


def load(path: Path) -> dict:
    return json.loads(path.read_text())


def require(condition: bool, message: str) -> None:
    if not condition:
        raise RuntimeError(message)


def git(root: Path, *args: str) -> str:
    return subprocess.check_output(["git", *args], cwd=root, text=True).strip()


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--repo", required=True, type=Path)
    parser.add_argument("--mathlib", required=True, type=Path)
    parser.add_argument("--lean", required=True, type=Path)
    parser.add_argument("--work-dir", required=True, type=Path)
    parser.add_argument("--checkpoint", action="append", type=Path, required=True)
    parser.add_argument("--source-review", required=True, type=Path)
    args = parser.parse_args()
    root, mathlib, lean, work = map(Path.resolve,
                                    (args.repo, args.mathlib, args.lean, args.work_dir))
    require(not work.exists(), "QA output must be a new directory")
    require(not os.environ.get("LEAN_PATH") and not os.environ.get("LEAN_SRC_PATH"),
            "Unset external Lean paths")
    sys.path.insert(0, str(root))
    from tools.build_lock import acquire_build_lock
    from tools.quality.check_operator_geometry import validate_audit_output
    from tools.infra.opengauss_screener import _strip_lean_comments_and_strings

    owners = load(root / "verification/clifford-spectral/owners.json")
    require(len(owners) == 10 and len(set(owners)) == 10, "Unexpected owner inventory")
    review_path = args.source_review.resolve()
    review = load(review_path)
    require(review.get("status") == "PASS", "Source review has not passed")
    review_hashes = {**review["owner_sha256"], **review["verification_and_integration_sha256"]}
    audit = root / "verification/clifford-spectral/DeclarationAudit.lean"
    controlled = [root / p for p in review_hashes]
    controlled += [root / "lean-toolchain", root / "lake-manifest.json", root / ".gitmodules",
                   root / "tools/build_lock.py", Path(__file__).resolve(), review_path, lean]
    original_controls = {str(p): sha(p) for p in controlled}
    for relative, expected in review_hashes.items():
        require(sha(root / relative) == expected, "Source differs from A-A review: " + relative)
    root_head = git(root, "rev-parse", "HEAD")
    work.mkdir(parents=True)
    receipt = {"record": "independent_native_qa", "status": "RUNNING",
               "mode": "fresh_selected_owners_reusing_verified_dependencies",
               "unified_check_py_executed": False, "qa_agent": "/root/spectral_source_audit",
               "repository_head": root_head, "owners": owners,
               "controls_sha256": original_controls,
               "scope": "fresh ten-owner elaboration and native audit; dependency reuse; not root gate"}
    result_path = work / "native-reuse-result.json"

    def save() -> None:
        result_path.write_text(json.dumps(receipt, indent=2) + "\n")

    save()
    print("Waiting for the shared compiler lock", flush=True)
    lock = acquire_build_lock(None, "clifford-spectral-independent-qa:" + str(os.getpid()), block=True)
    process = None
    try:
        for proc in Path("/proc").iterdir():
            try:
                if proc.name.isdigit() and (proc / "comm").read_text().strip() in {"lean", "lake", "leanc"}:
                    state = (proc / "stat").read_text().split(") ", 1)[1].split()[0]
                    require(state == "Z", "Competing compiler process: " + proc.name)
            except (FileNotFoundError, PermissionError, ProcessLookupError):
                pass

        manifest = load(root / "lake-manifest.json")
        pin = next(p["rev"] for p in manifest["packages"] if p["name"] == "mathlib")
        toolchain = (root / "lean-toolchain").read_text().strip()
        require(toolchain == review["lean_toolchain"] and pin == review["mathlib_pin"],
                "Root pins differ from the independently reviewed pins")
        upstream = root / "external_refs/openai-math"

        def verify_pins() -> dict:
            require(git(root, "rev-parse", "HEAD") == root_head, "Repository HEAD changed")
            require(git(mathlib, "rev-parse", "HEAD") == pin, "Mathlib pin mismatch")
            require(not git(mathlib, "status", "--porcelain", "--untracked-files=no"),
                    "Mathlib tracked source changed")
            packages = {}
            for package in load(mathlib / "lake-manifest.json")["packages"]:
                directory = mathlib / ".lake/packages" / package["name"]
                require(package.get("type") == "git", "Unpinned package")
                require(git(directory, "rev-parse", "HEAD") == package["rev"], "Package pin mismatch")
                require(not git(directory, "status", "--porcelain", "--untracked-files=no"),
                        "Package tracked source changed")
                packages[package["name"]] = package["rev"]
            entry = git(root, "ls-files", "--stage", "--", "external_refs/openai-math").split()
            require(len(entry) == 4 and entry[0] == "160000" and entry[2] == "0", "Invalid OAI gitlink")
            require(git(upstream, "rev-parse", "HEAD") == entry[1] == review["upstream_pin"],
                    "OAI pin mismatch")
            require(not git(upstream, "diff", "--name-only", "HEAD", "--"), "OAI tracked source changed")
            require((upstream / "lean/lean-toolchain").read_text().strip() == toolchain,
                    "OAI toolchain mismatch")
            upstream_pin = next(p["rev"] for p in load(upstream / "lean/lake-manifest.json")["packages"]
                                if p["name"] == "mathlib")
            require(upstream_pin == pin, "OAI Mathlib pin mismatch")
            return packages

        packages = verify_pins()
        version = subprocess.check_output([str(lean), "--version"], text=True).strip()
        expected_version = toolchain.split(":v", 1)[1]
        require(re.search(r"\bversion\s+([^, ]+)", version).group(1) == expected_version,
                "Lean version mismatch")
        receipt.update({"compiler": version, "compiler_executable_sha256": sha(lean),
                        "toolchain": toolchain, "mathlib": pin, "package_pins": packages,
                        "upstream_revision": review["upstream_pin"]})

        checkpoints = []
        for directory in map(Path.resolve, args.checkpoint):
            passed = load(directory / "result.json")
            source_manifest = load(directory / "source-manifest.json")
            policy = load(directory / "checked-policy.json")
            checked = load(directory / "checked-hashes.json")
            require(passed.get("status") == "PASS", "Checkpoint did not pass: " + str(directory))
            require({k: v for k, v in passed.items() if k != "status"} == source_manifest,
                    "Checkpoint result differs from its manifest")
            require(passed["sources"] == checked, "Incomplete checked-source checkpoint")
            require(passed["toolchain"] == toolchain and passed["mathlib"] == pin
                    and passed["mathlib_package_pins"] == packages, "Checkpoint dependency mismatch")
            require(passed["repository_head"] == root_head
                    and policy["source_lane"] == passed["source_lane"] == "lean",
                    "Checkpoint source provenance mismatch")
            require(policy["compiler"] == version
                    and (directory / "compiler-version.txt").read_text().strip() == version,
                    "Checkpoint compiler mismatch")
            require(policy["toolchain"] == toolchain and policy["mathlib"] == pin
                    and policy["packages"] == packages, "Checkpoint policy mismatch")
            require(policy["external_sources"] == passed["external_sources"], "External policy mismatch")
            if any(module.startswith("OAI.") for module in passed["sources"]):
                require(policy["external_sources"] == {
                    "OAI": {"path": "external_refs/openai-math",
                            "revision": review["upstream_pin"], "autoImplicit": False}},
                    "Checkpoint OAI policy differs from the current pinned source policy")
            for tool, digest in passed["verification_tool_sha256"].items():
                require(sha(Path(tool)) == digest, "Checkpoint verifier changed: " + tool)
            checkpoints.append((directory, passed))
        receipt["checkpoints"] = [{"path": str(d), "result_sha256": sha(d / "result.json"),
                                   "source_manifest_sha256": sha(d / "source-manifest.json"),
                                   "checked_hashes_sha256": sha(d / "checked-hashes.json"),
                                   "checked_policy_sha256": sha(d / "checked-policy.json"),
                                   "compiler_version_sha256": sha(d / "compiler-version.txt"),
                                   "original_pass_binds_artifact_hashes": False}
                                  for d, _ in checkpoints]
        receipt["dependency_artifact_provenance"] = (
            "Trusted existing outputs in the recorded PASS checkpoint directories. "
            "Their original PASS manifests bind source and compilation policy, but do not "
            "record output artifact hashes. QA records and preserves current artifact "
            "hashes at reuse; it does not independently authenticate those bytes to the "
            "historical PASS execution. Selected owners and the audit are freshly compiled.")

        paths, hashes, dependencies, order, active, oai_blobs = {}, {}, {}, [], set(), {}

        def source(module: str) -> Path:
            relative = Path(*module.split(".")).with_suffix(".lean")
            if module.startswith("OAI."):
                return upstream / "lean" / relative
            if module.startswith("InfoGeometryCore."):
                return root / "lib/InfoGeometryCore" / relative
            return root / "lean" / relative

        def visit(module: str) -> None:
            require(module not in active, "Import cycle")
            if module in paths:
                return
            path = source(module)
            require(path.is_file() and not path.is_symlink(), "Source is missing or symlinked")
            data = path.read_bytes()
            paths[module], hashes[module] = path, hashlib.sha256(data).hexdigest()
            if module.startswith("OAI."):
                relative = path.relative_to(upstream).as_posix()
                entry = git(upstream, "ls-tree", "HEAD", "--", relative).split()
                blob = subprocess.check_output(["git", "hash-object", "--stdin"], cwd=upstream,
                                               input=data).decode().strip()
                require(len(entry) == 4 and entry[0] in {"100644", "100755"}
                        and entry[1] == "blob" and entry[2] == blob, "OAI source blob mismatch")
                oai_blobs[module] = blob
            clean = _strip_lean_comments_and_strings(data.decode())
            deps = []
            for line in re.findall(r"^\s*(?:public\s+)?import\s+([^\n]+)", clean, re.MULTILINE):
                for dep in line.split():
                    namespace = dep.split(".")[0]
                    require(namespace in {"InfoGeometry", "InfoGeometryCore", "DAG", "OAI",
                                          "Mathlib", "Lean", "Std", "Init", "Batteries", "Aesop", "Qq"},
                            "Unsupported import: " + dep)
                    if namespace in {"InfoGeometry", "InfoGeometryCore", "DAG", "OAI"}:
                        deps.append(dep)
            dependencies[module] = deps
            active.add(module)
            for dep in deps:
                visit(dep)
            active.remove(module)
            order.append(module)

        for owner in owners:
            visit(owner)
        union = {}
        for directory, passed in checkpoints:
            for module, digest in passed["sources"].items():
                require(module in paths and hashes[module] == digest, "Checkpoint is stale/outside closure: " + module)
                copied = directory / "lean" / Path(*module.split(".")).with_suffix(".lean")
                require(sha(copied) == digest, "Checkpoint source copy changed")
                if module in union:
                    require(union[module][1] == digest, "Overlapping checkpoint mismatch")
                union[module] = (directory, digest)
        require(set(paths) <= set(union) | set(owners), "Unverified dependency outside checkpoint union")
        output, snapshot = work / "oleans", work / "lean"
        reused = {}
        for module in order:
            relative = Path(*module.split("."))
            copied = snapshot / relative.with_suffix(".lean")
            copied.parent.mkdir(parents=True, exist_ok=True)
            shutil.copyfile(paths[module], copied)
            if module not in owners:
                directory, digest = union[module]
                artifact = directory / "oleans" / relative.with_suffix(".olean")
                require(artifact.is_file() and not artifact.is_symlink(), "Missing dependency artifact")
                destination = output / relative.with_suffix(".olean")
                destination.parent.mkdir(parents=True, exist_ok=True)
                shutil.copyfile(artifact, destination)
                reused[module] = {"checkpoint": str(directory), "source_sha256": digest,
                                  "artifact_sha256": sha(artifact)}
                require(sha(destination) == reused[module]["artifact_sha256"], "Artifact copy mismatch")
        audit_copy = snapshot / "CliffordSpectralDeclarationAudit.lean"
        shutil.copyfile(audit, audit_copy)
        receipt.update({"sources": hashes, "compile_order": order, "imports": dependencies,
                        "external_source_blobs": oai_blobs, "reused_dependencies": reused,
                        "fresh_owner_order": [m for m in order if m in owners], "commands": []})
        save()
        package_dirs = [mathlib / ".lake/build/lib/lean"]
        package_dirs += sorted((mathlib / ".lake/packages").glob("*/.lake/build/lib/lean"))
        env = dict(os.environ, LEAN_PATH=os.pathsep.join(map(str, [output, *package_dirs])))

        def execute(command: list[str], log: Path) -> None:
            nonlocal process
            print("CHECK " + log.stem, flush=True)
            with log.open("w") as stream:
                process = subprocess.Popen(command, cwd=root, env=env, stdout=stream,
                                           stderr=subprocess.STDOUT, start_new_session=True,
                                           pass_fds=(lock.fileno(),))
                while True:
                    try:
                        code = process.wait()
                        break
                    except KeyboardInterrupt:
                        print("Waiting for active compiler; no process terminated", flush=True)
            receipt["commands"].append({"argv": command, "exit_code": code,
                                         "log": log.name, "log_sha256": sha(log)})
            save()
            if code:
                print(log.read_text(), flush=True)
                raise RuntimeError("Native QA failed: " + log.name)

        for module in order:
            if module not in owners:
                continue
            relative = Path(*module.split("."))
            destination = output / relative.with_suffix(".olean")
            destination.parent.mkdir(parents=True, exist_ok=True)
            command = [str(lean), "-j1", "-DwarningAsError=true"]
            if module.startswith("OAI."):
                command.append("-DautoImplicit=false")
            command += ["--root=" + str(snapshot), "-o", str(destination),
                        str(snapshot / relative.with_suffix(".lean"))]
            execute(command, work / (module + ".log"))
        execute([str(lean), "-j1", "-DwarningAsError=true", "--root=" + str(snapshot), str(audit_copy)],
                work / "declaration-audit.jsonl")
        receipt["audit_summary"] = validate_audit_output((work / "declaration-audit.jsonl").read_text(), owners)
        receipt["output_artifacts_sha256"] = {
            m: sha(output / Path(*m.split(".")).with_suffix(".olean")) for m in order}
        receipt["pins_rechecked"] = verify_pins() == packages
        for module, path in paths.items():
            require(sha(path) == hashes[module], "Current source changed during QA")
            require(sha(snapshot / Path(*module.split(".")).with_suffix(".lean")) == hashes[module],
                    "QA source snapshot changed")
            if module in reused:
                require(receipt["output_artifacts_sha256"][module] == reused[module]["artifact_sha256"],
                        "Reused dependency artifact changed during QA")
        for path, digest in original_controls.items():
            require(sha(Path(path)) == digest, "Controlled input changed during QA: " + path)
        require(sha(audit_copy) == sha(audit), "Audit snapshot changed")
        for record in receipt["checkpoints"]:
            directory = Path(record["path"])
            require(sha(directory / "result.json") == record["result_sha256"]
                    and sha(directory / "source-manifest.json") == record["source_manifest_sha256"]
                    and sha(directory / "checked-hashes.json") == record["checked_hashes_sha256"]
                    and sha(directory / "checked-policy.json") == record["checked_policy_sha256"]
                    and sha(directory / "compiler-version.txt") == record["compiler_version_sha256"],
                    "Checkpoint changed during QA")
        receipt["status"] = "PASS"
        save()
        print("PASS: fresh selected owners and native audit with verified dependency reuse", flush=True)
    except BaseException as error:
        receipt["status"] = "FAIL"
        receipt["error"] = str(error)
        save()
        raise
    finally:
        if process is not None:
            while process.poll() is None:
                try:
                    process.wait()
                except KeyboardInterrupt:
                    continue
        lock.release()


if __name__ == "__main__":
    main()
