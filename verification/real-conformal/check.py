#!/usr/bin/env python3
"""Compile the canonical real conformal owners against the unchanged root pins.

This focused Lake workspace excludes unrelated root optional integrations.
It uses the repository's shared compiler lock and workspace-integrity check,
compiles the actual canonical sources, and audits every new declaration.
No dependency updates, source substitutions, or cache deletion are performed.
"""

from __future__ import annotations

import argparse
import hashlib
import json
import os
from pathlib import Path
import re
import subprocess
import sys
import tomllib

PACKAGE = Path(__file__).resolve().parent
ROOT = PACKAGE.parents[1]
sys.path.insert(0, str(ROOT))

from tools.build_lock import acquire_build_lock
from tools.infra.build import _validate_lake_workspace_integrity

TARGETS = tuple("InfoGeometry.Clifford." + name for name in (
    "RealConformalGeometry", "RealConformalIncidence",
    "RealConformalChirality", "RealConformalWitt",
))
ALLOWED_AXIOMS = {"propext", "Classical.choice", "Quot.sound"}
PACKAGES = {
    "mathlib", "plausible", "LeanSearchClient", "importGraph",
    "proofwidgets", "aesop", "Qq", "batteries", "Cli",
}


def require(condition: bool, message: str) -> None:
    if not condition:
        raise RuntimeError(message)


def git(path: Path, *args: str) -> str:
    return subprocess.check_output(["git", "-C", str(path), *args], text=True).strip()


def source(module: str) -> Path:
    return ROOT / "lean" / (module.replace(".", "/") + ".lean")


def configuration() -> dict:
    for path in (ROOT, PACKAGE):
        error = _validate_lake_workspace_integrity(path)
        require(error is None, str(error))
    require((PACKAGE / "lean-toolchain").read_bytes() ==
            (ROOT / "lean-toolchain").read_bytes(), "Toolchain pin differs")
    root = json.loads((ROOT / "lake-manifest.json").read_text())
    local = json.loads((PACKAGE / "lake-manifest.json").read_text())
    pins = {p["name"]: p for p in root["packages"]}
    config = tomllib.loads((PACKAGE / "lakefile.toml").read_text())
    require(local["packagesDir"] == config["packagesDir"] == "../../.lake/packages",
            "Unexpected dependency directory")
    require({p["name"] for p in local["packages"]} == PACKAGES,
            "Unexpected dependency inventory")
    require(config["defaultTargets"] == list(TARGETS), "Unexpected default targets")
    require(config["lean_lib"] == [{"name": "InfoGeometry", "srcDir": "../../lean"}],
            "The workspace must use canonical source directly")
    require(config["require"] == [{"name": "mathlib", "git": pins["mathlib"]["url"],
                                  "rev": pins["mathlib"]["rev"]}],
            "The workspace must require the root-pinned Mathlib")
    for p in local["packages"]:
        for key in ("type", "url", "rev", "subDir"):
            require(p.get(key) == pins[p["name"]].get(key),
                    f"Dependency pin differs: {p['name']}:{key}")
        directory = ROOT / ".lake/packages" / p["name"]
        require(directory.is_dir(), f"Missing dependency: {p['name']}")
        require(git(directory, "rev-parse", "HEAD") == p["rev"],
                f"Dependency checkout differs: {p['name']}")
        require(not git(directory, "diff", "--name-only", "HEAD", "--"),
                f"Tracked dependency source is modified: {p['name']}")
    return {"base_commit": git(ROOT, "rev-parse", "HEAD"),
            "mathlib_revision": pins["mathlib"]["rev"],
            "toolchain": (ROOT / "lean-toolchain").read_text().strip()}


def main() -> int:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--sources-only", action="store_true")
    parser.add_argument("--lean", type=Path, help="Check one file after its imports are built")
    parser.add_argument("--report-dir", type=Path, default=PACKAGE / ".lake/verification")
    parser.add_argument("targets", nargs="*")
    args = parser.parse_args()
    require(not (args.lean and args.targets), "Choose a source file or module targets")
    require(not os.environ.get("LEAN_PATH") and not os.environ.get("LEAN_SRC_PATH"),
            "Unset external Lean paths; Lake must establish the pinned environment")
    report = configuration()
    chosen = tuple(args.targets) or TARGETS
    require(all(t.startswith("InfoGeometry.") for t in chosen), "Unexpected module namespace")
    paths = {m: source(m) for m in chosen}
    require(all(p.is_file() for p in paths.values()), "A selected source is missing")
    report["sources"] = {m: hashlib.sha256(p.read_bytes()).hexdigest()
                         for m, p in paths.items()}
    report["mode"] = "single_file" if args.lean else "module_build_and_axiom_audit"
    if args.lean:
        checked_file = args.lean.resolve()
        checked_file.relative_to(ROOT)
        require(checked_file.is_file(), "The selected check file is missing")
        report["checked_file"] = str(checked_file.relative_to(ROOT))
        report["checked_file_sha256"] = hashlib.sha256(checked_file.read_bytes()).hexdigest()
    print("[real-conformal] pinned inputs checked: " + json.dumps(report), flush=True)
    if args.sources_only:
        return 0
    output = args.report_dir.resolve()
    output.mkdir(parents=True, exist_ok=True)
    environment = dict(os.environ, LEAN_NUM_THREADS="1")
    print("[real-conformal] requesting shared compiler lock", flush=True)
    lock = acquire_build_lock(None, f"real-conformal:{os.getpid()}", block=True)
    process = None
    try:
        print("[real-conformal] compiler lock acquired", flush=True)
        # A long lock wait must not leave the report tied to an earlier source state.
        report.update(configuration())
        report["sources"] = {m: hashlib.sha256(p.read_bytes()).hexdigest()
                             for m, p in paths.items()}
        if args.lean:
            report["checked_file_sha256"] = hashlib.sha256(checked_file.read_bytes()).hexdigest()
        version = subprocess.check_output(["lake", "env", "lean", "--version"],
                                          cwd=PACKAGE, env=environment, text=True)
        expected = report["toolchain"].split(":v")[-1]
        require(version.startswith(f"Lean (version {expected},"), "Compiler version differs")
        report["compiler"] = version.strip()
        command = (["lake", "env", "lean", str(args.lean.resolve())] if args.lean else
                   ["lake", "build", *chosen])
        print("[real-conformal] " + " ".join(command), flush=True)
        process = subprocess.Popen(command, cwd=PACKAGE, env=environment,
                                   start_new_session=True, pass_fds=(lock.fileno(),))
        report["build_exit_code"] = process.wait()
        if report["build_exit_code"] != 0 or args.lean:
            report["status"] = "checked_file" if report["build_exit_code"] == 0 else "build_failed"
            return report["build_exit_code"]
        new_paths = {m: source(m) for m in TARGETS if m in chosen}
        declarations = []
        for module, path in new_paths.items():
            declarations.extend(module + "." + match.group(1) for match in re.finditer(
                r"^(?:@\[[^\n]*\]\s*)?(?:theorem|lemma|def|abbrev)\s+(\S+)",
                path.read_text(), re.MULTILINE))
        audit = output / "Audit.lean"
        audit.write_text("\n".join([*("import " + m for m in new_paths),
                                    *("#print axioms " + d for d in declarations)]) + "\n")
        with (output / "axioms.log").open("w") as audit_log:
            process = subprocess.Popen(["lake", "env", "lean", str(audit)], cwd=PACKAGE,
                                       env=environment, stdout=audit_log,
                                       stderr=subprocess.STDOUT, start_new_session=True,
                                       pass_fds=(lock.fileno(),))
            report["audit_exit_code"] = process.wait()
        audit_text = (output / "axioms.log").read_text()
        require(report["audit_exit_code"] == 0,
                "Axiom audit did not compile; inspect axioms.log")
        seen = re.findall(r"'([^']+)' (?:depends on axioms|does not depend on any axioms)",
                          audit_text)
        require(set(seen) == set(declarations), "Incomplete declaration axiom output")
        axioms = set()
        for group in re.findall(r"depends on axioms:\s*\[([^]]*)\]", audit_text):
            axioms.update(x.strip() for x in group.split(",") if x.strip())
        require(axioms <= ALLOWED_AXIOMS, f"Unexpected axioms: {axioms - ALLOWED_AXIOMS}")
        report["audited_declarations"] = len(declarations)
        report["axioms"] = sorted(axioms)
        report["status"] = "passed"
        print("[real-conformal] axiom audit: " + json.dumps({
            "declarations": len(declarations), "axioms": sorted(axioms)}), flush=True)
        return 0
    except BaseException as error:
        report["status"] = "failed"
        report["error"] = str(error)
        raise
    finally:
        # Preserve the shared lock if the wrapper is interrupted while Lake runs.
        if process is not None:
            while process.poll() is None:
                try:
                    process.wait()
                except KeyboardInterrupt:
                    continue
        try:
            after = {m: hashlib.sha256(p.read_bytes()).hexdigest() for m, p in paths.items()}
            require(after == report["sources"], "Canonical source changed during validation")
            if args.lean:
                require(hashlib.sha256(checked_file.read_bytes()).hexdigest() ==
                        report["checked_file_sha256"], "Checked file changed during validation")
            final_inputs = configuration()
            require(all(report[k] == v for k, v in final_inputs.items()),
                    "Pinned inputs or repository commit changed during validation")
        except BaseException as error:
            report["status"] = "failed"
            report["error"] = str(error)
            raise
        finally:
            (output / "report.json").write_text(json.dumps(report, indent=2) + "\n")
            lock.release()


if __name__ == "__main__":
    raise SystemExit(main())
