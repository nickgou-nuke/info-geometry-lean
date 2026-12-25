#!/usr/bin/env python3
"""Validate pinned nested Lake package configs under the shared build lock.

Reuses the root workspace's `.lake` packages and toolchain so nested packages
are certified without duplicating Mathlib checkouts or builds:
    python3 tools/quality/check_nested_lake_package.py --package lean
    python3 tools/quality/check_nested_lake_package.py --package lean_sandbox
    python3 tools/quality/check_nested_lake_package.py --package proofs
    python3 tools/quality/check_nested_lake_package.py --package verification/spinorial-core
"""

from __future__ import annotations

import argparse
import json
import os
from pathlib import Path
import subprocess
import sys
import tomllib

ROOT = Path(__file__).resolve().parents[2]
sys.path.insert(0, str(ROOT))

from tools.build_lock import acquire_build_lock  # noqa: E402
from tools.infra.build import (  # noqa: E402
    _interrupt_child_and_wait,
    _validate_lake_workspace_integrity,
)

SUPPORTED_PACKAGES = (
    "lean",
    "lean_sandbox",
    "proofs",
    "verification/spinorial-core",
)


def _run_locked_command(command: list[str], cwd: Path) -> int:
    print(f"[nested-lake] {' '.join(command)}", flush=True)
    process = subprocess.Popen(
        command,
        cwd=cwd,
        start_new_session=(os.name == "posix"),
    )
    try:
        return process.wait()
    except KeyboardInterrupt:
        _interrupt_child_and_wait(process)
        return 130
    finally:
        if process.poll() is None:
            _interrupt_child_and_wait(process)


def validate_pins(package_rel: str) -> None:
    project = ROOT / package_rel
    root_tc = ROOT / "lean-toolchain"
    proj_tc = project / "lean-toolchain"
    if not proj_tc.is_file():
        raise RuntimeError(f"missing toolchain file: {proj_tc}")
    if proj_tc.read_bytes() != root_tc.read_bytes():
        raise RuntimeError(
            f"nested toolchain differs from root for {package_rel}: "
            f"{proj_tc.read_text().strip()!r} != {root_tc.read_text().strip()!r}"
        )

    root_manifest = json.loads((ROOT / "lake-manifest.json").read_text(encoding="utf-8"))
    expected_revs = {
        p["name"]: p["rev"]
        for p in root_manifest.get("packages", [])
        if p.get("type") == "git" and "rev" in p
    }
    proj_manifest_path = project / "lake-manifest.json"
    if not proj_manifest_path.is_file():
        raise RuntimeError(f"missing manifest file: {proj_manifest_path}")
    proj_manifest = json.loads(proj_manifest_path.read_text(encoding="utf-8"))

    if package_rel == "proofs":
        toml_data = tomllib.loads((project / "lakefile.toml").read_text(encoding="utf-8"))
        toml_revs = {
            r["name"]: r["rev"]
            for r in toml_data.get("require", [])
            if "name" in r and "rev" in r
        }
        for entry in proj_manifest.get("packages", []):
            name = entry.get("name", "")
            entry_type = entry.get("type", "")
            if entry_type == "git" and name in toml_revs:
                if entry.get("rev") != toml_revs[name]:
                    raise RuntimeError(
                        f"proofs manifest rev differs from proofs/lakefile.toml for {name}: "
                        f"{entry.get('rev')} != {toml_revs[name]}"
                    )
            if name == "mathlib" and entry.get("rev") != expected_revs.get("mathlib"):
                raise RuntimeError(
                    f"proofs mathlib pin differs from root: "
                    f"{entry.get('rev')} != {expected_revs.get('mathlib')}"
                )
        return

    for entry in proj_manifest.get("packages", []):
        name = entry.get("name", "")
        entry_type = entry.get("type", "")
        if entry_type == "git":
            if name in expected_revs and entry.get("rev") != expected_revs[name]:
                raise RuntimeError(
                    f"nested dependency pin differs for {package_rel}/{name}: "
                    f"{entry.get('rev')} != {expected_revs[name]}"
                )
        elif entry_type == "path":
            rel_dir = entry.get("dir", "")
            target = (project / rel_dir).resolve()
            if not target.is_dir():
                raise RuntimeError(
                    f"path dependency directory missing for {package_rel}/{name}: {target}"
                )
            if name in expected_revs:
                actual = subprocess.check_output(
                    ["git", "-C", str(target), "rev-parse", "HEAD"],
                    text=True,
                ).strip()
                if actual != expected_revs[name]:
                    raise RuntimeError(
                        f"path dependency checkout revision differs for {package_rel}/{name}: "
                        f"{actual} != {expected_revs[name]}"
                    )


def check_package(package_rel: str) -> int:
    project = ROOT / package_rel
    if package_rel == "lean":
        lakefile = project / "lakefile.lean"
        if not lakefile.is_file():
            raise RuntimeError("missing lean/lakefile.lean")
        root_mathlib_rev = json.loads((ROOT / "lake-manifest.json").read_text(encoding="utf-8"))
        mathlib_rev = next(
            p["rev"]
            for p in root_mathlib_rev.get("packages", [])
            if p.get("name") == "mathlib"
        )
        if mathlib_rev not in lakefile.read_text(encoding="utf-8"):
            raise RuntimeError(
                f"lean/lakefile.lean does not reference root mathlib rev {mathlib_rev}"
            )
        return _run_locked_command(
            ["lake", "env", "lean", "lean/InfoGeometry/Canonical/SpinorialCore/Algebra.lean"],
            ROOT,
        )
    if package_rel == "lean_sandbox":
        if not (project / "lakefile.lean").is_file():
            raise RuntimeError("missing lean_sandbox/lakefile.lean")
        return _run_locked_command(["lake", "env", "lean", "lean_sandbox/src/Sandbox.lean"], ROOT)
    if package_rel == "proofs":
        toml_path = project / "lakefile.toml"
        if not toml_path.is_file():
            raise RuntimeError("missing proofs/lakefile.toml")
        data = tomllib.loads(toml_path.read_text(encoding="utf-8"))
        if data.get("name") != "FibAnyonProofs":
            raise RuntimeError(
                f"unexpected proofs/lakefile.toml package name: {data.get('name')!r}"
            )
        print("[nested-lake] proofs/lakefile.toml validated (name=FibAnyonProofs)", flush=True)
        return 0
    if package_rel == "verification/spinorial-core":
        if not (project / "lakefile.lean").is_file():
            raise RuntimeError("missing verification/spinorial-core/lakefile.lean")
        spinorial_dir = ROOT / "lean" / "InfoGeometry" / "Canonical" / "SpinorialCore"
        modules = sorted(
            f"InfoGeometry.Canonical.SpinorialCore.{p.stem}"
            for p in spinorial_dir.glob("*.lean")
            if p.is_file()
        )
        if not modules:
            raise RuntimeError(f"no SpinorialCore modules found under {spinorial_dir}")
        return _run_locked_command(["lake", "build", *modules], ROOT)
    raise RuntimeError(f"unsupported nested package: {package_rel}")


def validate_pin_only(package_rel: str) -> int:
    project = ROOT / package_rel
    root_tc = ROOT / "lean-toolchain"
    proj_tc = project / "lean-toolchain"
    if not proj_tc.is_file():
        raise RuntimeError(f"missing toolchain file: {proj_tc}")
    if proj_tc.read_bytes() != root_tc.read_bytes():
        raise RuntimeError(
            f"toolchain differs from root for {package_rel}: "
            f"{proj_tc.read_text().strip()!r} != {root_tc.read_text().strip()!r}"
        )
    root_manifest = json.loads((ROOT / "lake-manifest.json").read_text(encoding="utf-8"))
    root_mathlib_rev = next(
        p["rev"]
        for p in root_manifest.get("packages", [])
        if p.get("name") == "mathlib" and p.get("type") == "git"
    )
    proj_manifest_path = project / "lake-manifest.json"
    if proj_manifest_path.is_file():
        proj_manifest = json.loads(proj_manifest_path.read_text(encoding="utf-8"))
        for entry in proj_manifest.get("packages", []):
            if (
                entry.get("name") == "mathlib"
                and entry.get("type") == "git"
                and entry.get("rev") != root_mathlib_rev
            ):
                raise RuntimeError(
                    f"mathlib pin differs from root for {package_rel}: "
                    f"{entry.get('rev')} != {root_mathlib_rev}"
                )
    print(f"[nested-lake] pin-only validated: {package_rel}", flush=True)
    return 0


def main() -> int:
    parser = argparse.ArgumentParser(description=__doc__)
    group = parser.add_mutually_exclusive_group(required=True)
    group.add_argument("--package", choices=SUPPORTED_PACKAGES)
    group.add_argument("--pin-only", metavar="DIR")
    args = parser.parse_args()
    if args.pin_only is not None:
        try:
            return validate_pin_only(args.pin_only)
        except Exception as exc:
            print(f"[nested-lake] ERROR ({args.pin_only}): {exc}", file=sys.stderr)
            return 1
    package_rel: str = args.package
    project = ROOT / package_rel

    root_err = _validate_lake_workspace_integrity(ROOT)
    if root_err:
        print(root_err, file=sys.stderr)
        return 2
    if (project / ".lake").exists():
        proj_err = _validate_lake_workspace_integrity(project)
        if proj_err:
            print(proj_err, file=sys.stderr)
            return 2

    lock = acquire_build_lock(None, f"nested-lake:{package_rel}:{os.getpid()}", block=True)
    try:
        validate_pins(package_rel)
        return check_package(package_rel)
    except Exception as exc:
        print(f"[nested-lake] ERROR ({package_rel}): {exc}", file=sys.stderr)
        return 1
    finally:
        lock.release()


if __name__ == "__main__":
    raise SystemExit(main())
