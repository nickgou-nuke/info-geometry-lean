#!/usr/bin/env python3
"""Check canonical owners with unchanged pins and the maintained shared lock.

This focused package avoids unrelated optional root dependencies. It compiles
the actual ../../lean sources into its own build directory. It does not certify
the root package or substitute for publication gates.
"""

from __future__ import annotations

import argparse
import json
import os
from pathlib import Path
import subprocess
import sys
import tomllib

PROJECT = Path(__file__).resolve().parent
ROOT = PROJECT.parents[1]
sys.path.insert(0, str(ROOT))

from tools.build_lock import acquire_build_lock  # noqa: E402
from tools.infra.build import (  # noqa: E402
    _interrupt_child_and_wait,
    _validate_lake_workspace_integrity,
)

PACKAGES = {
    "mathlib", "plausible", "LeanSearchClient", "importGraph",
    "proofwidgets", "aesop", "Qq", "batteries", "Cli",
}


def check_configuration() -> None:
    for path in (ROOT, PROJECT):
        error = _validate_lake_workspace_integrity(path)
        if error:
            raise RuntimeError(error)
    if (PROJECT / "lean-toolchain").read_bytes() != (ROOT / "lean-toolchain").read_bytes():
        raise RuntimeError("Focused and root toolchains differ")
    root = json.loads((ROOT / "lake-manifest.json").read_text())
    focused = json.loads((PROJECT / "lake-manifest.json").read_text())
    config = tomllib.loads((PROJECT / "lakefile.toml").read_text())
    if (PROJECT / config["srcDir"]).resolve() != ROOT / "lean":
        raise RuntimeError("Validation must compile the canonical sources")
    if config["packagesDir"] != "../../.lake/packages":
        raise RuntimeError("Unexpected package directory")
    if focused["packagesDir"] != config["packagesDir"]:
        raise RuntimeError("Manifest package directory differs")
    if focused["name"] != config["name"]:
        raise RuntimeError("Focused package names differ")
    root_pins = {p["name"]: p for p in root["packages"]}
    if {p["name"] for p in focused["packages"]} != PACKAGES:
        raise RuntimeError("Unexpected focused dependency inventory")
    for package in focused["packages"]:
        original = root_pins[package["name"]]
        for key in ("type", "url", "rev", "subDir"):
            if package.get(key) != original.get(key):
                raise RuntimeError(f"Changed dependency pin: {package['name']}:{key}")
    requirement = config["require"]
    if len(requirement) != 1 or requirement[0]["name"] != "mathlib":
        raise RuntimeError("Focused validation must require only pinned Mathlib")
    if requirement[0]["git"] != root_pins["mathlib"]["url"]:
        raise RuntimeError("Changed Mathlib URL")
    if requirement[0]["rev"] != root_pins["mathlib"]["rev"]:
        raise RuntimeError("Changed Mathlib revision")


def main() -> int:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--cache", action="store_true", help="Hydrate pinned Mathlib artifacts")
    parser.add_argument("--lean", type=Path, help="Elaborate one file after its imports are built")
    parser.add_argument("targets", nargs="*")
    args = parser.parse_args()
    check_configuration()
    if args.cache and (args.lean or args.targets):
        parser.error("--cache cannot be combined with a source or targets")
    if args.lean and args.targets:
        parser.error("--lean cannot be combined with targets")
    if args.cache:
        command = ["lake", "exe", "cache", "get"]
    elif args.lean:
        source = args.lean.resolve()
        source.relative_to(ROOT)
        command = ["lake", "env", "lean", str(source)]
    else:
        command = ["lake", "build", *args.targets]
    lock = acquire_build_lock(None, f"chiral-stress:{os.getpid()}", block=True)
    proc = None
    try:
        print("[chiral-stress] pinned inputs checked; shared build lock acquired", flush=True)
        print("[chiral-stress] " + " ".join(command), flush=True)
        proc = subprocess.Popen(command, cwd=PROJECT, start_new_session=True,
                                pass_fds=(lock.fileno(),))
        return proc.wait()
    except BaseException:
        if proc is not None:
            _interrupt_child_and_wait(proc)
        raise
    finally:
        lock.release()


if __name__ == "__main__":
    sys.exit(main())
