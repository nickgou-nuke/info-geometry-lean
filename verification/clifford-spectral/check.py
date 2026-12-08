#!/usr/bin/env python3
"""Check the exact conformal, Pluecker, and OAI spectral source closure.

This launcher delegates compilation, pin checks, source provenance, the shared
build lock, and declaration-audit reconciliation to the maintained checker.
It neither changes dependencies nor replaces the root publication gate.
"""

from __future__ import annotations

import argparse
import hashlib
import json
import os
from pathlib import Path
import subprocess
import sys
import tempfile


OWNERS = (
    "InfoGeometry.Clifford.RealConformalGeometry",
    "InfoGeometry.Clifford.RealConformalIncidence",
    "InfoGeometry.Clifford.RealConformalChirality",
    "InfoGeometry.Clifford.RealConformalWitt",
    "InfoGeometry.Twistor.RealConformalPlucker",
    "OAI.LinearAlgebra.SpectralBooks.CutSpectrum",
    "OAI.LinearAlgebra.SpectralBooks.RawLogPrice",
    "OAI.LinearAlgebra.SpectralBooks.TriangleWidth",
    "InfoGeometry.Spectral.MatrixCutPrice",
    "InfoGeometry.Spectral.ConformalCutPrice",
)


def sha256(path: Path) -> str:
    return hashlib.sha256(path.read_bytes()).hexdigest()


def main() -> int:
    package = Path(__file__).resolve().parent
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--repo", type=Path, default=package.parents[1])
    parser.add_argument("--mathlib", type=Path, required=True)
    parser.add_argument("--lean", type=Path, required=True)
    parser.add_argument("--work-dir", type=Path)
    parser.add_argument("--incremental", action="store_true",
                        help="Reuse matching dependency artifacts; selected owners remain fresh")
    args = parser.parse_args()
    if os.environ.get("LEAN_PATH") or os.environ.get("LEAN_SRC_PATH"):
        parser.error("Unset external Lean paths; the maintained checker sets its exact path")
    root = args.repo.resolve()
    mathlib = args.mathlib.resolve()
    lean = args.lean.resolve()
    work = (args.work_dir or Path(tempfile.mkdtemp(prefix="clifford-spectral-"))).resolve()
    work.mkdir(parents=True, exist_ok=True)
    checker = root / "tools/quality/check_operator_geometry.py"
    audit = package / "DeclarationAudit.lean"
    if not checker.is_file() or not audit.is_file() or not lean.is_file():
        parser.error("Missing maintained checker, declaration audit, or Lean executable")
    command = [sys.executable, str(checker), "--repo", str(root),
               "--mathlib", str(mathlib), "--lean", str(lean),
               "--work-dir", str(work), "--threads", "1",
               "--external-source", "OAI=external_refs/openai-math",
               "--owner-warnings-as-errors", "--audit", "--audit-source", str(audit)]
    for owner in OWNERS:
        command.extend(("--owner", owner))
    if args.incremental:
        command.append("--incremental")
    tracked = [Path(__file__).resolve(), audit, checker]
    original_hashes = {str(path): sha256(path) for path in tracked}
    receipt = {"command": command, "owners": list(OWNERS),
               "launcher_inputs": original_hashes,
               "scope": "selected source closure and declaration audit; not root publication"}
    receipt_path = work / "launcher.json"
    receipt_path.write_text(json.dumps(receipt, indent=2) + "\n")
    print("Launching the maintained exact-source checker", flush=True)
    process = subprocess.Popen(command, cwd=root, start_new_session=True)
    # Keep the checker and its shared lock alive if the caller interrupts.
    # Never terminate a running Lean/Lake process without separate authorization.
    while True:
        try:
            code = process.wait()
            break
        except KeyboardInterrupt:
            print("Waiting for the active check to finish; no process was terminated", flush=True)
    receipt["exit_code"] = code
    receipt["inputs_unchanged"] = all(sha256(path) == original_hashes[str(path)]
                                      for path in tracked)
    receipt_path.write_text(json.dumps(receipt, indent=2) + "\n")
    if not receipt["inputs_unchanged"]:
        raise RuntimeError("Verification launcher, audit, or checker changed during execution")
    return code


if __name__ == "__main__":
    raise SystemExit(main())
