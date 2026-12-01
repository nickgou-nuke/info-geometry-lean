#!/usr/bin/env python3
"""Compile and audit the native negative-Clifford, compact, and metric bridge.

Uses the maintained exact-source checker and the shared repository build lock.
The repository compiler and Mathlib pins remain authoritative.
"""
from __future__ import annotations

import argparse
from pathlib import Path
import subprocess
import sys

OWNERS = [
    'InfoGeometry.Clifford.NegativeCliffordForm',
    'InfoGeometry.Clifford.Cl55NegativeFiveEmbedding',
    'InfoGeometry.Clifford.CliffordExtensiveRotorsAndBiquaternions',
    'InfoGeometry.Clifford.Cl55GlobalSheetParaMetricBridge',
    'InfoGeometry.Clifford.Cl55NegativeFiveCentralPhase',
    'InfoGeometry.Canonical.Cl55CompactNegativeLieSector',
    'InfoGeometry.Canonical.Cl55CompactOrthogonalEquiv',
    'InfoGeometry.Clifford.Cl55NegativeFiveWittBridge',
    'InfoGeometry.Clifford.Cl55PinMetriplecticFactorization',
    'InfoGeometry.Clifford.Cl55NegativeVolumeGradeReversal',
    'InfoGeometry.Canonical.OperatorErlangenFixedPoints',
    'InfoGeometry.Clifford.Cl55WittPinAlgebraLemmas',
    'InfoGeometry.OperatorAlgebra.FiveGradedInformationLedger',
    'InfoGeometry.OperatorAlgebra.GradeActionInterface',
    'InfoGeometry.Thermo.GenericMetriplecticFlow',
]


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--mathlib", type=Path, required=True)
    parser.add_argument("--lean", default="lean")
    parser.add_argument("--work-dir", type=Path, required=True)
    parser.add_argument("--base-ref", required=True)
    parser.add_argument("--incremental", action="store_true")
    args = parser.parse_args()
    root = Path(__file__).resolve().parents[2]
    command = [sys.executable, str(root / "tools/quality/check_operator_geometry.py"),
               "--repo", str(root), "--mathlib", str(args.mathlib.resolve()),
               "--lean", args.lean, "--work-dir", str(args.work_dir.resolve()),
               "--base-ref", args.base_ref, "--owner-warnings-as-errors", "--audit",
               "--audit-source", str(root / "lean/InfoGeometry/Clifford/Cl55NegativePhaseDeclarationAudit.lean")]
    for owner in OWNERS:
        command.extend(["--owner", owner])
    if args.incremental:
        command.append("--incremental")
    subprocess.run(command, cwd=root, check=True)


if __name__ == "__main__":
    main()
