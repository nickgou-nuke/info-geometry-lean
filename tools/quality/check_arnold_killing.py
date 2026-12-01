#!/usr/bin/env python3
"""Compile the Arnold/Killing source closure and validate its three native audits.

This selects owners for the maintained locked checker; it does not replace
Lean, substitute dependencies, or certify the repository-wide aggregation.
"""
from __future__ import annotations

import argparse
import json
from pathlib import Path
import subprocess
import sys
import tempfile

from check_operator_geometry import validate_audit_output


OWNERS = [
    "InfoGeometry.Canonical.ArnoldBeltramiSmoothFlow",
    "InfoGeometry.Canonical.ArnoldDensityContactDeclarationAudit",
    "InfoGeometry.Canonical.ArnoldInformationGeometry",
    "InfoGeometry.Canonical.ArnoldSDiffFlowErlangenAudit",
    "InfoGeometry.Canonical.ArnoldSDiffFlowErlangenClosure",
    "InfoGeometry.Canonical.FlowConjugation",
    "InfoGeometry.Canonical.FlowErlangenClosure",
    "InfoGeometry.Canonical.SmoothVectorFieldPushforward",
    "InfoGeometry.OperatorAlgebra.OperatorInvariantErlangenClosure",
    "InfoGeometry.OperatorAlgebra.OperatorKillingErlangenAudit",
    "InfoGeometry.OperatorAlgebra.OperatorKillingErlangenBridge",
    "InfoGeometry.OperatorAlgebra.OperatorKillingExponential",
    "InfoGeometry.OperatorAlgebra.OperatorialKillingLieClosure",
    "InfoGeometry.OperatorAlgebra.RealMatrixKillingErlangen",
    "InfoGeometry.Projective.ExpectationRatioMetric",
    "InfoGeometry.Canonical.FiniteFisherRaoSquareRoot",
    "InfoGeometry.Analysis.FiniteMatrixJacobiDerivative",
    "InfoGeometry.Quantum.OperatorTraceShapeDecomposition",
]

AUDITS = {
    "InfoGeometry.Canonical.ArnoldSDiffFlowErlangenAudit": [
        "InfoGeometry.Canonical.ArnoldBeltramiSmoothFlow",
        "InfoGeometry.Canonical.FlowConjugation",
        "InfoGeometry.Canonical.FlowErlangenClosure",
        "InfoGeometry.Canonical.SmoothVectorFieldPushforward",
        "InfoGeometry.Canonical.ArnoldSDiffFlowErlangenClosure",
    ],
    "InfoGeometry.OperatorAlgebra.OperatorKillingErlangenAudit": [
        "InfoGeometry.Canonical.FlowErlangenClosure",
        "InfoGeometry.OperatorAlgebra.OperatorialKillingLieClosure",
        "InfoGeometry.OperatorAlgebra.OperatorInvariantErlangenClosure",
        "InfoGeometry.OperatorAlgebra.OperatorKillingExponential",
        "InfoGeometry.OperatorAlgebra.RealMatrixKillingErlangen",
        "InfoGeometry.OperatorAlgebra.OperatorKillingErlangenBridge",
    ],
    "InfoGeometry.Canonical.ArnoldDensityContactDeclarationAudit": [
        "InfoGeometry.Quantum.DualFlatKreinGraph",
        "InfoGeometry.Canonical.ArnoldBeltramiFlow",
        "InfoGeometry.Canonical.ArnoldBeltramiCotangentTransport",
        "InfoGeometry.Canonical.SmoothVolumePreservingGroup",
        "InfoGeometry.Canonical.ArnoldBeltramiVolume",
        "InfoGeometry.Canonical.FiniteFisherRaoSquareRoot",
        "InfoGeometry.Projective.ExpectationRatioMetric",
        "InfoGeometry.Analysis.FiniteMatrixJacobiDerivative",
        "InfoGeometry.Quantum.OperatorTraceShapeDecomposition",
        "InfoGeometry.Canonical.SmoothDiffeomorphismDensityOrbit",
        "InfoGeometry.Canonical.ArnoldBeltramiContact",
        "InfoGeometry.Canonical.KLScaleItakuraSaito",
        "InfoGeometry.Quantum.CotangentVolumeCharacters",
        "InfoGeometry.Canonical.ArnoldBeltramiVolumeCharacters",
        "InfoGeometry.Projective.FisherRaoRadialShape",
        "InfoGeometry.Geometry.RealMatrixFisherRadial",
        "InfoGeometry.Canonical.ArnoldBeltramiSmoothFlow",
    ],
}


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--mathlib", type=Path, required=True)
    parser.add_argument("--lean", default="lean")
    parser.add_argument("--work-dir", type=Path, required=True)
    parser.add_argument("--base-ref", required=True)
    parser.add_argument("--incremental", action="store_true")
    args = parser.parse_args()
    root = Path(__file__).resolve().parents[2]
    work = args.work_dir.resolve()
    work.mkdir(parents=True, exist_ok=True)
    summary_path = work / "arnold-killing-summary.json"
    summary_path.unlink(missing_ok=True)
    command = [
        sys.executable, str(root / "tools/quality/check_operator_geometry.py"),
        "--repo", str(root), "--mathlib", str(args.mathlib.resolve()),
        "--lean", args.lean, "--base-ref", args.base_ref,
        "--owner-warnings-as-errors",
    ]
    for owner in OWNERS:
        command.extend(["--owner", owner])

    # A modified prerequisite must be rejected before Lean or the lock is used.
    # The comment changes its Git blob without changing its mathematical type.
    dependency = "InfoGeometry.Canonical.ArnoldBeltramiFlow"
    relative = Path("lean", *dependency.split(".")).with_suffix(".lean")
    with tempfile.TemporaryDirectory(prefix="arnold-killing-negative-") as temp:
        overlay = Path(temp) / "overlay"
        changed = overlay / relative
        changed.parent.mkdir(parents=True)
        changed.write_bytes((root / relative).read_bytes() + b"\n-- baseline negative control\n")
        rejected = subprocess.run(
            [*command, "--overlay", str(overlay), "--work-dir", str(Path(temp) / "check")],
            cwd=root, text=True, stdout=subprocess.PIPE, stderr=subprocess.STDOUT,
        )
        (work / "changed-dependency-negative-control.log").write_text(rejected.stdout)
        if (rejected.returncode == 0
                or "Dependency differs from baseline: " + dependency not in rejected.stdout
                or "Waiting for the shared repository build lock" in rejected.stdout):
            raise RuntimeError("The changed-dependency negative control did not reject as expected")
    print("PASS: changed prerequisite rejected before native compilation", flush=True)

    command.extend(["--work-dir", str(work)])
    if args.incremental:
        command.append("--incremental")
    subprocess.run(command, cwd=root, check=True)
    result = json.loads((work / "result.json").read_text())
    if result["status"] != "PASS" or result["compiled_owners"] != OWNERS:
        raise RuntimeError("Unexpected source-check scope")
    summaries = {}
    for module, owners in AUDITS.items():
        output = (work / (module + ".log")).read_text()
        summaries[module] = validate_audit_output(output, owners)
    summary = {
        "status": "PASS",
        "scope": result["scope"],
        "compiled_modules": len(result["compile_order"]),
        "owners": OWNERS,
        "changed_dependency_negative_control": "PASS",
        "audits": summaries,
        "source_manifest": "source-manifest.json",
    }
    summary_path.write_text(json.dumps(summary, indent=2) + "\n")
    print(json.dumps(summary), flush=True)


if __name__ == "__main__":
    main()
