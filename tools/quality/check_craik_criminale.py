#!/usr/bin/env python3
"""Check the exact real Craik–Criminale operator and ODE source closure.

Reuse the maintained source-copy, dependency-pin, shared-lock, strict Lean,
declaration-wide axiom-audit and isolated native Lake verification pipeline.
This scoped check does not replace the root publication gate.
"""
from pathlib import Path
import sys

ROOT = Path(__file__).resolve().parents[2]
sys.path.insert(0, str(ROOT))
from tools.quality import check_lie_jordan_geometry as checker

checker.TARGETS = [
    'InfoGeometry.Analysis.RankOneTrace',
    'InfoGeometry.Analysis.CraikCriminaleDynamics',
    'InfoGeometry.Analysis.CraikCriminaleShear',
]
if __name__ == '__main__':
    raise SystemExit(checker.main())
