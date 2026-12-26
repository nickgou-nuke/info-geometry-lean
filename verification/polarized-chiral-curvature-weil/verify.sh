#!/usr/bin/env bash
# Verification script for Polarized Chiral Curvature–Weil Positive Realization.
# Executes in repository root using the serialized build/elaboration locks.
set -euo pipefail

script_dir="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"
repo_root="$(cd "$script_dir/../.." && pwd)"
audit="$script_dir/Audit.lean"
check_py="$script_dir/check_example.py"
out="${1:-$repo_root/logs/verification-polarized}"

mkdir -p "$out"
cd "$repo_root"

lean_files=(
  "lean/InfoGeometry/Physics/ChiralHodgeDiracDrazinBerezinianBridge.lean"
  "lean/InfoGeometry/Physics/ChiralHodgeDrazinBerezinianLocalIndex.lean"
  "lean/InfoGeometry/Physics/ChiralHodgeDrazinBerezinianJetExample.lean"
  "lean/InfoGeometry/Physics/PolarizedChiralCurvatureGram.lean"
  "lean/InfoGeometry/Physics/OperatorWeightedWeilPositivity.lean"
  "lean/InfoGeometry/Physics/KleinPinPolarizedWeilDescent.lean"
  "lean/InfoGeometry/Canonical/PolarizedChiralCurvatureWeilBridge.lean"
  "verification/polarized-chiral-curvature-weil/Audit.lean"
  "tests/PolarizedChiralCurvatureWeilAcceptanceTests.lean"
)

modules=(
  "InfoGeometry.Physics.ChiralHodgeDiracDrazinBerezinianBridge"
  "InfoGeometry.Physics.ChiralHodgeDrazinBerezinianLocalIndex"
  "InfoGeometry.Physics.ChiralHodgeDrazinBerezinianJetExample"
  "InfoGeometry.Physics.PolarizedChiralCurvatureGram"
  "InfoGeometry.Physics.OperatorWeightedWeilPositivity"
  "InfoGeometry.Physics.KleinPinPolarizedWeilDescent"
  "InfoGeometry.Canonical.PolarizedChiralCurvatureWeilBridge"
  "PolarizedChiralCurvatureWeilAcceptanceTests"
)

# 1. Exact integer/rational finite 5D Jordan-Dirac witness check
python3 "$check_py" 2>&1 | tee "$out/example.log"

# 2. OpenGauss static trap screener (strict: errors + warnings)
python3 tools/infra/opengauss_screener.py --strict "${lean_files[@]}" 2>&1 | tee "$out/opengauss.log"

# 3. Proof-proxy staged gate (strict) across owned Lean files
python3 tools/quality/proof_proxy_staged_gate.py --strict "${lean_files[@]}" 2>&1 | tee "$out/staged_gate.log"

# 4. Serialized Lake builds (without --wfail so upstream replay warnings do not fail)
for mod in "${modules[@]}"; do
  python3 tools/infra/run_locked_lake_build.py --wait-for-build-lock "$mod" 2>&1 | tee "$out/$mod.log"
done

# 5. Serialized Lean check on each owned file (0 errors & 0 warnings in our files)
: > "$out/lean_files.log"
for f in "${lean_files[@]}"; do
  base="$(basename "$f" .lean)"
  python3 tools/infra/run_locked_lean.py --wait-for-build-lock "$f" 2>&1 | tee "$out/lean_${base}.log" | tee -a "$out/lean_files.log"
  if grep -qE '(^|: )warning:' "$out/lean_${base}.log"; then
    echo "ERROR: Lean warning detected in $f (see $out/lean_${base}.log)" >&2
    exit 1
  fi
done

# 6. Serialized Lean axiom audit
python3 tools/infra/run_locked_lean.py --wait-for-build-lock "$audit" 2>&1 | tee "$out/axioms.log"

if grep -q 'sorryAx' "$out/axioms.log"; then
  echo "ERROR: sorryAx detected in $out/axioms.log" >&2
  exit 1
fi
