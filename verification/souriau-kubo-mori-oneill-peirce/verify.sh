#!/usr/bin/env bash
set -euo pipefail
script_dir="$(cd "$(dirname "$0")" && pwd)"
repo_root="$(cd "$script_dir/../.." && pwd)"
audit="$script_dir/Audit.lean"
out="${1:-${TMPDIR:-/tmp}/verification-oneill-peirce}"
mkdir -p "$out"
cd "$repo_root"
python3 "$script_dir/check_model.py" 2>&1 | tee "$out/model.log"
for mod in Canonical.OneillMetricReduction Canonical.OneillPeirceCurvature Canonical.SouriauBKMPeirceReduction Canonical.EquivariantOneillBerezinian Physics.OneillHeisenbergExample; do
  python3 tools/infra/run_locked_lake_build.py --wait-for-build-lock "InfoGeometry.$mod" 2>&1 | tee "$out/$mod.log"
done
python3 tools/infra/run_locked_lean.py --wait-for-build-lock "$audit" 2>&1 | tee "$out/axioms.log"
if grep -q sorryAx "$out/axioms.log"; then exit 1; fi
if [[ "${VERIFY_OPTIONAL:-0}" == 1 ]]; then
  python3 tools/infra/run_locked_lake_build.py --wait-for-build-lock InfoGeometry.Physics.OneillKleinPinDrazinBridge 2>&1 | tee "$out/optional.log"
  python3 tools/infra/run_locked_lean.py --wait-for-build-lock "$script_dir/OptionalAudit.lean" 2>&1 | tee "$out/optional-axioms.log"
  if grep -q sorryAx "$out/optional-axioms.log"; then exit 1; fi
fi
