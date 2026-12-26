#!/usr/bin/env bash
set -euo pipefail
audit="$(realpath "$(dirname "$0")/Audit.lean")"
out="${1:-verification-souriau-weyl}"
mkdir -p "$out"
for mod in Canonical.SouriauWeylEntropodynamics Canonical.EntropodynamicThreeWaySplit Canonical.WeylBerezinianCharacter; do
  python3 tools/infra/run_locked_lake_build.py --wait-for-build-lock "InfoGeometry.$mod" 2>&1 | tee "$out/$mod.log"
done
python3 tools/infra/run_locked_lean.py "$audit" 2>&1 | tee "$out/axioms.log"
if grep -q sorryAx "$out/axioms.log"; then exit 1; fi
if [[ "${VERIFY_OPTIONAL:-0}" == 1 ]]; then
  python3 tools/infra/run_locked_lake_build.py --wait-for-build-lock InfoGeometry.Physics.SouriauWeylArithmeticGibbsBridge 2>&1 | tee "$out/optional.log"
  python3 tools/infra/run_locked_lean.py "$(dirname "$audit")/OptionalAudit.lean" 2>&1 | tee "$out/optional-axioms.log"
  if grep -q sorryAx "$out/optional-axioms.log"; then exit 1; fi
fi
