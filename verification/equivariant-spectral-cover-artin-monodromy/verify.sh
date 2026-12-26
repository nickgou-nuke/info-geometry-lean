#!/usr/bin/env bash
set -euo pipefail
audit="$(realpath "$(dirname "$0")/Audit.lean")"
out="${1:-verification-spectral-monodromy}"
mkdir -p "$out"
for mod in Canonical.EquivariantSpectralCover Canonical.CharacteristicSpectralCover Canonical.ArtinSpectralMonodromy Canonical.BerezinianHolonomyTransport Canonical.DrazinMonodromyCurvature Canonical.EquivariantWeilTransport Physics.SpectralCoverWeilCorrespondence Physics.MonodromyWeilCounterexample; do
  python3 tools/infra/run_locked_lake_build.py --wait-for-build-lock "InfoGeometry.$mod" 2>&1 | tee "$out/$mod.log"
done
python3 tools/infra/run_locked_lean.py "$audit" 2>&1 | tee "$out/axioms.log"
if grep -q sorryAx "$out/axioms.log"; then exit 1; fi
