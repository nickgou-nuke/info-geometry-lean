#!/usr/bin/env bash
set -euo pipefail
# From the repository root: lake env bash scripts/verify_mannheim.sh
root="$(pwd)"
tmp="$(mktemp -d)"
trap 'rm -rf "$tmp"' EXIT
mkdir -p "$tmp/InfoGeometry/Conformal" "$tmp/InfoGeometry/Krein"
export LEAN_PATH="$tmp:$root/lean:${LEAN_PATH:-}"
for module in Conformal/WeylDensityScaling Conformal/DiracMassShellFactorization Krein/JordanPositiveMetricObstruction; do
  lean -o "$tmp/InfoGeometry/$module.olean" "lean/InfoGeometry/$module.lean"
done
lean tests/MannheimAudit.lean
