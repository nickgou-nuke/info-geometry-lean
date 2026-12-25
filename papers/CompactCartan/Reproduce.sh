#!/usr/bin/env bash
# Run from the repository root with a matching Mathlib checkout and compiled native imports.
set -euo pipefail
: "${MATHLIB_ROOT:?Set MATHLIB_ROOT to the clean, pinned Mathlib checkout}"
: "${CHECK_OUTPUT:?Set CHECK_OUTPUT to an isolated directory outside the repository}"
LEAN_BIN="${LEAN_BIN:-lean}"
ps -eo comm | grep -E '^(lake|lean|leanc)$' || true
python3 tools/quality/check_clifford_dirac.py \
  --mathlib-root "$MATHLIB_ROOT" --lean "$LEAN_BIN" --output "$CHECK_OUTPUT" \
  --incremental \
  --target InfoGeometry.Lie.CompactZornLie \
  --target InfoGeometry.Lie.CompactZornGeometry \
  --target InfoGeometry.Lie.CompactZornCohomology \
  --target InfoGeometry.Lie.CompactZornQuaternion \
  --target InfoGeometry.Lie.CompactZornForms \
  --target InfoGeometry.Lie.CompactZornSpinDynamics \
  --target InfoGeometry.Lie.CompactZornObstruction \
  --target InfoGeometry.OperatorAlgebra.PeirceSpine.Basic
