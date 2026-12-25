#!/usr/bin/env bash
set -euo pipefail
# Run from the repository root with: lake env bash scripts/verify_topological_symmetry.sh
root="$(pwd)"
tmp="$(mktemp -d)"
trap 'rm -rf "$tmp"' EXIT
mkdir -p "$tmp/InfoGeometry/Algebra"
export LEAN_PATH="$tmp:$root/lean:${LEAN_PATH:-}"
for module in TopologicalSymmetryAssociator TopologicalSymmetryExtension TopologicalSymmetryFusion; do
  lean -o "$tmp/InfoGeometry/Algebra/$module.olean" "lean/InfoGeometry/Algebra/$module.lean"
done
lean tests/TopologicalSymmetryAudit.lean
