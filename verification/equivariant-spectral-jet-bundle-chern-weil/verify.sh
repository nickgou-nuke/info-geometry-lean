#!/usr/bin/env bash
# Verification script for Equivariant Spectral Jet Bundle Chern-Weil integration.
# Executes from any working directory by resolving repository root and using serialized locks.
set -euo pipefail

script_dir="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"
repo_root="$(cd "$script_dir/../.." && pwd)"
audit="$script_dir/Audit.lean"
check_py="$script_dir/check_model.py"
expected_log="$script_dir/model.log"
out="${1:-$repo_root/logs/verification-spectral-jet-bundle}"

mkdir -p "$out"
cd "$repo_root"

lean_files=(
  "lean/InfoGeometry/Canonical/EquivariantSpectralJetBundleChernWeil.lean"
  "lean/InfoGeometry/Canonical/ProjectorChernWeilBianchi.lean"
  "lean/InfoGeometry/Canonical/CoarseGrainedOrbitFibration.lean"
  "lean/InfoGeometry/Physics/SpectralJetRankWallExample.lean"
  "verification/equivariant-spectral-jet-bundle-chern-weil/Audit.lean"
)

modules=(
  "InfoGeometry.Canonical.EquivariantSpectralJetBundleChernWeil"
  "InfoGeometry.Canonical.ProjectorChernWeilBianchi"
  "InfoGeometry.Canonical.CoarseGrainedOrbitFibration"
  "InfoGeometry.Physics.SpectralJetRankWallExample"
)

# 1. Exact rational rank-wall, curvature/Bianchi and degenerate-density split witness check
python3 "$check_py" 2>&1 | tee "$out/model.log"
if [ -f "$expected_log" ]; then
  diff -u "$expected_log" "$out/model.log"
fi

# 2. OpenGauss static trap screener (strict: errors + warnings)
python3 tools/infra/opengauss_screener.py --strict "${lean_files[@]}" 2>&1 | tee "$out/opengauss.log"

# 3. Axiom / sorry / admit gap audit
python3 tools/infra/axiom_audit.py --fail-on-gaps "${lean_files[@]}" 2>&1 | tee "$out/axiom_audit.log"

# 4. Proof-proxy staged gate (strict) across owned Lean files
python3 tools/quality/proof_proxy_staged_gate.py --strict "${lean_files[@]}" 2>&1 | tee "$out/staged_gate.log"

# 5. Serialized Lake builds for all 4 modules
for mod in "${modules[@]}"; do
  python3 tools/infra/run_locked_lake_build.py --wait-for-build-lock "$mod" 2>&1 | tee "$out/$mod.log"
done

# 6. Serialized Lean check on each module file (0 errors & 0 warnings)
: > "$out/lean_files.log"
for f in "${lean_files[@]:0:4}"; do
  base="$(basename "$f" .lean)"
  python3 tools/infra/run_locked_lean.py --wait-for-build-lock "$f" 2>&1 | tee "$out/lean_${base}.log" | tee -a "$out/lean_files.log"
  if grep -qE '(^|: )(warning|error):' "$out/lean_${base}.log"; then
    echo "ERROR: Lean warning or error detected in $f (see $out/lean_${base}.log)" >&2
    exit 1
  fi
done

# 7. Serialized Lean check on Audit.lean (103 declaration audit targets)
python3 tools/infra/run_locked_lean.py --wait-for-build-lock "$audit" 2>&1 | tee "$out/axioms.log"

# Verify zero errors, zero sorryAx, only standard axioms, and all 103 axiom reports
python3 - "$out/axioms.log" <<'PY'
import re
import sys

log_path = sys.argv[1]
text = open(log_path, encoding="utf-8").read()

if "sorryAx" in text:
    print("ERROR: sorryAx detected in axioms.log", file=sys.stderr)
    sys.exit(1)

if re.search(r"(^|: )(error|warning):", text, re.MULTILINE):
    print("ERROR: Lean error or warning detected in axioms.log", file=sys.stderr)
    sys.exit(1)

allowed = {"propext", "Classical.choice", "Quot.sound"}
pattern = re.compile(
    r"'([^']+)'\s+(?:depends on axioms:\s*\[([^\]]*)\]|does not depend on any axioms)",
    re.DOTALL,
)
matches = pattern.findall(text)
for decl, raw_axioms in matches:
    if raw_axioms:
        axioms = {a.strip() for a in raw_axioms.split(",") if a.strip()}
        bad = axioms - allowed
        if bad:
            print(f"ERROR: Non-standard axioms {sorted(bad)} on {decl}", file=sys.stderr)
            sys.exit(1)

if len(matches) != 103:
    print(f"ERROR: Expected 103 #print axioms outputs, got {len(matches)}", file=sys.stderr)
    sys.exit(1)

print(f"Verified all {len(matches)} #print axioms targets use only standard axioms.")
PY
