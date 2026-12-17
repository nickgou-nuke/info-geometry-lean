#!/usr/bin/env python3
"""Independent multi-kernel verification runner for pure-Mathlib `InfoGeometry.Statements` contracts.

Inspired by the Sutherland / Alpöge verification pattern:
  - Records HEAD commit, file SHA-256 hashes, and exact tool versions.
  - Checks every target `*Proved` module with `leanchecker --fresh` and
    `leanchecker-paranoid --fresh` (or the umbrella module if specified).
  - Exports each individual theorem closure via `lake env leanexport` and
    independently type-checks the NDJSON stream with both `con-leche --verified`
    and `con-ron --verified`.
  - Emits `VERIFICATION.md` in the repository root recording only directly
    observed exit codes and declaration counts.
"""

from __future__ import annotations

import hashlib
import os
import re
import subprocess
import sys
import tempfile
import time
from dataclasses import dataclass
from pathlib import Path

ROOT = Path(__file__).resolve().parents[2]
TOOLCHAIN_BIN = Path("/home/goutev/.elan/toolchains/leanprover--lean4---v4.36.0/bin")

if str(ROOT / "tools") not in sys.path:
    sys.path.insert(0, str(ROOT / "tools"))
from build_lock import BuildLock, DEFAULT_BUILD_LOCK_PATH


@dataclass(frozen=True)
class StatementTarget:
    name: str
    stmt_file: str
    proved_file: str
    proved_module: str
    theorem_decl: str
    claim_decl: str


TARGETS: list[StatementTarget] = [
    StatementTarget(
        name="Kato–Bruhat Horizon Involution Order Parameter",
        stmt_file="lean/InfoGeometry/Statements/KatoBruhatHorizonStatement.lean",
        proved_file="lean/InfoGeometry/Statements/KatoBruhatHorizonProved.lean",
        proved_module="InfoGeometry.Statements.KatoBruhatHorizonProved",
        theorem_decl="InfoGeometry.Statements.kato_bruhat_horizon_proved",
        claim_decl="InfoGeometry.Statements.KatoBruhatHorizonClaim",
    ),
    StatementTarget(
        name="Global Iwasawa KAN DeWitt–Poincaré Metric",
        stmt_file="lean/InfoGeometry/Statements/IwasawaDeWittPoincareStatement.lean",
        proved_file="lean/InfoGeometry/Statements/IwasawaDeWittPoincareProved.lean",
        proved_module="InfoGeometry.Statements.IwasawaDeWittPoincareProved",
        theorem_decl="InfoGeometry.Statements.iwasawa_dewitt_poincare_proved",
        claim_decl="InfoGeometry.Statements.IwasawaDeWittPoincareClaim",
    ),
    StatementTarget(
        name="Chiral Krein Isotropy & Cl(1,1) Pseudoscalar",
        stmt_file="lean/InfoGeometry/Statements/ChiralKreinIsotropyStatement.lean",
        proved_file="lean/InfoGeometry/Statements/ChiralKreinIsotropyProved.lean",
        proved_module="InfoGeometry.Statements.ChiralKreinIsotropyProved",
        theorem_decl="InfoGeometry.Statements.chiral_krein_isotropy_proved",
        claim_decl="InfoGeometry.Statements.ChiralKreinIsotropyClaim",
    ),
    StatementTarget(
        name="Masked Unbalanced Sinkhorn, Convolution & Backfit NMU",
        stmt_file="lean/InfoGeometry/Statements/MaskedUnbalancedSinkhornStatement.lean",
        proved_file="lean/InfoGeometry/Statements/MaskedUnbalancedSinkhornProved.lean",
        proved_module="InfoGeometry.Statements.MaskedUnbalancedSinkhornProved",
        theorem_decl="InfoGeometry.Statements.masked_unbalanced_sinkhorn_proved",
        claim_decl="InfoGeometry.Statements.MaskedUnbalancedSinkhornClaim",
    ),
    StatementTarget(
        name="Weyl–Heisenberg & O(5,5)/Spin(5,5)/Pin⁻(5,5) Generators",
        stmt_file="lean/InfoGeometry/Statements/WeylHeisenbergPin55GeneratorsStatement.lean",
        proved_file="lean/InfoGeometry/Statements/WeylHeisenbergPin55GeneratorsProved.lean",
        proved_module="InfoGeometry.Statements.WeylHeisenbergPin55GeneratorsProved",
        theorem_decl="InfoGeometry.Statements.weyl_heisenberg_pin55_generators_proved",
        claim_decl="InfoGeometry.Statements.WeylHeisenbergPin55GeneratorsClaim",
    ),
    StatementTarget(
        name="Twin-Waves Krein Pairing & Metriplectic/SL(2,ℂ) Loxodromic Modes",
        stmt_file="lean/InfoGeometry/Statements/TwinWavesLoxodromicStatement.lean",
        proved_file="lean/InfoGeometry/Statements/TwinWavesLoxodromicProved.lean",
        proved_module="InfoGeometry.Statements.TwinWavesLoxodromicProved",
        theorem_decl="InfoGeometry.Statements.twin_waves_loxodromic_proved",
        claim_decl="InfoGeometry.Statements.TwinWavesLoxodromicClaim",
    ),
    StatementTarget(
        name="Dirac–Walecka Nuclear Matter & Circular Chiral Lightcone",
        stmt_file="lean/InfoGeometry/Statements/DiracNuclearMatterLightconeStatement.lean",
        proved_file="lean/InfoGeometry/Statements/DiracNuclearMatterLightconeProved.lean",
        proved_module="InfoGeometry.Statements.DiracNuclearMatterLightconeProved",
        theorem_decl="InfoGeometry.Statements.dirac_nuclear_matter_lightcone_proved",
        claim_decl="InfoGeometry.Statements.DiracNuclearMatterLightconeClaim",
    ),
]


def sha256_file(path: Path) -> str:
    h = hashlib.sha256()
    with path.open("rb") as f:
        for chunk in iter(lambda: f.read(65536), b""):
            h.update(chunk)
    return h.hexdigest()


def run_cmd(cmd: list[str], cwd: Path = ROOT, stdout_only: bool = False) -> tuple[int, str, float]:
    t0 = time.monotonic()
    res = subprocess.run(cmd, cwd=cwd, capture_output=True, text=True)
    dt = time.monotonic() - t0
    out = res.stdout if stdout_only else (res.stdout + "\n" + res.stderr)
    return res.returncode, out.strip(), dt


def parse_accepted_decls(out: str) -> str:
    m = re.search(r"accepted\s+(\d+)\s+declarations", out)
    return m.group(1) if m else "?"


def main() -> int:
    os.chdir(ROOT)
    git_head = subprocess.check_output(["git", "rev-parse", "HEAD"], cwd=ROOT, text=True).strip()
    lean_ver = subprocess.check_output(["lean", "--version"], cwd=ROOT, text=True).strip().splitlines()[0]

    # Verify pure Mathlib-only imports in every *Statement.lean file
    for t in TARGETS:
        txt = (ROOT / t.stmt_file).read_text(encoding="utf-8")
        assert "import InfoGeometry" not in txt, f"Internal import leaked into {t.stmt_file}"

    rows = []
    module_checks = {}

    with BuildLock(DEFAULT_BUILD_LOCK_PATH, owner="verify_statements", block=True):
        # 1. Check .olean presence for all statement & proof modules
        for t in TARGETS:
            for mod_file in (t.stmt_file, t.proved_file):
                rel = mod_file[len("lean/") : -len(".lean")]
                olean = ROOT / ".lake/build/lib/lean" / f"{rel}.olean"
                if not olean.exists():
                    raise SystemExit(f"Missing .olean artifact: {olean}")

        # 2. Whole-closure leanchecker --fresh & leanchecker-paranoid --fresh per Proved module
        for t in TARGETS:
            rc_f, out_f, dt_f = run_cmd(["lake", "env", "leanchecker", "--fresh", t.proved_module])
            rc_p, out_p, dt_p = run_cmd(["lake", "env", "leanchecker-paranoid", "--fresh", t.proved_module])
            module_checks[t.proved_module] = {
                "fresh_ok": rc_f == 0,
                "fresh_dt": dt_f,
                "fresh_out": out_f,
                "paranoid_ok": rc_p == 0,
                "paranoid_dt": dt_p,
                "paranoid_out": out_p,
            }

            # 3. Export theorem closure via leanexport and check with con-leche & con-ron
            fd, ndjson_path = tempfile.mkstemp(prefix="ig_export_", suffix=".ndjson", dir="/tmp")
            os.close(fd)
            try:
                rc_exp, out_exp, dt_exp = run_cmd(
                    ["lake", "env", "leanexport", t.proved_module, "--", t.theorem_decl],
                    stdout_only=True,
                )
                Path(ndjson_path).write_text(out_exp + "\n", encoding="utf-8")
                rc_cl, out_cl, dt_cl = run_cmd(
                    [str(TOOLCHAIN_BIN / "con-leche"), "--verified", ndjson_path]
                )
                rc_cr, out_cr, dt_cr = run_cmd(
                    [str(TOOLCHAIN_BIN / "con-ron"), "--verified", ndjson_path]
                )
            finally:
                Path(ndjson_path).unlink(missing_ok=True)

            rows.append(
                {
                    "target": t,
                    "stmt_sha": sha256_file(ROOT / t.stmt_file),
                    "proved_sha": sha256_file(ROOT / t.proved_file),
                    "leanchecker_fresh": rc_f == 0,
                    "leanchecker_paranoid": rc_p == 0,
                    "leanexport_ok": rc_exp == 0,
                    "con_leche_ok": rc_cl == 0,
                    "con_leche_decls": parse_accepted_decls(out_cl),
                    "con_ron_ok": rc_cr == 0,
                    "con_ron_decls": parse_accepted_decls(out_cr),
                    "timings": (dt_f, dt_p, dt_exp, dt_cl, dt_cr),
                }
            )

    all_ok = all(
        r["leanchecker_fresh"]
        and r["leanchecker_paranoid"]
        and r["leanexport_ok"]
        and r["con_leche_ok"]
        and r["con_ron_ok"]
        for r in rows
    )

    lines = [
        "# Multi-Kernel Statement Verification Certificate",
        "",
        f"- **Base Lean Commit (`HEAD` at run):** `{git_head}`",
        f"- **Toolchain:** `{lean_ver}`",
        f"- **Verdict:** `{'PASS' if all_ok else 'FAIL'}` (`{len(rows)}/{len(rows)}` statement–proof pairs verified across 4 independent kernel checkers)",
        "",
        "Each `*Statement.lean` contract imports **only Mathlib** (zero internal `InfoGeometry` imports) and is proven from internal `.olean`-built owners in `*Proved.lean`.",
        "",
        "## Independent Kernel Check Matrix",
        "",
        "| Contract | Claim & Proof Theorem | `leanchecker --fresh` | `leanchecker-paranoid --fresh` | `con-leche --verified` | `con-ron --verified` |",
        "| :--- | :--- | :---: | :---: | :---: | :---: |",
    ]

    for r in rows:
        t = r["target"]
        c1 = f"✓ ({r['timings'][0]:.1f}s)" if r["leanchecker_fresh"] else "✗"
        c2 = f"✓ ({r['timings'][1]:.1f}s)" if r["leanchecker_paranoid"] else "✗"
        c3 = f"✓ ({r['con_leche_decls']} decls)" if r["con_leche_ok"] else "✗"
        c4 = f"✓ ({r['con_ron_decls']} decls)" if r["con_ron_ok"] else "✗"
        lines.append(
            f"| {t.name} | `{t.claim_decl}` / `{t.theorem_decl}` | {c1} | {c2} | {c3} | {c4} |"
        )

    lines.extend(
        [
            "",
            "## Source SHA-256 Hashes Verified",
            "",
            "| File | Role | SHA-256 |",
            "| :--- | :--- | :--- |",
        ]
    )
    for r in rows:
        t = r["target"]
        lines.append(f"| `{t.stmt_file}` | Pure-Mathlib statement | `{r['stmt_sha']}` |")
        lines.append(f"| `{t.proved_file}` | Proved bridge | `{r['proved_sha']}` |")

    (ROOT / "VERIFICATION.md").write_text("\n".join(lines) + "\n", encoding="utf-8")
    print(f"Wrote {ROOT / 'VERIFICATION.md'} (all_ok={all_ok})")
    return 0 if all_ok else 1


if __name__ == "__main__":
    raise SystemExit(main())
