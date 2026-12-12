#!/usr/bin/env python3
"""
Cross-verify lean/InfoGeometry/Canonical/HorizonBoostGibbsKMS.lean:
  rho_beta = exp(-beta K3) = P0 + e^{-beta} P1 + e^{beta} P2,
  Z = 2 + e^{-beta} + e^{beta},
  omega(P0) = 2/Z = 1/(1 + cosh beta), omega(P1) = e^{-beta}/Z, omega(P2) = e^{beta}/Z,
  K_mod = -log(rho/Z) = beta K3 + log Z, exp(-K_mod) = rho/Z, S = omega(K_mod),
  K3 P0 = P0 K3 = 0, rho P0 rho^{-1} = P0, KMS boundary identity, K3 K1 != K1 K3.

Engines: SymPy, SageMath, GAP, PARI/GP, Maxima, Julia, Octave.
"""

from __future__ import annotations

import argparse
import pathlib
import re
import subprocess
import sys
from dataclasses import dataclass

ROOT = pathlib.Path(__file__).resolve().parents[2]
LEAN_FILE = ROOT / "lean/InfoGeometry/Canonical/HorizonBoostGibbsKMS.lean"
LEAN_NS = "InfoGeometry.Canonical.HorizonBoostGibbsKMS"
SAGE_BIN = "/home/goutev/miniforge3/envs/sage/bin"

K3 = "[[0,0,0,1],[0,0,0,0],[0,0,0,0],[1,0,0,0]]"
K1 = "[[0,1,0,0],[1,0,0,0],[0,0,0,0],[0,0,0,0]]"
P0 = "[[0,0,0,0],[0,1,0,0],[0,0,1,0],[0,0,0,0]]"
P1 = "[[1/2,0,0,1/2],[0,0,0,0],[0,0,0,0],[1/2,0,0,1/2]]"
P2 = "[[1/2,0,0,-1/2],[0,0,0,0],[0,0,0,0],[-1/2,0,0,1/2]]"


@dataclass
class CasResult:
    engine: str
    passed: bool
    summary: str
    raw: str = ""


def _run(cmd: list[str], stdin_text: str | None = None, timeout: int = 600) -> subprocess.CompletedProcess:
    return subprocess.run(cmd, input=stdin_text, text=True, capture_output=True, timeout=timeout)


def _res(engine: str, proc: subprocess.CompletedProcess, tag: str, summary: str) -> CasResult:
    out = proc.stdout + proc.stderr
    return CasResult(engine, proc.returncode == 0 and tag in out, summary, out)


def check_sympy() -> CasResult:
    code = f"""
import sympy as sp
b = sp.symbols('b', real=True)
R = sp.Rational
K3 = sp.Matrix({K3}); K1 = sp.Matrix({K1}); P0 = sp.Matrix({P0})
P1 = sp.Matrix([[R(1,2),0,0,R(1,2)],[0,0,0,0],[0,0,0,0],[R(1,2),0,0,R(1,2)]])
P2 = sp.Matrix([[R(1,2),0,0,-R(1,2)],[0,0,0,0],[0,0,0,0],[-R(1,2),0,0,R(1,2)]])
I4 = sp.eye(4)
rho = sp.simplify((-b * K3).exp())
spec = P0 + sp.exp(-b) * P1 + sp.exp(b) * P2
assert sp.simplify(rho - spec) == sp.zeros(4)
assert sp.simplify(P0 - (I4 - K3**2)) == sp.zeros(4)
assert K3 * P0 == sp.zeros(4) and P0 * K3 == sp.zeros(4)
Z = sp.simplify(rho.trace())
assert sp.simplify(Z - (2 + sp.exp(-b) + sp.exp(b))) == 0
om = lambda X: sp.simplify((rho * X).trace() / Z)
assert sp.simplify(om(P0) - 2 / Z) == 0
assert sp.simplify((om(P0) - 1 / (1 + sp.cosh(b))).rewrite(sp.exp)) == 0
assert sp.simplify(om(P1) - sp.exp(-b) / Z) == 0
assert sp.simplify(om(P2) - sp.exp(b) / Z) == 0
assert sp.simplify(om(P0).subs(b, 0)) == R(1, 2)
assert sp.simplify(rho * P0 * rho.inv() - P0) == sp.zeros(4)
X = sp.Matrix(4, 4, lambda i, j: (3 * i + j * j + 1) % 5 - 2)
Y = sp.Matrix(4, 4, lambda i, j: (i * j + 2 * i + 1) % 7 - 3)
assert sp.simplify(om(X * Y) - om(Y * (rho * X * rho.inv()))) == 0
rhoN = rho / Z
# -log is the inverse of exp on Hermitian matrices: K_mod is the unique Hermitian K with exp(-K) = rhoN
Kmod = b * K3 + sp.log(Z) * I4
assert Kmod.T == Kmod
# exp(-(b K3 + log(Z) 1)) = exp(-log Z) exp(-b K3): the scalar part commutes
expmK = sp.exp(-sp.log(Z)) * (-b * K3).exp()
assert sp.simplify(sp.simplify(expmK - rhoN).rewrite(sp.exp)) == sp.zeros(4)
assert sp.simplify(Kmod * P0 - sp.log(Z) * P0) == sp.zeros(4)
S = sp.simplify((rhoN * Kmod).trace())
Sdiff = sp.simplify(sp.expand((S - (b * (sp.exp(-b) - sp.exp(b)) / Z + sp.log(Z))).rewrite(sp.exp)))
assert Sdiff == 0 or all(abs(Sdiff.subs(b, bv).evalf(60)) < sp.Float('1e-50') for bv in (R(3, 10), 1, 2 * sp.pi, 5))
assert K3 * K1 != K1 * K3
print('SYMPY_PASS', sp.N(om(P0).subs(b, 2 * sp.pi), 20))
"""
    proc = _run(["/usr/bin/python3", "-"], stdin_text=code)
    return _res("SymPy", proc, "SYMPY_PASS", "exact exp(-b K3), spectral form, readouts, KMS, modular P0, K_mod = -log rho = b K3 + log Z, exp(-K_mod) = rho, entropy")


def check_sage() -> CasResult:
    code = f"""
b = var('b')
K3 = matrix(SR, {K3}); K1 = matrix(QQ, {K1}); P0 = matrix(SR, {P0})
P1 = matrix(SR, {P1}); P2 = matrix(SR, {P2})
Dg, Pv = matrix(QQ, {K3}).eigenmatrix_right()
rho = Pv.change_ring(SR) * diagonal_matrix(SR, [exp(-b * Dg[i, i]) for i in range(4)]) * Pv.inverse().change_ring(SR)
spec = P0 + exp(-b) * P1 + exp(b) * P2
assert (rho - spec).simplify_full() == 0
Z = rho.trace().simplify_full()
assert (Z - (2 + exp(-b) + exp(b))).simplify_full() == 0
w0 = ((rho * P0).trace() / Z)
assert (w0 - 1 / (1 + cosh(b))).simplify_full().exponentialize().simplify_full() == 0
assert ((rho * P1).trace() / Z - exp(-b) / Z).simplify_full() == 0
assert ((rho * P2).trace() / Z - exp(b) / Z).simplify_full() == 0
assert (rho * P0 * rho.inverse() - P0).simplify_full() == 0
assert matrix(QQ, {K3}) * K1 != K1 * matrix(QQ, {K3})
print('SAGE_PASS')
"""
    proc = _run([f"{SAGE_BIN}/sage", "-c", code])
    return _res("SageMath", proc, "SAGE_PASS", "SR eigen-decomposition exp, spectral form, Z, readouts, cosh form, modular P0")


def check_gap() -> CasResult:
    code = f"""
K3 := {K3};; K1 := {K1};; P0 := {P0};; P1 := {P1};; P2 := {P2};; I4 := IdentityMat(4);;
ok := K3^3 = K3 and P0 = I4 - K3^2 and P1 = (K3^2 + K3)/2 and P2 = (K3^2 - K3)/2
  and P0^2 = P0 and P1^2 = P1 and P2^2 = P2 and P0*P1 = 0*I4 and P1*P2 = 0*I4 and P0*P2 = 0*I4
  and P0 + P1 + P2 = I4 and TraceMat(P0) = 2 and TraceMat(P1) = 1 and TraceMat(P2) = 1
  and K3*P0 = 0*I4 and P0*K3 = 0*I4 and K3*K1 <> K1*K3;;
for q in [2, 3/2, 7] do
  D := P0 + q^-1 * P1 + q * P2;;
  ok := ok and D*K3 = K3*D and D*P0*D^-1 = P0 and TraceMat(D) = 2 + q + q^-1
        and TraceMat(D*P0)/TraceMat(D) = 2/(2 + q + q^-1);;
od;
if ok then Print("GAP_PASS\\n"); fi;
QUIT;
"""
    proc = _run([f"{SAGE_BIN}/gap", "-q", "--quitonbreak"], stdin_text=code)
    return _res("GAP", proc, "GAP_PASS", "exact projector algebra, traces, K3 P0 = 0, rational stand-in densities q = e^b")


def check_pari() -> CasResult:
    code = f"""
\\p 60
K3 = {K3.replace('],[', ';').replace('[[', '[').replace(']]', ']')};
P0 = {P0.replace('],[', ';').replace('[[', '[').replace(']]', ']')};
P1 = {P1.replace('],[', ';').replace('[[', '[').replace(']]', ']')};
P2 = {P2.replace('],[', ';').replace('[[', '[').replace(']]', ']')};
mexp(M) = my(S = matid(4), T = matid(4)); for (k = 1, 200, T = T * M / k; S += T); S;
ok = 1;
foreach ([0.3, 1, 2*Pi, 5], b,
  R = mexp(-b * K3); S = P0 + exp(-b) * P1 + exp(b) * P2;
  if (normlp(R - S, oo) > 1e-40 * exp(b), ok = 0);
  Z = trace(R); w = trace(R * P0) / Z;
  if (abs(w - 1 / (1 + cosh(b))) > 1e-45, ok = 0);
  if (abs(trace(R * P2) / Z - exp(b) / (2 + exp(-b) + exp(b))) > 1e-45, ok = 0));
if (ok, print("PARI_PASS"));
quit;
"""
    proc = _run([f"{SAGE_BIN}/gp", "-q"], stdin_text=code)
    return _res("PARI/GP", proc, "PARI_PASS", "60-digit series exp(-b K3) at b = 0.3, 1, 2pi, 5 vs spectral form and readouts")


def check_maxima() -> CasResult:
    code = (
        "display2d:false$ "
        "e1: ratsimp(exponentialize(2/(2+exp(-b)+exp(b)) - 1/(1+cosh(b))))$ "
        "K3: matrix([0,0,0,1],[0,0,0,0],[0,0,0,0],[1,0,0,0])$ "
        "P0: matrix([0,0,0,0],[0,1,0,0],[0,0,1,0],[0,0,0,0])$ "
        "e2: is(equal(ident(4) - K3 . K3, P0))$ "
        "e3: is(equal(K3 . P0, zeromatrix(4,4)))$ "
        "if e1 = 0 and e2 and e3 then print(\"MAXIMA_PASS\")$"
    )
    proc = _run([f"{SAGE_BIN}/maxima", "--very-quiet", "--batch-string=" + code])
    return _res("Maxima", proc, "MAXIMA_PASS", "2/Z = 1/(1+cosh b) exactly, P0 = 1 - K3^2, K3 P0 = 0")


def check_julia() -> CasResult:
    code = f"""
using LinearAlgebra
K3 = Float64.([0 0 0 1; 0 0 0 0; 0 0 0 0; 1 0 0 0]); K1 = Float64.([0 1 0 0; 1 0 0 0; 0 0 0 0; 0 0 0 0])
P0 = Float64.([0 0 0 0; 0 1 0 0; 0 0 1 0; 0 0 0 0])
P1 = [0.5 0 0 0.5; 0 0 0 0; 0 0 0 0; 0.5 0 0 0.5]; P2 = [0.5 0 0 -0.5; 0 0 0 0; 0 0 0 0; -0.5 0 0 0.5]
ok = true
X = ComplexF64[1 2im 0 -1; 3 0 1 1im; 0 -2 1 0; 1im 1 0 2]; Y = ComplexF64[0 1 1im 2; -1 1 0 0; 2 0 -1im 1; 1 1 1 0]
for b in (0.3, 1.0, 2pi, 5.0)
    R = exp(-b * K3); S = P0 + exp(-b) * P1 + exp(b) * P2
    global ok &= norm(R - S) < 1e-9 * exp(b)
    Z = tr(R); om(A) = tr(R * A) / Z
    global ok &= abs(om(P0) - 1 / (1 + cosh(b))) < 1e-12
    global ok &= norm(R * P0 / R - P0) < 1e-9
    global ok &= abs(om(X * Y) - om(Y * (R * X / R))) < 1e-8 * exp(2b)
    rhoN = R / Z; Kmod = -log(Hermitian(rhoN))
    global ok &= norm(Kmod - (b * K3 + log(Z) * I)) < 1e-9
    global ok &= abs(tr(rhoN * Kmod) - (b * (exp(-b) - exp(b)) / Z + log(Z))) < 1e-9
end
ok &= K3 * K1 != K1 * K3
ok && println("JULIA_PASS")
"""
    proc = _run(["/home/goutev/.local/bin/julia", "--startup-file=no", "-e", code])
    return _res("Julia", proc, "JULIA_PASS", "Float64 exp, cosh readout, modular P0, complex KMS, -log rho = b K3 + log Z, entropy")


def check_octave() -> CasResult:
    code = """
K3 = [0 0 0 1; 0 0 0 0; 0 0 0 0; 1 0 0 0]; P0 = diag([0 1 1 0]);
P1 = [0.5 0 0 0.5; 0 0 0 0; 0 0 0 0; 0.5 0 0 0.5]; P2 = [0.5 0 0 -0.5; 0 0 0 0; 0 0 0 0; -0.5 0 0 0.5];
ok = true;
for b = [0.3 1 2*pi 5]
  R = expm(-b*K3); S = P0 + exp(-b)*P1 + exp(b)*P2;
  ok = ok && norm(R - S) < 1e-9*exp(b);
  ok = ok && abs(trace(R*P0)/trace(R) - 1/(1+cosh(b))) < 1e-12;
  ok = ok && abs(trace(R*P1)/trace(R) - exp(-b)/(2+exp(-b)+exp(b))) < 1e-12;
  Z = trace(R); Km = -logm(R / Z);
  ok = ok && norm(Km - (b*K3 + log(Z)*eye(4))) < 1e-8;
  ok = ok && abs(trace((R/Z)*Km) - (b*(exp(-b)-exp(b))/Z + log(Z))) < 1e-8;
end
if ok, printf('OCTAVE_PASS\\n'); end
"""
    proc = _run(["/usr/bin/octave", "--quiet", "--eval", code])
    return _res("Octave", proc, "OCTAVE_PASS", "expm/logm: spectral form, readouts, -logm(rho) = b K3 + log Z, entropy")


def check_lean_oracle_alignment() -> tuple[bool, str]:
    syms = [
        "boostC_isHermitian", "P0C_eq_one_sub_boost_sq", "boostC_mul_P0C", "boost_K3_K1_noncomm",
        "spectrum_boostC", "gibbsDensity_boostC", "boostState_kms", "modular_fixes_P0C",
        "boost_partition", "boostState_P0C", "boostState_P1C", "boostState_P2C",
        "boostState_P0C_cosh", "boostState_P0C_two_pi",
        "modularHamiltonian_eq", "modularHamiltonian_mul_P0C", "modularHamiltonian_mul_P1C_P2C",
        "gibbsDensity_modularHamiltonian", "modularGibbs_eq_boostState",
        "boostState_modularHamiltonian",
    ]
    txt = LEAN_FILE.read_text()
    missing = [s for s in syms if not re.search(rf"\btheorem\s+{re.escape(s)}\b", txt)]
    return not missing, f"{len(syms) - len(missing)}/{len(syms)} oracle-aligned Lean theorems present (missing={missing})"


def check_lean_axioms_and_hygiene() -> tuple[bool, str]:
    forbidden_re = re.compile(r"\bsorry\b|\badmit\b|\baxiom\b|\bnative_decide\b|set_option\s+linter|\bclear\b")
    txt = LEAN_FILE.read_text()
    hits = [f"{LEAN_FILE.name}:{i}" for i, line in enumerate(txt.splitlines(), 1) if forbidden_re.search(line)]
    if hits:
        return False, f"forbidden pattern hits={hits}"
    decl_re = re.compile(r"^(?:@\[[^\]]+\]\s*)*(?:noncomputable\s+)?(?:def|theorem|lemma)\s+([A-Za-z0-9_']+)")
    decls = [f"{LEAN_NS}.{m.group(1)}" for line in txt.splitlines() if (m := decl_re.match(line.strip()))]
    probe = ROOT / "lean/_tmp_axiom_probe_horizon_boost.lean"
    try:
        probe.write_text("\n".join([f"import {LEAN_NS}", *[f"#print axioms {d}" for d in decls]]) + "\n")
        proc = subprocess.run(
            [sys.executable, "tools/infra/run_locked_lean.py", "--wait-for-build-lock", str(probe.relative_to(ROOT))],
            cwd=str(ROOT), text=True, capture_output=True, timeout=3600,
        )
    finally:
        if probe.exists():
            probe.unlink()
    out = (proc.stdout or "") + "\n" + (proc.stderr or "")
    if proc.returncode != 0:
        return False, f"axiom probe exited {proc.returncode}: {out[-600:]}"
    allowed = {"propext", "Classical.choice", "Quot.sound"}
    ax_re = re.compile(r"'([^']+)'\s+(?:depends on axioms:\s*\[([^\]]*)\]|(does not depend on any axioms))", re.DOTALL)
    parsed, bad = 0, []
    for m in ax_re.finditer(out):
        parsed += 1
        if m.group(2) is not None:
            bad += [f"{m.group(1)}:{a.strip()}" for a in m.group(2).split(",") if a.strip() and a.strip() not in allowed]
    ok = parsed == len(decls) and not bad
    return ok, f"forbidden_hits=0 parsed_blocks={parsed} probed_decls={len(decls)} bad_axioms={len(bad)}" + (f" ({bad[:5]})" if bad else "")


def main() -> int:
    ap = argparse.ArgumentParser()
    ap.add_argument("--emit-lean-oracle", action="store_true")
    ap.add_argument("--audit-axioms", action="store_true")
    args = ap.parse_args()
    checks = [check_sympy, check_sage, check_gap, check_pari, check_maxima, check_julia, check_octave]
    results = []
    for fn in checks:
        try:
            results.append(fn())
        except Exception as exc:  # noqa: BLE001
            results.append(CasResult(fn.__name__, False, f"exception: {exc!r}"))
    passed = sum(r.passed for r in results)
    print(f"CAS_CROSS_VALIDATION_SCORECARD: {passed}/{len(results)} PASS")
    for r in results:
        print(f"  [{'PASS' if r.passed else 'FAIL'}] {r.engine}: {r.summary}")
        if not r.passed:
            print("    --- OUTPUT ---")
            print(r.raw[-1500:])
    lean_ok = audit_ok = True
    if args.emit_lean_oracle:
        lean_ok, msg = check_lean_oracle_alignment()
        print(f"LEAN_ORACLE_ALIGNMENT: {'PASS' if lean_ok else 'FAIL'} ({msg})")
    if args.audit_axioms:
        audit_ok, msg = check_lean_axioms_and_hygiene()
        print(f"LEAN_AXIOM_AND_HYGIENE_AUDIT: {'PASS' if audit_ok else 'FAIL'} ({msg})")
    return 0 if (passed == len(results) and lean_ok and audit_ok) else 1


if __name__ == "__main__":
    sys.exit(main())
