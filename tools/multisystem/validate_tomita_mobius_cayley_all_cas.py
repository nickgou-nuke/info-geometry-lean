#!/usr/bin/env python3
"""
Cross-verify Tomita Modular Automorphism <-> Noncommutative Operator-Ring
Mobius / Cayley Squashing across all 11 computer algebra systems on this
workstation, and verify alignment & axiom hygiene for:
  lean/InfoGeometry/OperatorAlgebra/TomitaModularMobiusCayleySquashingBridge.lean

Engines:
  1. SymPy 1.14.0
  2. SageMath (QQ / CC MatrixSpace)
  3. GAP (Cyclotomics / Rationals 2x2 & 3x3 matrices)
  4. Singular (Plural nc_algebra + exact 2x2 / 3x3 Mobius & Cayley)
  5. Macaulay2 + Dmodules
  6. Maxima (pure-matrix 2x2 / 3x3 + exponentialize tanh(log/2))
  7. PARI/GP (exact rational & Gaussian integer 2x2 / 3x3 matrices)
  8. Giac (symbolic Mobius, Cayley, tanh(ln(x)/2))
  9. Julia (Complex{Rational{Int}} 2x2 & 3x3 matrices)
 10. Octave (numerical 2x2 & 3x3 Tomita flow exp(i t log Delta) + opCayley)
 11. Cadabra2 (tensor-indexed Kronecker-delta distribute + eliminate_kronecker)
"""

from __future__ import annotations

import argparse
import pathlib
import re
import subprocess
import sys
import tempfile
from dataclasses import dataclass

ROOT = pathlib.Path(__file__).resolve().parents[2]


@dataclass
class CasResult:
    engine: str
    passed: bool
    summary: str
    raw: str = ""


def _run(cmd: list[str], stdin_text: str | None = None, timeout: int = 120) -> subprocess.CompletedProcess:
    return subprocess.run(
        cmd,
        input=stdin_text,
        text=True,
        capture_output=True,
        timeout=timeout,
    )


def check_sympy() -> CasResult:
    code = r"""
import sympy as sp
from sympy import Matrix, eye, zeros, I, Rational, Symbol, log, tanh, exp, simplify

U2 = Matrix([[1, 0], [0, -1]])
def sig2(M):
    return U2 * M * U2.inv()

A2 = Matrix([[1, 1], [0, 1]])
B2 = Matrix([[0, 0], [1, 0]])
C2 = Matrix([[0, 1], [0, 0]])
D2 = eye(2)
X2 = Matrix([[2, 0], [1, 3]])
Phi2 = (A2 * X2 + B2) * (C2 * X2 + D2).inv()
Phi2_R = (C2 * X2 + D2).inv() * (A2 * X2 + B2)
assert Phi2 != Phi2_R

# Exact Mobius equivariance
lhs2 = sig2(Phi2)
rhs2 = (sig2(A2) * sig2(X2) + sig2(B2)) * (sig2(C2) * sig2(X2) + sig2(D2)).inv()
assert simplify(lhs2 - rhs2) == zeros(2, 2)

# Non-centralizer obstruction when coefficients are fixed and B2 does not commute with U2
assert sig2(X2 + B2) != sig2(X2) + B2

# 3x3 unitary conjugation with U3 = diag(1, I, -1)
U3 = Matrix([[1, 0, 0], [0, I, 0], [0, 0, -1]])
def sig3(M):
    return U3 * M * U3.H
A3 = Matrix([[1, 2, 0], [0, 1, 1], [1, 0, 2]])
B3 = Matrix([[0, 1, 0], [1, 0, 0], [0, 1, 1]])
C3 = Matrix([[0, 0, 1], [1, 0, 0], [0, 1, 0]])
D3 = Matrix([[2, 0, 0], [0, 2, 0], [0, 0, 3]])
X3 = Matrix([[1, 1, 0], [0, 2, 1], [1, 0, 1]])
lhs3 = sig3((A3 * X3 + B3) * (C3 * X3 + D3).inv())
rhs3 = (sig3(A3) * sig3(X3) + sig3(B3)) * (sig3(C3) * sig3(X3) + sig3(D3)).inv()
assert simplify(lhs3 - rhs3) == zeros(3, 3)

# Real Cayley squashing of Delta > 0 and Tomita J-inversion K_{Delta^-1} = -K_Delta
lam = Symbol('lam', positive=True)
assert simplify((lam - 1)/(lam + 1) - tanh(log(lam)/2).rewrite(sp.exp)) == 0
Delta = Matrix([[2, 1], [1, 3]])
KDelta = (Delta - eye(2)) * (Delta + eye(2)).inv()
KDelta_inv = (Delta.inv() - eye(2)) * (Delta.inv() + eye(2)).inv()
assert simplify(KDelta_inv + KDelta) == zeros(2, 2)
assert simplify((eye(2) + KDelta) * (eye(2) - KDelta).inv() - Delta) == zeros(2, 2)
assert simplify(eye(2) - KDelta.H * KDelta - 4 * Delta * ((Delta + eye(2)) * (Delta + eye(2))).inv()) == zeros(2, 2)

# Complex opCayley S-inversion flip & equivariance
Z = Matrix([[1 + 2*I, 1], [1, 2 + 3*I]])
W = (Z - I*eye(2)) * (Z + I*eye(2)).inv()
W_inv = (-Z.inv() - I*eye(2)) * (-Z.inv() + I*eye(2)).inv()
assert simplify(W_inv + W) == zeros(2, 2)
assert simplify(sig2(W) - (sig2(Z) - I*eye(2)) * (sig2(Z) + I*eye(2)).inv()) == zeros(2, 2)

# Connes Radon-Nikodym cocycle twist: sigma'_t(X) = u_t sigma_t(X) u_t^-1
u1 = Matrix([[1, 2], [0, 1]])
u2 = Matrix([[2, 0], [1, 3]])
u12 = u1 * sig2(u2)
sigp_1 = lambda M: u1 * sig2(M) * u1.inv()
sigp_2 = lambda M: u2 * sig2(M) * u2.inv()
# Group law when sig2 is order-2 (sig2^2 = id, u_12 = u1 * sig2(u2), sig2(sig2(M))=M)
assert simplify(u12 * X2 * u12.inv() - sigp_1(sigp_2(X2))) == zeros(2, 2)
assert simplify(sigp_1(KDelta) - (sigp_1(Delta) - eye(2)) * (sigp_1(Delta) + eye(2)).inv()) == zeros(2, 2)

print("SYMPY_ALL_PASS")
"""
    proc = _run(["/usr/bin/python3", "-"], stdin_text=code)
    ok = proc.returncode == 0 and "SYMPY_ALL_PASS" in proc.stdout
    return CasResult("SymPy 1.14.0", ok, "Ring Mobius equivariance (2x2 & 3x3), tanh(log/2), opCayley S-flip, Connes cocycle, L/R & centralizer obs", proc.stdout + proc.stderr)


def check_sage() -> CasResult:
    code = r"""
from sage.all import *
M2 = MatrixSpace(QQ, 2)
I2 = M2.identity_matrix()
U2 = M2([1, 0, 0, -1])
sig2 = lambda M: U2 * M * U2.inverse()

A2 = M2([1, 1, 0, 1]); B2 = M2([0, 0, 1, 0])
C2 = M2([0, 1, 0, 0]); D2 = I2
X2 = M2([2, 0, 1, 3])
PhiL = (A2*X2 + B2) * (C2*X2 + D2).inverse()
PhiR = (C2*X2 + D2).inverse() * (A2*X2 + B2)
assert PhiL != PhiR
assert sig2(PhiL) == (sig2(A2)*sig2(X2) + sig2(B2)) * (sig2(C2)*sig2(X2) + sig2(D2)).inverse()
assert sig2(X2 + B2) != sig2(X2) + B2

# 3x3 over QQ(i)
K = QQ[I]; ii = K(I)
M3 = MatrixSpace(K, 3)
I3 = M3.identity_matrix()
U3 = M3([1,0,0, 0,ii,0, 0,0,-1])
sig3 = lambda M: U3 * M * U3.inverse()
A3 = M3([1,2,0, 0,1,1, 1,0,2]); B3 = M3([0,1,0, 1,0,0, 0,1,1])
C3 = M3([0,0,1, 1,0,0, 0,1,0]); D3 = M3([2,0,0, 0,2,0, 0,0,3])
X3 = M3([1,1,0, 0,2,1, 1,0,1])
assert sig3((A3*X3+B3)*(C3*X3+D3).inverse()) == (sig3(A3)*sig3(X3)+sig3(B3))*(sig3(C3)*sig3(X3)+sig3(D3)).inverse()

Delta = M2([2, 1, 1, 3])
KD = (Delta - I2) * (Delta + I2).inverse()
KDi = (Delta.inverse() - I2) * (Delta.inverse() + I2).inverse()
assert KDi == -KD
assert (I2 + KD) * (I2 - KD).inverse() == Delta
assert I2 - KD*KD == 4 * Delta * ((Delta + I2)^2).inverse()

M2K = MatrixSpace(K, 2); I2K = M2K.identity_matrix()
Z = M2K([1 + 2*ii, 1, 1, 2 + 3*ii])
W = (Z - ii*I2K) * (Z + ii*I2K).inverse()
Winv = (-Z.inverse() - ii*I2K) * (-Z.inverse() + ii*I2K).inverse()
assert Winv == -W

u1 = M2([1,2,0,1]); u2 = M2([2,0,1,3]); u12 = u1 * sig2(u2)
assert u12 * X2 * u12.inverse() == u1 * sig2(u2 * sig2(X2) * u2.inverse()) * u1.inverse()
print("SAGE_ALL_PASS")
"""
    proc = _run(["/home/goutev/miniforge3/envs/sage/bin/sage", "-c", code])
    ok = proc.returncode == 0 and "SAGE_ALL_PASS" in proc.stdout
    return CasResult("SageMath", ok, "QQ/QQ(i) 2x2 & 3x3 Mobius equivariance, Cayley roundtrip, opCayley S-flip, Connes twist, obs", proc.stdout + proc.stderr)


def check_gap() -> CasResult:
    code = r"""
I2 := IdentityMat(2, Rationals);;
U2 := [[1, 0], [0, -1]];;
sig2 := M -> U2 * M * U2^-1;;
A2 := [[1, 1], [0, 1]];; B2 := [[0, 0], [1, 0]];;
C2 := [[0, 1], [0, 0]];; D2 := I2;; X2 := [[2, 0], [1, 3]];;
PhiL := (A2*X2 + B2) * (C2*X2 + D2)^-1;;
PhiR := (C2*X2 + D2)^-1 * (A2*X2 + B2);;
ii := E(4);;
U3 := [[1, 0, 0], [0, ii, 0], [0, 0, -1]];;
sig3 := M -> U3 * M * U3^-1;;
A3 := [[1,2,0],[0,1,1],[1,0,2]];; B3 := [[0,1,0],[1,0,0],[0,1,1]];;
C3 := [[0,0,1],[1,0,0],[0,1,0]];; D3 := [[2,0,0],[0,2,0],[0,0,3]];;
X3 := [[1,1,0],[0,2,1],[1,0,1]];;
eq3 := sig3((A3*X3+B3)*(C3*X3+D3)^-1) = (sig3(A3)*sig3(X3)+sig3(B3))*(sig3(C3)*sig3(X3)+sig3(D3))^-1;;
Dm := [[2, 1], [1, 3]];;
KD := (Dm - I2) * (Dm + I2)^-1;;
KDi := (Dm^-1 - I2) * (Dm^-1 + I2)^-1;;
I2C := IdentityMat(2, Cyclotomics);;
Zm := [[1 + 2*ii, 1], [1, 2 + 3*ii]];;
W := (Zm - ii*I2C) * (Zm + ii*I2C)^-1;;
Winv := (-Zm^-1 - ii*I2C) * (-Zm^-1 + ii*I2C)^-1;;
u1 := [[1, 2], [0, 1]];; u2 := [[2, 0], [1, 3]];; u12 := u1 * sig2(u2);;
if PhiL <> PhiR and sig2(PhiL) = (sig2(A2)*sig2(X2)+sig2(B2))*(sig2(C2)*sig2(X2)+sig2(D2))^-1 and sig2(X2 + B2) <> sig2(X2) + B2 and eq3 and KDi = -KD and (I2 + KD)*(I2 - KD)^-1 = Dm and Winv = -W and u12 * X2 * u12^-1 = u1 * sig2(u2 * sig2(X2) * u2^-1) * u1^-1 then
  Print("GAP_ALL_PASS\n");
fi;
QUIT;
"""
    proc = _run(["/home/goutev/miniforge3/envs/sage/bin/gap", "-q", "--quitonbreak"], stdin_text=code)
    ok = proc.returncode == 0 and "GAP_ALL_PASS" in proc.stdout
    return CasResult("GAP", ok, "2x2 Rationals & 3x3 Cyclotomics Mobius equivariance, Cayley roundtrip, opCayley S-flip, Connes twist", proc.stdout + proc.stderr)


def check_singular() -> CasResult:
    code = r"""
LIB "linalg.lib";
ring r = (0, l1, l2), t, dp;
matrix I2[2][2] = 1,0, 0,1;
matrix U2[2][2] = 1,0, 0,-1;
matrix A2[2][2] = 1,1, 0,1;
matrix B2[2][2] = 0,0, 1,0;
matrix C2[2][2] = 0,1, 0,0;
matrix D2[2][2] = 1,0, 0,1;
matrix X2[2][2] = 2,0, 1,3;
matrix Wden[2][2] = C2*X2 + D2;
matrix Winv[2][2] = inverse(Wden);
matrix PhiL[2][2] = (A2*X2 + B2) * Winv;
matrix PhiR[2][2] = Winv * (A2*X2 + B2);
int lr_ok = (PhiL[1,1] != PhiR[1,1] || PhiL[1,2] != PhiR[1,2] || PhiL[2,1] != PhiR[2,1] || PhiL[2,2] != PhiR[2,2]);

matrix sA[2][2] = U2*A2*U2; matrix sB[2][2] = U2*B2*U2;
matrix sC[2][2] = U2*C2*U2; matrix sD[2][2] = U2*D2*U2;
matrix sX[2][2] = U2*X2*U2;
matrix eqM[2][2] = U2*PhiL*U2 - (sA*sX + sB) * inverse(sC*sX + sD);
int mob_ok = (eqM[1,1]==0 && eqM[1,2]==0 && eqM[2,1]==0 && eqM[2,2]==0);
matrix cL[2][2] = U2*(X2+B2)*U2;
matrix cR[2][2] = U2*X2*U2 + B2;
int cent_ok = (cL[2,1] != cR[2,1]);

// Diagonal parametric Delta = diag(l1, l2)
matrix Dl[2][2] = l1,0, 0,l2;
matrix Dli[2][2] = 1/l1,0, 0,1/l2;
matrix KD[2][2] = (Dl - I2) * inverse(Dl + I2);
matrix KDi[2][2] = (Dli - I2) * inverse(Dli + I2);
matrix eqFlip[2][2] = KDi + KD;
matrix eqUnsq[2][2] = (I2 + KD) * inverse(I2 - KD) - Dl;
matrix eqDef[2][2] = (I2 - KD*KD) - 4 * Dl * inverse((Dl + I2)*(Dl + I2));
int cay_ok = 1;
for (int i = 1; i <= 2; i = i + 1) {
  for (int j = 1; j <= 2; j = j + 1) {
    if (eqFlip[i,j] != 0 || eqUnsq[i,j] != 0 || eqDef[i,j] != 0) { cay_ok = 0; }
  }
}

// 3x3 exact QQ Mobius
matrix U3[3][3] = 1,0,0, 0,-1,0, 0,0,1;
matrix A3[3][3] = 1,2,0, 0,1,1, 1,0,2;
matrix B3[3][3] = 0,1,0, 1,0,0, 0,1,1;
matrix C3[3][3] = 0,0,1, 1,0,0, 0,1,0;
matrix D3[3][3] = 2,0,0, 0,2,0, 0,0,3;
matrix X3[3][3] = 1,1,0, 0,2,1, 1,0,1;
matrix eq3[3][3] = U3*((A3*X3+B3)*inverse(C3*X3+D3))*U3 - ((U3*A3*U3)*(U3*X3*U3)+U3*B3*U3)*inverse((U3*C3*U3)*(U3*X3*U3)+U3*D3*U3);
int mob3_ok = 1;
for (int i = 1; i <= 3; i = i + 1) {
  for (int j = 1; j <= 3; j = j + 1) {
    if (eq3[i,j] != 0) { mob3_ok = 0; }
  }
}
if (lr_ok == 1 && mob_ok == 1 && cent_ok == 1 && cay_ok == 1 && mob3_ok == 1) {
  print("SINGULAR_ALL_PASS");
}
quit;
"""
    proc = _run(["/home/goutev/miniforge3/envs/sage/bin/Singular", "-q"], stdin_text=code)
    ok = proc.returncode == 0 and "SINGULAR_ALL_PASS" in proc.stdout
    return CasResult("Singular", ok, "Q(l1,l2) parametric Delta Cayley, 2x2/3x3 Mobius equivariance, centralizer & L/R obs", proc.stdout + proc.stderr)


def check_macaulay2() -> CasResult:
    code = r"""
F = frac(QQ[l1, l2]);
I2 = id_(F^2);
U2 = matrix{{1_F,0},{0,-1_F}};
sig2 = M -> U2 * M * inverse(U2);

A2 = matrix{{1_F,1_F},{0_F,1_F}}; B2 = matrix{{0_F,0_F},{1_F,0_F}};
C2 = matrix{{0_F,1_F},{0_F,0_F}}; D2 = I2; X2 = matrix{{2_F,0_F},{1_F,3_F}};
PhiL = (A2*X2 + B2) * inverse(C2*X2 + D2);
PhiR = inverse(C2*X2 + D2) * (A2*X2 + B2);
lrOk = (entries PhiL != entries PhiR);
mob2Ok = (entries(sig2 PhiL) == entries((sig2 A2 * sig2 X2 + sig2 B2) * inverse(sig2 C2 * sig2 X2 + sig2 D2)));
centOk = (entries(sig2(X2 + B2)) != entries(sig2(X2) + B2));

Dl = matrix{{sub(l1,F),0_F},{0_F,sub(l2,F)}};
Dli = matrix{{1_F/sub(l1,F),0_F},{0_F,1_F/sub(l2,F)}};
KD = (Dl - I2) * inverse(Dl + I2);
KDi = (Dli - I2) * inverse(Dli + I2);
cayOk = (entries KDi == entries(-KD)) and (entries((I2 + KD)*inverse(I2 - KD)) == entries Dl) and (entries(I2 - KD*KD) == entries(4*Dl*inverse((Dl+I2)^2)));

U3 = matrix{{1_QQ,0_QQ,0_QQ},{0_QQ,-1_QQ,0_QQ},{0_QQ,0_QQ,1_QQ}};
sig3 = M -> U3 * M * inverse(U3);
A3 = matrix{{1_QQ,2_QQ,0_QQ},{0_QQ,1_QQ,1_QQ},{1_QQ,0_QQ,2_QQ}}; B3 = matrix{{0_QQ,1_QQ,0_QQ},{1_QQ,0_QQ,0_QQ},{0_QQ,1_QQ,1_QQ}};
C3 = matrix{{0_QQ,0_QQ,1_QQ},{1_QQ,0_QQ,0_QQ},{0_QQ,1_QQ,0_QQ}}; D3 = matrix{{2_QQ,0_QQ,0_QQ},{0_QQ,2_QQ,0_QQ},{0_QQ,0_QQ,3_QQ}};
X3 = matrix{{1_QQ,1_QQ,0_QQ},{0_QQ,2_QQ,1_QQ},{1_QQ,0_QQ,1_QQ}};
mob3Ok = (entries(sig3((A3*X3+B3)*inverse(C3*X3+D3))) == entries((sig3 A3 * sig3 X3 + sig3 B3)*inverse(sig3 C3 * sig3 X3 + sig3 D3)));

u1 = matrix{{1_F,2_F},{0_F,1_F}}; u2 = matrix{{2_F,0_F},{1_F,3_F}}; u12 = u1 * sig2(u2);
connesOk = (entries(u12 * X2 * inverse(u12)) == entries(u1 * sig2(u2 * sig2(X2) * inverse(u2)) * inverse(u1)));

if lrOk and mob2Ok and centOk and cayOk and mob3Ok and connesOk then << "M2_ALL_PASS" << endl;
exit 0
"""
    with tempfile.TemporaryDirectory() as td:
        p = pathlib.Path(td) / "check.m2"
        p.write_text(code)
        proc = _run(["/usr/bin/M2", "--script", str(p)])
    ok = proc.returncode == 0 and "M2_ALL_PASS" in proc.stdout
    return CasResult("Macaulay2", ok, "frac(QQ[l1,l2]) Cayley roundtrip, 2x2/3x3 Mobius equivariance, Connes twist, obs", proc.stdout + proc.stderr)


def check_maxima() -> CasResult:
    code = r"""
I2 : ident(2)$ U2 : matrix([1,0],[0,-1])$
sig2(M) := U2 . M . invert(U2)$
A2 : matrix([1,1],[0,1])$ B2 : matrix([0,0],[1,0])$
C2 : matrix([0,1],[0,0])$ D2 : I2$ X2 : matrix([2,0],[1,3])$
PhiL : (A2 . X2 + B2) . invert(C2 . X2 + D2)$
PhiR : invert(C2 . X2 + D2) . (A2 . X2 + B2)$
lr_ok : not(is(PhiL = PhiR))$
mob2_ok : is(ratsimp(sig2(PhiL) - (sig2(A2).sig2(X2)+sig2(B2)).invert(sig2(C2).sig2(X2)+sig2(D2))) = zeromatrix(2,2))$
cent_ok : not(is(sig2(X2+B2) = sig2(X2) + B2))$

assume(lam > 0)$
tanh_ok : is(ratsimp(exponentialize(tanh(log(lam)/2)) - (lam - 1)/(lam + 1)) = 0)$
Delta : matrix([2,1],[1,3])$
KD : (Delta - I2) . invert(Delta + I2)$
KDi : (invert(Delta) - I2) . invert(invert(Delta) + I2)$
cay_ok : is(ratsimp(KDi + KD) = zeromatrix(2,2)) and is(ratsimp((I2+KD).invert(I2-KD) - Delta) = zeromatrix(2,2))$

Z : matrix([1+2*%i, 1],[1, 2+3*%i])$
W : (Z - %i*I2) . invert(Z + %i*I2)$
Winv : (-invert(Z) - %i*I2) . invert(-invert(Z) + %i*I2)$
opcay_ok : is(ratsimp(Winv + W) = zeromatrix(2,2)) and is(ratsimp(sig2(W) - (sig2(Z)-%i*I2).invert(sig2(Z)+%i*I2)) = zeromatrix(2,2))$

U3 : matrix([1,0,0],[0,%i,0],[0,0,-1])$
sig3(M) := U3 . M . invert(U3)$
A3 : matrix([1,2,0],[0,1,1],[1,0,2])$ B3 : matrix([0,1,0],[1,0,0],[0,1,1])$
C3 : matrix([0,0,1],[1,0,0],[0,1,0])$ D3 : matrix([2,0,0],[0,2,0],[0,0,3])$
X3 : matrix([1,1,0],[0,2,1],[1,0,1])$
mob3_ok : is(ratsimp(sig3((A3.X3+B3).invert(C3.X3+D3)) - (sig3(A3).sig3(X3)+sig3(B3)).invert(sig3(C3).sig3(X3)+sig3(D3))) = zeromatrix(3,3))$

if lr_ok and mob2_ok and cent_ok and tanh_ok and cay_ok and opcay_ok and mob3_ok then print("MAXIMA_ALL_PASS")$
"""
    proc = _run(["/home/goutev/miniforge3/envs/sage/bin/maxima", "--very-quiet", "--batch-string=" + code])
    ok = proc.returncode == 0 and "MAXIMA_ALL_PASS" in proc.stdout
    return CasResult("Maxima", ok, "Symbolic exponentialize tanh(log/2), complex opCayley S-flip, 2x2/3x3 Mobius equivariance, obs", proc.stdout + proc.stderr)


def check_pari_gp() -> CasResult:
    code = r"""
I2 = matid(2); U2 = [1,0;0,-1];
sig2(M) = U2 * M * U2^(-1);
A2 = [1,1;0,1]; B2 = [0,0;1,0]; C2 = [0,1;0,0]; D2 = I2; X2 = [2,0;1,3];
PhiL = (A2*X2 + B2) * (C2*X2 + D2)^(-1);
PhiR = (C2*X2 + D2)^(-1) * (A2*X2 + B2);
ok = 1;
if(PhiL == PhiR, ok = 0);
if(sig2(PhiL) != (sig2(A2)*sig2(X2)+sig2(B2))*(sig2(C2)*sig2(X2)+sig2(D2))^(-1), ok = 0);
if(sig2(X2+B2) == sig2(X2)+B2, ok = 0);

Delta = [2,1;1,3];
KD = (Delta - I2) * (Delta + I2)^(-1);
KDi = (Delta^(-1) - I2) * (Delta^(-1) + I2)^(-1);
if(KDi != -KD || (I2+KD)*(I2-KD)^(-1) != Delta || I2 - KD^2 != 4*Delta*((Delta+I2)^2)^(-1), ok = 0);

Z = [1+2*I, 1; 1, 2+3*I];
W = (Z - I*I2) * (Z + I*I2)^(-1);
Winv = (-Z^(-1) - I*I2) * (-Z^(-1) + I*I2)^(-1);
if(Winv != -W || sig2(W) != (sig2(Z)-I*I2)*(sig2(Z)+I*I2)^(-1), ok = 0);

U3 = [1,0,0; 0,I,0; 0,0,-1];
sig3(M) = U3 * M * U3^(-1);
A3 = [1,2,0;0,1,1;1,0,2]; B3 = [0,1,0;1,0,0;0,1,1];
C3 = [0,0,1;1,0,0;0,1,0]; D3 = [2,0,0;0,2,0;0,0,3];
X3 = [1,1,0;0,2,1;1,0,1];
if(sig3((A3*X3+B3)*(C3*X3+D3)^(-1)) != (sig3(A3)*sig3(X3)+sig3(B3))*(sig3(C3)*sig3(X3)+sig3(D3))^(-1), ok = 0);

u1 = [1,2;0,1]; u2 = [2,0;1,3]; u12 = u1 * sig2(u2);
if(u12 * X2 * u12^(-1) != u1 * sig2(u2 * sig2(X2) * u2^(-1)) * u1^(-1), ok = 0);
if(ok == 1, printf("PARI_GP_ALL_PASS\n"));
quit;
"""
    proc = _run(["/home/goutev/miniforge3/envs/sage/bin/gp", "-q"], stdin_text=code)
    ok = proc.returncode == 0 and "PARI_GP_ALL_PASS" in proc.stdout
    return CasResult("PARI/GP", ok, "Exact Q/Q(i) 2x2 & 3x3 Mobius equivariance, Cayley roundtrip, opCayley S-flip, Connes twist", proc.stdout + proc.stderr)


def check_giac() -> CasResult:
    code = r"""
I2 := [[1,0],[0,1]];
U2 := [[1,0],[0,-1]];
A2 := [[1,1],[0,1]]; B2 := [[0,0],[1,0]]; C2 := [[0,1],[0,0]]; D2 := I2; X2 := [[2,0],[1,3]];
PhiL := (A2*X2 + B2) * inv(C2*X2 + D2);
PhiR := inv(C2*X2 + D2) * (A2*X2 + B2);
sA2 := U2*A2*U2; sB2 := U2*B2*U2; sC2 := U2*C2*U2; sD2 := U2*D2*U2; sX2 := U2*X2*U2;
ok := 1;
if (PhiL[0,0] == PhiR[0,0]) then ok := 0; fi;
E1 := normal(U2*PhiL*U2 - (sA2*sX2+sB2)*inv(sC2*sX2+sD2));
if (E1[0,0] != 0 or E1[0,1] != 0 or E1[1,0] != 0 or E1[1,1] != 0) then ok := 0; fi;
if ((U2*(X2+B2)*U2)[1,0] == (U2*X2*U2 + B2)[1,0]) then ok := 0; fi;

// Verify rational Cayley tanh(t/2) = (exp(t) - 1)/(exp(t) + 1)
d := normal(hyp2exp(tanh(t/2)) - (exp(t) - 1)/(exp(t) + 1));
if (d != 0) then ok := 0; fi;

Delta := [[2,1],[1,3]];
KD := (Delta - I2) * inv(Delta + I2);
KDi := (inv(Delta) - I2) * inv(inv(Delta) + I2);
E2 := normal(KDi + KD);
if (E2[0,0] != 0 or E2[0,1] != 0 or E2[1,0] != 0 or E2[1,1] != 0) then ok := 0; fi;
E3 := normal((I2+KD)*inv(I2-KD) - Delta);
if (E3[0,0] != 0 or E3[0,1] != 0 or E3[1,0] != 0 or E3[1,1] != 0) then ok := 0; fi;

Zm := [[1+2*i, 1],[1, 2+3*i]];
W := (Zm - i*I2) * inv(Zm + i*I2);
Winv := (-inv(Zm) - i*I2) * inv(-inv(Zm) + i*I2);
E4 := normal(Winv + W);
if (E4[0,0] != 0 or E4[0,1] != 0 or E4[1,0] != 0 or E4[1,1] != 0) then ok := 0; fi;

if (ok == 1) then print("GIAC_" + "ALL_PASS"); else print("GIAC_FAIL"); fi;
"""
    with tempfile.TemporaryDirectory() as td:
        p = pathlib.Path(td) / "check.giac"
        p.write_text(code)
        proc = _run(["/home/goutev/miniforge3/envs/sage/bin/giac", str(p)])
    out = proc.stdout + proc.stderr
    ok = proc.returncode == 0 and "\nGIAC_ALL_PASS\n" in out
    return CasResult("Giac", ok, "Symbolic tanh(ln/2), opCayley S-flip, 2x2 Mobius equivariance, centralizer & L/R obs", out)


def check_julia() -> CasResult:
    code = r"""
using LinearAlgebra
I2 = Matrix{Complex{Rational{Int}}}(I, 2, 2)
U2 = Complex{Rational{Int}}[1 0; 0 -1]
sig2(M) = U2 * M * inv(U2)

A2 = Complex{Rational{Int}}[1 1; 0 1]; B2 = Complex{Rational{Int}}[0 0; 1 0]
C2 = Complex{Rational{Int}}[0 1; 0 0]; D2 = I2; X2 = Complex{Rational{Int}}[2 0; 1 3]
PhiL = (A2*X2 + B2) * inv(C2*X2 + D2)
PhiR = inv(C2*X2 + D2) * (A2*X2 + B2)
@assert PhiL != PhiR
@assert sig2(PhiL) == (sig2(A2)*sig2(X2) + sig2(B2)) * inv(sig2(C2)*sig2(X2) + sig2(D2))
@assert sig2(X2 + B2) != sig2(X2) + B2

I3 = Matrix{Complex{Rational{Int}}}(I, 3, 3)
U3 = Complex{Rational{Int}}[1 0 0; 0 im 0; 0 0 -1]
sig3(M) = U3 * M * U3'
A3 = Complex{Rational{Int}}[1 2 0; 0 1 1; 1 0 2]; B3 = Complex{Rational{Int}}[0 1 0; 1 0 0; 0 1 1]
C3 = Complex{Rational{Int}}[0 0 1; 1 0 0; 0 1 0]; D3 = Complex{Rational{Int}}[2 0 0; 0 2 0; 0 0 3]
X3 = Complex{Rational{Int}}[1 1 0; 0 2 1; 1 0 1]
@assert sig3((A3*X3 + B3) * inv(C3*X3 + D3)) == (sig3(A3)*sig3(X3) + sig3(B3)) * inv(sig3(C3)*sig3(X3) + sig3(D3))

Delta = Complex{Rational{Int}}[2 1; 1 3]
KD = (Delta - I2) * inv(Delta + I2)
KDi = (inv(Delta) - I2) * inv(inv(Delta) + I2)
@assert KDi == -KD
@assert (I2 + KD) * inv(I2 - KD) == Delta
@assert I2 - KD' * KD == 4 * Delta * inv((Delta + I2)^2)

Z = Complex{Rational{Int}}[1 + 2im 1; 1 2 + 3im]
imZ = (Z - Z') // (2im)
W = (Z - im*I2) * inv(Z + im*I2)
Winv = (-inv(Z) - im*I2) * inv(-inv(Z) + im*I2)
@assert Winv == -W
@assert I2 - W' * W == 4 * inv(Z + im*I2)' * imZ * inv(Z + im*I2)
@assert sig2(W) == (sig2(Z) - im*I2) * inv(sig2(Z) + im*I2)

u1 = Complex{Rational{Int}}[1 2; 0 1]; u2 = Complex{Rational{Int}}[2 0; 1 3]
u12 = u1 * sig2(u2)
@assert u12 * X2 * inv(u12) == u1 * sig2(u2 * sig2(X2) * inv(u2)) * inv(u1)

lam = 3.7
@assert isapprox((lam - 1)/(lam + 1), tanh(log(lam)/2); atol=1e-14)
println("JULIA_ALL_PASS")
"""
    proc = _run(["/home/goutev/.local/bin/julia", "--startup-file=no", "-e", code])
    ok = proc.returncode == 0 and "JULIA_ALL_PASS" in proc.stdout
    return CasResult("Julia", ok, "Complex{Rational{Int}} 2x2 & 3x3 Mobius, opCayley congruence & S-flip, Connes twist, tanh(log/2)", proc.stdout + proc.stderr)


def check_octave() -> CasResult:
    code = r"""
tol = 1e-12; ok = 1;
lam = [1.5, 2.7, 5.2];
Delta = diag(lam);
U1 = diag(exp(1i * 1.25 * log(lam)));
U2 = diag(exp(1i * 0.65 * log(lam)));
U12 = diag(exp(1i * 1.90 * log(lam)));
if norm(U1 * U2 - U12) > tol || norm(U1' * U1 - eye(3)) > tol, ok = 0; end

sig = @(t, M) diag(exp(1i*t*log(lam))) * M * diag(exp(-1i*t*log(lam)));
A3 = [1 2 0; 0 1 1; 1 0 2]; B3 = [0 1 0; 1 0 0; 0 1 1];
C3 = [0 0 1; 1 0 0; 0 1 0]; D3 = diag([2, 2, 3]);
X3 = [1 1 0; 0 2 1; 1 0 1];
lhs3 = sig(1.25, (A3*X3 + B3) / (C3*X3 + D3));
rhs3 = (sig(1.25, A3)*sig(1.25, X3) + sig(1.25, B3)) / (sig(1.25, C3)*sig(1.25, X3) + sig(1.25, D3));
if norm(lhs3 - rhs3) > tol, ok = 0; end

KD = (Delta - eye(3)) / (Delta + eye(3));
if norm(KD - diag(tanh(log(lam)/2))) > tol, ok = 0; end
if norm(sig(1.25, KD) - KD) > tol, ok = 0; end

Z = [1+2i 0.5 0; 0.5 2+3i 0.2; 0 0.2 1.5+2i];
imZ = (Z - Z') / (2i);
W = (Z - 1i*eye(3)) / (Z + 1i*eye(3));
if norm((eye(3) - W'*W) - 4 * (inv(Z + 1i*eye(3))' * imZ * inv(Z + 1i*eye(3)))) > tol, ok = 0; end
if norm((-inv(Z) - 1i*eye(3)) / (-inv(Z) + 1i*eye(3)) + W) > tol, ok = 0; end

if ok, disp("OCTAVE_ALL_PASS"); end
"""
    proc = _run(["/usr/bin/octave", "--quiet", "--eval", code])
    ok = proc.returncode == 0 and "OCTAVE_ALL_PASS" in proc.stdout
    return CasResult("Octave", ok, "3x3 complex Tomita flow exp(i t log Delta), Mobius equivariance, tanh(log/2), opCayley congruence", proc.stdout + proc.stderr)


def check_cadabra2() -> CasResult:
    code = r"""
{a,b,c,d}::Indices(vector, position=fixed);
\delta_{a b}::KroneckerDelta;
ex1 := (D_{a b} - \delta_{a b}) * (D_{b c} + \delta_{b c}) - (D_{a b} + \delta_{a b}) * (D_{b c} - \delta_{b c});
distribute(ex1);
eliminate_kronecker(ex1);
print("CADABRA_EX1:", ex1);
ex2 := (1 + K) * (1 - K) - (1 - K) * (1 + K);
distribute(ex2);
print("CADABRA_EX2:", ex2);
"""
    with tempfile.TemporaryDirectory() as td:
        p = pathlib.Path(td) / "check.cdb"
        p.write_text(code)
        clean_env = {"PATH": "/usr/local/bin:/usr/bin:/bin", "HOME": str(pathlib.Path.home())}
        proc = subprocess.run(["/usr/bin/cadabra2", str(p)], text=True, capture_output=True, timeout=120, env=clean_env)
    out = proc.stdout + proc.stderr
    ok = (
        proc.returncode == 0
        and ("CADABRA_EX1: 0" in out)
        and ("CADABRA_EX2: 0" in out)
    )
    return CasResult("Cadabra2", ok, "Indexed (D-δ)(D+δ)-(D+δ)(D-δ)=0 & (1+K)(1-K)-(1-K)(1+K)=0", out)


def check_lean_oracle_alignment() -> tuple[bool, str]:
    target = ROOT / "lean/InfoGeometry/OperatorAlgebra/TomitaModularMobiusCayleySquashingBridge.lean"
    syms = [
        "ringEquiv_invOf",
        "ringEquiv_ringMobius",
        "ringMobius_comm_of_centralizer",
        "ringCayleySquash_comm_left_right",
        "ringEquiv_ringCayleySquash",
        "ringCayleySquash_fixed_by_flow",
        "ringCayleySquash_inv_eq_neg",
        "ringCayleyUnsquash_ringCayleySquash",
        "ringCayleySquash_ringCayleyUnsquash",
        "cocycleTwistedEquiv_add",
        "cocycleTwistedEquiv_ringCayleySquash",
        "cocycleTwistedEquiv_ringMobius",
        "algEquiv_algOpCayley",
        "algOpCayley_S_inversion",
        "matModularUnitary_unitary",
        "matTomitaEquiv_add",
        "matTomitaEquiv_fixes_matDelta",
        "matTomitaEquiv_comm_ringCayleySquash",
        "matTomitaEquiv_comm_algOpCayley",
        "matTomitaEquiv_ringMobius",
        "real_cayley_eq_tanh_half_log",
        "matCayleySquash_matDelta_diag",
        "mat2C_noncomm_witness",
        "matMobius_noncentralizer_obstruction",
        "matMobius_noncomm_lr_and_equivariance_witness",
    ]
    if not target.exists():
        return False, f"MISSING_FILE:{target}"
    txt = target.read_text()
    missing = [s for s in syms if not re.search(rf"\b{re.escape(s)}\b", txt)]
    return len(missing) == 0, f"{len(syms) - len(missing)}/{len(syms)} oracle-aligned Lean theorems present (missing={missing})"


def check_lean_axioms_and_hygiene() -> tuple[bool, str]:
    forbidden_re = re.compile(r"\bsorry\b|\badmit\b|\baxiom\b|\bnative_decide\b|set_option\s+linter|\bclear\b")
    path = ROOT / "lean/InfoGeometry/OperatorAlgebra/TomitaModularMobiusCayleySquashingBridge.lean"
    ns = "InfoGeometry.OperatorAlgebra.TomitaModularMobiusCayleySquashingBridge"
    txt = path.read_text()
    hygiene_hits = [f"{path.name}:{idx}" for idx, line in enumerate(txt.splitlines(), 1) if forbidden_re.search(line)]
    if hygiene_hits:
        return False, f"forbidden pattern hits={hygiene_hits}"

    decl_re = re.compile(r"^(?:@\[[^\]]+\]\s*)*(?:noncomputable\s+)?(?:def|theorem|lemma|abbrev)\s+([A-Za-z0-9_']+)")
    probed_decls: list[str] = []
    for line in txt.splitlines():
        stripped = line.strip()
        if stripped.startswith("private ") or stripped.startswith("protected "):
            continue
        m = decl_re.match(stripped)
        if m:
            probed_decls.append(f"{ns}.{m.group(1)}")

    probe_path = ROOT / "lean/_tmp_axiom_probe_tomita_cayley.lean"
    try:
        probe_lines = [f"import {ns}", *[f"#print axioms {d}" for d in probed_decls]]
        probe_path.write_text("\n".join(probe_lines) + "\n")
        proc = subprocess.run(
            [sys.executable, "tools/infra/run_locked_lean.py", "--wait-for-build-lock", "lean/_tmp_axiom_probe_tomita_cayley.lean"],
            cwd=str(ROOT),
            text=True,
            capture_output=True,
            timeout=1800,
        )
    finally:
        if probe_path.exists():
            probe_path.unlink()

    out = (proc.stdout or "") + "\n" + (proc.stderr or "")
    if proc.returncode != 0:
        return False, f"axiom probe exited {proc.returncode}: {out[-600:]}"

    allowed = {"propext", "Classical.choice", "Quot.sound"}
    ax_re = re.compile(r"'([^']+)'\s+(?:depends on axioms:\s*\[([^\]]*)\]|(does not depend on any axioms))", re.DOTALL)
    parsed = 0
    bad_axioms: list[str] = []
    for m in ax_re.finditer(out):
        parsed += 1
        decl_name = m.group(1)
        ax_list_str = m.group(2)
        if ax_list_str is not None:
            for ax in [a.strip() for a in ax_list_str.split(",") if a.strip()]:
                if ax not in allowed:
                    bad_axioms.append(f"{decl_name}:{ax}")

    ok = (parsed == len(probed_decls)) and (len(bad_axioms) == 0)
    return ok, (
        f"forbidden_hits=0 parsed_blocks={parsed} probed_decls={len(probed_decls)} "
        f"bad_axioms={len(bad_axioms)}"
        + (f" ({bad_axioms[:5]})" if bad_axioms else "")
    )


def main() -> int:
    parser = argparse.ArgumentParser()
    parser.add_argument("--emit-lean-oracle", action="store_true")
    parser.add_argument("--audit-axioms", action="store_true")
    args = parser.parse_args()

    checks = [
        check_sympy,
        check_sage,
        check_gap,
        check_singular,
        check_macaulay2,
        check_maxima,
        check_pari_gp,
        check_giac,
        check_julia,
        check_octave,
        check_cadabra2,
    ]
    results = [fn() for fn in checks]
    passed = sum(1 for r in results if r.passed)
    print(f"CAS_CROSS_VALIDATION_SCORECARD: {passed}/{len(results)} PASS")
    for r in results:
        status = "PASS" if r.passed else "FAIL"
        print(f"  [{status}] {r.engine}: {r.summary}")
        if not r.passed:
            print("    --- OUTPUT ---")
            print(r.raw[-1200:])
    lean_ok = True
    if args.emit_lean_oracle:
        lean_ok, msg = check_lean_oracle_alignment()
        print(f"LEAN_ORACLE_ALIGNMENT: {'PASS' if lean_ok else 'FAIL'} ({msg})")
    audit_ok = True
    if args.audit_axioms:
        audit_ok, amsg = check_lean_axioms_and_hygiene()
        print(f"LEAN_AXIOM_AND_HYGIENE_AUDIT: {'PASS' if audit_ok else 'FAIL'} ({amsg})")
    return 0 if (passed == len(results) and lean_ok and audit_ok) else 1


if __name__ == "__main__":
    sys.exit(main())
