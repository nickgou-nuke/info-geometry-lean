#!/usr/bin/env python3
"""
Cross-verify all (5,5) Clifford/Pin/Cartan/e7-obstruction, 4x4/8x8 Dirac RMF
pseudospin/antinucleon-spin SU(2), and Schur reflection identities across all 11
computer algebra systems installed on this workstation, and check alignment with
the Lean 4 owner modules.

Engines:
  1. SymPy 1.14.0
  2. SageMath (QQ CliffordAlgebra + RootSystem D5 + WeylGroup D5/B5)
  3. GAP (SimpleLieAlgebra D5, E7 5-grading, E6 3-grading)
  4. Singular (exact 10x10 Cartan, rational Schur, Plural Weyl nc_algebra)
  5. Macaulay2 + Dmodules (10x10, 32x32 Cl(5,5) Gram, Schur, makeWA)
  6. Maxima (pure-matrix 10x10 & 32x32 Cl(5,5) + Schur)
  7. PARI/GP (exact 10x10 & 32x32 Cl(5,5), Gram=32I, charpoly)
  8. Giac (exact 10x10 Cartan, charpoly, rational Schur)
  9. Julia (exact Rational 10x10, 32x32 Cl(5,5), 8x8 Dirac RMF)
 10. Octave (10x10, 32x32 Cartan, BPlus Gram=32I)
 11. Cadabra2 (canonicalised symbolic gamma bivector commutator/anticommutator)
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
from sympy import Matrix, eye, zeros, I, Rational, kronecker_product, symbols

eta = [1, 1, 1, 1, 1, -1, -1, -1, -1, -1]
I2 = eye(2)
sp_m = Matrix([[0, 1], [1, 0]])
sm_m = Matrix([[0, -1], [1, 0]])
tau = sp_m * sm_m

def kron_list(ms):
    r = ms[0]
    for m in ms[1:]:
        r = kronecker_product(r, m)
    return r

E32 = [kron_list([tau]*k + [sp_m] + [I2]*(4-k)) for k in range(5)]
F32 = [kron_list([tau]*k + [sm_m] + [I2]*(4-k)) for k in range(5)]
G32 = E32 + F32
cliff_ok = all(G32[a]*G32[b] + G32[b]*G32[a] == (2*eta[a]*eye(32) if a == b else zeros(32, 32))
               for a in range(10) for b in range(10))

B_plus = eye(32)
B_minus = eye(32)
for k in range(5):
    B_plus = B_plus * E32[k]
    B_minus = B_minus * F32[k]
bp_ok = (B_plus*B_plus == eye(32)) and (B_plus.T == B_plus)
bm_ok = (B_minus*B_minus == -eye(32)) and (B_minus.T == -B_minus)
M_plus = [B_plus * G32[a] for a in range(10)]
m_sym_ok = all(M.T == M for M in M_plus)
gram_ok = all((M_plus[a]*M_plus[b]).trace() == (32 if a == b else 0)
              for a in range(10) for b in range(10))

# 10x10 & 32x32 Cartan split
def E10(i, j):
    M = zeros(10, 10); M[i, j] = 1; return M
H10 = [E10(k, k+5) + E10(k+5, k) for k in range(5)]
H32 = [Rational(1, 2) * F32[k] * E32[k] for k in range(5)]
c10_ok = all(H10[i]*H10[j] == H10[j]*H10[i] for i in range(5) for j in range(5))
ac10_ok = all(H10[i]*H10[j] + H10[j]*H10[i] == zeros(10, 10) for i in range(5) for j in range(5) if i != j)
sumsq_ok = (sum((H*H for H in H10), zeros(10, 10)) == eye(10))
c32_ok = all(H32[i]*H32[j] == H32[j]*H32[i] for i in range(5) for j in range(5))
ac32_diag = all(H32[k]*H32[k] + H32[k]*H32[k] == Rational(1, 2)*eye(32) for k in range(5))
ac32_off = all(H32[i]*H32[j] + H32[j]*H32[i] == Rational(1, 2)*F32[i]*E32[i]*F32[j]*E32[j]
               and H32[i]*H32[j] + H32[j]*H32[i] != zeros(32, 32)
               for i in range(5) for j in range(5) if i != j)
so5_pm_comm = all((E32[i]*E32[j])*(F32[k]*F32[l]) == (F32[k]*F32[l])*(E32[i]*E32[j])
                  for i in range(5) for j in range(5) for k in range(5) for l in range(5))

# 3-mode CAR checks
sz = Matrix([[1, 0], [0, -1]]); cd = Matrix([[0, 0], [1, 0]]); ca = Matrix([[0, 1], [0, 0]])
psi_d = [kron_list([sz]*k + [cd] + [I2]*(2-k)) for k in range(3)]
psi_a = [kron_list([sz]*k + [ca] + [I2]*(2-k)) for k in range(3)]
car_ok = (all(psi_d[i]*psi_d[j] + psi_d[j]*psi_d[i] == zeros(8, 8) for i in range(3) for j in range(3)) and
          all(psi_d[k]*psi_d[k] + psi_a[k]*psi_a[k] == zeros(8, 8) for k in range(3)))
Lf01 = I*Rational(1, 2)*(psi_d[0]*psi_a[1] - psi_d[1]*psi_a[0])
tLf12 = -I*Rational(1, 2)*(psi_d[1]*psi_a[2] - psi_d[2]*psi_a[1])
comm_bug = (Lf01*tLf12 - tLf12*Lf01 != zeros(8, 8))

# Schur exact check
s, x11, x12, x21, x22 = symbols('s x11 x12 x21 x22')
Pi = Matrix([[0, 0], [0, 1]]); Sig = Matrix([[s, 0], [0, 0]]); tSig = Matrix([[1, 0], [0, 0]])
X = Matrix([[x11, x12], [x21, x22]])
Xp = Matrix([[1/(s*x11), -x12/x11], [x21/(s*x11), x22 - x21*x12/x11]])
schur_ok = (sp.simplify(Xp*(Pi + Sig*X) - (tSig + Pi*X)) == zeros(2, 2))

assert all([cliff_ok, bp_ok, bm_ok, m_sym_ok, gram_ok, c10_ok, ac10_ok, sumsq_ok,
            c32_ok, ac32_diag, ac32_off, so5_pm_comm, car_ok, comm_bug, schur_ok])
print("SYMPY_ALL_PASS")
"""
    proc = _run(["/usr/bin/python3", "-"], stdin_text=code)
    ok = proc.returncode == 0 and "SYMPY_ALL_PASS" in proc.stdout
    return CasResult("SymPy 1.14.0", ok, "Cl(5,5), B±, Gram=32I, Cartan split, so(5)+⊕so(5)-, CAR, Schur", proc.stdout + proc.stderr)


def check_sage() -> CasResult:
    code = r"""
from sage.all import *
Q_plus = DiagonalQuadraticForm(QQ, [1,1,1,1,1,-1,-1,-1,-1,-1])
Q_minus = DiagonalQuadraticForm(QQ, [-1,-1,-1,-1,-1,1,1,1,1,1])
Cl_p = CliffordAlgebra(Q_plus)
Cl_m = CliffordAlgebra(Q_minus)
e = [Cl_p.gen(i) for i in range(5)]
f = [Cl_p.gen(5+i) for i in range(5)]
H = [QQ(1)/2 * f[k] * e[k] for k in range(5)]
assert Cl_p.dimension() == 1024 and Cl_m.dimension() == 1024
assert all(H[i]*H[j] == H[j]*H[i] for i in range(5) for j in range(5))
assert all(2*H[i]*H[i] == QQ(1)/2 * Cl_p.one() for i in range(5))
assert all(H[i]*H[j] + H[j]*H[i] == QQ(1)/2 * f[i]*e[i]*f[j]*e[j] != 0 for i in range(5) for j in range(5) if i != j)
assert all((e[i]*e[j])*(f[k]*f[l]) == (f[k]*f[l])*(e[i]*e[j]) for i in range(5) for j in range(5) for k in range(5) for l in range(5))
assert len(list(RootSystem(['D', 5]).root_lattice().roots())) == 40
assert WeylGroup(['D', 5]).order() == 1920 and WeylGroup(['B', 5]).order() == 3840
print("SAGE_ALL_PASS")
"""
    proc = _run(["/home/goutev/miniforge3/envs/sage/bin/sage", "-c", code])
    ok = proc.returncode == 0 and "SAGE_ALL_PASS" in proc.stdout
    return CasResult("SageMath", ok, "Cl±(5,5) dim 1024, Cartan split, so(5)+⊕so(5)-, W(D5)=1920, W(B5)=3840", proc.stdout + proc.stderr)


def check_gap() -> CasResult:
    code = r"""
L5 := SimpleLieAlgebra("D", 5, Rationals);;
R5 := RootSystem(L5);;
E7 := SimpleLieAlgebra("E", 7, Rationals);;
R7 := RootSystem(E7);;
roots7 := Concatenation(PositiveRoots(R7), NegativeRoots(R7));;
sr7 := SimpleSystem(R7);;
g7 := List(roots7, r -> SolutionMat(sr7, r)[6]);;
E6 := SimpleLieAlgebra("E", 6, Rationals);;
R6 := RootSystem(E6);;
roots6 := Concatenation(PositiveRoots(R6), NegativeRoots(R6));;
sr6 := SimpleSystem(R6);;
g6 := List(roots6, r -> SolutionMat(sr6, r)[1]);;
if Dimension(L5)=45 and Dimension(CartanSubalgebra(L5))=5 and Size(WeylGroup(R5))=1920
   and Number(g7, x->x=2)=10 and Number(g7, x->x=1)=32 and Number(g7, x->x=0)=42
   and Number(g6, x->x=1)=16 and Number(g6, x->x=0)=40 then
  Print("GAP_ALL_PASS\n");
fi;
QUIT;
"""
    proc = _run(["/home/goutev/miniforge3/envs/sage/bin/gap", "-q"], stdin_text=code)
    ok = proc.returncode == 0 and "GAP_ALL_PASS" in proc.stdout
    return CasResult("GAP", ok, "D5 (45, rank 5, W=1920), E7 5-grading (10+32+49+32+10), E6 3-grading (16+46+16)", proc.stdout + proc.stderr)


def check_singular() -> CasResult:
    code = r"""
LIB "ncalg.lib";
ring rw = 0,(x,dx),dp;
matrix D[2][2] = 0,1, 0,0;
def W = nc_algebra(1, D);
setring W;
poly weyl_comm = dx*x - x*dx - 1;

ring rc = (0,s,x11,x12,x21,x22),t,dp;
matrix Pi[2][2] = 0,0, 0,1;
matrix Sig[2][2] = s,0, 0,0;
matrix tSig[2][2] = 1,0, 0,0;
matrix X[2][2] = x11,x12, x21,x22;
matrix Xp[2][2] = 1/(s*x11), -x12/x11, x21/(s*x11), x22 - x21*x12/x11;
matrix Mdiff[2][2] = Xp*(Pi + Sig*X) - (tSig + Pi*X);
int schur_ok = (Mdiff[1,1]==0) && (Mdiff[1,2]==0) && (Mdiff[2,1]==0) && (Mdiff[2,2]==0);

// 10x10 Cartan checks over QQ
ring r10 = 0,t,dp;
matrix H0[10][10]; H0[1,6] = 1; H0[6,1] = 1;
matrix H1[10][10]; H1[2,7] = 1; H1[7,2] = 1;
matrix H2[10][10]; H2[3,8] = 1; H2[8,3] = 1;
matrix H3[10][10]; H3[4,9] = 1; H3[9,4] = 1;
matrix H4[10][10]; H4[5,10] = 1; H4[10,5] = 1;
matrix comm01 = H0*H1 - H1*H0;
matrix ac01 = H0*H1 + H1*H0;
matrix sqsum = H0*H0 + H1*H1 + H2*H2 + H3*H3 + H4*H4;
matrix I10[10][10];
for (int i = 1; i <= 10; i = i + 1) { I10[i,i] = 1; }
int cartan_ok = 1;
for (int i = 1; i <= 10; i = i + 1) {
  for (int j = 1; j <= 10; j = j + 1) {
    if (comm01[i,j] != 0 || ac01[i,j] != 0 || sqsum[i,j] != I10[i,j]) { cartan_ok = 0; }
  }
}
if (schur_ok == 1 && cartan_ok == 1) {
  setring W;
  if (weyl_comm == 0) { print("SINGULAR_ALL_PASS"); }
}
quit;
"""
    proc = _run(["/home/goutev/miniforge3/envs/sage/bin/Singular", "-q"], stdin_text=code)
    ok = proc.returncode == 0 and "SINGULAR_ALL_PASS" in proc.stdout
    return CasResult("Singular (Plural)", ok, "Plural Weyl [dx,x]=1, Q(s,xij) rational Schur, 10x10 Cartan & sum H_k^2=I_10", proc.stdout + proc.stderr)


def check_macaulay2() -> CasResult:
    code = r"""
needsPackage "Dmodules";
W = makeWA(QQ[x1,x2,x3]);
c03 = W_0 * W_3 - W_3 * W_0;
dmodOk = (c03 == 1_W or c03 == -1_W);

R = QQ[s,x11,x12,x21,x22];
F = frac R;
Pi = matrix{{0_F,0},{0,1}};
Sig = matrix{{sub(s,F),0},{0,0}};
tSig = matrix{{1_F,0},{0,0}};
X = matrix{{sub(x11,F),sub(x12,F)},{sub(x21,F),sub(x22,F)}};
Xp = matrix{{1/(sub(s,F)*sub(x11,F)), -sub(x12,F)/sub(x11,F)},{sub(x21,F)/(sub(s,F)*sub(x11,F)), sub(x22,F) - sub(x21,F)*sub(x12,F)/sub(x11,F)}};
schurOk = (Xp*(Pi + Sig*X) == tSig + Pi*X);

-- 32x32 Cl(5,5) Gram(B_+ G_a) = 32 I_10 over QQ
I2 = id_(QQ^2);
sp = matrix{{0_QQ,1},{1,0}};
sm = matrix{{0_QQ,-1},{1,0}};
tau = sp * sm;
kron5 = L -> (L#0 ** (L#1 ** (L#2 ** (L#3 ** L#4))));
E32 = for k from 0 to 4 list kron5(for j from 0 to 4 list (if j < k then tau else if j == k then sp else I2));
F32 = for k from 0 to 4 list kron5(for j from 0 to 4 list (if j < k then tau else if j == k then sm else I2));
G32 = E32 | F32;
Bplus = E32#0 * E32#1 * E32#2 * E32#3 * E32#4;
Mplus = apply(G32, g -> Bplus * g);
bpOk = (Bplus * Bplus == id_(QQ^32)) and (transpose Bplus == Bplus);
symOk = all(Mplus, m -> transpose m == m);
gramOk = all(toList(0..9), a -> all(toList(0..9), b -> trace(Mplus#a * Mplus#b) == (if a == b then 32_QQ else 0_QQ)));

if dmodOk and schurOk and bpOk and symOk and gramOk then << "M2_ALL_PASS" << endl;
exit 0
"""
    with tempfile.TemporaryDirectory() as td:
        p = pathlib.Path(td) / "check.m2"
        p.write_text(code)
        proc = _run(["/usr/bin/M2", "--script", str(p)])
    ok = proc.returncode == 0 and "M2_ALL_PASS" in proc.stdout
    return CasResult("Macaulay2 + Dmodules", ok, "makeWA [dx,x]=1, Q(s,xij) Schur, 32x32 BPlus & Gram(M_a,M_b)=32I_10", proc.stdout + proc.stderr)


def check_maxima() -> CasResult:
    code = r"""
eta : genmatrix(lambda([i,j], if i=j then (if i<=5 then 1 else -1) else 0), 10, 10)$
H10(k) := genmatrix(lambda([i,j], if (i=k and j=k+5) or (i=k+5 and j=k) then 1 else 0), 10, 10)$
Hs : makelist(H10(k), k, 1, 5)$
comm10_ok : every(lambda([p], is(Hs[p[1]].Hs[p[2]] - Hs[p[2]].Hs[p[1]] = zeromatrix(10,10))), create_list([i,j],i,1,5,j,1,5))$
ac10_ok : every(lambda([p], is(Hs[p[1]].Hs[p[2]] + Hs[p[2]].Hs[p[1]] = zeromatrix(10,10))), sublist(create_list([i,j],i,1,5,j,1,5), lambda([p], p[1] # p[2])))$
sumsq_ok : is(lsum(M.M, M, Hs) = ident(10))$
kron(A, B) := block([rA:length(A), cA:length(A[1]), rB:length(B), cB:length(B[1])],
  genmatrix(lambda([i,j], A[floor((i-1)/rB)+1, floor((j-1)/cB)+1] * B[mod(i-1,rB)+1, mod(j-1,cB)+1]), rA*rB, cA*cB))$
kron5(L) := kron(L[1], kron(L[2], kron(L[3], kron(L[4], L[5]))))$
I2 : ident(2)$ sp : matrix([0,1],[1,0])$ sm : matrix([0,-1],[1,0])$ tau : sp . sm$
E32 : makelist(kron5(makelist(if j<k then tau elseif j=k then sp else I2, j, 1, 5)), k, 1, 5)$
F32 : makelist(kron5(makelist(if j<k then tau elseif j=k then sm else I2, j, 1, 5)), k, 1, 5)$
H32 : makelist((1/2) * (F32[k] . E32[k]), k, 1, 5)$
c32_ok : every(lambda([p], is(H32[p[1]].H32[p[2]] - H32[p[2]].H32[p[1]] = zeromatrix(32,32))), create_list([i,j],i,1,5,j,1,5))$
ac32_d : every(lambda([i], is(H32[i].H32[i] + H32[i].H32[i] = (1/2)*ident(32))), makelist(i,i,1,5))$
ac32_o : every(lambda([p], is(H32[p[1]].H32[p[2]] + H32[p[2]].H32[p[1]] = (1/2)*(F32[p[1]].E32[p[1]].F32[p[2]].E32[p[2]]))), sublist(create_list([i,j],i,1,5,j,1,5), lambda([p], p[1] # p[2])))$
Pi : matrix([0,0],[0,1])$ Sig : matrix([s,0],[0,0])$ tSig : matrix([1,0],[0,0])$ X : matrix([x11,x12],[x21,x22])$
Xp : matrix([1/(s*x11), -x12/x11], [x21/(s*x11), x22 - x21*x12/x11])$
schur_ok : is(ratsimp(Xp . (Pi + Sig . X) - (tSig + Pi . X)) = zeromatrix(2,2))$
if comm10_ok and ac10_ok and sumsq_ok and c32_ok and ac32_d and ac32_o and schur_ok then print("MAXIMA_ALL_PASS")$
"""
    proc = _run(["/home/goutev/miniforge3/envs/sage/bin/maxima", "--very-quiet", "--batch-string=" + code])
    ok = proc.returncode == 0 and "MAXIMA_ALL_PASS" in proc.stdout
    return CasResult("Maxima", ok, "Pure-matrix 10x10 & 32x32 Cartan commutators/anticommutators + ratsimp Schur", proc.stdout + proc.stderr)


def check_pari_gp() -> CasResult:
    code = r"""
etaM = matdiagonal([1,1,1,1,1,-1,-1,-1,-1,-1]);
H10 = vector(5, k, matrix(10, 10, i, j, (i==k && j==k+5) || (i==k+5 && j==k)));
ok = 1;
sq_sum = matrix(10, 10);
{
  for(i=1, 5,
    sq_sum += H10[i]^2;
    if(H10[i]~ * etaM + etaM * H10[i] != 0, ok=0);
    for(j=1, 5,
      if(H10[i]*H10[j] != H10[j]*H10[i], ok=0);
      if(i!=j && H10[i]*H10[j]+H10[j]*H10[i] != 0, ok=0);
    );
  );
}
if(sq_sum != matid(10), ok=0);
kron(A, B) = { my(rA=matsize(A)[1], cA=matsize(A)[2], rB=matsize(B)[1], cB=matsize(B)[2]); matrix(rA*rB, cA*cB, i, j, A[(i-1)\rB+1, (j-1)\cB+1] * B[(i-1)%rB+1, (j-1)%cB+1]); }
kron5(L) = { my(R=L[1]); for(k=2, 5, R=kron(R, L[k])); R; }
I2 = matid(2); sp = [0,1;1,0]; sm = [0,-1;1,0]; tau = sp*sm;
E32 = vector(5, k, kron5(vector(5, j, if(j<k, tau, if(j==k, sp, I2)))));
F32 = vector(5, k, kron5(vector(5, j, if(j<k, tau, if(j==k, sm, I2)))));
G32 = concat(E32, F32);
H32 = vector(5, k, (1/2) * F32[k] * E32[k]);
Bp = E32[1]*E32[2]*E32[3]*E32[4]*E32[5];
if(Bp^2 != matid(32) || Bp~ != Bp, ok=0);
{
  for(a=1, 10,
    for(b=1, 10,
      if(trace((Bp*G32[a])*(Bp*G32[b])) != if(a==b, 32, 0), ok=0);
    );
  );
  for(i=1, 5,
    if(2*H32[i]^2 != (1/2)*matid(32), ok=0);
    for(j=1, 5,
      if(H32[i]*H32[j] != H32[j]*H32[i], ok=0);
    );
  );
}
if(charpoly(H10[1], x) != x^8*(x^2-1) || charpoly(2*H32[1], x) != (x-1)^16*(x+1)^16, ok=0);
if(ok == 1, printf("PARI_GP_ALL_PASS\n"));
quit;
"""
    proc = _run(["/home/goutev/miniforge3/envs/sage/bin/gp", "-q"], stdin_text=code)
    ok = proc.returncode == 0 and "PARI_GP_ALL_PASS" in proc.stdout
    return CasResult("PARI/GP", ok, "10x10 & 32x32 Cartan, BPlus Gram=32I_10, charpoly(H10) & charpoly(2H32)", proc.stdout + proc.stderr)


def check_giac() -> CasResult:
    code = r"""
etaM := diag([1,1,1,1,1,-1,-1,-1,-1,-1]);
H10 := makelist(k->matrix(10,10,(r,c)->when((r==k and c==k+5) or (r==k+5 and c==k),1,0)),0,4);
ok := 1;
for (ii := 0; ii <= 4; ii := ii + 1) {
  if (transpose(H10[ii])*etaM + etaM*H10[ii] != matrix(10,10,0)) then ok := 0; fi;
  for (jj := 0; jj <= 4; jj := jj + 1) {
    if (H10[ii]*H10[jj] != H10[jj]*H10[ii]) then ok := 0; fi;
    if (ii != jj and H10[ii]*H10[jj] + H10[jj]*H10[ii] != matrix(10,10,0)) then ok := 0; fi;
  };
};
PiM := [[0,0],[0,1]]; SigM := [[s,0],[0,0]]; tSigM := [[1,0],[0,0]]; XM := [[x11,x12],[x21,x22]];
XpM := [[1/(s*x11), -x12/x11], [x21/(s*x11), x22 - x21*x12/x11]];
Mdiff := simplify(normal(XpM*(PiM + SigM*XM) - (tSigM + PiM*XM)));
if (Mdiff != [[0,0],[0,0]]) then ok := 0; fi;
if (expand(charpoly(H10[0], x) - (x^10 - x^8)) != 0) then ok := 0; fi;
if (ok == 1) then print("GIAC_" + "ALL_PASS"); else print("GIAC_FAIL"); fi;
"""
    with tempfile.TemporaryDirectory() as td:
        p = pathlib.Path(td) / "check.giac"
        p.write_text(code)
        proc = _run(["/home/goutev/miniforge3/envs/sage/bin/giac", str(p)])
    out = proc.stdout + proc.stderr
    ok = proc.returncode == 0 and "\nGIAC_ALL_PASS\n" in out
    return CasResult("Giac", ok, "10x10 so(5,5) Cartan, factored charpoly(H10), rational Schur exact check", out)


def check_julia() -> CasResult:
    code = r"""
using LinearAlgebra
I2 = Matrix{Rational{Int}}(I, 2, 2)
sp = Rational{Int}[0 1; 1 0]
sm = Rational{Int}[0 -1; 1 0]
tau = sp * sm
kron_all(ms) = foldl(kron, ms)
E32 = [kron_all([j<k ? tau : (j==k ? sp : I2) for j in 1:5]) for k in 1:5]
F32 = [kron_all([j<k ? tau : (j==k ? sm : I2) for j in 1:5]) for k in 1:5]
G32 = vcat(E32, F32)
Bp = prod(E32)
Mplus = [Bp * g for g in G32]
gram_ok = all(tr(Mplus[a]*Mplus[b]) == (a==b ? 32 : 0) for a in 1:10, b in 1:10)

# 8x8 2-mode Dirac-RMF exact check with Complex{Rational{Int}}
s1 = Complex{Rational{Int}}[0 1; 1 0]
s2 = Complex{Rational{Int}}[0 -im; im 0]
s3 = Complex{Rational{Int}}[1 0; 0 -1]
sig = [s1, s2, s3]
I2c = Matrix{Complex{Rational{Int}}}(I, 2, 2)
E00 = Complex{Rational{Int}}[1 0; 0 0]
E11 = Complex{Rational{Int}}[0 0; 0 1]
beta = kron(s3, I2c)
kin(u) = kron(s1, u[1]*s1 + u[2]*s2 + u[3]*s3)
pseudo(u, k) = (1//2)*(kron(E00, (u[1]*s1+u[2]*s2+u[3]*s3)*sig[k]*(u[1]*s1+u[2]*s2+u[3]*s3)) + kron(E11, sig[k]))
aspin(u, k)  = (1//2)*(kron(E00, sig[k]) + kron(E11, (u[1]*s1+u[2]*s2+u[3]*s3)*sig[k]*(u[1]*s1+u[2]*s2+u[3]*s3)))
uZ = [0,0,1]; uX = [1,0,0]
H(m, vS, vV) = kron(E00, kin(uZ)) + kron(E11, kin(uX)) + kron(I2c, m*beta) + kron(s1, (vS+vV)*kron(E00,I2c) + (vV-vS)*kron(E11,I2c))
ps2(k) = kron(E00, pseudo(uZ,k)) + kron(E11, pseudo(uX,k))
as2(k) = kron(E00, aspin(uZ,k))  + kron(E11, aspin(uX,k))

p_limit_ok = all(H(3, -5, 5)*ps2(k) == ps2(k)*H(3, -5, 5) for k in 1:3) && (H(3, 1, 5)*ps2(1) != ps2(1)*H(3, 1, 5))
a_limit_ok = all(H(3, 5, 5)*as2(k)  == as2(k)*H(3, 5, 5)  for k in 1:3) && (H(3, -5, 5)*as2(1) != as2(1)*H(3, -5, 5))
@assert gram_ok && p_limit_ok && a_limit_ok
println("JULIA_ALL_PASS")
"""
    proc = _run(["/home/goutev/.local/bin/julia", "--startup-file=no", "-e", code])
    ok = proc.returncode == 0 and "JULIA_ALL_PASS" in proc.stdout
    return CasResult("Julia", ok, "Exact Rational Cl(5,5) Gram=32I_10 + 8x8 Complex{Rational} Dirac RMF limits", proc.stdout + proc.stderr)


def check_octave() -> CasResult:
    code = r"""
I2 = eye(2); sp = [0 1; 1 0]; sm = [0 -1; 1 0]; tau = sp*sm;
E32 = cell(1,5); F32 = cell(1,5);
for k=1:5
  A = 1; B = 1;
  for j=1:5
    if j<k, A=kron(A,tau); B=kron(B,tau);
    elseif j==k, A=kron(A,sp); B=kron(B,sm);
    else, A=kron(A,I2); B=kron(B,I2);
    end
  end
  E32{k}=A; F32{k}=B;
end
G32 = [E32 F32];
Bp = E32{1}*E32{2}*E32{3}*E32{4}*E32{5};
ok = (norm(Bp*Bp - eye(32)) == 0) && (norm(Bp' - Bp) == 0);
for a=1:10
  for b=1:10
    if abs(trace((Bp*G32{a})*(Bp*G32{b})) - (a==b)*32) > 0, ok = 0; end
  end
end
if ok, disp("OCTAVE_ALL_PASS"); end
"""
    proc = _run(["/usr/bin/octave", "--quiet", "--eval", code])
    ok = proc.returncode == 0 and "OCTAVE_ALL_PASS" in proc.stdout
    return CasResult("Octave", ok, "32x32 Cl(5,5) BPlus symmetry, BPlus^2=I_32, Gram(M_a,M_b)=32I_10", proc.stdout + proc.stderr)


def check_cadabra2() -> CasResult:
    code = r"""
{a,b,c,d}::Indices(vector, position=fixed, values={0,1,2,3,4,5,6,7,8,9});
\gamma_{#}::GammaMatrix(metric=\eta);
\eta_{a b}::Metric(signature=5);
\eta_{a b}::Symmetric;
ex1 := \gamma_{a} \gamma_{b} + \gamma_{b} \gamma_{a};
join_gamma(ex1);
canonicalise(ex1);
print("CADABRA_EX1:", ex1);
ex2 := \gamma_{a b} \gamma_{c d} + \gamma_{c d} \gamma_{a b};
join_gamma(ex2);
canonicalise(ex2);
print("CADABRA_EX2:", ex2);
ex3 := \gamma_{a b} \gamma_{c d} - \gamma_{c d} \gamma_{a b};
join_gamma(ex3);
canonicalise(ex3);
print("CADABRA_EX3:", ex3);
"""
    with tempfile.TemporaryDirectory() as td:
        p = pathlib.Path(td) / "check.cdb"
        p.write_text(code)
        clean_env = {"PATH": "/usr/local/bin:/usr/bin:/bin", "HOME": str(pathlib.Path.home())}
        proc = subprocess.run(["/usr/bin/cadabra2", str(p)], text=True, capture_output=True, timeout=120, env=clean_env)
    out = proc.stdout + proc.stderr
    ok = (
        proc.returncode == 0
        and ("CADABRA_EX1: 2η_{a b}" in out or "CADABRA_EX1: 2\\eta_{a b}" in out)
        and ("γ_{a b c d}" in out or "\\gamma_{a b c d}" in out)
        and ("CADABRA_EX3: 2γ_{a d} η_{b c}" in out or "CADABRA_EX3: 2\\gamma_{a d}" in out)
    )
    return CasResult("Cadabra2", ok, "Canonicalised symbolic {γ_a,γ_b}=2η_ab, {γ_ab,γ_cd} grade-4, [γ_ab,γ_cd]", out)


def check_lean_oracle_alignment() -> tuple[bool, str]:
    files = {
        ROOT / "lean/InfoGeometry/Canonical/Cl55SuperalgebraSymmetryObstructionBridge.lean": [
            "cl55_clifford_relation",
            "omega55_sq",
            "BPlus_sq",
            "BMinus_sq",
            "BPlus_intertwines_G32",
            "chiralIntertwiner_symmetric",
            "chiralIntertwiner_trace_gram",
            "e7_superalgebra_obstruction_forces_P_zero",
            "cl55_so5_plus_minus_commute",
            "H10_comm",
            "H10_anticomm_offdiag_zero",
            "H10_sum_sq",
            "H32_comm",
            "H32_anticomm_diag",
            "H32_anticomm_offdiag_ne_zero",
            "H32_intertwines_H10",
            "pasted_Q_plus_anticomm_zero",
            "pasted_B_ferm_diag_zero",
            "pasted_L_tildeL_noncomm_witness",
        ],
        ROOT / "lean/InfoGeometry/Nuclear/DiracPseudospinRMFSymmetryBridge.lean": [
            "diracBeta_sq",
            "diracAlpha_anticomm",
            "diracAlpha_anticomm_beta",
            "rmfPotential_block_split",
            "rmf_cancellation_vs_spinOrbit_enhancement",
            "pseudospinGen_su2",
            "pseudospinGen_casimir",
            "antinucleonSpinGen_su2",
            "antinucleonSpinGen_casimir",
            "pseudospinGen_comm_diracKinetic",
            "antinucleonSpinGen_comm_diracKinetic",
            "diracRMF2Mode_pseudospin_comm_iff",
            "diracRMF2Mode_antinucleonSpin_comm_iff",
            "schur_reflection_transition_exact",
            "schur_reflection_sign_placement_witness",
        ],
    }
    missing = []
    total = 0
    for f, syms in files.items():
        if not f.exists():
            missing.append(f"MISSING_FILE:{f}")
            continue
        txt = f.read_text()
        for sym in syms:
            total += 1
            if not re.search(rf'\b{re.escape(sym)}\b', txt):
                missing.append(f"{f.name}:{sym}")
    return len(missing) == 0, f"{total - len(missing)}/{total} oracle-aligned Lean theorems present (missing={missing})"


def check_lean_axioms_and_hygiene() -> tuple[bool, str]:
    forbidden_re = re.compile(r"\bsorry\b|\badmit\b|\baxiom\b|\bnative_decide\b|set_option\s+linter|\bclear\b")
    new_files = [
        ROOT / "lean/InfoGeometry/Canonical/Cl55SuperalgebraSymmetryObstructionBridge.lean",
        ROOT / "lean/InfoGeometry/Nuclear/DiracPseudospinRMFSymmetryBridge.lean",
    ]
    hygiene_hits: list[str] = []
    for path in new_files:
        txt = path.read_text()
        for idx, line in enumerate(txt.splitlines(), 1):
            if forbidden_re.search(line):
                hygiene_hits.append(f"{path.name}:{idx}")
    if hygiene_hits:
        return False, f"forbidden pattern hits={hygiene_hits}"

    modules = [
        (
            "InfoGeometry.Canonical.Cl55SuperalgebraSymmetryObstructionBridge",
            ROOT / "lean/InfoGeometry/Canonical/Cl55SuperalgebraSymmetryObstructionBridge.lean",
        ),
        (
            "InfoGeometry.Nuclear.DiracPseudospinRMFSymmetryBridge",
            ROOT / "lean/InfoGeometry/Nuclear/DiracPseudospinRMFSymmetryBridge.lean",
        ),
    ]
    decl_re = re.compile(r"^(?:@\[[^\]]+\]\s*)*(?:noncomputable\s+)?(?:def|theorem|lemma|abbrev)\s+([A-Za-z0-9_']+)")
    probed_decls: list[str] = []
    for ns, path in modules:
        for line in path.read_text().splitlines():
            stripped = line.strip()
            if stripped.startswith("private ") or stripped.startswith("protected "):
                continue
            m = decl_re.match(stripped)
            if m:
                probed_decls.append(f"{ns}.{m.group(1)}")

    probe_path = ROOT / "lean/_tmp_axiom_probe_cas.lean"
    try:
        probe_lines = [f"import {ns}" for ns, _ in modules]
        probe_lines.extend(f"#print axioms {d}" for d in probed_decls)
        probe_path.write_text("\n".join(probe_lines) + "\n")
        proc = subprocess.run(
            [sys.executable, "tools/infra/run_locked_lean.py", "--wait-for-build-lock", "lean/_tmp_axiom_probe_cas.lean"],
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
    ax_re = re.compile(
        r"'([^']+)'\s+(?:depends on axioms:\s*\[([^\]]*)\]|(does not depend on any axioms))",
        re.DOTALL,
    )
    parsed = 0
    bad_axioms: list[str] = []
    for m in ax_re.finditer(out):
        parsed += 1
        decl_name = m.group(1)
        ax_list_str = m.group(2)
        if ax_list_str is not None:
            axioms = [a.strip() for a in ax_list_str.split(",") if a.strip()]
            for ax in axioms:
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
