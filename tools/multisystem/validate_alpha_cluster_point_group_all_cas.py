#!/usr/bin/env python3
"""
Cross-verify the alpha-cluster point-group band content of
  lean/InfoGeometry/Nuclear/AlphaClusterPointGroupBands.lean
(D3h for 12C, Td for 16O; R. Bijker, Phys. Scr. 91 (2016) 073005, arXiv:1606.01306)
against independent computer algebra systems.

Each engine builds the point group by closure from explicit 3x3 generators,
evaluates the O(3) character (L, P) on every element using only the trace
(proper g: chi_L(theta) with 2cos(theta) = tr g - 1; improper g: P * chi_L of -g,
chi_L = 1 + sum_{m=1}^{L} 2cos(m theta) via the Chebyshev recurrence), and
reports the A1' / A1 multiplicities for L = 0..LMAX and P = +, -.  The Python
driver compares them with the closed forms used in the Lean module.

Engines:
  1. SymPy  (exact sqrt(3) closure, class-type census, 2cos table identities)
  2. SageMath (CyclotomicField(12) MatrixGroup + GAP character table orthogonality)
  3. GAP    (Cyclotomic matrix group, conjugacy class sizes)
  4. PARI/GP (quadgen(12) exact closure)
  5. Maxima (exact 2cos(2 pi m / N) tables for N = 1,2,3,4,6)
  6. Julia  (Float64 closure with rounding)
  7. Octave (Float64 closure with rounding)
"""

from __future__ import annotations

import argparse
import pathlib
import re
import subprocess
import sys
from dataclasses import dataclass

ROOT = pathlib.Path(__file__).resolve().parents[2]
LEAN_FILE = ROOT / "lean/InfoGeometry/Nuclear/AlphaClusterPointGroupBands.lean"
LEAN_NS = "InfoGeometry.Nuclear.AlphaClusterPointGroupBands"
LMAX = 24
SAGE_BIN = "/home/goutev/miniforge3/envs/sage/bin"


@dataclass
class CasResult:
    engine: str
    passed: bool
    summary: str
    raw: str = ""


def _run(cmd: list[str], stdin_text: str | None = None, timeout: int = 300) -> subprocess.CompletedProcess:
    return subprocess.run(cmd, input=stdin_text, text=True, capture_output=True, timeout=timeout)


# ---------------------------------------------------------------------------
# Expected values: the exact closed forms of the Lean definitions.
# ---------------------------------------------------------------------------
R3 = {0: 1, 1: 0, 2: -1}
R4 = {0: 1, 1: 1, 2: -1, 3: -1}
R6 = {0: 1, 1: 2, 2: 1, 3: -1, 4: -2, 5: -1}
TC = {
    1: lambda m: 2,
    2: lambda m: 2 if m % 2 == 0 else -2,
    3: lambda m: 2 if m % 3 == 0 else -1,
    4: lambda m: 2 if m % 4 == 0 else (-2 if m % 4 == 2 else 0),
    6: lambda m: {0: 2, 1: 1, 2: -1, 3: -2, 4: -1, 5: 1}[m % 6],
}


def lean_num_d3h(L: int, P: int) -> int:
    pi = (-1) ** L
    return (2 * L + 1) + 2 * R3[L % 3] + 3 * pi + P * (pi + 2 * R6[L % 6] + 3 * pi)


def lean_num_td(L: int, P: int) -> int:
    pi = (-1) ** L
    return (2 * L + 1) + 8 * R3[L % 3] + 3 * pi + P * (6 * R4[L % 4] + 6 * pi)


def expected_line(tag: str) -> str:
    if tag == "D3H":
        vals = [lean_num_d3h(L, P) // 12 for P in (1, -1) for L in range(LMAX + 1)]
    else:
        vals = [lean_num_td(L, P) // 24 for P in (1, -1) for L in range(LMAX + 1)]
    return ",".join(str(v) for v in vals)


EXPECTED = {"D3H": expected_line("D3H"), "TD": expected_line("TD")}


def _lines_match(out: str) -> tuple[bool, str]:
    out = out.replace("\\\r\n", "").replace("\\\n", "")
    got = {}
    for tag in ("D3H", "TD"):
        m = re.search(rf"^{tag}=([-0-9,\s]+)$", out, re.M)
        got[tag] = re.sub(r"\s+", "", m.group(1)) if m else None
    ok = all(got[t] == EXPECTED[t] for t in got)
    return ok, f"D3H={'ok' if got['D3H'] == EXPECTED['D3H'] else 'MISMATCH'} TD={'ok' if got['TD'] == EXPECTED['TD'] else 'MISMATCH'}"


def check_sympy() -> CasResult:
    code = r"""
import sympy as sp
LMAX = %d
s3 = sp.sqrt(3)
def closure(gens):
    I3 = sp.eye(3)
    key = lambda M: tuple(sp.nsimplify(sp.expand(x)) for x in M)
    elems = {key(I3): I3}
    frontier = [I3]
    while frontier:
        new = []
        for a in frontier:
            for g in gens:
                b = (g * a).applyfunc(sp.expand)
                k = key(b)
                if k not in elems:
                    elems[k] = b
                    new.append(b)
        frontier = new
    return list(elems.values())
def chi(x, L):
    t0, t1, s = 2, x, 1
    for _ in range(L):
        s += t1
        t0, t1 = t1, sp.expand(x * t1 - t0)
    return sp.nsimplify(s)
def mult(G, L, P):
    tot = 0
    for g in G:
        d = sp.simplify(g.det())
        R = g if d == 1 else -g
        tot += chi(sp.simplify(R.trace() - 1), L) * (1 if d == 1 else P)
    q = sp.Rational(tot, len(G))
    assert q.is_integer
    return int(q)
def census(G):
    out = {}
    for g in G:
        d = int(sp.simplify(g.det()))
        R = g if d == 1 else -g
        x = sp.nsimplify(sp.simplify(R.trace() - 1))
        out[(d, x)] = out.get((d, x), 0) + 1
    return out
C3 = sp.Matrix([[-sp.Rational(1, 2), -s3 / 2, 0], [s3 / 2, -sp.Rational(1, 2), 0], [0, 0, 1]])
C2 = sp.diag(1, -1, -1)
SH = sp.diag(1, 1, -1)
D3H = closure([C3, C2, SH])
SWAP = sp.Matrix([[0, 1, 0], [1, 0, 0], [0, 0, 1]])
CYC = sp.Matrix([[0, 0, 1], [1, 0, 0], [0, 1, 0]])
SGN = sp.diag(-1, -1, 1)
TD = closure([SWAP, CYC, SGN])
assert len(D3H) == 12 and len(TD) == 24
# class-type census (det, 2cos theta): matches rotCharD3h / rotCharTd
cd = census(D3H)
assert cd == {(1, 2): 1, (1, -1): 2, (1, -2): 3, (-1, -2): 4, (-1, 1): 2}, cd
ct = census(TD)
assert ct == {(1, 2): 1, (1, -1): 8, (1, -2): 3, (-1, 0): 6, (-1, -2): 6}, ct
# 2cos(2 pi m / N) tables
TC = {
    1: lambda m: 2,
    2: lambda m: 2 if m %% 2 == 0 else -2,
    3: lambda m: 2 if m %% 3 == 0 else -1,
    4: lambda m: 2 if m %% 4 == 0 else (-2 if m %% 4 == 2 else 0),
    6: lambda m: {0: 2, 1: 1, 2: -1, 3: -2, 4: -1, 5: 1}[m %% 6],
}
for N, f in TC.items():
    for m in range(0, 25):
        assert sp.simplify(2 * sp.cos(2 * sp.pi * m / N) - f(m)) == 0, (N, m)
print("D3H=" + ",".join(str(mult(D3H, L, P)) for P in (1, -1) for L in range(LMAX + 1)))
print("TD=" + ",".join(str(mult(TD, L, P)) for P in (1, -1) for L in range(LMAX + 1)))
print("SYMPY_AUX_PASS")
""" % LMAX
    proc = _run(["/usr/bin/python3", "-"], stdin_text=code)
    out = proc.stdout + proc.stderr
    ok, msg = _lines_match(out)
    ok = ok and proc.returncode == 0 and "SYMPY_AUX_PASS" in out
    return CasResult("SymPy", ok, f"exact sqrt(3) closure |D3h|=12 |Td|=24, class census, 2cos tables, {msg}", out)


def check_sage() -> CasResult:
    code = r"""
LMAX = %d
K.<z> = CyclotomicField(12)
s3 = z + z^11
assert s3^2 == 3
def chi(xx, L):
    t0, t1, s = 2, xx, 1
    for _ in range(L):
        s += t1
        t0, t1 = t1, xx * t1 - t0
    return s
def mult(G, L, P):
    tot = 0
    for g in G:
        g = g.matrix()
        d = g.det()
        R = g if d == 1 else -g
        tot += chi(R.trace() - 1, L) * (1 if d == 1 else P)
    q = QQ(tot) / len(G)
    assert q in ZZ
    return int(q)
C3 = matrix(K, [[-1/2, -s3/2, 0], [s3/2, -1/2, 0], [0, 0, 1]])
D3H = MatrixGroup([C3, diagonal_matrix(K, [1, -1, -1]), diagonal_matrix(K, [1, 1, -1])])
TD = MatrixGroup([matrix(QQ, [[0, 1, 0], [1, 0, 0], [0, 0, 1]]), matrix(QQ, [[0, 0, 1], [1, 0, 0], [0, 1, 0]]), diagonal_matrix(QQ, [-1, -1, 1])])
assert D3H.order() == 12 and TD.order() == 24
D3Hl = list(D3H); TDl = list(TD)
# GAP character tables of the abstract groups: row orthogonality and class sizes
for G, n in ((D3H, 12), (TD, 24)):
    ct = G.gap().CharacterTable()
    sizes = [ZZ(c.sage()) for c in ct.SizesConjugacyClasses()]
    assert sum(sizes) == n
    irr = [[e.sage() for e in r.List()] for r in ct.Irr()]
    for a in irr:
        for b in irr:
            v = sum(sizes[k] * a[k] * b[k].conjugate() for k in range(len(sizes)))
            assert v == (n if a == b else 0)
print("D3H=" + ",".join(str(mult(D3Hl, L, P)) for P in (1, -1) for L in range(LMAX + 1)))
print("TD=" + ",".join(str(mult(TDl, L, P)) for P in (1, -1) for L in range(LMAX + 1)))
print("SAGE_AUX_PASS")
""" % LMAX
    proc = _run([f"{SAGE_BIN}/sage", "-c", code], timeout=600)
    out = proc.stdout + proc.stderr
    ok, msg = _lines_match(out)
    ok = ok and proc.returncode == 0 and "SAGE_AUX_PASS" in out
    return CasResult("SageMath", ok, f"CyclotomicField(12) MatrixGroup + GAP character-table orthogonality, {msg}", out)


def check_gap() -> CasResult:
    code = r"""
LMAX := %d;;
s3 := Sqrt(3);;
C3 := [[-1/2, -s3/2, 0], [s3/2, -1/2, 0], [0, 0, 1]];;
G1 := Group(C3, [[1,0,0],[0,-1,0],[0,0,-1]], [[1,0,0],[0,1,0],[0,0,-1]]);;
G2 := Group([[0,1,0],[1,0,0],[0,0,1]], [[0,0,1],[1,0,0],[0,1,0]], [[-1,0,0],[0,-1,0],[0,0,1]]);;
chi := function(x, L)
  local t0, t1, t, s, m;
  t0 := 2; t1 := x; s := 1;
  for m in [1..L] do s := s + t1; t := x*t1 - t0; t0 := t1; t1 := t; od;
  return s;
end;;
mult := function(G, L, P)
  local s, g, d, R;
  s := 0;
  for g in AsList(G) do
    d := DeterminantMat(g);
    if d = 1 then R := g; else R := -g; fi;
    if d = 1 then s := s + chi(TraceMat(R) - 1, L); else s := s + P*chi(TraceMat(R) - 1, L); fi;
  od;
  return s / Size(G);
end;;
line := function(G)
  local v, P, L;
  v := [];
  for P in [1, -1] do for L in [0..LMAX] do Add(v, mult(G, L, P)); od; od;
  return JoinStringsWithSeparator(List(v, String), ",");
end;;
ok := Size(G1) = 12 and Size(G2) = 24
  and SortedList(List(ConjugacyClasses(G1), Size)) = [1, 1, 2, 2, 3, 3]
  and SortedList(List(ConjugacyClasses(G2), Size)) = [1, 3, 6, 6, 8];;
Print("D3H=", line(G1), "\n");
Print("TD=", line(G2), "\n");
if ok then Print("GAP_AUX_PASS\n"); fi;
QUIT;
""" % LMAX
    proc = _run([f"{SAGE_BIN}/gap", "-q", "--quitonbreak"], stdin_text=code)
    out = proc.stdout + proc.stderr
    ok, msg = _lines_match(out)
    ok = ok and proc.returncode == 0 and "GAP_AUX_PASS" in out
    return CasResult("GAP", ok, f"cyclotomic matrix groups, class sizes [1,1,2,2,3,3]/[1,3,6,6,8], {msg}", out)


def check_pari() -> CasResult:
    code = r"""
LMAX = %d;
w = quadgen(12);
closure(gens) = {
  my(el = List([matid(3)]), fr = [matid(3)], nw, b, found);
  while (#fr,
    nw = List();
    for (i = 1, #fr, for (j = 1, #gens,
      b = gens[j] * fr[i]; found = 0;
      for (k = 1, #el, if (el[k] == b, found = 1; break));
      if (!found, listput(el, b); listput(nw, b))));
    fr = Vec(nw));
  Vec(el)
};
chi(x, L) = { my(t0 = 2, t1 = x, s = 1, t); for (m = 1, L, s += t1; t = x*t1 - t0; t0 = t1; t1 = t); s };
mult(G, L, P) = {
  my(s = 0, d, R);
  for (i = 1, #G, d = matdet(G[i]); R = if (d == 1, G[i], -G[i]);
    s += chi(trace(R) - 1, L) * if (d == 1, 1, P));
  s / #G
};
line(G) = { my(v = List()); for (p = 1, 2, my(P = if (p == 1, 1, -1)); for (L = 0, LMAX, listput(v, mult(G, L, P)))); v = Vec(v); my(str = Str(v[1])); for (i = 2, #v, str = Str(str, ",", v[i])); str };
C3 = [-1/2, -w/2, 0; w/2, -1/2, 0; 0, 0, 1];
D3H = closure([C3, matdiagonal([1, -1, -1]), matdiagonal([1, 1, -1])]);
TD = closure([[0,1,0;1,0,0;0,0,1], [0,0,1;1,0,0;0,1,0], matdiagonal([-1,-1,1])]);
print("D3H=", line(D3H));
print("TD=", line(TD));
if (w^2 == 3 && #D3H == 12 && #TD == 24, print("PARI_AUX_PASS"));
quit;
""" % LMAX
    proc = _run([f"{SAGE_BIN}/gp", "-q"], stdin_text=code)
    out = proc.stdout + proc.stderr
    ok, msg = _lines_match(out)
    ok = ok and proc.returncode == 0 and "PARI_AUX_PASS" in out
    return CasResult("PARI/GP", ok, f"quadgen(12) exact closure, {msg}", out)


def check_maxima() -> CasResult:
    tables = []
    for N, f in TC.items():
        tables.append("[" + ",".join(str(f(m)) for m in range(25)) + "]")
    code = (
        "display2d:false$ ok:true$ "
        + "Ns:[1,2,3,4,6]$ T:[" + ",".join(tables) + "]$ "
        + "for i:1 thru 5 do for m:0 thru 24 do "
        + "if ratsimp(2*cos(2*%pi*m/Ns[i]) - T[i][m+1]) # 0 then ok:false$ "
        + "if ok then print(\"MAXIMA_TWOCOS_PASS\")$"
    )
    proc = _run([f"{SAGE_BIN}/maxima", "--very-quiet", "--batch-string=" + code])
    out = proc.stdout + proc.stderr
    ok = proc.returncode == 0 and "MAXIMA_TWOCOS_PASS" in out
    return CasResult("Maxima", ok, "exact 2cos(2 pi m / N) tables twoCos1/2/3/4/6 for m <= 24", out)


def check_julia() -> CasResult:
    code = r"""
using LinearAlgebra
const LMAX = %d
function closure(gens)
    key(M) = Tuple(round.(Int, 1000 .* M))
    I3 = Matrix{Float64}(I, 3, 3)
    el = Dict(key(I3) => I3); fr = [I3]
    while !isempty(fr)
        nw = Matrix{Float64}[]
        for a in fr, g in gens
            b = g * a; k = key(b)
            if !haskey(el, k); el[k] = b; push!(nw, b); end
        end
        fr = nw
    end
    collect(values(el))
end
function chi(x, L)
    t0, t1, s = 2.0, x, 1.0
    for _ in 1:L; s += t1; t0, t1 = t1, x*t1 - t0; end
    s
end
function mult(G, L, P)
    tot = 0.0
    for g in G
        d = det(g); R = d > 0 ? g : -g
        tot += chi(tr(R) - 1, L) * (d > 0 ? 1 : P)
    end
    q = tot / length(G); @assert abs(q - round(q)) < 1e-8; Int(round(q))
end
s = sqrt(3.0)
D3H = closure([[-0.5 -s/2 0; s/2 -0.5 0; 0 0 1], Diagonal([1.0,-1,-1]) * 1.0, Diagonal([1.0,1,-1]) * 1.0])
TD = closure([[0.0 1 0; 1 0 0; 0 0 1], [0.0 0 1; 1 0 0; 0 1 0], Diagonal([-1.0,-1,1]) * 1.0])
@assert length(D3H) == 12 && length(TD) == 24
line(G) = join([string(mult(G, L, P)) for P in (1, -1) for L in 0:LMAX], ",")
println("D3H=", line(D3H)); println("TD=", line(TD)); println("JULIA_AUX_PASS")
""" % LMAX
    proc = _run(["/home/goutev/.local/bin/julia", "--startup-file=no", "-e", code], timeout=600)
    out = proc.stdout + proc.stderr
    ok, msg = _lines_match(out)
    ok = ok and proc.returncode == 0 and "JULIA_AUX_PASS" in out
    return CasResult("Julia", ok, f"Float64 closure with rounding, {msg}", out)


def check_octave() -> CasResult:
    code = r"""
LMAX = %d;
function G = clos(gens)
  G = {eye(3)}; fr = {eye(3)};
  while numel(fr) > 0
    nw = {};
    for i = 1:numel(fr)
      for j = 1:numel(gens)
        b = gens{j} * fr{i}; found = false;
        for k = 1:numel(G)
          if max(abs(G{k}(:) - b(:))) < 1e-9, found = true; break; end
        end
        if ~found, G{end+1} = b; nw{end+1} = b; end
      end
    end
    fr = nw;
  end
end
function s = chi(x, L)
  t0 = 2; t1 = x; s = 1;
  for m = 1:L, s = s + t1; t = x*t1 - t0; t0 = t1; t1 = t; end
end
function q = mult(G, L, P)
  tot = 0;
  for i = 1:numel(G)
    g = G{i}; d = det(g);
    if d > 0, R = g; f = 1; else, R = -g; f = P; end
    tot = tot + f * chi(trace(R) - 1, L);
  end
  q = round(tot / numel(G));
end
s = sqrt(3);
D3H = clos({[-0.5 -s/2 0; s/2 -0.5 0; 0 0 1], diag([1 -1 -1]), diag([1 1 -1])});
TD = clos({[0 1 0; 1 0 0; 0 0 1], [0 0 1; 1 0 0; 0 1 0], diag([-1 -1 1])});
function str = line(G, LMAX)
  v = [];
  for P = [1 -1], for L = 0:LMAX, v(end+1) = mult(G, L, P); end, end
  str = strjoin(arrayfun(@(z) sprintf('%%d', z), v, 'UniformOutput', false), ',');
end
printf('D3H=%%s\n', line(D3H, LMAX));
printf('TD=%%s\n', line(TD, LMAX));
if numel(D3H) == 12 && numel(TD) == 24, printf('OCTAVE_AUX_PASS\n'); end
""" % LMAX
    proc = _run(["/usr/bin/octave", "--quiet", "--eval", code], timeout=600)
    out = proc.stdout + proc.stderr
    ok, msg = _lines_match(out)
    ok = ok and proc.returncode == 0 and "OCTAVE_AUX_PASS" in out
    return CasResult("Octave", ok, f"Float64 closure, {msg}", out)


def check_lean_oracle_alignment() -> tuple[bool, str]:
    syms = [
        "chiE_eq_weightChar", "chiPi_eq_weightChar", "chi2Pi3_eq_weightChar",
        "chiPi2_eq_weightChar", "chiPi3_eq_weightChar",
        "charTableD3h_row_orthogonal", "charTableTd_row_orthogonal",
        "numD3h_dvd", "numTd_dvd", "multD3h_add_six", "multTd_add_twelve",
        "numD3h_dim_sum", "numTd_dim_sum",
        "multD3h_A1_plus", "multD3h_A1_minus",
        "multD3h_A1_plus_eq_kBands", "multD3h_A1_minus_eq_kBands",
        "multD3h_A1_table", "multTd_A1_table", "multTd_A1_absent",
    ]
    if not LEAN_FILE.exists():
        return False, f"MISSING_FILE:{LEAN_FILE}"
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
    probe = ROOT / "lean/_tmp_axiom_probe_alpha_cluster.lean"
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
    print(f"CAS_CROSS_VALIDATION_SCORECARD: {passed}/{len(results)} PASS (L <= {LMAX}, P = +/-)")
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
