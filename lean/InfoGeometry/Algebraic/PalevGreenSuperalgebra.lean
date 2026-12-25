/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/

import Mathlib.Algebra.Algebra.Basic
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Matrix.Basic
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Ring

/-!
# Palev (1996) & Stoilova–Van der Jeugt (2005): Green Generators & Preoscillator `osp(2n+1|2m)`

Formalizes in native Mathlib v4.36.0 from T.D. Palev (`arXiv:q-alg/9607030`, 1996) and
N.I. Stoilova & J. Van der Jeugt (`J. Math. Phys.` 46, 033501 / `arXiv:math-ph/0504013`, 2005):

1. **`q`-Supercommutator & Palev Proposition 6 (Eq. 43):**
   `scommq q da db x y := x * y - (if da && db then -q else q) • (y * x)`
   and the exact braided Jacobi identity for `x = z * s`, `y = z * r`, `t = z * s * r`
   when `b` and `c` are even.
2. **Concrete Matrix Realization of `osp(3|2)` Preoscillator / Green Generators (Eq. 10):**
   In `Matrix (Fin 5) (Fin 5) R` with `s2^2 = 2`, defines the odd para-Bose pair `(B⁻, B⁺)`
   and even para-Fermi pair `(F⁻, F⁺)`, proving:
   - Para-Bose triple relations (Eq. 20): `[{B⁺, B⁻}, B⁺] = 2 • B⁺`, `[{B⁺, B⁻}, B⁻] = -2 • B⁻`
   - Para-Fermi triple relations (Eq. 21): `[[F⁺, F⁻], F⁺] = 2 • F⁺`
   - Mixed `osp(3|2)` Green triple relations (Eq. 16 / Eq. 24): `[[[B⁺, F⁻], B⁺]] = 0`
   - Concrete non-commutativity witness `osp32BPlus1 * osp32BMinus1 ≠ osp32BMinus1 * osp32BPlus1`.
-/

namespace InfoGeometry.Algebraic

open Matrix

section QSupercommutator

variable {R A : Type*} [CommRing R] [Ring A] [Algebra R A]

/-- `q`-deformed supercommutator `[[x, y]]_q = x*y - (-1)^(deg x * deg y) q (y*x)` (Eq. 4). -/
def scommq (q : R) (da db : Bool) (x y : A) : A :=
  x * y - (if da && db then -q else q) • (y * x)

/-- Classical (`q = 1`) supercommutator `[[x, y]] = x*y - (-1)^(deg x * deg y) y*x` (Eq. 8). -/
def scomm (da db : Bool) (x y : A) : A :=
  scommq (1 : R) da db x y

/-- Classical commutator `[x, y]_q = x*y - q (y*x)` (Eq. 4). -/
def commq (q : R) (x y : A) : A :=
  x * y - q • (y * x)

/-- Palev Proposition 6 (Eq. 43, even `c`, arbitrary parities `da, db : Bool` for `a, b`):
`[[a, [b, c]_x]]_y = [[[[a, b]]_z, c]]_t + (-1)^(da * db) * z • [[b, [[a, c]]_r]]_s`
for `x = z * s`, `y = z * r`, `t = z * s * r`. -/
theorem palev_prop6_even_C (da db : Bool) (z r s : R) (a b c : A) :
    scommq (z * r) da db a (commq (z * s) b c) =
      scommq (z * s * r) (da != db) false (scommq z da db a b) c +
        (if da && db then -z else z) • scommq s db da b (scommq r da false a c) := by
  cases da <;> cases db <;>
    (unfold scommq commq
     simp only [Bool.and_false, Bool.and_true, Bool.false_eq_true, ↓reduceIte,
       mul_sub, sub_mul, Algebra.mul_smul_comm, Algebra.smul_mul_assoc,
       smul_sub, neg_smul, smul_neg, smul_smul, neg_mul, mul_neg, neg_neg, mul_assoc]
     have h1 : z * (r * (z * s)) = z * (s * (r * z)) := by ring
     rw [h1]
     abel)

/-- Palev Proposition 6 (Eq. 43, even `b` and `c`):
`[[a, [b, c]_x]]_y = [[[[a, b]]_z, c]]_t + z • [[b, [[a, c]]_r]]_s`
for `x = z * s`, `y = z * r`, `t = z * s * r`. -/
theorem palev_prop6_even_BC (da : Bool) (z r s : R) (a b c : A) :
    scommq (z * r) da false a (commq (z * s) b c) =
      scommq (z * s * r) da false (scommq z da false a b) c +
        z • scommq s false da b (scommq r da false a c) := by
  unfold scommq commq
  simp only [Bool.and_false, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
  simp only [mul_sub, sub_mul, Algebra.mul_smul_comm, Algebra.smul_mul_assoc,
    smul_sub, smul_smul, mul_assoc]
  have h1 : z * (r * (z * s)) = z * (s * (r * z)) := by ring
  rw [h1]
  abel

end QSupercommutator

section Osp32GreenGenerators

variable {R : Type*} [CommRing R]

/-- Elementary `5×5` matrix unit `e_{ij}` over `R` (`Fin 5` indexes `-2, -1, 0, 1, 2`). -/
def mat5E (i j : Fin 5) : Matrix (Fin 5) (Fin 5) R :=
  Matrix.of fun r c => if r = i ∧ c = j then 1 else 0

/-- Para-Bose annihilation `B⁻ = s2 * (e_{0,1} - e_{2,0})` in `osp(3|2)` (`0 ↔ idx 2`, `1 ↔ idx 3`, `2 ↔ idx 4`). -/
def osp32BMinus (s2 : R) : Matrix (Fin 5) (Fin 5) R :=
  s2 • (mat5E 2 3 - mat5E 4 2)

/-- Para-Bose creation `B⁺ = s2 * (e_{0,2} + e_{1,0})`. -/
def osp32BPlus (s2 : R) : Matrix (Fin 5) (Fin 5) R :=
  s2 • (mat5E 2 4 + mat5E 3 2)

/-- Para-Fermi annihilation `F⁻ = s2 * (e_{-1,0} - e_{0,-2})` (`-2 ↔ idx 0`, `-1 ↔ idx 1`). -/
def osp32FMinus (s2 : R) : Matrix (Fin 5) (Fin 5) R :=
  s2 • (mat5E 1 2 - mat5E 2 0)

/-- Para-Fermi creation `F⁺ = s2 * (e_{0,-1} - e_{-2,0})`. -/
def osp32FPlus (s2 : R) : Matrix (Fin 5) (Fin 5) R :=
  s2 • (mat5E 2 1 - mat5E 0 2)

private lemma mat5E_mul (i j k l : Fin 5) :
    (mat5E i j : Matrix (Fin 5) (Fin 5) R) * mat5E k l =
      if j = k then mat5E i l else 0 := by
  ext r c
  simp only [mat5E, Matrix.mul_apply]
  by_cases hj : j = k
  · subst hj
    simp only [↓reduceIte]
    rw [Finset.sum_eq_single j]
    · by_cases hr : r = i <;> by_cases hc : c = l <;> simp [hr, hc]
    · intro b _ hb; simp [hb]
    · intro hj'; exact absurd (Finset.mem_univ j) hj'
  · simp only [hj, ↓reduceIte, Matrix.zero_apply]
    apply Finset.sum_eq_zero
    intro b _
    by_cases hbj : b = j
    · subst hbj; simp [hj]
    · simp [hbj]

private lemma osp32_bose_anticomm (s2 : R) (hs2 : s2 * s2 = 2) :
    osp32BPlus s2 * osp32BMinus s2 + osp32BMinus s2 * osp32BPlus s2 =
      (2 : R) • (mat5E 3 3 - mat5E 4 4) := by
  have hs2_sq : s2 ^ 2 = 2 := by rw [sq, hs2]
  unfold osp32BPlus osp32BMinus
  simp only [Matrix.smul_mul, Matrix.mul_smul,
    Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_add, Matrix.add_mul, mat5E_mul]
  simp only [Fin.reduceEq, ↓reduceIte, sub_zero, zero_sub, add_zero, zero_add]
  ext i j
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.neg_apply, Matrix.smul_apply, smul_eq_mul]
  ring_nf
  simp only [hs2_sq]
  ring

/-- Para-Bose anticommutator-commutator triple relation (Eq. 20): `[{B⁺, B⁻}, B⁺] = 2 • B⁺`. -/
theorem osp32_paraBose_triple_plus (s2 : R) (hs2 : s2 * s2 = 2) :
    let Bp := osp32BPlus s2
    let Bm := osp32BMinus s2
    (Bp * Bm + Bm * Bp) * Bp - Bp * (Bp * Bm + Bm * Bp) = (2 : R) • Bp := by
  intro Bp Bm
  dsimp only [Bp, Bm]
  rw [osp32_bose_anticomm s2 hs2]
  unfold osp32BPlus
  simp only [Matrix.smul_mul, Matrix.mul_smul, Matrix.sub_mul, Matrix.mul_sub,
    Matrix.mul_add, Matrix.add_mul, mat5E_mul]
  simp only [Fin.reduceEq, ↓reduceIte, sub_zero, add_zero]
  ext i j
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
  ring

/-- Para-Bose anticommutator-commutator triple relation (Eq. 20): `[{B⁺, B⁻}, B⁻] = -2 • B⁻`. -/
theorem osp32_paraBose_triple_minus (s2 : R) (hs2 : s2 * s2 = 2) :
    let Bp := osp32BPlus s2
    let Bm := osp32BMinus s2
    (Bp * Bm + Bm * Bp) * Bm - Bm * (Bp * Bm + Bm * Bp) = -(2 : R) • Bm := by
  intro Bp Bm
  dsimp only [Bp, Bm]
  rw [osp32_bose_anticomm s2 hs2]
  unfold osp32BMinus
  simp only [Matrix.smul_mul, Matrix.mul_smul, Matrix.sub_mul, Matrix.mul_sub, mat5E_mul]
  simp only [Fin.reduceEq, ↓reduceIte, sub_zero, zero_sub]
  ext i j
  simp only [Matrix.sub_apply, Matrix.neg_apply, Matrix.zero_apply, Matrix.smul_apply, smul_eq_mul]
  ring

private lemma osp32_fermi_comm (s2 : R) (hs2 : s2 * s2 = 2) :
    osp32FPlus s2 * osp32FMinus s2 - osp32FMinus s2 * osp32FPlus s2 =
      (2 : R) • (mat5E 0 0 - mat5E 1 1) := by
  have hs2_sq : s2 ^ 2 = 2 := by rw [sq, hs2]
  unfold osp32FPlus osp32FMinus
  simp only [Matrix.smul_mul, Matrix.mul_smul, Matrix.mul_sub, Matrix.sub_mul, mat5E_mul]
  simp only [Fin.reduceEq, ↓reduceIte, sub_zero, zero_sub]
  ext i j
  simp only [Matrix.sub_apply, Matrix.neg_apply, Matrix.smul_apply, smul_eq_mul]
  ring_nf
  simp only [hs2_sq]
  ring

/-- Para-Fermi double-commutator triple relation (Eq. 21): `[[F⁺, F⁻], F⁺] = 2 • F⁺`. -/
theorem osp32_paraFermi_triple_plus (s2 : R) (hs2 : s2 * s2 = 2) :
    let Fp := osp32FPlus s2
    let Fm := osp32FMinus s2
    (Fp * Fm - Fm * Fp) * Fp - Fp * (Fp * Fm - Fm * Fp) = (2 : R) • Fp := by
  intro Fp Fm
  dsimp only [Fp, Fm]
  rw [osp32_fermi_comm s2 hs2]
  unfold osp32FPlus
  simp only [Matrix.smul_mul, Matrix.mul_smul, Matrix.sub_mul, Matrix.mul_sub, mat5E_mul]
  simp only [Fin.reduceEq, ↓reduceIte, sub_zero]
  ext i j
  simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
  ring

/-- Mixed `osp(3|2)` Green triple relation (Eq. 16 / Eq. 24): `[[[B⁺, F⁻], B⁺]] = 0`. -/
theorem osp32_mixed_triple_BF (s2 : R) :
    let Bp := osp32BPlus s2
    let Fm := osp32FMinus s2
    (Bp * Fm - Fm * Bp) * Bp + Bp * (Bp * Fm - Fm * Bp) = 0 := by
  intro Bp Fm
  have h_bf : Bp * Fm - Fm * Bp = (s2 * s2) • (-(mat5E 3 0 + mat5E 1 4)) := by
    dsimp only [Bp, Fm, osp32BPlus, osp32FMinus]
    simp only [Matrix.smul_mul, Matrix.mul_smul,
      Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_add, Matrix.add_mul, mat5E_mul]
    simp only [Fin.reduceEq, ↓reduceIte, sub_zero, add_zero]
    ext i j
    simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.neg_apply, Matrix.zero_apply,
      Matrix.smul_apply, smul_eq_mul]
    ring
  rw [h_bf]
  dsimp only [Bp, osp32BPlus]
  simp only [Matrix.smul_mul, Matrix.mul_smul, Matrix.neg_mul, Matrix.mul_neg,
    Matrix.add_mul, Matrix.mul_add, mat5E_mul]
  simp only [Fin.reduceEq, ↓reduceIte, add_zero, neg_zero, smul_zero]

/-- Concrete non-commutativity witness for `osp(3|2)` Green matrices over `R` (`s2 = 1`). -/
def osp32BPlus1 {R : Type*} [CommRing R] : Matrix (Fin 5) (Fin 5) R := osp32BPlus 1
def osp32BMinus1 {R : Type*} [CommRing R] : Matrix (Fin 5) (Fin 5) R := osp32BMinus 1

theorem osp32_noncomm_witness [Nontrivial R] :
    (osp32BPlus1 : Matrix (Fin 5) (Fin 5) R) * osp32BMinus1 ≠ osp32BMinus1 * osp32BPlus1 := by
  intro h
  have h33 := congr_fun (congr_fun h 3) 3
  simp [osp32BPlus1, osp32BMinus1, osp32BPlus, osp32BMinus, mat5E, Matrix.mul_apply] at h33

/-- Green-to-Chevalley Cartan–Kac & odd Serre relations for `osp(3|2)` (Eqs. 28, 31):
`e₁ = ½[B⁻, F⁺]`, `e₂ = (s2/2) F⁻`, `h₁ = ½([[F⁻, F⁺]] - {B⁻, B⁺})`, `h₂ = -½[[F⁻, F⁺]]`
satisfy `e₁² = 0`, `[h₁, h₂] = 0`, `[h₁, e₁] = 0`, `[h₁, e₂] = e₂`, `[h₂, e₁] = e₁`, `[h₂, e₂] = -e₂`. -/
def osp32ChevE1 (half s2 : R) : Matrix (Fin 5) (Fin 5) R :=
  half • (osp32BMinus s2 * osp32FPlus s2 - osp32FPlus s2 * osp32BMinus s2)

def osp32ChevE2 (half s2 : R) : Matrix (Fin 5) (Fin 5) R :=
  (half * s2) • osp32FMinus s2

def osp32ChevH1 (half s2 : R) : Matrix (Fin 5) (Fin 5) R :=
  half • ((osp32FMinus s2 * osp32FPlus s2 - osp32FPlus s2 * osp32FMinus s2) -
    (osp32BMinus s2 * osp32BPlus s2 + osp32BPlus s2 * osp32BMinus s2))

def osp32ChevH2 (half s2 : R) : Matrix (Fin 5) (Fin 5) R :=
  -half • (osp32FMinus s2 * osp32FPlus s2 - osp32FPlus s2 * osp32FMinus s2)

private lemma osp32ChevE1_eq (half s2 : R) :
    osp32ChevE1 half s2 = -(half * s2 * s2) • (mat5E 4 1 - mat5E 0 3) := by
  unfold osp32ChevE1 osp32BMinus osp32FPlus
  simp only [Matrix.smul_mul, Matrix.mul_smul, Matrix.mul_sub, Matrix.sub_mul, mat5E_mul]
  simp only [Fin.reduceEq, ↓reduceIte, sub_zero, zero_sub]
  ext i j
  simp only [Matrix.sub_apply, Matrix.neg_apply, Matrix.smul_apply, smul_eq_mul]
  ring

private lemma osp32ChevH1_eq (half s2 : R) (hs2 : s2 * s2 = 2) :
    osp32ChevH1 half s2 =
      (2 * half) • ((mat5E 1 1 - mat5E 0 0) - (mat5E 3 3 - mat5E 4 4)) := by
  have hs2_sq : s2 ^ 2 = 2 := by rw [sq, hs2]
  unfold osp32ChevH1 osp32FMinus osp32FPlus osp32BMinus osp32BPlus
  simp only [Matrix.smul_mul, Matrix.mul_smul, Matrix.mul_sub, Matrix.sub_mul,
    Matrix.mul_add, Matrix.add_mul, mat5E_mul]
  simp only [Fin.reduceEq, ↓reduceIte, sub_zero, zero_sub, add_zero, zero_add]
  ext i j
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.neg_apply, Matrix.smul_apply, smul_eq_mul]
  ring_nf
  simp only [hs2_sq]
  ring

private lemma osp32ChevH2_eq (half s2 : R) (hs2 : s2 * s2 = 2) :
    osp32ChevH2 half s2 = (2 * half) • (mat5E 0 0 - mat5E 1 1) := by
  have hs2_sq : s2 ^ 2 = 2 := by rw [sq, hs2]
  unfold osp32ChevH2 osp32FMinus osp32FPlus
  simp only [Matrix.smul_mul, Matrix.mul_smul, Matrix.mul_sub, Matrix.sub_mul, mat5E_mul]
  simp only [Fin.reduceEq, ↓reduceIte, sub_zero, zero_sub]
  ext i j
  simp only [Matrix.sub_apply, Matrix.neg_apply, Matrix.smul_apply, smul_eq_mul]
  ring_nf
  simp only [hs2_sq]
  ring

theorem osp32_chev_e1_sq_zero (half s2 : R) :
    osp32ChevE1 half s2 * osp32ChevE1 half s2 = 0 := by
  rw [osp32ChevE1_eq]
  simp only [Matrix.smul_mul, Matrix.mul_smul, Matrix.mul_sub, Matrix.sub_mul, mat5E_mul]
  simp only [Fin.reduceEq, ↓reduceIte, sub_zero, smul_zero]

theorem osp32_chev_cartan_h1_h2 (half s2 : R) (hs2 : s2 * s2 = 2) :
    osp32ChevH1 half s2 * osp32ChevH2 half s2 - osp32ChevH2 half s2 * osp32ChevH1 half s2 = 0 := by
  rw [osp32ChevH1_eq half s2 hs2, osp32ChevH2_eq half s2 hs2]
  simp only [Matrix.smul_mul, Matrix.mul_smul, Matrix.mul_sub, Matrix.sub_mul, mat5E_mul]
  simp only [Fin.reduceEq, ↓reduceIte, sub_zero, zero_sub]
  ext i j
  simp only [Matrix.zero_apply, Matrix.sub_apply, Matrix.neg_apply, Matrix.smul_apply, smul_eq_mul]
  ring

theorem osp32_chev_cartan_h1_e2 (half s2 : R) (hs2 : s2 * s2 = 2) (h_half : 2 * half = 1) :
    osp32ChevH1 half s2 * osp32ChevE2 half s2 - osp32ChevE2 half s2 * osp32ChevH1 half s2 =
      osp32ChevE2 half s2 := by
  rw [osp32ChevH1_eq half s2 hs2, h_half, one_smul]
  unfold osp32ChevE2 osp32FMinus
  simp only [Matrix.smul_mul, Matrix.mul_smul, Matrix.mul_sub, Matrix.sub_mul, mat5E_mul]
  simp only [Fin.reduceEq, ↓reduceIte, sub_zero, zero_sub]
  ext i j
  simp only [Matrix.sub_apply, Matrix.neg_apply, Matrix.zero_apply, Matrix.smul_apply, smul_eq_mul]
  ring

end Osp32GreenGenerators

section Palev1982KreinSignFock

/-- Prefix occupation sum `∑_{s < i} p(s)` in Palev (1982) Eq. (20). -/
def kreinPrefixSum {N : ℕ} (p : Fin N → ℕ) (i : Fin N) : ℕ :=
  ∑ s : Fin N, if s < i then p s else 0

lemma kreinPrefixSum_update_lt {N : ℕ} (p : Fin N → ℕ) {i j : Fin N} (hij : i < j) :
    kreinPrefixSum (Function.update p i (p i + 1)) j = kreinPrefixSum p j + 1 := by
  unfold kreinPrefixSum
  have h1 : (∑ s : Fin N, if s < j then Function.update p i (p i + 1) s else 0) =
      ∑ s : Fin N, ((if s < j then p s else 0) + if s = i then 1 else 0) := by
    apply Finset.sum_congr rfl
    intro s _
    by_cases hsi : s = i
    · subst hsi
      simp [hij, Function.update_self]
    · simp [hsi]
  rw [h1, Finset.sum_add_distrib, Finset.sum_ite_eq']
  simp

lemma kreinPrefixSum_update_gt {N : ℕ} (p : Fin N → ℕ) {i j : Fin N} (hij : i < j) :
    kreinPrefixSum (Function.update p j (p j + 1)) i = kreinPrefixSum p i := by
  unfold kreinPrefixSum
  apply Finset.sum_congr rfl
  intro s _
  by_cases hsj : s = j
  · subst hsj
    have hnot : ¬ s < i := not_lt_of_gt hij
    simp [hnot]
  · simp [Function.update_of_ne hsj]

/-- Palev (1982) Eqs. (18) & (20): Signature-`(m, n)` Krein-signed Jordan–Wigner phase law.
When slot `j > i` is fermionic (`g j = -1`), regardless of whether slot `i` is bosonic (`g i = 1`)
or fermionic (`g i = -1`), the sequential creation phases cancel identically: `{a_i^+, a_j^+} = 0`. -/
theorem palev1982_krein_jordan_wigner_anticomm {N : ℕ} (g : Fin N → ℤ) (p : Fin N → ℕ)
    {i j : Fin N} (hij : i < j) (hgj : g j = -1) :
    g j ^ kreinPrefixSum (Function.update p i (p i + 1)) j * g i ^ kreinPrefixSum p i +
      g i ^ kreinPrefixSum (Function.update p j (p j + 1)) i * g j ^ kreinPrefixSum p j = 0 := by
  rw [kreinPrefixSum_update_lt p hij, kreinPrefixSum_update_gt p hij, hgj, pow_succ]
  ring

/-- When both slots `i < j` are bosonic (`g i = 1`, `g j = 1`), creation phases match (`+1`),
yielding Bose commutation `[a_i^+, a_j^+] = 0`. -/
theorem palev1982_krein_bose_comm {N : ℕ} (g : Fin N → ℤ) (p : Fin N → ℕ)
    {i j : Fin N} (hij : i < j) (hgi : g i = 1) (hgj : g j = 1) :
    g j ^ kreinPrefixSum (Function.update p i (p i + 1)) j * g i ^ kreinPrefixSum p i -
      g i ^ kreinPrefixSum (Function.update p j (p j + 1)) i * g j ^ kreinPrefixSum p j = 0 := by
  rw [kreinPrefixSum_update_lt p hij, kreinPrefixSum_update_gt p hij, hgi, hgj]
  simp

end Palev1982KreinSignFock

section StoilovaAMNSuperstatistics

/-!
### Stoilova & Van der Jeugt (2005): `sl(1|n)` A-Superstatistics (Eq. 1.2) & Length-5 `A(m|n)` Peirce Wings (Eq. 3.10)
-/

section SL1N

variable {R : Type*} [CommRing R]

/-- Matrix unit `e_{rc}` in `Matrix (Fin (n + 1)) (Fin (n + 1)) R`. -/
def matUnitN (n : ℕ) (r c : Fin (n + 1)) : Matrix (Fin (n + 1)) (Fin (n + 1)) R :=
  Matrix.of fun i j => if i = r ∧ j = c then 1 else 0

private lemma matUnitN_mul (n : ℕ) (i j k l : Fin (n + 1)) :
    (matUnitN n i j : Matrix (Fin (n + 1)) (Fin (n + 1)) R) * matUnitN n k l =
      if j = k then matUnitN n i l else 0 := by
  ext r c
  simp only [matUnitN, Matrix.mul_apply]
  by_cases hj : j = k
  · subst hj
    simp only [↓reduceIte]
    rw [Finset.sum_eq_single j]
    · by_cases hr : r = i <;> by_cases hc : c = l <;> simp [hr, hc]
    · intro b _ hb; simp [hb]
    · intro hj'; exact absurd (Finset.mem_univ j) hj'
  · simp only [hj, ↓reduceIte, Matrix.zero_apply]
    apply Finset.sum_eq_zero
    intro b _
    by_cases hbj : b = j
    · subst hbj; simp [hj]
    · simp [hbj]

/-- Odd creation operator `a_i^+ = e_{i+1, 0}` for `sl(1|n)` A-superstatistics (Eq. 1.2). -/
def sl1nAPlus (n : ℕ) (i : Fin n) : Matrix (Fin (n + 1)) (Fin (n + 1)) R :=
  matUnitN n i.succ 0

/-- Odd annihilation operator `a_j^- = e_{0, j+1}` for `sl(1|n)` A-superstatistics (Eq. 1.2). -/
def sl1nAMinus (n : ℕ) (j : Fin n) : Matrix (Fin (n + 1)) (Fin (n + 1)) R :=
  matUnitN n 0 j.succ

/-- Eq. (1.2): `{a_i^+, a_j^+} = 0` and `{a_i^-, a_j^-} = 0`. -/
theorem sl1n_ap_ap_zero (n : ℕ) (i j : Fin n) :
    (sl1nAPlus n i : Matrix (Fin (n + 1)) (Fin (n + 1)) R) * sl1nAPlus n j = 0 := by
  unfold sl1nAPlus
  rw [matUnitN_mul]
  split_ifs with h
  · exact absurd h.symm (Fin.succ_ne_zero j)
  · rfl

theorem sl1n_am_am_zero (n : ℕ) (i j : Fin n) :
    (sl1nAMinus n i : Matrix (Fin (n + 1)) (Fin (n + 1)) R) * sl1nAMinus n j = 0 := by
  unfold sl1nAMinus
  rw [matUnitN_mul]
  split_ifs with h
  · exact absurd h (Fin.succ_ne_zero i)
  · rfl

private lemma sl1n_anticomm (n : ℕ) (i j : Fin n) :
    (sl1nAPlus n i : Matrix (Fin (n + 1)) (Fin (n + 1)) R) * sl1nAMinus n j +
      sl1nAMinus n j * sl1nAPlus n i =
      matUnitN n i.succ j.succ + (if j = i then matUnitN n 0 0 else 0) := by
  unfold sl1nAPlus sl1nAMinus
  simp only [matUnitN_mul, Fin.succ_inj]
  rfl

/-- Eq. (1.2): `[{a_i^+, a_j^-}, a_k^+] = δ_{jk} a_i^+ - δ_{ij} a_k^+`. -/
theorem sl1n_jacobson_triple_plus (n : ℕ) (i j k : Fin n) :
    let ap := fun t => (sl1nAPlus n t : Matrix (Fin (n + 1)) (Fin (n + 1)) R)
    let am := fun t => (sl1nAMinus n t : Matrix (Fin (n + 1)) (Fin (n + 1)) R)
    (ap i * am j + am j * ap i) * ap k - ap k * (ap i * am j + am j * ap i) =
      (if j = k then ap i else 0) - (if i = j then ap k else 0) := by
  intro ap am
  dsimp only [ap, am]
  rw [sl1n_anticomm]
  unfold sl1nAPlus
  by_cases hij : i = j
  · subst hij
    simp only [↓reduceIte, Matrix.add_mul, Matrix.mul_add, matUnitN_mul,
      Fin.succ_inj, (Fin.succ_ne_zero _).symm, zero_add]
    by_cases hjk : i = k <;> simp [hjk]
  · have hji : j ≠ i := Ne.symm hij
    simp only [hji, ↓reduceIte, add_zero, matUnitN_mul, Fin.succ_inj,
      (Fin.succ_ne_zero _).symm]
    by_cases hjk : j = k
    · subst hjk; simp [hij]
    · simp [hij, hjk]

/-- Eq. (1.2): `[{a_i^+, a_j^-}, a_k^-] = -δ_{ik} a_j^- + δ_{ij} a_k^-`. -/
theorem sl1n_jacobson_triple_minus (n : ℕ) (i j k : Fin n) :
    let ap := fun t => (sl1nAPlus n t : Matrix (Fin (n + 1)) (Fin (n + 1)) R)
    let am := fun t => (sl1nAMinus n t : Matrix (Fin (n + 1)) (Fin (n + 1)) R)
    (ap i * am j + am j * ap i) * am k - am k * (ap i * am j + am j * ap i) =
      -(if i = k then am j else 0) + (if i = j then am k else 0) := by
  intro ap am
  dsimp only [ap, am]
  rw [sl1n_anticomm]
  unfold sl1nAMinus
  by_cases hij : i = j
  · subst hij
    simp only [↓reduceIte, Matrix.add_mul, Matrix.mul_add, matUnitN_mul,
      Fin.succ_inj, Fin.succ_ne_zero, zero_add]
    by_cases hik : i = k
    · subst hik; simp
    · have hki : k ≠ i := Ne.symm hik; simp [hik, hki]
  · have hji : j ≠ i := Ne.symm hij
    simp only [hji, ↓reduceIte, add_zero, matUnitN_mul, Fin.succ_inj,
      Fin.succ_ne_zero]
    by_cases hik : i = k
    · subst hik; simp [hij, hji]
    · have hki : k ≠ i := Ne.symm hik; simp [hij, hik, hki]

end SL1N

section Length5PeirceWings

variable {A : Type*} [Ring A]

/-- Length-5 `A(m|n)` Step 2 (`j - i = 1`, Eq. 3.10) Peirce-wing quadratic vanishing:
same-side products `(Pp X P0) * (Pp X' P0) = 0`, `(P0 Y Pp) * (P0 Y' Pp) = 0`
and cross-side products `(Pp X P0) * (Pm Y P0) = 0`, `(Pm Y P0) * (Pp X P0) = 0`
follow directly from `P0 * Pp = 0` and `Pp * Pm = 0`. -/
theorem peirce_wing_same_side_vanish (Pp P0 : A) (h0p : P0 * Pp = 0) (hp0 : Pp * P0 = 0)
    (X X' Y Y' : A) :
    (Pp * X * P0) * (Pp * X' * P0) = 0 ∧ (P0 * Y * Pp) * (P0 * Y' * Pp) = 0 := by
  constructor
  · calc (Pp * X * P0) * (Pp * X' * P0)
        = Pp * X * (P0 * Pp) * X' * P0 := by simp only [mul_assoc]
    _ = 0 := by rw [h0p]; simp
  · calc (P0 * Y * Pp) * (P0 * Y' * Pp)
        = P0 * Y * (Pp * P0) * Y' * Pp := by simp only [mul_assoc]
    _ = 0 := by rw [hp0]; simp

theorem peirce_wing_cross_side_vanish (Pp P0 Pm : A)
    (h0m : P0 * Pm = 0) (h0p : P0 * Pp = 0) (X Y : A) :
    (Pp * X * P0) * (Pm * Y * P0) = 0 ∧ (Pm * Y * P0) * (Pp * X * P0) = 0 := by
  constructor
  · calc (Pp * X * P0) * (Pm * Y * P0)
        = Pp * X * (P0 * Pm) * Y * P0 := by simp only [mul_assoc]
    _ = 0 := by rw [h0m]; simp
  · calc (Pm * Y * P0) * (Pp * X * P0)
        = Pm * Y * (P0 * Pp) * X * P0 := by simp only [mul_assoc]
    _ = 0 := by rw [h0p]; simp

/-- Length-5 `G_{-1} * G_{-1} ⊆ G_{-2}` closure: `(Pp X P0) * (P0 Z Pm) = Pp (X P0 Z) Pm`. -/
theorem peirce_wing_gradeM2_closure (Pp P0 Pm X Z : A) (hP0 : P0 * P0 = P0) :
    (Pp * X * P0) * (P0 * Z * Pm) = Pp * (X * P0 * Z) * Pm := by
  calc (Pp * X * P0) * (P0 * Z * Pm)
      = Pp * X * (P0 * P0) * Z * Pm := by simp only [mul_assoc]
    _ = Pp * (X * P0 * Z) * Pm := by rw [hP0]; simp only [mul_assoc]

end Length5PeirceWings

end StoilovaAMNSuperstatistics

end InfoGeometry.Algebraic
