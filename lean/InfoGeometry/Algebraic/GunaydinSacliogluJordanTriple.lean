/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/

import Mathlib.Algebra.Algebra.Basic
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Matrix.Basic
import Mathlib.Tactic.Abel

/-!
# Günaydin–Saçlıoğlu (1982): Tits–Koecher 3-Graded Jordan Triple Systems

Formalizes in native Mathlib v4.36.0 (`Commun. Math. Phys.` 87, 159–179, 1982):
1. **Jordan Algebra Triple Product (Eq. 3.6):**
   `jtriple a b c := jmul a (jmul b c) - jmul b (jmul a c) + jmul (jmul a b) c`
   with `jmul a b = (1/2 : ℝ) • (a * b + b * a)`, proving `jtriple a b c = (1/2 : ℝ) • (a * b * c + c * b * a)`,
   symmetry (Eq. 3.5a), and the Jordan triple Jacobi identity (Eq. 3.5b).
2. **Rectangular Matrix Jordan Triple System `K_{m,n}` (Eq. 3.7):**
   `rectTriple a b c := a * bᵀ * c + c * bᵀ * a`, proving symmetry (Eq. 3.5a)
   and the exact Jordan triple identity (Eq. 3.5b) for arbitrary `m × n` matrices.
3. **3-Graded Tits–Koecher Lie Algebra `L = L⁻ ⊕ L⁰ ⊕ L⁺` (Eqs. 3.1–3.4):**
   proving `[L⁺, L⁺] = 0`, `[L⁻, L⁻] = 0`, `[L⁺, L⁻] ⊆ L⁰`, and
   `[[L⁺(a), L⁻(b)], L⁺(c)] = L⁺(a * b * c + c * b * a)`.
-/

namespace InfoGeometry.Algebraic

open Matrix

section JordanAlgebraTriple

variable {R A : Type*} [CommRing R] [Ring A] [Algebra R A]

/-- Symmetrized Jordan product `a · b = half • (a * b + b * a)` where `half + half = 1`. -/
def jmul (half : R) (a b : A) : A :=
  half • (a * b + b * a)

/-- Jordan triple product `(abc) = a·(b·c) - b·(a·c) + (a·b)·c` (Eq. 3.6). -/
def jtriple (half : R) (a b c : A) : A :=
  jmul half a (jmul half b c) - jmul half b (jmul half a c) + jmul half (jmul half a b) c

theorem jtriple_eq_assoc (half : R) (h_half : half + half = 1) (a b c : A) :
    jtriple half a b c = half • (a * b * c + c * b * a) := by
  unfold jtriple jmul
  have h2 : half * half + half * half = half := by
    rw [← mul_add, h_half, mul_one]
  have hsum :
      (half * half) • (a * b * c + c * b * a) +
        (half * half) • (a * b * c + c * b * a) =
        half • (a * b * c + c * b * a) := by
    rw [← add_smul, h2]
  rw [← hsum]
  simp only [mul_add, add_mul, Algebra.mul_smul_comm, Algebra.smul_mul_assoc,
    smul_add, smul_smul, mul_assoc]
  abel

/-- Eq. (3.5a): Outer symmetry `(abc) = (cba)`. -/
theorem jtriple_symm (half : R) (h_half : half + half = 1) (a b c : A) :
    jtriple half a b c = jtriple half c b a := by
  rw [jtriple_eq_assoc half h_half, jtriple_eq_assoc half h_half, add_comm]

/-- Eq. (3.5b): Jordan triple Jacobi identity. -/
theorem jtriple_jordan_identity (half : R) (h_half : half + half = 1) (a b c d x : A) :
    jtriple half a b (jtriple half c d x) - jtriple half c d (jtriple half a b x) -
      jtriple half a (jtriple half d c b) x + jtriple half (jtriple half c d a) b x = 0 := by
  simp only [jtriple_eq_assoc half h_half, mul_add, add_mul, Algebra.mul_smul_comm,
    Algebra.smul_mul_assoc, smul_add, smul_smul, mul_assoc]
  abel

end JordanAlgebraTriple

section RectangularJordanTriple

variable {m n : Type*} [Fintype m] [Fintype n]
variable {R : Type*} [CommRing R]

/-- Rectangular matrix Jordan triple product `(abc) = a * bᵀ * c + c * bᵀ * a` (Eq. 3.7). -/
def rectTriple (a b c : Matrix m n R) : Matrix m n R :=
  a * bᵀ * c + c * bᵀ * a

theorem rectTriple_symm (a b c : Matrix m n R) :
    rectTriple a b c = rectTriple c b a := by
  unfold rectTriple
  exact add_comm _ _

theorem rectTriple_jordan_identity (a b c d x : Matrix m n R) :
    rectTriple a b (rectTriple c d x) - rectTriple c d (rectTriple a b x) -
      rectTriple a (rectTriple d c b) x + rectTriple (rectTriple c d a) b x = 0 := by
  unfold rectTriple
  have hT : (d * cᵀ * b + b * cᵀ * d)ᵀ = bᵀ * c * dᵀ + dᵀ * c * bᵀ := by
    rw [Matrix.transpose_add, Matrix.transpose_mul, Matrix.transpose_mul,
      Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose]
    simp only [Matrix.mul_assoc]
  rw [hT]
  simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_assoc]
  abel

end RectangularJordanTriple

section TitsKoecherThreeGraded

variable {A : Type*} [Ring A]

/-- 2×2 block matrix over `[Ring A]` for the 3-graded Tits–Koecher algebra `L⁻ ⊕ L⁰ ⊕ L⁺`. -/
def tkMat2 (a b c d : A) : Matrix (Fin 2) (Fin 2) A :=
  Matrix.of fun i j => match i, j with
    | 0, 0 => a
    | 0, 1 => b
    | 1, 0 => c
    | 1, 1 => d

def tkPlus (u : A) : Matrix (Fin 2) (Fin 2) A := tkMat2 0 u 0 0
def tkMinus (v : A) : Matrix (Fin 2) (Fin 2) A := tkMat2 0 0 v 0
def tkZero (h1 h2 : A) : Matrix (Fin 2) (Fin 2) A := tkMat2 h1 0 0 h2

private lemma tkMat2_mul (a₁ b₁ c₁ d₁ a₂ b₂ c₂ d₂ : A) :
    tkMat2 a₁ b₁ c₁ d₁ * tkMat2 a₂ b₂ c₂ d₂ =
      tkMat2 (a₁ * a₂ + b₁ * c₂) (a₁ * b₂ + b₁ * d₂)
             (c₁ * a₂ + d₁ * c₂) (c₁ * b₂ + d₁ * d₂) := by
  ext i j
  rcases (by omega : i = 0 ∨ i = 1) with rfl | rfl <;>
    rcases (by omega : j = 0 ∨ j = 1) with rfl | rfl <;>
    simp [tkMat2, Matrix.mul_apply, Fin.sum_univ_two]

theorem tits_koecher_Lplus_abelian (a b : A) :
    tkPlus a * tkPlus b - tkPlus b * tkPlus a = 0 := by
  unfold tkPlus
  rw [tkMat2_mul, tkMat2_mul]
  simp [tkMat2]

theorem tits_koecher_Lminus_abelian (a b : A) :
    tkMinus a * tkMinus b - tkMinus b * tkMinus a = 0 := by
  unfold tkMinus
  rw [tkMat2_mul, tkMat2_mul]
  simp [tkMat2]

theorem tits_koecher_Lplus_Lminus_in_L0 (a b : A) :
    tkPlus a * tkMinus b - tkMinus b * tkPlus a = tkZero (a * b) (-(b * a)) := by
  unfold tkPlus tkMinus tkZero
  rw [tkMat2_mul, tkMat2_mul]
  ext i j
  rcases (by omega : i = 0 ∨ i = 1) with rfl | rfl <;>
    rcases (by omega : j = 0 ∨ j = 1) with rfl | rfl <;>
    simp [tkMat2]

/-- Eqs. (3.2)–(3.3): `[[L⁺(a), L⁻(b)], L⁺(c)] = L⁺(a*b*c + c*b*a)`. -/
theorem tits_koecher_triple_from_commutator (a b c : A) :
    (tkPlus a * tkMinus b - tkMinus b * tkPlus a) * tkPlus c -
      tkPlus c * (tkPlus a * tkMinus b - tkMinus b * tkPlus a) =
      tkPlus (a * b * c + c * b * a) := by
  rw [tits_koecher_Lplus_Lminus_in_L0]
  unfold tkZero tkPlus
  rw [tkMat2_mul, tkMat2_mul]
  ext i j
  rcases (by omega : i = 0 ∨ i = 1) with rfl | rfl <;>
    rcases (by omega : j = 0 ∨ j = 1) with rfl | rfl <;>
    simp [tkMat2, mul_assoc, sub_eq_add_neg]

def tkPlusOne {A : Type*} [Ring A] : Matrix (Fin 2) (Fin 2) A := tkPlus 1
def tkMinusOne {A : Type*} [Ring A] : Matrix (Fin 2) (Fin 2) A := tkMinus 1

/-- Concrete non-commutativity witness: `L⁺(1) * L⁻(1) ≠ L⁻(1) * L⁺(1)` in `M₂(A)`. -/
theorem tkPlus_tkMinus_noncomm_witness [Nontrivial A] :
    (tkPlusOne : Matrix (Fin 2) (Fin 2) A) * tkMinusOne ≠ tkMinusOne * tkPlusOne := by
  intro h
  have h1 : tkPlus (1 : A) * tkMinus 1 - tkMinus 1 * tkPlus 1 = 0 := sub_eq_zero.mpr h
  rw [tits_koecher_Lplus_Lminus_in_L0] at h1
  have h00 := congr_fun (congr_fun h1 0) 0
  simp [tkZero, tkMat2] at h00

end TitsKoecherThreeGraded

end InfoGeometry.Algebraic
