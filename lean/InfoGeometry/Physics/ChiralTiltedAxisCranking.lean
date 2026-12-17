/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Contributors
-/
module

public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Basic.Complex.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Data.Matrix.Basic
public import Mathlib.Data.Matrix.Block
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NoncommRing
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Complex 3D Tilted-Axis Cranking, Chiral Triple Product, Krein–Complex Bridge & Plücker–Klein Quadric

This module formalizes four exact algebraic-geometric structures backing nuclear 3D tilted-axis
cranking (3D-TAC), chirality breaking, doubled-real CRT-compatible linear algebra, and Grassmannian
Plücker–Klein incidence relations:

1. **Complex Nambu Projectors, Cayley Retraction & 3D Tilted Routhian**:
   - `sigmaXC n`, `conjMat M`, `IsComplexHfbProjector`, `IsComplexHfbHamiltonian`.
   - `isComplexHfbProjector_conj_unitary` and `isComplexHfbProjector_cayley`: unitary and Cayley
     transformations commuting with particle–hole conjugation preserve the complex HFB Grassmannian.
   - `crankingOpC` and `tiltedRouthian` (`H - ∑ k, (ω k : ℂ) • crankingOpC (Jvec k)`), with
     `isComplexHfbHamiltonian_tiltedRouthian` proving preservation of `IsComplexHfbHamiltonian`.

2. **3D Chiral Triple Product (`Fin 3 → ℝ`)**:
   - `dot3`, `cross3`, `chiralTriple`, `reflectCoord`.
   - Odd parity under total inversion (`chiralTriple_neg`) and single-coordinate reflection
     (`chiralTriple_reflectCoord`), vanishing on coordinate planes (`chiralTriple_planar_xy`,
     `chiralTriple_planar_yz`, `chiralTriple_planar_xz`), and Cauchy–Schwarz bounds
     (`chiralTriple_sq_le`, `chiralTriple_abs_le`).

3. **Doubled-Real Krein–Complex Configuration (`[CommRing R]`)**:
   - `realDouble A B = fromBlocks A (-B) B A`, `JC n = fromBlocks 0 (-1) 1 0`,
     `JK n = fromBlocks 1 0 0 (-1)`.
   - Algebra homomorphism (`realDouble_one`, `realDouble_add`, `realDouble_mul`), complex structure
     (`JC_sq`, `realDouble_comm_JC`), Hermiticity (`realDouble_transpose_of_herm`), and split-quaternion
     anticommutation (`JK_sq`, `JK_JC_anticomm`, `JK_mul_JC_sq`).

4. **Relativistic Plücker–Klein Quadric & Graph Sections (`[CommRing R]`)**:
   - Division-free Klein quadric `kleinQuadric`, polarized bilinear form `kleinBilin`, and
     graph Plücker section `pluckerSection X` for `2 × 2` matrices `X`.
   - `kleinBilin_self`, `kleinQuadric_pluckerSection`, and `kleinBilin_pluckerSection`.
-/

namespace InfoGeometry.Physics.ChiralTiltedAxisCranking

open Matrix
open scoped BigOperators

section ComplexNambu

/-- Particle–hole swap involution `Σₓ = [[0, 1], [1, 0]]` on complex Nambu space `Fin n ⊕ Fin n`. -/
def sigmaXC (n : ℕ) : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℂ :=
  fromBlocks 0 1 1 0

/-- Entrywise complex conjugate `M̄` of a complex matrix `M`. -/
def conjMat {ι κ : Type*} (M : Matrix ι κ ℂ) : Matrix ι κ ℂ :=
  M.map (starRingEnd ℂ)

@[simp]
theorem sigmaXC_sq (n : ℕ) : sigmaXC n * sigmaXC n = 1 := by
  simp [sigmaXC, fromBlocks_multiply, fromBlocks_one]

@[simp]
theorem sigmaXC_conjTranspose (n : ℕ) : (sigmaXC n)ᴴ = sigmaXC n := by
  simp [sigmaXC, fromBlocks_conjTranspose]

@[simp]
theorem conjMat_sigmaXC (n : ℕ) : conjMat (sigmaXC n) = sigmaXC n := by
  simp [conjMat, sigmaXC, fromBlocks_map]

@[simp]
theorem conjMat_conjMat {ι κ : Type*} (M : Matrix ι κ ℂ) : conjMat (conjMat M) = M := by
  ext i j
  simp [conjMat]

@[simp]
theorem conjMat_zero {ι κ : Type*} : conjMat (0 : Matrix ι κ ℂ) = 0 := by
  ext i j
  simp [conjMat]

@[simp]
theorem conjMat_one {ι : Type*} [DecidableEq ι] : conjMat (1 : Matrix ι ι ℂ) = 1 := by
  ext i j
  by_cases h : i = j <;> simp [conjMat, Matrix.one_apply, h]

@[simp]
theorem conjMat_add {ι κ : Type*} (A B : Matrix ι κ ℂ) :
    conjMat (A + B) = conjMat A + conjMat B := by
  ext i j
  simp [conjMat]

@[simp]
theorem conjMat_sub {ι κ : Type*} (A B : Matrix ι κ ℂ) :
    conjMat (A - B) = conjMat A - conjMat B := by
  ext i j
  simp [conjMat]

@[simp]
theorem conjMat_neg {ι κ : Type*} (A : Matrix ι κ ℂ) :
    conjMat (-A) = -conjMat A := by
  ext i j
  simp [conjMat]

@[simp]
theorem conjMat_smul {ι κ : Type*} (c : ℂ) (A : Matrix ι κ ℂ) :
    conjMat (c • A) = (starRingEnd ℂ c) • conjMat A := by
  ext i j
  simp [conjMat]

@[simp]
theorem conjMat_sum {ι κ γ : Type*} (s : Finset γ) (f : γ → Matrix ι κ ℂ) :
    conjMat (∑ k ∈ s, f k) = ∑ k ∈ s, conjMat (f k) := by
  ext i j
  simp [conjMat]

@[simp]
theorem conjMat_mul {ι κ μ : Type*} [Fintype κ]
    (A : Matrix ι κ ℂ) (B : Matrix κ μ ℂ) :
    conjMat (A * B) = conjMat A * conjMat B := by
  ext i j
  simp [conjMat, Matrix.mul_apply]

@[simp]
theorem conjMat_conjTranspose {ι κ : Type*} (A : Matrix ι κ ℂ) :
    conjMat (Aᴴ) = Aᵀ := by
  ext i j
  simp [conjMat, Matrix.conjTranspose_apply, Complex.star_def]

@[simp]
theorem conjTranspose_conjMat {ι κ : Type*} (A : Matrix ι κ ℂ) :
    (conjMat A)ᴴ = Aᵀ := by
  ext i j
  simp [conjMat, Matrix.conjTranspose_apply, Complex.star_def]

@[simp]
theorem conjMat_fromBlocks {ι₁ ι₂ κ₁ κ₂ : Type*}
    (A : Matrix ι₁ κ₁ ℂ) (B : Matrix ι₁ κ₂ ℂ)
    (C : Matrix ι₂ κ₁ ℂ) (D : Matrix ι₂ κ₂ ℂ) :
    conjMat (fromBlocks A B C D) =
      fromBlocks (conjMat A) (conjMat B) (conjMat C) (conjMat D) := by
  simp [conjMat, fromBlocks_map]

/-- Predicate for a complex HFB generalized density projector `R` on `Fin n ⊕ Fin n`:
Hermitian idempotent satisfying particle–hole complementarity `Σₓ R̄ Σₓ = 1 - R`. -/
structure IsComplexHfbProjector {n : ℕ}
    (R : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℂ) : Prop where
  idem : R * R = R
  herm : Rᴴ = R
  ph_compl : sigmaXC n * conjMat R * sigmaXC n = 1 - R

/-- Predicate for a complex HFB generalized Hamiltonian `H` on `Fin n ⊕ Fin n`:
Hermitian and odd under particle–hole conjugation `Σₓ H̄ Σₓ = -H`. -/
structure IsComplexHfbHamiltonian {n : ℕ}
    (H : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℂ) : Prop where
  herm : Hᴴ = H
  ph_odd : sigmaXC n * conjMat H * sigmaXC n = -H

/-- Conjugation by a unitary matrix `U` commuting with particle–hole conjugation
`Σₓ Ū = U Σₓ` preserves `IsComplexHfbProjector`. -/
theorem isComplexHfbProjector_conj_unitary {n : ℕ}
    {U R : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℂ}
    (hU1 : U * Uᴴ = 1) (hU2 : Uᴴ * U = 1)
    (hUσ : sigmaXC n * conjMat U = U * sigmaXC n)
    (hR : IsComplexHfbProjector R) :
    IsComplexHfbProjector (U * R * Uᴴ) where
  idem := by
    calc
      (U * R * Uᴴ) * (U * R * Uᴴ)
          = U * R * (Uᴴ * U) * R * Uᴴ := by simp only [Matrix.mul_assoc]
      _ = U * (R * R) * Uᴴ := by rw [hU2, Matrix.mul_one]; simp only [Matrix.mul_assoc]
      _ = U * R * Uᴴ := by rw [hR.idem]
  herm := by
    simp [Matrix.conjTranspose_mul, hR.herm, Matrix.mul_assoc]
  ph_compl := by
    have hσUh : conjMat (Uᴴ) * sigmaXC n = sigmaXC n * Uᴴ := by
      have ht := congr_arg Matrix.conjTranspose hUσ
      simpa [Matrix.conjTranspose_mul, sigmaXC_conjTranspose] using ht
    calc
      sigmaXC n * conjMat (U * R * Uᴴ) * sigmaXC n
          = (sigmaXC n * conjMat U) * conjMat R * (conjMat (Uᴴ) * sigmaXC n) := by
            simp only [conjMat_mul, Matrix.mul_assoc]
      _ = U * (sigmaXC n * conjMat R * sigmaXC n) * Uᴴ := by
            rw [hUσ, hσUh]; simp only [Matrix.mul_assoc]
      _ = U * (1 - R) * Uᴴ := by rw [hR.ph_compl]
      _ = U * Uᴴ - U * R * Uᴴ := by
            simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one]
      _ = 1 - U * R * Uᴴ := by rw [hU1]

/-- Complex Cayley retraction `U = J * (1 - A)` from a skew-Hermitian generator `Aᴴ = -A`
with `Σₓ Ā = A Σₓ` and two-sided inverse `J` of `1 + A` preserves `IsComplexHfbProjector`. -/
theorem isComplexHfbProjector_cayley {n : ℕ}
    {A J R : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℂ}
    (hA_skew : Aᴴ = -A) (hAσ : sigmaXC n * conjMat A = A * sigmaXC n)
    (hJL : J * (1 + A) = 1) (hJR : (1 + A) * J = 1)
    (hR : IsComplexHfbProjector R) :
    IsComplexHfbProjector ((J * (1 - A)) * R * (J * (1 - A))ᴴ) := by
  have h1A_comm : J * (1 - A) = (1 - A) * J := by
    have hcomm : (1 - A) * (1 + A) = (1 + A) * (1 - A) := by
      simp only [Matrix.mul_add, Matrix.add_mul, Matrix.sub_mul, Matrix.mul_sub,
        Matrix.mul_one, Matrix.one_mul]
      abel
    calc
      J * (1 - A) = J * (1 - A) * ((1 + A) * J) := by rw [hJR, Matrix.mul_one]
      _ = J * ((1 - A) * (1 + A)) * J := by simp only [Matrix.mul_assoc]
      _ = (J * (1 + A)) * (1 - A) * J := by rw [hcomm]; simp only [Matrix.mul_assoc]
      _ = (1 - A) * J := by rw [hJL, Matrix.one_mul]
  have hJhL : Jᴴ * (1 - A) = 1 := by
    have ht := congr_arg Matrix.conjTranspose hJR
    simpa [Matrix.conjTranspose_mul, Matrix.conjTranspose_add, Matrix.conjTranspose_one,
      hA_skew, sub_eq_add_neg] using ht
  have hJhR : (1 - A) * Jᴴ = 1 := by
    have ht := congr_arg Matrix.conjTranspose hJL
    simpa [Matrix.conjTranspose_mul, Matrix.conjTranspose_add, Matrix.conjTranspose_one,
      hA_skew, sub_eq_add_neg] using ht
  have hU1 : (J * (1 - A)) * (J * (1 - A))ᴴ = 1 := by
    have hcomm : (1 - A) * (1 + A) = (1 + A) * (1 - A) := by
      simp only [Matrix.mul_add, Matrix.add_mul, Matrix.sub_mul, Matrix.mul_sub,
        Matrix.mul_one, Matrix.one_mul]
      abel
    calc
      (J * (1 - A)) * (J * (1 - A))ᴴ
          = J * (1 - A) * ((1 + A) * Jᴴ) := by
            simp [Matrix.conjTranspose_mul, Matrix.conjTranspose_one, hA_skew,
              sub_eq_add_neg, Matrix.mul_assoc]
      _ = J * ((1 - A) * (1 + A)) * Jᴴ := by simp only [Matrix.mul_assoc]
      _ = (J * (1 + A)) * ((1 - A) * Jᴴ) := by rw [hcomm]; simp only [Matrix.mul_assoc]
      _ = 1 := by rw [hJL, hJhR, Matrix.mul_one]
  have hU2 : (J * (1 - A))ᴴ * (J * (1 - A)) = 1 := by
    calc
      (J * (1 - A))ᴴ * (J * (1 - A))
          = ((1 + A) * Jᴴ) * (J * (1 - A)) := by
            simp [Matrix.conjTranspose_mul, Matrix.conjTranspose_one, hA_skew, sub_eq_add_neg]
      _ = ((1 + A) * Jᴴ) * ((1 - A) * J) := by rw [h1A_comm]
      _ = (1 + A) * (Jᴴ * (1 - A)) * J := by simp only [Matrix.mul_assoc]
      _ = (1 + A) * J := by rw [hJhL, Matrix.mul_one]
      _ = 1 := hJR
  have hJR_conj : (1 + conjMat A) * conjMat J = 1 := by
    have hc := congr_arg conjMat hJR
    simpa [conjMat_mul, conjMat_add, conjMat_one] using hc
  have hσJ : sigmaXC n * conjMat J = J * sigmaXC n := by
    have hσ1A : sigmaXC n * (1 + conjMat A) = (1 + A) * sigmaXC n := by
      simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_one, Matrix.one_mul, hAσ]
    calc
      sigmaXC n * conjMat J
          = J * (1 + A) * (sigmaXC n * conjMat J) := by rw [hJL, Matrix.one_mul]
      _ = J * ((1 + A) * sigmaXC n) * conjMat J := by simp only [Matrix.mul_assoc]
      _ = J * (sigmaXC n * (1 + conjMat A)) * conjMat J := by rw [hσ1A]
      _ = J * sigmaXC n * ((1 + conjMat A) * conjMat J) := by simp only [Matrix.mul_assoc]
      _ = J * sigmaXC n := by rw [hJR_conj, Matrix.mul_one]
  have hUσ : sigmaXC n * conjMat (J * (1 - A)) = (J * (1 - A)) * sigmaXC n := by
    have hσsub : sigmaXC n * (1 - conjMat A) = (1 - A) * sigmaXC n := by
      simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, Matrix.one_mul, hAσ]
    calc
      sigmaXC n * conjMat (J * (1 - A))
          = (sigmaXC n * conjMat J) * (1 - conjMat A) := by
            simp only [conjMat_mul, conjMat_sub, conjMat_one, Matrix.mul_assoc]
      _ = J * (sigmaXC n * (1 - conjMat A)) := by rw [hσJ]; simp only [Matrix.mul_assoc]
      _ = (J * (1 - A)) * sigmaXC n := by rw [hσsub]; simp only [Matrix.mul_assoc]
  exact isComplexHfbProjector_conj_unitary hU1 hU2 hUσ hR

/-- Complex Nambu particle–hole embedding `[[Jα, 0], [0, -Jᾱ]]` of an `n × n` angular
momentum operator `Jα`. -/
def crankingOpC {n : ℕ} (Jα : Matrix (Fin n) (Fin n) ℂ) :
    Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℂ :=
  fromBlocks Jα 0 0 (-conjMat Jα)

/-- Any Hermitian `n × n` operator `Jαᴴ = Jα` embeds via `crankingOpC` as a valid complex
HFB generalized Hamiltonian (`IsComplexHfbHamiltonian`). -/
theorem isComplexHfbHamiltonian_crankingOpC {n : ℕ}
    (Jα : Matrix (Fin n) (Fin n) ℂ) (hJα : Jαᴴ = Jα) :
    IsComplexHfbHamiltonian (crankingOpC Jα) where
  herm := by
    have hc : Jαᵀ = conjMat Jα := by
      have ht := congr_arg conjMat hJα
      simpa using ht
    simp only [crankingOpC, fromBlocks_conjTranspose, conjTranspose_zero, conjTranspose_neg,
      conjTranspose_conjMat, hJα, hc]
  ph_odd := by
    simp only [crankingOpC, sigmaXC, conjMat_fromBlocks, conjMat_zero, conjMat_neg,
      conjMat_conjMat, fromBlocks_multiply, Matrix.zero_mul, Matrix.mul_zero,
      Matrix.one_mul, Matrix.mul_one, zero_add, add_zero, fromBlocks_neg, neg_zero, neg_neg]

/-- 3D Tilted-Axis Cranking (3D-TAC) Routhian
`H'(ω) = H - ∑ k : Fin 3, (ω k : ℂ) • crankingOpC (Jvec k)`. -/
def tiltedRouthian {n : ℕ}
    (H : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℂ)
    (Jvec : Fin 3 → Matrix (Fin n) (Fin n) ℂ)
    (ω : Fin 3 → ℝ) :
    Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℂ :=
  H - ∑ k : Fin 3, (ω k : ℂ) • crankingOpC (Jvec k)

/-- Subtracting any real-weighted 3D cranking field `-∑ k, ω_k J_k` of Hermitian operators
preserves `IsComplexHfbHamiltonian`. -/
theorem isComplexHfbHamiltonian_tiltedRouthian {n : ℕ}
    {H : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℂ}
    (hH : IsComplexHfbHamiltonian H)
    (Jvec : Fin 3 → Matrix (Fin n) (Fin n) ℂ)
    (hJ : ∀ k, (Jvec k)ᴴ = Jvec k)
    (ω : Fin 3 → ℝ) :
    IsComplexHfbHamiltonian (tiltedRouthian H Jvec ω) where
  herm := by
    have hc : ∀ k, (crankingOpC (Jvec k))ᴴ = crankingOpC (Jvec k) := fun k =>
      (isComplexHfbHamiltonian_crankingOpC (Jvec k) (hJ k)).herm
    simp only [tiltedRouthian, Matrix.conjTranspose_sub, Matrix.conjTranspose_sum,
      Matrix.conjTranspose_smul, Complex.star_def, Complex.conj_ofReal, hH.herm, hc]
  ph_odd := by
    have hc : ∀ k, sigmaXC n * conjMat (crankingOpC (Jvec k)) * sigmaXC n =
        -crankingOpC (Jvec k) := fun k =>
      (isComplexHfbHamiltonian_crankingOpC (Jvec k) (hJ k)).ph_odd
    have hsum :
        sigmaXC n * (∑ k : Fin 3, (ω k : ℂ) • conjMat (crankingOpC (Jvec k))) * sigmaXC n =
          ∑ k : Fin 3, (ω k : ℂ) • (-crankingOpC (Jvec k)) := by
      simp only [Matrix.sum_mul, Matrix.mul_sum, Matrix.smul_mul, Matrix.mul_smul, hc]
    calc
      sigmaXC n * conjMat (tiltedRouthian H Jvec ω) * sigmaXC n
          = sigmaXC n * conjMat H * sigmaXC n -
              sigmaXC n * (∑ k : Fin 3, (ω k : ℂ) • conjMat (crankingOpC (Jvec k))) * sigmaXC n := by
            simp only [tiltedRouthian, conjMat_sub, conjMat_sum, conjMat_smul,
              Complex.conj_ofReal, Matrix.mul_sub, Matrix.sub_mul]
      _ = -H - ∑ k : Fin 3, (ω k : ℂ) • (-crankingOpC (Jvec k)) := by
            rw [hH.ph_odd, hsum]
      _ = -tiltedRouthian H Jvec ω := by
            simp only [tiltedRouthian, smul_neg, Finset.sum_neg_distrib, sub_neg_eq_add, neg_sub]
            abel

end ComplexNambu

section ChiralTripleProduct

/-- Euclidean dot product on `Fin 3 → ℝ`. -/
def dot3 (u v : Fin 3 → ℝ) : ℝ :=
  u 0 * v 0 + u 1 * v 1 + u 2 * v 2

/-- 3D vector cross product on `Fin 3 → ℝ`. -/
def cross3 (u v : Fin 3 → ℝ) : Fin 3 → ℝ :=
  ![u 1 * v 2 - u 2 * v 1, u 2 * v 0 - u 0 * v 2, u 0 * v 1 - u 1 * v 0]

/-- Chiral triple-product pseudoscalar `⟨J_p⟩ · (⟨J_n⟩ × ⟨J_core⟩)` on `Fin 3 → ℝ`. -/
def chiralTriple (jp jn jc : Fin 3 → ℝ) : ℝ :=
  dot3 jp (cross3 jn jc)

/-- Mirror reflection across coordinate axis `i : Fin 3`. -/
def reflectCoord (i : Fin 3) (v : Fin 3 → ℝ) : Fin 3 → ℝ :=
  fun k => if k = i then -v k else v k

theorem chiralTriple_neg (jp jn jc : Fin 3 → ℝ) :
    chiralTriple (-jp) (-jn) (-jc) = -chiralTriple jp jn jc := by
  simp only [chiralTriple, dot3, cross3, Pi.neg_apply, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val]
  ring

theorem chiralTriple_reflectCoord (i : Fin 3) (jp jn jc : Fin 3 → ℝ) :
    chiralTriple (reflectCoord i jp) (reflectCoord i jn) (reflectCoord i jc) =
      -chiralTriple jp jn jc := by
  fin_cases i <;>
    simp only [chiralTriple, dot3, cross3, reflectCoord, Fin.isValue,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] <;>
    norm_num <;>
    ring

theorem chiralTriple_planar_xy (jp jn jc : Fin 3 → ℝ)
    (hp : jp 2 = 0) (hn : jn 2 = 0) (hc : jc 2 = 0) :
    chiralTriple jp jn jc = 0 := by
  simp [chiralTriple, dot3, cross3, hp, hn, hc]

theorem chiralTriple_planar_yz (jp jn jc : Fin 3 → ℝ)
    (hp : jp 0 = 0) (hn : jn 0 = 0) (hc : jc 0 = 0) :
    chiralTriple jp jn jc = 0 := by
  simp [chiralTriple, dot3, cross3, hp, hn, hc]

theorem chiralTriple_planar_xz (jp jn jc : Fin 3 → ℝ)
    (hp : jp 1 = 0) (hn : jn 1 = 0) (hc : jc 1 = 0) :
    chiralTriple jp jn jc = 0 := by
  simp [chiralTriple, dot3, cross3, hp, hn, hc]

/-- Cauchy–Schwarz squared bound for the chiral triple product via Lagrange's identity. -/
theorem chiralTriple_sq_le (jp jn jc : Fin 3 → ℝ) :
    (chiralTriple jp jn jc) ^ 2 ≤ dot3 jp jp * dot3 (cross3 jn jc) (cross3 jn jc) := by
  set c := cross3 jn jc
  have hlag :
      dot3 jp jp * dot3 c c - (dot3 jp c) ^ 2 =
        (jp 0 * c 1 - jp 1 * c 0) ^ 2 +
        (jp 0 * c 2 - jp 2 * c 0) ^ 2 +
        (jp 1 * c 2 - jp 2 * c 1) ^ 2 := by
    simp only [dot3]
    ring
  have hnn : 0 ≤ dot3 jp jp * dot3 c c - (dot3 jp c) ^ 2 := by
    rw [hlag]
    positivity
  unfold chiralTriple
  dsimp only [c] at hnn
  linarith

/-- Normalized magnitude bound `|j_p · (j_n × j_c)| ≤ ‖j_p‖ ‖j_n × j_c‖`. -/
theorem chiralTriple_abs_le (jp jn jc : Fin 3 → ℝ) :
    |chiralTriple jp jn jc| ≤
      Real.sqrt (dot3 jp jp) * Real.sqrt (dot3 (cross3 jn jc) (cross3 jn jc)) := by
  have ha : 0 ≤ dot3 jp jp := by
    simp only [dot3, ← sq]
    positivity
  rw [← Real.sqrt_mul ha (dot3 (cross3 jn jc) (cross3 jn jc)),
    ← Real.sqrt_sq_eq_abs (chiralTriple jp jn jc)]
  exact Real.sqrt_le_sqrt (chiralTriple_sq_le jp jn jc)

end ChiralTripleProduct

section KreinDoubledReal

variable {R : Type*} [CommRing R]

/-- Doubled-real block representation `Φ(A + i B) = [[A, -B], [B, A]]`. -/
def realDouble {n : ℕ} (A B : Matrix (Fin n) (Fin n) R) :
    Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) R :=
  fromBlocks A (-B) B A

/-- Complex structure `J_C = [[0, -1], [1, 0]]` on the doubled-real space `Fin n ⊕ Fin n`. -/
def JC (n : ℕ) : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) R :=
  fromBlocks 0 (-1) 1 0

/-- Krein indefinite metric `J_K = [[1, 0], [0, -1]]` on `Fin n ⊕ Fin n`. -/
def JK (n : ℕ) : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) R :=
  fromBlocks 1 0 0 (-1)

theorem realDouble_one (n : ℕ) :
    (realDouble (1 : Matrix (Fin n) (Fin n) R) 0) = 1 := by
  simp [realDouble, fromBlocks_one]

theorem realDouble_add {n : ℕ} (A₁ B₁ A₂ B₂ : Matrix (Fin n) (Fin n) R) :
    realDouble A₁ B₁ + realDouble A₂ B₂ = realDouble (A₁ + A₂) (B₁ + B₂) := by
  ext i j
  rcases i with i | i <;> rcases j with j | j <;> simp [realDouble]
  ring

theorem realDouble_mul {n : ℕ} (A₁ B₁ A₂ B₂ : Matrix (Fin n) (Fin n) R) :
    realDouble A₁ B₁ * realDouble A₂ B₂ =
      realDouble (A₁ * A₂ - B₁ * B₂) (A₁ * B₂ + B₁ * A₂) := by
  simp only [realDouble, fromBlocks_multiply, Matrix.mul_neg, Matrix.neg_mul]
  ext i j
  rcases i with i | i <;> rcases j with j | j <;> simp [sub_eq_add_neg, add_comm]

theorem JC_sq (n : ℕ) :
    (JC n : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) R) * JC n = -1 := by
  simp only [JC, fromBlocks_multiply]
  ext i j
  rcases i with i | i <;> rcases j with j | j <;> simp [Matrix.one_apply]

theorem realDouble_comm_JC {n : ℕ} (A B : Matrix (Fin n) (Fin n) R) :
    realDouble A B * JC n = JC n * realDouble A B := by
  have hJC : (JC n : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) R) = realDouble 0 1 := by
    simp [JC, realDouble]
  rw [hJC, realDouble_mul, realDouble_mul]
  simp

theorem realDouble_transpose_of_herm {n : ℕ} {A B : Matrix (Fin n) (Fin n) R}
    (hA : Aᵀ = A) (hB : Bᵀ = -B) :
    (realDouble A B)ᵀ = realDouble A B := by
  simp [realDouble, fromBlocks_transpose, hA, hB]

theorem JK_sq (n : ℕ) :
    (JK n : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) R) * JK n = 1 := by
  simp [JK, fromBlocks_multiply, fromBlocks_one]

theorem JK_JC_anticomm (n : ℕ) :
    (JK n : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) R) * JC n + JC n * JK n = 0 := by
  simp only [JK, JC, fromBlocks_multiply]
  ext i j
  rcases i with i | i <;> rcases j with j | j <;> simp

theorem JK_mul_JC_sq (n : ℕ) :
    ((JK n : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) R) * JC n) * (JK n * JC n) = 1 := by
  simp only [JK, JC, fromBlocks_multiply]
  ext i j
  rcases i with i | i <;> rcases j with j | j <;> simp [Matrix.one_apply]

end KreinDoubledReal

section PluckerKlein

variable {R : Type*} [CommRing R]

/-- Division-free Plücker–Klein quadratic form on `Λ²(R⁴) ≃ R⁶`. -/
def kleinQuadric (p : Fin 6 → R) : R :=
  p 0 * p 1 - p 2 * p 5 + p 3 * p 4

/-- Exact division-free polarized Klein bilinear form over any `[CommRing R]`. -/
def kleinBilin (p q : Fin 6 → R) : R :=
  p 0 * q 1 + q 0 * p 1 - (p 2 * q 5 + q 2 * p 5) + (p 3 * q 4 + q 3 * p 4)

/-- Affine graph Plücker section `X ↦ (1, det X, X₀₀, X₀₁, X₁₀, X₁₁)` of `Gr(2, 4)`. -/
def pluckerSection (X : Matrix (Fin 2) (Fin 2) R) : Fin 6 → R :=
  ![1, X.det, X 0 0, X 0 1, X 1 0, X 1 1]

theorem kleinBilin_self (p : Fin 6 → R) :
    kleinBilin p p = 2 * kleinQuadric p := by
  simp only [kleinBilin, kleinQuadric]
  ring

theorem kleinQuadric_pluckerSection (X : Matrix (Fin 2) (Fin 2) R) :
    kleinQuadric (pluckerSection X) = 0 := by
  simp only [kleinQuadric, pluckerSection, Matrix.det_fin_two, Fin.isValue,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  ring

theorem kleinBilin_pluckerSection (X Y : Matrix (Fin 2) (Fin 2) R) :
    kleinBilin (pluckerSection X) (pluckerSection Y) = (X - Y).det := by
  simp only [kleinBilin, pluckerSection, Matrix.det_fin_two, Matrix.sub_apply, Fin.isValue,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  ring

end PluckerKlein

end InfoGeometry.Physics.ChiralTiltedAxisCranking

end
