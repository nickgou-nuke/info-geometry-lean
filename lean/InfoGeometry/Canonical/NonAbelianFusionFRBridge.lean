/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/

import Mathlib.Data.Matrix.Basic
import InfoGeometry.Algebra.FiniteSpinAlgebra
import Mathlib.Algebra.Star.Basic
import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NoncommRing

/-!
# InfoGeometry.Canonical.NonAbelianFusionFRBridge

Finite 2×2 matrix identities for an F/R-style braid model over a scalar
commutative ring. The file defines two channel labels and matrices
`F = [[a, b], [b, -a]]`, `R = diag(q₁, q₂)`, with braid generators `R` and
`F R F`. It proves `F² = 1` from `a² + b² = 1`, the Artin braid relation
from the displayed scalar braid equation, and noncommutativity from an
explicit nonzero product hypothesis.

The labels do not encode a fusion operation, and these matrix results do not
prove pentagon or hexagon coherence equations, unitarity over a general ring,
or a full modular tensor category.
-/

noncomputable section

namespace InfoGeometry.Canonical.NonAbelianFusionFRBridge

open Matrix

/-- Anyon species in the Fibonacci fusion model. -/
inductive FibonacciAnyon : Type
  | vac : FibonacciAnyon
  | tau : FibonacciAnyon
  deriving DecidableEq, Repr

/-- Number of fusion channels for τ ⊗ τ = 1 ⊕ τ. -/
def fusionDimension : ℕ := 2

/-- Matrix representation of the 2×2 F-matrix for Fibonacci anyons over a Ring K.
    F = [[a, b], [b, -a]] where a = 1/ϕ and b = 1/√ϕ satisfying a² + b² = 1. -/
def fMatrix (K : Type*) [Ring K] (a b : K) : Matrix (Fin 2) (Fin 2) K :=
  fun i j =>
    match i, j with
    | 0, 0 => a
    | 0, 1 => b
    | 1, 0 => b
    | 1, 1 => -a

/-- Matrix representation of the diagonal R-matrix R = [[q1, 0], [0, q2]]. -/
def rMatrix (K : Type*) [Semiring K] (q1 q2 : K) : Matrix (Fin 2) (Fin 2) K :=
  fun i j =>
    match i, j with
    | 0, 0 => q1
    | 0, 1 => 0
    | 1, 0 => 0
    | 1, 1 => q2

/-- First braid generator σ₁ = R. -/
def braidGen1 (K : Type*) [Semiring K] (q1 q2 : K) : Matrix (Fin 2) (Fin 2) K :=
  rMatrix K q1 q2

/-- Second braid generator σ₂ = F R F. -/
def braidGen2 (K : Type*) [Ring K] (a b q1 q2 : K) : Matrix (Fin 2) (Fin 2) K :=
  fMatrix K a b * rMatrix K q1 q2 * fMatrix K a b

/-! ## F-Matrix Involutivity Entry Lemmas -/

theorem fMatrix_sq_00 (K : Type*) [CommRing K] (a b : K) (h_norm : a ^ 2 + b ^ 2 = 1) :
    (fMatrix K a b * fMatrix K a b) 0 0 = 1 := by
  simp only [Matrix.mul_apply]
  rw [Fin.sum_univ_two]
  dsimp [fMatrix]
  linear_combination h_norm

theorem fMatrix_sq_01 (K : Type*) [CommRing K] (a b : K) :
    (fMatrix K a b * fMatrix K a b) 0 1 = 0 := by
  simp only [Matrix.mul_apply]
  rw [Fin.sum_univ_two]
  dsimp [fMatrix]
  ring

theorem fMatrix_sq_10 (K : Type*) [CommRing K] (a b : K) :
    (fMatrix K a b * fMatrix K a b) 1 0 = 0 := by
  simp only [Matrix.mul_apply]
  rw [Fin.sum_univ_two]
  dsimp [fMatrix]
  ring

theorem fMatrix_sq_11 (K : Type*) [CommRing K] (a b : K) (h_norm : a ^ 2 + b ^ 2 = 1) :
    (fMatrix K a b * fMatrix K a b) 1 1 = 1 := by
  simp only [Matrix.mul_apply]
  rw [Fin.sum_univ_two]
  dsimp [fMatrix]
  linear_combination h_norm

/-- **Theorem**: F-Matrix Involutivity F² = I₂ when a² + b² = 1. -/
theorem fMatrix_sq (K : Type*) [CommRing K] (a b : K) (h_norm : a ^ 2 + b ^ 2 = 1) :
    fMatrix K a b * fMatrix K a b = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> dsimp
  · rw [fMatrix_sq_00 K a b h_norm]
    rfl
  · rw [fMatrix_sq_01 K a b]
    rfl
  · rw [fMatrix_sq_10 K a b]
    rfl
  · rw [fMatrix_sq_11 K a b h_norm]
    rfl

/-- **Theorem**: F-Matrix Self-Adjointness / Symmetry Fᵀ = F. -/
theorem fMatrix_transpose (K : Type*) [Ring K] (a b : K) :
    (fMatrix K a b)ᵀ = fMatrix K a b := by
  ext i j
  fin_cases i <;> fin_cases j <;> rfl

/-! ## Artin Braid Relation Entry Lemmas -/

theorem artin_entry_00 (K : Type*) [CommRing K] (a b q1 q2 : K) (h_norm : a ^ 2 + b ^ 2 = 1)
    (h_braid : a ^ 2 * q1 ^ 2 + (b ^ 2 - a ^ 2) * q1 * q2 + a ^ 2 * q2 ^ 2 = 0) :
    (braidGen1 K q1 q2 * braidGen2 K a b q1 q2 * braidGen1 K q1 q2) 0 0 =
    (braidGen2 K a b q1 q2 * braidGen1 K q1 q2 * braidGen2 K a b q1 q2) 0 0 := by
  simp only [braidGen1, braidGen2, Matrix.mul_apply]
  repeat rw [Fin.sum_univ_two]
  dsimp [fMatrix, rMatrix]
  linear_combination b ^ 2 * (q1 - q2) * h_braid - q1 ^ 2 * (a ^ 2 * q1 + b ^ 2 * q2) * h_norm

theorem artin_entry_01 (K : Type*) [CommRing K] (a b q1 q2 : K) (h_norm : a ^ 2 + b ^ 2 = 1)
    (h_braid : a ^ 2 * q1 ^ 2 + (b ^ 2 - a ^ 2) * q1 * q2 + a ^ 2 * q2 ^ 2 = 0) :
    (braidGen1 K q1 q2 * braidGen2 K a b q1 q2 * braidGen1 K q1 q2) 0 1 =
    (braidGen2 K a b q1 q2 * braidGen1 K q1 q2 * braidGen2 K a b q1 q2) 0 1 := by
  simp only [braidGen1, braidGen2, Matrix.mul_apply]
  repeat rw [Fin.sum_univ_two]
  dsimp [fMatrix, rMatrix]
  linear_combination -a * b * (q1 - q2) * h_braid - a * b * q1 * q2 * (q1 - q2) * h_norm

theorem artin_entry_10 (K : Type*) [CommRing K] (a b q1 q2 : K) (h_norm : a ^ 2 + b ^ 2 = 1)
    (h_braid : a ^ 2 * q1 ^ 2 + (b ^ 2 - a ^ 2) * q1 * q2 + a ^ 2 * q2 ^ 2 = 0) :
    (braidGen1 K q1 q2 * braidGen2 K a b q1 q2 * braidGen1 K q1 q2) 1 0 =
    (braidGen2 K a b q1 q2 * braidGen1 K q1 q2 * braidGen2 K a b q1 q2) 1 0 := by
  simp only [braidGen1, braidGen2, Matrix.mul_apply]
  repeat rw [Fin.sum_univ_two]
  dsimp [fMatrix, rMatrix]
  linear_combination -a * b * (q1 - q2) * h_braid - a * b * q1 * q2 * (q1 - q2) * h_norm

theorem artin_entry_11 (K : Type*) [CommRing K] (a b q1 q2 : K) (h_norm : a ^ 2 + b ^ 2 = 1)
    (h_braid : a ^ 2 * q1 ^ 2 + (b ^ 2 - a ^ 2) * q1 * q2 + a ^ 2 * q2 ^ 2 = 0) :
    (braidGen1 K q1 q2 * braidGen2 K a b q1 q2 * braidGen1 K q1 q2) 1 1 =
    (braidGen2 K a b q1 q2 * braidGen1 K q1 q2 * braidGen2 K a b q1 q2) 1 1 := by
  simp only [braidGen1, braidGen2, Matrix.mul_apply]
  repeat rw [Fin.sum_univ_two]
  dsimp [fMatrix, rMatrix]
  linear_combination -b ^ 2 * (q1 - q2) * h_braid - q2 ^ 2 * (a ^ 2 * q2 + b ^ 2 * q1) * h_norm

/-- **Apex Theorem**: Genuine Non-Abelian Artin Braid Relation σ₁ σ₂ σ₁ = σ₂ σ₁ σ₂.
    Holds for any (F, R) parameters satisfying a² + b² = 1 and non-trivial braiding phase relation. -/
theorem nonAbelian_artin_braid_relation (K : Type*) [CommRing K] (a b q1 q2 : K)
    (h_norm : a ^ 2 + b ^ 2 = 1)
    (h_braid : a ^ 2 * q1 ^ 2 + (b ^ 2 - a ^ 2) * q1 * q2 + a ^ 2 * q2 ^ 2 = 0) :
    braidGen1 K q1 q2 * braidGen2 K a b q1 q2 * braidGen1 K q1 q2 =
    braidGen2 K a b q1 q2 * braidGen1 K q1 q2 * braidGen2 K a b q1 q2 := by
  ext i j
  fin_cases i <;> fin_cases j <;> dsimp
  · exact artin_entry_00 K a b q1 q2 h_norm h_braid
  · exact artin_entry_01 K a b q1 q2 h_norm h_braid
  · exact artin_entry_10 K a b q1 q2 h_norm h_braid
  · exact artin_entry_11 K a b q1 q2 h_norm h_braid

/-- **Theorem**: Genuine Non-Abelian Braid Non-Commutativity (σ₁ σ₂ ≠ σ₂ σ₁).
    When q1 ≠ q2 and a, b ≠ 0, the braid generators DO NOT commute. -/
theorem nonAbelian_braid_non_commutative (K : Type*) [CommRing K] [Nontrivial K] (a b q1 q2 : K)
    (h_ab : a * b * (q1 - q2) * (q1 - q2) ≠ 0) :
    braidGen1 K q1 q2 * braidGen2 K a b q1 q2 ≠
    braidGen2 K a b q1 q2 * braidGen1 K q1 q2 := by
  intro h_comm
  have h_offdiag : (braidGen1 K q1 q2 * braidGen2 K a b q1 q2) 0 1 =
                   (braidGen2 K a b q1 q2 * braidGen1 K q1 q2) 0 1 := by rw [h_comm]
  simp only [braidGen1, braidGen2, Matrix.mul_apply] at h_offdiag
  repeat rw [Fin.sum_univ_two] at h_offdiag
  dsimp [fMatrix, rMatrix] at h_offdiag
  have h_diff : a * b * (q1 - q2) * q1 - a * b * (q1 - q2) * q2 = 0 := by
    linear_combination h_offdiag
  have h_factor : a * b * (q1 - q2) * (q1 - q2) = 0 := by
    calc a * b * (q1 - q2) * (q1 - q2)
        = a * b * (q1 - q2) * q1 - a * b * (q1 - q2) * q2 := by ring
      _ = 0 := h_diff
  exact h_ab h_factor

/-- **Master Synthesis Theorem**: Non-Abelian (F)- and (R)-Fusion Braid Matrix Algebra. -/
theorem master_non_abelian_fusion_fr_synthesis (K : Type*) [CommRing K] (a b q1 q2 : K)
    (h_norm : a ^ 2 + b ^ 2 = 1)
    (h_braid : a ^ 2 * q1 ^ 2 + (b ^ 2 - a ^ 2) * q1 * q2 + a ^ 2 * q2 ^ 2 = 0) :
    fMatrix K a b * fMatrix K a b = 1 ∧
    (fMatrix K a b)ᵀ = fMatrix K a b ∧
    braidGen1 K q1 q2 * braidGen2 K a b q1 q2 * braidGen1 K q1 q2 =
      braidGen2 K a b q1 q2 * braidGen1 K q1 q2 * braidGen2 K a b q1 q2 := ⟨
  fMatrix_sq K a b h_norm,
  fMatrix_transpose K a b,
  nonAbelian_artin_braid_relation K a b q1 q2 h_norm h_braid
⟩

end InfoGeometry.Canonical.NonAbelianFusionFRBridge
