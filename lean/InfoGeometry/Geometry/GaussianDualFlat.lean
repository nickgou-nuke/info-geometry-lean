/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/

import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
set_option autoImplicit false

/-!
# Gaussian Dual-Flat Geometry on the Covariance Cone

Zero-mean n-dimensional Gaussians `N(0, Σ)` for `Σ ∈ 𝕊ⁿ₊₊` form a dually flat manifold
with two Legendre-dual coordinate systems:

* **Exponential (e-) coordinates:** `Θ = -½ Σ⁻¹` with convex log-partition `ψ(Θ) = -½ ln det(-2Θ) + n/2 ln(2π)`
* **Mixture (m-) coordinates:** `Σ = E[xxᵀ] = ∇ψ(Θ)` with dual potential `φ(Σ) = -½ ln det Σ - n/2(1 + ln(2π))`

The Bregman divergences recover the exact Gaussian KL divergence:
`D_KL(N(0,P) ‖ N(0,R)) = ½(Tr(R⁻¹P) - n - ln det(R⁻¹P))`

This module formalizes the **algebraic core** of the exact Pythagorean theorem
and the three canonical geodesics (harmonic ≤ geometric ≤ arithmetic).
-/

noncomputable section

namespace InfoGeometry.Geometry.GaussianDualFlat

open Matrix
open Real
open Finset
open BigOperators

variable {n : Type*} [Fintype n] [DecidableEq n]

local notation "Mat" => Matrix n n ℝ

/-- The exact Kullback–Leibler divergence between zero-mean Gaussians:
`D_KL(N(0,P) ‖ N(0,R)) = ½(Tr(R⁻¹P) - n - ln det(R⁻¹P))`. -/
def gaussianKL (P R : Mat) : ℝ :=
  (1 / 2 : ℝ) * (Matrix.trace (R⁻¹ * P) - (Fintype.card n : ℝ) - Real.log (Matrix.det (R⁻¹ * P)))

/-- The Fisher–Rao inner product at Q between tangent vectors U and V:
`g_Q(U, V) = ½ Tr(Q⁻¹ U Q⁻¹ V)`. -/
def fisherRaoInner (Q U V : Mat) : ℝ :=
  (1 / 2 : ℝ) * Matrix.trace (Q⁻¹ * U * Q⁻¹ * V)

/-- ### Theorem 1: Scalar Elementary Remainder `eˣ - 1 - x ≥ 0`
--
-- For all real `x`, the Bregman remainder of the exponential function is nonnegative:
-- `eˣ - 1 - x ≥ 0`.
--
-- This is the scalar shadow of the operator inequality `eˣ - I - X ≽ 0`
-- that underlies Araki relative entropy in Type III QFT. -/
theorem exp_sub_one_sub_x_nonneg (x : ℝ) : 0 ≤ Real.exp x - 1 - x := by
  have h : x + 1 ≤ Real.exp x := Real.add_one_le_exp x
  linarith

/-- ### Theorem 2: Exact Trace Cross-Term Identity (Algebraic Core)
--
-- For invertible `Q`:
-- `Tr((P - Q)(R⁻¹ - Q⁻¹)) = Tr(R⁻¹P) - Tr(Q⁻¹P) - Tr(R⁻¹Q) + n`
--
-- This is the **exact algebraic identity** whose left side is the Fisher–Rao
-- inner product `g_Q(U_{Q→P}, V_{Q→R})` up to sign, and whose right side
-- captures the trace part of the KL three-point difference. No determinant
-- terms appear here; the log-det cancellation is Theorem 3. -/
theorem trace_cross_term_identity {P Q R : Mat}
    (hQ : IsUnit Q.det) :
    Matrix.trace ((P - Q) * (R⁻¹ - Q⁻¹)) =
      Matrix.trace (R⁻¹ * P) - Matrix.trace (Q⁻¹ * P) -
        Matrix.trace (R⁻¹ * Q) + (Fintype.card n : ℝ) := by
  simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.trace_sub]
  rw [Matrix.trace_mul_comm P R⁻¹, Matrix.trace_mul_comm Q R⁻¹,
    Matrix.trace_mul_comm P Q⁻¹, Matrix.mul_nonsing_inv Q hQ,
    Matrix.trace_one]
  ring

/-- ### Theorem 3: Log-Determinant Cancellation (Multiplicativity of det)
--
-- For invertible `P, Q, R`:
-- `det(R⁻¹ P) = det(R⁻¹ Q) * det(Q⁻¹ P)`
--
-- This is the **exact reason** all log-det terms cancel in the KL three-point
-- identity, leaving only the trace cross-term from Theorem 2. -/
theorem det_factorization {P Q R : Mat}
    (hQ : IsUnit Q.det) :
    Matrix.det (R⁻¹ * P) = Matrix.det (R⁻¹ * Q) * Matrix.det (Q⁻¹ * P) := by
  calc
    Matrix.det (R⁻¹ * P) = Matrix.det (R⁻¹ * Q * (Q⁻¹ * P)) := by
      have h₁ : R⁻¹ * Q * (Q⁻¹ * P) = R⁻¹ * P := by
        calc
          R⁻¹ * Q * (Q⁻¹ * P) = R⁻¹ * (Q * Q⁻¹) * P := by
            simp [Matrix.mul_assoc]
          _ = R⁻¹ * 1 * P := by
            have h₂ : Q * Q⁻¹ = 1 := Matrix.mul_nonsing_inv Q hQ
            rw [h₂]
          _ = R⁻¹ * P := by simp
      rw [h₁]
    _ = Matrix.det (R⁻¹ * Q) * Matrix.det (Q⁻¹ * P) := by
      rw [Matrix.det_mul]

/-- ### Theorem 4: Scalar Harmonic ≤ Geometric ≤ Arithmetic (2×2 Diagonal Case)
--
-- For `a, b > 0`:
-- `2ab/(a+b) ≤ √(ab) ≤ (a+b)/2`
--
-- This is the diagonal 2×2 specialization of the three matrix-mean geodesics. -/
theorem scalar_hga_inequality (a b : ℝ) (ha : 0 < a) (hb : 0 < b) :
    (2 * a * b) / (a + b) ≤ Real.sqrt (a * b) ∧ Real.sqrt (a * b) ≤ (a + b) / 2 := by
  have h₁ : (2 * a * b) / (a + b) ≤ Real.sqrt (a * b) := by
    have h₂ : 0 < a * b := mul_pos ha hb
    have h₃ : 0 < a + b := by linarith
    have h₄ : 0 < Real.sqrt (a * b) := Real.sqrt_pos.mpr h₂
    have h₅ : (Real.sqrt (a * b)) ^ 2 = a * b := Real.sq_sqrt (le_of_lt h₂)
    have h₆ : (2 * a * b : ℝ) / (a + b) ≤ Real.sqrt (a * b) := by
      rw [div_le_iff₀ (by positivity)]
      nlinarith [sq_nonneg (a - b), Real.sq_sqrt (le_of_lt h₂), sq_nonneg (Real.sqrt a - Real.sqrt b),
        Real.sq_sqrt (le_of_lt ha), Real.sq_sqrt (le_of_lt hb)]
    exact h₆
  have h₂ : Real.sqrt (a * b) ≤ (a + b) / 2 := by
    have h₃ : 0 < a * b := mul_pos ha hb
    have h₄ : 0 ≤ (a - b) ^ 2 := by positivity
    have h₅ : Real.sqrt (a * b) ≤ (a + b) / 2 := by
      apply Real.sqrt_le_iff.mpr
      constructor
      · positivity
      · nlinarith [sq_nonneg (a - b)]
    exact h₅
  exact ⟨h₁, h₂⟩

end InfoGeometry.Geometry.GaussianDualFlat

end noncomputable section
