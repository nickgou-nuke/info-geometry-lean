/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic

/-!
# Four-dimensional Weyl density scaling

The calculation is pointwise. A covariant rank-four tensor is supplied
explicitly, as is its inverse metric. Its Weyl transformation law is an
input to the scaling calculation, not a curvature theorem proved here.
-/

namespace InfoGeometry.Conformal.WeylDensityScaling

/-- Coordinate volume density of a real metric matrix. -/
noncomputable def volumeDensity (g : Matrix (Fin 4) (Fin 4) ℝ) : ℝ :=
  Real.sqrt |g.det|

/-- The full contraction of two covariant rank-four tensors using four
copies of the inverse metric. Indices are functions from the four slots. -/
def contraction (h : Matrix (Fin 4) (Fin 4) ℝ)
    (C : (Fin 4 → Fin 4) → ℝ) : ℝ :=
  ∑ i : Fin 4 → Fin 4, ∑ j : Fin 4 → Fin 4,
    C i * C j * ∏ k : Fin 4, h (i k) (j k)

theorem volumeDensity_scale (g : Matrix (Fin 4) (Fin 4) ℝ) (s : ℝ) :
    volumeDensity ((s ^ 2) • g) = s ^ 4 * volumeDensity g := by
  unfold volumeDensity
  rw [Matrix.det_smul, Fintype.card_fin, abs_mul]
  have he : |(s ^ 2) ^ 4| = (s ^ 4) ^ 2 := by
    rw [abs_of_nonneg (by positivity)]
    ring
  rw [he, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by positivity : 0 ≤ s ^ 4)]

theorem contraction_scale (h : Matrix (Fin 4) (Fin 4) ℝ)
    (C : (Fin 4 → Fin 4) → ℝ) (a b : ℝ) :
    contraction (a • h) (b • C) = b ^ 2 * a ^ 4 * contraction h C := by
  unfold contraction
  simp only [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  simp only [Pi.smul_apply, Matrix.smul_apply, smul_eq_mul,
    Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin, sq]
  simp only [mul_assoc, mul_left_comm, mul_comm]

/-- Scaling a metric and its inverse in opposite ways preserves their
inverse relation. -/
theorem inverse_scale (g h : Matrix (Fin 4) (Fin 4) ℝ)
    (hh : h * g = 1) {s : ℝ} (hs : s ≠ 0) :
    (((s ^ 2)⁻¹) • h) * ((s ^ 2) • g) = 1 := by
  rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, inv_mul_cancel₀ (pow_ne_zero _ hs),
    one_smul, hh]

/-- Given the weight +2 transformation of the lowered tensor and the
weight -2 transformation of the inverse metric, the squared contraction
has weight -4. -/
theorem contraction_weyl_weight (h : Matrix (Fin 4) (Fin 4) ℝ)
    (C : (Fin 4 → Fin 4) → ℝ) {s : ℝ} (hs : s ≠ 0) :
    contraction (((s ^ 2)⁻¹) • h) ((s ^ 2) • C) =
      (s ^ 4)⁻¹ * contraction h C := by
  rw [contraction_scale]
  have he : (s ^ 2) ^ 2 * ((s ^ 2)⁻¹) ^ 4 = (s ^ 4)⁻¹ := by
    field_simp [hs]
  rw [he]

/-- Pointwise invariance of the four-dimensional density under the
specified Weyl weights. -/
theorem density_weyl_invariant (g h : Matrix (Fin 4) (Fin 4) ℝ)
    (C : (Fin 4 → Fin 4) → ℝ) {s : ℝ} (hs : s ≠ 0) :
    volumeDensity ((s ^ 2) • g) *
        contraction (((s ^ 2)⁻¹) • h) ((s ^ 2) • C) =
      volumeDensity g * contraction h C := by
  rw [volumeDensity_scale, contraction_weyl_weight h C hs]
  have hn : s ^ 4 ≠ 0 := pow_ne_zero _ hs
  field_simp

private def e01 : Matrix (Fin 4) (Fin 4) ℝ := Matrix.of fun i j => if i = 0 ∧ j = 1 then 1 else 0
private def e10 : Matrix (Fin 4) (Fin 4) ℝ := Matrix.of fun i j => if i = 1 ∧ j = 0 then 1 else 0

theorem matrix4_noncomm : e01 * e10 ≠ e10 * e01 := by
  intro h
  have h00 := congrArg (fun m : Matrix (Fin 4) (Fin 4) ℝ => m 0 0) h
  norm_num [e01, e10, Matrix.mul_apply, Fin.sum_univ_four] at h00

end InfoGeometry.Conformal.WeylDensityScaling
