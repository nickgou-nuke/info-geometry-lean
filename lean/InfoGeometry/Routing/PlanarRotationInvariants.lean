/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/

import InfoGeometry.Routing.PlanarRotation

/-!
# Fixed vectors and symmetric tensors of the existing real planar rotation

These are real matrix statements. Applying them to a physical velocity or mass
tensor requires the corresponding transformation law; it is not assumed by a name.
-/

namespace InfoGeometry.Routing.PlanarRotation

open scoped Matrix

theorem fixed_vector_eq_zero (φ : ℝ) (v : Fin 2 → ℝ)
    (hφ : Real.cos φ ≠ 1) (hv : rotation φ *ᵥ v = v) : v = 0 := by
  have hx := congrFun hv 0
  have hy := congrFun hv 1
  simp [rotation, Matrix.mulVec, dotProduct, Fin.sum_univ_two] at hx hy
  have hcircle := Real.sin_sq_add_cos_sq φ
  have hx0 : (2 * (1 - Real.cos φ)) * v 0 = 0 := by
    linear_combination (Real.cos φ - 1) * hx + Real.sin φ * hy - v 0 * hcircle
  have hy0 : (2 * (1 - Real.cos φ)) * v 1 = 0 := by
    linear_combination -Real.sin φ * hx + (Real.cos φ - 1) * hy - v 1 * hcircle
  have hnonzero : 2 * (1 - Real.cos φ) ≠ 0 :=
    mul_ne_zero (by norm_num) (sub_ne_zero.mpr (Ne.symm hφ))
  ext i
  fin_cases i
  · exact (mul_eq_zero.mp hx0).resolve_left hnonzero
  · exact (mul_eq_zero.mp hy0).resolve_left hnonzero

/-- A symmetric tensor commuting with a non-half-turn rotation is isotropic. -/
theorem symmetric_commuting_eq_scalar (φ : ℝ) (H : Mat2)
    (hs : Real.sin φ ≠ 0) (hH : H.transpose = H)
    (hcomm : rotation φ * H = H * rotation φ) : H = H 0 0 • (1 : Mat2) := by
  have hsym : H 1 0 = H 0 1 := congrFun (congrFun hH 0) 1
  have h00 := congrFun (congrFun hcomm 0) 0
  have h01 := congrFun (congrFun hcomm 0) 1
  simp [rotation, Matrix.mul_apply, Fin.sum_univ_two, hsym] at h00 h01
  have hoffprod : Real.sin φ * H 0 1 = 0 := by linarith [h00]
  have hoff : H 0 1 = 0 := (mul_eq_zero.mp hoffprod).resolve_left hs
  have hdiagprod : Real.sin φ * (H 0 0 - H 1 1) = 0 := by nlinarith [h01]
  have hdiag : H 0 0 = H 1 1 :=
    sub_eq_zero.mp ((mul_eq_zero.mp hdiagprod).resolve_left hs)
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.smul_apply, hsym, hoff, hdiag]

/-- Orthogonal-congruence invariance gives the commuting law needed above. -/
theorem symmetric_rotation_invariant_eq_scalar (φ : ℝ) (H : Mat2)
    (hs : Real.sin φ ≠ 0) (hH : H.transpose = H)
    (hinv : (rotation φ).transpose * H * rotation φ = H) :
    H = H 0 0 • (1 : Mat2) := by
  apply symmetric_commuting_eq_scalar φ H hs hH
  have hleft := congrArg (fun M : Mat2 => rotation φ * M) hinv
  have horth : rotation φ * (rotation φ).transpose = 1 := by
    rw [rotation_transpose, rotation_mul_neg_rotation]
  simpa only [← mul_assoc, horth, one_mul] using hleft.symm

/-- For such a tensor, a zero determinant means that both directions are flat. -/
theorem det_eq_zero_iff_eq_zero_of_rotation (φ : ℝ) (H : Mat2)
    (hs : Real.sin φ ≠ 0) (hH : H.transpose = H)
    (hinv : (rotation φ).transpose * H * rotation φ = H) :
    H.det = 0 ↔ H = 0 := by
  have hscalar := symmetric_rotation_invariant_eq_scalar φ H hs hH hinv
  constructor
  · intro hdet
    have hdet' : (H 0 0 • (1 : Mat2)).det = 0 := by
      rw [← hscalar]
      exact hdet
    have hsq : H 0 0 ^ 2 = 0 := by
      simpa [Matrix.det_fin_two, pow_two] using hdet'
    have hzero : H 0 0 = 0 := sq_eq_zero_iff.mp hsq
    simpa [hzero] using hscalar
  · rintro rfl
    simp

end InfoGeometry.Routing.PlanarRotation
