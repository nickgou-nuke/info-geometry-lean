/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import Mathlib.Algebra.Ring.Idempotent
import Mathlib.Data.Matrix.Mul
import Mathlib.Basic.Real.Basic
set_option autoImplicit false

/-!
# Radial and transverse projector frames

A real unit direction `u` gives the actual outer-product projector `u uᵀ`.
The frame `a (1-P) + b P` scales transverse and radial vectors separately.
Its products, inverse, and induced Euclidean Gram form are computed exactly.

For a radial coordinate map, the familiar coefficient choices are `R(r)/r`
and `R'(r)`. This module proves the finite matrix algebra for those two
coefficients; it does not construct that coordinate map, differentiate it,
or establish a UCOM operator transformation or nuclear dynamics.
-/

namespace InfoGeometry.LinearAlgebra.RadialProjectorFrame

open Matrix

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- The native rank-one outer product associated with a radial direction. -/
def radialProjector (u : n → ℝ) : Matrix n n ℝ := vecMulVec u u

omit [DecidableEq n] in
theorem radialProjector_idempotent (u : n → ℝ) (hu : dotProduct u u = 1) :
    IsIdempotentElem (radialProjector u) := by
  change vecMulVec u u * vecMulVec u u = vecMulVec u u
  rw [vecMulVec_mul_vecMulVec, hu, one_smul]

omit [Fintype n] [DecidableEq n] in
@[simp] theorem radialProjector_transpose (u : n → ℝ) :
    (radialProjector u)ᵀ = radialProjector u :=
  transpose_vecMulVec u u

/-- Two independent coefficients act on the complementary projector
subspaces. A nonzero radial coefficient alone does not ensure invertibility. -/
def radialFrame (u : n → ℝ) (a b : ℝ) : Matrix n n ℝ :=
  a • (1 - radialProjector u) + b • radialProjector u

theorem radialFrame_mul (u : n → ℝ) (hu : dotProduct u u = 1)
    (a b c d : ℝ) :
    radialFrame u a b * radialFrame u c d = radialFrame u (a * c) (b * d) := by
  have hp := radialProjector_idempotent u hu
  simp only [radialFrame, add_mul, mul_add, smul_mul_assoc, mul_smul_comm,
    smul_smul, hp.eq, hp.one_sub.eq, hp.mul_one_sub_self, hp.one_sub_mul_self,
    smul_zero, add_zero, zero_add]
  ring_nf

@[simp] theorem radialFrame_transpose (u : n → ℝ) (a b : ℝ) :
    (radialFrame u a b)ᵀ = radialFrame u a b := by
  simp only [radialFrame, transpose_add, transpose_smul, transpose_sub,
    transpose_one, radialProjector_transpose]

/-- The induced Euclidean metric has squared radial and transverse
coefficients, with the same actual projector. -/
theorem radialFrame_metric (u : n → ℝ) (hu : dotProduct u u = 1) (a b : ℝ) :
    (radialFrame u a b)ᵀ * radialFrame u a b =
      a ^ 2 • (1 - radialProjector u) + b ^ 2 • radialProjector u := by
  rw [radialFrame_transpose, radialFrame_mul u hu]
  simp only [radialFrame, pow_two]

/-- Nonzero scaling on both subspaces constructs a native matrix unit with
its two-sided inverse, without a determinant hypothesis. -/
noncomputable def radialFrameUnit (u : n → ℝ) (hu : dotProduct u u = 1)
    (a b : ℝ) (ha : a ≠ 0) (hb : b ≠ 0) : (Matrix n n ℝ)ˣ where
  val := radialFrame u a b
  inv := radialFrame u a⁻¹ b⁻¹
  val_inv := by
    rw [radialFrame_mul u hu]
    simp [radialFrame, ha, hb]
  inv_val := by
    rw [radialFrame_mul u hu]
    simp [radialFrame, ha, hb]

@[simp] theorem radialFrameUnit_val (u : n → ℝ) (hu : dotProduct u u = 1)
    (a b : ℝ) (ha : a ≠ 0) (hb : b ≠ 0) :
    (radialFrameUnit u hu a b ha hb : Matrix n n ℝ) = radialFrame u a b := rfl

@[simp] theorem radialFrameUnit_inverse (u : n → ℝ) (hu : dotProduct u u = 1)
    (a b : ℝ) (ha : a ≠ 0) (hb : b ≠ 0) :
    (↑(radialFrameUnit u hu a b ha hb)⁻¹ : Matrix n n ℝ) =
      radialFrame u a⁻¹ b⁻¹ := rfl

/-- The radial direction is an eigenvector with the longitudinal coefficient. -/
theorem radialFrame_mulVec_radial (u : n → ℝ) (hu : dotProduct u u = 1)
    (a b : ℝ) : radialFrame u a b *ᵥ u = b • u := by
  have hp : radialProjector u *ᵥ u = u := by
    simp only [radialProjector, vecMulVec_mulVec, hu, MulOpposite.op_one, one_smul]
  simp only [radialFrame, add_mulVec, smul_mulVec, sub_mulVec,
    one_mulVec, hp, sub_self, smul_zero, zero_add]

/-- Vectors orthogonal to the radial direction have the transverse coefficient. -/
theorem radialFrame_mulVec_transverse (u v : n → ℝ)
    (huv : dotProduct u v = 0) (a b : ℝ) :
    radialFrame u a b *ᵥ v = a • v := by
  have hp : radialProjector u *ᵥ v = 0 := by
    simp only [radialProjector, vecMulVec_mulVec, huv, MulOpposite.op_zero, zero_smul]
  simp only [radialFrame, add_mulVec, smul_mulVec, sub_mulVec,
    one_mulVec, hp, sub_zero, smul_zero, add_zero]

end InfoGeometry.LinearAlgebra.RadialProjectorFrame

#print axioms InfoGeometry.LinearAlgebra.RadialProjectorFrame.radialFrame_mul
#print axioms InfoGeometry.LinearAlgebra.RadialProjectorFrame.radialFrameUnit
#print axioms InfoGeometry.LinearAlgebra.RadialProjectorFrame.radialFrame_metric
