/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# A positive axial Gaussian amplitude-width matrix and its certified inverse

For a unit direction `n`, form the actual orthogonal projection matrices `P = n nᵀ` and
`Q = I - P`. The width ansatz is `w Q + (w / γ²) P`. Its inverse, positivity,
and directional action are algebraic consequences, not assumptions.

Here `w` is an amplitude width, reciprocal to the precision used in
`Analysis.RealGaussianPairIntegrals`. The corresponding normalized real
Gaussian probability covariance is half the amplitude-width matrix. A
contraction comparison requires `γ ≥ 1`; this file does not derive a Lorentz
transformation of a time-dependent wave packet.
-/

noncomputable section

namespace InfoGeometry.Physics.AxialGaussianWidth

open Matrix

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Matrix projecting onto a unit axial direction when `n · n = 1`. -/
def parallel (n : ι → ℝ) : Matrix ι ι ℝ := vecMulVec n n

/-- Complementary transverse matrix. -/
def transverse (n : ι → ℝ) : Matrix ι ι ℝ := 1 - parallel n

omit [Fintype ι] [DecidableEq ι] in
theorem parallel_transpose (n : ι → ℝ) : (parallel n)ᵀ = parallel n := by
  exact transpose_vecMulVec n n

omit [Fintype ι] in
theorem transverse_transpose (n : ι → ℝ) : (transverse n)ᵀ = transverse n := by
  simp only [transverse, transpose_sub, transpose_one, parallel_transpose]

omit [DecidableEq ι] in
theorem parallel_sq (n : ι → ℝ) (hn : n ⬝ᵥ n = 1) :
    parallel n * parallel n = parallel n := by
  simp only [parallel, vecMulVec_mul_vecMulVec, hn, one_smul]

theorem transverse_sq (n : ι → ℝ) (hn : n ⬝ᵥ n = 1) :
    transverse n * transverse n = transverse n := by
  simp only [transverse, sub_mul, mul_sub, one_mul, mul_one, parallel_sq n hn]
  abel

theorem parallel_mul_transverse (n : ι → ℝ) (hn : n ⬝ᵥ n = 1) :
    parallel n * transverse n = 0 := by
  rw [transverse, mul_sub, mul_one, parallel_sq n hn, sub_self]

theorem transverse_mul_parallel (n : ι → ℝ) (hn : n ⬝ᵥ n = 1) :
    transverse n * parallel n = 0 := by
  rw [transverse, sub_mul, one_mul, parallel_sq n hn, sub_self]

omit [Fintype ι] in
theorem transverse_add_parallel (n : ι → ℝ) : transverse n + parallel n = 1 :=
  sub_add_cancel _ _

/-- Actual amplitude-width matrix; `γ > 0` alone permits expansion or contraction. -/
def width (n : ι → ℝ) (w γ : ℝ) : Matrix ι ι ℝ :=
  w • transverse n + (w / γ ^ 2) • parallel n

/-- Explicit precision candidate, certified on both sides below. -/
def precision (n : ι → ℝ) (w γ : ℝ) : Matrix ι ι ℝ :=
  w⁻¹ • transverse n + (γ ^ 2 / w) • parallel n

omit [Fintype ι] in
theorem width_transpose (n : ι → ℝ) (w γ : ℝ) : (width n w γ)ᵀ = width n w γ := by
  simp only [width, transpose_add, transpose_smul, transverse_transpose, parallel_transpose]

omit [Fintype ι] in
theorem precision_transpose (n : ι → ℝ) (w γ : ℝ) :
    (precision n w γ)ᵀ = precision n w γ := by
  simp only [precision, transpose_add, transpose_smul, transverse_transpose, parallel_transpose]

theorem axial_product (n : ι → ℝ) (hn : n ⬝ᵥ n = 1) (a b u v : ℝ) :
    (a • transverse n + b • parallel n) *
        (u • transverse n + v • parallel n) =
      (a * u) • transverse n + (b * v) • parallel n := by
  simp only [add_mul, mul_add, smul_mul_assoc, mul_smul_comm,
    transverse_sq n hn, parallel_sq n hn, transverse_mul_parallel n hn,
    parallel_mul_transverse n hn, smul_zero, add_zero, zero_add, smul_smul]
  rw [mul_comm u a, mul_comm v b]

theorem width_mul_precision (n : ι → ℝ) (hn : n ⬝ᵥ n = 1)
    {w γ : ℝ} (hw : w ≠ 0) (hγ : γ ≠ 0) :
    width n w γ * precision n w γ = 1 := by
  rw [width, precision, axial_product n hn]
  have h : (w / γ ^ 2) * (γ ^ 2 / w) = 1 := by field_simp
  rw [mul_inv_cancel₀ hw, h, one_smul, one_smul, transverse_add_parallel]

theorem precision_mul_width (n : ι → ℝ) (hn : n ⬝ᵥ n = 1)
    {w γ : ℝ} (hw : w ≠ 0) (hγ : γ ≠ 0) :
    precision n w γ * width n w γ = 1 := by
  rw [precision, width, axial_product n hn]
  have h : (γ ^ 2 / w) * (w / γ ^ 2) = 1 := by field_simp
  rw [inv_mul_cancel₀ hw, h, one_smul, one_smul, transverse_add_parallel]

/-- Identify Mathlib's totalized matrix inverse only after a two-sided certificate. -/
theorem width_inv (n : ι → ℝ) (hn : n ⬝ᵥ n = 1)
    {w γ : ℝ} (hw : w ≠ 0) (hγ : γ ≠ 0) :
    (width n w γ)⁻¹ = precision n w γ :=
  Matrix.inv_eq_left_inv (precision_mul_width n hn hw hγ)

omit [DecidableEq ι] in
theorem parallel_mulVec (n x : ι → ℝ) :
    parallel n *ᵥ x = (n ⬝ᵥ x) • n := by
  ext i
  simp only [parallel, mulVec, dotProduct, vecMulVec_apply, Pi.smul_apply, smul_eq_mul]
  rw [Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro j _
  ring

theorem transverse_mulVec (n x : ι → ℝ) :
    transverse n *ᵥ x = x - (n ⬝ᵥ x) • n := by
  rw [transverse, sub_mulVec, one_mulVec, parallel_mulVec]

theorem width_axis (n : ι → ℝ) (hn : n ⬝ᵥ n = 1) (w γ : ℝ) :
    width n w γ *ᵥ n = (w / γ ^ 2) • n := by
  simp only [width, add_mulVec, smul_mulVec, transverse_mulVec, parallel_mulVec,
    hn, one_smul, sub_self, smul_zero, zero_add]

theorem width_transverse (n x : ι → ℝ) (hx : n ⬝ᵥ x = 0) (w γ : ℝ) :
    width n w γ *ᵥ x = w • x := by
  simp only [width, add_mulVec, smul_mulVec, transverse_mulVec, parallel_mulVec,
    hx, zero_smul, sub_zero, smul_zero, add_zero]

theorem width_quadratic (n x : ι → ℝ) (w γ : ℝ) :
    x ⬝ᵥ (width n w γ *ᵥ x) =
      w * (x ⬝ᵥ x) + (w / γ ^ 2 - w) * (n ⬝ᵥ x) ^ 2 := by
  simp only [width, add_mulVec, smul_mulVec, transverse_mulVec, parallel_mulVec,
    dotProduct_add, dotProduct_sub, dotProduct_smul, smul_eq_mul]
  rw [dotProduct_comm x n]
  ring

theorem precision_quadratic (n x : ι → ℝ) (w γ : ℝ) :
    x ⬝ᵥ (precision n w γ *ᵥ x) =
      w⁻¹ * (x ⬝ᵥ x) + (γ ^ 2 / w - w⁻¹) * (n ⬝ᵥ x) ^ 2 := by
  simp only [precision, add_mulVec, smul_mulVec, transverse_mulVec, parallel_mulVec,
    dotProduct_add, dotProduct_sub, dotProduct_smul, smul_eq_mul]
  rw [dotProduct_comm x n]
  ring

omit [DecidableEq ι] in
private theorem self_dot_nonneg (x : ι → ℝ) : 0 ≤ x ⬝ᵥ x :=
  Finset.sum_nonneg (fun i _ => mul_self_nonneg (x i))

omit [DecidableEq ι] in
private theorem self_dot_pos {x : ι → ℝ} (hx : x ≠ 0) : 0 < x ⬝ᵥ x := by
  exact lt_of_le_of_ne (self_dot_nonneg x) (Ne.symm (dotProduct_self_eq_zero.not.mpr hx))

theorem transverse_norm_square (n x : ι → ℝ) (hn : n ⬝ᵥ n = 1) :
    (transverse n *ᵥ x) ⬝ᵥ (transverse n *ᵥ x) =
      x ⬝ᵥ x - (n ⬝ᵥ x) ^ 2 := by
  rw [transverse_mulVec]
  simp only [sub_dotProduct, dotProduct_sub, smul_dotProduct, dotProduct_smul,
    smul_eq_mul, hn]
  rw [dotProduct_comm x n]
  ring

theorem width_quadratic_decomposition (n x : ι → ℝ) (hn : n ⬝ᵥ n = 1) (w γ : ℝ) :
    x ⬝ᵥ (width n w γ *ᵥ x) =
      w * ((transverse n *ᵥ x) ⬝ᵥ (transverse n *ᵥ x)) +
        (w / γ ^ 2) * (n ⬝ᵥ x) ^ 2 := by
  rw [width_quadratic, transverse_norm_square n x hn]
  ring

theorem width_quadratic_pos (n : ι → ℝ) (hn : n ⬝ᵥ n = 1)
    {w γ : ℝ} (hw : 0 < w) (hγ : 0 < γ) {x : ι → ℝ} (hx : x ≠ 0) :
    0 < x ⬝ᵥ (width n w γ *ᵥ x) := by
  rw [width_quadratic_decomposition n x hn]
  have hwγ : 0 < w / γ ^ 2 := div_pos hw (sq_pos_of_pos hγ)
  by_cases hq : transverse n *ᵥ x = 0
  · have hd : n ⬝ᵥ x ≠ 0 := by
      intro hd
      rw [transverse_mulVec, hd, zero_smul, sub_zero] at hq
      exact hx hq
    rw [hq, dotProduct_zero, mul_zero, zero_add]
    exact mul_pos hwγ (sq_pos_of_ne_zero hd)
  · exact add_pos_of_pos_of_nonneg (mul_pos hw (self_dot_pos hq))
      (mul_nonneg hwγ.le (sq_nonneg _))

/-- Native positive definiteness is derived from the constructed axial matrix. -/
theorem width_posDef (n : ι → ℝ) (hn : n ⬝ᵥ n = 1)
    {w γ : ℝ} (hw : 0 < w) (hγ : 0 < γ) : (width n w γ).PosDef := by
  apply Matrix.PosDef.of_dotProduct_mulVec_pos
  · exact Matrix.isHermitian_iff_isSymm.mpr (width_transpose n w γ)
  · intro x hx
    simpa only [star_trivial] using width_quadratic_pos n hn hw hγ hx

/-- The longitudinal amplitude-width coefficient is no larger for `γ ≥ 1`. -/
theorem longitudinal_le_width {w γ : ℝ} (hw : 0 ≤ w) (hγ : 1 ≤ γ) :
    w / γ ^ 2 ≤ w := by
  have hγpos : 0 < γ ^ 2 := by positivity
  apply (div_le_iff₀ hγpos).2
  have hγsq : 1 ≤ γ ^ 2 := by nlinarith
  nlinarith [mul_le_mul_of_nonneg_left hγsq hw]

theorem longitudinal_lt_width {w γ : ℝ} (hw : 0 < w) (hγ : 1 < γ) :
    w / γ ^ 2 < w := by
  have hγpos : 0 < γ ^ 2 := by positivity
  apply (div_lt_iff₀ hγpos).2
  have hγsq : 1 < γ ^ 2 := by nlinarith
  nlinarith [mul_lt_mul_of_pos_left hγsq hw]

end InfoGeometry.Physics.AxialGaussianWidth
