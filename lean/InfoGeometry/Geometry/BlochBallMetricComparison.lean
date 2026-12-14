/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.LinearAlgebra.BilinearForm.Hom
import Mathlib.LinearAlgebra.BilinearForm.Properties
import Mathlib.Tactic.Ext
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Bures and Klein coordinate forms on a real open ball

The source prose calls

`⟪u,v⟫ / (2 (1 - ‖r‖²)) + ⟪r,u⟫ ⟪r,v⟫ / (2 (1 - ‖r‖²)²)`

the qubit Bures/Fisher metric. It is instead half of the usual Klein
coordinate form. The Bures coordinate form, with the normalization in which
SLD Fisher information is four times Bures, is

`(1/4) (⟪u,v⟫ + ⟪r,u⟫ ⟪r,v⟫ / (1 - ‖r‖²))`.

These are native real bilinear forms, not scalar or radial stand-ins. The
comparison retains both independent tangent directions and the rank-one term.
The precise scope is algebraic: symmetry, positivity inside the unit ball,
and the nonconstant conformal factor are proved from these formulas. Their
identification with a matrix square-root definition of Bures distance, a
hyperboloid pullback, curvature, or geodesic completeness is not asserted here.
The qubit interpretation uses a three-dimensional real inner product space;
the algebraic comparison is valid in every real inner product space.

Provenance: uploaded `Pasted text(20261214-142851).txt`, lines 911–937,
repeated at 1457–1483. Relevant existing owners inspected include
`Physics.QuantumRetrodictionInformationGeometry` (matrix SLD trace forms),
`External.Auto.BuresMetricClosedCartography` (a different simplified scalar
formula), and `Projective.BuresMetricStabilization` (conditional distance
transport). This module does not change or rely on their metric identifications.
-/

set_option autoImplicit false

noncomputable section

namespace InfoGeometry.Geometry.BlochBallMetricComparison

open scoped InnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The rank-one bilinear form `r♭ ⊗ r♭`, built from native linear maps. -/
def radialForm (r : E) : LinearMap.BilinForm ℝ E :=
  LinearMap.BilinForm.linMulLin (innerₗ E r) (innerₗ E r)

@[simp] theorem radialForm_apply (r u v : E) :
    radialForm r u v = ⟪r, u⟫_ℝ * ⟪r, v⟫_ℝ := rfl

/-- The qubit Bures coordinate formula, generalized to a real inner product space. -/
def buresForm (r : E) : LinearMap.BilinForm ℝ E :=
  (1 / 4 : ℝ) • (innerₗ E + (1 - ‖r‖ ^ 2)⁻¹ • radialForm r)

/-- The Klein coordinate formula on the open unit ball. -/
def kleinForm (r : E) : LinearMap.BilinForm ℝ E :=
  (1 - ‖r‖ ^ 2)⁻¹ • innerₗ E + ((1 - ‖r‖ ^ 2) ^ 2)⁻¹ • radialForm r

/-- The tensor displayed in the prose is half of the Klein form. -/
def proseForm (r : E) : LinearMap.BilinForm ℝ E :=
  (1 / 2 : ℝ) • kleinForm r

@[simp] theorem buresForm_apply (r u v : E) :
    buresForm r u v =
      (1 / 4 : ℝ) * (⟪u, v⟫_ℝ + ⟪r, u⟫_ℝ * ⟪r, v⟫_ℝ / (1 - ‖r‖ ^ 2)) := by
  simp only [buresForm, LinearMap.smul_apply, LinearMap.add_apply,
    smul_eq_mul, innerₗ_apply_apply, radialForm_apply]
  ring

@[simp] theorem kleinForm_apply (r u v : E) :
    kleinForm r u v =
      ⟪u, v⟫_ℝ / (1 - ‖r‖ ^ 2) +
        ⟪r, u⟫_ℝ * ⟪r, v⟫_ℝ / (1 - ‖r‖ ^ 2) ^ 2 := by
  simp only [kleinForm, LinearMap.smul_apply, LinearMap.add_apply,
    smul_eq_mul, innerₗ_apply_apply, radialForm_apply]
  ring

@[simp] theorem proseForm_apply (r u v : E) :
    proseForm r u v =
      ⟪u, v⟫_ℝ / (2 * (1 - ‖r‖ ^ 2)) +
        ⟪r, u⟫_ℝ * ⟪r, v⟫_ℝ / (2 * (1 - ‖r‖ ^ 2) ^ 2) := by
  simp only [proseForm, LinearMap.smul_apply, smul_eq_mul, kleinForm_apply]
  simp only [div_eq_mul_inv, mul_inv]
  ring

omit [InnerProductSpace ℝ E] in
/-- The denominators are certified positive on the open ball. -/
theorem one_sub_norm_sq_pos {r : E} (hr : ‖r‖ < 1) :
    0 < 1 - ‖r‖ ^ 2 :=
  sub_pos.mpr ((sq_lt_one_iff₀ (norm_nonneg r)).2 hr)

theorem buresForm_symmetric (r u v : E) :
    buresForm r u v = buresForm r v u := by
  simp only [buresForm_apply]
  rw [real_inner_comm v u]
  ring

theorem kleinForm_symmetric (r u v : E) :
    kleinForm r u v = kleinForm r v u := by
  simp only [kleinForm_apply]
  rw [real_inner_comm v u]
  ring

/-- Bilinearity is carried by `LinearMap.BilinForm`; this records symmetry. -/
theorem buresForm_isSymm (r : E) : (buresForm r).IsSymm :=
  ⟨buresForm_symmetric r⟩

theorem kleinForm_isSymm (r : E) : (kleinForm r).IsSymm :=
  ⟨kleinForm_symmetric r⟩

/-- The Klein form has a nonconstant conformal factor relative to Bures. -/
theorem kleinForm_apply_eq_conformal_bures {r : E} (hr : ‖r‖ < 1) (u v : E) :
    kleinForm r u v = (4 / (1 - ‖r‖ ^ 2)) * buresForm r u v := by
  rw [kleinForm_apply, buresForm_apply]
  have hd : 1 - ‖r‖ ^ 2 ≠ 0 := ne_of_gt (one_sub_norm_sq_pos hr)
  field_simp [hd]

/-- Equality holds as native bilinear forms, with both tangent arguments free. -/
theorem kleinForm_eq_conformal_bures {r : E} (hr : ‖r‖ < 1) :
    kleinForm r = (4 / (1 - ‖r‖ ^ 2)) • buresForm r := by
  ext u v
  exact kleinForm_apply_eq_conformal_bures hr u v

theorem proseForm_apply_eq_conformal_bures {r : E} (hr : ‖r‖ < 1) (u v : E) :
    proseForm r u v = (2 / (1 - ‖r‖ ^ 2)) * buresForm r u v := by
  change (1 / 2 : ℝ) * kleinForm r u v = _
  rw [kleinForm_apply_eq_conformal_bures hr]
  ring

theorem buresForm_nonneg {r : E} (hr : ‖r‖ < 1) (u : E) :
    0 ≤ buresForm r u u := by
  rw [buresForm_apply]
  have hi : 0 ≤ ⟪u, u⟫_ℝ := by
    rw [real_inner_self_eq_norm_sq]
    exact sq_nonneg ‖u‖
  have hrad : 0 ≤ ⟪r, u⟫_ℝ * ⟪r, u⟫_ℝ / (1 - ‖r‖ ^ 2) :=
    div_nonneg (mul_self_nonneg _) (one_sub_norm_sq_pos hr).le
  exact mul_nonneg (by norm_num) (add_nonneg hi hrad)

theorem buresForm_pos {r u : E} (hr : ‖r‖ < 1) (hu : u ≠ 0) :
    0 < buresForm r u u := by
  rw [buresForm_apply]
  have hrad : 0 ≤ ⟪r, u⟫_ℝ * ⟪r, u⟫_ℝ / (1 - ‖r‖ ^ 2) :=
    div_nonneg (mul_self_nonneg _) (one_sub_norm_sq_pos hr).le
  exact mul_pos (by norm_num) (add_pos_of_pos_of_nonneg (real_inner_self_pos.mpr hu) hrad)

theorem kleinForm_pos {r u : E} (hr : ‖r‖ < 1) (hu : u ≠ 0) :
    0 < kleinForm r u u := by
  rw [kleinForm_apply_eq_conformal_bures hr]
  exact mul_pos (div_pos (by norm_num) (one_sub_norm_sq_pos hr)) (buresForm_pos hr hu)

theorem proseForm_pos {r u : E} (hr : ‖r‖ < 1) (hu : u ≠ 0) :
    0 < proseForm r u u := by
  rw [proseForm_apply_eq_conformal_bures hr]
  exact mul_pos (div_pos (by norm_num) (one_sub_norm_sq_pos hr)) (buresForm_pos hr hu)

theorem buresForm_isPosSemidef {r : E} (hr : ‖r‖ < 1) :
    (buresForm r).IsPosSemidef :=
  ⟨buresForm_isSymm r, ⟨buresForm_nonneg hr⟩⟩

/-- At the center, the Bures convention is one quarter of the inner product. -/
@[simp] theorem buresForm_zero_apply (u v : E) :
    buresForm (0 : E) u v = (1 / 4 : ℝ) * ⟪u, v⟫_ℝ := by
  simp [buresForm_apply]

@[simp] theorem proseForm_zero_apply (u v : E) :
    proseForm (0 : E) u v = (1 / 2 : ℝ) * ⟪u, v⟫_ℝ := by
  simp [proseForm_apply, div_eq_mul_inv, mul_comm]

/-- Even at the center, the two displayed normalizations differ. -/
theorem buresForm_zero_lt_proseForm_zero {u : E} (hu : u ≠ 0) :
    buresForm (0 : E) u u < proseForm (0 : E) u u := by
  rw [buresForm_zero_apply, proseForm_zero_apply]
  have hi : 0 < ⟪u, u⟫_ℝ := real_inner_self_pos.mpr hu
  nlinarith

/-- A tangent orthogonal to the radius has no rank-one correction in Bures. -/
theorem buresForm_of_orthogonal (r u v : E) (hu : ⟪r, u⟫_ℝ = 0) :
    buresForm r u v = (1 / 4 : ℝ) * ⟪u, v⟫_ℝ := by
  simp [buresForm_apply, hu]

/-- The Klein tangential factor still depends on the base point. -/
theorem kleinForm_of_orthogonal (r u v : E) (hu : ⟪r, u⟫_ℝ = 0) :
    kleinForm r u v = ⟪u, v⟫_ℝ / (1 - ‖r‖ ^ 2) := by
  simp [kleinForm_apply, hu]

/-- The radial coordinate formula for Bures has one denominator factor. -/
theorem buresForm_radial {r : E} (hr : ‖r‖ < 1) :
    buresForm r r r = ‖r‖ ^ 2 / (4 * (1 - ‖r‖ ^ 2)) := by
  rw [buresForm_apply, real_inner_self_eq_norm_sq]
  have hd : 1 - ‖r‖ ^ 2 ≠ 0 := ne_of_gt (one_sub_norm_sq_pos hr)
  field_simp [hd]
  ring

/-- The Klein radial coordinate formula has two denominator factors. -/
theorem kleinForm_radial {r : E} (hr : ‖r‖ < 1) :
    kleinForm r r r = ‖r‖ ^ 2 / (1 - ‖r‖ ^ 2) ^ 2 := by
  rw [kleinForm_apply_eq_conformal_bures hr, buresForm_radial hr]
  have hd : 1 - ‖r‖ ^ 2 ≠ 0 := ne_of_gt (one_sub_norm_sq_pos hr)
  field_simp [hd]

/-- The discrepancy is not fixed by choosing another constant metric convention. -/
theorem no_constant_rescaling_on_real_ball :
    ¬ ∃ c : ℝ, ∀ r : ℝ, ‖r‖ < 1 →
      proseForm r (1 : ℝ) 1 = c * buresForm r (1 : ℝ) 1 := by
  rintro ⟨c, hc⟩
  have hzero := hc 0 (by norm_num)
  have hhalf := hc (1 / 2) (by norm_num)
  norm_num [proseForm_apply, buresForm_apply, Real.inner_apply] at hzero hhalf
  linarith

end InfoGeometry.Geometry.BlochBallMetricComparison
