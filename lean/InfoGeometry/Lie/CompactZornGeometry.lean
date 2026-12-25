/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/

import InfoGeometry.Lie.CompactZornLie
import Mathlib.Algebra.Lie.TraceForm
import Mathlib.Tactic.Linarith

/-!
# Geometry from the compact Zorn adjoint operators

The carrier is the real three-dimensional compact Lie algebra with bracket
`[x,y] = -2 x × y`. The metric is a native bilinear form, and the Killing
form is Mathlib's trace of the native adjoint representation.

The connection, torsion, and curvature below are algebraic operations on
left-invariant data. This file does not construct a smooth Lie group or a
Riemannian manifold. In particular its Ricci and scalar results concern the
explicit contractions defined here.
-/

noncomputable section

namespace InfoGeometry.Lie.CompactZorn

open InfoGeometry.Algebra
open scoped BigOperators

/-- The Euclidean pairing, bundled as a real bilinear form. -/
def metric : LinearMap.BilinForm ℝ Compact where
  toFun x :=
    { toFun := fun y => ZornVec3.dot x y
      map_add' := by
        intro y z
        exact ZornVec3.dot_add_right x y z
      map_smul' := by
        intro r y
        exact ZornVec3.dot_smul_right r x y }
  map_add' := by
    intro x y
    ext z
    exact ZornVec3.dot_add_left x y z
  map_smul' := by
    intro r x
    ext y
    exact ZornVec3.dot_smul_left r x y

@[simp] theorem metric_apply (x y : Compact) :
    metric x y = ZornVec3.dot x y := rfl

theorem metric_symmetric (x y : Compact) : metric x y = metric y x :=
  ZornVec3.dot_comm x y

theorem metric_self_nonneg (x : Compact) : 0 ≤ metric x x := by
  simpa only [metric_apply, ZornVec3.dot, Fin.sum_univ_three, pow_two] using
    add_nonneg
      (add_nonneg (sq_nonneg (x 0)) (sq_nonneg (x 1)))
      (sq_nonneg (x 2))

theorem metric_self_eq_zero_iff (x : Compact) : metric x x = 0 ↔ x = 0 := by
  constructor
  · intro h
    have h0 := sq_nonneg (x 0)
    have h1 := sq_nonneg (x 1)
    have h2 := sq_nonneg (x 2)
    simp only [metric_apply, ZornVec3.dot, Fin.sum_univ_three] at h
    have hx0 : x 0 = 0 := by nlinarith
    have hx1 : x 1 = 0 := by nlinarith
    have hx2 : x 2 = 0 := by nlinarith
    funext i
    fin_cases i <;> assumption
  · rintro rfl
    simp

theorem metric_self_pos {x : Compact} (hx : x ≠ 0) : 0 < metric x x :=
  lt_of_le_of_ne (metric_self_nonneg x)
    (Ne.symm (fun h => hx ((metric_self_eq_zero_iff x).mp h)))

/-- The ordered composition of actual native adjoints is a rank-one term
minus a scalar operator. -/
theorem ad_comp_apply (x y z : Compact) :
    (LieAlgebra.ad ℝ Compact x).comp (LieAlgebra.ad ℝ Compact y) z =
      (4 : ℝ) • (metric x z • y - metric x y • z) := by
  funext i
  fin_cases i <;>
    simp [LieAlgebra.ad_apply, bracket_apply, ZornVec3.cross,
      metric, ZornVec3.dot, Fin.sum_univ_three] <;> ring

/-- The normalization of the native Killing form, not a separately defined
matrix proxy for it. -/
theorem killingForm_eq_neg_eight_metric (x y : Compact) :
    killingForm ℝ Compact x y = -8 * metric x y := by
  rw [killingForm_apply_apply,
    LinearMap.trace_eq_matrix_trace ℝ basis]
  simp [Matrix.trace, LinearMap.toMatrix_apply, basis_repr, basis_apply,
    Fin.sum_univ_three, LieAlgebra.ad_apply, bracket_apply, ZornVec3.cross,
    metric, ZornVec3.dot]
  ring

theorem metric_eq_neg_eighth_killingForm (x y : Compact) :
    metric x y = -(1 / 8 : ℝ) * killingForm ℝ Compact x y := by
  rw [killingForm_eq_neg_eight_metric]
  ring

theorem killingForm_self_neg {x : Compact} (hx : x ≠ 0) :
    killingForm ℝ Compact x x < 0 := by
  rw [killingForm_eq_neg_eight_metric]
  have := metric_self_pos hx
  linarith

/-- The family `Dᵗₓ = t adₓ` on left-invariant algebraic data. -/
def connection (t : ℝ) (x : Compact) : Module.End ℝ Compact :=
  t • LieAlgebra.ad ℝ Compact x

@[simp] theorem connection_apply (t : ℝ) (x y : Compact) :
    connection t x y = t • ⁅x, y⁆ := rfl

/-- Torsion computed from the connection and the existing Lie bracket. -/
def torsion (t : ℝ) (x y : Compact) : Compact :=
  connection t x y - connection t y x - ⁅x, y⁆

/-- Curvature is the commutator of connection operators minus transport
along the Lie bracket. -/
def curvature (t : ℝ) (x y : Compact) : Module.End ℝ Compact :=
  (connection t x).comp (connection t y) -
    (connection t y).comp (connection t x) - connection t ⁅x, y⁆

theorem torsion_eq (t : ℝ) (x y : Compact) :
    torsion t x y = (2 * t - 1) • ⁅x, y⁆ := by
  funext i
  fin_cases i <;>
    simp [torsion, bracket_apply, ZornVec3.cross] <;> ring

theorem curvature_apply (t : ℝ) (x y z : Compact) :
    curvature t x y z = (t * (t - 1)) • ⁅⁅x, y⁆, z⁆ := by
  funext i
  fin_cases i <;>
    simp [curvature, connection, LieAlgebra.ad_apply, bracket_apply,
      ZornVec3.cross] <;> ring

theorem connection_metric_compatible (t : ℝ) (x y z : Compact) :
    metric (connection t x y) z + metric y (connection t x z) = 0 := by
  simp [connection, LieAlgebra.ad_apply, metric, ZornVec3.dot,
    Fin.sum_univ_three, bracket_apply, ZornVec3.cross, smul_eq_mul]
  ring

theorem torsion_pairing_eq_cartan (t : ℝ) (x y z : Compact) :
    metric (torsion t x y) z = ((2 * t - 1) / 2) * cartan x y z := by
  rw [torsion_eq]
  simp [metric, cartan, ZornVec3.dot, Fin.sum_univ_three,
    bracket_apply, ZornVec3.cross, smul_eq_mul]
  ring

@[simp] theorem torsion_half (x y : Compact) : torsion (1 / 2) x y = 0 := by
  rw [torsion_eq]
  norm_num

@[simp] theorem curvature_zero (x y : Compact) : curvature 0 x y = 0 := by
  ext z
  simp [curvature_apply]

@[simp] theorem curvature_one (x y : Compact) : curvature 1 x y = 0 := by
  ext z
  simp [curvature_apply]

theorem curvature_half (x y z : Compact) :
    curvature (1 / 2) x y z = metric y z • x - metric x z • y := by
  rw [curvature_apply]
  funext i
  fin_cases i <;>
    simp [metric, ZornVec3.dot, Fin.sum_univ_three,
      bracket_apply, ZornVec3.cross] <;> ring

/-- The numerator of sectional curvature is the Gram determinant. -/
theorem curvature_half_gram (x y : Compact) :
    metric (curvature (1 / 2) x y y) x =
      metric x x * metric y y - metric x y ^ 2 := by
  rw [curvature_half]
  simp only [map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply,
    smul_eq_mul]
  rw [metric_symmetric y x]
  ring

/-- The sectional quotient is one precisely on the stated nondegenerate
two-plane domain. -/
theorem sectional_quotient_eq_one (x y : Compact)
    (hplane : metric x x * metric y y - metric x y ^ 2 ≠ 0) :
    metric (curvature (1 / 2) x y y) x /
      (metric x x * metric y y - metric x y ^ 2) = 1 := by
  rw [curvature_half_gram]
  exact div_self hplane

/-- Ricci contraction in the explicit orthonormal coordinate basis. -/
def ricci (x y : Compact) : ℝ :=
  ∑ i : Fin 3, metric (curvature (1 / 2) (basis i) x y) (basis i)

theorem ricci_eq_two_metric (x y : Compact) : ricci x y = 2 * metric x y := by
  unfold ricci
  simp_rw [curvature_half]
  simp [metric, ZornVec3.dot, Fin.sum_univ_three, basis_apply]
  ring

/-- The scalar contraction of the algebraic Ricci form. -/
def scalarCurvature : ℝ := ∑ i : Fin 3, ricci (basis i) (basis i)

theorem scalarCurvature_eq_six : scalarCurvature = 6 := by
  norm_num [scalarCurvature, ricci_eq_two_metric, metric, ZornVec3.dot,
    Fin.sum_univ_three, basis_apply]

/-- Hamiltonian spin velocity for an explicitly supplied gradient vector. -/
def spinVelocity (mu gradient : Compact) : Compact := -⁅mu, gradient⁆

theorem spinVelocity_eq_cross (mu gradient : Compact) :
    spinVelocity mu gradient = (2 : ℝ) • ZornVec3.cross mu gradient := by
  funext i
  simp [spinVelocity, bracket_apply, smul_eq_mul]

theorem spinVelocity_tangent (mu gradient : Compact) :
    metric mu (spinVelocity mu gradient) = 0 := by
  rw [spinVelocity_eq_cross]
  simp [metric, ZornVec3.dot, Fin.sum_univ_three, ZornVec3.cross, smul_eq_mul]
  ring

theorem spinVelocity_energy_pairing (mu gradient : Compact) :
    metric gradient (spinVelocity mu gradient) = 0 := by
  rw [spinVelocity_eq_cross]
  simp [metric, ZornVec3.dot, Fin.sum_univ_three, ZornVec3.cross, smul_eq_mul]
  ring

end InfoGeometry.Lie.CompactZorn
