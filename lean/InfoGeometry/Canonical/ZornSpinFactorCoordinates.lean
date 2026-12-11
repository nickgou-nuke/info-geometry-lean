/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/

import InfoGeometry.Algebra.ZornAlternativeLaws
import InfoGeometry.Canonical.SplitOctonionSpinFactorJordan
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.LinearAlgebra.BilinearForm.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith

/-!
# Real spin coordinates for the actual Zorn Jordan product

The seven spatial coordinates are the existing traceless Zorn generator.
The normalized existing Clifford pairing supplies the spin-factor form.
The product theorem transports the actual symmetrized Zorn multiplication;
it does not install an associative multiplication on the Zorn carrier.

The final equivalence identifies trace-one idempotents in the positive real
slice with the native Euclidean unit sphere in four dimensions. It is a set
equivalence, with no assertion about a cohomology class or a homogeneous space.
-/

noncomputable section

namespace InfoGeometry.Canonical.ZornSpinFactor

open InfoGeometry.Algebra
open InfoGeometry.Algebra.ZornVectorMatrix

abbrev Spatial := ℝ × ZornVec3 ℝ × ZornVec3 ℝ
abbrev Coordinates := ℝ × Spatial

/-- Half the existing traceless Clifford pairing, bundled bilinearly. -/
def spatialForm : LinearMap.BilinForm ℝ Spatial :=
  let f : Spatial → Spatial → ℝ := fun u v => (1 / 2 : ℝ) *
    zornTracelessPairing u.1 u.2.1 u.2.2 v.1 v.2.1 v.2.2
  LinearMap.mk₂ ℝ f
    (by
      intro u v w
      have h : f (u + v) w = f u w + f v w := by
        simp [f, zornTracelessPairing, ZornVec3.dot, Fin.sum_univ_three]
        ring
      exact h)
    (by
      intro c u v
      have h : f (c • u) v = c • f u v := by
        simp [f, zornTracelessPairing, ZornVec3.dot, Fin.sum_univ_three]
        ring
      exact h)
    (by
      intro u v w
      have h : f u (v + w) = f u v + f u w := by
        simp [f, zornTracelessPairing, ZornVec3.dot, Fin.sum_univ_three]
        ring
      exact h)
    (by
      intro c u v
      have h : f u (c • v) = c • f u v := by
        simp [f, zornTracelessPairing, ZornVec3.dot, Fin.sum_univ_three]
        ring
      exact h)

theorem spatialForm_apply (u v : Spatial) :
    spatialForm u v = u.1 * v.1 +
      (ZornVec3.dot u.2.1 v.2.2 + ZornVec3.dot v.2.1 u.2.2) / 2 := by
  simp [spatialForm, zornTracelessPairing]
  ring

theorem spatialForm_symmetric (u v : Spatial) :
    spatialForm u v = spatialForm v u := by
  rw [spatialForm_apply, spatialForm_apply]
  ring

theorem spatialForm_self (u : Spatial) :
    spatialForm u u = zornTracelessCasimir u.1 u.2.1 u.2.2 := by
  rw [spatialForm_apply]
  simp [zornTracelessCasimir]

/-- The scalar part and seven traceless coordinates, with their actual inverse. -/
def coordinates : ZornVectorMatrix ℝ ≃ₗ[ℝ] Coordinates where
  toFun X := ((X.a + X.b) / 2, (X.a - X.b) / 2, X.v, X.w)
  invFun x := scalar x.1 + zornTracelessFlowGen x.2.1 x.2.2.1 x.2.2.2
  left_inv X := by
    ext i <;> simp [scalar, zornTracelessFlowGen, zvm_add_def, add] <;> ring
  right_inv x := by
    ext i <;> simp [scalar, zornTracelessFlowGen, zvm_add_def, add]
    ring
  map_add' X Y := by
    ext i <;> simp [zvm_add_def, add] <;> ring
  map_smul' c X := by
    ext i <;> simp [zvm_smul_def, smul] <;> ring

theorem coordinates_symm_apply (x : Coordinates) :
    coordinates.symm x =
      ⟨x.1 + x.2.1, x.2.2.1, x.2.2.2, x.1 - x.2.1⟩ := by
  ext i <;> simp [coordinates, scalar, zornTracelessFlowGen, zvm_add_def, add]
  ring

/-- The spin-factor product associated to the constructed spatial form. -/
def spinProduct (x y : Coordinates) : Coordinates :=
  (x.1 * y.1 + spatialForm x.2 y.2, x.1 • y.2 + y.1 • x.2)

/-- Exact transport of the existing Jordan product into spin coordinates. -/
theorem coordinates_jordanProduct (X Y : ZornVectorMatrix ℝ) :
    coordinates (jordanProduct X Y) = spinProduct (coordinates X) (coordinates Y) := by
  ext i
  all_goals try fin_cases i
  all_goals
    simp [coordinates, spinProduct, spatialForm, zornTracelessPairing,
      jordanProduct, add, smul, mul, ZornVec3.dot, ZornVec3.cross,
      Fin.sum_univ_three]
  all_goals ring

/-- The coordinate multiplication has the Jordan identity by actual transport. -/
theorem spinProduct_jordan_identity (x y : Coordinates) :
    spinProduct x (spinProduct y (spinProduct x x)) =
      spinProduct (spinProduct x y) (spinProduct x x) := by
  have h := congrArg coordinates
    (jordan_identity (coordinates.symm x) (coordinates.symm y))
  simpa only [coordinates_jordanProduct, LinearEquiv.apply_symm_apply] using h

theorem norm_coordinates (x : Coordinates) :
    norm (coordinates.symm x) = x.1 ^ 2 - spatialForm x.2 x.2 := by
  rw [coordinates_symm_apply, spatialForm_self]
  simp [ZornVectorMatrix.norm, zornTracelessCasimir]
  ring

/-- An explicit change from the mixed `v,w` pairing to positive/negative coordinates. -/
def diagonalSpatial : Spatial ≃ₗ[ℝ] (ℝ × ZornVec3 ℝ) × ZornVec3 ℝ where
  toFun u := ((u.1, (1 / 2 : ℝ) • (u.2.1 + u.2.2)),
    (1 / 2 : ℝ) • (u.2.1 - u.2.2))
  invFun q := (q.1.1, q.1.2 + q.2, q.1.2 - q.2)
  left_inv u := by
    ext i <;> simp <;> ring
  right_inv q := by
    ext i <;> simp <;> ring
  map_add' u v := by
    ext i <;> simp <;> ring
  map_smul' c u := by
    ext i <;> simp <;> ring

/-- The spatial form has four positive and three negative coordinate squares. -/
theorem spatialForm_diagonal (u : Spatial) :
    spatialForm u u = (diagonalSpatial u).1.1 ^ 2 +
      ZornVec3.dot (diagonalSpatial u).1.2 (diagonalSpatial u).1.2 -
      ZornVec3.dot (diagonalSpatial u).2 (diagonalSpatial u).2 := by
  simp [spatialForm, zornTracelessPairing, diagonalSpatial, ZornVec3.dot,
    Fin.sum_univ_three]
  ring

/-- Positive spatial coordinates are embedded by the existing `w=v` slice. -/
def positiveSpatial : (ℝ × ZornVec3 ℝ) →ₗ[ℝ] Spatial where
  toFun u := (u.1, u.2, u.2)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem spatialForm_positive (u v : ℝ × ZornVec3 ℝ) :
    spatialForm (positiveSpatial u) (positiveSpatial v) =
      u.1 * v.1 + ZornVec3.dot u.2 v.2 := by
  simp [spatialForm, positiveSpatial, zornTracelessPairing, ZornVec3.dot_comm]
  ring

theorem positiveSpatial_nondegenerate (u : ℝ × ZornVec3 ℝ) :
    spatialForm (positiveSpatial u) (positiveSpatial u) = 0 ↔ u = 0 := by
  rw [spatialForm_positive]
  simp only [ZornVec3.dot, Fin.sum_univ_three]
  constructor
  · intro h
    apply Prod.ext
    · change u.1 = 0
      apply sq_eq_zero_iff.mp
      nlinarith [sq_nonneg u.1, sq_nonneg (u.2 0), sq_nonneg (u.2 1),
        sq_nonneg (u.2 2)]
    · funext i
      change u.2 i = 0
      apply sq_eq_zero_iff.mp
      fin_cases i <;> simp <;>
        nlinarith [sq_nonneg u.1, sq_nonneg (u.2 0), sq_nonneg (u.2 1),
          sq_nonneg (u.2 2)]
  · rintro rfl
    simp

theorem positiveSpatial_nonneg (u : ℝ × ZornVec3 ℝ) :
    0 ≤ spatialForm (positiveSpatial u) (positiveSpatial u) := by
  rw [spatialForm_positive]
  simp only [ZornVec3.dot, Fin.sum_univ_three]
  nlinarith [sq_nonneg u.1, sq_nonneg (u.2 0), sq_nonneg (u.2 1), sq_nonneg (u.2 2)]

theorem positiveSpatial_pos (u : ℝ × ZornVec3 ℝ) (hu : u ≠ 0) :
    0 < spatialForm (positiveSpatial u) (positiveSpatial u) :=
  lt_of_le_of_ne (positiveSpatial_nonneg u)
    (Ne.symm (fun h => hu ((positiveSpatial_nondegenerate u).mp h)))

/-- The actual five-dimensional real subspace, without a new multiplication instance. -/
def positiveSlice : Submodule ℝ (ZornVectorMatrix ℝ) where
  carrier := {X | X.w = X.v}
  zero_mem' := rfl
  add_mem' := by
    intro X Y hX hY
    change (fun i => X.w i + Y.w i) = (fun i => X.v i + Y.v i)
    rw [hX, hY]
  smul_mem' := by
    intro c X hX
    change (fun i => c * X.w i) = (fun i => c * X.v i)
    rw [hX]

theorem jordanProduct_mem_positiveSlice {X Y : ZornVectorMatrix ℝ}
    (hX : X ∈ positiveSlice) (hY : Y ∈ positiveSlice) :
    jordanProduct X Y ∈ positiveSlice := by
  change X.w = X.v at hX
  change Y.w = Y.v at hY
  change (jordanProduct X Y).w = (jordanProduct X Y).v
  funext i
  fin_cases i <;>
    simp [jordanProduct, mul, add, smul, hX, hY, ZornVec3.cross] <;> ring

/-- The real positive slice has scalar coordinate `t` and four spatial coordinates. -/
def positiveCoordinates : positiveSlice ≃ₗ[ℝ] ℝ × (ℝ × ZornVec3 ℝ) where
  toFun X := ((X.val.a + X.val.b) / 2, (X.val.a - X.val.b) / 2, X.val.v)
  invFun x := ⟨⟨x.1 + x.2.1, x.2.2, x.2.2, x.1 - x.2.1⟩, rfl⟩
  left_inv X := by
    apply Subtype.ext
    have hX : X.val.w = X.val.v := X.property
    ext i <;> simp [hX]
    all_goals ring
  right_inv x := by
    ext i <;> simp <;> ring
  map_add' X Y := by
    ext i <;> simp [zvm_add_def, add] <;> ring
  map_smul' c X := by
    ext i <;> simp [zvm_smul_def, smul] <;> ring

theorem positiveSlice_finrank : Module.finrank ℝ positiveSlice = 5 := by
  rw [positiveCoordinates.finrank_eq]
  simp [Module.finrank_prod, ZornVec3]

theorem norm_positive_coordinates (t s : ℝ) (x : ZornVec3 ℝ) :
    norm (coordinates.symm (t, positiveSpatial (s, x))) =
      t ^ 2 - s ^ 2 - ZornVec3.dot x x := by
  rw [norm_coordinates, spatialForm_positive]
  ring

theorem jordanProduct_positive_coordinates
    (t s T S : ℝ) (x y : ZornVec3 ℝ) :
    jordanProduct (coordinates.symm (t, positiveSpatial (s, x)))
      (coordinates.symm (T, positiveSpatial (S, y))) =
    coordinates.symm (t * T + s * S + ZornVec3.dot x y,
      positiveSpatial (t * S + T * s, t • y + T • x)) := by
  apply coordinates.injective
  simp only [coordinates_jordanProduct, LinearEquiv.apply_symm_apply,
    spinProduct, spatialForm_positive]
  ext i <;> simp [positiveSpatial]
  ring

/-- The three-spatial-coordinate restriction is the real Lorentz norm formula. -/
theorem norm_tangent_coordinates (t : ℝ) (x : ZornVec3 ℝ) :
    norm (coordinates.symm (t, positiveSpatial (0, x))) =
      t ^ 2 - ZornVec3.dot x x := by
  rw [norm_positive_coordinates]
  ring

/-- Trace-one idempotents in the actual positive Zorn slice. -/
abbrev NormalizedIdempotent :=
  {X : ZornVectorMatrix ℝ // X.w = X.v ∧ trace X = 1 ∧ X * X = X}

/-- The affine idempotent formula on four real Euclidean coordinates. -/
def idempotentOfVector (u : EuclideanSpace ℝ (Fin 4)) : ZornVectorMatrix ℝ :=
  ⟨(1 + u 0) / 2, (fun i => u i.succ / 2),
    (fun i => u i.succ / 2), (1 - u 0) / 2⟩

theorem idempotentOfVector_eq_half (u : EuclideanSpace ℝ (Fin 4)) :
    idempotentOfVector u = (1 / 2 : ℝ) •
      (ZornVectorMatrix.one + zornTracelessFlowGen (u 0) (fun i => u i.succ) (fun i => u i.succ)) := by
  ext i <;> simp [idempotentOfVector, zornTracelessFlowGen, ZornVectorMatrix.one,
    zvm_add_def, zvm_smul_def, add, smul] <;> ring

theorem trace_idempotentOfVector (u : EuclideanSpace ℝ (Fin 4)) :
    trace (idempotentOfVector u) = 1 := by
  simp [trace, idempotentOfVector]
  ring

theorem idempotentOfVector_idempotent_iff (u : EuclideanSpace ℝ (Fin 4)) :
    idempotentOfVector u * idempotentOfVector u = idempotentOfVector u ↔
      u ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 := by
  rw [EuclideanSpace.sphere_zero_eq 1 (by norm_num)]
  change _ ↔ (∑ i : Fin 4, u i ^ 2) = 1 ^ 2
  simp only [Fin.sum_univ_four, one_pow]
  constructor
  · intro h
    have ha := congrArg ZornVectorMatrix.a h
    simp [idempotentOfVector, zvm_mul_def, mul, ZornVec3.dot,
      Fin.sum_univ_three] at ha
    nlinarith
  · intro h
    ext i
    all_goals try fin_cases i
    all_goals
      simp [idempotentOfVector, zvm_mul_def, mul, ZornVec3.dot,
        ZornVec3.cross, Fin.sum_univ_three]
    all_goals nlinarith

/-- The inverse affine coordinate map, defined before imposing the idempotent equation. -/
def idempotentVector (X : ZornVectorMatrix ℝ) : EuclideanSpace ℝ (Fin 4) :=
  WithLp.toLp 2 (Fin.cons (X.a - X.b) (fun i : Fin 3 => 2 * X.v i))

theorem idempotentVector_idempotentOfVector (u : EuclideanSpace ℝ (Fin 4)) :
    idempotentVector (idempotentOfVector u) = u := by
  ext i
  cases i using Fin.cases with
  | zero => simp [idempotentVector, idempotentOfVector]; ring
  | succ j => simp [idempotentVector, idempotentOfVector]; ring

theorem idempotentOfVector_idempotentVector (X : ZornVectorMatrix ℝ)
    (hw : X.w = X.v) (ht : trace X = 1) :
    idempotentOfVector (idempotentVector X) = X := by
  change X.a + X.b = 1 at ht
  ext i <;> simp [idempotentOfVector, idempotentVector, hw] <;> linarith

theorem idempotentVector_mem_sphere (X : NormalizedIdempotent) :
    idempotentVector X.val ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 := by
  rw [← idempotentOfVector_idempotent_iff,
    idempotentOfVector_idempotentVector X.val X.property.1 X.property.2.1]
  exact X.property.2.2

/-- Explicit bijection with the native Euclidean unit three-sphere. -/
def sphereIdempotentEquiv :
    Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 ≃ NormalizedIdempotent where
  toFun u := ⟨idempotentOfVector u.val, rfl, trace_idempotentOfVector u.val,
    (idempotentOfVector_idempotent_iff u.val).mpr u.property⟩
  invFun X := ⟨idempotentVector X.val, idempotentVector_mem_sphere X⟩
  left_inv u := Subtype.ext (idempotentVector_idempotentOfVector u.val)
  right_inv X := Subtype.ext
    (idempotentOfVector_idempotentVector X.val X.property.1 X.property.2.1)

theorem idempotentOfVector_north_pole :
    idempotentOfVector (WithLp.toLp 2 ![1, 0, 0, 0]) =
      (E11 : ZornVectorMatrix ℝ) := by
  ext i
  all_goals try fin_cases i
  all_goals norm_num [idempotentOfVector, E11]

theorem idempotentOfVector_antipodal (u : EuclideanSpace ℝ (Fin 4)) :
    idempotentOfVector (-u) = (ZornVectorMatrix.one : ZornVectorMatrix ℝ) - idempotentOfVector u := by
  ext i <;> simp [idempotentOfVector, _root_.sub_eq_add_neg, zvm_add_def,
    zvm_neg_def, ZornVectorMatrix.one, add, neg] <;> ring

end InfoGeometry.Canonical.ZornSpinFactor

end
