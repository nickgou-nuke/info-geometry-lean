/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import InfoGeometry.Lie.CompactZornLieAndGeometry
import InfoGeometry.Lie.CompactZornPluckerCohomology
import InfoGeometry.Lie.SplitOctonionAxialKleinBridge
import InfoGeometry.Projective.ExteriorKleinOperatorAction
import Mathlib.LinearAlgebra.Trace
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.Dimension.Free

/-!
# Ambient Left-Action Defect, Weighted Trace Criterion & Off-Diagonal Zorn–Klein Adapter

1. **Ambient left-multiplication defect & weighted adjoint trace**:
   - `leftMulOp X (Z) := X * Z` in `Module.End ℝ (ZornVectorMatrix ℝ)` and
     `leftBracketDefect X Y := [L_X, L_Y] - L_{[X, Y]}`.
   - Proves `leftBracketDefect_apply : leftBracketDefect X Y Z = (-2 : ℝ) • associator X Y Z`.
   - Proves `leftBracketDefect_eq_adjoint_trace`:
     `leftBracketDefect (T x) (T y) (T z) = (trace(ad x * [ad y, ad z]) / 4) • K0`
     with `trace_ad_commutator_basis = 16` and `left_pole_reflection`.
   - Proves the general finite-dimensional equivalence
     `weighted_trace_zero_iff : (∀ B, trace (S * [A, B]) = 0) ↔ Commute S A`.
2. **Off-diagonal Zorn ↔ Exterior square (`⋀² ℝ⁴`), Hodge stars & pole reflection**:
   - Reuses `SplitOctonionAxialKleinBridge.wittKleinLinearEquiv` and
     `ExteriorPowerPluckerBridge.exteriorBivectorLinearEquiv` to construct
     `offDiagonalAdapter : (ZornVec3 ℝ × ZornVec3 ℝ) ≃ₗ[ℝ] Bivector4` and
     `offDiagonalExteriorEquiv : (ZornVec3 ℝ × ZornVec3 ℝ) ≃ₗ[ℝ] ⋀[ℝ]^2 Vec4`.
   - Proves `kleinForm_offDiagonalAdapter : kleinForm (offDiagonalAdapter u v) = N(0, u, v, 0)`,
     Hodge-duality `hodgeBivector4 (I x) = I x`, `hodgeBivector4 (T y) = -(T y)`, and the signed
     pole-reflection identity `poleReflection_eq_neg_bivectorAction`.
-/

noncomputable section

namespace InfoGeometry.Lie.CompactZornUnified

open scoped BigOperators
open InfoGeometry.Algebra
open InfoGeometry.Canonical.FierzKleinFoundation
open InfoGeometry.Lie.SplitOctonionAxialKleinBridge
open InfoGeometry.Projective.ExteriorPowerPluckerBridge
open InfoGeometry.Projective.ExteriorKleinOperatorAction

/-! ## 1. Ambient Left-Multiplication Defect & Weighted Trace Criterion -/

/-- `[kernel_verified]`: Left multiplication endomorphism `L_X(Z) := X * Z` on
`ZornVectorMatrix ℝ`. -/
def leftMulOp (X : ZornVectorMatrix ℝ) : Module.End ℝ (ZornVectorMatrix ℝ) where
  toFun Z := ZornVectorMatrix.mul X Z
  map_add' Y Z := by
    refine ZornVectorMatrix.ext ?_ ?_ ?_ ?_
    · simp [ZornVectorMatrix.mul, ZornVec3.dot, Fin.sum_univ_three]; ring
    · funext i; fin_cases i <;> simp [ZornVectorMatrix.mul, ZornVec3.cross] <;> ring
    · funext i; fin_cases i <;> simp [ZornVectorMatrix.mul, ZornVec3.cross] <;> ring
    · simp [ZornVectorMatrix.mul, ZornVec3.dot, Fin.sum_univ_three]; ring
  map_smul' r Z := by
    refine ZornVectorMatrix.ext ?_ ?_ ?_ ?_
    · simp [ZornVectorMatrix.mul, ZornVec3.dot, Fin.sum_univ_three]; ring
    · funext i; fin_cases i <;> simp [ZornVectorMatrix.mul, ZornVec3.cross] <;> ring
    · funext i; fin_cases i <;> simp [ZornVectorMatrix.mul, ZornVec3.cross] <;> ring
    · simp [ZornVectorMatrix.mul, ZornVec3.dot, Fin.sum_univ_three]; ring

/-- `[kernel_verified]`: Failure of `X ↦ L_X` to preserve the Zorn commutator:
`R(X, Y) := L_X L_Y - L_Y L_X - L_{[X, Y]}`. -/
def leftBracketDefect (X Y : ZornVectorMatrix ℝ) : Module.End ℝ (ZornVectorMatrix ℝ) :=
  leftMulOp X * leftMulOp Y - leftMulOp Y * leftMulOp X -
    leftMulOp (ZornVectorMatrix.commutator X Y)

lemma associator_alternating_first_two (X Y Z : ZornVectorMatrix ℝ) :
    ZornVectorMatrix.associator X Y Z + ZornVectorMatrix.associator Y X Z = 0 := by
  have h := ZornVectorMatrix.associator_left_alternative (X + Y) Z
  have hX := ZornVectorMatrix.associator_left_alternative X Z
  have hY := ZornVectorMatrix.associator_left_alternative Y Z
  have hadd :
      ZornVectorMatrix.associator (X + Y) (X + Y) Z =
        ZornVectorMatrix.associator X X Z + ZornVectorMatrix.associator X Y Z +
          ZornVectorMatrix.associator Y X Z + ZornVectorMatrix.associator Y Y Z := by
    change ZornVectorMatrix.sub
      (ZornVectorMatrix.mul (ZornVectorMatrix.mul (ZornVectorMatrix.add X Y)
        (ZornVectorMatrix.add X Y)) Z)
      (ZornVectorMatrix.mul (ZornVectorMatrix.add X Y)
        (ZornVectorMatrix.mul (ZornVectorMatrix.add X Y) Z)) = _
    simp only [ZornVectorMatrix.add_mul, ZornVectorMatrix.mul_add]
    change (((X.mul X).mul Z + (Y.mul X).mul Z) + ((X.mul Y).mul Z + (Y.mul Y).mul Z)) -
        ((X.mul (X.mul Z) + Y.mul (X.mul Z)) + (X.mul (Y.mul Z) + Y.mul (Y.mul Z))) =
      ((X.mul X).mul Z - X.mul (X.mul Z)) + ((X.mul Y).mul Z - X.mul (Y.mul Z)) +
        ((Y.mul X).mul Z - Y.mul (X.mul Z)) + ((Y.mul Y).mul Z - Y.mul (Y.mul Z))
    abel
  rw [hadd, hX, hY] at h
  change (0 : ZornVectorMatrix ℝ) + ZornVectorMatrix.associator X Y Z +
      ZornVectorMatrix.associator Y X Z + 0 = 0 at h
  simpa using h

theorem leftBracketDefect_apply (X Y Z : ZornVectorMatrix ℝ) :
    leftBracketDefect X Y Z = (-2 : ℝ) • ZornVectorMatrix.associator X Y Z := by
  have hsub :
      ZornVectorMatrix.mul (ZornVectorMatrix.commutator X Y) Z =
        ZornVectorMatrix.mul (ZornVectorMatrix.mul X Y) Z -
          ZornVectorMatrix.mul (ZornVectorMatrix.mul Y X) Z := by
    exact ZornVectorMatrix.sub_mul (ZornVectorMatrix.mul X Y) (ZornVectorMatrix.mul Y X) Z
  have halt := associator_alternating_first_two X Y Z
  have hYX : ZornVectorMatrix.associator Y X Z = -ZornVectorMatrix.associator X Y Z :=
    eq_neg_of_add_eq_zero_right halt
  change ZornVectorMatrix.mul X (ZornVectorMatrix.mul Y Z) -
      ZornVectorMatrix.mul Y (ZornVectorMatrix.mul X Z) -
      ZornVectorMatrix.mul (ZornVectorMatrix.commutator X Y) Z =
    (-2 : ℝ) • ZornVectorMatrix.associator X Y Z
  rw [hsub]
  have h1 :
      ZornVectorMatrix.mul X (ZornVectorMatrix.mul Y Z) -
        ZornVectorMatrix.mul Y (ZornVectorMatrix.mul X Z) -
        (ZornVectorMatrix.mul (ZornVectorMatrix.mul X Y) Z -
          ZornVectorMatrix.mul (ZornVectorMatrix.mul Y X) Z) =
      -(ZornVectorMatrix.associator X Y Z) + ZornVectorMatrix.associator Y X Z := by
    change ZornVectorMatrix.mul X (ZornVectorMatrix.mul Y Z) -
        ZornVectorMatrix.mul Y (ZornVectorMatrix.mul X Z) -
        (ZornVectorMatrix.mul (ZornVectorMatrix.mul X Y) Z -
          ZornVectorMatrix.mul (ZornVectorMatrix.mul Y X) Z) =
      -(ZornVectorMatrix.mul (ZornVectorMatrix.mul X Y) Z -
          ZornVectorMatrix.mul X (ZornVectorMatrix.mul Y Z)) +
        (ZornVectorMatrix.mul (ZornVectorMatrix.mul Y X) Z -
          ZornVectorMatrix.mul Y (ZornVectorMatrix.mul X Z))
    abel
  rw [h1, hYX]
  rw [← neg_add, ← two_smul ℝ, neg_smul]

theorem trace_ad_commutator (x y z : Compact) :
    LinearMap.trace ℝ Compact
      (LieAlgebra.ad ℝ Compact x *
        (LieAlgebra.ad ℝ Compact y * LieAlgebra.ad ℝ Compact z -
         LieAlgebra.ad ℝ Compact z * LieAlgebra.ad ℝ Compact y)) =
      -4 * cartan x y z := by
  have hcomm :
      LieAlgebra.ad ℝ Compact y * LieAlgebra.ad ℝ Compact z -
        LieAlgebra.ad ℝ Compact z * LieAlgebra.ad ℝ Compact y =
      LieAlgebra.ad ℝ Compact ⁅y, z⁆ := by
    refine LinearMap.ext fun w => ?_
    change ⁅y, ⁅z, w⁆⁆ - ⁅z, ⁅y, w⁆⁆ = ⁅⁅y, z⁆, w⁆
    exact sub_eq_iff_eq_add.mpr (leibniz_lie y z w)
  rw [hcomm, trace_ad_mul_ad]
  simp only [cartan]
  ring

theorem trace_ad_commutator_basis :
    LinearMap.trace ℝ Compact
      (LieAlgebra.ad ℝ Compact (e 0) *
        (LieAlgebra.ad ℝ Compact (e 1) *
           LieAlgebra.ad ℝ Compact (e 2) -
         LieAlgebra.ad ℝ Compact (e 2) *
           LieAlgebra.ad ℝ Compact (e 1))) = 16 := by
  rw [trace_ad_commutator, cartan_ordered_basis]
  norm_num

theorem leftBracketDefect_eq_adjoint_trace (x y z : Compact) :
    leftBracketDefect (tangentZorn x) (tangentZorn y) (tangentZorn z) =
      (LinearMap.trace ℝ Compact
        (LieAlgebra.ad ℝ Compact x *
          (LieAlgebra.ad ℝ Compact y * LieAlgebra.ad ℝ Compact z -
           LieAlgebra.ad ℝ Compact z * LieAlgebra.ad ℝ Compact y)) / 4) • K0 := by
  rw [leftBracketDefect_apply, tangentZorn_associator_chiral, trace_ad_commutator]
  ext i <;> simp <;> ring

theorem left_pole_reflection (X : ZornVectorMatrix ℝ) :
    leftMulOp K0 X = ⟨X.a, X.v, -X.w, -X.b⟩ := by
  refine ZornVectorMatrix.ext ?_ ?_ ?_ ?_
  · simp [leftMulOp, K0, ZornVectorMatrix.diagonal, ZornVectorMatrix.mul, ZornVec3.dot]
  · funext i; fin_cases i <;>
      simp [leftMulOp, K0, ZornVectorMatrix.diagonal, ZornVectorMatrix.mul, ZornVec3.cross]
  · funext i; fin_cases i <;>
      simp [leftMulOp, K0, ZornVectorMatrix.diagonal, ZornVectorMatrix.mul, ZornVec3.cross]
  · simp [leftMulOp, K0, ZornVectorMatrix.diagonal, ZornVectorMatrix.mul, ZornVec3.dot]

/-- `[kernel_verified]`: General finite-dimensional weighted trace criterion:
`(∀ B, trace (S * [A, B]) = 0) ↔ Commute S A`. -/
theorem weighted_trace_zero_iff
    {V : Type*} [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V]
    (S A : Module.End ℝ V) :
    (∀ B : Module.End ℝ V, LinearMap.trace ℝ V (S * (A * B - B * A)) = 0) ↔ Commute S A := by
  have htrace_eq : ∀ B : Module.End ℝ V,
      LinearMap.trace ℝ V (S * (A * B - B * A)) =
        LinearMap.trace ℝ V ((S * A - A * S) * B) := by
    intro B
    rw [mul_sub, map_sub, ← mul_assoc, ← mul_assoc, sub_mul, map_sub,
      LinearMap.trace_mul_comm ℝ (S * B) A, ← mul_assoc,
      LinearMap.trace_mul_comm ℝ (A * S) B]
  constructor
  · intro h
    rw [commute_iff_eq]
    by_contra hne
    have hdiff : S * A - A * S ≠ 0 := sub_ne_zero.mpr hne
    have ⟨u, hu⟩ : ∃ u : V, (S * A - A * S) u ≠ 0 := by
      by_contra hall
      push Not at hall
      apply hdiff
      ext v
      exact hall v
    obtain ⟨f, hf⟩ := Module.Projective.exists_dual_ne_zero ℝ hu
    have hB := h (f.smulRight u)
    rw [htrace_eq] at hB
    have hcomp : (S * A - A * S) * (f.smulRight u) = f.smulRight ((S * A - A * S) u) := by
      ext v
      simp [LinearMap.smulRight_apply, map_smul]
    rw [hcomp, LinearMap.trace_smulRight] at hB
    exact hf hB
  · intro hcomm B
    rw [htrace_eq B, hcomm.eq, sub_self, zero_mul, map_zero]

/-! ## 2. Off-Diagonal Zorn ↔ Exterior Square, Hodge Signs & Pole Reflection -/

lemma Bivector4.ext' {P Q : Bivector4}
    (h01 : P.p01 = Q.p01) (h02 : P.p02 = Q.p02) (h03 : P.p03 = Q.p03)
    (h12 : P.p12 = Q.p12) (h13 : P.p13 = Q.p13) (h23 : P.p23 = Q.p23) : P = Q := by
  cases P; cases Q
  simp only at h01 h02 h03 h12 h13 h23
  subst h01 h02 h03 h12 h13 h23
  rfl

@[simp] lemma bivector4_add_p01 (p q : Bivector4) : (p + q).p01 = p.p01 + q.p01 :=
  congrFun (bivector4CoordinateLinearEquiv.map_add p q) 0
@[simp] lemma bivector4_add_p02 (p q : Bivector4) : (p + q).p02 = p.p02 + q.p02 :=
  congrFun (bivector4CoordinateLinearEquiv.map_add p q) 1
@[simp] lemma bivector4_add_p03 (p q : Bivector4) : (p + q).p03 = p.p03 + q.p03 :=
  congrFun (bivector4CoordinateLinearEquiv.map_add p q) 2
@[simp] lemma bivector4_add_p12 (p q : Bivector4) : (p + q).p12 = p.p12 + q.p12 :=
  congrFun (bivector4CoordinateLinearEquiv.map_add p q) 3
@[simp] lemma bivector4_add_p13 (p q : Bivector4) : (p + q).p13 = p.p13 + q.p13 :=
  congrFun (bivector4CoordinateLinearEquiv.map_add p q) 4
@[simp] lemma bivector4_add_p23 (p q : Bivector4) : (p + q).p23 = p.p23 + q.p23 :=
  congrFun (bivector4CoordinateLinearEquiv.map_add p q) 5

@[simp] lemma bivector4_smul_p01 (r : ℝ) (p : Bivector4) : (r • p).p01 = r * p.p01 :=
  congrFun (bivector4CoordinateLinearEquiv.map_smul r p) 0
@[simp] lemma bivector4_smul_p02 (r : ℝ) (p : Bivector4) : (r • p).p02 = r * p.p02 :=
  congrFun (bivector4CoordinateLinearEquiv.map_smul r p) 1
@[simp] lemma bivector4_smul_p03 (r : ℝ) (p : Bivector4) : (r • p).p03 = r * p.p03 :=
  congrFun (bivector4CoordinateLinearEquiv.map_smul r p) 2
@[simp] lemma bivector4_smul_p12 (r : ℝ) (p : Bivector4) : (r • p).p12 = r * p.p12 :=
  congrFun (bivector4CoordinateLinearEquiv.map_smul r p) 3
@[simp] lemma bivector4_smul_p13 (r : ℝ) (p : Bivector4) : (r • p).p13 = r * p.p13 :=
  congrFun (bivector4CoordinateLinearEquiv.map_smul r p) 4
@[simp] lemma bivector4_smul_p23 (r : ℝ) (p : Bivector4) : (r • p).p23 = r * p.p23 :=
  congrFun (bivector4CoordinateLinearEquiv.map_smul r p) 5

@[simp] lemma bivector4_neg_p01 (p : Bivector4) : (-p).p01 = -p.p01 :=
  congrFun (bivector4CoordinateLinearEquiv.map_neg p) 0
@[simp] lemma bivector4_neg_p02 (p : Bivector4) : (-p).p02 = -p.p02 :=
  congrFun (bivector4CoordinateLinearEquiv.map_neg p) 1
@[simp] lemma bivector4_neg_p03 (p : Bivector4) : (-p).p03 = -p.p03 :=
  congrFun (bivector4CoordinateLinearEquiv.map_neg p) 2
@[simp] lemma bivector4_neg_p12 (p : Bivector4) : (-p).p12 = -p.p12 :=
  congrFun (bivector4CoordinateLinearEquiv.map_neg p) 3
@[simp] lemma bivector4_neg_p13 (p : Bivector4) : (-p).p13 = -p.p13 :=
  congrFun (bivector4CoordinateLinearEquiv.map_neg p) 4
@[simp] lemma bivector4_neg_p23 (p : Bivector4) : (-p).p23 = -p.p23 :=
  congrFun (bivector4CoordinateLinearEquiv.map_neg p) 5

/-- `[kernel_verified]`: Off-diagonal Zorn ↔ Klein bivector coordinate adapter reusing
`SplitOctonionAxialKleinBridge.wittKleinLinearEquiv`. -/
def offDiagonalAdapter : (ZornVec3 ℝ × ZornVec3 ℝ) ≃ₗ[ℝ] Bivector4 :=
  wittKleinLinearEquiv

@[simp]
lemma offDiagonalAdapter_apply (u v : ZornVec3 ℝ) :
    offDiagonalAdapter (u, v) = ⟨u 0, u 1, u 2, -v 2, v 1, -v 0⟩ := by
  have h : wittKleinLinearEquiv (u, v) = wittKleinEquiv (u, v) :=
    congrArg (fun e : (ZornVec3 ℝ × ZornVec3 ℝ) ≃ Bivector4 => e (u, v))
      wittKleinLinearEquiv_toEquiv
  simpa [offDiagonalAdapter, wittKleinEquiv] using h

/-- `[kernel_verified]`: Off-diagonal Zorn ↔ native exterior square `⋀[ℝ]^2 Vec4`. -/
def offDiagonalExteriorEquiv : (ZornVec3 ℝ × ZornVec3 ℝ) ≃ₗ[ℝ] (⋀[ℝ]^2 Vec4) :=
  offDiagonalAdapter.trans exteriorBivectorLinearEquiv.symm

theorem kleinForm_offDiagonalAdapter (u v : ZornVec3 ℝ) :
    kleinForm (offDiagonalAdapter (u, v)) =
      ZornVectorMatrix.norm (ZornVectorMatrix.offDiagonal u v) := by
  rw [offDiagonalAdapter_apply]
  simp [kleinForm, ZornVectorMatrix.norm, ZornVectorMatrix.offDiagonal, ZornVec3.dot,
    Fin.sum_univ_three]
  ring

theorem norm_splitOffDiagonal (x y : Compact) :
    ZornVectorMatrix.norm (imaginaryZorn x + tangentZorn y) = g0 x x - g0 y y := by
  have h := norm_splitCoordinates 0 0 x y
  rw [zero_smul, add_zero] at h
  simpa [imaginaryZorn] using h

/-- `[kernel_verified]`: Six-coordinate Euclidean Hodge star operator on `Bivector4`. -/
def hodgeBivector4 : Bivector4 →ₗ[ℝ] Bivector4 where
  toFun p := ⟨p.p23, -p.p13, p.p12, p.p03, -p.p02, p.p01⟩
  map_add' p q := by
    refine Bivector4.ext' ?_ ?_ ?_ ?_ ?_ ?_ <;> simp <;> ring
  map_smul' r p := by
    refine Bivector4.ext' ?_ ?_ ?_ ?_ ?_ ?_ <;> simp

theorem hodge_offDiagonalPlucker (u v : ZornVec3 ℝ) :
    hodgeBivector4 (offDiagonalAdapter (u, v)) = offDiagonalAdapter (-v, -u) := by
  rw [offDiagonalAdapter_apply, offDiagonalAdapter_apply]
  simp [hodgeBivector4]

theorem hodge_imaginaryZorn (x : Compact) :
    hodgeBivector4 (offDiagonalAdapter (x, -x)) = offDiagonalAdapter (x, -x) := by
  change hodgeBivector4 (offDiagonalAdapter (compactEquivVec3 x, -compactEquivVec3 x)) =
    offDiagonalAdapter (compactEquivVec3 x, -compactEquivVec3 x)
  rw [hodge_offDiagonalPlucker, neg_neg]

theorem hodge_tangentZorn (y : Compact) :
    hodgeBivector4 (offDiagonalAdapter (y, y)) = -(offDiagonalAdapter (y, y)) := by
  change hodgeBivector4 (offDiagonalAdapter (compactEquivVec3 y, compactEquivVec3 y)) =
    -(offDiagonalAdapter (compactEquivVec3 y, compactEquivVec3 y))
  rw [hodge_offDiagonalPlucker, offDiagonalAdapter_apply, offDiagonalAdapter_apply]
  refine Bivector4.ext' ?_ ?_ ?_ ?_ ?_ ?_ <;> simp

/-- `[kernel_verified]`: Axial reflection `diag(-1, 1, 1, 1)` on `Vec4`. -/
def spatialTimeReflectionVec4 : Module.End ℝ Vec4 where
  toFun v := fun i => match i with | .t => -(v .t) | .x => v .x | .y => v .y | .z => v .z
  map_add' u v := by funext i; cases i <;> simp [add_comm]
  map_smul' r v := by funext i; cases i <;> simp

theorem poleReflection_eq_neg_bivectorAction (u v : ZornVec3 ℝ) :
    offDiagonalAdapter (u, -v) =
      -(bivectorAction spatialTimeReflectionVec4 (offDiagonalAdapter (u, v))) := by
  have hcomp :
      ∀ P : Bivector4,
        bivectorAction spatialTimeReflectionVec4 P =
          ⟨-P.p01, -P.p02, -P.p03, P.p12, P.p13, P.p23⟩ := by
    intro P
    have hP : P =
        P.p01 • wedgeVec4 (Pi.basisFun ℝ I4 .t) (Pi.basisFun ℝ I4 .x) +
        P.p02 • wedgeVec4 (Pi.basisFun ℝ I4 .t) (Pi.basisFun ℝ I4 .y) +
        P.p03 • wedgeVec4 (Pi.basisFun ℝ I4 .t) (Pi.basisFun ℝ I4 .z) +
        P.p12 • wedgeVec4 (Pi.basisFun ℝ I4 .x) (Pi.basisFun ℝ I4 .y) +
        P.p13 • wedgeVec4 (Pi.basisFun ℝ I4 .x) (Pi.basisFun ℝ I4 .z) +
        P.p23 • wedgeVec4 (Pi.basisFun ℝ I4 .y) (Pi.basisFun ℝ I4 .z) := by
      refine Bivector4.ext' ?_ ?_ ?_ ?_ ?_ ?_ <;> simp [wedgeVec4]
    rw [hP]
    simp only [map_add, map_smul, bivectorAction_wedge]
    have hst : spatialTimeReflectionVec4 (Pi.basisFun ℝ I4 .t) =
        -(Pi.basisFun ℝ I4 .t) := by
      funext i; cases i <;> simp [spatialTimeReflectionVec4]
    have hsx : spatialTimeReflectionVec4 (Pi.basisFun ℝ I4 .x) =
        Pi.basisFun ℝ I4 .x := by
      funext i; cases i <;> simp [spatialTimeReflectionVec4]
    have hsy : spatialTimeReflectionVec4 (Pi.basisFun ℝ I4 .y) =
        Pi.basisFun ℝ I4 .y := by
      funext i; cases i <;> simp [spatialTimeReflectionVec4]
    have hsz : spatialTimeReflectionVec4 (Pi.basisFun ℝ I4 .z) =
        Pi.basisFun ℝ I4 .z := by
      funext i; cases i <;> simp [spatialTimeReflectionVec4]
    rw [hst, hsx, hsy, hsz]
    refine Bivector4.ext' ?_ ?_ ?_ ?_ ?_ ?_ <;> simp [wedgeVec4]
  rw [hcomp, offDiagonalAdapter_apply, offDiagonalAdapter_apply]
  refine Bivector4.ext' ?_ ?_ ?_ ?_ ?_ ?_ <;> simp

theorem norm_eq_zero_iff_exterior_decomposable (u v : ZornVec3 ℝ) :
    ZornVectorMatrix.norm (ZornVectorMatrix.offDiagonal u v) = 0 ↔
      ∃ a b : Vec4, offDiagonalExteriorEquiv (u, v) = exteriorPower.ιMulti ℝ 2 ![a, b] := by
  rw [← kleinForm_offDiagonalAdapter u v]
  have heq :
      kleinForm (offDiagonalAdapter (u, v)) =
        exteriorKleinForm (offDiagonalExteriorEquiv (u, v)) := by
    simp [exteriorKleinForm, offDiagonalExteriorEquiv]
  rw [heq]
  exact exteriorKleinForm_eq_zero_iff_decomposable (offDiagonalExteriorEquiv (u, v))

theorem splitOffDiagonal_decomposable_iff (x y : Compact) :
    (∃ a b : Vec4,
        offDiagonalExteriorEquiv (compactEquivVec3 x + compactEquivVec3 y,
          -compactEquivVec3 x + compactEquivVec3 y) =
          exteriorPower.ιMulti ℝ 2 ![a, b]) ↔ g0 x x = g0 y y := by
  rw [← norm_eq_zero_iff_exterior_decomposable]
  have hnorm :
      ZornVectorMatrix.norm
          (ZornVectorMatrix.offDiagonal
            (compactEquivVec3 x + compactEquivVec3 y)
            (-compactEquivVec3 x + compactEquivVec3 y)) =
        g0 x x - g0 y y := by
    have h := norm_splitOffDiagonal x y
    convert h using 2
    refine ZornVectorMatrix.ext ?_ ?_ ?_ ?_
    · simp [imaginaryZorn, tangentZorn, quatSlice, ZornVectorMatrix.offDiagonal]
    · funext i; rfl
    · funext i; rfl
    · simp [imaginaryZorn, tangentZorn, quatSlice, ZornVectorMatrix.offDiagonal]
  rw [hnorm, sub_eq_zero]

theorem imaginaryZorn_not_decomposable_of_ne_zero (x : Compact) (hx : x ≠ 0) :
    ¬ ∃ a b : Vec4,
      offDiagonalExteriorEquiv (compactEquivVec3 x, -compactEquivVec3 x) =
        exteriorPower.ιMulti ℝ 2 ![a, b] := by
  have h := splitOffDiagonal_decomposable_iff x 0
  have h0 : g0 (0 : Compact) 0 = 0 := by simp [g0_apply]
  rw [h0] at h
  have hadd : compactEquivVec3 x + compactEquivVec3 (0 : Compact) = compactEquivVec3 x := by
    ext i; simp [compactEquivVec3]
  have hneg : -compactEquivVec3 x + compactEquivVec3 (0 : Compact) = -compactEquivVec3 x := by
    ext i; simp [compactEquivVec3]
  rw [hadd, hneg] at h
  rw [h]
  intro hg
  apply hx
  ext i
  rw [g0_apply] at hg
  have hx0 : x 0 = 0 := by nlinarith [sq_nonneg (x 0), sq_nonneg (x 1), sq_nonneg (x 2)]
  have hx1 : x 1 = 0 := by nlinarith [sq_nonneg (x 0), sq_nonneg (x 1), sq_nonneg (x 2)]
  have hx2 : x 2 = 0 := by nlinarith [sq_nonneg (x 0), sq_nonneg (x 1), sq_nonneg (x 2)]
  fin_cases i <;> simp [hx0, hx1, hx2]

theorem tangentZorn_not_decomposable_of_ne_zero (y : Compact) (hy : y ≠ 0) :
    ¬ ∃ a b : Vec4,
      offDiagonalExteriorEquiv (compactEquivVec3 y, compactEquivVec3 y) =
        exteriorPower.ιMulti ℝ 2 ![a, b] := by
  have h := splitOffDiagonal_decomposable_iff 0 y
  have h0 : g0 (0 : Compact) 0 = 0 := by simp [g0_apply]
  rw [h0] at h
  have hadd : compactEquivVec3 (0 : Compact) + compactEquivVec3 y = compactEquivVec3 y := by
    ext i; simp [compactEquivVec3]
  have hneg : -compactEquivVec3 (0 : Compact) + compactEquivVec3 y = compactEquivVec3 y := by
    ext i; simp [compactEquivVec3]
  rw [hadd, hneg] at h
  rw [h]
  intro hg
  apply hy
  ext i
  rw [g0_apply] at hg
  have hy0 : y 0 = 0 := by nlinarith [sq_nonneg (y 0), sq_nonneg (y 1), sq_nonneg (y 2)]
  have hy1 : y 1 = 0 := by nlinarith [sq_nonneg (y 0), sq_nonneg (y 1), sq_nonneg (y 2)]
  have hy2 : y 2 = 0 := by nlinarith [sq_nonneg (y 0), sq_nonneg (y 1), sq_nonneg (y 2)]
  fin_cases i <;> simp [hy0, hy1, hy2]

end InfoGeometry.Lie.CompactZornUnified
