/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/

import InfoGeometry.Lie.CompactZornGeometry
import InfoGeometry.Algebra.ZornDerivationBridge
import InfoGeometry.OperatorAlgebra.PeirceSpine.Basic
import Mathlib.LinearAlgebra.Dual.Lemmas

/-!
# The Cartan coefficient from the left-action defect and weighted adjoint trace

The Peirce projector acts in the associative endomorphism ring. Its reflection
is left multiplication by the Zorn chirality element. The two scalar readouts
below use one ordered basis and the same compact Lie bracket throughout.
-/

noncomputable section

namespace InfoGeometry.Lie.CompactZorn

open InfoGeometry.Algebra
open InfoGeometry.OperatorAlgebra.PeirceSpine
open ZornVectorMatrix (diagonal E11)

/-- Positive quaternion and negative transverse coordinates, in that order. -/
def splitCoordinates : ((ℝ × Compact) × (ℝ × Compact)) ≃ₗ[ℝ] ZornVectorMatrix ℝ where
  toFun p := ⟨p.1.1 + p.2.1, p.1.2 + p.2.2, -p.1.2 + p.2.2, p.1.1 - p.2.1⟩
  invFun X := (((X.a + X.b) / 2, fun i => (X.v i - X.w i) / 2),
    ((X.a - X.b) / 2, fun i => (X.v i + X.w i) / 2))
  left_inv p := by
    apply Prod.ext <;> apply Prod.ext
    · dsimp; ring
    · funext i
      change (p.1.2 i + p.2.2 i - (-p.1.2 i + p.2.2 i)) / 2 = p.1.2 i
      ring
    · dsimp; ring
    · funext i
      change (p.1.2 i + p.2.2 i + (-p.1.2 i + p.2.2 i)) / 2 = p.2.2 i
      ring
  right_inv X := by
    apply ZornVectorMatrix.ext
    · dsimp; ring
    · funext i
      change (X.v i - X.w i) / 2 + (X.v i + X.w i) / 2 = X.v i
      ring
    · funext i
      change -((X.v i - X.w i) / 2) + (X.v i + X.w i) / 2 = X.w i
      ring
    · dsimp; ring
  map_add' p q := by
    apply ZornVectorMatrix.ext
    · simp [ZornVectorMatrix.add]; ring
    · funext i; simp [ZornVectorMatrix.add]; ring
    · funext i; simp [ZornVectorMatrix.add]; ring
    · simp [ZornVectorMatrix.add]; ring
  map_smul' r p := by
    apply ZornVectorMatrix.ext
    · simp [ZornVectorMatrix.smul]; ring
    · funext i; simp [ZornVectorMatrix.smul]; ring
    · funext i; simp [ZornVectorMatrix.smul]; ring
    · simp [ZornVectorMatrix.smul]; ring

theorem norm_splitCoordinates (a b : ℝ) (x y : Compact) :
    ZornVectorMatrix.norm (splitCoordinates ((a, x), (b, y))) =
      a ^ 2 + metric x x - (b ^ 2 + metric y y) := by
  simp [splitCoordinates, ZornVectorMatrix.norm, ZornVec3.dot, Fin.sum_univ_three]
  ring

/-- The element reflection is twice the first pole minus the Zorn unit. -/
theorem axis_eq_two_pole_sub_one :
    diagonal (1 : ℝ) (-1) = (2 : ℝ) • E11 - ZornVectorMatrix.one := by
  change diagonal (1 : ℝ) (-1) = ZornVectorMatrix.sub
    (ZornVectorMatrix.smul 2 E11) ZornVectorMatrix.one
  ext i <;> norm_num [diagonal, E11, ZornVectorMatrix.one, ZornVectorMatrix.sub,
    ZornVectorMatrix.add, ZornVectorMatrix.neg, ZornVectorMatrix.smul]

theorem left_pole_idempotent :
    IsIdempotentElem (L_map (R := ℝ) (E11 : ZornVectorMatrix ℝ)) := by
  apply LinearMap.ext
  intro X
  change E11 * (E11 * X) = E11 * X
  rw [← zorn_left_alternative]
  exact congrArg (fun Y : ZornVectorMatrix ℝ => Y * X) ZornVectorMatrix.E11_mul_E11

theorem left_pole_reflection :
    invS (L_map (R := ℝ) (E11 : ZornVectorMatrix ℝ)) =
      L_map (R := ℝ) (diagonal (1 : ℝ) (-1)) := by
  rw [axis_eq_two_pole_sub_one]
  apply LinearMap.ext
  intro X
  change E11 * X - (X - E11 * X) = ((2 : ℝ) • E11 - ZornVectorMatrix.one) * X
  rw [sub_mul, smul_mul_assoc, two_smul]
  have h : ZornVectorMatrix.one * X = X := ZornVectorMatrix.one_mul X
  rw [h]
  abel

/-- The exact normalization on the three-plane in the negative summand. -/
theorem tangent_associator_eq_half_cartan (x y z : Compact) :
    ZornVectorMatrix.associator (tangentZorn x) (tangentZorn y) (tangentZorn z) =
      (cartan x y z / 2) • diagonal (1 : ℝ) (-1) := by
  rw [tangentZorn_associator, cartan_eq_neg_four_triple]
  have h : -4 * ZornVec3.dot x (ZornVec3.cross y z) / 2 =
      -2 * ZornVec3.dot x (ZornVec3.cross y z) := by ring
  rw [h]
  rfl

/-- Endomorphism commutator minus the left action of the element commutator. -/
def leftBracketDefect (X Y : ZornVectorMatrix ℝ) : Module.End ℝ (ZornVectorMatrix ℝ) :=
  ⁅L_map (R := ℝ) X, L_map (R := ℝ) Y⁆ - L_map (R := ℝ) (ZornVectorMatrix.commutator X Y)

theorem leftBracketDefect_apply (X Y Z : ZornVectorMatrix ℝ) :
    leftBracketDefect X Y Z =
      -ZornVectorMatrix.associator X Y Z + ZornVectorMatrix.associator Y X Z := by
  change X * (Y * Z) - Y * (X * Z) - (X * Y - Y * X) * Z =
    -(X * Y * Z - X * (Y * Z)) + (Y * X * Z - Y * (X * Z))
  rw [sub_mul]
  abel

theorem leftBracketDefect_eq_neg_two_assoc (X Y Z : ZornVectorMatrix ℝ) :
    leftBracketDefect X Y Z = (-2 : ℝ) • ZornVectorMatrix.associator X Y Z := by
  have h : ZornVectorMatrix.associator Y X Z = -ZornVectorMatrix.associator X Y Z :=
    alternative_associator_swap12 zorn_left_alternative Y X Z
  rw [leftBracketDefect_apply, h, neg_smul, two_smul, neg_add]

theorem leftBracketDefect_tangent (x y z : Compact) :
    leftBracketDefect (tangentZorn x) (tangentZorn y) (tangentZorn z) =
      (-cartan x y z) • diagonal (1 : ℝ) (-1) := by
  rw [leftBracketDefect_eq_neg_two_assoc, tangent_associator_eq_half_cartan, smul_smul]
  congr 1
  ring

section Trace

variable {V : Type*} [AddCommGroup V] [Module ℝ V]

/-- The full dual pairing tests a fixed generator against every endomorphism.
The forward proof needs only rank-one probes. -/
theorem weighted_trace_zero_iff [FiniteDimensional ℝ V] (S A : Module.End ℝ V) :
    (∀ B : Module.End ℝ V, LinearMap.trace ℝ V (S * ⁅A, B⁆) = 0) ↔ Commute S A := by
  constructor
  · intro h
    change S * A = A * S
    apply sub_eq_zero.mp
    change ⁅S, A⁆ = 0
    apply LinearMap.ext
    intro x
    change ⁅S, A⁆ x = 0
    apply (Module.forall_dual_apply_eq_zero_iff ℝ _).mp
    intro f
    have e : ⁅S, A⁆ * f.smulRight x = f.smulRight (⁅S, A⁆ x) := by
      apply LinearMap.ext
      intro y
      simp only [Module.End.mul_apply, LinearMap.smulRight_apply, map_smul]
    have h' := h (f.smulRight x)
    rw [← LinearMap.trace_lie_mul_eq, e, LinearMap.trace_smulRight] at h'
    exact h'
  · intro h B
    rw [← LinearMap.trace_lie_mul_eq, Ring.lie_def, h.eq, sub_self, zero_mul, map_zero]

end Trace

/-- The same Cartan form is the defect of cyclicity of the adjoint weight. -/
theorem trace_ad_commutator (x y z : Compact) :
    LinearMap.trace ℝ Compact (LieAlgebra.ad ℝ Compact x *
      ⁅LieAlgebra.ad ℝ Compact y, LieAlgebra.ad ℝ Compact z⁆) = -4 * cartan x y z := by
  have had : ⁅LieAlgebra.ad ℝ Compact y, LieAlgebra.ad ℝ Compact z⁆ =
      LieAlgebra.ad ℝ Compact ⁅y, z⁆ := by
    apply LinearMap.ext
    intro u
    change ⁅y, ⁅z, u⁆⁆ - ⁅z, ⁅y, u⁆⁆ = ⁅⁅y, z⁆, u⁆
    exact (lie_lie y z u).symm
  rw [had, Module.End.mul_eq_comp,
    ← killingForm_apply_apply, killingForm_eq_neg_eight_metric, metric_apply, cartan]
  ring

theorem trace_ad_commutator_basis :
    LinearMap.trace ℝ Compact (LieAlgebra.ad ℝ Compact (basis 0) *
      ⁅LieAlgebra.ad ℝ Compact (basis 1), LieAlgebra.ad ℝ Compact (basis 2)⁆) = 16 := by
  rw [trace_ad_commutator, cartan_basis]
  norm_num

/-- Direct equality between the ambient defect and the compact trace probe. -/
theorem leftBracketDefect_eq_adjoint_trace (x y z : Compact) :
    leftBracketDefect (tangentZorn x) (tangentZorn y) (tangentZorn z) =
      (LinearMap.trace ℝ Compact (LieAlgebra.ad ℝ Compact x *
        ⁅LieAlgebra.ad ℝ Compact y, LieAlgebra.ad ℝ Compact z⁆) / 4) •
          diagonal (1 : ℝ) (-1) := by
  rw [leftBracketDefect_tangent, trace_ad_commutator]
  congr 1
  ring

end InfoGeometry.Lie.CompactZorn
