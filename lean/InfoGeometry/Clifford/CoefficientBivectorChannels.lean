/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import InfoGeometry.Algebra.CliffordGA
import InfoGeometry.Clifford.ThreeDHurwitz
import InfoGeometry.OperatorAlgebra.CliffordDirac.CoefficientTensor
set_option autoImplicit false

/-!
# Scalar and four-vector coefficient channels in a native Clifford algebra

The ordered plane element is `ι(u) * ι(v)`. Its square has the sign already
proved by `CliffordGA`: `-(Q u * Q v)`. Repeating a plane therefore gives a
Clifford scalar channel, whereas two planes with zero cross pairings give
their ordered four-vector product. In an orthogonal oriented four-frame the
latter is the volume element of that frame.

Cross orthogonality by itself does not assert purity of Clifford grade four.
That interpretation additionally uses orthogonality within each pair and an
oriented nondegenerate four-frame.

These are separate identities. No nonzero coefficient commutator is asserted
to force both channels, and no external imaginary scalar or unchosen
epsilon/gamma-five convention enters the statements.
-/

namespace InfoGeometry.Clifford.CoefficientBivectorChannels

open CliffordAlgebra
open scoped TensorProduct

attribute [local instance 100] LieRing.ofAssociativeRing

variable {R V : Type*} [CommRing R] [AddCommGroup V] [Module R V]

/-- Two vector anticommutations make their ordered plane commute with a
vector orthogonal to both factors. -/
theorem plane_commute_orthogonal_vector (Q : QuadraticForm R V) (a b c : V)
    (hac : Q.IsOrtho a c) (hbc : Q.IsOrtho b c) :
    Commute (ι Q a * ι Q b) (ι Q c) := by
  change (ι Q a * ι Q b) * ι Q c = ι Q c * (ι Q a * ι Q b)
  calc
    (ι Q a * ι Q b) * ι Q c = ι Q a * (ι Q b * ι Q c) := mul_assoc _ _ _
    _ = ι Q a * (-(ι Q c * ι Q b)) := by
      rw [ι_mul_ι_comm_of_isOrtho hbc]
    _ = -(ι Q a * ι Q c) * ι Q b := by noncomm_ring
    _ = -(-(ι Q c * ι Q a)) * ι Q b := by
      rw [ι_mul_ι_comm_of_isOrtho hac]
    _ = ι Q c * (ι Q a * ι Q b) := by noncomm_ring

/-- Four cross orthogonality relations suffice for two ordered planes to
commute; no coefficient algebra is assumed commutative. -/
theorem orthogonal_planes_commute (Q : QuadraticForm R V) (a b c d : V)
    (hac : Q.IsOrtho a c) (had : Q.IsOrtho a d)
    (hbc : Q.IsOrtho b c) (hbd : Q.IsOrtho b d) :
    Commute (ι Q a * ι Q b) (ι Q c * ι Q d) :=
  (plane_commute_orthogonal_vector Q a b c hac hbc).mul_right
    (plane_commute_orthogonal_vector Q a b d had hbd)

/-- The repeated-plane anticommutator has the signature-dependent negative
quadratic-product sign, without a choice of normalization by one half. -/
theorem repeated_plane_anticommutator (Q : QuadraticForm R V) (a b : V)
    (hab : Q.IsOrtho a b) :
    (ι Q a * ι Q b) * (ι Q a * ι Q b) +
        (ι Q a * ι Q b) * (ι Q a * ι Q b) =
      algebraMap R (CliffordAlgebra Q) (-(2 * (Q a * Q b))) := by
  have hsq : (ι Q a * ι Q b) * (ι Q a * ι Q b) =
      algebraMap R (CliffordAlgebra Q) (-(Q a * Q b)) := by
    simpa only [pow_two] using
      InfoGeometry.Algebra.CliffordGA.clifford_product_sq_eq_neg_quadratic_product_of_orthogonal
        Q a b hab.polar_eq_zero
  simp only [hsq]
  rw [← map_add]
  congr 1
  rw [← neg_add, two_mul]

/-- The anticommutator of the two commuting plane elements is twice their
ordered four-vector product. All signs are fixed by the displayed order. -/
theorem orthogonal_planes_anticommutator (Q : QuadraticForm R V) (a b c d : V)
    (hac : Q.IsOrtho a c) (had : Q.IsOrtho a d)
    (hbc : Q.IsOrtho b c) (hbd : Q.IsOrtho b d) :
    (ι Q a * ι Q b) * (ι Q c * ι Q d) +
        (ι Q c * ι Q d) * (ι Q a * ι Q b) =
      2 • (ι Q a * ι Q b * ι Q c * ι Q d) := by
  rw [← (orthogonal_planes_commute Q a b c d hac had hbc hbd).eq, two_nsmul]
  simp only [mul_assoc]

variable {A : Type*} [Ring A] [Algebra R A]

/-- Noncommuting coefficients on one orthogonal plane have a Clifford scalar
factor; this theorem does not infer nonvanishing of the tensor. -/
theorem repeated_plane_coefficient_bracket (Q : QuadraticForm R V)
    (x y : A) (a b : V) (hab : Q.IsOrtho a b) :
    ⁅(x ⊗ₜ[R] (ι Q a * ι Q b) : A ⊗[R] CliffordAlgebra Q),
      y ⊗ₜ[R] (ι Q a * ι Q b)⁆ =
      ⁅x, y⁆ ⊗ₜ[R] algebraMap R (CliffordAlgebra Q) (-(Q a * Q b)) := by
  rw [InfoGeometry.OperatorAlgebra.CliffordDirac.CoefficientTensor.lie_tmul_of_commute
    x y _ _ (Commute.refl _)]
  have hsq : (ι Q a * ι Q b) * (ι Q a * ι Q b) =
      algebraMap R (CliffordAlgebra Q) (-(Q a * Q b)) := by
    simpa only [pow_two] using
      InfoGeometry.Algebra.CliffordGA.clifford_product_sq_eq_neg_quadratic_product_of_orthogonal
        Q a b hab.polar_eq_zero
  rw [hsq]

/-- Orthogonal planes place the same coefficient bracket in their ordered
four-vector channel. It need not accompany the repeated-plane scalar channel. -/
theorem orthogonal_planes_coefficient_bracket (Q : QuadraticForm R V)
    (x y : A) (a b c d : V)
    (hac : Q.IsOrtho a c) (had : Q.IsOrtho a d)
    (hbc : Q.IsOrtho b c) (hbd : Q.IsOrtho b d) :
    ⁅(x ⊗ₜ[R] (ι Q a * ι Q b) : A ⊗[R] CliffordAlgebra Q),
      y ⊗ₜ[R] (ι Q c * ι Q d)⁆ =
      ⁅x, y⁆ ⊗ₜ[R] (ι Q a * ι Q b * ι Q c * ι Q d) := by
  rw [InfoGeometry.OperatorAlgebra.CliffordDirac.CoefficientTensor.lie_tmul_of_commute
    x y _ _ (orthogonal_planes_commute Q a b c d hac had hbc hbd)]
  simp only [mul_assoc]

section RealUnitPlane

open InfoGeometry.Clifford.ThreeDHurwitz

/-- The positive unit coordinate generators in the native real `Cl(3,0)`
algebra do not commute. Their plane squares to `-1`, while commutation
would force its square to be `1`. This is a concrete specialization, not a
noncommutativity assertion for every quadratic form. -/
theorem real_unit_generators_not_commute :
    ¬ Commute (g0 1 1 1) (g1 1 1 1) := by
  intro h
  have hpos :
      (g0 1 1 1 * g1 1 1 1) * (g0 1 1 1 * g1 1 1 1) =
        (1 : Cl3 1 1 1) := by
    calc
      (g0 1 1 1 * g1 1 1 1) * (g0 1 1 1 * g1 1 1 1) =
          (g0 1 1 1 * g0 1 1 1) * (g1 1 1 1 * g1 1 1 1) :=
        h.symm.mul_mul_mul_comm _ _
      _ = 1 := by simp only [g0_sq, g1_sq, map_one, mul_one]
  have hneg :
      (g0 1 1 1 * g1 1 1 1) * (g0 1 1 1 * g1 1 1 1) =
        (-1 : Cl3 1 1 1) := by
    simpa only [one_mul, map_neg, map_one] using (bivector01_sq (1 : ℝ) 1 1)
  exact InfoGeometry.Algebra.CliffordGA.cliffordGA_neg_one_ne_one
    (Qdiag3 1 1 1) (hneg.symm.trans hpos)

end RealUnitPlane

end InfoGeometry.Clifford.CoefficientBivectorChannels

#print axioms InfoGeometry.Clifford.CoefficientBivectorChannels.orthogonal_planes_commute
#print axioms InfoGeometry.Clifford.CoefficientBivectorChannels.repeated_plane_coefficient_bracket
