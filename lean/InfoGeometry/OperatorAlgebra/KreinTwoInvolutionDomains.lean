/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import InfoGeometry.OperatorAlgebra.KreinTwoInvolutionAngular

set_option autoImplicit false

/-!
# Ordered involution products and angular denominator domains

This completes the algebraic domain statements in Dereziński–Gaß, Appendix A.3.
The ordered product is `K = S₂ S₁`, and its explicit inverse is `S₁ S₂`.
The two angular denominators `1-cd` and `1-dc` are actual native units,
constructed from the transition inverse rather than assumed separately.

The exact arbitrary-ring domain law is
`IsUnit (1 + K) ↔ IsUnit 2 ∧ IsUnit Υ`.
The explicit unit-two specialization is the equivalence used in the paper.
-/

namespace InfoGeometry.OperatorAlgebra.KreinTwoProjectionAlgebra

open InfoGeometry.Core.IdempotentGraphGrassmannian
  (transitionOperator pointReflection_idempotent_involution)
open InfoGeometry.OperatorAlgebra.PeirceSpine (invS)

variable {A : Type*} [Ring A]

/-- The native unit whose value is the ordered product `S₂ S₁`. -/
def orderedInvolutionUnit {P Q : A} (hP : P * P = P) (hQ : Q * Q = Q) : Aˣ :=
  pointReflectionUnit hQ * pointReflectionUnit hP

theorem orderedInvolutionUnit_val {P Q : A}
    (hP : P * P = P) (hQ : Q * Q = Q) :
    (orderedInvolutionUnit hP hQ : A) = invS Q * invS P := rfl

theorem orderedInvolutionUnit_inv_val {P Q : A}
    (hP : P * P = P) (hQ : Q * Q = Q) :
    (↑(orderedInvolutionUnit hP hQ)⁻¹ : A) = invS P * invS Q := rfl

theorem orderedProduct_inverse {P Q : A}
    (hP : P * P = P) (hQ : Q * Q = Q) :
    (invS Q * invS P) * (invS P * invS Q) = 1 ∧
      (invS P * invS Q) * (invS Q * invS P) = 1 :=
  ⟨(orderedInvolutionUnit hP hQ).mul_inv, (orderedInvolutionUnit hP hQ).inv_mul⟩

theorem orderedProduct_conjugation_first {P Q : A} (hP : P * P = P) :
    invS P * (invS Q * invS P) * invS P = invS P * invS Q := by
  calc
    invS P * (invS Q * invS P) * invS P =
        (invS P * invS Q) * (invS P * invS P) := by simp only [mul_assoc]
    _ = invS P * invS Q := by
      rw [show invS P * invS P = 1 from pointReflection_idempotent_involution hP,
        mul_one]

theorem orderedProduct_conjugation_second {P Q : A} (hQ : Q * Q = Q) :
    invS Q * (invS Q * invS P) * invS Q = invS P * invS Q := by
  calc
    invS Q * (invS Q * invS P) * invS Q =
        (invS Q * invS Q) * (invS P * invS Q) := by simp only [mul_assoc]
    _ = invS P * invS Q := by
      rw [show invS Q * invS Q = 1 from pointReflection_idempotent_involution hQ,
        one_mul]

/-- Equation (A.8) with its factor four uncancelled. -/
theorem orderedProduct_sum_square {P Q : A}
    (hP : P * P = P) (hQ : Q * Q = Q) :
    (1 + invS Q * invS P) * (1 + invS P * invS Q) =
      (4 : A) * transitionOperator P Q := by
  calc
    (1 + invS Q * invS P) * (1 + invS P * invS Q) =
        1 + invS Q * invS P + invS P * invS Q +
          (invS Q * invS P) * (invS P * invS Q) := by noncomm_ring
    _ = (invS P + invS Q) * (invS P + invS Q) := by
      rw [(orderedProduct_inverse hP hQ).1]
      noncomm_ring [show invS P * invS P = 1 from pointReflection_idempotent_involution hP,
        show invS Q * invS Q = 1 from pointReflection_idempotent_involution hQ]
    _ = (4 : A) * transitionOperator P Q := reflection_sum_square hP hQ

theorem angular_cross_products_zero {P Q : A}
    (hP : P * P = P) (hQ : Q * Q = Q)
    (u : Aˣ) (hu : (u : A) = transitionOperator P Q) :
    (upperAngular P Q u * lowerAngular P Q u) *
        (lowerAngular P Q u * upperAngular P Q u) = 0 ∧
      (lowerAngular P Q u * upperAngular P Q u) *
        (upperAngular P Q u * lowerAngular P Q u) = 0 := by
  constructor
  · calc
      (upperAngular P Q u * lowerAngular P Q u) *
          (lowerAngular P Q u * upperAngular P Q u) =
          upperAngular P Q u * (lowerAngular P Q u * lowerAngular P Q u) *
            upperAngular P Q u := by simp only [mul_assoc]
      _ = 0 := by rw [lowerAngular_square_zero hP hQ u hu, mul_zero, zero_mul]
  · calc
      (lowerAngular P Q u * upperAngular P Q u) *
          (upperAngular P Q u * lowerAngular P Q u) =
          lowerAngular P Q u * (upperAngular P Q u * upperAngular P Q u) *
            lowerAngular P Q u := by simp only [mul_assoc]
      _ = 0 := by rw [upperAngular_square_zero hP hQ u hu, mul_zero, zero_mul]

/-- The ordered angular denominator factorization of `Υ⁻¹`. -/
theorem angular_denominator_factorization {P Q : A}
    (hP : P * P = P) (hQ : Q * Q = Q)
    (u : Aˣ) (hu : (u : A) = transitionOperator P Q) :
    (1 - upperAngular P Q u * lowerAngular P Q u) *
      (1 - lowerAngular P Q u * upperAngular P Q u) = (↑u⁻¹ : A) := by
  calc
    (1 - upperAngular P Q u * lowerAngular P Q u) *
        (1 - lowerAngular P Q u * upperAngular P Q u) =
        1 - upperAngular P Q u * lowerAngular P Q u -
          lowerAngular P Q u * upperAngular P Q u +
          (upperAngular P Q u * lowerAngular P Q u) *
            (lowerAngular P Q u * upperAngular P Q u) := by noncomm_ring
    _ = (↑u⁻¹ : A) := by
      rw [(angular_cross_products_zero hP hQ u hu).1, add_zero,
        ← inverse_eq_angular_blocks hP hQ u hu]

theorem angular_denominators_commute {P Q : A}
    (hP : P * P = P) (hQ : Q * Q = Q)
    (u : Aˣ) (hu : (u : A) = transitionOperator P Q) :
    Commute (1 - upperAngular P Q u * lowerAngular P Q u)
      (1 - lowerAngular P Q u * upperAngular P Q u) := by
  have hcross := angular_cross_products_zero hP hQ u hu
  have hc : Commute (upperAngular P Q u * lowerAngular P Q u)
      (lowerAngular P Q u * upperAngular P Q u) := by
    change (upperAngular P Q u * lowerAngular P Q u) *
        (lowerAngular P Q u * upperAngular P Q u) =
      (lowerAngular P Q u * upperAngular P Q u) *
        (upperAngular P Q u * lowerAngular P Q u)
    rw [hcross.1, hcross.2]
  exact (Commute.one_right _).sub_right ((Commute.one_left _).sub_left hc)

/-- The actual native unit with value `1-cd`, constructed from `Υ⁻¹`. -/
def upperAngularDenominatorUnit {P Q : A}
    (hP : P * P = P) (hQ : Q * Q = Q)
    (u : Aˣ) (hu : (u : A) = transitionOperator P Q) : Aˣ :=
  Units.leftOfMul u⁻¹ (1 - upperAngular P Q u * lowerAngular P Q u)
    (1 - lowerAngular P Q u * upperAngular P Q u)
    (angular_denominator_factorization hP hQ u hu)
    (angular_denominators_commute hP hQ u hu)

/-- The actual native unit with value `1-dc`, constructed from `Υ⁻¹`. -/
def lowerAngularDenominatorUnit {P Q : A}
    (hP : P * P = P) (hQ : Q * Q = Q)
    (u : Aˣ) (hu : (u : A) = transitionOperator P Q) : Aˣ :=
  Units.rightOfMul u⁻¹ (1 - upperAngular P Q u * lowerAngular P Q u)
    (1 - lowerAngular P Q u * upperAngular P Q u)
    (angular_denominator_factorization hP hQ u hu)
    (angular_denominators_commute hP hQ u hu)

theorem upperAngularDenominatorUnit_val {P Q : A}
    (hP : P * P = P) (hQ : Q * Q = Q)
    (u : Aˣ) (hu : (u : A) = transitionOperator P Q) :
    (upperAngularDenominatorUnit hP hQ u hu : A) =
      1 - upperAngular P Q u * lowerAngular P Q u := rfl

theorem lowerAngularDenominatorUnit_val {P Q : A}
    (hP : P * P = P) (hQ : Q * Q = Q)
    (u : Aˣ) (hu : (u : A) = transitionOperator P Q) :
    (lowerAngularDenominatorUnit hP hQ u hu : A) =
      1 - lowerAngular P Q u * upperAngular P Q u := rfl

theorem upperAngularDenominatorUnit_inv_val {P Q : A}
    (hP : P * P = P) (hQ : Q * Q = Q)
    (u : Aˣ) (hu : (u : A) = transitionOperator P Q) :
    (↑(upperAngularDenominatorUnit hP hQ u hu)⁻¹ : A) =
      (1 - lowerAngular P Q u * upperAngular P Q u) * (u : A) := rfl

theorem lowerAngularDenominatorUnit_inv_val {P Q : A}
    (hP : P * P = P) (hQ : Q * Q = Q)
    (u : Aˣ) (hu : (u : A) = transitionOperator P Q) :
    (↑(lowerAngularDenominatorUnit hP hQ u hu)⁻¹ : A) =
      (1 - upperAngular P Q u * lowerAngular P Q u) * (u : A) := rfl

theorem orderedProduct_denominator_factorization {P Q : A} (hP : P * P = P) :
    1 + invS Q * invS P = (2 : A) * (P + Q - 1) * invS P := by
  unfold invS
  noncomm_ring [hP]

/-- The exact domain law in an arbitrary ring, before assuming `2` invertible. -/
theorem orderedProduct_isUnit_iff {P Q : A}
    (hP : P * P = P) (hQ : Q * Q = Q) :
    IsUnit (1 + invS Q * invS P) ↔
      IsUnit (2 : A) ∧ IsUnit (transitionOperator P Q) := by
  have hcentral : Commute (2 : A) (P + Q - 1) := by
    change (2 : A) * (P + Q - 1) = (P + Q - 1) * 2
    noncomm_ring
  calc
    IsUnit (1 + invS Q * invS P) ↔
        IsUnit (((2 : A) * (P + Q - 1)) * (pointReflectionUnit hP : A)) := by
      change IsUnit (1 + invS Q * invS P) ↔
        IsUnit ((2 : A) * (P + Q - 1) * invS P)
      rw [orderedProduct_denominator_factorization hP]
    _ ↔ IsUnit ((2 : A) * (P + Q - 1)) := Units.isUnit_mul_units _ _
    _ ↔ IsUnit (2 : A) ∧ IsUnit (P + Q - 1) := hcentral.isUnit_mul_iff
    _ ↔ IsUnit (2 : A) ∧ IsUnit (transitionOperator P Q) := by
      rw [transition_sum_square hP hQ, isUnit_mul_self_iff]

/-- The A.8 domain equivalence with an explicit native certificate for `2`. -/
theorem orderedProduct_isUnit_iff_of_twoUnit {P Q : A}
    (hP : P * P = P) (hQ : Q * Q = Q)
    (two : Aˣ) (htwo : (two : A) = 2) :
    IsUnit (1 + invS Q * invS P) ↔ IsUnit (transitionOperator P Q) := by
  have htwo' : IsUnit (2 : A) := by
    rw [← htwo]
    exact two.isUnit
  rw [orderedProduct_isUnit_iff hP hQ]
  exact ⟨fun h => h.2, fun h => ⟨htwo', h⟩⟩

end InfoGeometry.OperatorAlgebra.KreinTwoProjectionAlgebra
