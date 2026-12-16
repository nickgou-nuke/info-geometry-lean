/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import InfoGeometry.OperatorAlgebra.KreinTwoProjectionAlgebra
import InfoGeometry.OperatorAlgebra.NoncommutativeCayleyPair

set_option autoImplicit false

/-!
# Angular coordinates of two idempotents

The ordered convention is that of Dereziński–Gaß, Appendix A.3:
`P = Π₁⁺`, `Q = Π₂⁺`, and `K = S₂ S₁`, where `Sᵢ = 2 Πᵢ⁺ - 1`.
The upper angular coordinate is `c = Λ₁₂⁺ - P`, the lower coordinate is
`d = P - Λ₂₁⁺`, and `T = c + d`. Thus the mixed graph signs are `+c` and `-d`.

All statements hold in an arbitrary associative ring. The transition inverse
is a certified native unit. The `1 + T` denominator is constructed from that
unit. The equality `T = cayley K (1 + K)⁻¹` either takes a separate certified
`1 + K` unit or constructs one from a certified unit whose value is `2`.
No cancellation of `2` is hidden in the arbitrary-ring statements.
-/

namespace InfoGeometry.OperatorAlgebra.KreinTwoProjectionAlgebra

open InfoGeometry.Core.IdempotentGraphGrassmannian
  (transitionOperator pointReflection_idempotent_involution)
open InfoGeometry.OperatorAlgebra.PeirceSpine (invS P_mul_P')
open InfoGeometry.OperatorAlgebra.NoncommutativeCayleyPair
  (cayley cayley_pole_identities)

variable {A : Type*} [Ring A]

/-- The upper angular operator, with the sign of equation (A.6). -/
def upperAngular (P Q : A) (u : Aˣ) : A := mixedProjection P Q u - P

/-- The lower angular operator, with the sign of equation (A.6). -/
def lowerAngular (P Q : A) (u : Aˣ) : A := P - mixedProjection Q P u

/-- The Peirce-odd angular operator. -/
def angularCoordinate (P Q : A) (u : Aˣ) : A :=
  mixedProjection P Q u - mixedProjection Q P u

theorem angular_eq_upper_add_lower (P Q : A) (u : Aˣ) :
    angularCoordinate P Q u = upperAngular P Q u + lowerAngular P Q u := by
  unfold angularCoordinate upperAngular lowerAngular
  abel

theorem mixedProjection_eq_add_upper (P Q : A) (u : Aˣ) :
    mixedProjection P Q u = P + upperAngular P Q u := by
  unfold upperAngular
  abel

theorem mixedProjection_swap_eq_sub_lower (P Q : A) (u : Aˣ) :
    mixedProjection Q P u = P - lowerAngular P Q u := by
  unfold lowerAngular
  abel

theorem upperAngular_left {P Q : A} (hP : P * P = P) (u : Aˣ) :
    P * upperAngular P Q u = upperAngular P Q u := by
  unfold upperAngular
  rw [mul_sub, mixedProjection_left hP, hP]

theorem upperAngular_right {P Q : A}
    (hP : P * P = P) (hQ : Q * Q = Q)
    (u : Aˣ) (hu : (u : A) = transitionOperator P Q) :
    upperAngular P Q u * P = 0 := by
  unfold upperAngular
  rw [sub_mul, mixedProjection_mul_left hP hQ u hu, hP, sub_self]

theorem lowerAngular_left {P Q : A}
    (hP : P * P = P) (hQ : Q * Q = Q)
    (u : Aˣ) (hu : (u : A) = transitionOperator P Q) :
    P * lowerAngular P Q u = 0 := by
  have hu' : (u : A) = transitionOperator Q P := hu.trans (transition_swap P Q).symm
  unfold lowerAngular
  rw [mul_sub, hP, mul_mixedProjection_right hQ hP u hu', sub_self]

theorem lowerAngular_right {P Q : A} (hP : P * P = P) (u : Aˣ) :
    lowerAngular P Q u * P = lowerAngular P Q u := by
  unfold lowerAngular
  rw [sub_mul, hP, mixedProjection_right hP]

theorem upperAngular_corner {P Q : A}
    (hP : P * P = P) (hQ : Q * Q = Q)
    (u : Aˣ) (hu : (u : A) = transitionOperator P Q) :
    P * upperAngular P Q u * (1 - P) = upperAngular P Q u := by
  rw [upperAngular_left hP, mul_sub, mul_one,
    upperAngular_right hP hQ u hu, sub_zero]

theorem lowerAngular_corner {P Q : A}
    (hP : P * P = P) (hQ : Q * Q = Q)
    (u : Aˣ) (hu : (u : A) = transitionOperator P Q) :
    (1 - P) * lowerAngular P Q u * P = lowerAngular P Q u := by
  rw [sub_mul, one_mul, lowerAngular_left hP hQ u hu,
    sub_zero, lowerAngular_right hP]

theorem upperAngular_square_zero {P Q : A}
    (hP : P * P = P) (hQ : Q * Q = Q)
    (u : Aˣ) (hu : (u : A) = transitionOperator P Q) :
    upperAngular P Q u * upperAngular P Q u = 0 := by
  calc
    upperAngular P Q u * upperAngular P Q u =
        upperAngular P Q u * (P * upperAngular P Q u) := by
      rw [upperAngular_left hP]
    _ = (upperAngular P Q u * P) * upperAngular P Q u :=
      (mul_assoc _ _ _).symm
    _ = 0 := by rw [upperAngular_right hP hQ u hu, zero_mul]

theorem lowerAngular_square_zero {P Q : A}
    (hP : P * P = P) (hQ : Q * Q = Q)
    (u : Aˣ) (hu : (u : A) = transitionOperator P Q) :
    lowerAngular P Q u * lowerAngular P Q u = 0 := by
  calc
    lowerAngular P Q u * lowerAngular P Q u =
        (lowerAngular P Q u * P) * lowerAngular P Q u := by
      rw [lowerAngular_right hP]
    _ = lowerAngular P Q u * (P * lowerAngular P Q u) := mul_assoc _ _ _
    _ = 0 := by rw [lowerAngular_left hP hQ u hu, mul_zero]

theorem mixedProjection_eq_product_inverse {P Q : A}
    (hP : P * P = P) (hQ : Q * Q = Q)
    (u : Aˣ) (hu : (u : A) = transitionOperator P Q) :
    mixedProjection P Q u = P * Q * (↑u⁻¹ : A) := by
  unfold mixedProjection
  rw [mul_assoc, ← (inverse_commute_right hP hQ u hu).eq, ← mul_assoc]

theorem mixedProjection_mul_swap {P Q : A}
    (hP : P * P = P) (hQ : Q * Q = Q)
    (u : Aˣ) (hu : (u : A) = transitionOperator P Q) :
    mixedProjection P Q u * mixedProjection Q P u = P * (↑u⁻¹ : A) := by
  calc
    mixedProjection P Q u * mixedProjection Q P u =
        (mixedProjection P Q u * Q) * ((↑u⁻¹ : A) * P) := by
      unfold mixedProjection
      simp only [mul_assoc]
    _ = mixedProjection P Q u * ((↑u⁻¹ : A) * P) := by
      rw [mixedProjection_right hQ]
    _ = mixedProjection P Q u * (P * (↑u⁻¹ : A)) := by
      rw [← (inverse_commute_left hP hQ u hu).eq]
    _ = (mixedProjection P Q u * P) * (↑u⁻¹ : A) :=
      (mul_assoc _ _ _).symm
    _ = P * (↑u⁻¹ : A) := by rw [mixedProjection_mul_left hP hQ u hu]

theorem angular_eq_commutator_inverse {P Q : A}
    (hP : P * P = P) (hQ : Q * Q = Q)
    (u : Aˣ) (hu : (u : A) = transitionOperator P Q) :
    angularCoordinate P Q u = (P * Q - Q * P) * (↑u⁻¹ : A) := by
  have hu' : (u : A) = transitionOperator Q P := hu.trans (transition_swap P Q).symm
  unfold angularCoordinate
  rw [mixedProjection_eq_product_inverse hP hQ u hu,
    mixedProjection_eq_product_inverse hQ hP u hu', sub_mul]

/-- The division-free proof of equation (A.13). -/
theorem angular_square {P Q : A}
    (hP : P * P = P) (hQ : Q * Q = Q)
    (u : Aˣ) (hu : (u : A) = transitionOperator P Q) :
    angularCoordinate P Q u * angularCoordinate P Q u = 1 - (↑u⁻¹ : A) := by
  have hu' : (u : A) = transitionOperator Q P := hu.trans (transition_swap P Q).symm
  calc
    angularCoordinate P Q u * angularCoordinate P Q u =
        mixedProjection P Q u * mixedProjection P Q u -
        mixedProjection P Q u * mixedProjection Q P u -
        mixedProjection Q P u * mixedProjection P Q u +
        mixedProjection Q P u * mixedProjection Q P u := by
      unfold angularCoordinate
      noncomm_ring
    _ = mixedProjection P Q u - P * (↑u⁻¹ : A) -
        Q * (↑u⁻¹ : A) + mixedProjection Q P u := by
      rw [mixedProjection_idempotent hP hQ u hu,
        mixedProjection_idempotent hQ hP u hu',
        mixedProjection_mul_swap hP hQ u hu, mixedProjection_mul_swap hQ hP u hu']
    _ = (transitionOperator P Q - 1) * (↑u⁻¹ : A) := by
      rw [mixedProjection_eq_product_inverse hP hQ u hu,
        mixedProjection_eq_product_inverse hQ hP u hu']
      unfold transitionOperator
      noncomm_ring [hP, hQ, P_mul_P' hP, P_mul_P' hQ]
    _ = 1 - (↑u⁻¹ : A) := by
      rw [sub_mul, Units.mul_inv_of_eq hu, one_mul]

theorem inverse_eq_one_sub_angular_square {P Q : A}
    (hP : P * P = P) (hQ : Q * Q = Q)
    (u : Aˣ) (hu : (u : A) = transitionOperator P Q) :
    (↑u⁻¹ : A) = 1 - angularCoordinate P Q u * angularCoordinate P Q u := by
  rw [angular_square hP hQ u hu]
  abel

theorem inverse_eq_angular_blocks {P Q : A}
    (hP : P * P = P) (hQ : Q * Q = Q)
    (u : Aˣ) (hu : (u : A) = transitionOperator P Q) :
    (↑u⁻¹ : A) = 1 - upperAngular P Q u * lowerAngular P Q u -
      lowerAngular P Q u * upperAngular P Q u := by
  rw [inverse_eq_one_sub_angular_square hP hQ u hu, angular_eq_upper_add_lower]
  noncomm_ring [upperAngular_square_zero hP hQ u hu,
    lowerAngular_square_zero hP hQ u hu]

/-- Reconstruction of `Π₂⁺`, preserving the noncommutative order of (A.7c). -/
theorem secondProjection_reconstruction {P Q : A}
    (hP : P * P = P) (hQ : Q * Q = Q)
    (u : Aˣ) (hu : (u : A) = transitionOperator P Q) :
    Q = (P + upperAngular P Q u - lowerAngular P Q u -
      lowerAngular P Q u * upperAngular P Q u) * (u : A) := by
  have hu' : (u : A) = transitionOperator Q P := hu.trans (transition_swap P Q).symm
  have hQr : Q * (↑u⁻¹ : A) =
      P + upperAngular P Q u - lowerAngular P Q u -
        lowerAngular P Q u * upperAngular P Q u := by
    calc
      Q * (↑u⁻¹ : A) = mixedProjection Q P u * mixedProjection P Q u :=
        (mixedProjection_mul_swap hQ hP u hu').symm
      _ = (P - lowerAngular P Q u) * (P + upperAngular P Q u) := by
        rw [mixedProjection_eq_add_upper P Q u,
          mixedProjection_swap_eq_sub_lower P Q u]
      _ = _ := by
        noncomm_ring [hP, upperAngular_left hP u, lowerAngular_right hP u]
  calc
    Q = (Q * (↑u⁻¹ : A)) * (u : A) := by
      rw [mul_assoc, Units.inv_mul, mul_one]
    _ = _ := by rw [hQr]

/-- Peirce oddness with respect to the first point involution. -/
theorem angular_anticommutes {P Q : A}
    (hP : P * P = P) (hQ : Q * Q = Q)
    (u : Aˣ) (hu : (u : A) = transitionOperator P Q) :
    invS P * angularCoordinate P Q u = -(angularCoordinate P Q u * invS P) := by
  rw [angular_eq_upper_add_lower]
  unfold invS
  noncomm_ring [upperAngular_left hP u, upperAngular_right hP hQ u hu,
    lowerAngular_left hP hQ u hu, lowerAngular_right hP u]

/-- A native unit bundling the existing point-reflection involution theorem. -/
def pointReflectionUnit {P : A} (hP : P * P = P) : Aˣ where
  val := invS P
  inv := invS P
  val_inv := pointReflection_idempotent_involution hP
  inv_val := pointReflection_idempotent_involution hP

theorem angular_conjugation {P Q : A}
    (hP : P * P = P) (hQ : Q * Q = Q)
    (u : Aˣ) (hu : (u : A) = transitionOperator P Q) :
    invS P * angularCoordinate P Q u * invS P = -angularCoordinate P Q u := by
  calc
    invS P * angularCoordinate P Q u * invS P =
        -(angularCoordinate P Q u * (invS P * invS P)) := by
      rw [angular_anticommutes hP hQ u hu]
      noncomm_ring
    _ = -angularCoordinate P Q u := by
      rw [show invS P * invS P = 1 from pointReflection_idempotent_involution hP,
        mul_one]

/-- `P+Q-1` is a unit because its square is the certified transition unit. -/
def transitionRootUnit {P Q : A}
    (hP : P * P = P) (hQ : Q * Q = Q)
    (u : Aˣ) (hu : (u : A) = transitionOperator P Q) : Aˣ :=
  Units.leftOfMul u (P + Q - 1) (P + Q - 1)
    ((transition_sum_square hP hQ).symm.trans hu.symm) (Commute.refl _)

theorem transitionRootUnit_val {P Q : A}
    (hP : P * P = P) (hQ : Q * Q = Q)
    (u : Aˣ) (hu : (u : A) = transitionOperator P Q) :
    (transitionRootUnit hP hQ u hu : A) = P + Q - 1 := rfl

theorem transitionRootUnit_inv_val {P Q : A}
    (hP : P * P = P) (hQ : Q * Q = Q)
    (u : Aˣ) (hu : (u : A) = transitionOperator P Q) :
    (↑(transitionRootUnit hP hQ u hu)⁻¹ : A) =
      (P + Q - 1) * (↑u⁻¹ : A) := rfl

theorem angular_eq_difference_root_inverse {P Q : A}
    (hP : P * P = P) (hQ : Q * Q = Q)
    (u : Aˣ) (hu : (u : A) = transitionOperator P Q) :
    angularCoordinate P Q u =
      (P - Q) * (↑(transitionRootUnit hP hQ u hu)⁻¹ : A) := by
  rw [angular_eq_commutator_inverse hP hQ u hu, transitionRootUnit_inv_val,
    ← mul_assoc]
  congr 1
  noncomm_ring [hP, hQ]

theorem one_add_angular_eq {P Q : A}
    (hP : P * P = P) (hQ : Q * Q = Q)
    (u : Aˣ) (hu : (u : A) = transitionOperator P Q) :
    1 + angularCoordinate P Q u =
      invS P * (↑(transitionRootUnit hP hQ u hu)⁻¹ : A) := by
  have hr := Units.mul_inv_of_eq (transitionRootUnit_val hP hQ u hu)
  calc
    1 + angularCoordinate P Q u =
        (P + Q - 1) * (↑(transitionRootUnit hP hQ u hu)⁻¹ : A) +
        (P - Q) * (↑(transitionRootUnit hP hQ u hu)⁻¹ : A) := by
      rw [hr, ← angular_eq_difference_root_inverse hP hQ u hu]
    _ = invS P * (↑(transitionRootUnit hP hQ u hu)⁻¹ : A) := by
      unfold invS
      noncomm_ring

theorem one_sub_angular_eq {P Q : A}
    (hP : P * P = P) (hQ : Q * Q = Q)
    (u : Aˣ) (hu : (u : A) = transitionOperator P Q) :
    1 - angularCoordinate P Q u =
      invS Q * (↑(transitionRootUnit hP hQ u hu)⁻¹ : A) := by
  have hr := Units.mul_inv_of_eq (transitionRootUnit_val hP hQ u hu)
  calc
    1 - angularCoordinate P Q u =
        (P + Q - 1) * (↑(transitionRootUnit hP hQ u hu)⁻¹ : A) -
        (P - Q) * (↑(transitionRootUnit hP hQ u hu)⁻¹ : A) := by
      rw [hr, ← angular_eq_difference_root_inverse hP hQ u hu]
    _ = invS Q * (↑(transitionRootUnit hP hQ u hu)⁻¹ : A) := by
      unfold invS
      noncomm_ring

/-- The angular denominator is a unit without any assumption about `2`. -/
def angularDenominatorUnit {P Q : A}
    (hP : P * P = P) (hQ : Q * Q = Q)
    (u : Aˣ) (hu : (u : A) = transitionOperator P Q) : Aˣ :=
  pointReflectionUnit hP * (transitionRootUnit hP hQ u hu)⁻¹

theorem angularDenominatorUnit_val {P Q : A}
    (hP : P * P = P) (hQ : Q * Q = Q)
    (u : Aˣ) (hu : (u : A) = transitionOperator P Q) :
    (angularDenominatorUnit hP hQ u hu : A) = 1 + angularCoordinate P Q u := by
  change invS P * (↑(transitionRootUnit hP hQ u hu)⁻¹ : A) =
    1 + angularCoordinate P Q u
  exact (one_add_angular_eq hP hQ u hu).symm

theorem orderedProduct_mul_one_add_angular {P Q : A}
    (hP : P * P = P) (hQ : Q * Q = Q)
    (u : Aˣ) (hu : (u : A) = transitionOperator P Q) :
    (invS Q * invS P) * (1 + angularCoordinate P Q u) =
      1 - angularCoordinate P Q u := by
  rw [one_add_angular_eq hP hQ u hu, one_sub_angular_eq hP hQ u hu]
  calc
    (invS Q * invS P) *
        (invS P * (↑(transitionRootUnit hP hQ u hu)⁻¹ : A)) =
        invS Q * (invS P * invS P) *
          (↑(transitionRootUnit hP hQ u hu)⁻¹ : A) := by simp only [mul_assoc]
    _ = _ := by
      rw [show invS P * invS P = 1 from pointReflection_idempotent_involution hP,
        mul_one]

/-- Coordinate-free inverse formula underlying the block inverse (A.14). -/
theorem angularDenominator_inverse {P Q : A}
    (hP : P * P = P) (hQ : Q * Q = Q)
    (u : Aˣ) (hu : (u : A) = transitionOperator P Q)
    (w : Aˣ) (hw : (w : A) = 1 + angularCoordinate P Q u) :
    (↑w⁻¹ : A) = (1 - angularCoordinate P Q u) * (u : A) := by
  have hproduct : (w : A) * ((1 - angularCoordinate P Q u) * (u : A)) = 1 := by
    calc
      (w : A) * ((1 - angularCoordinate P Q u) * (u : A)) =
          ((1 + angularCoordinate P Q u) * (1 - angularCoordinate P Q u)) *
            (u : A) := by rw [hw, mul_assoc]
      _ = (1 - angularCoordinate P Q u * angularCoordinate P Q u) * (u : A) := by
        noncomm_ring
      _ = 1 := by
        rw [← inverse_eq_one_sub_angular_square hP hQ u hu, Units.inv_mul]
  calc
    (↑w⁻¹ : A) = (↑w⁻¹ : A) * 1 := (mul_one _).symm
    _ = (↑w⁻¹ : A) * ((w : A) * ((1 - angularCoordinate P Q u) * (u : A))) := by
      rw [hproduct]
    _ = (1 - angularCoordinate P Q u) * (u : A) := Units.inv_mul_cancel_left w _

/-- Reconstruction `K = (1-T)(1+T)⁻¹` in the existing Cayley vocabulary. -/
theorem orderedProduct_eq_cayley {P Q : A}
    (hP : P * P = P) (hQ : Q * Q = Q)
    (u : Aˣ) (hu : (u : A) = transitionOperator P Q)
    (w : Aˣ) (hw : (w : A) = 1 + angularCoordinate P Q u) :
    invS Q * invS P = cayley (angularCoordinate P Q u) (↑w⁻¹ : A) := by
  unfold cayley
  calc
    invS Q * invS P = (invS Q * invS P) * ((w : A) * (↑w⁻¹ : A)) := by
      rw [Units.mul_inv, mul_one]
    _ = ((invS Q * invS P) * (1 + angularCoordinate P Q u)) * (↑w⁻¹ : A) := by
      rw [hw, ← mul_assoc]
    _ = (1 - angularCoordinate P Q u) * (↑w⁻¹ : A) := by
      rw [orderedProduct_mul_one_add_angular hP hQ u hu]

/-- The exact Möbius reconstruction (A.15), without dividing by `2`. -/
theorem orderedProduct_mobius {P Q : A}
    (hP : P * P = P) (hQ : Q * Q = Q)
    (u : Aˣ) (hu : (u : A) = transitionOperator P Q)
    (w : Aˣ) (hw : (w : A) = 1 + angularCoordinate P Q u) :
    invS Q * invS P = (2 : A) * (↑w⁻¹ : A) - 1 := by
  have hpole := (cayley_pole_identities (Units.mul_inv_of_eq hw)).1
  calc
    invS Q * invS P = (1 + invS Q * invS P) - 1 := by abel
    _ = (2 : A) * (↑w⁻¹ : A) - 1 := by
      rw [orderedProduct_eq_cayley hP hQ u hu w hw, hpole]
      simp only [two_nsmul, two_mul]

/-- The paper's forward Cayley formula, with its denominator certified explicitly. -/
theorem angular_eq_cayley_orderedProduct {P Q : A}
    (hP : P * P = P) (hQ : Q * Q = Q)
    (u : Aˣ) (hu : (u : A) = transitionOperator P Q)
    (v : Aˣ) (hv : (v : A) = 1 + invS Q * invS P) :
    angularCoordinate P Q u = cayley (invS Q * invS P) (↑v⁻¹ : A) := by
  have hrel := orderedProduct_mul_one_add_angular hP hQ u hu
  have hsolve : (v : A) * angularCoordinate P Q u = 1 - invS Q * invS P := by
    rw [hv]
    calc
      (1 + invS Q * invS P) * angularCoordinate P Q u =
          (invS Q * invS P) * (1 + angularCoordinate P Q u) -
          (1 - angularCoordinate P Q u) + (1 - invS Q * invS P) := by noncomm_ring
      _ = 1 - invS Q * invS P := by rw [hrel]; abel
  have hc : Commute (1 - invS Q * invS P) (v : A) := by
    rw [hv]
    change (1 - invS Q * invS P) * (1 + invS Q * invS P) =
      (1 + invS Q * invS P) * (1 - invS Q * invS P)
    noncomm_ring
  unfold cayley
  calc
    angularCoordinate P Q u = (↑v⁻¹ : A) * (1 - invS Q * invS P) :=
      (Units.eq_inv_mul_iff_mul_eq v).2 hsolve
    _ = (1 - invS Q * invS P) * (↑v⁻¹ : A) := hc.units_inv_right.eq.symm

/-- An invertible `2` constructs the ordered-product Cayley denominator. -/
theorem orderedProductDenominatorUnit_val {P Q : A}
    (hP : P * P = P) (hQ : Q * Q = Q)
    (u : Aˣ) (hu : (u : A) = transitionOperator P Q)
    (two : Aˣ) (htwo : (two : A) = 2) :
    (↑(two * (angularDenominatorUnit hP hQ u hu)⁻¹) : A) =
      1 + invS Q * invS P := by
  have hw := angularDenominatorUnit_val hP hQ u hu
  have hpole := (cayley_pole_identities (Units.mul_inv_of_eq hw)).1
  rw [← orderedProduct_eq_cayley hP hQ u hu _ hw] at hpole
  change (two : A) * (↑(angularDenominatorUnit hP hQ u hu)⁻¹ : A) = _
  rw [htwo]
  simpa only [two_mul, two_nsmul] using hpole.symm

theorem angular_eq_cayley_of_twoUnit {P Q : A}
    (hP : P * P = P) (hQ : Q * Q = Q)
    (u : Aˣ) (hu : (u : A) = transitionOperator P Q)
    (two : Aˣ) (htwo : (two : A) = 2) :
    angularCoordinate P Q u = cayley (invS Q * invS P)
      (↑(two * (angularDenominatorUnit hP hQ u hu)⁻¹)⁻¹ : A) :=
  angular_eq_cayley_orderedProduct hP hQ u hu
    (two * (angularDenominatorUnit hP hQ u hu)⁻¹)
    (orderedProductDenominatorUnit_val hP hQ u hu two htwo)

end InfoGeometry.OperatorAlgebra.KreinTwoProjectionAlgebra
