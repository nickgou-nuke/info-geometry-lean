/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import InfoGeometry.OperatorAlgebra.PeirceSpine.Basic
import Mathlib.Algebra.Order.Star.Basic
import Mathlib.Algebra.Star.StarProjection

set_option autoImplicit false

/-!
# Certified Potapov–Ginzburg transfer-to-scattering transform

For a projection `P`, put `Q = 1 - P`, `J = PeirceSpine.invS P`, and
`PG(W) = (P * W + Q) * (Q * W + P)⁻¹`.
The inverse is supplied by a native `Units` value whose value is the denominator.
No commutation of `P` and `W`, dimension bound, or scalar reduction is imposed.

The algebraic kernel identity, involution, and transfer defect composition are
proved first. Order consequences use Mathlib's native `StarOrderedRing` cone.
The inequality alone is not claimed to make the denominator invertible.
The binary Redheffer product is a separate feedback operation.
-/

namespace InfoGeometry.OperatorAlgebra.PeircePotapovGinzburgCayley

open InfoGeometry.OperatorAlgebra.PeirceSpine

variable {A : Type*} [Ring A]

/-- Numerator of the left-projection, right-fraction convention. -/
def pgNumerator (P W : A) : A := P * W + (1 - P)

/-- The chart denominator; being a unit is an explicit hypothesis. -/
def pgDenominator (P W : A) : A := (1 - P) * W + P

/-- Potapov–Ginzburg transform using a certified denominator inverse. -/
def pgTransform (P W : A) (u : Aˣ) : A := pgNumerator P W * (↑u⁻¹ : A)

theorem pgTransform_mul_unit (P W : A) (u : Aˣ) :
    pgTransform P W u * (u : A) = pgNumerator P W := by
  simp [pgTransform, mul_assoc]

/-- The polynomial exchange identities responsible for involutivity. -/
theorem pg_exchange (P W : A) (hP : P * P = P) :
    P * pgNumerator P W + (1 - P) * pgDenominator P W = W ∧
      (1 - P) * pgNumerator P W + P * pgDenominator P W = 1 := by
  constructor <;> unfold pgNumerator pgDenominator <;> noncomm_ring [hP, P_mul_P' hP]

theorem pgNumerator_transform {P W : A} (hP : P * P = P)
    (u : Aˣ) (hu : (u : A) = pgDenominator P W) :
    pgNumerator P (pgTransform P W u) = W * (↑u⁻¹ : A) := by
  calc
    pgNumerator P (pgTransform P W u) =
        (P * pgNumerator P W + (1 - P) * (u : A)) * (↑u⁻¹ : A) := by
          simp [pgNumerator, pgTransform, add_mul, mul_assoc]
    _ = W * (↑u⁻¹ : A) := by rw [hu, (pg_exchange P W hP).1]

/-- The transformed denominator is the original certified inverse. -/
theorem pgDenominator_transform {P W : A} (hP : P * P = P)
    (u : Aˣ) (hu : (u : A) = pgDenominator P W) :
    pgDenominator P (pgTransform P W u) = (↑u⁻¹ : A) := by
  calc
    pgDenominator P (pgTransform P W u) =
        ((1 - P) * pgNumerator P W + P * (u : A)) * (↑u⁻¹ : A) := by
          simp [pgDenominator, pgTransform, add_mul, mul_assoc]
    _ = (↑u⁻¹ : A) := by rw [hu, (pg_exchange P W hP).2, one_mul]

/-- The same chart convention is an involution, with inverse certificate `u⁻¹`. -/
theorem pgTransform_involutive {P W : A} (hP : P * P = P)
    (u : Aˣ) (hu : (u : A) = pgDenominator P W) :
    pgTransform P (pgTransform P W u) u⁻¹ = W := by
  rw [pgTransform, pgNumerator_transform hP u hu]
  simp [mul_assoc]

/-- PG exchanges the selected input and output ports in the transfer graph. -/
theorem pg_graph_iff {P W : A} (hP : P * P = P)
    (u : Aˣ) (hu : (u : A) = pgDenominator P W) (X Y : A) :
    pgTransform P W u * X = Y ↔
      W * (P * X + (1 - P) * Y) = P * Y + (1 - P) * X := by
  constructor
  · intro hXY
    have hd : P * X + (1 - P) * Y = (↑u⁻¹ : A) * X := by
      calc
        P * X + (1 - P) * Y = pgDenominator P (pgTransform P W u) * X := by
          rw [← hXY]
          unfold pgDenominator
          noncomm_ring
        _ = (↑u⁻¹ : A) * X := by rw [pgDenominator_transform hP u hu]
    calc
      W * (P * X + (1 - P) * Y) = (W * (↑u⁻¹ : A)) * X := by
        rw [hd, mul_assoc]
      _ = pgNumerator P (pgTransform P W u) * X := by
        rw [pgNumerator_transform hP u hu]
      _ = P * Y + (1 - P) * X := by
        rw [pgNumerator, add_mul, mul_assoc, hXY]
  · intro hXY
    let V := P * X + (1 - P) * Y
    have hd : pgDenominator P W * V = X := by
      calc
        pgDenominator P W * V = (1 - P) * (W * V) + P * V := by
          unfold pgDenominator
          noncomm_ring
        _ = (1 - P) * (P * Y + (1 - P) * X) + P * V := by rw [hXY]
        _ = X := by dsimp [V]; noncomm_ring [hP, P_mul_P' hP]
    have hn : pgNumerator P W * V = Y := by
      calc
        pgNumerator P W * V = P * (W * V) + (1 - P) * V := by
          unfold pgNumerator
          noncomm_ring
        _ = P * (P * Y + (1 - P) * X) + (1 - P) * V := by rw [hXY]
        _ = Y := by dsimp [V]; noncomm_ring [hP, P_mul_P' hP]
    have hv : V = (↑u⁻¹ : A) * X :=
      (Units.eq_inv_mul_iff_mul_eq u).2 (by rw [hu]; exact hd)
    calc
      pgTransform P W u * X = pgNumerator P W * ((↑u⁻¹ : A) * X) := by
        rw [pgTransform, mul_assoc]
      _ = pgNumerator P W * V := by rw [← hv]
      _ = Y := hn

/-- Native ring homomorphisms transport both the PG expression and its unit. -/
theorem pgTransform_map {B : Type*} [Ring B] (f : A →+* B)
    (P W : A) (u : Aˣ) :
    f (pgTransform P W u) =
      pgTransform (f P) (f W) (Units.map f.toMonoidHom u) := by
  simp [pgTransform, pgNumerator]

theorem pgDenominator_map {B : Type*} [Ring B] (f : A →+* B) (P W : A) :
    f (pgDenominator P W) = pgDenominator (f P) (f W) := by
  simp [pgDenominator]

section Star

variable [StarRing A]

/-- Transfer flux defect for any chosen signature element. -/
def transferDefect (J W : A) : A := J - star W * J * W

/-- The two-point polynomial kernel identity, before denominators are inverted. -/
theorem pg_polynomial_kernel {P : A} (hP : IsStarProjection P) (W₁ W₂ : A) :
    star (pgDenominator P W₁) * pgDenominator P W₂ -
        star (pgNumerator P W₁) * pgNumerator P W₂ =
      invS P - star W₁ * invS P * W₂ := by
  simp only [pgDenominator, pgNumerator, invS, star_add, star_mul,
    star_sub, star_one, hP.isSelfAdjoint.star_eq]
  noncomm_ring [hP.isIdempotentElem.eq]

/-- Exact noncommutative two-point defect congruence. -/
theorem pg_kernel_congruence {P : A} (hP : IsStarProjection P)
    (W₁ W₂ : A) (u₁ u₂ : Aˣ)
    (hu₁ : (u₁ : A) = pgDenominator P W₁)
    (hu₂ : (u₂ : A) = pgDenominator P W₂) :
    star (u₁ : A) * (1 - star (pgTransform P W₁ u₁) * pgTransform P W₂ u₂) *
        (u₂ : A) = invS P - star W₁ * invS P * W₂ := by
  have hl : star (u₁ : A) * star (pgTransform P W₁ u₁) =
      star (pgNumerator P W₁) := by
    rw [← star_mul, pgTransform_mul_unit]
  calc
    star (u₁ : A) * (1 - star (pgTransform P W₁ u₁) * pgTransform P W₂ u₂) *
        (u₂ : A) = star (u₁ : A) * (u₂ : A) -
        (star (u₁ : A) * star (pgTransform P W₁ u₁)) *
          (pgTransform P W₂ u₂ * (u₂ : A)) := by noncomm_ring
    _ = star (pgDenominator P W₁) * pgDenominator P W₂ -
        star (pgNumerator P W₁) * pgNumerator P W₂ := by
          rw [hl, pgTransform_mul_unit, hu₁, hu₂]
    _ = invS P - star W₁ * invS P * W₂ := pg_polynomial_kernel hP W₁ W₂

theorem pg_defect_congruence {P : A} (hP : IsStarProjection P)
    (W : A) (u : Aˣ) (hu : (u : A) = pgDenominator P W) :
    star (u : A) * (1 - star (pgTransform P W u) * pgTransform P W u) * (u : A) =
      transferDefect (invS P) W :=
  pg_kernel_congruence hP W W u u hu hu

/-- Lossless equivalence is already algebraic; no order is required. -/
theorem pg_lossless_iff {P : A} (hP : IsStarProjection P)
    (W : A) (u : Aˣ) (hu : (u : A) = pgDenominator P W) :
    star (pgTransform P W u) * pgTransform P W u = 1 ↔
      star W * invS P * W = invS P := by
  have h := pg_defect_congruence hP W u hu
  constructor
  · intro hs
    have hz : invS P - star W * invS P * W = 0 := by
      simpa [transferDefect, hs] using h.symm
    exact (sub_eq_zero.mp hz).symm
  · intro hw
    have hz : star (u : A) *
        (1 - star (pgTransform P W u) * pgTransform P W u) * (u : A) = 0 := by
      simpa [transferDefect, hw] using h
    have hr := congrArg (fun x : A => x * (↑u⁻¹ : A)) hz
    have hz' : star (u : A) *
        (1 - star (pgTransform P W u) * pgTransform P W u) = 0 := by
      simpa only [mul_assoc, Units.mul_inv, mul_one, zero_mul] using hr
    have hc : star (↑u⁻¹ : A) * star (u : A) = 1 := by
      rw [← star_mul, Units.mul_inv, star_one]
    have he : 1 - star (pgTransform P W u) * pgTransform P W u = 0 := by
      have hl := congrArg (fun x : A => star (↑u⁻¹ : A) * x) hz'
      simpa only [← mul_assoc, hc, one_mul, mul_zero] using hl
    exact (sub_eq_zero.mp he).symm

/-- Flux loss in a cascade is the sum of the second loss and the transported first loss. -/
theorem transferDefect_mul (J U V : A) :
    transferDefect J (U * V) = transferDefect J V +
      star V * transferDefect J U * V := by
  simp only [transferDefect, star_mul]
  noncomm_ring

theorem transfer_lossless_mul {J U V : A}
    (hU : star U * J * U = J) (hV : star V * J * V = J) :
    star (U * V) * J * (U * V) = J := by
  calc
    star (U * V) * J * (U * V) = star V * (star U * J * U) * V := by
      simp only [star_mul]; noncomm_ring
    _ = J := by rw [hU, hV]

end Star

section Order

variable [StarRing A] [PartialOrder A] [StarOrderedRing A]

/-- A unit denominator converts precisely the Krein defect cone into the Hilbert defect cone. -/
theorem pg_contractive_iff {P : A} (hP : IsStarProjection P)
    (W : A) (u : Aˣ) (hu : (u : A) = pgDenominator P W) :
    star (pgTransform P W u) * pgTransform P W u ≤ 1 ↔
      star W * invS P * W ≤ invS P := by
  have h := u.isUnit.star_left_conjugate_nonneg_iff
    (x := 1 - star (pgTransform P W u) * pgTransform P W u)
  rw [pg_defect_congruence hP W u hu, transferDefect] at h
  simpa only [sub_nonneg] using h.symm

/-- Passive transfer operators are closed under ordered cascade multiplication. -/
theorem transfer_contractive_mul {J U V : A}
    (hU : star U * J * U ≤ J) (hV : star V * J * V ≤ J) :
    star (U * V) * J * (U * V) ≤ J := by
  apply sub_nonneg.mp
  change 0 ≤ transferDefect J (U * V)
  rw [transferDefect_mul]
  exact add_nonneg (sub_nonneg.mpr hV)
    (star_left_conjugate_nonneg (sub_nonneg.mpr hU) V)

/-- The PG scattering matrix of a well-posed passive cascade is contractive. -/
theorem pg_cascade_contractive {P U V : A} (hP : IsStarProjection P)
    (hU : star U * invS P * U ≤ invS P)
    (hV : star V * invS P * V ≤ invS P)
    (u : Aˣ) (hu : (u : A) = pgDenominator P (U * V)) :
    star (pgTransform P (U * V) u) * pgTransform P (U * V) u ≤ 1 :=
  (pg_contractive_iff hP (U * V) u hu).mpr (transfer_contractive_mul hU hV)

end Order

end InfoGeometry.OperatorAlgebra.PeircePotapovGinzburgCayley
