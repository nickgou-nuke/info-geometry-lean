/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import InfoGeometry.Physics.NuclearFeshbachReduction
import Mathlib.Tactic

set_option autoImplicit false

/-!
# Algebraic Feshbach graph identities over star rings

These identities separate the hypotheses needed for a Gram expansion from
those needed for an oblique idempotent and its model-corner support. They are
pure ring identities; positivity and inverse-square-root existence require
additional ordered or analytic structure.
-/

namespace InfoGeometry.Physics.NuclearFeshbachStarRingLaws

/-- Left complementary support alone kills the cross terms in the Gram
operator of `P + R`. No right-domain support is needed for this identity. -/
theorem gram_eq_of_left_complementary_support
    {A : Type*} [Ring A] [StarRing A] (P R : A)
    (hP : P * P = P) (hPstar : star P = P)
    (hQR : (1 - P) * R = R) :
    star (P + R) * (P + R) = P + star R * R := by
  have hPR : P * R = 0 := by
    calc
      P * R = R - (1 - P) * R := by noncomm_ring
      _ = 0 := by rw [hQR, sub_self]
  have hstarRP : star R * P = 0 := by
    have h := congrArg star hPR
    simpa [star_mul, hPstar] using h
  calc
    star (P + R) * (P + R) = (P + star R) * (P + R) := by
      rw [star_add, hPstar]
    _ = P * P + P * R + star R * P + star R * R := by noncomm_ring
    _ = P + star R * R := by rw [hP, hPR, hstarRP]; abel

/-- The two complementary-corner support equations make `P + R` an
idempotent. The right support is essential for this conclusion. -/
theorem graph_idempotent_of_two_sided_complementary_support
    {A : Type*} [Ring A] (P R : A) (hP : P * P = P)
    (hQR : (1 - P) * R = R) (hRP : R * P = R) :
    (P + R) * (P + R) = P + R := by
  have hPR : P * R = 0 := by
    calc
      P * R = R - (1 - P) * R := by noncomm_ring
      _ = 0 := by rw [hQR, sub_self]
  have hR2 : R * R = 0 := by
    calc
      R * R = (R * P) * R := by rw [hRP]
      _ = R * (P * R) := mul_assoc _ _ _
      _ = 0 := by rw [hPR]; simp
  calc
    (P + R) * (P + R) = P * P + P * R + R * P + R * R := by noncomm_ring
    _ = P + R := by rw [hP, hPR, hRP, hR2]; simp

/-- Under two-sided complementary support, the correction Gram operator
`star R * R` lies in the `P` corner on both sides. -/
theorem correction_gram_supported_of_two_sided_support
    {A : Type*} [Ring A] [StarRing A] (P R : A)
    (hPstar : star P = P) (hRP : R * P = R) :
    P * (star R * R) = star R * R ∧
      (star R * R) * P = star R * R := by
  have hPstarR : P * star R = star R := by
    have h := congrArg star hRP
    simpa [star_mul, hPstar] using h
  constructor
  · calc
      P * (star R * R) = (P * star R) * R := by noncomm_ring
      _ = star R * R := by rw [hPstarR]
  · calc
      (star R * R) * P = star R * (R * P) := by noncomm_ring
      _ = star R * R := by rw [hRP]

end InfoGeometry.Physics.NuclearFeshbachStarRingLaws
