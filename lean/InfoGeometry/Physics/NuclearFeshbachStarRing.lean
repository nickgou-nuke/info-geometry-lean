/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import Mathlib
import Mathlib.Algebra.Star.Basic
import Mathlib.Tactic.NoncommRing
import InfoGeometry.Physics.NuclearFeshbachReduction

set_option autoImplicit false

/-!
# Star-algebra identities for Feshbach graph operators

The one-sided support condition `(1 - P) * R = R` is enough for the Gram
identity. The additional right anchor `R * P = R` places the correction in
the complementary-to-model corner and yields idempotence and model-corner
support. These algebraic statements do not assert positivity or invertibility
of a Gram operator.
-/

namespace InfoGeometry.Physics.NuclearFeshbachStarRing

open InfoGeometry.Physics.NuclearFeshbachReduction

section StarRing

variable {A : Type*} [Ring A] [StarRing A]

/-- Feshbach wave operator in a star ring: `Ω = P + R * H * P`. -/
def waveOperator (P H R : A) : A := P + R * H * P

/-- Left support in the complementary range annihilates the model row. -/
lemma projection_mul_correction_eq_zero (P R : A)
    (hleft : (1 - P) * R = R) : P * R = 0 := by
  calc
    P * R = R - (1 - P) * R := by noncomm_ring
    _ = 0 := by rw [hleft, sub_self]

/-- With a self-adjoint idempotent and only left complementary support, the
cross terms in the Gram product vanish. No right-anchor hypothesis is used. -/
theorem star_graph_gram_one_sided (P R : A)
    (hP : P * P = P) (hPstar : star P = P)
    (hleft : (1 - P) * R = R) :
    star (P + R) * (P + R) = P + star R * R := by
  have hPR : P * R = 0 := projection_mul_correction_eq_zero P R hleft
  have hRPstar : star R * P = 0 := by
    have h := congrArg star hPR
    simpa only [star_mul, hPstar, star_zero] using h
  rw [star_add, hPstar]
  calc
    (P + star R) * (P + R) = P * P + P * R + star R * P + star R * R := by
      noncomm_ring
    _ = P + star R * R := by rw [hP, hPR, hRPstar]; abel

/-- Under both complementary-range and model-domain support, the correction
is square-zero. -/
lemma correction_sq_eq_zero (P R : A)
    (hleft : (1 - P) * R = R) (hright : R * P = R) : R * R = 0 := by
  have hPR : P * R = 0 := projection_mul_correction_eq_zero P R hleft
  calc
    R * R = R * P * R := by rw [hright]
    _ = R * (P * R) := by rw [← mul_assoc]
    _ = 0 := by rw [hPR, mul_zero]

/-- The generic graph operator `P + R` is idempotent with the two-sided
corner hypotheses. -/
lemma graph_idempotent_two_sided (P R : A)
    (hP : P * P = P) (hleft : (1 - P) * R = R)
    (hright : R * P = R) : (P + R) * (P + R) = P + R := by
  have hPR : P * R = 0 := projection_mul_correction_eq_zero P R hleft
  have hRR : R * R = 0 := correction_sq_eq_zero P R hleft hright
  calc
    (P + R) * (P + R) = P * P + P * R + R * P + R * R := by noncomm_ring
    _ = P + R := by rw [hP, hPR, hright, hRR]; abel

/-- The positive Gram correction is supported in the model corner on the left
when the right anchor is present. -/
theorem gram_correction_left_corner (P R : A)
    (hPstar : star P = P) (hright : R * P = R) :
    P * (star R * R) = star R * R := by
  have hstarR : P * star R = star R := by
    have h := congrArg star hright
    simpa only [star_mul, hPstar] using h
  calc
    P * (star R * R) = (P * star R) * R := by noncomm_ring
    _ = star R * R := by rw [hstarR]

/-- The positive Gram correction is supported in the model corner on the
right when the right anchor is present. -/
theorem gram_correction_right_corner (P R : A)
    (hright : R * P = R) : (star R * R) * P = star R * R := by
  calc
    (star R * R) * P = star R * (R * P) := by noncomm_ring
    _ = star R * R := by rw [hright]

/-- The reverse graph product has different cross terms. Self-adjointness of
`P` and the right anchor `R * P = R` give `(P + R) * star (P + R) =
P + R + star R + R * star R`; no left-support hypothesis is needed here. -/
theorem graph_reverse_gram_two_sided (P R : A)
    (hP : P * P = P) (hPstar : star P = P) (hright : R * P = R) :
    (P + R) * star (P + R) = P + R + star R + R * star R := by
  have hPstarR : P * star R = star R := by
    have h := congrArg star hright
    simpa only [star_mul, hPstar] using h
  rw [star_add, hPstar]
  calc
    (P + R) * (P + star R) = P * P + P * star R + R * P + R * star R := by
      noncomm_ring
    _ = P + R + star R + R * star R := by rw [hP, hPstarR, hright]; abel

/-- Exact discrepancy between the reverse graph product and the forward
Gram operator. This records the adjoint asymmetry without assuming normality
or positivity. -/
theorem graph_product_adjoint_asymmetry (P R : A)
    (hP : P * P = P) (hPstar : star P = P)
    (hleft : (1 - P) * R = R) (hright : R * P = R) :
    (P + R) * star (P + R) - star (P + R) * (P + R) =
      R + star R + R * star R - star R * R := by
  rw [graph_reverse_gram_two_sided P R hP hPstar hright,
    star_graph_gram_one_sided P R hP hPstar hleft]
  noncomm_ring

/-- The correction actually used by Feshbach reconstruction is
`ω = R * H * P`. Its final model projection gives the right anchor
automatically, while complementary range support of `R` gives the left
anchor. Thus the abstract one-sided Gram lemma specializes to the genuine
Feshbach wave operator without assuming a second support condition on `R`. -/
theorem feshbach_wave_gram (P H R : A)
    (hP : P * P = P) (hPstar : star P = P)
    (hRleft : (1 - P) * R = R) :
    star (waveOperator P H R) * waveOperator P H R =
      P + star (R * H * P) * (R * H * P) := by
  have hωleft : (1 - P) * (R * H * P) = R * H * P := by
    calc
      (1 - P) * (R * H * P) = ((1 - P) * R) * H * P := by noncomm_ring
      _ = R * H * P := by rw [hRleft]
  simpa only [waveOperator] using
    star_graph_gram_one_sided P (R * H * P) hP hPstar hωleft

/-- The Feshbach wave correction lies in the model corner on both sides.
This is the two-sided fact needed for model-space Okubo normalization; it is
stronger than the one-sided Gram identity and follows from `R * H * P`. -/
theorem feshbach_wave_gram_correction_in_model_corner (P H R : A)
    (hP : P * P = P) (hPstar : star P = P) :
    P * (star (R * H * P) * (R * H * P)) =
        star (R * H * P) * (R * H * P) ∧
      (star (R * H * P) * (R * H * P)) * P =
        star (R * H * P) * (R * H * P) := by
  let ω := R * H * P
  have hright : ω * P = ω := by
    dsimp [ω]
    simp only [mul_assoc, hP]
  constructor
  · exact gram_correction_left_corner P ω hPstar hright
  · exact gram_correction_right_corner P ω hright

/-- In a star ring, the Feshbach wave operator `P + R H P` is idempotent
when `P` is idempotent and `R` is supported in the complementary left
corner. The support gives the left anchor; the final `P` gives the right
anchor for the graph correction. -/
theorem feshbach_waveOperator_idempotent (P H R : A)
    (hP : P * P = P) (hRleft : (1 - P) * R = R) :
    waveOperator P H R * waveOperator P H R = waveOperator P H R := by
  have hωleft : (1 - P) * (R * H * P) = R * H * P := by
    calc
      (1 - P) * (R * H * P) = ((1 - P) * R) * H * P := by noncomm_ring
      _ = R * H * P := by rw [hRleft]
  have hωright : (R * H * P) * P = R * H * P := by
    simp only [mul_assoc, hP]
  exact graph_idempotent_two_sided P (R * H * P) hP hωleft hωright

end StarRing

end InfoGeometry.Physics.NuclearFeshbachStarRing
