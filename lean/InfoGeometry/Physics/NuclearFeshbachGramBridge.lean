/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import Mathlib
import InfoGeometry.Physics.NuclearFeshbachReduction
import InfoGeometry.Physics.NuclearFeshbachStarRing
import Mathlib.Analysis.CStarAlgebra.Basic

set_option autoImplicit false

/-!
# Gram operator of the Feshbach graph map

For a self-adjoint idempotent `P` and a correction `ω = R * H * P` supported
in the complementary corner, the reconstruction `P + ω` is an oblique
projection. Its Gram operator is `P + ω*ω`. This identifies the positive
metric correction needed before any inverse-square-root normalization; it does
not assert that such an inverse exists on the whole ambient algebra.
-/

namespace InfoGeometry.Physics.NuclearFeshbachGramBridge

open InfoGeometry.Physics.NuclearFeshbachReduction

variable {A : Type*} [CStarAlgebra A]

/-- The complementary-corner correction in Feshbach reconstruction. -/
def feshbachCorrection (P H R : A) : A := R * H * P

/-- The Gram operator of the oblique Feshbach reconstruction is the model
projection plus the correction norm operator. -/
theorem waveOperator_gram_eq_projection_add_correction
    (P H R : A) (hP : IsStarProjection P)
    (hQR : (1 - P) * R = R) :
    star (InfoGeometry.Physics.NuclearFeshbachStarRing.waveOperator P H R) *
        InfoGeometry.Physics.NuclearFeshbachStarRing.waveOperator P H R =
      P + star (feshbachCorrection P H R) * feshbachCorrection P H R := by
  have hPidem : P * P = P := hP.isIdempotentElem.eq
  have hPstar : star P = P := hP.isSelfAdjoint.star_eq
  have hPR : P * R = 0 := by
    calc
      P * R = R - (1 - P) * R := by noncomm_ring
      _ = 0 := by rw [hQR, sub_self]
  have hPω : P * feshbachCorrection P H R = 0 := by
    dsimp [feshbachCorrection]
    calc
      P * (R * H * P) = (P * R) * H * P := by noncomm_ring
      _ = 0 := by rw [hPR]; noncomm_ring
  have hωstarP : star (feshbachCorrection P H R) * P = 0 := by
    have h := congrArg star hPω
    simpa [star_mul, hPstar] using h
  let ω := feshbachCorrection P H R
  have hPω' : P * ω = 0 := hPω
  have hωstarP' : star ω * P = 0 := hωstarP
  change star (P + ω) * (P + ω) = P + star ω * ω
  calc
    star (P + ω) * (P + ω) = (P + star ω) * (P + ω) := by
      rw [star_add, hPstar]
    _ = P * P + P * ω + star ω * P + star ω * ω := by noncomm_ring
    _ = P + star ω * ω := by rw [hPidem, hPω', hωstarP']; abel

/-- The Feshbach metric correction is positive in the C*-algebra order. -/
theorem feshbachCorrection_gram_nonneg [PartialOrder A] [StarOrderedRing A]
    (P H R : A) :
    0 ≤ star (feshbachCorrection P H R) * feshbachCorrection P H R :=
  star_mul_self_nonneg _

/-- The full graph Gram operator is positive. Positivity does not imply that it
is invertible on the ambient algebra: its support is the model corner. -/
theorem waveOperator_gram_nonneg [PartialOrder A] [StarOrderedRing A]
    (P H R : A) (hP : IsStarProjection P)
    (hQR : (1 - P) * R = R) :
    0 ≤ star (InfoGeometry.Physics.NuclearFeshbachStarRing.waveOperator P H R) *
      InfoGeometry.Physics.NuclearFeshbachStarRing.waveOperator P H R := by
  rw [waveOperator_gram_eq_projection_add_correction P H R hP hQR]
  apply add_nonneg
  · simpa [hP.isSelfAdjoint.star_eq, hP.isIdempotentElem.eq] using
      (star_mul_self_nonneg P)
  · exact star_mul_self_nonneg _

/-- The graph Gram operator is supported in the model corner on both sides.
Thus its inverse-square-root normalization, when constructed, belongs to the
corner algebra with unit `P`. -/
theorem waveOperator_gram_supported
    (P H R : A) (hP : IsStarProjection P)
    (hQR : (1 - P) * R = R) :
    P * (star (InfoGeometry.Physics.NuclearFeshbachStarRing.waveOperator P H R) *
        InfoGeometry.Physics.NuclearFeshbachStarRing.waveOperator P H R) =
        star (InfoGeometry.Physics.NuclearFeshbachStarRing.waveOperator P H R) *
          InfoGeometry.Physics.NuclearFeshbachStarRing.waveOperator P H R ∧
      (star (InfoGeometry.Physics.NuclearFeshbachStarRing.waveOperator P H R) *
        InfoGeometry.Physics.NuclearFeshbachStarRing.waveOperator P H R) * P =
        star (InfoGeometry.Physics.NuclearFeshbachStarRing.waveOperator P H R) *
          InfoGeometry.Physics.NuclearFeshbachStarRing.waveOperator P H R := by
  rw [waveOperator_gram_eq_projection_add_correction P H R hP hQR]
  have hPidem : P * P = P := hP.isIdempotentElem.eq
  have hPstar : star P = P := hP.isSelfAdjoint.star_eq
  have hPR : P * R = 0 := by
    calc
      P * R = R - (1 - P) * R := by noncomm_ring
      _ = 0 := by rw [hQR, sub_self]
  let ω := feshbachCorrection P H R
  have hPω : P * ω = 0 := by
    dsimp [ω, feshbachCorrection]
    calc
      P * (R * H * P) = (P * R) * H * P := by noncomm_ring
      _ = 0 := by rw [hPR]; noncomm_ring
  have hωP : ω * P = ω := by
    dsimp [ω, feshbachCorrection]
    simp only [mul_assoc, hPidem]
  have hPstarω : P * star ω = star ω := by
    have h := congrArg star hωP
    simpa [star_mul, hPstar] using h
  have hstarωP : star ω * P = 0 := by
    have h := congrArg star hPω
    simpa [star_mul, hPstar] using h
  constructor
  · calc
      P * (P + star ω * ω) = P * P + (P * star ω) * ω := by noncomm_ring
      _ = P + star ω * ω := by rw [hPidem, hPstarω]
  · calc
      (P + star ω * ω) * P = P * P + star ω * (ω * P) := by noncomm_ring
      _ = P + star ω * ω := by rw [hPidem, hωP]

/-- The oblique reconstruction is isometric on the model corner exactly when
its complementary correction vanishes. -/
theorem waveOperator_gram_eq_projection_iff_correction_eq_zero
    (P H R : A) (hP : IsStarProjection P)
    (hQR : (1 - P) * R = R) :
    star (InfoGeometry.Physics.NuclearFeshbachStarRing.waveOperator P H R) *
        InfoGeometry.Physics.NuclearFeshbachStarRing.waveOperator P H R = P ↔
      feshbachCorrection P H R = 0 := by
  rw [waveOperator_gram_eq_projection_add_correction P H R hP hQR]
  constructor
  · intro h
    have hzero : star (feshbachCorrection P H R) * feshbachCorrection P H R = 0 := by
      exact add_left_cancel (h.trans (by rw [add_zero]))
    exact (CStarRing.star_mul_self_eq_zero_iff _).mp hzero
  · intro h
    rw [h, star_zero, zero_mul, add_zero]

end InfoGeometry.Physics.NuclearFeshbachGramBridge
