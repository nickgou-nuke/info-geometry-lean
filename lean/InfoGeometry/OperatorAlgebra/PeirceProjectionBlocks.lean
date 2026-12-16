/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import InfoGeometry.OperatorAlgebra.PeirceSpine.StarGrading
import Mathlib.Algebra.Star.StarProjection
import Mathlib.Algebra.Order.Star.Basic
import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.Basic
import Mathlib.Tactic.Module

set_option autoImplicit false

/-!
# Quadratic block identities for two projections

Appendix A.4, equation (A.17), of Dereziński--Gaß is a consequence of
idempotency in the two Peirce corners.  We first prove the identities in an
arbitrary ring, then identify the opposite corner with the adjoint under
native `IsStarProjection` hypotheses.  The corner identities use `P` and
`1 - P` as the respective corner units.  The square-root branch equivalence
is stated separately with native real continuous-functional-calculus hypotheses.
-/

namespace InfoGeometry.OperatorAlgebra.PeirceProjectionBlocks

open InfoGeometry.OperatorAlgebra.PeirceSpine

variable {A : Type*} [Ring A]

/-- The upper compressed idempotency defect equals the product of the off-diagonal blocks. -/
theorem upper_block_defect {P R : A} (hP : P * P = P) (hR : R * R = R) :
    peirce11 P R * (P - peirce11 P R) = conePlus P R * coneMinus P R := by
  unfold peirce11 conePlus coneMinus
  noncomm_ring [hP, hR, P_mul_P' hP, P_mul_P' hR]

/-- The lower compressed idempotency defect has the reversed off-diagonal product. -/
theorem lower_block_defect {P R : A} (hP : P * P = P) (hR : R * R = R) :
    peirce00 P R * ((1 - P) - peirce00 P R) = coneMinus P R * conePlus P R := by
  unfold peirce00 conePlus coneMinus
  noncomm_ring [hP, hR, P_mul_P' hP, P_mul_P' hR]

/-- Equation (A.17) in the upper corner after clearing its scalar denominators. -/
theorem upper_block_shifted_square {P R : A} (hP : P * P = P) (hR : R * R = R) :
    (2 * peirce11 P R - P) * (2 * peirce11 P R - P) =
      P - 4 * (conePlus P R * coneMinus P R) := by
  unfold peirce11 conePlus coneMinus
  noncomm_ring [hP, hR, P_mul_P' hP, P_mul_P' hR]

/-- The corresponding lower-corner identity, valid also in characteristic two. -/
theorem lower_block_shifted_square {P R : A} (hP : P * P = P) (hR : R * R = R) :
    (2 * peirce00 P R - (1 - P)) * (2 * peirce00 P R - (1 - P)) =
      (1 - P) - 4 * (coneMinus P R * conePlus P R) := by
  unfold peirce00 conePlus coneMinus
  noncomm_ring [hP, hR, P_mul_P' hP, P_mul_P' hR]

section Star

variable [StarRing A]

/-- For self-adjoint projections the upper defect is the expression `BB*`. -/
theorem upper_block_defect_mul_star {P R : A}
    (hP : IsStarProjection P) (hR : IsStarProjection R) :
    peirce11 P R * (P - peirce11 P R) = conePlus P R * star (conePlus P R) := by
  rw [star_conePlus hP.isSelfAdjoint.star_eq, hR.isSelfAdjoint.star_eq]
  exact upper_block_defect hP.isIdempotentElem.eq hR.isIdempotentElem.eq

/-- For self-adjoint projections the lower defect is the opposite product `B*B`. -/
theorem lower_block_defect_star_mul {P R : A}
    (hP : IsStarProjection P) (hR : IsStarProjection R) :
    peirce00 P R * ((1 - P) - peirce00 P R) =
      star (conePlus P R) * conePlus P R := by
  rw [star_conePlus hP.isSelfAdjoint.star_eq, hR.isSelfAdjoint.star_eq]
  exact lower_block_defect hP.isIdempotentElem.eq hR.isIdempotentElem.eq

/-- Adjoint form of the denominator-cleared upper equation in (A.17). -/
theorem upper_block_shifted_square_mul_star {P R : A}
    (hP : IsStarProjection P) (hR : IsStarProjection R) :
    (2 * peirce11 P R - P) * (2 * peirce11 P R - P) =
      P - 4 * (conePlus P R * star (conePlus P R)) := by
  rw [star_conePlus hP.isSelfAdjoint.star_eq, hR.isSelfAdjoint.star_eq]
  exact upper_block_shifted_square hP.isIdempotentElem.eq hR.isIdempotentElem.eq

/-- Adjoint form of the denominator-cleared lower equation in (A.17). -/
theorem lower_block_shifted_square_star_mul {P R : A}
    (hP : IsStarProjection P) (hR : IsStarProjection R) :
    (2 * peirce00 P R - (1 - P)) * (2 * peirce00 P R - (1 - P)) =
      (1 - P) - 4 * (star (conePlus P R) * conePlus P R) := by
  rw [star_conePlus hP.isSelfAdjoint.star_eq, hR.isSelfAdjoint.star_eq]
  exact lower_block_shifted_square hP.isIdempotentElem.eq hR.isIdempotentElem.eq

end Star

section Order

variable [StarRing A] [PartialOrder A] [StarOrderedRing A]

/-- In the native star order, the upper compression defect is nonnegative. -/
theorem upper_block_defect_nonneg {P R : A}
    (hP : IsStarProjection P) (hR : IsStarProjection R) :
    0 ≤ peirce11 P R * (P - peirce11 P R) := by
  rw [upper_block_defect_mul_star hP hR]
  exact mul_star_self_nonneg _

/-- In the native star order, the lower compression defect is nonnegative. -/
theorem lower_block_defect_nonneg {P R : A}
    (hP : IsStarProjection P) (hR : IsStarProjection R) :
    0 ≤ peirce00 P R * ((1 - P) - peirce00 P R) := by
  rw [lower_block_defect_star_mul hP hR]
  exact star_mul_self_nonneg _

end Order

section RealScalars

variable [Algebra ℝ A]

/-- The literal half-shifted upper identity, with the corner unit `P`. -/
theorem upper_block_half_square {P R : A} (hP : P * P = P) (hR : R * R = R) :
    (peirce11 P R - (1 / 2 : ℝ) • P) ^ 2 =
      (1 / 4 : ℝ) • P - conePlus P R * coneMinus P R := by
  have haP : peirce11 P R * P = peirce11 P R := by
    unfold peirce11
    noncomm_ring [hP, P_mul_P' hP]
  have hPa : P * peirce11 P R = peirce11 P R := by
    unfold peirce11
    noncomm_ring [hP, P_mul_P' hP]
  have hs : peirce11 P R * peirce11 P R =
      peirce11 P R - conePlus P R * coneMinus P R := by
    have h := upper_block_defect hP hR
    rw [mul_sub, haP] at h
    calc
      peirce11 P R * peirce11 P R =
          peirce11 P R - (peirce11 P R - peirce11 P R * peirce11 P R) :=
        (sub_sub_cancel _ _).symm
      _ = peirce11 P R - conePlus P R * coneMinus P R := by rw [h]
  rw [pow_two]
  simp only [sub_mul, mul_sub, smul_mul_assoc, mul_smul_comm, smul_smul, haP, hPa, hP]
  rw [hs]
  module

/-- The corresponding half-shifted lower identity. -/
theorem lower_block_half_square {P R : A} (hP : P * P = P) (hR : R * R = R) :
    (peirce00 P R - (1 / 2 : ℝ) • (1 - P)) ^ 2 =
      (1 / 4 : ℝ) • (1 - P) - coneMinus P R * conePlus P R := by
  have hPc : (1 - P) * (1 - P) = 1 - P := by noncomm_ring [hP]
  simpa only [peirce11, peirce00, conePlus, coneMinus, sub_sub_cancel] using
    upper_block_half_square hPc hR

end RealScalars

section FunctionalCalculus

variable [StarRing A] [Algebra ℝ A] [PartialOrder A] [StarOrderedRing A]
  [TopologicalSpace A] [IsSemitopologicalRing A] [T2Space A]
  [ContinuousFunctionalCalculus ℝ A IsSelfAdjoint] [NonnegSpectrumClass ℝ A]

/-- The upper square-root branch is selected exactly by the half-corner order condition. -/
theorem upper_block_square_root_iff {P R : A}
    (hP : IsStarProjection P) (hR : IsStarProjection R) :
    (1 / 2 : ℝ) • P ≤ peirce11 P R ↔
      peirce11 P R = (1 / 2 : ℝ) • P +
        CFC.sqrt ((1 / 4 : ℝ) • P - conePlus P R * star (conePlus P R)) := by
  have hs : (peirce11 P R - (1 / 2 : ℝ) • P) ^ 2 =
      (1 / 4 : ℝ) • P - conePlus P R * star (conePlus P R) := by
    rw [star_conePlus hP.isSelfAdjoint.star_eq, hR.isSelfAdjoint.star_eq]
    exact upper_block_half_square hP.isIdempotentElem.eq hR.isIdempotentElem.eq
  constructor
  · intro h
    have hr := CFC.sqrt_sq (peirce11 P R - (1 / 2 : ℝ) • P) (sub_nonneg.mpr h)
    rw [hs] at hr
    rw [hr]
    abel
  · intro h
    rw [h]
    exact le_add_of_nonneg_right (CFC.sqrt_nonneg _)

/-- The lower square-root branch is selected exactly by the opposite half-corner condition. -/
theorem lower_block_square_root_iff {P R : A}
    (hP : IsStarProjection P) (hR : IsStarProjection R) :
    peirce00 P R ≤ (1 / 2 : ℝ) • (1 - P) ↔
      peirce00 P R = (1 / 2 : ℝ) • (1 - P) -
        CFC.sqrt ((1 / 4 : ℝ) • (1 - P) - star (conePlus P R) * conePlus P R) := by
  have hs : ((1 / 2 : ℝ) • (1 - P) - peirce00 P R) ^ 2 =
      (1 / 4 : ℝ) • (1 - P) - star (conePlus P R) * conePlus P R := by
    calc
      ((1 / 2 : ℝ) • (1 - P) - peirce00 P R) ^ 2 =
          (peirce00 P R - (1 / 2 : ℝ) • (1 - P)) ^ 2 := by
        rw [← neg_sub (peirce00 P R), neg_sq]
      _ = _ := by
        rw [star_conePlus hP.isSelfAdjoint.star_eq, hR.isSelfAdjoint.star_eq]
        exact lower_block_half_square hP.isIdempotentElem.eq hR.isIdempotentElem.eq
  constructor
  · intro h
    have hr := CFC.sqrt_sq ((1 / 2 : ℝ) • (1 - P) - peirce00 P R) (sub_nonneg.mpr h)
    rw [hs] at hr
    rw [hr]
    abel
  · intro h
    rw [h]
    exact sub_le_self _ (CFC.sqrt_nonneg _)

end FunctionalCalculus

end InfoGeometry.OperatorAlgebra.PeirceProjectionBlocks
