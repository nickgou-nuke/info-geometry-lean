/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import InfoGeometry.Algebra.PotapovGinzburg
import InfoGeometry.OperatorAlgebra.PeirceMoebiusCocycle
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order

/-!
# Bi-contractive PG charts in a unital C⋆-algebra

Both signed-metric inequalities are used to construct the chart denominator
as a native unit. The proof uses two positive Gram elements of the padded
Peirce corner, so it remains valid without finite dimensionality or direct
finiteness. On the denominator-unit domain the algebraic defect sandwich is exact.
The first inequality makes that defect positive and proves norm contraction.
-/

namespace InfoGeometry.OperatorAlgebra.PotapovGinzburgCStar

open InfoGeometry.Core.PeirceDecomposition
open InfoGeometry.Algebra.PotapovGinzburg

noncomputable section

section StarRing

variable {A : Type*} [Ring A] [StarRing A]

/-- The existing Peirce fundamental symmetry, with the `p - q` convention. -/
abbrev fundamental (p : A) : A := PeirceSpine.invS p

omit [StarRing A] in
theorem fundamental_complement (p : A) :
    fundamental (complementIdempotent p) = -fundamental p := by
  simp only [fundamental, PeirceSpine.invS, complementIdempotent]
  noncomm_ring

/-- Compression of the first signed defect, including the positive cross term. -/
theorem compressed_right_defect (p w : A) (hp : IsStarProjection p) :
    complementIdempotent p * (fundamental p - star w * fundamental p * w) *
        complementIdempotent p =
      star (component00 p w) * component00 p w - complementIdempotent p -
        star (component10 p w) * component10 p w := by
  have hp2 : p * p = p := hp.isIdempotentElem
  have hps : star p = p := hp.isSelfAdjoint
  simp only [fundamental, PeirceSpine.invS, component00, component10,
    complementIdempotent, star_mul, star_sub, star_one, hps]
  noncomm_ring [hp2]

/-- Compression of the second signed defect is needed independently. -/
theorem compressed_left_defect (p w : A) (hp : IsStarProjection p) :
    complementIdempotent p * (fundamental p - w * fundamental p * star w) *
        complementIdempotent p =
      component00 p w * star (component00 p w) - complementIdempotent p -
        component01 p w * star (component01 p w) := by
  simpa only [star_star, component00, component01, component10, star_mul,
    complementIdempotent_star p hp.isSelfAdjoint.star_eq, hp.isSelfAdjoint.star_eq,
    mul_assoc] using compressed_right_defect p (star w) hp

theorem padded_star_mul (p w : A) (hp : IsStarProjection p) :
    star (p + component00 p w) * (p + component00 p w) =
      p + star (component00 p w) * component00 p w := by
  have hp2 : p * p = p := hp.isIdempotentElem
  have hps : star p = p := hp.isSelfAdjoint
  have hpd : p * component00 p w = 0 := by
    simp only [component00, ← mul_assoc, idempotent_mul_complement p hp2, zero_mul]
  have hdp : component00 p w * p = 0 := by
    rw [component00, mul_assoc, complement_mul_idempotent p hp2, mul_zero]
  have hsdp : star (component00 p w) * p = 0 := by
    simpa only [star_mul, hps, star_zero] using congrArg star hpd
  simp only [star_add, hps, add_mul, mul_add, hp2, hpd, hsdp, add_zero, zero_add]

theorem padded_mul_star (p w : A) (hp : IsStarProjection p) :
    (p + component00 p w) * star (p + component00 p w) =
      p + component00 p w * star (component00 p w) := by
  have hp2 : p * p = p := hp.isIdempotentElem
  have hps : star p = p := hp.isSelfAdjoint
  have hdp : component00 p w * p = 0 := by
    rw [component00, mul_assoc, complement_mul_idempotent p hp2, mul_zero]
  have hpsd : p * star (component00 p w) = 0 := by
    simpa only [star_mul, hps, star_zero] using congrArg star hdp
  simp only [star_add, hps, add_mul, mul_add, hp2, hdp, hpsd, add_zero, zero_add]

/-- The algebraic PG Gram identity, in the original multiplication order. -/
theorem denominator_gram_sub_numerator_gram (p w : A) (hp : IsStarProjection p) :
    star (denominator p w) * denominator p w -
      star (numerator p w) * numerator p w =
        fundamental p - star w * fundamental p * w := by
  have hp2 : p * p = p := hp.isIdempotentElem
  have hps : star p = p := hp.isSelfAdjoint
  simp only [denominator, numerator, fundamental, PeirceSpine.invS,
    complementIdempotent, star_add, star_mul, star_sub, star_one, hps]
  noncomm_ring [hp2]

/-- Exact right defect of a chart with a certified denominator inverse. -/
theorem transform_right_defect (p w : A) (hp : IsStarProjection p)
    (hD : IsUnit (denominator p w)) :
    1 - star (transform p w hD) * transform p w hD =
      star (↑(hD.unit⁻¹) : A) *
        (fundamental p - star w * fundamental p * w) * (↑(hD.unit⁻¹) : A) := by
  rw [← denominator_gram_sub_numerator_gram p w hp]
  have hid : star (↑(hD.unit⁻¹) : A) * star (denominator p w) = 1 := by
    simpa only [star_mul, star_one] using congrArg star (denominator_mul_inverse p w hD)
  simp only [mul_sub, sub_mul, transform, star_mul]
  simp only [← mul_assoc, hid, one_mul]
  rw [denominator_mul_inverse p w hD]

end StarRing

section Order

variable {A : Type*} [Ring A] [StarRing A] [PartialOrder A] [StarOrderedRing A]

/-- Both order defects, kept separate to retain the infinite-dimensional domain condition. -/
def BiContractive (p w : A) : Prop :=
  star w * fundamental p * w ≤ fundamental p ∧
    w * fundamental p * star w ≤ fundamental p

/-- The sign-reversed inequalities used for the complementary PG chart. -/
def BiExpansive (p w : A) : Prop :=
  fundamental p ≤ star w * fundamental p * w ∧
    fundamental p ≤ w * fundamental p * star w

theorem biExpansive_iff_complement_biContractive (p w : A) :
    BiExpansive p w ↔ BiContractive (complementIdempotent p) w := by
  simp only [BiExpansive, BiContractive, fundamental_complement, mul_neg,
    neg_mul, neg_le_neg_iff]

theorem corner_star_mul_lower_bound (p w : A) (hp : IsStarProjection p)
    (h : star w * fundamental p * w ≤ fundamental p) :
    complementIdempotent p + star (component10 p w) * component10 p w ≤
      star (component00 p w) * component00 p w := by
  have hcomp := star_left_conjugate_nonneg (sub_nonneg.mpr h) (complementIdempotent p)
  rw [complementIdempotent_star p hp.isSelfAdjoint.star_eq,
    compressed_right_defect p w hp] at hcomp
  exact (le_sub_iff_add_le'.mp (sub_nonneg.mp hcomp))

theorem corner_mul_star_lower_bound (p w : A) (hp : IsStarProjection p)
    (h : w * fundamental p * star w ≤ fundamental p) :
    complementIdempotent p + component01 p w * star (component01 p w) ≤
      component00 p w * star (component00 p w) := by
  have hcomp := star_left_conjugate_nonneg (sub_nonneg.mpr h) (complementIdempotent p)
  rw [complementIdempotent_star p hp.isSelfAdjoint.star_eq,
    compressed_left_defect p w hp] at hcomp
  exact (le_sub_iff_add_le'.mp (sub_nonneg.mp hcomp))

theorem padded_gram_lower_bounds (p w : A) (hp : IsStarProjection p)
    (h : BiContractive p w) :
    1 ≤ star (p + component00 p w) * (p + component00 p w) ∧
      1 ≤ (p + component00 p w) * star (p + component00 p w) := by
  have hr : complementIdempotent p ≤ star (component00 p w) * component00 p w :=
    (le_add_of_nonneg_right (star_mul_self_nonneg _)).trans
      (corner_star_mul_lower_bound p w hp h.1)
  have hl : complementIdempotent p ≤ component00 p w * star (component00 p w) :=
    (le_add_of_nonneg_right (mul_star_self_nonneg _)).trans
      (corner_mul_star_lower_bound p w hp h.2)
  constructor
  · rw [padded_star_mul p w hp, ← add_complementIdempotent p]
    exact add_le_add (le_refl p) hr
  · rw [padded_mul_star p w hp, ← add_complementIdempotent p]
    exact add_le_add (le_refl p) hl

theorem transform_star_mul_le_one (p w : A) (hp : IsStarProjection p)
    (hD : IsUnit (denominator p w))
    (h : star w * fundamental p * w ≤ fundamental p) :
    star (transform p w hD) * transform p w hD ≤ 1 := by
  apply sub_nonneg.mp
  rw [transform_right_defect p w hp hD]
  exact star_left_conjugate_nonneg (sub_nonneg.mpr h) _

end Order

section CStar

variable {A : Type*} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]

/-- Two coercive Gram elements give a two-sided unit without a direct-finiteness assumption. -/
theorem isUnit_of_gram_lower_bounds (t : A)
    (hr : 1 ≤ star t * t) (hl : 1 ≤ t * star t) : IsUnit t := by
  have hright : IsUnit (t * star t) := CStarAlgebra.isUnit_of_le 1 hl
  have hleft : IsUnit (star t * t) := CStarAlgebra.isUnit_of_le 1 hr
  apply isUnit_iff_exists_and_exists.mpr
  constructor
  · refine ⟨star t * (↑(hright.unit⁻¹) : A), ?_⟩
    rw [← mul_assoc]
    simpa only [hright.unit_spec] using Units.mul_inv hright.unit
  · refine ⟨(↑(hleft.unit⁻¹) : A) * star t, ?_⟩
    rw [mul_assoc]
    simpa only [hleft.unit_spec] using Units.inv_mul hleft.unit

/-- Automatic denominator-unit theorem for arbitrary unital C⋆-algebras. -/
theorem isUnit_denominator_of_biContractive (p w : A) (hp : IsStarProjection p)
    (h : BiContractive p w) : IsUnit (denominator p w) := by
  obtain ⟨hr, hl⟩ := padded_gram_lower_bounds p w hp h
  exact isUnit_denominator_of_padded p w hp.isIdempotentElem
    (isUnit_of_gram_lower_bounds _ hr hl)

theorem norm_transform_le_one (p w : A) (hp : IsStarProjection p)
    (hD : IsUnit (denominator p w))
    (h : star w * fundamental p * w ≤ fundamental p) :
    ‖transform p w hD‖ ≤ 1 := by
  have hn := (CStarAlgebra.norm_le_one_iff_of_nonneg
    (star (transform p w hD) * transform p w hD) (star_mul_self_nonneg _)).2
      (transform_star_mul_le_one p w hp hD h)
  rw [CStarRing.norm_star_mul_self] at hn
  nlinarith [norm_nonneg (transform p w hD)]

theorem transform_mul_star_le_one (p w : A) (hp : IsStarProjection p)
    (hD : IsUnit (denominator p w))
    (h : star w * fundamental p * w ≤ fundamental p) :
    transform p w hD * star (transform p w hD) ≤ 1 := by
  apply (CStarAlgebra.norm_le_one_iff_of_nonneg _ (mul_star_self_nonneg _)).1
  rw [CStarRing.norm_self_mul_star]
  have hn := norm_transform_le_one p w hp hD h
  nlinarith [norm_nonneg (transform p w hD)]

/-- Expansion uses the complementary chart and never asks for an inverse of `w`. -/
theorem isUnit_numerator_of_biExpansive (p w : A) (hp : IsStarProjection p)
    (h : BiExpansive p w) : IsUnit (numerator p w) := by
  have hQ : IsStarProjection (complementIdempotent p) := hp.one_sub
  simpa only [denominator_complement] using
    isUnit_denominator_of_biContractive (complementIdempotent p) w hQ
      ((biExpansive_iff_complement_biContractive p w).1 h)

/-- Pointwise complementary-chart contraction, including singular input operators. -/
theorem norm_complement_transform_le_one (p w : A) (hp : IsStarProjection p)
    (h : BiExpansive p w) :
    ‖transform (complementIdempotent p) w
      (isUnit_denominator_complement p w (isUnit_numerator_of_biExpansive p w hp h))‖ ≤ 1 :=
  norm_transform_le_one (complementIdempotent p) w hp.one_sub _
    ((biExpansive_iff_complement_biContractive p w).1 h).1

end CStar
end

end InfoGeometry.OperatorAlgebra.PotapovGinzburgCStar
