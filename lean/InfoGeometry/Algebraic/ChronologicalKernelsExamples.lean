/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import InfoGeometry.Algebraic.ChronologicalKernels
import InfoGeometry.Algebraic.MixedPeirceProjectorsExamples

set_option autoImplicit false

/-!
# Exact real witnesses for chronological reversal

The defect for the documented pair of real 2-by-2 projections is nonzero and
squares to minus the identity. The kernel cancellation statements distinguish
the same ordered cut from the reversed cut for every pair of weights summing
to one. These finite matrices do not assert analytic admissibility.
-/

namespace InfoGeometry.Algebraic.ChronologicalKernels.Examples

open MixedPeirceProjectors MixedPeirceProjectors.Examples

theorem timeWeight_real_diagonal_half (t : ℝ) :
    timeWeight (1 / 2 : ℝ) t t = 1 / 2 := timeWeight_self _ _

theorem timeWeight_real_complement (t s : ℝ) :
    timeWeight (1 / 2 : ℝ) t s + timeWeight (1 / 2 : ℝ) s t = 1 :=
  timeWeight_add_reverse _ (by norm_num) t s

theorem reversal_defect_value :
    mixedProjector firstProjection secondProjection inverseWitness -
      mixedProjector secondProjection firstProjection inverseWitness = !![0, 1; -1, 0] := by
  rw [mixedProjector_value, reversed_mixedProjector_value]
  ext i j
  fin_cases i <;> fin_cases j <;> norm_num

theorem reversal_defect_ne_zero :
    mixedProjector firstProjection secondProjection inverseWitness -
      mixedProjector secondProjection firstProjection inverseWitness ≠ 0 := by
  rw [reversal_defect_value]
  intro h
  have h' := congrArg (fun M : Matrix2 => M 0 1) h
  norm_num at h'

theorem reversal_defect_sq_neg_one :
    (mixedProjector firstProjection secondProjection inverseWitness -
      mixedProjector secondProjection firstProjection inverseWitness) *
    (mixedProjector firstProjection secondProjection inverseWitness -
      mixedProjector secondProjection firstProjection inverseWitness) = -(1 : Matrix2) := by
  rw [reversal_defect_value]
  ext i j
  fin_cases i <;> fin_cases j <;> norm_num [Matrix.mul_apply, Fin.sum_univ_two]

theorem weighted_reversal_fails {a b : ℝ} (hab : a + b = 1) :
    feynman a b (mixedProjector firstProjection secondProjection inverseWitness) (1 : Matrix2) +
      antiFeynman a b (mixedProjector secondProjection firstProjection inverseWitness) 1 ≠
        retarded a 1 + advanced b 1 := by
  intro h
  have heq := (reversal_cancellation_iff hab _ _ (1 : Matrix2) isUnit_one).mp h
  exact reversal_defect_ne_zero (sub_eq_zero.mpr heq)

theorem same_pair_cancellation_holds {a b : ℝ} (hab : a + b = 1) :
    feynman a b (mixedProjector firstProjection secondProjection inverseWitness) (1 : Matrix2) +
      antiFeynman a b (mixedProjector firstProjection secondProjection inverseWitness) 1 =
        retarded a 1 + advanced b 1 :=
  same_pair_sum hab _ _

end InfoGeometry.Algebraic.ChronologicalKernels.Examples
