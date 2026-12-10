/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import InfoGeometry.Core.TripotentEigenspaces
import InfoGeometry.OperatorAlgebra.SuperTKKConformalClosure
set_option autoImplicit false

/-!
# Constructive adapter from tripotent eigenspaces to `FiveGrading`

The core eigenspace owner proves the spectral converse, grade-additive Lie
bracket laws, and off-spectrum extinction. This downstream module assembles
those results with the existing coordinate equivalence to construct the
repository's `SuperTKKConformalClosure.FiveGrading` interface.
-/

noncomputable section

namespace InfoGeometry.OperatorAlgebra.TripotentFiveGradingAdapter

open InfoGeometry.Core.TripotentAdjoint
open InfoGeometry.Physics.Algebra

attribute [local instance 100] LieRing.ofAssociativeRing

variable {A : Type*} [Ring A] [Algebra ℝ A]

/-- The native tripotent Peirce ranges, with their proved bracket laws and
coordinate equivalence, form the repository's five-grading interface. The
extremal positive bracket vanishes by off-spectrum extinction at weight `4`.
-/
def tripotentSuperTKKFiveGrading (t : A) (ht : t * t * t = t) :
    SuperTKKConformalClosure.FiveGrading A where
  gNegTwo := fiveGradeRange t .negTwo
  gNegOne := fiveGradeRange t .negOne
  gZero := fiveGradeRange t .zero
  gPosOne := fiveGradeRange t .posOne
  gPosTwo := fiveGradeRange t .posTwo
  decomposition := tripotentFiveGradeLinearEquiv t ht
  decomposition_symm_apply := by
    intro v
    exact tripotentFiveGradeLinearEquiv_symm_apply t ht v
  bracket_neg_one_pos_one := by
    intro X Y hX hY
    exact lie_mem_fiveGradeRange ht (by norm_num [fiveGradeValue]) hX hY
  bracket_zero_zero := by
    intro X Y hX hY
    exact lie_mem_fiveGradeRange ht (by norm_num [fiveGradeValue]) hX hY
  bracket_pos_one_pos_one := by
    intro X Y hX hY
    exact lie_mem_fiveGradeRange ht (by norm_num [fiveGradeValue]) hX hY
  bracket_neg_one_neg_one := by
    intro X Y hX hY
    exact lie_mem_fiveGradeRange ht (by norm_num [fiveGradeValue]) hX hY
  bracket_zero_pos_two := by
    intro X Y hX hY
    exact lie_mem_fiveGradeRange ht (by norm_num [fiveGradeValue]) hX hY
  bracket_zero_neg_two := by
    intro X Y hX hY
    exact lie_mem_fiveGradeRange ht (by norm_num [fiveGradeValue]) hX hY
  bracket_pos_two_pos_two_zero := by
    intro X Y hX hY
    have hx : X ∈ (LieAlgebra.ad ℝ A t).eigenspace (2 : ℝ) := by
      rw [fiveGradeRange_eq_eigenspace ht .posTwo] at hX
      exact hX
    have hy : Y ∈ (LieAlgebra.ad ℝ A t).eigenspace (2 : ℝ) := by
      rw [fiveGradeRange_eq_eigenspace ht .posTwo] at hY
      exact hY
    exact lie_eq_zero_of_weight_not_mem ht hx hy (by
      rintro ⟨k, hk⟩
      cases k <;> norm_num [fiveGradeValue] at hk)

end InfoGeometry.OperatorAlgebra.TripotentFiveGradingAdapter
