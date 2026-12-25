/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import InfoGeometry.TwistedK.CliffordLines
import InfoGeometry.Clifford.SplitQ11

/-!
# Representation of the repository's split Clifford form
The two odd matrices act on the same real plane. Their square and
anticommutator relations give a representation of the owner's Cl(1,1).
-/
namespace InfoGeometry.TwistedK
open InfoGeometry.Clifford

noncomputable def splitAction : (ℝ × ℝ) →ₗ[ℝ] PlaneEnd :=
  (LinearMap.fst ℝ ℝ ℝ).smulRight oddPositive +
    (LinearMap.snd ℝ ℝ ℝ).smulRight oddNegative

theorem splitAction_apply (v : ℝ × ℝ) :
    splitAction v = v.1 • oddPositive + v.2 • oddNegative := rfl

theorem splitAction_sq (v : ℝ × ℝ) :
    splitAction v * splitAction v =
      (algebraMap ℝ PlaneEnd) (splitQ11 v) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [splitAction_apply, oddPositive, oddNegative, splitQ11_apply,
      Matrix.mul_apply, Fin.sum_univ_two, Algebra.algebraMap_eq_smul_one,
      ] <;> ring

noncomputable def splitCliffordRepresentation :
    CliffordAlgebra splitQ11 →ₐ[ℝ] PlaneEnd :=
  (CliffordAlgebra.lift splitQ11) ⟨splitAction, splitAction_sq⟩

theorem splitCliffordRepresentation_ι (v : ℝ × ℝ) :
    splitCliffordRepresentation (CliffordAlgebra.ι splitQ11 v) =
      v.1 • oddPositive + v.2 • oddNegative := by
  exact (CliffordAlgebra.lift_ι_apply splitAction splitAction_sq v).trans
    (splitAction_apply v)

end InfoGeometry.TwistedK
