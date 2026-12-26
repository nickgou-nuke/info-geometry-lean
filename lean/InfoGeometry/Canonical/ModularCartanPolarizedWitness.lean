/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/

import InfoGeometry.Canonical.ModularCartanHodgePeirce

set_option autoImplicit false
noncomputable section
namespace InfoGeometry.Canonical.ModularCartanPolarizedWitness
open Matrix ModularCartanHodgePeirce SouriauMaurerCartanQuantization

abbrev M := Matrix (Fin 3) (Fin 3) ℝ
def W : M := !![2,0,0; 0,3,0; 0,0,5]
def P : M := !![1,0,0; 0,1,0; 0,0,0]
def A : M := !![0,0,-5; 0,0,0; 2,0,0]
def B : M := !![0,0,0; 0,0,-5; 0,3,0]
def J : M := !![0,-1,0; 1,0,0; 0,0,0]
def F : M := !![0,15,0; -10,0,0; 0,0,0]

/-- The polarized curvature data is genuinely noncommutative: the Peirce
projector and the first tangent generator do not commute. -/
theorem P_A_noncommute : P * A ≠ A * P := by
  intro h
  have hentry := congrArg (fun X : M => X 0 2) h
  norm_num [P, A, Matrix.mul_apply, Fin.sum_univ_succ] at hentry

theorem P_idempotent : P*P=P := by
  ext i j
  fin_cases i <;> fin_cases j <;> norm_num [P,Matrix.mul_apply,Fin.sum_univ_succ]

theorem W_symm : Wᵀ=W := by
  ext i j
  fin_cases i <;> fin_cases j <;> norm_num [W]

theorem P_metric : MetricSelfAdjoint W P := by
  unfold MetricSelfAdjoint
  ext i j
  fin_cases i <;> fin_cases j <;> norm_num [P,W,Matrix.mul_apply,Fin.sum_univ_succ]

theorem A_metric : MetricSkew W A := by
  unfold MetricSkew
  ext i j
  fin_cases i <;> fin_cases j <;> norm_num [A,W,Matrix.mul_apply,Fin.sum_univ_succ]

theorem B_metric : MetricSkew W B := by
  unfold MetricSkew
  ext i j
  fin_cases i <;> fin_cases j <;> norm_num [B,W,Matrix.mul_apply,Fin.sum_univ_succ]

theorem curvature_eq : compressedCurvature P A B=F := by
  rw [peirce_curvature P A B P_idempotent]
  ext i j
  fin_cases i <;> fin_cases j <;>
    (simp [P, A, B, F, Matrix.mul_apply, Matrix.sub_apply, Matrix.one_apply,
      Matrix.vecMul, dotProduct, Fin.sum_univ_three]; try norm_num)

theorem ordinary_trace_zero : (W*compressedCurvature P A B).trace=0 :=
  metric_curvature_trace_zero W P A B P_idempotent W_symm P_metric A_metric B_metric

theorem polarized_trace_nonzero : (J*W*compressedCurvature P A B).trace=60 := by
  rw [curvature_eq]
  norm_num [Matrix.trace,Matrix.diag_apply,J,W,F,Matrix.mul_apply,Fin.sum_univ_succ]

end InfoGeometry.Canonical.ModularCartanPolarizedWitness
end
