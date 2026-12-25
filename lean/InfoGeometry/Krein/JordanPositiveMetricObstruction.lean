/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Tactic

/-!
# Positive metrics at a Jordan exceptional point

A real two-dimensional Jordan block is self-adjoint for an indefinite
pairing, but not for any positive-definite metric. This finite-dimensional
obstruction clarifies the singular equal-frequency limit in Mannheim's
discussion. It is not a statement about the domain of a quantum field
Hamiltonian or about a particular quantization.
-/

namespace InfoGeometry.Krein.JordanPositiveMetricObstruction

def jordan (l : ℝ) : Matrix (Fin 2) (Fin 2) ℝ := !![l, 1; 0, l]

def nullMetric : Matrix (Fin 2) (Fin 2) ℝ := !![0, 1; 1, 0]

theorem jordan_indefinite_selfAdjoint (l : ℝ) :
    (jordan l).transpose * nullMetric = nullMetric * jordan l := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [jordan, nullMetric, Matrix.mul_apply, Fin.sum_univ_two,
      Matrix.transpose_apply]

theorem nullMetric_det : nullMetric.det = -1 := by
  norm_num [nullMetric, Matrix.det_fin_two]

def jordan0 : Matrix (Fin 2) (Fin 2) ℝ := jordan 0

theorem jordan_nullMetric_noncomm :
    jordan0 * nullMetric ≠ nullMetric * jordan0 := by
  intro h
  have h00 := congrArg (fun m : Matrix (Fin 2) (Fin 2) ℝ => m 0 0) h
  norm_num [jordan0, jordan, nullMetric, Matrix.mul_apply, Fin.sum_univ_two] at h00

/-- Every metric intertwining this Jordan block with its transpose has
zero first diagonal entry. -/
theorem jordan_metric_zero_entry (l : ℝ) (g : Matrix (Fin 2) (Fin 2) ℝ)
    (hg : (jordan l).transpose * g = g * jordan l) : g 0 0 = 0 := by
  have h := congrArg (fun m : Matrix (Fin 2) (Fin 2) ℝ => m 0 1) hg
  simp [jordan, Matrix.mul_apply, Fin.sum_univ_two, Matrix.transpose_apply] at h
  nlinarith only [h]

theorem jordan_no_positive_metric (l : ℝ) :
    ¬ ∃ g : Matrix (Fin 2) (Fin 2) ℝ,
      g.PosDef ∧ (jordan l).transpose * g = g * jordan l := by
  rintro ⟨g, hp, hg⟩
  have hz := jordan_metric_zero_entry l g hg
  have hh : 0 < g 0 0 := hp.diag_pos
  exact (ne_of_gt hh) hz

end InfoGeometry.Krein.JordanPositiveMetricObstruction
