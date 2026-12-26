/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/

import InfoGeometry.Canonical.ModularCartanKreinPolarizationEquivariantChernWeilIndex
import InfoGeometry.Canonical.ModularCartanPolarizedWitness

set_option autoImplicit false
noncomputable section
namespace InfoGeometry.Canonical.CartanKreinPointwiseWitness
open Matrix ModularCartanPolarizedWitness ModularCartanKreinMetric
open ModularCartanHodgePeirce SouriauMaurerCartanQuantization

/-- The nonzero curvature from the previous Cartan example has
positive quadratic trace energy, although its ordinary weighted trace
is identically zero. -/
def w : Fin 3 → ℝ := ![2,3,5]

theorem w_pos (i : Fin 3) : 0<w i := by
  fin_cases i <;> norm_num [w]

theorem diag_w : diagonal w=W := by
  ext i j
  fin_cases i <;> fin_cases j <;> norm_num [w,W,Matrix.diagonal_apply]

theorem F_metric_skew : MetricSkew (diagonal w) F := by
  rw [diag_w,← curvature_eq]
  exact metric_curvature_skew W P A B P_idempotent W_symm P_metric A_metric B_metric

theorem square_trace_value : -(F*F).trace=300 := by
  norm_num [F,Matrix.trace,Matrix.diag_apply,Matrix.mul_apply,Fin.sum_univ_succ]

theorem positive_curvature_energy : kreinGram w F F=300 := by
  rw [skew_square_energy w w_pos F F_metric_skew,square_trace_value]

theorem trace_energy_contrast :
    (W*compressedCurvature P A B).trace=0 ∧
    kreinGram w (compressedCurvature P A B) (compressedCurvature P A B)=300 := by
  exact ⟨ordinary_trace_zero,by rw [curvature_eq,positive_curvature_energy]⟩

end InfoGeometry.Canonical.CartanKreinPointwiseWitness
end
