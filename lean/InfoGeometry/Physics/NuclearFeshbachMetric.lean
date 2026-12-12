/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import InfoGeometry.Physics.NuclearFeshbachResponseDeriv
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.Calculus.Deriv.Basic

/-!
# Hilbert Feshbach Metric `G(E) = P - A'(E) = W(E)† W(E)`

Over any complete real inner-product space `H` with orthogonal self-adjoint
model projection `P` (`P * P = P`, `P† = P`) and self-adjoint Hamiltonian
`H_op` (`H_op† = H_op`), connects the analytic derivative `A'(E)` from
`NuclearFeshbachResponseDeriv` to the Hilbert reconstruction Gram operator:

1. `feshbachMetric P H_op E := P - deriv (effective P H_op) E`.
2. `adjoint_response`: self-adjointness `(response P H_op E)† = response P H_op E`
   at every regular energy `E` via `cornerInverse_unique`.
3. `gram_eq`: **`G(E) = W(E)† * W(E)`** where `W(E) = wave P H_op E`.
4. `metric_sq` & `wave_pythagoras`:
   `⟪x, G(E) x⟫_ℝ = ‖W(E) x‖^2 = ‖P x‖^2 + ‖R(E) H_op P x‖^2`,
   proving positivity (`metric_nonneg`, `metric_pos_of_wave_ne_zero`) and
   strict metric inflation `‖P x‖^2 < ⟪x, G(E) x⟫_ℝ` whenever the omitted-channel
   excursion `(response P H_op E * H_op * P) x` is nonzero.
-/

noncomputable section

namespace InfoGeometry.Physics.NuclearFeshbachMetric

open ContinuousLinearMap
open scoped RealInnerProductSpace
open InfoGeometry.Physics.NuclearFeshbachResponseDeriv
open InfoGeometry.Physics.NuclearFeshbachSymmetry

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- Analytic Feshbach energy-response metric `G(E) = P - d/dE A(E)`. -/
def feshbachMetric (P H_op : H →L[ℝ] H) (E : ℝ) : H →L[ℝ] H :=
  P - deriv (effective P H_op) E

theorem proj_mul_response (P H_op : H →L[ℝ] H) (E : ℝ) (hP : P * P = P) :
    P * response P H_op E = 0 := by
  have hPQ : P * (1 - P) = 0 := by
    calc
      P * (1 - P) = P - P * P := by noncomm_ring
      _ = 0 := by rw [hP, sub_self]
  calc
    P * response P H_op E = P * ((1 - P) * response P H_op E) := by
      rw [response_complement_mul P H_op E hP]
    _ = (P * (1 - P)) * response P H_op E := by rw [mul_assoc]
    _ = 0 := by rw [hPQ, zero_mul]

theorem response_mul_proj (P H_op : H →L[ℝ] H) (E : ℝ) (hP : P * P = P) :
    response P H_op E * P = 0 := by
  have hQP : (1 - P) * P = 0 := by
    calc
      (1 - P) * P = P - P * P := by noncomm_ring
      _ = 0 := by rw [hP, sub_self]
  calc
    response P H_op E * P = (response P H_op E * (1 - P)) * P := by
      rw [response_mul_complement P H_op E hP]
    _ = response P H_op E * ((1 - P) * P) := by rw [mul_assoc]
    _ = 0 := by rw [hQP, mul_zero]

variable [CompleteSpace H]

theorem adjoint_block (P H_op : H →L[ℝ] H) (E : ℝ)
    (hP_adj : adjoint P = P) (hH_adj : adjoint H_op = H_op) :
    adjoint (block P H_op E) = block P H_op E := by
  have hAdjMul : ∀ A B : H →L[ℝ] H, adjoint (A * B) = adjoint B * adjoint A := fun A B =>
    ContinuousLinearMap.adjoint_comp A B
  have hQ_adj : adjoint (1 - P) = 1 - P := by
    rw [map_sub, ContinuousLinearMap.adjoint_one, hP_adj]
  dsimp [block]
  rw [map_sub, map_smul, hAdjMul, hAdjMul, hQ_adj, hH_adj, mul_assoc]

/-- Self-adjointness of the zero-extended complementary resolvent `adjoint (R(E)) = R(E)` at every
regular real energy `E`. -/
theorem adjoint_response (P H_op : H →L[ℝ] H) (E : ℝ)
    (hP : P * P = P) (hP_adj : adjoint P = P) (hH_adj : adjoint H_op = H_op)
    (hE : IsUnit (unitLift P H_op E)) :
    adjoint (response P H_op E) = response P H_op E := by
  have hQ_adj : adjoint (1 - P) = 1 - P := by
    simp only [map_sub, ContinuousLinearMap.adjoint_one, hP_adj]
  have hD_adj : adjoint (block P H_op E) = block P H_op E := adjoint_block P H_op E hP_adj hH_adj
  have hQR := response_complement_mul P H_op E hP
  have hDR := denominator_mul_response P H_op E hP hE
  have hAdjR : ∀ A B : H →L[ℝ] H, adjoint (A * B) = adjoint B * adjoint A := by
    intro A B
    change adjoint (A ∘L B) = adjoint B ∘L adjoint A
    exact ContinuousLinearMap.adjoint_comp A B
  refine cornerInverse_unique (1 - P) (block P H_op E) (adjoint (response P H_op E))
    (response P H_op E) ?_ hQR ?_ hDR
  · have h := congrArg ContinuousLinearMap.adjoint hQR
    rw [hAdjR, hQ_adj] at h
    exact h
  · have h := congrArg ContinuousLinearMap.adjoint hDR
    rw [hAdjR, hD_adj, hQ_adj] at h
    exact h

/-- **Feshbach Metric-Gram Identity (`G(E) = W(E)† * W(E)`):**
At every regular energy `E`, the metric tensor `P - A'(E)` obtained from differentiating
the effective Hamiltonian equals the Hilbert reconstruction Gram operator `W(E)† W(E)`. -/
theorem gram_eq (P H_op : H →L[ℝ] H) (E : ℝ)
    (hP : P * P = P) (hP_adj : adjoint P = P) (hH_adj : adjoint H_op = H_op)
    (hE : IsUnit (unitLift P H_op E)) :
    feshbachMetric P H_op E = adjoint (wave P H_op E) * wave P H_op E := by
  have hDeriv : deriv (effective P H_op) E =
      -(P * H_op * response P H_op E * response P H_op E * H_op * P) :=
    (effective_hasDerivAt P H_op hP hE).deriv
  have hR_adj : adjoint (response P H_op E) = response P H_op E :=
    adjoint_response P H_op E hP hP_adj hH_adj hE
  have hAdjMul : ∀ A B : H →L[ℝ] H, adjoint (A * B) = adjoint B * adjoint A := fun A B =>
    ContinuousLinearMap.adjoint_comp A B
  let L : H →L[ℝ] H := response P H_op E * H_op * P
  have hL_adj : adjoint L = P * H_op * response P H_op E := by
    dsimp [L]
    rw [hAdjMul, hAdjMul, hP_adj, hH_adj, hR_adj, mul_assoc]
  have hPL : P * L = 0 := by
    dsimp [L]
    calc
      P * (response P H_op E * H_op * P) = (P * response P H_op E) * H_op * P := by noncomm_ring
      _ = 0 := by rw [proj_mul_response P H_op E hP]; noncomm_ring
  have hLadjP : adjoint L * P = 0 := by
    rw [hL_adj]
    calc
      P * H_op * response P H_op E * P = P * H_op * (response P H_op E * P) := by noncomm_ring
      _ = 0 := by rw [response_mul_proj P H_op E hP]; noncomm_ring
  have hW : wave P H_op E = P + L := rfl
  have hW_adj : adjoint (wave P H_op E) = P + adjoint L := by
    rw [hW, map_add, hP_adj]
  calc
    feshbachMetric P H_op E = P - deriv (effective P H_op) E := rfl
    _ = P + P * H_op * response P H_op E * response P H_op E * H_op * P := by
          rw [hDeriv, sub_neg_eq_add]
    _ = P + adjoint L * L := by
          rw [hL_adj]
          dsimp [L]
          noncomm_ring
    _ = P * P + P * L + adjoint L * P + adjoint L * L := by
          rw [hP, hPL, hLadjP, add_zero, add_zero]
    _ = (P + adjoint L) * (P + L) := by noncomm_ring
    _ = adjoint (wave P H_op E) * wave P H_op E := by rw [← hW, ← hW_adj]

/-- Quadratic-form identity: `inner ℝ x (G(E) x) = ‖W(E) x‖^2`. -/
theorem metric_sq (P H_op : H →L[ℝ] H) (E : ℝ)
    (hP : P * P = P) (hP_adj : adjoint P = P) (hH_adj : adjoint H_op = H_op)
    (hE : IsUnit (unitLift P H_op E)) (x : H) :
    inner ℝ x (feshbachMetric P H_op E x) = ‖wave P H_op E x‖ ^ 2 := by
  rw [gram_eq P H_op E hP hP_adj hH_adj hE]
  simpa [ContinuousLinearMap.mul_def] using
    (ContinuousLinearMap.apply_norm_sq_eq_inner_adjoint_right (wave P H_op E) x).symm

/-- Non-negativity of the Feshbach metric `0 ≤ inner ℝ x (G(E) x)`. -/
theorem metric_nonneg (P H_op : H →L[ℝ] H) (E : ℝ)
    (hP : P * P = P) (hP_adj : adjoint P = P) (hH_adj : adjoint H_op = H_op)
    (hE : IsUnit (unitLift P H_op E)) (x : H) :
    0 ≤ inner ℝ x (feshbachMetric P H_op E x) := by
  rw [metric_sq P H_op E hP hP_adj hH_adj hE x]
  exact sq_nonneg _

/-- **Pythagorean Omitted-Weight Split:**
The reconstructed state squared norm splits orthogonally as
`‖W(E) x‖^2 = ‖P x‖^2 + ‖R(E) H_op P x‖^2`. -/
theorem wave_pythagoras (P H_op : H →L[ℝ] H) (E : ℝ)
    (hP : P * P = P) (hP_adj : adjoint P = P) (x : H) :
    ‖wave P H_op E x‖ ^ 2 = ‖P x‖ ^ 2 + ‖(response P H_op E * H_op * P) x‖ ^ 2 := by
  have hWave : wave P H_op E x = P x + (response P H_op E * H_op * P) x := rfl
  have hOrth : inner ℝ (P x) ((response P H_op E * H_op * P) x) = 0 := by
    calc
      inner ℝ (P x) ((response P H_op E * H_op * P) x)
          = inner ℝ x ((adjoint P) ((response P H_op E * H_op * P) x)) := by
              rw [← ContinuousLinearMap.adjoint_inner_right]
      _ = inner ℝ x ((P * response P H_op E * H_op * P) x) := by
            rw [hP_adj]
            simp [ContinuousLinearMap.mul_def]
      _ = 0 := by
            rw [proj_mul_response P H_op E hP, zero_mul, zero_mul, zero_apply, inner_zero_right]
  rw [hWave, norm_add_sq_real, hOrth, mul_zero, add_zero]

theorem metric_ge_model_sq (P H_op : H →L[ℝ] H) (E : ℝ)
    (hP : P * P = P) (hP_adj : adjoint P = P) (hH_adj : adjoint H_op = H_op)
    (hE : IsUnit (unitLift P H_op E)) (x : H) :
    ‖P x‖ ^ 2 ≤ inner ℝ x (feshbachMetric P H_op E x) := by
  rw [metric_sq P H_op E hP hP_adj hH_adj hE x, wave_pythagoras P H_op E hP hP_adj x]
  exact le_add_of_nonneg_right (sq_nonneg _)

/-- Strict inflation of the Feshbach metric over the model norm whenever the omitted-space
admixture `(R(E) H_op P) x` is nonzero. -/
theorem metric_strict_gt_model (P H_op : H →L[ℝ] H) (E : ℝ)
    (hP : P * P = P) (hP_adj : adjoint P = P) (hH_adj : adjoint H_op = H_op)
    (hE : IsUnit (unitLift P H_op E)) {x : H}
    (hExcursion : (response P H_op E * H_op * P) x ≠ 0) :
    ‖P x‖ ^ 2 < inner ℝ x (feshbachMetric P H_op E x) := by
  rw [metric_sq P H_op E hP hP_adj hH_adj hE x, wave_pythagoras P H_op E hP hP_adj x]
  exact lt_add_of_pos_right _ (sq_pos_of_ne_zero (norm_ne_zero_iff.mpr hExcursion))

theorem metric_pos_of_wave_ne_zero (P H_op : H →L[ℝ] H) (E : ℝ)
    (hP : P * P = P) (hP_adj : adjoint P = P) (hH_adj : adjoint H_op = H_op)
    (hE : IsUnit (unitLift P H_op E)) {x : H} (hx : wave P H_op E x ≠ 0) :
    0 < inner ℝ x (feshbachMetric P H_op E x) := by
  rw [metric_sq P H_op E hP hP_adj hH_adj hE x]
  exact sq_pos_of_ne_zero (norm_ne_zero_iff.mpr hx)

/-- Re-exports the concrete bounded-operator non-commutativity witness on `EuclideanSpace ℝ (Fin 2)`. -/
theorem exists_noncomm_metric_carrier :
    ∃ A B : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2), A * B ≠ B * A :=
  exists_noncomm_clm2

end InfoGeometry.Physics.NuclearFeshbachMetric
