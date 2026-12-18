/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import Mathlib.Data.Real.Sqrt
import InfoGeometry.Singular.SchulzNormedConvergence
import InfoGeometry.Singular.CoupledInvSqrtNormedConvergence

set_option autoImplicit false

namespace InfoGeometry.Singular.DrazinCoupledWhiteningBridge

open InfoGeometry.Singular.Drazin
open InfoGeometry.Singular.SchulzMoorePenroseDrazin
open InfoGeometry.Singular.SchulzNormedConvergence
open InfoGeometry.Singular.CoupledInvSqrtNormedConvergence

/-!
# End-to-End Bridge: Index-1 Drazin Projector, Coupled Whitening `N^{+1/2}`, and Hill–Wheeler Residuals

Connects the three `InfoGeometry.Singular` lanes into one unified Hill–Wheeler whitening chain:
1. Any index-1 Drazin inverse `D` of `N` induces the idempotent spectral range projector
   `P = N * D` satisfying `P * N = N = N * P` (`drazin_index1_proj_idem`, `drazin_index1_proj_mul_self`).
2. Scaling by `0 ≤ c` (`N_s = c • N`) preserves `P`-localization, so the coupled
   Newton–Schulz whitening iterates `X_n = √c • (coupledIter (N * D) (c • N) n).2`
   obey `X_n * N * X_n = Z_n * (c • N) * Z_n` and converge doubly exponentially to `N * D`
   whenever `‖N * D - c • N‖ < 1` (`drazin_index1_whitening_norm_le`, `drazin_index1_whitening_tendsto`).
3. Any exact whitening limit `X * N * X = P` projects every `P`-supported eigensolution
   `(X * H * X) * y = E • y` (`P * y = y`) into the zero projected Hill–Wheeler residual
   `X * (H * (X * y) - E • (N * (X * y))) = 0` (`whitened_hill_wheeler_residual_zero`).
-/

section IndexOneProjector

variable {R : Type*} [Ring R]

/-- Spectral projector `P = N * D` of an index-1 Drazin inverse is idempotent:
`(N * D) * (N * D) = N * D`. -/
theorem drazin_index1_proj_idem {N D : R} (hD : IsDrazinInverse N D 1) :
    (N * D) * (N * D) = N * D := by
  calc
    (N * D) * (N * D) = N * (D * N * D) := by noncomm_ring
    _ = N * D := by rw [hD.dad_eq_d]

/-- An index-1 Drazin projector `P = N * D` absorbs `N` on both sides:
`(N * D) * N = N` and `N * (N * D) = N`. -/
theorem drazin_index1_proj_mul_self {N D : R} (hD : IsDrazinInverse N D 1) :
    (N * D) * N = N ∧ N * (N * D) = N := by
  have hpow : N = N * (N * D) := by
    have h1 := hD.pow_eq_pow_succ_mul
    simpa [pow_one, pow_two, mul_assoc] using h1
  refine ⟨?_, hpow.symm⟩
  calc
    (N * D) * N = N * (D * N) := by rw [mul_assoc]
    _ = N * (N * D) := by rw [hD.comm]
    _ = N := hpow.symm

end IndexOneProjector

section CoupledBridgeAlgebra

variable {R : Type*} [Ring R] [Algebra ℝ R]

/-- Scaling an index-1 Drazin operator `N` by `c : ℝ` preserves `P = N * D` localization. -/
theorem drazin_index1_scaled_invariants {N D : R} (hD : IsDrazinInverse N D 1) (c : ℝ) :
    (N * D) * (c • N) = c • N ∧ (c • N) * (N * D) = c • N := by
  have hPN := drazin_index1_proj_mul_self hD
  refine ⟨?_, ?_⟩
  · rw [mul_smul_comm, hPN.1]
  · rw [smul_mul_assoc, hPN.2]

/-- Rescaling the coupled inverse-root iterate `Z_n` by `√c` for `0 ≤ c` recovers
the unscaled whitening action on `N`: `(√c • Z_n) * N * (√c • Z_n) = Z_n * (c • N) * Z_n`. -/
theorem drazin_index1_unscaled_whitening_eq (N D : R) {c : ℝ} (hc : 0 ≤ c) (n : ℕ) :
    let Z_n := (coupledIter (N * D) (c • N) n).2
    (Real.sqrt c • Z_n) * N * (Real.sqrt c • Z_n) = Z_n * (c • N) * Z_n := by
  intro Z_n
  calc
    (Real.sqrt c • Z_n) * N * (Real.sqrt c • Z_n)
        = Real.sqrt c • (Z_n * N * (Real.sqrt c • Z_n)) := by rw [smul_mul_assoc, smul_mul_assoc]
    _ = Real.sqrt c • (Real.sqrt c • (Z_n * N * Z_n)) := by rw [mul_smul_comm]
    _ = (Real.sqrt c * Real.sqrt c) • (Z_n * N * Z_n) := by rw [smul_smul]
    _ = c • (Z_n * N * Z_n) := by rw [Real.mul_self_sqrt hc]
    _ = Z_n * (c • N) * Z_n := by rw [mul_smul_comm, smul_mul_assoc]

/-- Projected Hill–Wheeler residual vanishes identically whenever `X` whitens `N`
onto `P` (`X * N * X = P`) and `y` is an eigenvector of `X * H * X` inside `Range(P)`. -/
theorem whitened_hill_wheeler_residual_zero {X H N P y : R} {E : ℝ}
    (hW : X * N * X = P) (hPy : P * y = y) (hEig : (X * H * X) * y = E • y) :
    X * (H * (X * y) - E • (N * (X * y))) = 0 := by
  calc
    X * (H * (X * y) - E • (N * (X * y)))
        = X * (H * (X * y)) - X * (E • (N * (X * y))) := by rw [mul_sub]
    _ = (X * H * X) * y - E • ((X * N * X) * y) := by
          rw [mul_smul_comm, ← mul_assoc X H (X * y), ← mul_assoc (X * H) X y,
            ← mul_assoc X N (X * y), ← mul_assoc (X * N) X y]
    _ = E • y - E • (P * y) := by rw [hEig, hW]
    _ = E • y - E • y := by rw [hPy]
    _ = 0 := sub_self _

end CoupledBridgeAlgebra

section NormedEndToEnd

variable {R : Type*} [NormedRing R] [NormedAlgebra ℝ R]

/-- Quantitative doubly exponential decay of the unscaled Hill–Wheeler whitening residual
`‖N * D - X_n * N * X_n‖ ≤ ‖N * D - c • N‖ ^ (2 ^ n)` for index-1 Drazin inverse `D`. -/
theorem drazin_index1_whitening_norm_le {N D : R}
    (hD : IsDrazinInverse N D 1) {c : ℝ} (hc : 0 ≤ c)
    (h_contr : ‖N * D - c • N‖ < 1) (n : ℕ) :
    ‖N * D - (Real.sqrt c • (coupledIter (N * D) (c • N) n).2) * N *
      (Real.sqrt c • (coupledIter (N * D) (c • N) n).2)‖ ≤
      ‖N * D - c • N‖ ^ (2 ^ n) := by
  have hP := drazin_index1_proj_idem hD
  have hS := drazin_index1_scaled_invariants hD c
  rw [drazin_index1_unscaled_whitening_eq N D hc n]
  exact coupledIter_whitening_norm_le hP hS.1 hS.2 h_contr n

/-- End-to-end convergence of the unscaled GB10 whitening sequence
`X_n = √c • Z_n` to the index-1 Drazin projector `P = N * D` in any normed `ℝ`-algebra. -/
theorem drazin_index1_whitening_tendsto {N D : R}
    (hD : IsDrazinInverse N D 1) {c : ℝ} (hc : 0 ≤ c)
    (h_contr : ‖N * D - c • N‖ < 1) :
    Filter.Tendsto
      (fun n =>
        (Real.sqrt c • (coupledIter (N * D) (c • N) n).2) * N *
          (Real.sqrt c • (coupledIter (N * D) (c • N) n).2))
      Filter.atTop (nhds (N * D)) := by
  have hP := drazin_index1_proj_idem hD
  have hS := drazin_index1_scaled_invariants hD c
  simpa only [drazin_index1_unscaled_whitening_eq N D hc] using
    coupledIter_whitening_tendsto hP hS.1 hS.2 h_contr

end NormedEndToEnd

end InfoGeometry.Singular.DrazinCoupledWhiteningBridge
