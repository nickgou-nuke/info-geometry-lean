/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import Mathlib.Analysis.Real.Sqrt
import InfoGeometry.OperatorAlgebra.NewtonSchulzClineDrazinBridge
import InfoGeometry.Singular.SchulzNormedConvergence
import InfoGeometry.Singular.CoupledInvSqrtNormedConvergence

set_option autoImplicit false

namespace InfoGeometry.Singular.DrazinCoupledWhiteningBridge

open InfoGeometry.OperatorAlgebra.NewtonSchulzClineDrazinBridge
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

section KernelAnnihilationAndConvergence

section AlgebraicBridge

variable {R : Type*} [Ring R] [Algebra ℝ R]

omit [Algebra ℝ R] in
/-- Connecting `NewtonSchulzClineDrazinBridge.drazinProj` and `nilp_pow_eq_zero` (at index `k = 1`)
to kernel annihilation `N * (1 - P) = 0` and `(1 - P) * N = 0` for `P = N * D`. -/
theorem drazin_index1_proj_kernel_annihilation {N D : R} (hD : IsDrazinInverse N D 1) :
    let P := drazinProj N D
    P = N * D ∧ N * (1 - P) = 0 ∧ (1 - P) * N = 0 := by
  intro P
  have hnilp : (N - N * N * D) ^ 1 = 0 := by
    have hpow1 : N ^ (1 + 1) * D = N ^ 1 := by
      simpa [pow_one, pow_two, mul_assoc] using hD.pow_eq_pow_succ_mul.symm
    exact nilp_pow_eq_zero Nat.one_pos hpow1 hD.dad_eq_d hD.comm
  have hNP : N * (1 - P) = 0 := by
    have h1 : N - N * N * D = 0 := by simpa [pow_one] using hnilp
    calc N * (1 - P) = N - N * (N * D) := by dsimp [P, drazinProj]; noncomm_ring
      _ = N - N * N * D := by rw [mul_assoc]
      _ = 0 := h1
  have hPN : (1 - P) * N = 0 := by
    have hmul := drazin_index1_proj_mul_self hD
    calc (1 - P) * N = N - (N * D) * N := by dsimp [P, drazinProj]; noncomm_ring
      _ = N - N := by rw [hmul.1]
      _ = 0 := sub_self N
  exact ⟨rfl, hNP, hPN⟩

omit [Algebra ℝ R] in
/-- Any operator `W` localized to `Range(P)` annihilates `1 - P` on the right (`W * (1 - P) = 0`)
and left (`(1 - P) * W = 0`). -/
theorem kernel_annihilation_of_range_localized {W P : R}
    (hWP : W * P = W) (hPW : P * W = W) :
    W * (1 - P) = 0 ∧ (1 - P) * W = 0 := by
  refine ⟨?_, ?_⟩
  · calc W * (1 - P) = W - W * P := by noncomm_ring
      _ = W - W := by rw [hWP]
      _ = 0 := sub_self W
  · calc (1 - P) * W = W - P * W := by noncomm_ring
      _ = W - W := by rw [hPW]
      _ = 0 := sub_self W

/-- **Finite-Step Coupled Newton–Schulz Kernel Annihilation & Commutation (`W_n (I - P) = 0`):**
For any index-1 Drazin inverse `D` of `N` (`P = N * D`) and scaling `c : ℝ`, every coupled
Newton–Schulz iterate `W_n = √c • (coupledIter (N * D) (c • N) n).2` stays strictly localized
on `Range(P)`, annihilates `1 - P` on both sides (`W_n * (1 - P) = 0` and `(1 - P) * W_n = 0`),
and commutes with `N`. -/
theorem drazin_index1_coupledIter_kernel_annihilation {N D : R}
    (hD : IsDrazinInverse N D 1) (c : ℝ) (n : ℕ) :
    let P := N * D
    let W_n := Real.sqrt c • (coupledIter P (c • N) n).2
    W_n * P = W_n ∧
    P * W_n = W_n ∧
    W_n * (1 - P) = 0 ∧
    (1 - P) * W_n = 0 ∧
    W_n * N = N * W_n := by
  intro P W_n
  have hP := drazin_index1_proj_idem hD
  have hS := drazin_index1_scaled_invariants hD c
  have hinv := coupledIter_invariants hP hS.1 hS.2 n
  have hPZ : P * (coupledIter P (c • N) n).2 = (coupledIter P (c • N) n).2 := hinv.2.1.1
  have hZP : (coupledIter P (c • N) n).2 * P = (coupledIter P (c • N) n).2 := hinv.2.1.2
  have hWP : W_n * P = W_n := by
    dsimp [W_n]
    rw [smul_mul_assoc, hZP]
  have hPW : P * W_n = W_n := by
    dsimp [W_n]
    rw [mul_smul_comm, hPZ]
  have hkern := kernel_annihilation_of_range_localized hWP hPW
  have hcomm : W_n * N = N * W_n := by
    by_cases hc0 : c = 0
    · subst hc0
      simp [W_n]
    · have hZN : (coupledIter P (c • N) n).2 * (c • N) =
          (c • N) * (coupledIter P (c • N) n).2 :=
        hinv.2.2.1.trans hinv.2.2.2.symm
      have hZN' : c • ((coupledIter P (c • N) n).2 * N) =
          c • (N * (coupledIter P (c • N) n).2) := by
        simpa [mul_smul_comm, smul_mul_assoc] using hZN
      have hZN_unscaled : (coupledIter P (c • N) n).2 * N =
          N * (coupledIter P (c • N) n).2 := by
        have h := congrArg (fun z : R => c⁻¹ • z) hZN'
        simpa [smul_smul, hc0] using h
      dsimp [W_n]
      rw [smul_mul_assoc, mul_smul_comm, hZN_unscaled]
  exact ⟨hWP, hPW, hkern.1, hkern.2, hcomm⟩

/-- Pure algebraic recovery: any whitening operator `W` satisfying `W * (1 - P) = 0` and
`W * N * W = P` (`P = N * D`) annihilates the `N`-kernel on `Range(1 - P)` and satisfies
`whitened_hill_wheeler_residual_zero`. -/
theorem drazin_index1_whitening_algebraic_recovery {W H N D y : R} {E : ℝ}
    (hD : IsDrazinInverse N D 1)
    (hWP : W * (N * D) = W) (hPW : (N * D) * W = W)
    (hWNW : W * N * W = N * D)
    (hy : (N * D) * y = y) (hEig : (W * H * W) * y = E • y) :
    W * (1 - N * D) = 0 ∧
    (1 - N * D) * W = 0 ∧
    (1 - N * D) * (W * N * W) = 0 ∧
    W * (H * (W * y) - E • (N * (W * y))) = 0 := by
  have hP := drazin_index1_proj_idem hD
  have hkern := kernel_annihilation_of_range_localized hWP hPW
  have hproj_null : (1 - N * D) * (W * N * W) = 0 := by
    rw [hWNW]
    calc (1 - N * D) * (N * D) = N * D - (N * D) * (N * D) := by noncomm_ring
      _ = 0 := by rw [hP, sub_self]
  exact ⟨hkern.1, hkern.2, hproj_null, whitened_hill_wheeler_residual_zero hWNW hy hEig⟩

end AlgebraicBridge

section NormedLimitBridge

variable {R : Type*} [NormedRing R] [NormedAlgebra ℝ R]

/-- **Coupled Newton–Schulz Kernel Annihilation & Exact Algebraic Convergence (`W N W = P`)**:
Without SVD, whenever the rescaled coupled Newton–Schulz whitening sequence
`W_n = √c • (coupledIter (N * D) (c • N) n).2` converges to a limit `W` under `‖N * D - c • N‖ < 1`
(`0 ≤ c`), the limit `W` satisfies:
1. `W * (1 - N * D) = 0` and `(1 - N * D) * W = 0` (exact kernel annihilation),
2. `W * (N * D) = W` and `(N * D) * W = W` (exact range localization),
3. `W * N * W = N * D` (exact algebraic whitening convergence `W N W = P`),
4. `W * N = N * W` and `W * W = D` (exact index-1 Drazin inverse square-root identity). -/
theorem drazin_index1_whitening_limit_kernel_and_convergence {N D W : R}
    (hD : IsDrazinInverse N D 1) {c : ℝ} (hc : 0 ≤ c)
    (h_contr : ‖N * D - c • N‖ < 1)
    (hW_lim : Filter.Tendsto
      (fun n => Real.sqrt c • (coupledIter (N * D) (c • N) n).2)
      Filter.atTop (nhds W)) :
    W * (1 - N * D) = 0 ∧
    (1 - N * D) * W = 0 ∧
    W * (N * D) = W ∧
    (N * D) * W = W ∧
    W * N * W = N * D ∧
    W * N = N * W ∧
    W * W = D := by
  let P : R := N * D
  let W_seq : ℕ → R := fun n => Real.sqrt c • (coupledIter P (c • N) n).2
  have hkern_seq : ∀ n, W_seq n * (1 - P) = 0 := fun n =>
    (drazin_index1_coupledIter_kernel_annihilation hD c n).2.2.1
  have hkern_seq_L : ∀ n, (1 - P) * W_seq n = 0 := fun n =>
    (drazin_index1_coupledIter_kernel_annihilation hD c n).2.2.2.1
  have hcomm_seq : ∀ n, W_seq n * N = N * W_seq n := fun n =>
    (drazin_index1_coupledIter_kernel_annihilation hD c n).2.2.2.2
  have hW_kern_R : W * (1 - P) = 0 := by
    have hlim1 : Filter.Tendsto (fun n => W_seq n * (1 - P)) Filter.atTop (nhds (W * (1 - P))) :=
      hW_lim.mul tendsto_const_nhds
    have hlim2 : Filter.Tendsto (fun n => W_seq n * (1 - P)) Filter.atTop (nhds (0 : R)) := by
      simpa only [hkern_seq] using tendsto_const_nhds
    exact tendsto_nhds_unique hlim1 hlim2
  have hW_kern_L : (1 - P) * W = 0 := by
    have hlim1 : Filter.Tendsto (fun n => (1 - P) * W_seq n) Filter.atTop (nhds ((1 - P) * W)) :=
      tendsto_const_nhds.mul hW_lim
    have hlim2 : Filter.Tendsto (fun n => (1 - P) * W_seq n) Filter.atTop (nhds (0 : R)) := by
      simpa only [hkern_seq_L] using tendsto_const_nhds
    exact tendsto_nhds_unique hlim1 hlim2
  have hWP : W * P = W := by
    calc W * P = W - W * (1 - P) := by noncomm_ring
      _ = W - 0 := by rw [hW_kern_R]
      _ = W := sub_zero W
  have hPW : P * W = W := by
    calc P * W = W - (1 - P) * W := by noncomm_ring
      _ = W - 0 := by rw [hW_kern_L]
      _ = W := sub_zero W
  have hWNW : W * N * W = P := by
    have hlim1 : Filter.Tendsto (fun n => W_seq n * N * W_seq n) Filter.atTop (nhds (W * N * W)) :=
      (hW_lim.mul tendsto_const_nhds).mul hW_lim
    have hlim2 : Filter.Tendsto (fun n => W_seq n * N * W_seq n) Filter.atTop (nhds P) :=
      drazin_index1_whitening_tendsto hD hc h_contr
    exact tendsto_nhds_unique hlim1 hlim2
  have hWN_comm : W * N = N * W := by
    have hlim1 : Filter.Tendsto (fun n => W_seq n * N) Filter.atTop (nhds (W * N)) :=
      hW_lim.mul tendsto_const_nhds
    have hlim2 : Filter.Tendsto (fun n => N * W_seq n) Filter.atTop (nhds (N * W)) :=
      tendsto_const_nhds.mul hW_lim
    have hlim1' : Filter.Tendsto (fun n => N * W_seq n) Filter.atTop (nhds (W * N)) := by
      simpa only [hcomm_seq] using hlim1
    exact tendsto_nhds_unique hlim1' hlim2
  have hWW : W * W = D := by
    calc W * W = (P * W) * W := by rw [hPW]
      _ = (D * N) * (W * W) := by dsimp [P]; rw [hD.comm]; simp only [mul_assoc]
      _ = D * ((N * W) * W) := by simp only [mul_assoc]
      _ = D * ((W * N) * W) := by rw [← hWN_comm]
      _ = D * (N * D) := by rw [hWNW]
      _ = D * N * D := by rw [← mul_assoc]
      _ = D := hD.dad_eq_d
  exact ⟨hW_kern_R, hW_kern_L, hWP, hPW, hWNW, hWN_comm, hWW⟩

end NormedLimitBridge

end KernelAnnihilationAndConvergence

end InfoGeometry.Singular.DrazinCoupledWhiteningBridge
