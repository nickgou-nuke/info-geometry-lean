/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import InfoGeometry.Analysis.LogDetSelfConcordantBarrier
import InfoGeometry.Analysis.PositiveMatrixDikin
import InfoGeometry.Canonical.ExponentialRemainderBregman
import InfoGeometry.Canonical.ParaKahlerDikinKMS
import InfoGeometry.Physics.MadelungArnoldGrassmannMetriplecticBridge
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NoncommRing
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

set_option autoImplicit false

/-!
# Self-Concordant Operator-Form Barriers, Exponential Remainder Around `I`, and Para-Kähler Dikin Flow

Connects `InfoGeometry.Analysis.PositiveMatrixDikin`,
`InfoGeometry.Canonical.ExponentialRemainderBregman`,
`InfoGeometry.Canonical.ParaKahlerDikinKMS`, and
`InfoGeometry.Physics.MadelungArnoldGrassmannMetriplecticBridge` into a unified singularity-preventing
gradient-flow formalism:

1. **`OperatorExpRemainderAndNesterovBarrier`**:
   - Defines `spectralExpRemainder hH = ∑ i, (exp(λ_i) - 1 - λ_i)` for Hermitian `H`, proving
     non-negativity and exact zero characterization `∀ i, λ_i = 0`.
   - Proves non-negativity of Nesterov's auxiliary barrier functions
     `nesterovOmega t = t - log(1 + t)` (`t > -1`) and `nesterovOmegaStar t = -t - log(1 - t)` (`t < 1`).
2. **`DoubledParaKahlerDikinConfinement`**:
   - Over the full noncommuting positive-cone interval `0 < R < I` in `Matrix n n ℂ`, defines
     the doubled Para-Kähler Dikin metric `traceQuadratic R H + traceQuadratic (1 - R) H` and
     cubic tensor `traceCubic R H - traceCubic (1 - R) H`.
   - Proves **double-cone singularity prevention**: every step inside the Para-Kähler Dikin
     unit ball (`paraKahlerDikinMetric R H < 1`) keeps both `R + H > 0` and `1 - (R + H) > 0`.
   - Proves **unconditional damped natural-gradient confinement**: the damped step
     `step = (1 / (1 + λ)) • Δ` (`λ = √(paraKahlerDikinMetric R Δ)`) satisfies
     `paraKahlerDikinMetric R step < 1` and strictly remains inside `0 < R + step < 1`.
   - Proves the **doubled cubic self-concordance inequality**
     `|paraKahlerDikinCubic R H| ≤ (paraKahlerDikinMetric R H)^(3/2)`.
3. **`MasterParaKahlerDikinMetriplecticFlow`**:
   - Certifies simultaneous exponential-remainder positivity, singularity-free Dikin confinement,
     strict damped energy descent, reversible Euler–Arnold energy conservation, and Para-Kähler KMS
     group composition.
-/

namespace InfoGeometry.Synthesis.SelfConcordantParaKahlerExpRemainderFlow

open Matrix
open scoped BigOperators MatrixOrder
open InfoGeometry.Analysis.SelfConcordant
open InfoGeometry.Analysis.PositiveMatrixDikin
open InfoGeometry.Canonical
open InfoGeometry.Canonical.ExponentialRemainderBregman
open InfoGeometry.Physics.MadelungArnoldGrassmannMetriplecticBridge

noncomputable section

-- ============================================================================
-- Section 0: Scalar Real Helpers for Exponential Remainder & Damped Dikin Scaling
-- ============================================================================

section ScalarSelfConcordanceHelpers

private theorem exp_remainder_zero_iff_zero (x : ℝ) :
    Real.exp x - 1 - x = 0 ↔ x = 0 := by
  constructor
  · intro hx
    by_contra hne
    have hlt := Real.add_one_lt_exp hne
    linarith
  · intro hx
    rw [hx, Real.exp_zero]
    ring

private theorem real_smul_trace_re (c a b : ℝ) :
    c * a - 0 * b = c * a := by
  ring

private theorem scalar_dikin_add_distrib (c a b : ℝ) :
    c ^ 2 * a + c ^ 2 * b = c ^ 2 * (a + b) := by
  ring

private theorem scalar_damped_ratio_eq (lam : ℝ) :
    (1 / (1 + lam)) ^ 2 * lam ^ 2 = lam ^ 2 / (1 + lam) ^ 2 := by
  rw [one_div, inv_pow, div_eq_mul_inv]
  ring

private theorem scalar_damped_ratio_lt_one {lam : ℝ} (hlam : 0 ≤ lam) :
    lam ^ 2 / (1 + lam) ^ 2 < 1 := by
  have hden : 0 < (1 + lam) ^ 2 := pow_pos (by linarith [hlam]) 2
  rw [div_lt_one hden]
  nlinarith [hlam]

private theorem scalar_sum_lt_one_left {a b : ℝ} (hb : 0 ≤ b) (hab : a + b < 1) :
    a < 1 := by
  linarith [hb, hab]

private theorem scalar_sum_lt_one_right {a b : ℝ} (ha : 0 ≤ a) (hab : a + b < 1) :
    b < 1 := by
  linarith [ha, hab]

private theorem scalar_tri_pow_bound {c1 c2 c3 m1 m2 sum3 : ℝ}
    (htri : c3 ≤ c1 + c2) (hc1 : c1 ≤ m1) (hc2 : c2 ≤ m2) (hsum : m1 + m2 ≤ sum3) :
    c3 ≤ sum3 := by
  linarith [htri, hc1, hc2, hsum]

private theorem scalar_damped_descent_neg {lam m : ℝ} (hlam : 0 ≤ lam) (hm : 0 < m) :
    -(1 / (1 + lam)) * m < 0 := by
  have hden : 0 < 1 + lam := by linarith [hlam]
  have hfrac : 0 < 1 / (1 + lam) := one_div_pos.mpr hden
  have hprod := mul_pos hfrac hm
  linarith [hprod]

private theorem scalar_nn_denom_pos (θ : ℝ) : 0 < 2 + Real.sqrt (4 + θ ^ 2) := by
  have hsq : 0 ≤ Real.sqrt (4 + θ ^ 2) := Real.sqrt_nonneg _
  linarith [hsq]

private theorem scalar_nn_one_sub_w_sq (θ : ℝ) :
    1 - (θ / (2 + Real.sqrt (4 + θ ^ 2))) ^ 2 = 4 / (2 + Real.sqrt (4 + θ ^ 2)) := by
  set S := Real.sqrt (4 + θ ^ 2)
  have hS_sq : S ^ 2 = 4 + θ ^ 2 := Real.sq_sqrt (by positivity)
  have hden : 2 + S ≠ 0 := ne_of_gt (scalar_nn_denom_pos θ)
  field_simp [hden]
  calc
    (2 + S) ^ 2 - θ ^ 2 = 4 + 4 * S + S ^ 2 - θ ^ 2 := by ring
    _ = 4 + 4 * S + (4 + θ ^ 2) - θ ^ 2 := by rw [hS_sq]
    _ = 4 * (2 + S) := by ring
  ring

private theorem scalar_nn_w_sq_lt_one (θ : ℝ) :
    (θ / (2 + Real.sqrt (4 + θ ^ 2))) ^ 2 < 1 := by
  have hpos : 0 < 4 / (2 + Real.sqrt (4 + θ ^ 2)) :=
    div_pos (by norm_num) (scalar_nn_denom_pos θ)
  have hid := scalar_nn_one_sub_w_sq θ
  linarith [hpos, hid]

private theorem scalar_nn_grad_inv_eq (θ : ℝ) :
    (1 - (1 + θ / (2 + Real.sqrt (4 + θ ^ 2))) / 2)⁻¹ -
      ((1 + θ / (2 + Real.sqrt (4 + θ ^ 2))) / 2)⁻¹ = θ := by
  set W := θ / (2 + Real.sqrt (4 + θ ^ 2))
  have hw_pair : -1 < W ∧ W < 1 :=
    ⟨by nlinarith [scalar_nn_w_sq_lt_one θ], by nlinarith [scalar_nn_w_sq_lt_one θ]⟩
  have hw1 : 1 - W ≠ 0 := by linarith [hw_pair.2]
  have hw2 : 1 + W ≠ 0 := by linarith [hw_pair.1]
  have hw1' : 1 - (1 + W) / 2 ≠ 0 := by linarith [hw_pair.2]
  have hw2' : (1 + W) / 2 ≠ 0 := by linarith [hw_pair.1]
  have hden : 2 + Real.sqrt (4 + θ ^ 2) ≠ 0 := ne_of_gt (scalar_nn_denom_pos θ)
  have h1w : 1 - W ^ 2 = 4 / (2 + Real.sqrt (4 + θ ^ 2)) := scalar_nn_one_sub_w_sq θ
  have hWsq : 1 - W ^ 2 = (1 - W) * (1 + W) := by ring
  calc
    (1 - (1 + W) / 2)⁻¹ - ((1 + W) / 2)⁻¹ = (4 * W) / (1 - W ^ 2) := by
      have hsub : 1 - (1 + W) / 2 = (1 - W) / 2 := by ring
      rw [hsub, hWsq]
      field_simp [hw1, hw2]
      ring
    _ = (4 * (θ / (2 + Real.sqrt (4 + θ ^ 2)))) / (4 / (2 + Real.sqrt (4 + θ ^ 2))) := by rw [h1w]
    _ = θ := by field_simp [hden]

end ScalarSelfConcordanceHelpers

-- ============================================================================
-- Section 1: Operator Exponential Remainder Around `I` & Nesterov Barriers
-- ============================================================================

section OperatorExpRemainderAndNesterovBarrier

/-- Spectral exponential remainder around the identity `Tr(exp(H) - I - H) = ∑ (e^{λ_i} - 1 - λ_i)`
for any finite Hermitian matrix `H`. -/
def spectralExpRemainder {n : Type*} [Fintype n] [DecidableEq n]
    {H : Matrix n n ℂ} (hH : H.IsHermitian) : ℝ :=
  ∑ i : n, (Real.exp (hH.eigenvalues i) - 1 - hH.eigenvalues i)

/-- Positivity of the operator exponential remainder around the identity. -/
theorem spectralExpRemainder_nonneg {n : Type*} [Fintype n] [DecidableEq n]
    {H : Matrix n n ℂ} (hH : H.IsHermitian) :
    0 ≤ spectralExpRemainder hH := by
  unfold spectralExpRemainder
  refine Finset.sum_nonneg fun i _ => ?_
  exact exp_sub_one_sub_self_nonneg (hH.eigenvalues i)

/-- Characterization of equality: `Tr(exp(H) - I - H) = 0 ↔ ∀ i, λ_i(H) = 0`. -/
theorem spectralExpRemainder_eq_zero_iff {n : Type*} [Fintype n] [DecidableEq n]
    {H : Matrix n n ℂ} (hH : H.IsHermitian) :
    spectralExpRemainder hH = 0 ↔ ∀ i : n, hH.eigenvalues i = 0 := by
  unfold spectralExpRemainder
  rw [Finset.sum_eq_zero_iff_of_nonneg (fun i _ => exp_sub_one_sub_self_nonneg (hH.eigenvalues i))]
  constructor
  · intro h i
    exact (exp_remainder_zero_iff_zero (hH.eigenvalues i)).mp (h i (Finset.mem_univ i))
  · intro h i _
    exact (exp_remainder_zero_iff_zero (hH.eigenvalues i)).mpr (h i)

/-- Nesterov lower self-concordant Taylor remainder `ω(t) = t - log(1 + t)` for `t > -1`. -/
def nesterovOmega (t : ℝ) : ℝ := t - Real.log (1 + t)

/-- Nesterov dual upper self-concordant Taylor remainder `ω_*(t) = -t - log(1 - t)` for `t < 1`. -/
def nesterovOmegaStar (t : ℝ) : ℝ := -t - Real.log (1 - t)

/-- Non-negativity of `ω(t) = t - log(1 + t)` for all `t > -1`. -/
theorem nesterovOmega_nonneg {t : ℝ} (ht : -1 < t) : 0 ≤ nesterovOmega t := by
  unfold nesterovOmega
  have hpos : 0 < 1 + t := by linarith [ht]
  have hlog := Real.log_le_sub_one_of_pos hpos
  linarith

/-- Non-negativity of `ω_*(t) = -t - log(1 - t)` for all `t < 1`. -/
theorem nesterovOmegaStar_nonneg {t : ℝ} (ht : t < 1) : 0 ≤ nesterovOmegaStar t := by
  unfold nesterovOmegaStar
  have hpos : 0 < 1 - t := sub_pos.mpr ht
  have hlog := Real.log_le_sub_one_of_pos hpos
  linarith

end OperatorExpRemainderAndNesterovBarrier

-- ============================================================================
-- Section 2: Doubled Para-Kähler Dikin Metric, Cubic Bound & Singularity Prevention
-- ============================================================================

section DoubledParaKahlerDikinConfinement

/-- Noncommutativity witness for `Matrix (Fin 2) (Fin 2) ℂ`. -/
theorem paraKahler_mat2C_noncomm_witness :
    ∃ E1 E2 : Matrix (Fin 2) (Fin 2) ℂ, E1 * E2 ≠ E2 * E1 := by
  refine ⟨!![0, 1; 0, 0], !![1, 0; 0, 0], ?_⟩
  intro h
  have h01 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℂ => M 0 1) h
  simp [Matrix.mul_apply, Fin.sum_univ_two] at h01

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- Doubled-cone Para-Kähler Dikin metric tensor on the Hermitian interval `(0, I)`:
`g_R(H, H) = Tr((R⁻¹ H)²) + Tr(((I - R)⁻¹ H)²)`. -/
def paraKahlerDikinMetric (R H : Matrix n n ℂ) : ℝ :=
  traceQuadratic R H + traceQuadratic (1 - R) H

/-- Doubled-cone Para-Kähler Dikin cubic variation:
`D³Φ_PK(R)[H,H,H] / (-2) = Tr((R⁻¹ H)³) - Tr(((I - R)⁻¹ H)³)`. -/
def paraKahlerDikinCubic (R H : Matrix n n ℂ) : ℝ :=
  traceCubic R H - traceCubic (1 - R) H

omit [DecidableEq n] in
theorem reTrace_smul_real (c : ℝ) (A : Matrix n n ℂ) :
    reTrace (c • A) = c * reTrace A := by
  unfold reTrace
  have htr : Matrix.trace (c • A) = c • Matrix.trace A := Matrix.trace_smul c A
  rw [htr, Complex.real_smul, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im]
  exact real_smul_trace_re c (Matrix.trace A).re (Matrix.trace A).im

theorem traceQuadratic_neg (P H : Matrix n n ℂ) :
    traceQuadratic P (-H) = traceQuadratic P H := by
  unfold traceQuadratic
  rw [mul_neg, neg_sq]

theorem traceQuadratic_smul (P : Matrix n n ℂ) (c : ℝ) (H : Matrix n n ℂ) :
    traceQuadratic P (c • H) = c ^ 2 * traceQuadratic P H := by
  unfold traceQuadratic
  have h1 : P⁻¹ * (c • H) = c • (P⁻¹ * H) := mul_smul_comm c P⁻¹ H
  have h2 : (c • (P⁻¹ * H)) ^ 2 = (c ^ 2) • ((P⁻¹ * H) ^ 2) := by
    rw [pow_two (c • (P⁻¹ * H)), smul_mul_assoc, mul_smul_comm, smul_smul, ← pow_two, ← pow_two]
  rw [h1, h2, reTrace_smul_real]

theorem paraKahlerDikinMetric_smul (R : Matrix n n ℂ) (c : ℝ) (H : Matrix n n ℂ) :
    paraKahlerDikinMetric R (c • H) = c ^ 2 * paraKahlerDikinMetric R H := by
  unfold paraKahlerDikinMetric
  rw [traceQuadratic_smul, traceQuadratic_smul]
  exact scalar_dikin_add_distrib c (traceQuadratic R H) (traceQuadratic (1 - R) H)

theorem paraKahlerDikinMetric_nonneg {R H : Matrix n n ℂ}
    (hR : IsStrictlyPositive R) (hIR : IsStrictlyPositive (1 - R)) (hH : IsSelfAdjoint H) :
    0 ≤ paraKahlerDikinMetric R H := by
  unfold paraKahlerDikinMetric
  exact add_nonneg (traceQuadratic_nonneg hR hH) (traceQuadratic_nonneg hIR hH)

theorem paraKahlerDikinMetric_eq_zero_iff {R H : Matrix n n ℂ}
    (hR : IsStrictlyPositive R) (hIR : IsStrictlyPositive (1 - R)) (hH : IsSelfAdjoint H) :
    paraKahlerDikinMetric R H = 0 ↔ H = 0 := by
  unfold paraKahlerDikinMetric
  have h1 : 0 ≤ traceQuadratic R H := traceQuadratic_nonneg hR hH
  have h2 : 0 ≤ traceQuadratic (1 - R) H := traceQuadratic_nonneg hIR hH
  constructor
  · intro hzero
    have hq1 : traceQuadratic R H = 0 :=
      le_antisymm (le_trans (le_add_of_nonneg_right h2) (le_of_eq hzero)) h1
    exact (traceQuadratic_eq_zero_iff hR hH).mp hq1
  · intro hH0
    subst hH0
    rw [(traceQuadratic_eq_zero_iff hR hH).mpr rfl,
      (traceQuadratic_eq_zero_iff hIR hH).mpr rfl, add_zero]

/-- **Double-Cone Singularity Prevention**: Any self-adjoint perturbation `H` inside the
Para-Kähler Dikin unit ball (`paraKahlerDikinMetric R H < 1`) keeps the updated operator
strictly inside the Fermi interval `(0, I)`: both `R + H > 0` and `I - (R + H) > 0`. -/
theorem paraKahler_dikin_ball_interior_confinement {R H : Matrix n n ℂ}
    (hR : IsStrictlyPositive R) (hIR : IsStrictlyPositive (1 - R)) (hH : IsSelfAdjoint H)
    (hball : paraKahlerDikinMetric R H < 1) :
    IsStrictlyPositive (R + H) ∧ IsStrictlyPositive (1 - (R + H)) := by
  have hqR : traceQuadratic R H < 1 :=
    scalar_sum_lt_one_left (traceQuadratic_nonneg hIR hH) hball
  have hqIR : traceQuadratic (1 - R) (-H) < 1 := by
    rw [traceQuadratic_neg]
    exact scalar_sum_lt_one_right (traceQuadratic_nonneg hR hH) hball
  have hHneg : IsSelfAdjoint (-H) := by
    change star (-H) = -H
    rw [star_neg, hH.star_eq]
  have hpos1 : IsStrictlyPositive (R + H) :=
    isStrictlyPositive_add_of_traceQuadratic_lt_one hR hH hqR
  have hpos2_raw : IsStrictlyPositive ((1 - R) + (-H)) :=
    isStrictlyPositive_add_of_traceQuadratic_lt_one hIR hHneg hqIR
  have heq : (1 - R) + (-H) = 1 - (R + H) := by abel
  rw [heq] at hpos2_raw
  exact ⟨hpos1, hpos2_raw⟩

/-- **Unconditional Damped Natural-Gradient Confinement**: For an arbitrary self-adjoint Newton
direction `Δ` with Newton decrement `λ = √(paraKahlerDikinMetric R Δ)`, the damped step
`step = (1 / (1 + λ)) • Δ` strictly satisfies `paraKahlerDikinMetric R step < 1` and thus
guarantees `0 < R + step < I` with no line-search tuning or boundary collision. -/
theorem damped_parakahler_dikin_step_interior {R Δ : Matrix n n ℂ}
    (hR : IsStrictlyPositive R) (hIR : IsStrictlyPositive (1 - R)) (hΔ : IsSelfAdjoint Δ) :
    let lam := Real.sqrt (paraKahlerDikinMetric R Δ)
    let step : Matrix n n ℂ := (1 / (1 + lam)) • Δ
    paraKahlerDikinMetric R step < 1 ∧
    IsStrictlyPositive (R + step) ∧
    IsStrictlyPositive (1 - (R + step)) := by
  intro lam step
  have hm_nonneg : 0 ≤ paraKahlerDikinMetric R Δ := paraKahlerDikinMetric_nonneg hR hIR hΔ
  have hlam_nonneg : 0 ≤ lam := Real.sqrt_nonneg _
  have hlam_sq : lam ^ 2 = paraKahlerDikinMetric R Δ := Real.sq_sqrt hm_nonneg
  have hmetric :
      paraKahlerDikinMetric R step = lam ^ 2 / (1 + lam) ^ 2 := by
    dsimp [step]
    rw [paraKahlerDikinMetric_smul, ← hlam_sq, scalar_damped_ratio_eq]
  have hlt1 : paraKahlerDikinMetric R step < 1 := by
    rw [hmetric]
    exact scalar_damped_ratio_lt_one hlam_nonneg
  have hstep_sa : IsSelfAdjoint step := by
    change star ((1 / (1 + lam)) • Δ) = (1 / (1 + lam)) • Δ
    rw [star_smul, star_trivial, hΔ.star_eq]
  have hconf := paraKahler_dikin_ball_interior_confinement hR hIR hstep_sa hlt1
  exact ⟨hlt1, hconf.1, hconf.2⟩

/-- **Doubled Cubic Self-Concordance Inequality**:
Over the Fermi interval `0 < R < I`, the Para-Kähler Dikin barrier satisfies
`|paraKahlerDikinCubic R H| ≤ (paraKahlerDikinMetric R H)^(3/2)`. -/
theorem abs_paraKahlerDikinCubic_le {R H : Matrix n n ℂ}
    (hR : IsStrictlyPositive R) (hIR : IsStrictlyPositive (1 - R)) (hH : IsSelfAdjoint H) :
    |paraKahlerDikinCubic R H| ≤ paraKahlerDikinMetric R H ^ (3 / 2 : ℝ) := by
  unfold paraKahlerDikinCubic paraKahlerDikinMetric
  have htri : |traceCubic R H - traceCubic (1 - R) H| ≤
      |traceCubic R H| + |traceCubic (1 - R) H| := abs_sub _ _
  have hc1 := abs_traceCubic_le hR hH
  have hc2 := abs_traceCubic_le hIR hH
  have hsum :
      traceQuadratic R H ^ (3 / 2 : ℝ) + traceQuadratic (1 - R) H ^ (3 / 2 : ℝ) ≤
        (traceQuadratic R H + traceQuadratic (1 - R) H) ^ (3 / 2 : ℝ) :=
    rpow_three_halves_add_le (traceQuadratic R H) (traceQuadratic (1 - R) H)
      (traceQuadratic_nonneg hR hH) (traceQuadratic_nonneg hIR hH)
  exact scalar_tri_pow_bound htri hc1 hc2 hsum

end DoubledParaKahlerDikinConfinement

-- ============================================================================
-- Section 2.5: SVD-Free Algebraic Nesterov–Nemirovskii Mirror Map
-- ============================================================================

section AlgebraicNNMirrorAndPrimalDual

/-- SVD-free scalar Nesterov–Nemirovskii mirror map on `(-1, 1)`:
`W(θ) = θ / (2 + √(4 + θ²))`. -/
def nnMirrorW (θ : ℝ) : ℝ := θ / (2 + Real.sqrt (4 + θ ^ 2))

/-- SVD-free scalar Nesterov–Nemirovskii density occupation `R(θ) = (1 + W(θ)) / 2 ∈ (0, 1)`. -/
def nnMirrorR (θ : ℝ) : ℝ := (1 + nnMirrorW θ) / 2

theorem nnMirrorW_one_sub_sq (θ : ℝ) :
    1 - (nnMirrorW θ) ^ 2 = 4 / (2 + Real.sqrt (4 + θ ^ 2)) :=
  scalar_nn_one_sub_w_sq θ

theorem nnMirrorW_abs_lt_one (θ : ℝ) : |nnMirrorW θ| < 1 := by
  have hsq : (nnMirrorW θ) ^ 2 < 1 := scalar_nn_w_sq_lt_one θ
  exact abs_lt.mpr ⟨by nlinarith [hsq], by nlinarith [hsq]⟩

/-- **Unconditional Interior Mapping**: For every dual variable `θ : ℝ`, `nnMirrorR θ` lies
strictly inside `(0, 1)`, avoiding boundary singularities without logarithms or exponentials. -/
theorem nnMirrorR_mem_Ioo (θ : ℝ) : 0 < nnMirrorR θ ∧ nnMirrorR θ < 1 := by
  have habs : |nnMirrorW θ| < 1 := nnMirrorW_abs_lt_one θ
  have hpair := abs_lt.mp habs
  unfold nnMirrorR
  exact ⟨by linarith [hpair.1], by linarith [hpair.2]⟩

/-- **Exact Analytical Inverse of the Log-Det Barrier Gradient**:
`(1 - nnMirrorR θ)⁻¹ - (nnMirrorR θ)⁻¹ = θ` identically with zero `exp` or `log`. -/
theorem nnMirrorR_grad_inv (θ : ℝ) :
    (1 - nnMirrorR θ)⁻¹ - (nnMirrorR θ)⁻¹ = θ :=
  scalar_nn_grad_inv_eq θ

/-- **Operator-Ring SVD-Free Algebraic Mirror Identity**:
Over any associative `[Ring A]`, given `S` with `S² = 4 + θ²` and `inv2S = (2 + S)⁻¹`
commuting with `θ`, setting `W := θ * inv2S` yields exact `1 - W² = 4 * inv2S` and
`(1 - W²) * θ = 4 * W` (hence `θ = 4 W (1 - W²)⁻¹ = (1 - R)⁻¹ - R⁻¹` for `R = (1 + W)/2`). -/
theorem operator_nnMirror_exact_inv {A : Type*} [Ring A]
    (θ S inv2S : A)
    (hS_sq : S * S = 4 + θ * θ)
    (hinvR : (2 + S) * inv2S = 1)
    (hθinv : θ * inv2S = inv2S * θ) :
    let W := θ * inv2S
    1 - W * W = 4 * inv2S ∧ (1 - W * W) * θ = 4 * W := by
  intro W
  have hsq : (2 + S) * (2 + S) = 4 * (2 + S) + θ * θ := by
    have h22 : (2 : A) * 2 = 4 := by norm_num
    have h2S : (2 : A) * S + S * 2 = 4 * S := by
      calc (2 : A) * S + S * 2 = (1 + 1 : A) * S + S * (1 + 1) := by norm_num
        _ = S + S + (S + S) := by simp [add_mul, mul_add]
        _ = (1 + 1 + 1 + 1 : A) * S := by simp [add_mul, add_assoc]
        _ = 4 * S := by norm_num
    have h42 : (4 : A) * 2 = 4 + 4 := by norm_num
    calc (2 + S) * (2 + S)
        = (2 : A) * 2 + (2 * S + S * 2) + S * S := by
          simp only [add_mul, mul_add]; abel
      _ = 4 + 4 * S + S * S := by rw [h22, h2S]
      _ = 4 + 4 * S + (4 + θ * θ) := by rw [hS_sq]
      _ = (4 + 4) + 4 * S + θ * θ := by abel
      _ = 4 * (2 + S) + θ * θ := by rw [← h42, mul_add]
  have hinv2_L : (2 + S) * (2 + S) * (inv2S * inv2S) = 1 := by
    calc (2 + S) * (2 + S) * (inv2S * inv2S)
        = (2 + S) * ((2 + S) * inv2S) * inv2S := by noncomm_ring
      _ = (2 + S) * 1 * inv2S := by rw [hinvR]
      _ = (2 + S) * inv2S := by noncomm_ring
      _ = 1 := hinvR
  have hinv2_R : (4 * (2 + S) + θ * θ) * (inv2S * inv2S) = 4 * inv2S + W * W := by
    calc (4 * (2 + S) + θ * θ) * (inv2S * inv2S)
        = 4 * ((2 + S) * inv2S) * inv2S + θ * (θ * inv2S) * inv2S := by noncomm_ring
      _ = 4 * 1 * inv2S + θ * (inv2S * θ) * inv2S := by rw [hinvR, hθinv]
      _ = 4 * inv2S + (θ * inv2S) * (θ * inv2S) := by noncomm_ring
      _ = 4 * inv2S + W * W := rfl
  have h1mW : 1 - W * W = 4 * inv2S := by
    have heq : (1 : A) = 4 * inv2S + W * W := by
      calc (1 : A) = (2 + S) * (2 + S) * (inv2S * inv2S) := hinv2_L.symm
        _ = (4 * (2 + S) + θ * θ) * (inv2S * inv2S) := by rw [hsq]
        _ = 4 * inv2S + W * W := hinv2_R
    calc (1 : A) - W * W = (4 * inv2S + W * W) - W * W := by rw [← heq]
      _ = 4 * inv2S := by noncomm_ring
  refine ⟨h1mW, ?_⟩
  calc (1 - W * W) * θ = (4 * inv2S) * θ := by rw [h1mW]
    _ = 4 * (inv2S * θ) := by noncomm_ring
    _ = 4 * (θ * inv2S) := by rw [← hθinv]
    _ = 4 * W := rfl

/-- Exact harmonic dual Log-Det metric weight matching `Φ_LogDet(R) = -log det R - log det(I - R)`:
`w_H(f_a, f_b) = (f_a f_b (1 - f_a) (1 - f_b)) / (f_a f_b + (1 - f_a) (1 - f_b))`. -/
def harmonicDualLogDetWeight (fa fb : ℝ) : ℝ :=
  (fa * fb * (1 - fa) * (1 - fb)) / (fa * fb + (1 - fa) * (1 - fb))

/-- Exact parallel-harmonic inverse law:
`(1/(f_a f_b) + 1/((1 - f_a)(1 - f_b))) * harmonicDualLogDetWeight f_a f_b = 1`. -/
theorem harmonicDualLogDetWeight_mul_primal_eq_one {fa fb : ℝ}
    (hfa0 : 0 < fa) (hfa1 : fa < 1) (hfb0 : 0 < fb) (hfb1 : fb < 1) :
    (1 / (fa * fb) + 1 / ((1 - fa) * (1 - fb))) * harmonicDualLogDetWeight fa fb = 1 := by
  unfold harmonicDualLogDetWeight
  have h1 : 0 < fa * fb := mul_pos hfa0 hfb0
  have h2 : 0 < (1 - fa) * (1 - fb) := mul_pos (sub_pos.mpr hfa1) (sub_pos.mpr hfb1)
  have hsum : 0 < fa * fb + (1 - fa) * (1 - fb) := add_pos h1 h2
  field_simp [ne_of_gt h1, ne_of_gt h2, ne_of_gt hsum]
  ring

/-- **Legendre–Dikin Log-Det Isometry**: Under `dθ = (1/(f_a f_b) + 1/((1-f_a)(1-f_b))) * dr`,
the primal Dikin quadratic form equals the harmonic dual Log-Det form identically:
`g_LogDet * dr² = g*_LogDet * dθ²`. -/
theorem legendre_harmonic_logdet_isometry {fa fb dr : ℝ}
    (hfa0 : 0 < fa) (hfa1 : fa < 1) (hfb0 : 0 < fb) (hfb1 : fb < 1) :
    let g := 1 / (fa * fb) + 1 / ((1 - fa) * (1 - fb))
    let dθ := g * dr
    g * dr ^ 2 = harmonicDualLogDetWeight fa fb * dθ ^ 2 := by
  intro g dθ
  have hinv := harmonicDualLogDetWeight_mul_primal_eq_one hfa0 hfa1 hfb0 hfb1
  dsimp only [dθ]
  change g * dr ^ 2 = harmonicDualLogDetWeight fa fb * (g * dr) ^ 2
  have hg1 : g * harmonicDualLogDetWeight fa fb = 1 := hinv
  calc g * dr ^ 2 = g * (1 * dr ^ 2) := by rw [one_mul]
    _ = g * ((g * harmonicDualLogDetWeight fa fb) * dr ^ 2) := by rw [hg1]
    _ = harmonicDualLogDetWeight fa fb * (g * dr) ^ 2 := by ring

/-- **Refutation of Additive Dual Formula `(A⁻¹ + B⁻¹ ≠ (A + B)⁻¹)`**:
At `r = 1/2`, `dr = 1` (`g = 8`, `dθ = 8`), naive `(r² + (1-r)²) * dθ² = 32 ≠ 8`,
whereas `harmonicDualLogDetWeight r r * dθ² = 8 = g * dr²`. -/
theorem naive_sum_dual_logdet_counterexample :
    let r : ℝ := 1 / 2
    let dr : ℝ := 1
    let g : ℝ := 1 / (r * r) + 1 / ((1 - r) * (1 - r))
    let dθ : ℝ := g * dr
    (r ^ 2 + (1 - r) ^ 2) * dθ ^ 2 ≠ g * dr ^ 2 ∧
    harmonicDualLogDetWeight r r * dθ ^ 2 = g * dr ^ 2 := by
  intro r dr g dθ
  have hval : (r ^ 2 + (1 - r) ^ 2) * dθ ^ 2 = 32 ∧ g * dr ^ 2 = 8 := by
    dsimp [r, dr, g, dθ]
    constructor <;> norm_num
  have hiso := legendre_harmonic_logdet_isometry
    (fa := r) (fb := r) (dr := dr) (by norm_num [r]) (by norm_num [r]) (by norm_num [r]) (by norm_num [r])
  dsimp only at hiso
  refine ⟨?_, hiso.symm⟩
  rw [hval.1, hval.2]
  norm_num

/-- Exact BKM entropic dual weight `f (1 - f)` matching `Φ_FD(R) = Tr(R log R + (I - R) log(I - R))`. -/
def bkmDualWeight (r : ℝ) : ℝ := r * (1 - r)

/-- Exact inverse law for the BKM Fisher–Rao metric `(1/r + 1/(1 - r)) * (r(1 - r)) = 1`. -/
theorem bkmDualWeight_mul_primal_eq_one {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) :
    (1 / r + 1 / (1 - r)) * bkmDualWeight r = 1 := by
  unfold bkmDualWeight
  have h1r : 0 < 1 - r := sub_pos.mpr hr1
  field_simp [ne_of_gt hr0, ne_of_gt h1r]
  ring

/-- **Legendre–BKM Isometry**: Under `dθ = (1/r + 1/(1 - r)) * dr`,
`(1/r + 1/(1 - r)) * dr² = bkmDualWeight r * dθ²`. -/
theorem legendre_bkm_isometry {r dr : ℝ} (hr0 : 0 < r) (hr1 : r < 1) :
    let g := 1 / r + 1 / (1 - r)
    let dθ := g * dr
    g * dr ^ 2 = bkmDualWeight r * dθ ^ 2 := by
  intro g dθ
  have hinv := bkmDualWeight_mul_primal_eq_one hr0 hr1
  dsimp only [dθ]
  change g * dr ^ 2 = bkmDualWeight r * (g * dr) ^ 2
  have hg1 : g * bkmDualWeight r = 1 := hinv
  calc g * dr ^ 2 = g * (1 * dr ^ 2) := by rw [one_mul]
    _ = g * ((g * bkmDualWeight r) * dr ^ 2) := by rw [hg1]
    _ = bkmDualWeight r * (g * dr) ^ 2 := by ring

/-- The BKM dual weight vanishes at boundaries `{0, 1}` and is bounded by `1/4` at the
Fermi surface `r = 1/2`. -/
theorem bkmDualWeight_le_quarter (r : ℝ) : bkmDualWeight r ≤ 1 / 4 := by
  unfold bkmDualWeight
  nlinarith [sq_nonneg (r - 1 / 2)]

end AlgebraicNNMirrorAndPrimalDual

-- ============================================================================
-- Section 3: Master Self-Concordant Para-Kähler Metriplectic Flow Theorem
-- ============================================================================

section MasterParaKahlerDikinMetriplecticFlow

/-- **Master Certified Synthesis** uniting:
1. Operator exponential remainder around `I` (`0 ≤ Tr(exp(H_exp) - I - H_exp)`),
2. Nesterov barrier remainder non-negativity (`0 ≤ ω(t)`),
3. Unconditional interior confinement (`0 < R + step < I`) for damped Para-Kähler Dikin steps,
4. Doubled cubic self-concordance (`|D³Φ_PK| ≤ g_R^(3/2)`),
5. Strict damped free-energy descent rate `- (1 / (1 + λ)) * g_R(Δ, Δ) < 0` (`Δ ≠ 0`),
6. Reversible Euler–Arnold energy conservation (`τ(H_op * [R_op, H_op]) = 0`) and
   Para-Kähler KMS 1-parameter group composition (`paraKMSFlow_group`). -/
theorem self_concordant_parakahler_flow_master
    {n : Type*} [Fintype n] [DecidableEq n]
    {H_exp : Matrix n n ℂ} (hH_exp : H_exp.IsHermitian)
    {t_nes : ℝ} (ht_nes : -1 < t_nes)
    {R Δ : Matrix n n ℂ}
    (hR : IsStrictlyPositive R) (hIR : IsStrictlyPositive (1 - R))
    (hΔ : IsSelfAdjoint Δ) (hΔ_ne : Δ ≠ 0)
    {A : Type*} [Ring A] (τ : A →+ ℝ) (hcyc : ∀ x y, τ (x * y) = τ (y * x))
    (R_op H_op : A)
    {m : ℕ} (space : DikinParaKahlerSpace m) (s_kms t_kms : ℝ) (v : Fin m → ℝ)
    (θ_mir : ℝ) :
    let lam := Real.sqrt (paraKahlerDikinMetric R Δ)
    let step : Matrix n n ℂ := (1 / (1 + lam)) • Δ
    0 ≤ spectralExpRemainder hH_exp ∧
    0 ≤ nesterovOmega t_nes ∧
    IsStrictlyPositive (R + step) ∧
    IsStrictlyPositive (1 - (R + step)) ∧
    |paraKahlerDikinCubic R Δ| ≤ paraKahlerDikinMetric R Δ ^ (3 / 2 : ℝ) ∧
    -(1 / (1 + lam)) * paraKahlerDikinMetric R Δ < 0 ∧
    0 < nnMirrorR θ_mir ∧
    nnMirrorR θ_mir < 1 ∧
    (1 - nnMirrorR θ_mir)⁻¹ - (nnMirrorR θ_mir)⁻¹ = θ_mir ∧
    τ (H_op * (R_op * H_op - H_op * R_op)) = 0 ∧
    paraKMSFlow space (s_kms + t_kms) v = paraKMSFlow space s_kms (paraKMSFlow space t_kms v) := by
  intro lam step
  have hconf := damped_parakahler_dikin_step_interior hR hIR hΔ
  have hm_nonneg := paraKahlerDikinMetric_nonneg hR hIR hΔ
  have hm_ne : paraKahlerDikinMetric R Δ ≠ 0 := by
    intro h0
    exact hΔ_ne ((paraKahlerDikinMetric_eq_zero_iff hR hIR hΔ).mp h0)
  have hm_pos : 0 < paraKahlerDikinMetric R Δ := lt_of_le_of_ne hm_nonneg (Ne.symm hm_ne)
  have hdesc : -(1 / (1 + lam)) * paraKahlerDikinMetric R Δ < 0 :=
    scalar_damped_descent_neg (Real.sqrt_nonneg _) hm_pos
  have hmir := nnMirrorR_mem_Ioo θ_mir
  exact ⟨
    spectralExpRemainder_nonneg hH_exp,
    nesterovOmega_nonneg ht_nes,
    hconf.2.1,
    hconf.2.2,
    abs_paraKahlerDikinCubic_le hR hIR hΔ,
    hdesc,
    hmir.1,
    hmir.2,
    nnMirrorR_grad_inv θ_mir,
    eulerArnold_energy_rate_zero τ hcyc R_op H_op,
    paraKMSFlow_group space s_kms t_kms v
  ⟩

end MasterParaKahlerDikinMetriplecticFlow

end

end InfoGeometry.Synthesis.SelfConcordantParaKahlerExpRemainderFlow
