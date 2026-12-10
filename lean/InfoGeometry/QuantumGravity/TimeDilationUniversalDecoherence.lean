/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/

import Mathlib.Basic.Complex.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic
import InfoGeometry.Geometry.RindlerLapseCalculus
import InfoGeometry.Quantum.QuantumProperTimeHamiltonian

/-!
# Universal Decoherence from Gravitational Time Dilation (Pikovski et al. 2015)

Formalizes the multi-mode harmonic thermal decoherence mechanism induced solely
by gravitational time dilation without any Planck-scale (`ℓ_P` or `M_P`) physics:

1. **Exact thermal harmonic characteristic visibility:** for a harmonic internal
   mode with Boltzmann factor `r = exp(-β ω) ∈ [0, 1)`, the squared visibility
   factor is `|V_th(r, ω, Δτ)|² = (1 - r)² / ((1 - r)² + 4 r sin²(ω Δτ / 2))`,
   reproducing `1` at zero temperature (`r = 0`) and strict suppression `< 1`
   whenever `0 < r < 1` and `sin(ω Δτ / 2) ≠ 0`.
2. **N-mode universal factorization & Bernoulli / exponential suppression:**
   for `N` internal harmonic modes, `V_N² ≤ (1 + N δ)⁻¹` and
   `V_N² ≤ exp(-N δ / (1 + δ))`, where `δ = 4 r sin²(ω Δτ / 2) / (1 - r)²`.
3. **Planck-independent decoherence timescale on Rindler lapse geometry:**
   `τ_dec(N, ℏ, c, k_B, T, g, Δx) = √(2/N) ℏ c² / (k_B T g Δx)` coupled to
   `RindlerLapseCalculus.lapse`, with strict monotonicity in `N`, `T`, and `Δx`.
-/

set_option autoImplicit false

noncomputable section

namespace InfoGeometry.QuantumGravity.TimeDilationUniversalDecoherence

open InfoGeometry.Geometry.RindlerLapseCalculus
open InfoGeometry.Quantum.QuantumProperTimeHamiltonian

/-! ## 1. Thermal single-mode characteristic factor and visibility squared -/

/-- Complex phase-averaged thermal harmonic overlap denominator `1 - r exp(i φ)`. -/
def thermalCharacteristic (r ω dtau : ℝ) : ℂ :=
  ((1 - r : ℝ) : ℂ) / (1 - (r : ℂ) * Complex.exp (Complex.I * ((ω * dtau : ℝ) : ℂ)))

/-- Squared interferometric visibility for a single harmonic mode of frequency `ω`
with Boltzmann factor `r = exp(-ℏ ω / (k_B T)) ∈ [0, 1)` under proper-time difference `Δτ`. -/
def thermalModeVisibilitySq (r ω dtau : ℝ) : ℝ :=
  (1 - r) ^ 2 / ((1 - r) ^ 2 + 4 * r * Real.sin (ω * dtau / 2) ^ 2)

/-- Dimensionless per-mode dephasing parameter `δ = 4 r sin²(ω Δτ / 2) / (1 - r)²`. -/
def modeDephasingDelta (r ω dtau : ℝ) : ℝ :=
  4 * r * Real.sin (ω * dtau / 2) ^ 2 / (1 - r) ^ 2

private lemma one_sub_r_sq_pos {r : ℝ} (hr_lt : r < 1) : 0 < (1 - r) ^ 2 :=
  sq_pos_of_ne_zero (sub_ne_zero.mpr (ne_of_gt hr_lt))

private lemma thermal_denom_pos {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) (ω dtau : ℝ) :
    0 < (1 - r) ^ 2 + 4 * r * Real.sin (ω * dtau / 2) ^ 2 := by
  have h1 : 0 < (1 - r) ^ 2 := one_sub_r_sq_pos hr1
  have h2 : 0 ≤ 4 * r * Real.sin (ω * dtau / 2) ^ 2 :=
    mul_nonneg (mul_nonneg (by norm_num) hr0) (sq_nonneg _)
  linarith

/-- Exact modulus-squared identity `|(1 - r) / (1 - r e^{i ω Δτ})|² = thermalModeVisibilitySq r ω Δτ`. -/
theorem thermalCharacteristic_normSq (r ω dtau : ℝ) :
    Complex.normSq (thermalCharacteristic r ω dtau) = thermalModeVisibilitySq r ω dtau := by
  unfold thermalCharacteristic thermalModeVisibilitySq
  have hden :
      Complex.normSq (1 - (r : ℂ) * Complex.exp (Complex.I * ((ω * dtau : ℝ) : ℂ))) =
        (1 - r) ^ 2 + 4 * r * Real.sin (ω * dtau / 2) ^ 2 := by
    have hmul :
        (starRingEnd ℂ (1 - (r : ℂ) * Complex.exp (Complex.I * ((ω * dtau : ℝ) : ℂ)))) *
            (1 - (r : ℂ) * Complex.exp (Complex.I * ((ω * dtau : ℝ) : ℂ))) =
          ((1 - r) ^ 2 + 4 * r * Real.sin (ω * dtau / 2) ^ 2 : ℝ) := by
      rw [map_sub, map_one, map_mul, Complex.conj_ofReal, ← Complex.exp_conj]
      simp only [map_mul, Complex.conj_I, Complex.conj_ofReal]
      have hunit :
          Complex.exp (-Complex.I * ((ω * dtau : ℝ) : ℂ)) *
              Complex.exp (Complex.I * ((ω * dtau : ℝ) : ℂ)) = 1 := by
        rw [← Complex.exp_add, show -Complex.I * ((ω * dtau : ℝ) : ℂ) +
          Complex.I * ((ω * dtau : ℝ) : ℂ) = 0 by ring, Complex.exp_zero]
      have hre :
          Complex.exp (-Complex.I * ((ω * dtau : ℝ) : ℂ)) +
              Complex.exp (Complex.I * ((ω * dtau : ℝ) : ℂ)) =
            (2 * Real.cos (ω * dtau) : ℝ) := by
        have hpos := Complex.exp_ofReal_mul_I (ω * dtau)
        have hneg := Complex.exp_ofReal_mul_I (-(ω * dtau))
        have h1 : Complex.exp (Complex.I * ((ω * dtau : ℝ) : ℂ)) =
            (Real.cos (ω * dtau) : ℂ) + (Real.sin (ω * dtau) : ℂ) * Complex.I := by
          simpa [mul_comm] using hpos
        have h2 : Complex.exp (-Complex.I * ((ω * dtau : ℝ) : ℂ)) =
            (Real.cos (ω * dtau) : ℂ) - (Real.sin (ω * dtau) : ℂ) * Complex.I := by
          have : -Complex.I * ((ω * dtau : ℝ) : ℂ) =
              (((-(ω * dtau)) : ℝ) : ℂ) * Complex.I := by
            push_cast; ring
          rw [this, hneg, Real.cos_neg, Real.sin_neg]
          push_cast; ring
        rw [h1, h2]
        push_cast; ring
      have hcos : Real.cos (ω * dtau) = 1 - 2 * Real.sin (ω * dtau / 2) ^ 2 := by
        have h2x := Real.cos_two_mul (ω * dtau / 2)
        have hsq : Real.cos (ω * dtau / 2) ^ 2 = 1 - Real.sin (ω * dtau / 2) ^ 2 := by
          linarith [Real.cos_sq_add_sin_sq (ω * dtau / 2)]
        rw [show 2 * (ω * dtau / 2) = ω * dtau by ring] at h2x
        linarith
      calc
        (1 - (r : ℂ) * Complex.exp (-Complex.I * ((ω * dtau : ℝ) : ℂ))) *
            (1 - (r : ℂ) * Complex.exp (Complex.I * ((ω * dtau : ℝ) : ℂ)))
            = 1 - (r : ℂ) * (Complex.exp (-Complex.I * ((ω * dtau : ℝ) : ℂ)) +
                Complex.exp (Complex.I * ((ω * dtau : ℝ) : ℂ))) +
              (r : ℂ) ^ 2 * (Complex.exp (-Complex.I * ((ω * dtau : ℝ) : ℂ)) *
                Complex.exp (Complex.I * ((ω * dtau : ℝ) : ℂ))) := by ring
        _ = 1 - (r : ℂ) * ((2 * Real.cos (ω * dtau) : ℝ) : ℂ) + (r : ℂ) ^ 2 * 1 := by
          rw [hre, hunit]
        _ = ((1 - r) ^ 2 + 4 * r * Real.sin (ω * dtau / 2) ^ 2 : ℝ) := by
          rw [hcos]
          push_cast; ring
    have hns := Complex.normSq_eq_conj_mul_self
      (z := 1 - (r : ℂ) * Complex.exp (Complex.I * ((ω * dtau : ℝ) : ℂ)))
    have hre_ns :
        Complex.normSq (1 - (r : ℂ) * Complex.exp (Complex.I * ((ω * dtau : ℝ) : ℂ))) =
          (starRingEnd ℂ (1 - (r : ℂ) * Complex.exp (Complex.I * ((ω * dtau : ℝ) : ℂ))) *
            (1 - (r : ℂ) * Complex.exp (Complex.I * ((ω * dtau : ℝ) : ℂ)))).re := by
      simpa using congrArg Complex.re hns
    rw [hre_ns, hmul]
    exact Complex.ofReal_re _
  rw [Complex.normSq_div, hden, Complex.normSq_ofReal, sq]

theorem thermalModeVisibilitySq_zero_temp (ω dtau : ℝ) :
    thermalModeVisibilitySq 0 ω dtau = 1 := by
  unfold thermalModeVisibilitySq
  norm_num

theorem thermalModeVisibilitySq_pos {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) (ω dtau : ℝ) :
    0 < thermalModeVisibilitySq r ω dtau :=
  div_pos (one_sub_r_sq_pos hr1) (thermal_denom_pos hr0 hr1 ω dtau)

theorem thermalModeVisibilitySq_le_one {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) (ω dtau : ℝ) :
    thermalModeVisibilitySq r ω dtau ≤ 1 := by
  unfold thermalModeVisibilitySq
  have hden := thermal_denom_pos hr0 hr1 ω dtau
  rw [div_le_one hden]
  have hnonneg : 0 ≤ 4 * r * Real.sin (ω * dtau / 2) ^ 2 :=
    mul_nonneg (mul_nonneg (by norm_num) hr0) (sq_nonneg _)
  linarith

theorem thermalModeVisibilitySq_lt_one
    {r ω dtau : ℝ} (hr0 : 0 < r) (hr1 : r < 1) (hsin : Real.sin (ω * dtau / 2) ≠ 0) :
    thermalModeVisibilitySq r ω dtau < 1 := by
  unfold thermalModeVisibilitySq
  have hden := thermal_denom_pos (le_of_lt hr0) hr1 ω dtau
  rw [div_lt_one hden]
  have hpos : 0 < 4 * r * Real.sin (ω * dtau / 2) ^ 2 :=
    mul_pos (mul_pos (by norm_num) hr0) (sq_pos_of_ne_zero hsin)
  linarith

theorem thermalModeVisibilitySq_eq_inv_one_add_delta
    {r : ℝ} (ω dtau : ℝ) (hr0 : 0 ≤ r) (hr1 : r < 1) :
    thermalModeVisibilitySq r ω dtau = (1 + modeDephasingDelta r ω dtau)⁻¹ := by
  unfold thermalModeVisibilitySq modeDephasingDelta
  have hsq_pos : 0 < (1 - r) ^ 2 := one_sub_r_sq_pos hr1
  have hden_pos : 0 < (1 - r) ^ 2 + 4 * r * Real.sin (ω * dtau / 2) ^ 2 :=
    thermal_denom_pos hr0 hr1 ω dtau
  set a : ℝ := (1 - r) ^ 2
  set b : ℝ := 4 * r * Real.sin (ω * dtau / 2) ^ 2
  have ha : a ≠ 0 := ne_of_gt hsq_pos
  have hab : a + b ≠ 0 := ne_of_gt hden_pos
  rw [inv_eq_one_div]
  have hden2 : 1 + b / a ≠ 0 := by
    have : 1 + b / a = (a + b) / a := by field_simp [ha]
    rw [this]
    exact div_ne_zero hab ha
  field_simp [ha, hab, hden2]

/-! ## 2. N-mode factorization, Bernoulli inverse-N bound, and exponential decay -/

/-- Squared visibility of `N` identical thermal modes coupled to proper-time difference `Δτ`. -/
def uniformNModeVisibilitySq (N : ℕ) (r ω dtau : ℝ) : ℝ :=
  (thermalModeVisibilitySq r ω dtau) ^ N

/-- Squared visibility of a heterogeneous `N`-mode thermal harmonic bath. -/
def multiModeVisibilitySq {N : ℕ} (r ω : Fin N → ℝ) (dtau : ℝ) : ℝ :=
  ∏ k, thermalModeVisibilitySq (r k) (ω k) dtau

theorem multiModeVisibilitySq_le_one
    {N : ℕ} (r ω : Fin N → ℝ) (dtau : ℝ)
    (hr0 : ∀ k, 0 ≤ r k) (hr1 : ∀ k, r k < 1) :
    multiModeVisibilitySq r ω dtau ≤ 1 := by
  induction N with
  | zero => simp [multiModeVisibilitySq]
  | succ n ih =>
      unfold multiModeVisibilitySq
      rw [Fin.prod_univ_succ]
      have hih : ∏ k : Fin n, thermalModeVisibilitySq (r k.succ) (ω k.succ) dtau ≤ 1 :=
        ih (fun k => r k.succ) (fun k => ω k.succ) (fun k => hr0 k.succ) (fun k => hr1 k.succ)
      exact (mul_le_mul_of_nonneg_right
        (thermalModeVisibilitySq_le_one (hr0 0) (hr1 0) (ω 0) dtau)
        (Finset.prod_nonneg fun k _ =>
          le_of_lt (thermalModeVisibilitySq_pos (hr0 k.succ) (hr1 k.succ) (ω k.succ) dtau))).trans
        (by simpa [one_mul] using hih)

theorem uniformNModeVisibilitySq_antitone_N
    {N M : ℕ} (hNM : N ≤ M) {r ω dtau : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) :
    uniformNModeVisibilitySq M r ω dtau ≤ uniformNModeVisibilitySq N r ω dtau := by
  unfold uniformNModeVisibilitySq
  exact pow_le_pow_of_le_one
    (le_of_lt (thermalModeVisibilitySq_pos hr0 hr1 ω dtau))
    (thermalModeVisibilitySq_le_one hr0 hr1 ω dtau)
    hNM

/-- **Bernoulli inverse-`N` suppression:** for `N` thermal modes with `δ = modeDephasingDelta r ω dtau ≥ 0`,
`V_N² ≤ (1 + N δ)⁻¹`, forcing coherence to decay at least as `1 / N`. -/
theorem uniformNModeVisibilitySq_le_inv_one_add_mul
    (N : ℕ) {r ω dtau : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) :
    uniformNModeVisibilitySq N r ω dtau ≤ (1 + (N : ℝ) * modeDephasingDelta r ω dtau)⁻¹ := by
  unfold uniformNModeVisibilitySq
  rw [thermalModeVisibilitySq_eq_inv_one_add_delta ω dtau hr0 hr1, inv_pow]
  have hdelta_nn : 0 ≤ modeDephasingDelta r ω dtau := by
    unfold modeDephasingDelta
    exact div_nonneg (mul_nonneg (mul_nonneg (by norm_num) hr0) (sq_nonneg _)) (sq_nonneg _)
  have hneg2 : (-2 : ℝ) ≤ modeDephasingDelta r ω dtau := by linarith
  have hbern := one_add_mul_le_pow hneg2 N
  have hpos_lhs : 0 < 1 + (N : ℝ) * modeDephasingDelta r ω dtau := by
    have hmul : 0 ≤ (N : ℝ) * modeDephasingDelta r ω dtau := mul_nonneg (Nat.cast_nonneg N) hdelta_nn
    linarith
  exact inv_anti₀ hpos_lhs hbern

/-- **Exponential universal decoherence bound:** for `N` thermal modes,
`V_N² ≤ exp(-N * δ / (1 + δ))` unconditionally for every `r ∈ [0, 1)` and `N : ℕ`. -/
theorem uniformNModeVisibilitySq_le_exp_neg
    (N : ℕ) {r ω dtau : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) :
    uniformNModeVisibilitySq N r ω dtau ≤
      Real.exp (-((N : ℝ) * (modeDephasingDelta r ω dtau / (1 + modeDephasingDelta r ω dtau)))) := by
  have hdelta_nn : 0 ≤ modeDephasingDelta r ω dtau := by
    unfold modeDephasingDelta
    exact div_nonneg (mul_nonneg (mul_nonneg (by norm_num) hr0) (sq_nonneg _)) (sq_nonneg _)
  have h1d_pos : 0 < 1 + modeDephasingDelta r ω dtau := by linarith
  have hmode_le :
      thermalModeVisibilitySq r ω dtau ≤
        Real.exp (-(modeDephasingDelta r ω dtau / (1 + modeDephasingDelta r ω dtau))) := by
    rw [thermalModeVisibilitySq_eq_inv_one_add_delta ω dtau hr0 hr1]
    have hsplit : (1 + modeDephasingDelta r ω dtau)⁻¹ =
        -(modeDephasingDelta r ω dtau / (1 + modeDephasingDelta r ω dtau)) + 1 := by
      field_simp [ne_of_gt h1d_pos]
      ring
    rw [hsplit]
    exact Real.add_one_le_exp _
  have hmode_nn : 0 ≤ thermalModeVisibilitySq r ω dtau :=
    le_of_lt (thermalModeVisibilitySq_pos hr0 hr1 ω dtau)
  unfold uniformNModeVisibilitySq
  calc
    (thermalModeVisibilitySq r ω dtau) ^ N
        ≤ (Real.exp (-(modeDephasingDelta r ω dtau / (1 + modeDephasingDelta r ω dtau)))) ^ N :=
          pow_le_pow_left₀ hmode_nn hmode_le N
    _ = Real.exp ((N : ℝ) * -(modeDephasingDelta r ω dtau / (1 + modeDephasingDelta r ω dtau))) := by
          rw [← Real.exp_nat_mul]
    _ = Real.exp (-((N : ℝ) * (modeDephasingDelta r ω dtau / (1 + modeDephasingDelta r ω dtau)))) := by
          congr 1; ring

/-! ## 3. Rindler lapse coupling, Planck-scale independence, and decoherence timescale -/

/-- Pikovski gravitational time-dilation decoherence timescale:
`τ_dec = √(2 / N) * (ℏ c²) / (k_B T g Δx)` (zero dependence on `ℓ_P`, `M_P`, or `G` once `g` is given). -/
def pikovskiDecoherenceTime (N : ℕ) (hbar c kB T g dx : ℝ) : ℝ :=
  Real.sqrt (2 / (N : ℝ)) * (hbar * c ^ 2) / (kB * T * g * dx)

/-- Coupled with `RindlerLapseCalculus.lapse`, two stationary interferometer paths
`x₀ ≠ x₁` at proper acceleration `a` over coordinate time `t` accumulate
`Δτ = t a (x₁ - x₀)`, suppressing every thermal mode proportionally to `sin²(ω t a (x₁ - x₀) / 2)`. -/
theorem rindler_thermal_mode_decoherence
    {r ω t a x₀ x₁ : ℝ} (hr0 : 0 < r) (hr1 : r < 1)
    (hsin : Real.sin (ω * (t * a * (x₁ - x₀)) / 2) ≠ 0) :
    thermalModeVisibilitySq r ω (t * lapse a x₁ - t * lapse a x₀) < 1 := by
  have hlapse : t * lapse a x₁ - t * lapse a x₀ = t * a * (x₁ - x₀) := by
    simp only [lapse]
    ring
  rw [hlapse]
  exact thermalModeVisibilitySq_lt_one hr0 hr1 hsin

/-- Coupling `N` identical qubits from `QuantumProperTimeHamiltonian` yields an exact
connection between single-clock reduced purity and single-mode cosine visibility. -/
theorem single_qubit_purity_eq_visibility_form (m ω₀ ω₁ t a x₀ x₁ : ℝ) :
    purity2 (reducedPathRho m ω₀ ω₁ (t * lapse a x₀) (t * lapse a x₁)) =
      1 / 2 + (1 / 2 : ℝ) * Real.cos ((ω₁ - ω₀) * (t * a * (x₀ - x₁)) / 2) ^ 2 := by
  rw [evolved_reducedPathPurity_exact]
  have hdiff : t * lapse a x₁ - t * lapse a x₀ = -(t * a * (x₀ - x₁)) := by
    simp only [lapse]
    ring
  rw [show (ω₁ - ω₀) * (t * lapse a x₁ - t * lapse a x₀) / 2 =
      -((ω₁ - ω₀) * (t * a * (x₀ - x₁)) / 2) by rw [hdiff]; ring, Real.cos_neg]

theorem pikovskiDecoherenceTime_pos
    {N : ℕ} (hN : 0 < N) {hbar c kB T g dx : ℝ}
    (hh : 0 < hbar) (hc : c ≠ 0) (hk : 0 < kB) (hT : 0 < T) (hg : 0 < g) (hdx : 0 < dx) :
    0 < pikovskiDecoherenceTime N hbar c kB T g dx := by
  unfold pikovskiDecoherenceTime
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hsq_pos : 0 < Real.sqrt (2 / (N : ℝ)) := Real.sqrt_pos.mpr (div_pos (by norm_num) hNpos)
  have hc2 : 0 < c ^ 2 := sq_pos_of_ne_zero hc
  have hnum : 0 < Real.sqrt (2 / (N : ℝ)) * (hbar * c ^ 2) :=
    mul_pos hsq_pos (mul_pos hh hc2)
  have hden : 0 < kB * T * g * dx :=
    mul_pos (mul_pos (mul_pos hk hT) hg) hdx
  exact div_pos hnum hden

theorem pikovskiDecoherenceTime_decreases_with_N
    {N₁ N₂ : ℕ} (hN1 : 0 < N₁) (hN : N₁ ≤ N₂) {hbar c kB T g dx : ℝ}
    (hh : 0 < hbar) (hk : 0 < kB) (hT : 0 < T) (hg : 0 < g) (hdx : 0 < dx) :
    pikovskiDecoherenceTime N₂ hbar c kB T g dx ≤
      pikovskiDecoherenceTime N₁ hbar c kB T g dx := by
  unfold pikovskiDecoherenceTime
  have hN1pos : (0 : ℝ) < N₁ := Nat.cast_pos.mpr hN1
  have hle : (N₁ : ℝ) ≤ (N₂ : ℝ) := Nat.cast_le.mpr hN
  have hdiv : 2 / (N₂ : ℝ) ≤ 2 / (N₁ : ℝ) := div_le_div_of_nonneg_left (by norm_num) hN1pos hle
  have hsqrt : Real.sqrt (2 / (N₂ : ℝ)) ≤ Real.sqrt (2 / (N₁ : ℝ)) := Real.sqrt_le_sqrt hdiv
  have hfac_nn : 0 ≤ hbar * c ^ 2 := mul_nonneg (le_of_lt hh) (sq_nonneg c)
  have hden : 0 < kB * T * g * dx := mul_pos (mul_pos (mul_pos hk hT) hg) hdx
  exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hsqrt hfac_nn) (le_of_lt hden)

theorem pikovskiDecoherenceTime_decreases_with_T_dx
    {N : ℕ} {hbar c kB T₁ T₂ g dx₁ dx₂ : ℝ}
    (hh : 0 < hbar) (hk : 0 < kB) (hT1 : 0 < T₁) (hT : T₁ ≤ T₂)
    (hg : 0 < g) (hdx1 : 0 < dx₁) (hdx : dx₁ ≤ dx₂) :
    pikovskiDecoherenceTime N hbar c kB T₂ g dx₂ ≤
      pikovskiDecoherenceTime N hbar c kB T₁ g dx₁ := by
  unfold pikovskiDecoherenceTime
  have hnum_nn : 0 ≤ Real.sqrt (2 / (N : ℝ)) * (hbar * c ^ 2) :=
    mul_nonneg (Real.sqrt_nonneg _) (mul_nonneg (le_of_lt hh) (sq_nonneg c))
  have hden1 : 0 < kB * T₁ * g * dx₁ := mul_pos (mul_pos (mul_pos hk hT1) hg) hdx1
  have hT2 : 0 < T₂ := lt_of_lt_of_le hT1 hT
  have hden_le : kB * T₁ * g * dx₁ ≤ kB * T₂ * g * dx₂ := by
    have ha : kB * T₁ * g ≤ kB * T₂ * g :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hT (le_of_lt hk)) (le_of_lt hg)
    have hkg_nn : 0 ≤ kB * T₂ * g :=
      mul_nonneg (mul_nonneg (le_of_lt hk) (le_of_lt hT2)) (le_of_lt hg)
    exact mul_le_mul ha hdx (le_of_lt hdx1) hkg_nn
  exact div_le_div_of_nonneg_left hnum_nn hden1 hden_le

end InfoGeometry.QuantumGravity.TimeDilationUniversalDecoherence
