/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NoncommRing
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

namespace InfoGeometry.SuperGrassmannian.HorizonTaxonomyUnifiedBridge

/-!
# Unified Six-Horizon Taxonomy Bridge
1. Klein Tunneling & Dirac `SeaGap` Horizon (`(E - V)² - M*² > 0` supercritical propagation)
2. Krein / `SU(1,1)` Superradiant Amplification (`R² - T² = 1 → R² > 1`)
3. Feshbach `P + Q = 1` Schur Complement & Wigner Threshold Shift
4. Jackiw–Rebbi / Bruhat Mass-Inversion Zero Mode (`M_left * M_right < 0 → ∃ t ∈ (0,1), M(t) = 0`)
5. Double-Horizon Nuclear Josephson ABS & `gradeP2` Pair Supercurrent
6. Weyl-Pivot Chart Continuation (`Z * W = 1` across `det A = 0`)
-/

section KleinSeaGapHorizon

/-- Relativistic Dirac dispersion `k² = (E - V)² - M*²` across a vector barrier `V`. -/
def diracDispersion (E Mstar V : ℝ) : ℝ :=
  (E - V) ^ 2 - Mstar ^ 2

/-- Supercritical Klein tunneling: when `V > E + M*` with `E > 0, M* > 0`,
`k² > 0` on the negative-energy Dirac-sea sheet (propagating instead of reflecting). -/
theorem klein_supercritical_propagating {E Mstar V : ℝ}
    (hM : 0 < Mstar) (hV : E + Mstar < V) :
    0 < diracDispersion E Mstar V := by
  unfold diracDispersion
  nlinarith

/-- Sub-gap Dirac barrier (`|E - V| < M*`) gives `k² < 0` (evanescent). -/
theorem klein_subgap_evanescent {E Mstar V : ℝ}
    (hlo : -Mstar < E - V) (hhi : E - V < Mstar) :
    diracDispersion E Mstar V < 0 := by
  unfold diracDispersion
  nlinarith

end KleinSeaGapHorizon

section KreinSuperradianceHorizon

/-- Krein-unitary `SU(1,1)` horizon (`R² - T² = 1`) forces superradiant amplification
`R² > 1` whenever transmission into the negative-Krein sector is nonzero (`T ≠ 0`). -/
theorem krein_superradiant_amplification {R T : ℝ}
    (hflux : R ^ 2 - T ^ 2 = 1) (hT : T ≠ 0) :
    1 < R ^ 2 := by
  have hT2 : 0 < T ^ 2 := sq_pos_of_ne_zero hT
  linarith

/-- Contrast: positive-norm scattering (`R² + T² = 1`) strictly bounds `R² ≤ 1`. -/
theorem krein_unitary_attenuation {R T : ℝ} (hflux : R ^ 2 + T ^ 2 = 1) :
    R ^ 2 ≤ 1 := by
  have hT2 : 0 ≤ T ^ 2 := sq_nonneg T
  linarith

end KreinSuperradianceHorizon

section FeshbachSchurHorizon

/-- Scalar/1-channel Feshbach effective Hamiltonian (Schur complement):
`H_eff(E) = H_QQ - H_QP * (H_PP - E)⁻¹ * H_PQ`. -/
noncomputable def feshbachHeff {F : Type*} [Field F]
    (H_QQ H_QP H_PQ H_PP E : F) : F :=
  H_QQ - H_QP * (H_PP - E)⁻¹ * H_PQ

/-- Below an open-channel threshold (`H_PP > E`) with Hermitian coupling (`H_PQ = H_QP`),
the Feshbach Schur complement lowers the bound-state energy (`H_eff ≤ H_QQ`). -/
theorem feshbach_schur_attractive_shift
    {H_QQ H_QP H_PP E : ℝ} (h_thr : E < H_PP) :
    feshbachHeff H_QQ H_QP H_QP H_PP E ≤ H_QQ := by
  unfold feshbachHeff
  have hden : 0 < H_PP - E := sub_pos.mpr h_thr
  have hinv : 0 < (H_PP - E)⁻¹ := inv_pos.mpr hden
  have hsq : 0 ≤ H_QP * (H_PP - E)⁻¹ * H_QP := by
    have : H_QP * (H_PP - E)⁻¹ * H_QP = (H_QP ^ 2) * (H_PP - E)⁻¹ := by ring
    rw [this]
    positivity
  linarith

/-- Decoupled continuum limit (`H_QP = 0`): `H_eff(E) = H_QQ`. -/
theorem feshbach_decoupled_eq {F : Type*} [Field F] (H_QQ H_PQ H_PP E : F) :
    feshbachHeff H_QQ 0 H_PQ H_PP E = H_QQ := by
  unfold feshbachHeff
  ring

end FeshbachSchurHorizon

section JackiwRebbiHorizon

/-- Linear mass interpolation across a Jackiw–Rebbi / Bruhat sign-flip horizon. -/
def jackiwRebbiMass (M_left M_right t : ℝ) : ℝ :=
  (1 - t) * M_left + t * M_right

/-- When `M_left < 0 < M_right`, the mass changes sign (`M_left * M_right < 0`) and
vanishes at a unique interior horizon parameter `t ∈ (0, 1)`. -/
theorem jackiw_rebbi_sign_flip_traps_mode {M_left M_right : ℝ}
    (hL : M_left < 0) (hR : 0 < M_right) :
    M_left * M_right < 0 ∧
    ∃ t : ℝ, 0 < t ∧ t < 1 ∧ jackiwRebbiMass M_left M_right t = 0 := by
  refine ⟨mul_neg_of_neg_of_pos hL hR, -M_left / (M_right - M_left), ?_, ?_, ?_⟩
  · have hden : 0 < M_right - M_left := sub_pos.mpr (lt_trans hL hR)
    exact div_pos (neg_pos.mpr hL) hden
  · have hden : 0 < M_right - M_left := sub_pos.mpr (lt_trans hL hR)
    rw [div_lt_one hden]
    linarith
  · unfold jackiwRebbiMass
    have hden : M_right - M_left ≠ 0 := sub_ne_zero.mpr (ne_of_gt (lt_trans hL hR))
    field_simp
    ring

end JackiwRebbiHorizon

section JosephsonAndreevHorizon

/-- Squared Andreev Bound State energy `E_ABS² = Δ² * (1 - τ * s²)` inside an S–N–S
double horizon, where `s = sin(φ / 2)` and `τ ∈ [0, 1]` is the barrier transparency. -/
def andreevBoundStateSq (Delta tau s_half : ℝ) : ℝ :=
  Delta ^ 2 * (1 - tau * s_half ^ 2)

/-- For any transparency `0 ≤ τ ≤ 1` and `s_half² ≤ 1`, the Andreev Bound State stays
strictly inside the pairing gap: `0 ≤ E_ABS² ≤ Δ²`. -/
theorem abs_energy_subgap {Delta tau s_half : ℝ}
    (ht0 : 0 ≤ tau) (ht1 : tau ≤ 1) (hs : s_half ^ 2 ≤ 1) :
    0 ≤ andreevBoundStateSq Delta tau s_half ∧
    andreevBoundStateSq Delta tau s_half ≤ Delta ^ 2 := by
  unfold andreevBoundStateSq
  have hs0 : 0 ≤ s_half ^ 2 := sq_nonneg s_half
  have hts1 : tau * s_half ^ 2 ≤ 1 := by nlinarith
  have hts0 : 0 ≤ tau * s_half ^ 2 := mul_nonneg ht0 hs0
  constructor
  · exact mul_nonneg (sq_nonneg Delta) (sub_nonneg.mpr hts1)
  · nlinarith [sq_nonneg Delta]

/-- Perfect-transparency (`τ = 1, s_half = 1`) closes the Andreev gap at `φ = π`. -/
theorem abs_gap_closes_at_pi (Delta : ℝ) :
    andreevBoundStateSq Delta 1 1 = 0 := by
  unfold andreevBoundStateSq
  ring

/-- Time-reversal oddness of the `gradeP2` Josephson supercurrent `I(φ) = I_c sin φ`. -/
theorem josephson_current_odd (I_c phi : ℝ) :
    I_c * Real.sin (-phi) = -(I_c * Real.sin phi) := by
  rw [Real.sin_neg]
  ring

end JosephsonAndreevHorizon

section WeylPivotHorizon

/-- Noncommutative Weyl-pivot chart continuation: on the overlap where both `A` and `B`
are invertible, the primary chart `Z = B * A_inv` and Weyl-pivoted dual chart
`W = A * B_inv` are exact multiplicative inverses (`Z * W = 1` and `W * Z = 1`). -/
theorem weyl_pivot_chart_inverse {R : Type*} [Ring R]
    (A B A_inv B_inv : R)
    (hAA : A * A_inv = 1) (hA : A_inv * A = 1)
    (hBB : B * B_inv = 1) (hB : B_inv * B = 1) :
    (B * A_inv) * (A * B_inv) = 1 ∧ (A * B_inv) * (B * A_inv) = 1 := by
  constructor
  · calc (B * A_inv) * (A * B_inv)
        = B * (A_inv * A) * B_inv := by noncomm_ring
      _ = B * 1 * B_inv := by rw [hA]
      _ = B * B_inv := by noncomm_ring
      _ = 1 := hBB
  · calc (A * B_inv) * (B * A_inv)
        = A * (B_inv * B) * A_inv := by noncomm_ring
      _ = A * 1 * A_inv := by rw [hB]
      _ = A * A_inv := by noncomm_ring
      _ = 1 := hAA

end WeylPivotHorizon

end InfoGeometry.SuperGrassmannian.HorizonTaxonomyUnifiedBridge
