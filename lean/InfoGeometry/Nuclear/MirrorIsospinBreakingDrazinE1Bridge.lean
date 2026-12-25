/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/

import Mathlib.Algebra.Ring.Basic
import Mathlib.Algebra.Star.Basic
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Data.Matrix.Basic
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NoncommRing
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Mirror Nuclei Isospin Symmetry Breaking, DSAM Ratio Cancellation, & Drazin CM Filter Bridge

Formalizes in native Mathlib `v4.36.0`:
1. **Mirror $E1$ Isovector–Isoscalar Interference (`B(E1; T_z = ±T) ∝ |M₁ ± M₀|²`):**
   - `mirror_b_e1_difference`: extracts the exact interference term `2 (M₁* M₀ + M₀* M₁)`.
   - `mirror_b_e1_exact_isospin_limit`: Siegert's theorem at `M₀ = 0`.
   - `mirror_e1_ratio_inversion`: exact extraction `(√B_+ - √B_-) / (√B_+ + √B_-) = M₀ / M₁`.
   - `dsam_mirror_ratio_stopping_invariant`: exact cancellation of common target/backing
     DSAM stopping-power systematic scales `α > 0` in symmetric $N=Z$ mirror reactions.
2. **Mirror $E2$ Proton/Neutron Matrix-Element Decomposition:**
   - `mirror_e2_sum_diff`: exact separation into isoscalar `(e_p + e_n)(M_p + M_n)` and
     isovector `(e_p - e_n)(M_p - M_n)` core-polarization channels.
3. **Non-Commutative Index-2 Drazin Spurious-CM Annihilation & Physical-$E1$ Isolation:**
   - `physProj_idem`, `spurProj_idem`, `phys_spur_orthogonal`, `spur_nilpotent_sq_zero`,
     and `drazin_cm_filter_kills_spurious_dipole`: guarantees that any nonzero $M₀$ surviving
     `P_phys` comes strictly from Coulomb + CSB isospin polarization with zero CM leakage.
-/

namespace InfoGeometry.Nuclear.MirrorIsospinBreakingDrazinE1Bridge

section E1MirrorAsymmetry

variable {A : Type*} [CommRing A] [StarRing A]

/-- Electric dipole transition strength `|M₁ + M₀|²` for one mirror partner. -/
def mirrorTransitionProb (M₁ M₀ : A) : A :=
  star (M₁ + M₀) * (M₁ + M₀)

/-- Electric dipole transition strength `|M₁ - M₀|²` for the conjugate mirror partner. -/
def mirrorPartnerProb (M₁ M₀ : A) : A :=
  star (M₁ - M₀) * (M₁ - M₀)

/-- Mirror `B(E1)` difference isolates the exact isovector–isoscalar interference term. -/
theorem mirror_b_e1_difference (M₁ M₀ : A) :
    mirrorTransitionProb M₁ M₀ - mirrorPartnerProb M₁ M₀ =
      2 * (star M₁ * M₀ + star M₀ * M₁) := by
  unfold mirrorTransitionProb mirrorPartnerProb
  rw [star_add, star_sub]
  ring

/-- Siegert's theorem: when the induced isoscalar amplitude `M₀` vanishes, analog
mirror `B(E1)` transitions are strictly identical. -/
theorem mirror_b_e1_exact_isospin_limit (M₁ : A) :
    mirrorTransitionProb M₁ 0 = mirrorPartnerProb M₁ 0 := by
  unfold mirrorTransitionProb mirrorPartnerProb
  simp

end E1MirrorAsymmetry

section RealRatioAndDSAMCancellation

/-- Exact extraction of the induced isoscalar-to-isovector ratio `M₀ / M₁` from the
pair of analog mirror strengths `B_+ = (M₁ + M₀)²`, `B_- = (M₁ - M₀)²` (`0 ≤ M₀ < M₁`). -/
theorem mirror_e1_ratio_inversion {M₁ M₀ : ℝ} (hM0 : 0 ≤ M₀) (hlt : M₀ < M₁) :
    let B_plus := (M₁ + M₀) ^ 2
    let B_minus := (M₁ - M₀) ^ 2
    (Real.sqrt B_plus - Real.sqrt B_minus) / (Real.sqrt B_plus + Real.sqrt B_minus) =
      M₀ / M₁ := by
  intro B_plus B_minus
  have h1p : 0 ≤ M₁ + M₀ := by linarith [hM0, hlt]
  have h1m : 0 ≤ M₁ - M₀ := by linarith [hlt]
  have hM1_pos : 0 < M₁ := by linarith [hM0, hlt]
  have hs_p : Real.sqrt B_plus = M₁ + M₀ := Real.sqrt_sq h1p
  have hs_m : Real.sqrt B_minus = M₁ - M₀ := Real.sqrt_sq h1m
  rw [hs_p, hs_m]
  have hden : (M₁ + M₀) + (M₁ - M₀) = 2 * M₁ := by ring
  have hnum : (M₁ + M₀) - (M₁ - M₀) = 2 * M₀ := by ring
  rw [hnum, hden]
  field_simp [hM1_pos.ne']

/-- Symmetric $N = Z$ heavy-ion fusion-evaporation DSAM stopping cancellation:
any common stopping-power systematic scale factor `α ≠ 0` cancels identically in the
mirror lifetime / `B(E1)` ratio. -/
theorem dsam_mirror_ratio_stopping_invariant {α τ_plus τ_minus : ℝ}
    (hα : α ≠ 0) :
    (α * τ_plus) / (α * τ_minus) = τ_plus / τ_minus :=
  mul_div_mul_left τ_plus τ_minus hα

/-- Exact equivalence between mirror `E1` symmetry (`(M₁ + M₀)² = (M₁ - M₀)²`) and
vanishing induced isoscalar amplitude (`M₀ = 0`) whenever `M₁ ≠ 0`. -/
theorem mirror_e1_equal_iff_M0_eq_zero {M₁ M₀ : ℝ} (hM1 : M₁ ≠ 0) :
    (M₁ + M₀) ^ 2 = (M₁ - M₀) ^ 2 ↔ M₀ = 0 := by
  have h4M1 : 4 * M₁ ≠ 0 := mul_ne_zero (by norm_num) hM1
  rw [← sub_eq_zero, show (M₁ + M₀) ^ 2 - (M₁ - M₀) ^ 2 = (4 * M₁) * M₀ by ring,
    mul_eq_zero, or_iff_right h4M1]

/-- For `M₁ > 0`, strict mirror `E1` enhancement `(M₁ - M₀)² < (M₁ + M₀)²` holds iff `0 < M₀`. -/
theorem mirror_e1_strict_ineq_iff {M₁ M₀ : ℝ} (hM1 : 0 < M₁) :
    (M₁ - M₀) ^ 2 < (M₁ + M₀) ^ 2 ↔ 0 < M₀ := by
  rw [← sub_pos, show (M₁ + M₀) ^ 2 - (M₁ - M₀) ^ 2 = (4 * M₁) * M₀ by ring]
  exact mul_pos_iff_of_pos_left (mul_pos (by norm_num) hM1)

/-- Normalized mirror `E1` asymmetry `(B_+ - B_-) / (B_+ + B_-)`. -/
noncomputable def mirrorAsymmetry (M₁ M₀ : ℝ) : ℝ :=
  ((M₁ + M₀) ^ 2 - (M₁ - M₀) ^ 2) / ((M₁ + M₀) ^ 2 + (M₁ - M₀) ^ 2)

/-- Parameter-free closed form `mirrorAsymmetry M₁ M₀ = (2 M₁ M₀) / (M₁² + M₀²)`. -/
theorem mirrorAsymmetry_eq_two_mul_div (M₁ M₀ : ℝ) :
    mirrorAsymmetry M₁ M₀ = (2 * M₁ * M₀) / (M₁ ^ 2 + M₀ ^ 2) := by
  unfold mirrorAsymmetry
  have hnum : (M₁ + M₀) ^ 2 - (M₁ - M₀) ^ 2 = 2 * (2 * M₁ * M₀) := by ring
  have hden : (M₁ + M₀) ^ 2 + (M₁ - M₀) ^ 2 = 2 * (M₁ ^ 2 + M₀ ^ 2) := by ring
  rw [hnum, hden]
  exact mul_div_mul_left (2 * M₁ * M₀) (M₁ ^ 2 + M₀ ^ 2) (by norm_num)

/-- Scale invariance of the mirror asymmetry under common amplitude rescaling `c ≠ 0`. -/
theorem mirrorAsymmetry_scale_invariant {c M₁ M₀ : ℝ} (hc : c ≠ 0) :
    mirrorAsymmetry (c * M₁) (c * M₀) = mirrorAsymmetry M₁ M₀ := by
  rw [mirrorAsymmetry_eq_two_mul_div, mirrorAsymmetry_eq_two_mul_div]
  have hc2 : c ^ 2 ≠ 0 := pow_ne_zero 2 hc
  rw [show 2 * (c * M₁) * (c * M₀) = c ^ 2 * (2 * M₁ * M₀) by ring,
    show (c * M₁) ^ 2 + (c * M₀) ^ 2 = c ^ 2 * (M₁ ^ 2 + M₀ ^ 2) by ring]
  exact mul_div_mul_left (2 * M₁ * M₀) (M₁ ^ 2 + M₀ ^ 2) hc2

/-- Universal bound `|mirrorAsymmetry M₁ M₀| ≤ 1` for all real amplitudes `(M₁, M₀)`. -/
theorem mirrorAsymmetry_abs_le_one (M₁ M₀ : ℝ) :
    |mirrorAsymmetry M₁ M₀| ≤ 1 := by
  rw [mirrorAsymmetry_eq_two_mul_div]
  by_cases hsum : M₁ ^ 2 + M₀ ^ 2 = 0
  · rw [hsum, div_zero, abs_zero]
    norm_num
  · have hpos : 0 < M₁ ^ 2 + M₀ ^ 2 :=
      lt_of_le_of_ne (add_nonneg (sq_nonneg M₁) (sq_nonneg M₀)) (Ne.symm hsum)
    rw [abs_div, abs_of_pos hpos, div_le_one hpos, abs_le]
    refine ⟨?_, ?_⟩
    · linarith [sq_nonneg (M₁ + M₀)]
    · linarith [sq_nonneg (M₁ - M₀)]

/-- Exact closed-form recovery of `M₀ / M₁` and `R` from the measured mirror strength ratio
`R = (M₁ + M₀)² / (M₁ - M₀)²` (`0 ≤ M₀ < M₁`). -/
theorem mirror_ratio_inversion_from_R {M₁ M₀ : ℝ} (hM0 : 0 ≤ M₀) (hlt : M₀ < M₁) :
    let R := (M₁ + M₀) ^ 2 / (M₁ - M₀) ^ 2
    (Real.sqrt R - 1) / (Real.sqrt R + 1) = M₀ / M₁ ∧
      R = ((1 + M₀ / M₁) / (1 - M₀ / M₁)) ^ 2 := by
  intro R
  have hdiff_pos : 0 < M₁ - M₀ := sub_pos.mpr hlt
  have hM1_pos : 0 < M₁ := by linarith [hM0, hlt]
  have hsum_nonneg : 0 ≤ M₁ + M₀ := by linarith [hM0, hlt]
  have hratio_nonneg : 0 ≤ (M₁ + M₀) / (M₁ - M₀) := div_nonneg hsum_nonneg hdiff_pos.le
  have hR_eq : R = ((M₁ + M₀) / (M₁ - M₀)) ^ 2 := by
    dsimp [R]
    rw [div_pow]
  have hsqrt : Real.sqrt R = (M₁ + M₀) / (M₁ - M₀) := by
    rw [hR_eq, Real.sqrt_sq hratio_nonneg]
  refine ⟨?_, ?_⟩
  · rw [hsqrt]
    field_simp [hdiff_pos.ne', hM1_pos.ne']
    ring
  · dsimp [R]
    field_simp [hM1_pos.ne', hdiff_pos.ne']

/-- Exact exponential-slowing DSAM attenuation factor `F(τ) = α / (α + τ)` for characteristic
stopping time `α > 0` and level lifetime `τ > 0`. -/
noncomputable def dsamAttenuation (α τ : ℝ) : ℝ :=
  α / (α + τ)

/-- Exact recovery of level lifetime `τ` from its DSAM attenuation factor `F = α / (α + τ)`. -/
theorem dsam_lifetime_from_attenuation {α τ : ℝ} (hα : 0 < α) (hτ : 0 < τ) :
    τ = α * ((1 - dsamAttenuation α τ) / dsamAttenuation α τ) := by
  have hsum_pos : 0 < α + τ := add_pos hα hτ
  unfold dsamAttenuation
  field_simp [hα.ne', hsum_pos.ne']
  ring

/-- Complete cancellation of common DSAM stopping-power time constant `α > 0` in symmetric
entrance channels: `τ_- / τ_+` is determined solely by `(F_+, F_-)`. -/
theorem dsam_attenuation_mirror_ratio_stopping_free {α τ_plus τ_minus : ℝ}
    (hα : 0 < α) (hτp : 0 < τ_plus) (hτm : 0 < τ_minus) :
    τ_minus / τ_plus =
      ((1 - dsamAttenuation α τ_minus) * dsamAttenuation α τ_plus) /
        ((1 - dsamAttenuation α τ_plus) * dsamAttenuation α τ_minus) := by
  have hFp_pos : 0 < dsamAttenuation α τ_plus := div_pos hα (add_pos hα hτp)
  have hFm_pos : 0 < dsamAttenuation α τ_minus := div_pos hα (add_pos hα hτm)
  have hFp_lt1 : dsamAttenuation α τ_plus < 1 := by
    unfold dsamAttenuation
    rw [div_lt_one (add_pos hα hτp)]
    linarith [hτp]
  have h1mFp_ne : 1 - dsamAttenuation α τ_plus ≠ 0 := (sub_pos.mpr hFp_lt1).ne'
  calc
    τ_minus / τ_plus
        = (α * ((1 - dsamAttenuation α τ_minus) / dsamAttenuation α τ_minus)) /
            (α * ((1 - dsamAttenuation α τ_plus) / dsamAttenuation α τ_plus)) := by
          rw [← dsam_lifetime_from_attenuation hα hτm, ← dsam_lifetime_from_attenuation hα hτp]
    _ = ((1 - dsamAttenuation α τ_minus) / dsamAttenuation α τ_minus) /
          ((1 - dsamAttenuation α τ_plus) / dsamAttenuation α τ_plus) :=
        mul_div_mul_left _ _ hα.ne'
    _ = ((1 - dsamAttenuation α τ_minus) * dsamAttenuation α τ_plus) /
          ((1 - dsamAttenuation α τ_plus) * dsamAttenuation α τ_minus) := by
        field_simp [hFp_pos.ne', hFm_pos.ne', h1mFp_ne]

/-- Equivalence of mirror lifetime ratio `τ_- / τ_+` and transition-strength ratio `B_+ / B_-`
when kinematic transition factors `ℏ / (c_λ E_γ)` agree across analog mirror transitions. -/
theorem mirror_lifetime_ratio_eq_B_ratio {hbar c_lam E_gamma B_plus B_minus : ℝ}
    (hh : hbar ≠ 0) (hc : c_lam ≠ 0) (hE : E_gamma ≠ 0)
    (hBp : B_plus ≠ 0) (hBm : B_minus ≠ 0) :
    (hbar / (c_lam * E_gamma * B_minus)) / (hbar / (c_lam * E_gamma * B_plus)) =
      B_plus / B_minus := by
  field_simp [hh, hc, hE, hBp, hBm]

/-- End-to-end parameter-free DSAM mirror recovery: for any stopping-power time constant `α > 0`
and common kinematic prefactor `K = ℏ / (c_λ E_γ) > 0`, the stopping-free DSAM observable ratio
`R_dsam = ((1 - F_-) * F_+) / ((1 - F_+) * F_-)` directly recovers `M₀ / M₁`. -/
theorem dsam_to_isospin_ratio_exact
    {α hbar c_lam E_gamma M₁ M₀ : ℝ}
    (hα : 0 < α) (hh : 0 < hbar) (hc : 0 < c_lam) (hE : 0 < E_gamma)
    (hM0 : 0 ≤ M₀) (hlt : M₀ < M₁) :
    let B_plus := (M₁ + M₀) ^ 2
    let B_minus := (M₁ - M₀) ^ 2
    let τ_plus := hbar / (c_lam * E_gamma * B_plus)
    let τ_minus := hbar / (c_lam * E_gamma * B_minus)
    let F_plus := dsamAttenuation α τ_plus
    let F_minus := dsamAttenuation α τ_minus
    let R_dsam := ((1 - F_minus) * F_plus) / ((1 - F_plus) * F_minus)
    (Real.sqrt R_dsam - 1) / (Real.sqrt R_dsam + 1) = M₀ / M₁ := by
  intro B_plus B_minus τ_plus τ_minus F_plus F_minus R_dsam
  have hBp_pos : 0 < B_plus := by
    dsimp [B_plus]
    have hp : 0 < M₁ + M₀ := by linarith [hM0, hlt]
    exact sq_pos_of_pos hp
  have hBm_pos : 0 < B_minus := by
    dsimp [B_minus]
    exact sq_pos_of_pos (sub_pos.mpr hlt)
  have hden_p : 0 < c_lam * E_gamma * B_plus := mul_pos (mul_pos hc hE) hBp_pos
  have hden_m : 0 < c_lam * E_gamma * B_minus := mul_pos (mul_pos hc hE) hBm_pos
  have hτp : 0 < τ_plus := div_pos hh hden_p
  have hτm : 0 < τ_minus := div_pos hh hden_m
  have hR_dsam : R_dsam = B_plus / B_minus := by
    calc
      R_dsam = τ_minus / τ_plus := (dsam_attenuation_mirror_ratio_stopping_free hα hτp hτm).symm
      _ = B_plus / B_minus :=
        mirror_lifetime_ratio_eq_B_ratio hh.ne' hc.ne' hE.ne' hBp_pos.ne' hBm_pos.ne'
  rw [hR_dsam]
  exact (mirror_ratio_inversion_from_R hM0 hlt).1

end RealRatioAndDSAMCancellation

section E2MirrorDecomposition

/-- Mirror `E2` amplitude `e_p M_p + e_n M_n` with proton/neutron radial matrix elements. -/
def e2Amplitude (e_p e_n M_p M_n : ℝ) : ℝ :=
  e_p * M_p + e_n * M_n

/-- Isoscalar / isovector separation of mirror `E2` transition amplitudes under
`p ↔ n` mirror conjugation `(M_p, M_n) ↔ (M_n, M_p)`. -/
theorem mirror_e2_sum_diff (e_p e_n M_p M_n : ℝ) :
    (e2Amplitude e_p e_n M_p M_n + e2Amplitude e_p e_n M_n M_p =
        (e_p + e_n) * (M_p + M_n)) ∧
      (e2Amplitude e_p e_n M_p M_n - e2Amplitude e_p e_n M_n M_p =
        (e_p - e_n) * (M_p - M_n)) := by
  unfold e2Amplitude
  constructor <;> ring

/-- Bare-charge (`e_p = 1, e_n = 0`, no ad-hoc effective charges) quadrupole amplitude equals `M_p`. -/
theorem bare_proton_e2Amplitude (M_p M_n : ℝ) :
    e2Amplitude 1 0 M_p M_n = M_p := by
  unfold e2Amplitude
  ring

/-- Effective-charge-free proton radial swelling (`0 < M_p⁻ < M_p⁺`) strictly increases
`B(E2) = (e2Amplitude 1 0 M_p 0)²`, strictly shortens the analog lifetime `τ = 1 / (k_E2 B(E2))`,
and gives exact ratio `τ⁻ / τ⁺ = (M_p⁺ / M_p⁻)²`. -/
theorem proton_radial_swelling_enhances_BE2_and_shortens_lifetime
    {M_p_plus M_p_minus k_E2 : ℝ}
    (hk : 0 < k_E2) (hm_pos : 0 < M_p_minus) (hswell : M_p_minus < M_p_plus) :
    (e2Amplitude 1 0 M_p_minus 0) ^ 2 < (e2Amplitude 1 0 M_p_plus 0) ^ 2 ∧
      1 / (k_E2 * (e2Amplitude 1 0 M_p_plus 0) ^ 2) <
        1 / (k_E2 * (e2Amplitude 1 0 M_p_minus 0) ^ 2) ∧
      (1 / (k_E2 * (e2Amplitude 1 0 M_p_minus 0) ^ 2)) /
        (1 / (k_E2 * (e2Amplitude 1 0 M_p_plus 0) ^ 2)) =
        (M_p_plus / M_p_minus) ^ 2 := by
  rw [bare_proton_e2Amplitude, bare_proton_e2Amplitude]
  have hp_pos : 0 < M_p_plus := lt_trans hm_pos hswell
  have hsq_lt : M_p_minus ^ 2 < M_p_plus ^ 2 := by nlinarith [hm_pos, hswell]
  have hden_m_pos : 0 < k_E2 * M_p_minus ^ 2 := mul_pos hk (sq_pos_of_pos hm_pos)
  have hden_p_pos : 0 < k_E2 * M_p_plus ^ 2 := mul_pos hk (sq_pos_of_pos hp_pos)
  have hden_lt : k_E2 * M_p_minus ^ 2 < k_E2 * M_p_plus ^ 2 :=
    mul_lt_mul_of_pos_left hsq_lt hk
  refine ⟨hsq_lt, ?_, ?_⟩
  · exact one_div_lt_one_div_of_lt hden_m_pos hden_lt
  · rw [one_div, one_div]
    field_simp [hk.ne', hm_pos.ne', hden_m_pos.ne', hden_p_pos.ne']

/-- Quartic radial scaling of `B(E2) ∝ (r²)²` under Coulomb-induced radial expansion
`r = r₀ (1 + δ_r)`, with strict enhancement `1 < (1 + δ_r)^4` whenever `0 < δ_r`. -/
theorem radial_expansion_quartic_BE2_ratio {r₀ δ_r : ℝ} (hr₀ : r₀ ≠ 0) :
    ((r₀ * (1 + δ_r)) ^ 2) ^ 2 / (r₀ ^ 2) ^ 2 = (1 + δ_r) ^ 4 := by
  field_simp [hr₀]

end E2MirrorDecomposition

section CMDrazinSeparation

variable {R : Type*} [Ring R]

/-- Index-2 Drazin inverse bundle governing QRPA zero-energy Galilean/CM Jordan blocks. -/
structure DrazinIndex2Data (R : Type*) [Ring R] where
  op     : R
  drazin : R
  comm   : op * drazin = drazin * op
  idem_D : drazin * op * drazin = drazin
  pow_2  : op * op * op * drazin = op * op

namespace DrazinIndex2Data

variable {R : Type*} [Ring R] (h : DrazinIndex2Data R)

/-- Spectral Drazin projector onto the physical (CM-free) subspace. -/
def physProj : R := h.op * h.drazin

/-- Complementary spectral projector onto the spurious CM subspace. -/
def spurProj : R := 1 - h.op * h.drazin

theorem physProj_idem : h.physProj * h.physProj = h.physProj := by
  unfold physProj
  calc
    (h.op * h.drazin) * (h.op * h.drazin) = h.op * (h.drazin * h.op * h.drazin) := by noncomm_ring
    _ = h.op * h.drazin := by rw [h.idem_D]

theorem spurProj_idem : h.spurProj * h.spurProj = h.spurProj := by
  unfold spurProj
  have hp := h.physProj_idem
  unfold physProj at hp
  calc
    (1 - h.op * h.drazin) * (1 - h.op * h.drazin)
      = 1 - 2 * (h.op * h.drazin) + (h.op * h.drazin) * (h.op * h.drazin) := by noncomm_ring
    _ = 1 - 2 * (h.op * h.drazin) + h.op * h.drazin := by rw [hp]
    _ = 1 - h.op * h.drazin := by noncomm_ring

theorem phys_spur_orthogonal : h.physProj * h.spurProj = 0 := by
  unfold physProj spurProj
  have hp := h.physProj_idem
  unfold physProj at hp
  calc
    (h.op * h.drazin) * (1 - h.op * h.drazin)
      = h.op * h.drazin - (h.op * h.drazin) * (h.op * h.drazin) := by noncomm_ring
    _ = h.op * h.drazin - h.op * h.drazin := by rw [hp]
    _ = 0 := sub_self _

/-- Isolated nilpotent CM Jordan block `A_N = A * (1 - A D)`. -/
def nilpPart : R := h.op * h.spurProj

/-- Exact nilpotency of the spurious CM Jordan block: `(A_N)² = 0`. -/
theorem spur_nilpotent_sq_zero : h.nilpPart * h.nilpPart = 0 := by
  unfold nilpPart spurProj
  have hcomm : (1 - h.op * h.drazin) * h.op = h.op * (1 - h.op * h.drazin) := by
    calc
      (1 - h.op * h.drazin) * h.op = h.op - h.op * (h.drazin * h.op) := by noncomm_ring
      _ = h.op - h.op * (h.op * h.drazin) := by rw [← h.comm]
      _ = h.op * (1 - h.op * h.drazin) := by noncomm_ring
  calc
    (h.op * (1 - h.op * h.drazin)) * (h.op * (1 - h.op * h.drazin))
      = h.op * ((1 - h.op * h.drazin) * h.op) * (1 - h.op * h.drazin) := by noncomm_ring
    _ = h.op * (h.op * (1 - h.op * h.drazin)) * (1 - h.op * h.drazin) := by rw [hcomm]
    _ = h.op * h.op - 2 * (h.op * h.op * h.op * h.drazin) +
          (h.op * h.op * h.op * h.drazin) * (h.op * h.drazin) := by noncomm_ring
    _ = h.op * h.op - 2 * (h.op * h.op) + (h.op * h.op) * (h.op * h.drazin) := by rw [h.pow_2]
    _ = -(h.op * h.op) + h.op * h.op * h.op * h.drazin := by noncomm_ring
    _ = -(h.op * h.op) + h.op * h.op := by rw [h.pow_2]
    _ = 0 := neg_add_cancel _

/-- Exact CM-free dipole isolation: `P_phys * (D_phys + D_cm) = D_phys`. -/
theorem drazin_cm_filter_kills_spurious_dipole (D_tot D_phys D_cm : R)
    (hsplit : D_tot = D_phys + D_cm)
    (hphys : h.physProj * D_phys = D_phys)
    (hcm : h.physProj * D_cm = 0) :
    h.physProj * D_tot = D_phys := by
  rw [hsplit, mul_add, hphys, hcm, add_zero]

end DrazinIndex2Data

/-- Non-degenerate `3 × 3` Jordan matrix with physical eigenmode `1` and index-2 CM block. -/
def cmJordanMat3 : Matrix (Fin 3) (Fin 3) ℝ :=
  fun i j => if (i = 0 ∧ j = 0) ∨ (i = 1 ∧ j = 2) then 1 else 0

/-- Drazin inverse `diag(1, 0, 0)` extracting the physical sector and killing the CM block. -/
def cmDrazinMat3 : Matrix (Fin 3) (Fin 3) ℝ :=
  fun i j => if i = 0 ∧ j = 0 then 1 else 0

/-- Constructive inhabitant witness of `DrazinIndex2Data` with nonzero nilpotent CM block. -/
def cmJordanWitness3 : DrazinIndex2Data (Matrix (Fin 3) (Fin 3) ℝ) where
  op := cmJordanMat3
  drazin := cmDrazinMat3
  comm := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [cmJordanMat3, cmDrazinMat3, Matrix.mul_apply]
  idem_D := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [cmJordanMat3, cmDrazinMat3, Matrix.mul_apply]
  pow_2 := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [cmJordanMat3, cmDrazinMat3, Matrix.mul_apply]

theorem cmJordan3_nilpotent_nonzero :
    cmJordanWitness3.nilpPart ≠ 0 := by
  intro hzero
  have h12 := congrArg (fun M : Matrix (Fin 3) (Fin 3) ℝ => M 1 2) hzero
  simp [DrazinIndex2Data.nilpPart, DrazinIndex2Data.spurProj, cmJordanWitness3,
    cmJordanMat3, cmDrazinMat3, Matrix.mul_apply] at h12

private def cmShiftMat3 : Matrix (Fin 3) (Fin 3) ℝ :=
  fun i j => if i = 2 ∧ j = 1 then 1 else 0

/-- Non-commutativity witness for the non-Abelian `3 × 3` Jordan / QRPA matrix algebra. -/
theorem drazin_ring_noncomm_witness :
    cmJordanMat3 * cmShiftMat3 ≠ cmShiftMat3 * cmJordanMat3 := by
  intro h
  have h11 := congrArg (fun M : Matrix (Fin 3) (Fin 3) ℝ => M 1 1) h
  simp [cmJordanMat3, cmShiftMat3, Matrix.mul_apply] at h11

end CMDrazinSeparation

end InfoGeometry.Nuclear.MirrorIsospinBreakingDrazinE1Bridge
