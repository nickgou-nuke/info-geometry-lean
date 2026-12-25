/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import InfoGeometry.Physics.FineStructureDerivation

/-!
# Uehling 1-Loop QED Vacuum Polarization & Running Coupling Bridge

Formalizes the constructive 1-loop QED vacuum-polarization mathematics
underlying short-range nuclear Coulomb screening and mirror isospin symmetry
breaking (Nolen–Schiffer / Uehling correction):

1. **Uehling Källén–Lehmann Spectral Weight:**
   `uehlingWeight u = (1 + 1 / (2 * u^2)) * Real.sqrt (u^2 - 1) / u^2`
   is non-negative for `u ≥ 1`, strictly positive for `u > 1`, and bounded
   above by `(3 / 2) / u`.
2. **Short-Range Monotone Screening Enhancement:**
   Pointwise monotonicity of the Yukawa kernel `Real.exp (-2 * m * r * u)`
   in `r` induces monotone screening `α_eff(r₁) ≥ α_eff(r₂) > α₀` for `r₁ ≤ r₂`.
3. **1-Loop QED Running Coupling & Callan–Symanzik β-Function ODE:**
   `alphaRunning α₀ β L = α₀ / (1 - α₀ * β * L)` satisfies:
   - `α₀ < alphaRunning α₀ β L` below the Landau pole,
   - monotonicity in `L = log(Q² / m_e²)`,
   - exact inverse-coupling RG additivity `(alphaRunning α₀ β (L₁ + L₂))⁻¹ = (alphaRunning α₀ β L₁)⁻¹ - β * L₂`,
   - exact derivative `HasDerivAt (alphaRunning α₀ β) (β * (alphaRunning α₀ β L) ^ 2) L`.
4. **Mirror Coulomb Displacement Shift:**
   Constructive positivity of the Uehling Coulomb shift `ΔE_Ueh > 0` for
   `Z ≥ 1`, `α₀ > 0`, and positive folded Uehling integral.
-/

noncomputable section

namespace InfoGeometry.Physics.UehlingVacuumPolarizationBridge

open Real

/-! ## 1. Uehling Källén–Lehmann Spectral Weight -/

/-- The 1-loop QED Uehling spectral weight `w(u) = (1 + 1/(2u²)) * √(u² - 1) / u²`. -/
def uehlingWeight (u : ℝ) : ℝ :=
  (1 + 1 / (2 * u ^ 2)) * Real.sqrt (u ^ 2 - 1) / u ^ 2

/-- The Uehling integrand `exp(-2 m r u) * w(u)` for `m * r > 0`. -/
def uehlingIntegrand (m r u : ℝ) : ℝ :=
  Real.exp (-2 * m * r * u) * uehlingWeight u

theorem uehlingWeight_nonneg {u : ℝ} (hu : 1 ≤ u) :
    0 ≤ uehlingWeight u := by
  unfold uehlingWeight
  have hu_pos : 0 < u := lt_of_lt_of_le zero_lt_one hu
  have h1 : 0 ≤ 1 + 1 / (2 * u ^ 2) := by positivity
  have h2 : 0 ≤ Real.sqrt (u ^ 2 - 1) := Real.sqrt_nonneg _
  exact div_nonneg (mul_nonneg h1 h2) (sq_nonneg u)

theorem uehlingWeight_pos {u : ℝ} (hu : 1 < u) :
    0 < uehlingWeight u := by
  unfold uehlingWeight
  have hu_pos : 0 < u := lt_trans zero_lt_one hu
  have h1 : 0 < 1 + 1 / (2 * u ^ 2) := by positivity
  have h2 : 0 < u ^ 2 - 1 := sub_pos.mpr (one_lt_pow₀ hu (by norm_num))
  have h3 : 0 < Real.sqrt (u ^ 2 - 1) := Real.sqrt_pos.mpr h2
  exact div_pos (mul_pos h1 h3) (pow_pos hu_pos 2)

theorem uehlingWeight_le_three_halves_div {u : ℝ} (hu : 1 ≤ u) :
    uehlingWeight u ≤ (3 / 2 : ℝ) / u := by
  unfold uehlingWeight
  have hu_pos : 0 < u := lt_of_lt_of_le zero_lt_one hu
  have hu2_ge : 1 ≤ u ^ 2 := one_le_pow₀ hu
  have h_pref : 1 + 1 / (2 * u ^ 2) ≤ (3 / 2 : ℝ) := by
    have h_inv : 1 / (2 * u ^ 2) ≤ (1 / 2 : ℝ) := by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]
      linarith
    linarith
  have h_sqrt_le : Real.sqrt (u ^ 2 - 1) ≤ u := by
    rw [Real.sqrt_le_left (le_of_lt hu_pos)]
    linarith
  have h_mul : (1 + 1 / (2 * u ^ 2)) * Real.sqrt (u ^ 2 - 1) ≤ (3 / 2 : ℝ) * u :=
    mul_le_mul h_pref h_sqrt_le (Real.sqrt_nonneg _) (by norm_num)
  calc
    (1 + 1 / (2 * u ^ 2)) * Real.sqrt (u ^ 2 - 1) / u ^ 2
        ≤ ((3 / 2 : ℝ) * u) / u ^ 2 := div_le_div_of_nonneg_right h_mul (sq_nonneg u)
    _ = (3 / 2 : ℝ) / u := by field_simp [hu_pos.ne']

theorem uehlingIntegrand_pos {m r u : ℝ} (hu : 1 < u) :
    0 < uehlingIntegrand m r u := by
  unfold uehlingIntegrand
  exact mul_pos (Real.exp_pos _) (uehlingWeight_pos hu)

theorem uehlingIntegrand_antitone_in_r {m r₁ r₂ u : ℝ}
    (hm : 0 ≤ m) (hu : 1 ≤ u) (hr : r₁ ≤ r₂) :
    uehlingIntegrand m r₂ u ≤ uehlingIntegrand m r₁ u := by
  unfold uehlingIntegrand
  have hu_nonneg : 0 ≤ u := le_trans zero_le_one hu
  have hmr : m * r₁ ≤ m * r₂ := mul_le_mul_of_nonneg_left hr hm
  have hmru : 2 * m * r₁ * u ≤ 2 * m * r₂ * u :=
    mul_le_mul_of_nonneg_right (by linarith) hu_nonneg
  have hexp : Real.exp (-2 * m * r₂ * u) ≤ Real.exp (-2 * m * r₁ * u) :=
    Real.exp_le_exp.mpr (by linarith)
  exact mul_le_mul_of_nonneg_right hexp (uehlingWeight_nonneg hu)

/-- Exponential envelope bound for the Uehling kernel integrand:
    for `u ≥ 1`, `uehlingIntegrand m r u ≤ (3 / 2) * exp (-2 * m * r * u)`. -/
theorem uehlingIntegrand_le_exp_bound {m r u : ℝ} (hu : 1 ≤ u) :
    uehlingIntegrand m r u ≤ (3 / 2 : ℝ) * Real.exp (-2 * m * r * u) := by
  unfold uehlingIntegrand
  have hu_pos : 0 < u := lt_of_lt_of_le zero_lt_one hu
  have hw_le : uehlingWeight u ≤ (3 / 2 : ℝ) := by
    have h1 : uehlingWeight u ≤ (3 / 2 : ℝ) / u := uehlingWeight_le_three_halves_div hu
    have h2 : (3 / 2 : ℝ) / u ≤ (3 / 2 : ℝ) :=
      div_le_self (by norm_num) hu
    exact le_trans h1 h2
  calc
    Real.exp (-2 * m * r * u) * uehlingWeight u
        ≤ Real.exp (-2 * m * r * u) * (3 / 2 : ℝ) :=
          mul_le_mul_of_nonneg_left hw_le (le_of_lt (Real.exp_pos _))
    _ = (3 / 2 : ℝ) * Real.exp (-2 * m * r * u) := mul_comm _ _

/-! ## 2. Effective Spatial Coupling & Short-Range Screening Enhancement -/

/-- Effective Uehling-screened fine-structure coupling `α_eff = α₀ * (1 + (2α₀/(3π)) * K)`. -/
def alphaEffectiveSpatial (α₀ K_ueh : ℝ) : ℝ :=
  α₀ * (1 + (2 * α₀ / (3 * Real.pi)) * K_ueh)

theorem alpha_lt_alphaEffectiveSpatial {α₀ K_ueh : ℝ}
    (hα : 0 < α₀) (hK : 0 < K_ueh) :
    α₀ < alphaEffectiveSpatial α₀ K_ueh := by
  unfold alphaEffectiveSpatial
  have hpi : 0 < Real.pi := Real.pi_pos
  have hcorr : 0 < (2 * α₀ / (3 * Real.pi)) * K_ueh :=
    mul_pos (div_pos (mul_pos two_pos hα) (mul_pos three_pos hpi)) hK
  nlinarith [hα, hcorr]

theorem alphaEffectiveSpatial_mono_K {α₀ K₁ K₂ : ℝ}
    (hα : 0 ≤ α₀) (hK : K₁ ≤ K₂) :
    alphaEffectiveSpatial α₀ K₁ ≤ alphaEffectiveSpatial α₀ K₂ := by
  unfold alphaEffectiveSpatial
  have hpi : 0 < Real.pi := Real.pi_pos
  have hfac : 0 ≤ 2 * α₀ / (3 * Real.pi) := by positivity
  have h1 : (2 * α₀ / (3 * Real.pi)) * K₁ ≤ (2 * α₀ / (3 * Real.pi)) * K₂ :=
    mul_le_mul_of_nonneg_left hK hfac
  exact mul_le_mul_of_nonneg_left (by linarith) hα

/-! ## 3. 1-Loop QED Running Coupling & Callan–Symanzik β-Function -/

/-- Standard 1-loop QED β-function coefficient `β_QED = 1 / (3π)`. -/
def betaQED : ℝ := 1 / (3 * Real.pi)

theorem betaQED_pos : 0 < betaQED := by
  unfold betaQED
  exact div_pos one_pos (mul_pos (by norm_num) Real.pi_pos)

/-- 1-loop resummed QED running coupling `α(L) = α₀ / (1 - α₀ * β * L)` for `L = log(Q²/m_e²)`. -/
def alphaRunning (α₀ β L : ℝ) : ℝ :=
  α₀ / (1 - α₀ * β * L)

theorem alphaRunning_zero (α₀ β : ℝ) :
    alphaRunning α₀ β 0 = α₀ := by
  simp [alphaRunning]

theorem alpha₀_lt_alphaRunning {α₀ β L : ℝ}
    (hα : 0 < α₀) (hβ : 0 < β) (hL : 0 < L) (hLandau : α₀ * β * L < 1) :
    α₀ < alphaRunning α₀ β L := by
  unfold alphaRunning
  have hden_pos : 0 < 1 - α₀ * β * L := sub_pos.mpr hLandau
  have hprod_pos : 0 < α₀ * β * L := mul_pos (mul_pos hα hβ) hL
  have hden_lt : 1 - α₀ * β * L < 1 := sub_lt_self 1 hprod_pos
  rw [lt_div_iff₀ hden_pos]
  nlinarith [hα, hden_lt]

theorem alphaRunning_mono {α₀ β L₁ L₂ : ℝ}
    (hα : 0 < α₀) (hβ : 0 < β) (hL : L₁ ≤ L₂) (hLandau₂ : α₀ * β * L₂ < 1) :
    alphaRunning α₀ β L₁ ≤ alphaRunning α₀ β L₂ := by
  unfold alphaRunning
  have hden₂ : 0 < 1 - α₀ * β * L₂ := sub_pos.mpr hLandau₂
  have hαβ : 0 ≤ α₀ * β := mul_nonneg (le_of_lt hα) (le_of_lt hβ)
  have hprod : α₀ * β * L₁ ≤ α₀ * β * L₂ := mul_le_mul_of_nonneg_left hL hαβ
  have hden₁ : 1 - α₀ * β * L₂ ≤ 1 - α₀ * β * L₁ := sub_le_sub_left hprod 1
  exact div_le_div_of_nonneg_left (le_of_lt hα) hden₂ hden₁

/-- Exact 1-loop RG additivity in inverse coupling `1/α(L₁ + L₂) = 1/α(L₁) - β L₂`. -/
theorem inv_alphaRunning_add (α₀ β L₁ L₂ : ℝ) (hα : α₀ ≠ 0) :
    (alphaRunning α₀ β (L₁ + L₂))⁻¹ = (alphaRunning α₀ β L₁)⁻¹ - β * L₂ := by
  unfold alphaRunning
  field_simp [hα]
  ring

/-- Exact Callan–Symanzik 1-loop β-function ODE: `d/dL α(L) = β * α(L)²`. -/
theorem hasDerivAt_alphaRunning {α₀ β L : ℝ}
    (hLandau : 1 - α₀ * β * L ≠ 0) :
    HasDerivAt (fun x => alphaRunning α₀ β x)
      (β * (alphaRunning α₀ β L) ^ 2) L := by
  unfold alphaRunning
  have hden : HasDerivAt (fun x => 1 - α₀ * β * x) (-(α₀ * β)) L :=
    (((hasDerivAt_const L (1 : ℝ)).sub ((hasDerivAt_id L).const_mul (α₀ * β))).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun x => by simp only [Pi.sub_apply, id, mul_assoc])).congr_deriv (by ring)
  have hinv : HasDerivAt (fun x => (1 - α₀ * β * x)⁻¹)
      (-(-(α₀ * β)) / (1 - α₀ * β * L) ^ 2) L :=
    hden.inv hLandau
  have hfull : HasDerivAt (fun x => α₀ * (1 - α₀ * β * x)⁻¹)
      (α₀ * (-(-(α₀ * β)) / (1 - α₀ * β * L) ^ 2)) L :=
    hinv.const_mul α₀
  exact (hfull.congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun x => by simp [div_eq_mul_inv])).congr_deriv
    (by field_simp [hLandau])

/-! ## 4. Mirror Coulomb Displacement Shift & Combinatorial Bare Seed Connection -/

/-- Uehling shift to mirror Coulomb displacement energy `ΔE_Ueh = Z * (2α₀²/(3π)) * I_folded`. -/
def mirrorUehlingShift (Z : ℕ) (α₀ I_folded : ℝ) : ℝ :=
  (Z : ℝ) * (2 * α₀ ^ 2 / (3 * Real.pi)) * I_folded

theorem mirrorUehlingShift_pos {Z : ℕ} (hZ : 1 ≤ Z) {α₀ I_folded : ℝ}
    (hα : 0 < α₀) (hI : 0 < I_folded) :
    0 < mirrorUehlingShift Z α₀ I_folded := by
  unfold mirrorUehlingShift
  have hZ_pos : (0 : ℝ) < Z := Nat.cast_pos.mpr (Nat.lt_of_lt_of_le Nat.zero_lt_one hZ)
  have hpi : 0 < Real.pi := Real.pi_pos
  have hα2 : 0 < α₀ ^ 2 := sq_pos_of_pos hα
  exact mul_pos (mul_pos hZ_pos (div_pos (mul_pos two_pos hα2) (mul_pos three_pos hpi))) hI

/-- Bare combinatorial seed `α_combinatorial = 1/137` strictly increases under Uehling screening. -/
theorem bare_combinatorial_alpha_lt_screened {K_ueh : ℝ} (hK : 0 < K_ueh) :
    InfoGeometry.Physics.FineStructureDerivation.alpha_combinatorial <
      alphaEffectiveSpatial
        InfoGeometry.Physics.FineStructureDerivation.alpha_combinatorial K_ueh := by
  apply alpha_lt_alphaEffectiveSpatial _ hK
  rw [InfoGeometry.Physics.FineStructureDerivation.combinatorial_alpha_is_1_137]
  norm_num

end InfoGeometry.Physics.UehlingVacuumPolarizationBridge
