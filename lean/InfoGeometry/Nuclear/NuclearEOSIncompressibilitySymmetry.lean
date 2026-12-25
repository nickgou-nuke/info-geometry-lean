/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import InfoGeometry.Nuclear.RelativisticNambuRHBPeirceHvH
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Nuclear Equation of State: Saturation Incompressibility, Relativistic Sound Speed, and Symmetry Energy

Extends `InfoGeometry.Nuclear.RelativisticNambuRHBPeirceHvH` (which proves the exact
Hugenholtz–van Hove theorem `hugenholtz_van_hove_iff`) with:

1. **Nuclear Matter Incompressibility at Saturation (`K_∞`)**:
   - Defines `incompressibility ε ρ = 9 * ρ ^ 2 * deriv (deriv (energyPerNucleon ε)) ρ`.
   - Proves that at saturation (`P(ρ₀) = 0`, `ρ₀ ≠ 0`), `K_∞ = 9 * deriv (pressure ε) ρ₀`
     and `K_∞ = 9 * ρ₀ * deriv (deriv ε) ρ₀`, tying mechanical stability `P'(ρ₀) > 0`
     equivalently to convexity `(E/A)''(ρ₀) > 0` and `K_∞ > 0`.
2. **Relativistic Sound Speed (`c_s² = dP / dε`) at Saturation**:
   - Using `hugenholtz_van_hove_iff` (`dε/dρ = ε/ρ = (E/A)`), proves
     `soundSpeedSq ε ρ₀ = incompressibility ε ρ₀ / (9 * energyPerNucleon ε ρ₀)` and the
     subluminal causality threshold `c_s² < 1 ↔ K_∞ < 9 * (E/A)(ρ₀)`.
3. **Isospin-Asymmetric Nuclear Matter & Symmetry Energy (`J, L, K_sym, K_τ`)**:
   - Defines the parabolic symmetry expansion `asymEnergyPerNucleon e0 S ρ δ = e0 ρ + S ρ * δ²`,
     symmetry-energy slope `L = 3 ρ dS/dρ`, and curvature `K_sym = 9 ρ² d²S/dρ²`.
   - Proves pure neutron matter (`δ = ±1`) pressure at saturation `P_PNM(ρ₀) = ρ₀ * L / 3`
     (which drives the neutron skin thickness `r_skin`), the linearized saturation density shift
     `Δρ / ρ₀ = -(3 L / K₀) δ²`, and the exact isobaric incompressibility shift
     `K_τ = K_sym - 6 L` plus `O(δ⁴)` remainder.
4. **Concrete Parabolic EOS Witness**:
   - Constructs `parabolicE0`, `parabolicSym`, and `parabolicEnergyDensity` and verifies
     all calculus identities (`P = 0`, `K = K₀`, `L`, `K_sym`, `P_PNM = ρ₀ L / 3`) at `ρ₀ ≠ 0`.
-/

set_option autoImplicit false

namespace InfoGeometry.Nuclear.NuclearEOSIncompressibilitySymmetry

open InfoGeometry.Nuclear.RelativisticNambuRHBPeirceHvH

noncomputable section

section SaturationIncompressibility

/-- Nuclear matter incompressibility modulus `K(ρ) = 9 ρ² d²(E/A)/dρ²`. -/
def incompressibility (ε : ℝ → ℝ) (ρ : ℝ) : ℝ :=
  9 * ρ ^ 2 * deriv (deriv (energyPerNucleon ε)) ρ

/-- At any saturation point `ρ ≠ 0` with `P(ρ) = 0`, `(E/A)'(ρ) = 0`. -/
theorem deriv_energyPerNucleon_eq_zero_of_pressure_eq_zero {ε : ℝ → ℝ} {ρ : ℝ}
    (hρ : ρ ≠ 0) (hP : pressure ε ρ = 0) :
    deriv (energyPerNucleon ε) ρ = 0 := by
  unfold pressure at hP
  rw [mul_eq_zero] at hP
  rcases hP with hsq | hd
  · exact absurd (mul_self_eq_zero.mp (by simpa [sq] using hsq)) hρ
  · exact hd

/-- Differentiation of `pressure ε r = r² (E/A)'(r)` from a neighborhood first-derivative witness. -/
theorem hasDerivAt_pressure_of_eventually {ε e' : ℝ → ℝ} {ρ e'' : ℝ}
    (h1 : ∀ᶠ r in nhds ρ, HasDerivAt (energyPerNucleon ε) (e' r) r)
    (h2 : HasDerivAt e' e'' ρ) :
    HasDerivAt (pressure ε) (2 * ρ * e' ρ + ρ ^ 2 * e'') ρ := by
  have hev : (fun r => pressure ε r) =ᶠ[nhds ρ] (fun r => r ^ 2 * e' r) :=
    h1.mono fun r hr => by simp only [pressure, hr.deriv]
  have hmul : HasDerivAt (fun r : ℝ => r ^ 2 * e' r) (2 * ρ * e' ρ + ρ ^ 2 * e'') ρ := by
    convert (hasDerivAt_pow 2 ρ).mul h2 using 1
    norm_num
  exact hmul.congr_of_eventuallyEq hev

/-- Exact derivative formula `P'(ρ) = 2 ρ (E/A)'(ρ) + ρ² (E/A)''(ρ)`. -/
theorem deriv_pressure_eq_two_mul_add_sq_mul {ε e' : ℝ → ℝ} {ρ e'' : ℝ}
    (h1 : ∀ᶠ r in nhds ρ, HasDerivAt (energyPerNucleon ε) (e' r) r)
    (h2 : HasDerivAt e' e'' ρ) :
    deriv (pressure ε) ρ =
      2 * ρ * deriv (energyPerNucleon ε) ρ + ρ ^ 2 * deriv (deriv (energyPerNucleon ε)) ρ := by
  have h1_deriv : e' =ᶠ[nhds ρ] deriv (energyPerNucleon ε) :=
    h1.mono fun _ hr => hr.deriv.symm
  have h2_deriv : HasDerivAt (deriv (energyPerNucleon ε)) e'' ρ :=
    h2.congr_of_eventuallyEq h1_deriv.symm
  have hp := (hasDerivAt_pressure_of_eventually h1 h2).deriv
  rw [hp, ← (h1.self_of_nhds).deriv, h2_deriv.deriv]

/-- At saturation (`ρ ≠ 0`, `P(ρ) = 0`), `K_∞ = 9 dP/dρ`. -/
theorem incompressibility_eq_nine_deriv_pressure_at_saturation {ε e' : ℝ → ℝ} {ρ e'' : ℝ}
    (hρ : ρ ≠ 0) (hP : pressure ε ρ = 0)
    (h1 : ∀ᶠ r in nhds ρ, HasDerivAt (energyPerNucleon ε) (e' r) r)
    (h2 : HasDerivAt e' e'' ρ) :
    incompressibility ε ρ = 9 * deriv (pressure ε) ρ := by
  have hd0 := deriv_energyPerNucleon_eq_zero_of_pressure_eq_zero hρ hP
  have hdP := deriv_pressure_eq_two_mul_add_sq_mul h1 h2
  rw [hd0, mul_zero, zero_add] at hdP
  unfold incompressibility
  rw [hdP]
  ring

/-- At saturation (`ρ ≠ 0`, `P(ρ) = 0`), `K_∞ = 9 ρ d²ε/dρ²` via Hugenholtz–van Hove. -/
theorem incompressibility_eq_nine_rho_deriv2_energyDensity_at_saturation
    {ε ε' e' : ℝ → ℝ} {ρ ε'' e'' : ℝ}
    (hρ : ρ ≠ 0) (hP : pressure ε ρ = 0)
    (hε1 : ∀ᶠ r in nhds ρ, HasDerivAt ε (ε' r) r) (hε2 : HasDerivAt ε' ε'' ρ)
    (he1 : ∀ᶠ r in nhds ρ, HasDerivAt (energyPerNucleon ε) (e' r) r)
    (he2 : HasDerivAt e' e'' ρ) :
    incompressibility ε ρ = 9 * ρ * deriv (deriv ε) ρ := by
  have hK := incompressibility_eq_nine_deriv_pressure_at_saturation hρ hP he1 he2
  have hne : ∀ᶠ r in nhds ρ, r ≠ 0 := isOpen_ne.mem_nhds hρ
  have hP_ev : (fun r => pressure ε r) =ᶠ[nhds ρ]
      (fun r => r * (ε' r - energyPerNucleon ε r)) := by
    filter_upwards [hne, hε1] with r hr hεr
    rw [pressure_eq_mul_sub hεr.differentiableAt hr, hεr.deriv]
  have hsub : HasDerivAt (fun r => ε' r - energyPerNucleon ε r) (ε'' - e' ρ) ρ :=
    hε2.sub he1.self_of_nhds
  have hprod : HasDerivAt (fun r => r * (ε' r - energyPerNucleon ε r))
      (1 * (ε' ρ - energyPerNucleon ε ρ) + ρ * (ε'' - e' ρ)) ρ :=
    (hasDerivAt_id ρ).mul hsub
  have hdP : deriv (pressure ε) ρ =
      (ε' ρ - energyPerNucleon ε ρ) + ρ * (ε'' - e' ρ) := by
    simpa [one_mul] using (hprod.congr_of_eventuallyEq hP_ev).deriv
  have hHvH : deriv ε ρ = energyPerNucleon ε ρ :=
    (hugenholtz_van_hove_iff (hε1.self_of_nhds).differentiableAt hρ).mp hP
  have hε'_at : ε' ρ = energyPerNucleon ε ρ := by
    rw [← (hε1.self_of_nhds).deriv, hHvH]
  have he'_at : e' ρ = 0 := by
    rw [← (he1.self_of_nhds).deriv]
    exact deriv_energyPerNucleon_eq_zero_of_pressure_eq_zero hρ hP
  have hε_deriv : ε' =ᶠ[nhds ρ] deriv ε := hε1.mono fun _ hr => hr.deriv.symm
  have hε''_at : deriv (deriv ε) ρ = ε'' :=
    (hε2.congr_of_eventuallyEq hε_deriv.symm).deriv
  rw [hε'_at, sub_self, zero_add, he'_at, sub_zero, ← hε''_at] at hdP
  rw [hK, hdP]
  ring

/-- Mechanical stability at saturation: `K_∞ > 0 ↔ P'(ρ₀) > 0`. -/
theorem incompressibility_pos_iff_deriv_pressure_pos_at_saturation
    {ε e' : ℝ → ℝ} {ρ e'' : ℝ}
    (hρ : ρ ≠ 0) (hP : pressure ε ρ = 0)
    (h1 : ∀ᶠ r in nhds ρ, HasDerivAt (energyPerNucleon ε) (e' r) r)
    (h2 : HasDerivAt e' e'' ρ) :
    0 < incompressibility ε ρ ↔ 0 < deriv (pressure ε) ρ := by
  rw [incompressibility_eq_nine_deriv_pressure_at_saturation hρ hP h1 h2]
  constructor <;> intro h <;> linarith

/-- Saturation convexity equivalence for `ρ > 0`: `K_∞ > 0 ↔ (E/A)''(ρ) > 0`. -/
theorem incompressibility_pos_iff_second_deriv_pos {ε : ℝ → ℝ} {ρ : ℝ}
    (hρ : 0 < ρ) :
    0 < incompressibility ε ρ ↔ 0 < deriv (deriv (energyPerNucleon ε)) ρ := by
  unfold incompressibility
  have h9ρ : 0 < 9 * ρ ^ 2 := mul_pos (by norm_num) (sq_pos_of_pos hρ)
  exact mul_pos_iff_of_pos_left h9ρ

end SaturationIncompressibility

section RelativisticSoundSpeed

/-- Squared adiabatic sound speed `c_s² = dP / dε = (dP/dρ) / (dε/dρ)`. -/
def soundSpeedSq (ε : ℝ → ℝ) (ρ : ℝ) : ℝ :=
  deriv (pressure ε) ρ / deriv ε ρ

/-- Exact saturation identity `c_s²(ρ₀) = K_∞ / (9 * (E/A)(ρ₀))`. -/
theorem soundSpeedSq_at_saturation {ε e' : ℝ → ℝ} {ρ e'' : ℝ}
    (hρ : ρ ≠ 0) (hP : pressure ε ρ = 0)
    (hdiff : DifferentiableAt ℝ ε ρ) (hE : energyPerNucleon ε ρ ≠ 0)
    (h1 : ∀ᶠ r in nhds ρ, HasDerivAt (energyPerNucleon ε) (e' r) r)
    (h2 : HasDerivAt e' e'' ρ) :
    soundSpeedSq ε ρ = incompressibility ε ρ / (9 * energyPerNucleon ε ρ) := by
  rw [soundSpeedSq, (hugenholtz_van_hove_iff hdiff hρ).mp hP,
    incompressibility_eq_nine_deriv_pressure_at_saturation hρ hP h1 h2]
  field_simp [hE]

/-- Subluminal causality condition (`c_s² < 1`) at saturation: `K_∞ < 9 * (E/A)(ρ₀)`. -/
theorem soundSpeedSq_lt_one_iff_at_saturation {ε e' : ℝ → ℝ} {ρ e'' : ℝ}
    (hρ : ρ ≠ 0) (hP : pressure ε ρ = 0)
    (hdiff : DifferentiableAt ℝ ε ρ) (hEpos : 0 < energyPerNucleon ε ρ)
    (h1 : ∀ᶠ r in nhds ρ, HasDerivAt (energyPerNucleon ε) (e' r) r)
    (h2 : HasDerivAt e' e'' ρ) :
    soundSpeedSq ε ρ < 1 ↔ incompressibility ε ρ < 9 * energyPerNucleon ε ρ := by
  rw [soundSpeedSq_at_saturation hρ hP hdiff hEpos.ne' h1 h2,
    div_lt_one (by linarith)]

/-- Causal positivity (`c_s² > 0`) at saturation for `E/A > 0`: `0 < K_∞`. -/
theorem soundSpeedSq_pos_iff_at_saturation {ε e' : ℝ → ℝ} {ρ e'' : ℝ}
    (hρ : ρ ≠ 0) (hP : pressure ε ρ = 0)
    (hdiff : DifferentiableAt ℝ ε ρ) (hEpos : 0 < energyPerNucleon ε ρ)
    (h1 : ∀ᶠ r in nhds ρ, HasDerivAt (energyPerNucleon ε) (e' r) r)
    (h2 : HasDerivAt e' e'' ρ) :
    0 < soundSpeedSq ε ρ ↔ 0 < incompressibility ε ρ := by
  rw [soundSpeedSq_at_saturation hρ hP hdiff hEpos.ne' h1 h2,
    div_pos_iff_of_pos_right (by linarith)]

end RelativisticSoundSpeed

section AsymmetricSymmetryEnergy

/-- Parabolic isospin-asymmetry expansion `(E/A)(ρ, δ) = e₀(ρ) + S(ρ) δ²`. -/
def asymEnergyPerNucleon (e0 S : ℝ → ℝ) (ρ δ : ℝ) : ℝ :=
  e0 ρ + S ρ * δ ^ 2

/-- Pressure in isospin-asymmetric nuclear matter `P(ρ, δ) = ρ² ∂_ρ(E/A)(ρ, δ)`. -/
def asymPressure (e0 S : ℝ → ℝ) (ρ δ : ℝ) : ℝ :=
  ρ ^ 2 * deriv (fun r => asymEnergyPerNucleon e0 S r δ) ρ

/-- Symmetry energy slope parameter `L(ρ) = 3 ρ S'(ρ)`. -/
def symEnergySlope (S : ℝ → ℝ) (ρ : ℝ) : ℝ :=
  3 * ρ * deriv S ρ

/-- Symmetry energy curvature parameter `K_sym(ρ) = 9 ρ² S''(ρ)`. -/
def symEnergyCurvature (S : ℝ → ℝ) (ρ : ℝ) : ℝ :=
  9 * ρ ^ 2 * deriv (deriv S) ρ

/-- Asymmetric matter incompressibility `K(ρ, δ) = 9 ρ² ∂_ρ²(E/A)(ρ, δ)`. -/
def asymIncompressibility (e0 S : ℝ → ℝ) (ρ δ : ℝ) : ℝ :=
  9 * ρ ^ 2 * deriv (deriv (fun r => asymEnergyPerNucleon e0 S r δ)) ρ

/-- Charge symmetry `δ ↦ -δ` leaves the parabolic energy per nucleon invariant. -/
theorem asymEnergyPerNucleon_neg_delta (e0 S : ℝ → ℝ) (ρ δ : ℝ) :
    asymEnergyPerNucleon e0 S ρ (-δ) = asymEnergyPerNucleon e0 S ρ δ := by
  simp [asymEnergyPerNucleon]

/-- Charge symmetry `δ ↦ -δ` leaves the parabolic pressure invariant. -/
theorem asymPressure_neg_delta (e0 S : ℝ → ℝ) (ρ δ : ℝ) :
    asymPressure e0 S ρ (-δ) = asymPressure e0 S ρ δ := by
  simp [asymPressure, asymEnergyPerNucleon]

/-- Exact asymmetric pressure decomposition `P(ρ, δ) = ρ² e₀'(ρ) + (ρ L(ρ) / 3) δ²`. -/
theorem asymPressure_eq {e0 S : ℝ → ℝ} {ρ δ : ℝ}
    (he0 : DifferentiableAt ℝ e0 ρ) (hS : DifferentiableAt ℝ S ρ) :
    asymPressure e0 S ρ δ =
      ρ ^ 2 * deriv e0 ρ + (ρ * symEnergySlope S ρ / 3) * δ ^ 2 := by
  have hd : HasDerivAt (fun r => asymEnergyPerNucleon e0 S r δ)
      (deriv e0 ρ + deriv S ρ * δ ^ 2) ρ :=
    he0.hasDerivAt.add (hS.hasDerivAt.mul_const (δ ^ 2))
  unfold asymPressure symEnergySlope
  rw [hd.deriv]
  ring

/-- Pure neutron matter (`δ = 1`) pressure at symmetric saturation `e₀'(ρ₀) = 0`:
    `P_PNM(ρ₀) = ρ₀ L(ρ₀) / 3`. -/
theorem pnm_pressure_at_saturation {e0 S : ℝ → ℝ} {ρ : ℝ}
    (he0 : DifferentiableAt ℝ e0 ρ) (hS : DifferentiableAt ℝ S ρ)
    (h0 : deriv e0 ρ = 0) :
    asymPressure e0 S ρ 1 = ρ * symEnergySlope S ρ / 3 := by
  rw [asymPressure_eq he0 hS, h0]
  ring

/-- At symmetric saturation (`ρ > 0`), pure neutron matter has positive outward pressure iff `L > 0`. -/
theorem pnm_pressure_pos_iff_symSlope_pos {e0 S : ℝ → ℝ} {ρ : ℝ}
    (hρ : 0 < ρ) (he0 : DifferentiableAt ℝ e0 ρ) (hS : DifferentiableAt ℝ S ρ)
    (h0 : deriv e0 ρ = 0) :
    0 < asymPressure e0 S ρ 1 ↔ 0 < symEnergySlope S ρ := by
  rw [pnm_pressure_at_saturation he0 hS h0,
    show ρ * symEnergySlope S ρ / 3 = (ρ / 3) * symEnergySlope S ρ by ring]
  exact mul_pos_iff_of_pos_left (div_pos hρ (by norm_num))

/-- Exact asymmetric incompressibility at fixed density: `9 ρ² e₀''(ρ) + K_sym(ρ) δ²`. -/
theorem asymIncompressibility_eq {e0 e0' S S' : ℝ → ℝ} {ρ e0'' S'' δ : ℝ}
    (h0_1 : ∀ᶠ r in nhds ρ, HasDerivAt e0 (e0' r) r) (h0_2 : HasDerivAt e0' e0'' ρ)
    (hS_1 : ∀ᶠ r in nhds ρ, HasDerivAt S (S' r) r) (hS_2 : HasDerivAt S' S'' ρ) :
    asymIncompressibility e0 S ρ δ =
      9 * ρ ^ 2 * deriv (deriv e0) ρ + symEnergyCurvature S ρ * δ ^ 2 := by
  have hev : (fun r => deriv (fun x => asymEnergyPerNucleon e0 S x δ) r) =ᶠ[nhds ρ]
      (fun r => e0' r + S' r * δ ^ 2) := by
    filter_upwards [h0_1, hS_1] with r hr0 hrS
    exact (hr0.add (hrS.mul_const (δ ^ 2))).deriv
  have hd2 : HasDerivAt (fun r => e0' r + S' r * δ ^ 2) (e0'' + S'' * δ ^ 2) ρ :=
    h0_2.add (hS_2.mul_const (δ ^ 2))
  have h0_deriv : e0' =ᶠ[nhds ρ] deriv e0 := h0_1.mono fun _ hr => hr.deriv.symm
  have hS_deriv : S' =ᶠ[nhds ρ] deriv S := hS_1.mono fun _ hr => hr.deriv.symm
  have h0_eq : e0'' = deriv (deriv e0) ρ :=
    ((h0_2.congr_of_eventuallyEq h0_deriv.symm).deriv).symm
  have hS_eq : S'' = deriv (deriv S) ρ :=
    ((hS_2.congr_of_eventuallyEq hS_deriv.symm).deriv).symm
  have hderiv2 : deriv (deriv (fun r => asymEnergyPerNucleon e0 S r δ)) ρ =
      deriv (deriv e0) ρ + deriv (deriv S) ρ * δ ^ 2 := by
    rw [(hd2.congr_of_eventuallyEq hev).deriv, h0_eq, hS_eq]
  unfold asymIncompressibility symEnergyCurvature
  rw [hderiv2]
  ring

/-- Linearized saturation-density shift in asymmetric matter:
    if `e₀'' Δρ + S' δ² = 0`, then `Δρ / ρ₀ = -(3 L / K₀) δ²`. -/
theorem linearized_saturation_density_shift {ρ Δρ e0'' S' δ K₀ : ℝ}
    (hρ : ρ ≠ 0) (hK₀_def : K₀ = 9 * ρ ^ 2 * e0'') (hK₀ : K₀ ≠ 0)
    (hlin : e0'' * Δρ + S' * δ ^ 2 = 0) :
    Δρ / ρ = -(3 * (3 * ρ * S') / K₀) * δ ^ 2 := by
  rw [hK₀_def] at hK₀ ⊢
  have he0'' : e0'' ≠ 0 := fun h => hK₀ (by simp [h])
  have hlin' : Δρ * e0'' = -(S' * δ ^ 2) := by
    rw [mul_comm]
    exact eq_neg_of_add_eq_zero_left hlin
  have hΔρ : Δρ = -(S' * δ ^ 2) / e0'' := (eq_div_iff he0'').mpr hlin'
  rw [hΔρ]
  field_simp [hρ, he0'']
  ring

/-- Isobaric incompressibility coefficient `K_τ = K_sym - 6 L`:
    evaluating `9 (ρ + Δρ)² e₀'' + K_sym δ²` at the shifted saturation density
    `Δρ = -ρ (3 L / K₀) δ²` yields `K₀ + (K_sym - 6 L) δ² + (9 L² / K₀) δ⁴`. -/
theorem isobaric_incompressibility_Ktau_linear {ρ e0'' K₀ L Ksym δ : ℝ}
    (hρ : ρ ≠ 0) (hK₀_def : K₀ = 9 * ρ ^ 2 * e0'') (hK₀ : K₀ ≠ 0) :
    9 * (ρ + (-ρ * (3 * L / K₀) * δ ^ 2)) ^ 2 * e0'' + Ksym * δ ^ 2 =
      K₀ + (Ksym - 6 * L) * δ ^ 2 + (9 * L ^ 2 / K₀) * δ ^ 4 := by
  rw [hK₀_def] at hK₀ ⊢
  have he0'' : e0'' ≠ 0 := fun h => hK₀ (by simp [h])
  field_simp [hρ, he0'']
  ring

end AsymmetricSymmetryEnergy

section ParabolicEOSWitness

/-- Standard parabolic symmetric nuclear matter energy per nucleon around `(ρ₀, eSat, K₀)`. -/
def parabolicE0 (eSat K₀ ρ₀ ρ : ℝ) : ℝ :=
  eSat + (K₀ / (18 * ρ₀ ^ 2)) * (ρ - ρ₀) ^ 2

/-- Standard parabolic symmetry energy `S(ρ) = J + (L / (3 ρ₀))(ρ - ρ₀) + (K_sym / (18 ρ₀²))(ρ - ρ₀)²`. -/
def parabolicSym (J L Ksym ρ₀ ρ : ℝ) : ℝ :=
  J + (L / (3 * ρ₀)) * (ρ - ρ₀) + (Ksym / (18 * ρ₀ ^ 2)) * (ρ - ρ₀) ^ 2

/-- Corresponding parabolic energy density `ε(ρ) = ρ · e₀(ρ)`. -/
def parabolicEnergyDensity (eSat K₀ ρ₀ ρ : ℝ) : ℝ :=
  ρ * parabolicE0 eSat K₀ ρ₀ ρ

theorem hasDerivAt_parabolicE0 (eSat K₀ ρ₀ ρ : ℝ) :
    HasDerivAt (parabolicE0 eSat K₀ ρ₀) ((K₀ / (9 * ρ₀ ^ 2)) * (ρ - ρ₀)) ρ := by
  have hd := (hasDerivAt_const ρ eSat).fun_add
    ((((hasDerivAt_id ρ).sub_const ρ₀).pow 2).const_mul (K₀ / (18 * ρ₀ ^ 2)))
  refine hd.congr_deriv ?_
  norm_num
  ring

theorem hasDerivAt_parabolicSym (J L Ksym ρ₀ ρ : ℝ) :
    HasDerivAt (parabolicSym J L Ksym ρ₀)
      (L / (3 * ρ₀) + (Ksym / (9 * ρ₀ ^ 2)) * (ρ - ρ₀)) ρ := by
  have hd := ((hasDerivAt_const ρ J).fun_add
    (((hasDerivAt_id ρ).sub_const ρ₀).const_mul (L / (3 * ρ₀)))).fun_add
    ((((hasDerivAt_id ρ).sub_const ρ₀).pow 2).const_mul (Ksym / (18 * ρ₀ ^ 2)))
  refine hd.congr_deriv ?_
  norm_num
  ring

theorem energyPerNucleon_parabolic_eventuallyEq (eSat K₀ ρ₀ : ℝ) (hρ₀ : ρ₀ ≠ 0) :
    energyPerNucleon (parabolicEnergyDensity eSat K₀ ρ₀) =ᶠ[nhds ρ₀]
      parabolicE0 eSat K₀ ρ₀ := by
  filter_upwards [isOpen_ne.mem_nhds hρ₀] with r hr
  unfold energyPerNucleon parabolicEnergyDensity
  exact mul_div_cancel_left₀ _ hr

theorem parabolic_pressure_at_saturation (eSat K₀ ρ₀ : ℝ) (hρ₀ : ρ₀ ≠ 0) :
    pressure (parabolicEnergyDensity eSat K₀ ρ₀) ρ₀ = 0 := by
  have hd : HasDerivAt (energyPerNucleon (parabolicEnergyDensity eSat K₀ ρ₀))
      ((K₀ / (9 * ρ₀ ^ 2)) * (ρ₀ - ρ₀)) ρ₀ :=
    (hasDerivAt_parabolicE0 eSat K₀ ρ₀ ρ₀).congr_of_eventuallyEq
      (energyPerNucleon_parabolic_eventuallyEq eSat K₀ ρ₀ hρ₀)
  unfold pressure
  rw [hd.deriv]
  ring

theorem parabolic_incompressibility_at_saturation (eSat K₀ ρ₀ : ℝ) (hρ₀ : ρ₀ ≠ 0) :
    incompressibility (parabolicEnergyDensity eSat K₀ ρ₀) ρ₀ = K₀ := by
  have hev_fn : ∀ᶠ r in nhds ρ₀, r ≠ 0 := isOpen_ne.mem_nhds hρ₀
  have hev_deriv : deriv (energyPerNucleon (parabolicEnergyDensity eSat K₀ ρ₀)) =ᶠ[nhds ρ₀]
      (fun r => (K₀ / (9 * ρ₀ ^ 2)) * (r - ρ₀)) := by
    filter_upwards [hev_fn] with r hr
    have hev_r : energyPerNucleon (parabolicEnergyDensity eSat K₀ ρ₀) =ᶠ[nhds r]
        parabolicE0 eSat K₀ ρ₀ := by
      filter_upwards [isOpen_ne.mem_nhds hr] with x hx
      unfold energyPerNucleon parabolicEnergyDensity
      exact mul_div_cancel_left₀ _ hx
    exact ((hasDerivAt_parabolicE0 eSat K₀ ρ₀ r).congr_of_eventuallyEq hev_r).deriv
  have hd2 : HasDerivAt (fun r => (K₀ / (9 * ρ₀ ^ 2)) * (r - ρ₀)) (K₀ / (9 * ρ₀ ^ 2)) ρ₀ :=
    (((hasDerivAt_id ρ₀).sub_const ρ₀).const_mul (K₀ / (9 * ρ₀ ^ 2))).congr_deriv (by ring)
  unfold incompressibility
  rw [(hd2.congr_of_eventuallyEq hev_deriv).deriv]
  field_simp [hρ₀]

theorem parabolic_symEnergySlope_at_saturation (J L Ksym ρ₀ : ℝ) (hρ₀ : ρ₀ ≠ 0) :
    symEnergySlope (parabolicSym J L Ksym ρ₀) ρ₀ = L := by
  unfold symEnergySlope
  rw [(hasDerivAt_parabolicSym J L Ksym ρ₀ ρ₀).deriv]
  field_simp [hρ₀]
  ring

theorem parabolic_symEnergyCurvature_at_saturation (J L Ksym ρ₀ : ℝ) (hρ₀ : ρ₀ ≠ 0) :
    symEnergyCurvature (parabolicSym J L Ksym ρ₀) ρ₀ = Ksym := by
  have hev_deriv : deriv (parabolicSym J L Ksym ρ₀) =ᶠ[nhds ρ₀]
      (fun r => L / (3 * ρ₀) + (Ksym / (9 * ρ₀ ^ 2)) * (r - ρ₀)) :=
    Filter.Eventually.of_forall fun r => (hasDerivAt_parabolicSym J L Ksym ρ₀ r).deriv
  have hd2 : HasDerivAt (fun r => L / (3 * ρ₀) + (Ksym / (9 * ρ₀ ^ 2)) * (r - ρ₀))
      (Ksym / (9 * ρ₀ ^ 2)) ρ₀ :=
    ((hasDerivAt_const ρ₀ (L / (3 * ρ₀))).fun_add
      (((hasDerivAt_id ρ₀).sub_const ρ₀).const_mul (Ksym / (9 * ρ₀ ^ 2)))).congr_deriv (by ring)
  unfold symEnergyCurvature
  rw [(hd2.congr_of_eventuallyEq hev_deriv).deriv]
  field_simp [hρ₀]

theorem parabolic_pnm_pressure_at_saturation (eSat K₀ J L Ksym ρ₀ : ℝ) (hρ₀ : ρ₀ ≠ 0) :
    asymPressure (parabolicE0 eSat K₀ ρ₀) (parabolicSym J L Ksym ρ₀) ρ₀ 1 = ρ₀ * L / 3 := by
  have he0_diff : DifferentiableAt ℝ (parabolicE0 eSat K₀ ρ₀) ρ₀ :=
    (hasDerivAt_parabolicE0 eSat K₀ ρ₀ ρ₀).differentiableAt
  have hS_diff : DifferentiableAt ℝ (parabolicSym J L Ksym ρ₀) ρ₀ :=
    (hasDerivAt_parabolicSym J L Ksym ρ₀ ρ₀).differentiableAt
  have h0 : deriv (parabolicE0 eSat K₀ ρ₀) ρ₀ = 0 := by
    rw [(hasDerivAt_parabolicE0 eSat K₀ ρ₀ ρ₀).deriv]
    ring
  rw [pnm_pressure_at_saturation he0_diff hS_diff h0,
    parabolic_symEnergySlope_at_saturation J L Ksym ρ₀ hρ₀]

end ParabolicEOSWitness

end

end InfoGeometry.Nuclear.NuclearEOSIncompressibilitySymmetry
