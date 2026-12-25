/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Bohigas–Lane–Martorell Moment Hierarchy & Lorentzian Smearing Sum-Rule Bridge

Formalizes in native Mathlib `v4.36.0`:
1. **Discrete Nuclear Strength Moments (`m_k = ∑ i, E i ^ k * B i` and `m_{-1} = ∑ i, B i / E i`):**
   - Nonnegativity of `strengthMoment E B k` and `invEnergyMoment E B`.
   - **Bohigas–Lane–Martorell Log-Convexity (`strengthMoment_log_convex` & `invEnergyMoment_mul_ewsr_ge_m0_sq`):**
     `m_{k+1}^2 ≤ m_k * m_{k+2}` and `m_0^2 ≤ m_{-1} * m_1`.
   - **Bohigas–Lane–Martorell Giant-Resonance Energy Ordering (`bohigas_energy_hierarchy`):**
     `√(m_1 / m_{-1}) ≤ m_1 / m_0 ≤ √(m_3 / m_1)` (`E_{-1} ≤ E_1 ≤ E_3`).
   - **Spectral Window Centroid Bounds (`min_energy_le_centroid_mul`, `centroid_mul_le_max_energy`).**
2. **Exact Lorentzian / Cauchy–FEAST Smearing Integrals:**
   - Finite energy-window integral via `arctan`:
     `∫ ω in a..b, lorentzianKernel E₀ η ω = (Real.arctan ((b - E₀) / η) - Real.arctan ((a - E₀) / η)) / Real.pi`.
   - Exact full-line unit normalization `∫ ω : ℝ, lorentzianKernel E₀ η ω = 1`.
   - **Exact Sum-Rule Conservation (`lorentzianStrength_univ_integral`):**
     `∫ ω : ℝ, (∑ i, B i * lorentzianKernel (E i) η ω) = ∑ i, B i` for arbitrary `η > 0`.
-/

namespace InfoGeometry.Nuclear.BohigasMomentLorentzianSumRuleBridge

open MeasureTheory intervalIntegral

/-- Discrete `k`-th energy-weighted strength moment `m_k = ∑ i, Eᵢ^k Bᵢ`. -/
noncomputable def strengthMoment {n : ℕ} (E B : Fin n → ℝ) (k : ℕ) : ℝ :=
  ∑ i : Fin n, E i ^ k * B i

/-- Inverse-energy-weighted strength moment `m_{-1} = ∑ i, Bᵢ / Eᵢ` (proportional to
the dipole polarizability `α_D`). -/
noncomputable def invEnergyMoment {n : ℕ} (E B : Fin n → ℝ) : ℝ :=
  ∑ i : Fin n, B i / E i

theorem strengthMoment_nonneg {n : ℕ} {E B : Fin n → ℝ}
    (hE : ∀ i, 0 ≤ E i) (hB : ∀ i, 0 ≤ B i) (k : ℕ) :
    0 ≤ strengthMoment E B k := by
  unfold strengthMoment
  refine Finset.sum_nonneg ?_
  intro i _
  exact mul_nonneg (pow_nonneg (hE i) k) (hB i)

theorem invEnergyMoment_nonneg {n : ℕ} {E B : Fin n → ℝ}
    (hE : ∀ i, 0 < E i) (hB : ∀ i, 0 ≤ B i) :
    0 ≤ invEnergyMoment E B := by
  unfold invEnergyMoment
  refine Finset.sum_nonneg ?_
  intro i _
  exact div_nonneg (hB i) (hE i).le

/-- **Moment Log-Convexity:** `(m_{k+1})² ≤ m_k * m_{k+2}` for all `k : ℕ`. -/
theorem strengthMoment_log_convex {n : ℕ} {E B : Fin n → ℝ}
    (hE : ∀ i, 0 ≤ E i) (hB : ∀ i, 0 ≤ B i) (k : ℕ) :
    (strengthMoment E B (k + 1)) ^ 2 ≤
      strengthMoment E B k * strengthMoment E B (k + 2) := by
  let u : Fin n → ℝ := fun i => Real.sqrt (E i ^ k * B i)
  let v : Fin n → ℝ := fun i => Real.sqrt (E i ^ (k + 2) * B i)
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ u v
  have huv : (∑ i : Fin n, u i * v i) = strengthMoment E B (k + 1) := by
    unfold strengthMoment
    refine Finset.sum_congr rfl ?_
    intro i _
    have ha : 0 ≤ E i ^ k * B i := mul_nonneg (pow_nonneg (hE i) k) (hB i)
    dsimp only [u, v]
    rw [← Real.sqrt_mul ha]
    have hprod : E i ^ k * B i * (E i ^ (k + 2) * B i) = (E i ^ (k + 1) * B i) ^ 2 := by
      ring
    rw [hprod, Real.sqrt_sq (mul_nonneg (pow_nonneg (hE i) (k + 1)) (hB i))]
  have hu : (∑ i : Fin n, u i ^ 2) = strengthMoment E B k := by
    unfold strengthMoment
    refine Finset.sum_congr rfl ?_
    intro i _
    dsimp only [u]
    exact Real.sq_sqrt (mul_nonneg (pow_nonneg (hE i) k) (hB i))
  have hv : (∑ i : Fin n, v i ^ 2) = strengthMoment E B (k + 2) := by
    unfold strengthMoment
    refine Finset.sum_congr rfl ?_
    intro i _
    dsimp only [v]
    exact Real.sq_sqrt (mul_nonneg (pow_nonneg (hE i) (k + 2)) (hB i))
  rw [huv, hu, hv] at hcs
  exact hcs

/-- **Inverse-Energy Cauchy–Schwarz Bound:** `m₀² ≤ m_{-1} * m₁`. -/
theorem invEnergyMoment_mul_ewsr_ge_m0_sq {n : ℕ} {E B : Fin n → ℝ}
    (hE : ∀ i, 0 < E i) (hB : ∀ i, 0 ≤ B i) :
    (strengthMoment E B 0) ^ 2 ≤
      invEnergyMoment E B * strengthMoment E B 1 := by
  let u : Fin n → ℝ := fun i => Real.sqrt (B i / E i)
  let v : Fin n → ℝ := fun i => Real.sqrt (E i * B i)
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ u v
  have huv : (∑ i : Fin n, u i * v i) = strengthMoment E B 0 := by
    unfold strengthMoment
    refine Finset.sum_congr rfl ?_
    intro i _
    have ha : 0 ≤ B i / E i := div_nonneg (hB i) (hE i).le
    have hEi : E i ≠ 0 := (hE i).ne'
    dsimp only [u, v]
    rw [← Real.sqrt_mul ha]
    have hprod : (B i / E i) * (E i * B i) = B i ^ 2 := by
      field_simp [hEi]
    rw [hprod, Real.sqrt_sq (hB i), pow_zero, one_mul]
  have hu : (∑ i : Fin n, u i ^ 2) = invEnergyMoment E B := by
    unfold invEnergyMoment
    refine Finset.sum_congr rfl ?_
    intro i _
    dsimp only [u]
    exact Real.sq_sqrt (div_nonneg (hB i) (hE i).le)
  have hv : (∑ i : Fin n, v i ^ 2) = strengthMoment E B 1 := by
    unfold strengthMoment
    refine Finset.sum_congr rfl ?_
    intro i _
    dsimp only [v]
    simpa [pow_one, mul_comm] using Real.sq_sqrt (mul_nonneg (hE i).le (hB i))
  rw [huv, hu, hv] at hcs
  exact hcs

/-- **Bohigas–Lane–Martorell (1979) Giant-Resonance Energy Hierarchy:**
`E_{-1} = √(m₁ / m_{-1}) ≤ E₁ = m₁ / m₀ ≤ E₃ = √(m₃ / m₁)`. -/
theorem bohigas_energy_hierarchy {n : ℕ} {E B : Fin n → ℝ}
    (hE : ∀ i, 0 < E i) (hB : ∀ i, 0 ≤ B i)
    (hm0 : 0 < strengthMoment E B 0)
    (hm1 : 0 < strengthMoment E B 1)
    (hm_neg : 0 < invEnergyMoment E B) :
    Real.sqrt (strengthMoment E B 1 / invEnergyMoment E B) ≤
        strengthMoment E B 1 / strengthMoment E B 0 ∧
      strengthMoment E B 1 / strengthMoment E B 0 ≤
        Real.sqrt (strengthMoment E B 3 / strengthMoment E B 1) := by
  have hE_nonneg : ∀ i, 0 ≤ E i := fun i => (hE i).le
  have hm_neg1_bound :
      (strengthMoment E B 0) ^ 2 ≤ invEnergyMoment E B * strengthMoment E B 1 :=
    invEnergyMoment_mul_ewsr_ge_m0_sq hE hB
  have h12 : (strengthMoment E B 1) ^ 2 ≤
      strengthMoment E B 0 * strengthMoment E B 2 :=
    strengthMoment_log_convex hE_nonneg hB 0
  have h23 : (strengthMoment E B 2) ^ 2 ≤
      strengthMoment E B 1 * strengthMoment E B 3 :=
    strengthMoment_log_convex hE_nonneg hB 1
  have hm2_nonneg : 0 ≤ strengthMoment E B 2 := strengthMoment_nonneg hE_nonneg hB 2
  have hm3_nonneg : 0 ≤ strengthMoment E B 3 := strengthMoment_nonneg hE_nonneg hB 3
  constructor
  · have hratio1 :
        strengthMoment E B 1 / invEnergyMoment E B ≤
          (strengthMoment E B 1 / strengthMoment E B 0) ^ 2 := by
      rw [div_pow, div_le_div_iff₀ hm_neg (pow_pos hm0 2)]
      nlinarith [hm_neg1_bound, hm1]
    have hE1_nonneg : 0 ≤ strengthMoment E B 1 / strengthMoment E B 0 :=
      div_nonneg hm1.le hm0.le
    calc
      Real.sqrt (strengthMoment E B 1 / invEnergyMoment E B)
        ≤ Real.sqrt ((strengthMoment E B 1 / strengthMoment E B 0) ^ 2) :=
          Real.sqrt_le_sqrt hratio1
      _ = strengthMoment E B 1 / strengthMoment E B 0 :=
          Real.sqrt_sq hE1_nonneg
  · have hm1_cube :
        (strengthMoment E B 1) ^ 3 ≤
          (strengthMoment E B 0) ^ 2 * strengthMoment E B 3 := by
      have hsq_step : (strengthMoment E B 1) ^ 4 ≤
          (strengthMoment E B 0) ^ 2 * (strengthMoment E B 2) ^ 2 := by
        nlinarith [h12, sq_nonneg (strengthMoment E B 1)]
      have hmul_step : (strengthMoment E B 0) ^ 2 * (strengthMoment E B 2) ^ 2 ≤
          (strengthMoment E B 0) ^ 2 * (strengthMoment E B 1 * strengthMoment E B 3) :=
        mul_le_mul_of_nonneg_left h23 (sq_nonneg (strengthMoment E B 0))
      nlinarith [hsq_step, hmul_step, hm1]
    have hratio2 :
        (strengthMoment E B 1 / strengthMoment E B 0) ^ 2 ≤
          strengthMoment E B 3 / strengthMoment E B 1 := by
      rw [div_pow, div_le_div_iff₀ (pow_pos hm0 2) hm1]
      nlinarith [hm1_cube]
    have hE1_nonneg : 0 ≤ strengthMoment E B 1 / strengthMoment E B 0 :=
      div_nonneg hm1.le hm0.le
    calc
      strengthMoment E B 1 / strengthMoment E B 0
        = Real.sqrt ((strengthMoment E B 1 / strengthMoment E B 0) ^ 2) :=
          (Real.sqrt_sq hE1_nonneg).symm
      _ ≤ Real.sqrt (strengthMoment E B 3 / strengthMoment E B 1) :=
          Real.sqrt_le_sqrt hratio2

theorem min_energy_le_centroid_mul {n : ℕ} {E B : Fin n → ℝ}
    (hB : ∀ i, 0 ≤ B i) {E_min : ℝ} (hmin : ∀ i, E_min ≤ E i) :
    E_min * strengthMoment E B 0 ≤ strengthMoment E B 1 := by
  unfold strengthMoment
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum ?_
  intro i _
  simp only [pow_zero, one_mul, pow_one]
  exact mul_le_mul_of_nonneg_right (hmin i) (hB i)

theorem centroid_mul_le_max_energy {n : ℕ} {E B : Fin n → ℝ}
    (hB : ∀ i, 0 ≤ B i) {E_max : ℝ} (hmax : ∀ i, E i ≤ E_max) :
    strengthMoment E B 1 ≤ E_max * strengthMoment E B 0 := by
  unfold strengthMoment
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum ?_
  intro i _
  simp only [pow_zero, one_mul, pow_one]
  exact mul_le_mul_of_nonneg_right (hmax i) (hB i)

/-- Unit-normalized Lorentzian smearing kernel `L(ω; E₀, η) = (η / π) / ((ω - E₀)² + η²)`. -/
noncomputable def lorentzianKernel (E₀ η ω : ℝ) : ℝ :=
  (η / Real.pi) / ((ω - E₀) ^ 2 + η ^ 2)

theorem lorentzianKernel_pos (E₀ : ℝ) {η : ℝ} (hη : 0 < η) (ω : ℝ) :
    0 < lorentzianKernel E₀ η ω := by
  unfold lorentzianKernel
  have hden : 0 < (ω - E₀) ^ 2 + η ^ 2 := add_pos_of_nonneg_of_pos (sq_nonneg _) (pow_pos hη 2)
  exact div_pos (div_pos hη Real.pi_pos) hden

private lemma lorentzianKernel_eq_scaled (E₀ : ℝ) {η : ℝ} (hη : 0 < η) (ω : ℝ) :
    lorentzianKernel E₀ η ω =
      (1 / (η * Real.pi)) * (1 + ((1 / η) * (ω - E₀)) ^ 2)⁻¹ := by
  unfold lorentzianKernel
  have hη_ne : η ≠ 0 := hη.ne'
  have hpi_ne : Real.pi ≠ 0 := Real.pi_ne_zero
  have hden_ne : (ω - E₀) ^ 2 + η ^ 2 ≠ 0 :=
    (add_pos_of_nonneg_of_pos (sq_nonneg _) (pow_pos hη 2)).ne'
  have hscaled_ne : 1 + ((1 / η) * (ω - E₀)) ^ 2 ≠ 0 :=
    (add_pos_of_pos_of_nonneg zero_lt_one (sq_nonneg _)).ne'
  field_simp [hη_ne, hpi_ne, hden_ne, hscaled_ne]
  ring

private lemma hasDerivAt_lorentzianAntideriv (E₀ : ℝ) {η : ℝ} (hη : 0 < η) (ω : ℝ) :
    HasDerivAt (fun x : ℝ => Real.arctan ((x - E₀) / η) / Real.pi)
      (lorentzianKernel E₀ η ω) ω := by
  have hsub : HasDerivAt (fun x : ℝ => x - E₀) 1 ω :=
    (hasDerivAt_id ω).sub_const E₀
  have harg : HasDerivAt (fun x : ℝ => (x - E₀) / η) (1 / η) ω :=
    hsub.div_const η
  have harc := harg.arctan
  have hscaled := harc.div_const Real.pi
  refine hscaled.congr_deriv ?_
  unfold lorentzianKernel
  have hη_ne : η ≠ 0 := hη.ne'
  have hpi_ne : Real.pi ≠ 0 := Real.pi_ne_zero
  have hden1 : (ω - E₀) ^ 2 + η ^ 2 ≠ 0 :=
    (add_pos_of_nonneg_of_pos (sq_nonneg _) (pow_pos hη 2)).ne'
  have hden2 : 1 + ((ω - E₀) / η) ^ 2 ≠ 0 :=
    (add_pos_of_pos_of_nonneg zero_lt_one (sq_nonneg _)).ne'
  field_simp [hη_ne, hpi_ne, hden1, hden2]
  ring

/-- **Exact Finite-Window Lorentzian Fraction:** Integrating `lorentzianKernel E₀ η` over any
energy window `[a, b]` yields `(arctan((b - E₀)/η) - arctan((a - E₀)/η)) / π`. -/
theorem lorentzianKernel_window_integral (E₀ : ℝ) {η : ℝ} (hη : 0 < η) (a b : ℝ) :
    (∫ ω in a..b, lorentzianKernel E₀ η ω) =
      (Real.arctan ((b - E₀) / η) - Real.arctan ((a - E₀) / η)) / Real.pi := by
  have hcont : Continuous (lorentzianKernel E₀ η) := by
    unfold lorentzianKernel
    refine continuous_const.div ((continuous_id.sub continuous_const).pow 2 |>.add continuous_const) ?_
    intro ω
    exact (add_pos_of_nonneg_of_pos (sq_nonneg _) (pow_pos hη 2)).ne'
  have hint : IntervalIntegrable (lorentzianKernel E₀ η) volume a b :=
    hcont.intervalIntegrable a b
  have hderiv : ∀ ω ∈ Set.uIcc a b,
      HasDerivAt (fun x : ℝ => Real.arctan ((x - E₀) / η) / Real.pi)
        (lorentzianKernel E₀ η ω) ω :=
    fun ω _ => hasDerivAt_lorentzianAntideriv E₀ hη ω
  rw [integral_eq_sub_of_hasDerivAt hderiv hint]
  ring

theorem integrable_lorentzianKernel (E₀ : ℝ) {η : ℝ} (hη : 0 < η) :
    Integrable (lorentzianKernel E₀ η) := by
  have hscaled : Integrable (fun x : ℝ => (1 + ((1 / η) * x) ^ 2)⁻¹) :=
    integrable_inv_one_add_mul_sq (div_ne_zero one_ne_zero hη.ne')
  have hshift : Integrable (fun ω : ℝ => (1 + ((1 / η) * (ω - E₀)) ^ 2)⁻¹) :=
    hscaled.comp_sub_right E₀
  have hconst := hshift.const_mul (1 / (η * Real.pi))
  refine hconst.congr ?_
  filter_upwards with ω
  exact (lorentzianKernel_eq_scaled E₀ hη ω).symm

/-- **Exact Full-Line Lorentzian Normalization:** `∫ ω : ℝ, lorentzianKernel E₀ η ω = 1`. -/
theorem lorentzianKernel_univ_integral (E₀ : ℝ) {η : ℝ} (hη : 0 < η) :
    (∫ ω : ℝ, lorentzianKernel E₀ η ω) = 1 := by
  have hfun : (fun ω : ℝ => lorentzianKernel E₀ η ω) =
      fun ω : ℝ => (1 / (η * Real.pi)) * (1 + ((1 / η) * (ω - E₀)) ^ 2)⁻¹ := by
    ext ω
    exact lorentzianKernel_eq_scaled E₀ hη ω
  rw [hfun, MeasureTheory.integral_const_mul,
    MeasureTheory.integral_sub_right_eq_self (fun x : ℝ => (1 + ((1 / η) * x) ^ 2)⁻¹) E₀,
    integral_univ_inv_one_add_mul_sq (1 / η),
    abs_of_pos (div_pos zero_lt_one hη)]
  have hη_ne : η ≠ 0 := hη.ne'
  have hpi_ne : Real.pi ≠ 0 := Real.pi_ne_zero
  field_simp [hη_ne, hpi_ne]

/-- **Exact Sum-Rule Conservation Under Lorentzian Smearing:**
For any finite pole strengths `Bᵢ` and energies `Eᵢ`, the smoothed strength function
`S_η(ω) = ∑ᵢ Bᵢ L(ω; Eᵢ, η)` has exact total integral `∑ᵢ Bᵢ = m₀`, independent of `η > 0`. -/
theorem lorentzianStrength_univ_integral {n : ℕ} (E B : Fin n → ℝ)
    {η : ℝ} (hη : 0 < η) :
    (∫ ω : ℝ, ∑ i : Fin n, B i * lorentzianKernel (E i) η ω) = ∑ i : Fin n, B i := by
  have hint : ∀ i ∈ (Finset.univ : Finset (Fin n)),
      Integrable (fun ω : ℝ => B i * lorentzianKernel (E i) η ω) :=
    fun i _ => (integrable_lorentzianKernel (E i) hη).const_mul (B i)
  rw [MeasureTheory.integral_finsetSum Finset.univ hint]
  refine Finset.sum_congr rfl ?_
  intro i _
  rw [MeasureTheory.integral_const_mul, lorentzianKernel_univ_integral (E i) hη, mul_one]

end InfoGeometry.Nuclear.BohigasMomentLorentzianSumRuleBridge
