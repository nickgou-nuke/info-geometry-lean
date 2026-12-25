/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Basic.Complex.Basic
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Kramers–Kronig Dispersive-Absorptive & Herglotz Optical-Theorem Bridge

Formalizes in native Mathlib `v4.36.0`:
1. **Retarded Finite-Pole Green's Function (`G(z) = ∑ k, B k / (z - E k)`):**
   Exact dispersive real part `(ω - E₀) B / ((ω - E₀)² + η²)` and absorptive Lorentzian
   imaginary part `-B η / ((ω - E₀)² + η²)` on `z = ω + i η`.
2. **Herglotz Passivity Sign & Single-Pole Optical Theorem:**
   - Upper-half-plane passivity: `Im G(ω + i η) ≤ 0` (`< 0` when `∃ k₀, B k₀ > 0`) for `η > 0`.
   - Exact single-pole optical theorem: `|G(ω + i η)|² = -(B / η) Im G(ω + i η)`.
3. **Schwarz Reflection & Static Polarizability Sum Rule:**
   - `star (G z) = G (star z)` (`retardedResolvent_conj`).
   - `-(G 0).re = ∑ k, B k / E k = m_{-1}` (`retardedResolvent_static_polarizability`).
4. **Exact Dispersive Kramers–Kronig Window Integral:**
   - `∫ ω in a..b, (ω - E₀) / ((ω - E₀)² + η²) = (log((b - E₀)² + η²) - log((a - E₀)² + η²)) / 2`.
   - Exact principal-value odd-pole cancellation over symmetric windows `[E₀ - R, E₀ + R]`.
-/

namespace InfoGeometry.Nuclear.KramersKronigHerglotzOpticalBridge

open MeasureTheory intervalIntegral

/-- Single-pole retarded Green's function `B / (z - E₀)`. -/
noncomputable def singlePoleResolvent (E₀ B : ℝ) (z : ℂ) : ℂ :=
  (B : ℂ) / (z - (E₀ : ℂ))

/-- Finite-pole retarded Green's function `G(z) = ∑ k, B_k / (z - E_k)`. -/
noncomputable def retardedResolvent {n : ℕ} (E B : Fin n → ℝ) (z : ℂ) : ℂ :=
  ∑ k : Fin n, singlePoleResolvent (E k) (B k) z

theorem singlePoleResolvent_re (E₀ B ω η : ℝ) :
    (singlePoleResolvent E₀ B (⟨ω, η⟩ : ℂ)).re =
      B * (ω - E₀) / ((ω - E₀) ^ 2 + η ^ 2) := by
  unfold singlePoleResolvent
  rw [Complex.div_re]
  have hnorm : Complex.normSq ((⟨ω, η⟩ : ℂ) - (E₀ : ℂ)) = (ω - E₀) ^ 2 + η ^ 2 := by
    simp [Complex.normSq_apply]
    ring
  simp [hnorm]

theorem singlePoleResolvent_im (E₀ B ω η : ℝ) :
    (singlePoleResolvent E₀ B (⟨ω, η⟩ : ℂ)).im =
      -B * η / ((ω - E₀) ^ 2 + η ^ 2) := by
  unfold singlePoleResolvent
  rw [Complex.div_im]
  have hnorm : Complex.normSq ((⟨ω, η⟩ : ℂ) - (E₀ : ℂ)) = (ω - E₀) ^ 2 + η ^ 2 := by
    simp [Complex.normSq_apply]
    ring
  simp [hnorm]
  ring

theorem retardedResolvent_re {n : ℕ} (E B : Fin n → ℝ) (ω η : ℝ) :
    (retardedResolvent E B (⟨ω, η⟩ : ℂ)).re =
      ∑ k : Fin n, B k * (ω - E k) / ((ω - E k) ^ 2 + η ^ 2) := by
  unfold retardedResolvent
  rw [Complex.re_sum]
  refine Finset.sum_congr rfl ?_
  intro k _
  exact singlePoleResolvent_re (E k) (B k) ω η

theorem retardedResolvent_im {n : ℕ} (E B : Fin n → ℝ) (ω η : ℝ) :
    (retardedResolvent E B (⟨ω, η⟩ : ℂ)).im =
      ∑ k : Fin n, -B k * η / ((ω - E k) ^ 2 + η ^ 2) := by
  unfold retardedResolvent
  rw [Complex.im_sum]
  refine Finset.sum_congr rfl ?_
  intro k _
  exact singlePoleResolvent_im (E k) (B k) ω η

/-- **Herglotz Passivity:** In the upper half-plane (`η > 0`), nonnegative pole strengths
`B_k ≥ 0` guarantee `Im G(ω + i η) ≤ 0`. -/
theorem retardedResolvent_im_nonpos {n : ℕ} {E B : Fin n → ℝ}
    (hB : ∀ k, 0 ≤ B k) {η : ℝ} (hη : 0 < η) (ω : ℝ) :
    (retardedResolvent E B (⟨ω, η⟩ : ℂ)).im ≤ 0 := by
  rw [retardedResolvent_im]
  refine Finset.sum_nonpos ?_
  intro k _
  have hden : 0 < (ω - E k) ^ 2 + η ^ 2 := add_pos_of_nonneg_of_pos (sq_nonneg _) (pow_pos hη 2)
  have hnum : -B k * η ≤ 0 := mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (hB k)) hη.le
  exact div_nonpos_of_nonpos_of_nonneg hnum hden.le

/-- Strictly negative absorptive part whenever at least one active pole `B k₀ > 0` exists. -/
theorem retardedResolvent_im_neg {n : ℕ} {E B : Fin n → ℝ}
    (hB : ∀ k, 0 ≤ B k) (hpos : ∃ k₀ : Fin n, 0 < B k₀) {η : ℝ} (hη : 0 < η) (ω : ℝ) :
    (retardedResolvent E B (⟨ω, η⟩ : ℂ)).im < 0 := by
  rw [retardedResolvent_im]
  obtain ⟨k₀, hk₀⟩ := hpos
  have hneg : 0 < ∑ k : Fin n, B k * η / ((ω - E k) ^ 2 + η ^ 2) := by
    refine Finset.sum_pos' ?_ ⟨k₀, Finset.mem_univ k₀, ?_⟩
    · intro k _
      have hden : 0 < (ω - E k) ^ 2 + η ^ 2 := add_pos_of_nonneg_of_pos (sq_nonneg _) (pow_pos hη 2)
      exact div_nonneg (mul_nonneg (hB k) hη.le) hden.le
    · have hden0 : 0 < (ω - E k₀) ^ 2 + η ^ 2 :=
        add_pos_of_nonneg_of_pos (sq_nonneg _) (pow_pos hη 2)
      exact div_pos (mul_pos hk₀ hη) hden0
  have heq :
      (∑ k : Fin n, -B k * η / ((ω - E k) ^ 2 + η ^ 2)) =
        -(∑ k : Fin n, B k * η / ((ω - E k) ^ 2 + η ^ 2)) := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl ?_
    intro k _
    ring
  linarith [hneg, heq]

/-- **Single-Pole Optical Theorem:** `|G(ω + i η)|² = -(B / η) Im G(ω + i η)`. -/
theorem singlePole_optical_theorem (E₀ B ω : ℝ) {η : ℝ} (hη : 0 < η) :
    (singlePoleResolvent E₀ B (⟨ω, η⟩ : ℂ)).re ^ 2 +
        (singlePoleResolvent E₀ B (⟨ω, η⟩ : ℂ)).im ^ 2 =
      -(B / η) * (singlePoleResolvent E₀ B (⟨ω, η⟩ : ℂ)).im := by
  rw [singlePoleResolvent_re, singlePoleResolvent_im]
  have hη_ne : η ≠ 0 := hη.ne'
  have hden : (ω - E₀) ^ 2 + η ^ 2 ≠ 0 :=
    (add_pos_of_nonneg_of_pos (sq_nonneg _) (pow_pos hη 2)).ne'
  field_simp [hη_ne, hden]

/-- Schwarz reflection / crossing symmetry `G(z)* = G(z*)`. -/
theorem retardedResolvent_conj {n : ℕ} (E B : Fin n → ℝ) (z : ℂ) :
    star (retardedResolvent E B z) = retardedResolvent E B (star z) := by
  unfold retardedResolvent singlePoleResolvent
  simp

/-- Static polarizability sum-rule limit: `-(G 0).re = ∑ k, B k / E k = m_{-1}`. -/
theorem retardedResolvent_static_polarizability {n : ℕ} {E : Fin n → ℝ}
    (hE : ∀ k, E k ≠ 0) (B : Fin n → ℝ) :
    -(retardedResolvent E B 0).re = ∑ k : Fin n, B k / E k := by
  have hz0 : (0 : ℂ) = (⟨0, 0⟩ : ℂ) := rfl
  rw [hz0, retardedResolvent_re, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl ?_
  intro k _
  have hEk : E k ≠ 0 := hE k
  field_simp [hEk]
  ring

/-- Dispersive Hilbert-transform / principal-value Cauchy kernel
`K(ω; E₀, η) = (ω - E₀) / ((ω - E₀)² + η²)`. -/
noncomputable def dispersiveKernel (E₀ η ω : ℝ) : ℝ :=
  (ω - E₀) / ((ω - E₀) ^ 2 + η ^ 2)

private lemma hasDerivAt_dispersiveAntideriv (E₀ : ℝ) {η : ℝ} (hη : 0 < η) (ω : ℝ) :
    HasDerivAt (fun x : ℝ => Real.log ((x - E₀) ^ 2 + η ^ 2) / 2)
      (dispersiveKernel E₀ η ω) ω := by
  have hsub : HasDerivAt (fun x : ℝ => x - E₀) 1 ω := (hasDerivAt_id ω).sub_const E₀
  have hsq : HasDerivAt (fun x : ℝ => (x - E₀) ^ 2) (2 * (ω - E₀) ^ 1 * 1) ω :=
    hsub.pow 2
  have hsum : HasDerivAt (fun x : ℝ => (x - E₀) ^ 2 + η ^ 2) (2 * (ω - E₀)) ω := by
    refine (hsq.add_const (η ^ 2)).congr_deriv ?_
    ring
  have hne : (ω - E₀) ^ 2 + η ^ 2 ≠ 0 :=
    (add_pos_of_nonneg_of_pos (sq_nonneg _) (pow_pos hη 2)).ne'
  have hlog := hsum.log hne
  have hdiv := hlog.div_const (2 : ℝ)
  refine hdiv.congr_deriv ?_
  unfold dispersiveKernel
  field_simp [hne]

/-- **Exact Dispersive Kramers–Kronig Window Integral:**
`∫ ω in a..b, (ω - E₀) / ((ω - E₀)² + η²) = (log((b - E₀)² + η²) - log((a - E₀)² + η²)) / 2`. -/
theorem dispersiveKernel_window_integral (E₀ : ℝ) {η : ℝ} (hη : 0 < η) (a b : ℝ) :
    (∫ ω in a..b, dispersiveKernel E₀ η ω) =
      (Real.log ((b - E₀) ^ 2 + η ^ 2) - Real.log ((a - E₀) ^ 2 + η ^ 2)) / 2 := by
  have hcont : Continuous (dispersiveKernel E₀ η) := by
    unfold dispersiveKernel
    refine (continuous_id.sub continuous_const).div
      (((continuous_id.sub continuous_const).pow 2).add continuous_const) ?_
    intro ω
    exact (add_pos_of_nonneg_of_pos (sq_nonneg _) (pow_pos hη 2)).ne'
  have hint : IntervalIntegrable (dispersiveKernel E₀ η) volume a b := hcont.intervalIntegrable a b
  have hderiv : ∀ ω ∈ Set.uIcc a b,
      HasDerivAt (fun x : ℝ => Real.log ((x - E₀) ^ 2 + η ^ 2) / 2)
        (dispersiveKernel E₀ η ω) ω :=
    fun ω _ => hasDerivAt_dispersiveAntideriv E₀ hη ω
  rw [integral_eq_sub_of_hasDerivAt hderiv hint]
  ring

/-- Exact symmetric principal-value cancellation around any resonance pole `E₀`. -/
theorem dispersiveKernel_symm_window_zero (E₀ : ℝ) {η : ℝ} (hη : 0 < η) (R : ℝ) :
    (∫ ω in (E₀ - R)..(E₀ + R), dispersiveKernel E₀ η ω) = 0 := by
  rw [dispersiveKernel_window_integral E₀ hη (E₀ - R) (E₀ + R)]
  have heq : (E₀ + R - E₀) ^ 2 + η ^ 2 = (E₀ - R - E₀) ^ 2 + η ^ 2 := by ring
  rw [heq, sub_self, zero_div]

end InfoGeometry.Nuclear.KramersKronigHerglotzOpticalBridge
