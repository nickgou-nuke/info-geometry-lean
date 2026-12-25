/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/

import Mathlib.Basic.Complex.Basic
import Mathlib.Data.Matrix.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic
import InfoGeometry.Algebra.FiniteSpinAlgebra
import InfoGeometry.Geometry.RindlerLapseCalculus
import InfoGeometry.Physics.NuclearFiveGradeCommonCarrierRepresentation
import InfoGeometry.Quantum.QuantumProperTimeHamiltonian
import InfoGeometry.QuantumGravity.MassEnergyEquivalenceOperator
import InfoGeometry.QuantumGravity.EppleyHannahNoGo

set_option autoImplicit false

/-!
# Quantum Clock Proper-Time Operator and $d$-Level Interferometric Visibility

Formalizes the quantum proper-time operator and multi-level clock interferometry
of Pikovski–Zych–Costa–Brukner:

1. **Non-commuting $(x, p)$ proper-time operator:**
   $\hat{\tau}(x, p) = t (1 + \Phi(\hat{x})/c^2 - \hat{p}^2 / (2 m^2 c^2))$
   on the CCR carrier `NuclearFiveGradeCommonCarrierRepresentation.Operator`,
   with `[X_q, P_q^2] = -4 P_q` and non-commutativity of the gravitational
   potential term `g • quadX` with the kinetic term `quadP * quadP`.
2. **Weak-field + special-relativistic proper-time difference:**
   exact formula for $\tau_2 - \tau_1$ and specialization to Rindler lapse at rest.
3. **General $d$-level quantum clock visibility:**
   $V = |\langle \psi_{\mathrm{clock}}(\tau_1) | \psi_{\mathrm{clock}}(\tau_2) \rangle|$
   satisfying $0 \le V \le 1$, $V = 1$ at $\tau_1 = \tau_2$ or for any single energy
   eigenstate, and strict visibility loss $V < 1$ whenever at least two populated
   energy levels have $\cos((E_j - E_k)(\tau_2 - \tau_1)/\hbar) < 1$.
4. **Exact 2-level law & bridge to `QuantumProperTimeHamiltonian`:**
   proves $V = |\cos((E_1 - E_0)(\tau_2 - \tau_1)/(2\hbar))|$, connects $V^2$
   to `reducedPathRho` and `purity2`, and shows visibility loss is invariant
   under the COW mass $m$, whereas the pure COW limit ($E_1 = E_0$) preserves
   $V = 1$ even with nonzero COW phase $m(\Phi_2 - \Phi_1)t/\hbar \ne 0$.
-/

noncomputable section

namespace InfoGeometry.QuantumGravity.QuantumClockProperTimeOperator

open Complex
open InfoGeometry.Algebra.FiniteSpin
open InfoGeometry.Geometry.RindlerLapseCalculus
open InfoGeometry.Physics.NuclearFiveGradeCommonCarrierRepresentation
open InfoGeometry.Quantum.QuantumProperTimeHamiltonian
open InfoGeometry.QuantumGravity.EppleyHannahNoGo

/-! ## 1. Non-Commuting Proper-Time Operator on the CCR Carrier -/

/-- Post-Newtonian proper-time operator on `Operator`:
`t • (1 + (c^2)⁻¹ • PhiOp - (2 * m^2 * c^2)⁻¹ • (P * P))`. -/
def properTimeOperator (t c m : ℝ) (PhiOp P : Operator) : Operator :=
  t • (1 + ((c ^ 2)⁻¹ : ℝ) • PhiOp - ((2 * m ^ 2 * c ^ 2)⁻¹ : ℝ) • (P * P))

/-- Canonical commutator of position quadrature `quadX` with squared momentum
quadrature `quadP * quadP`: `[X_q, P_q^2] = -4 • P_q`. -/
theorem comm_quadX_quadP_sq :
    quadX * (quadP * quadP) - (quadP * quadP) * quadX = (-4 : ℝ) • quadP := by
  have hcomm := quadX_quadP_commutator
  have hmove : quadX * quadP = quadP * quadX - (2 : ℝ) • (1 : Operator) := by
    have h := sub_eq_iff_eq_add.mp hcomm
    rw [h]
    abel
  calc
    quadX * (quadP * quadP) - (quadP * quadP) * quadX
        = (quadX * quadP) * quadP - quadP * (quadP * quadX) := by
          simp only [mul_assoc]
    _ = (quadP * quadX - (2 : ℝ) • (1 : Operator)) * quadP - quadP * (quadP * quadX) := by
          rw [hmove]
    _ = quadP * (quadX * quadP) - ((2 : ℝ) • (1 : Operator)) * quadP -
          quadP * (quadP * quadX) := by
          rw [sub_mul, mul_assoc]
    _ = quadP * (quadP * quadX - (2 : ℝ) • (1 : Operator)) -
          ((2 : ℝ) • (1 : Operator)) * quadP - quadP * (quadP * quadX) := by
          rw [hmove]
    _ = quadP * (quadP * quadX) - quadP * ((2 : ℝ) • (1 : Operator)) -
          ((2 : ℝ) • (1 : Operator)) * quadP - quadP * (quadP * quadX) := by
          rw [mul_sub]
    _ = -(quadP * ((2 : ℝ) • (1 : Operator))) - ((2 : ℝ) • (1 : Operator)) * quadP := by
          abel
    _ = -((2 : ℝ) • quadP) - (2 : ℝ) • quadP := by
          rw [mul_smul_comm, smul_mul_assoc, mul_one, one_mul]
    _ = (-4 : ℝ) • quadP := by
          have h22 : (2 : ℝ) • quadP + (2 : ℝ) • quadP = (4 : ℝ) • quadP := by
            rw [← add_smul]
            norm_num
          have h4 : (-4 : ℝ) • quadP = -((4 : ℝ) • quadP) := neg_smul (4 : ℝ) quadP
          rw [h4, ← h22]
          abel

/-- For any nonzero gravitational acceleration `g ≠ 0`, the linear potential
term `g • quadX` and the kinetic proper-time term `quadP * quadP` in
`properTimeOperator` fail to commute. -/
theorem properTime_potential_kinetic_noncomm (g : ℝ) (hg : g ≠ 0) :
    (g • quadX) * (quadP * quadP) ≠ (quadP * quadP) * (g • quadX) := by
  intro hEq
  have hdiff : (g • quadX) * (quadP * quadP) - (quadP * quadP) * (g • quadX) = 0 :=
    sub_eq_zero.mpr hEq
  rw [smul_mul_assoc, mul_smul_comm] at hdiff
  have hsub :
      g • (quadX * (quadP * quadP)) - g • ((quadP * quadP) * quadX) =
        g • (quadX * (quadP * quadP) - (quadP * quadP) * quadX) :=
    (smul_sub g _ _).symm
  rw [hsub, comm_quadX_quadP_sq, smul_smul] at hdiff
  have hne : g * (-4 : ℝ) ≠ 0 := mul_ne_zero hg (by norm_num)
  have hP0 : quadP = 0 := by
    calc
      quadP = (1 : ℝ) • quadP := (one_smul ℝ quadP).symm
      _ = ((g * (-4 : ℝ))⁻¹ * (g * (-4 : ℝ))) • quadP := by rw [inv_mul_cancel₀ hne]
      _ = (g * (-4 : ℝ))⁻¹ • ((g * (-4 : ℝ)) • quadP) := by rw [smul_smul]
      _ = (g * (-4 : ℝ))⁻¹ • (0 : Operator) := by rw [hdiff]
      _ = 0 := smul_zero _
  apply quadX_quadP_noncomm_witness
  rw [hP0, mul_zero, zero_mul]

/-- Closed non-commutativity witness on `Mat2C` imported from
`QuantumProperTimeHamiltonian` (`[σ_z, σ_x] ≠ 0`). -/
theorem mat2C_noncomm_witness : sigZ * sigX ≠ sigX * sigZ :=
  mat2C_sigZ_sigX_noncomm

/-! ## 2. Weak-Field + Special-Relativistic Proper Time -/

/-- Scalar weak-field and special-relativistic proper time
`τ(x, p) = t * (1 + Φ(x) / c^2 - p^2 / (2 m^2 c^2))`. -/
def weakFieldProperTime (t c m Φ p : ℝ) : ℝ :=
  t * (1 + Φ / c ^ 2 - p ^ 2 / (2 * m ^ 2 * c ^ 2))

/-- Exact proper-time difference between two phase-space branches `(Φ₁, p₁)` and `(Φ₂, p₂)`. -/
theorem weakFieldProperTime_diff (t c m Φ₁ Φ₂ p₁ p₂ : ℝ) (hc : c ≠ 0) (hm : m ≠ 0) :
    weakFieldProperTime t c m Φ₂ p₂ - weakFieldProperTime t c m Φ₁ p₁ =
      t * (Φ₂ - Φ₁) / c ^ 2 - t * (p₂ ^ 2 - p₁ ^ 2) / (2 * m ^ 2 * c ^ 2) := by
  have hc2 : c ^ 2 ≠ 0 := pow_ne_zero 2 hc
  have hm2 : m ^ 2 ≠ 0 := pow_ne_zero 2 hm
  unfold weakFieldProperTime
  field_simp [hc2, hm2]
  ring

/-- At rest (`p = 0`) in a uniform acceleration field `Φ = a c^2 x`, the
weak-field proper time reduces exactly to `t * lapse a x`. -/
theorem weakFieldProperTime_rest_rindler_eq (t c m a x : ℝ) (hc : c ≠ 0) :
    weakFieldProperTime t c m (a * c ^ 2 * x) 0 = t * lapse a x := by
  have hc2 : c ^ 2 ≠ 0 := pow_ne_zero 2 hc
  unfold weakFieldProperTime lapse
  field_simp [hc2]
  ring

/-! ## 3. General $d$-Level Quantum Clock Amplitudes and Visibility -/

/-- Time-evolved amplitude of the `k`-th internal energy level at proper time `τ`. -/
def evolvedClockAmp {d : ℕ} (E : Fin d → ℝ) (c : Fin d → ℂ) (τ hbar : ℝ) (k : Fin d) : ℂ :=
  c k * Complex.exp (-Complex.I * ((E k * τ / hbar : ℝ) : ℂ))

/-- Inner product `⟨ψ_clock(τ₁) | ψ_clock(τ₂)⟩` of two evolved clock states. -/
def clockOverlap {d : ℕ} (E : Fin d → ℝ) (c : Fin d → ℂ) (τ₁ τ₂ hbar : ℝ) : ℂ :=
  ∑ k : Fin d, starRingEnd ℂ (evolvedClockAmp E c τ₁ hbar k) * evolvedClockAmp E c τ₂ hbar k

/-- Squared interferometric visibility `V² = |⟨ψ_clock(τ₁) | ψ_clock(τ₂)⟩|²`. -/
def clockVisibilitySq {d : ℕ} (E : Fin d → ℝ) (c : Fin d → ℂ) (τ₁ τ₂ hbar : ℝ) : ℝ :=
  Complex.normSq (clockOverlap E c τ₁ τ₂ hbar)

/-- Interferometric visibility `V = |⟨ψ_clock(τ₁) | ψ_clock(τ₂)⟩|`. -/
def clockVisibility {d : ℕ} (E : Fin d → ℝ) (c : Fin d → ℂ) (τ₁ τ₂ hbar : ℝ) : ℝ :=
  Real.sqrt (clockVisibilitySq E c τ₁ τ₂ hbar)

private lemma star_exp_neg_I_mul_ofReal (x : ℝ) :
    starRingEnd ℂ (Complex.exp (-Complex.I * (x : ℂ))) = Complex.exp (Complex.I * (x : ℂ)) := by
  rw [← Complex.exp_conj]
  simp only [map_mul, map_neg, Complex.conj_I, Complex.conj_ofReal, neg_neg]

private lemma norm_exp_neg_I_mul_ofReal (x : ℝ) :
    ‖Complex.exp (-Complex.I * (x : ℂ))‖ = 1 := by
  rw [show -Complex.I * (x : ℂ) = ((-x : ℝ) : ℂ) * Complex.I by push_cast; ring]
  exact Complex.norm_exp_ofReal_mul_I (-x)

/-- Exact spectral-sum form of the clock overlap `⟨ψ(τ₁) | ψ(τ₂)⟩`. -/
theorem clockOverlap_eq {d : ℕ} (E : Fin d → ℝ) (c : Fin d → ℂ) (τ₁ τ₂ hbar : ℝ) :
    clockOverlap E c τ₁ τ₂ hbar =
      ∑ k : Fin d, ((Complex.normSq (c k) : ℝ) : ℂ) *
        Complex.exp (-Complex.I * ((E k * (τ₂ - τ₁) / hbar : ℝ) : ℂ)) := by
  unfold clockOverlap evolvedClockAmp
  apply Finset.sum_congr rfl
  intro k _hk
  rw [map_mul, star_exp_neg_I_mul_ofReal]
  have h1 :
      starRingEnd ℂ (c k) * Complex.exp (Complex.I * ((E k * τ₁ / hbar : ℝ) : ℂ)) *
        (c k * Complex.exp (-Complex.I * ((E k * τ₂ / hbar : ℝ) : ℂ))) =
      (starRingEnd ℂ (c k) * c k) *
        (Complex.exp (Complex.I * ((E k * τ₁ / hbar : ℝ) : ℂ)) *
          Complex.exp (-Complex.I * ((E k * τ₂ / hbar : ℝ) : ℂ))) := by
    ring
  rw [h1, Complex.normSq_eq_conj_mul_self, ← Complex.exp_add]
  congr 2
  push_cast
  ring

/-- Normalized clock states satisfy `0 ≤ V ≤ 1`. -/
theorem clockVisibility_zero_le_and_le_one {d : ℕ} (E : Fin d → ℝ) (c : Fin d → ℂ)
    (τ₁ τ₂ hbar : ℝ) (hnorm : ∑ k : Fin d, Complex.normSq (c k) = 1) :
    0 ≤ clockVisibility E c τ₁ τ₂ hbar ∧ clockVisibility E c τ₁ τ₂ hbar ≤ 1 := by
  constructor
  · exact Real.sqrt_nonneg _
  · have hvis_norm : clockVisibility E c τ₁ τ₂ hbar = ‖clockOverlap E c τ₁ τ₂ hbar‖ := by
      unfold clockVisibility clockVisibilitySq
      rw [Complex.norm_def]
    rw [hvis_norm, clockOverlap_eq]
    calc
      ‖∑ k : Fin d, ((Complex.normSq (c k) : ℝ) : ℂ) *
          Complex.exp (-Complex.I * ((E k * (τ₂ - τ₁) / hbar : ℝ) : ℂ))‖
          ≤ ∑ k : Fin d, ‖((Complex.normSq (c k) : ℝ) : ℂ) *
              Complex.exp (-Complex.I * ((E k * (τ₂ - τ₁) / hbar : ℝ) : ℂ))‖ :=
            norm_sum_le _ _
      _ = ∑ k : Fin d, Complex.normSq (c k) := by
            apply Finset.sum_congr rfl
            intro k _hk
            rw [norm_mul, norm_exp_neg_I_mul_ofReal, mul_one, Complex.norm_real,
              Real.norm_of_nonneg (Complex.normSq_nonneg _)]
      _ = 1 := hnorm

/-- Zero proper-time separation gives unit visibility `V = 1`. -/
theorem clockVisibility_eq_one_of_same_tau {d : ℕ} (E : Fin d → ℝ) (c : Fin d → ℂ)
    (τ hbar : ℝ) (hnorm : ∑ k : Fin d, Complex.normSq (c k) = 1) :
    clockVisibility E c τ τ hbar = 1 := by
  unfold clockVisibility clockVisibilitySq
  rw [clockOverlap_eq]
  have hov :
      (∑ k : Fin d, ((Complex.normSq (c k) : ℝ) : ℂ) *
        Complex.exp (-Complex.I * ((E k * (τ - τ) / hbar : ℝ) : ℂ))) = (1 : ℂ) := by
    have hsum :
        (∑ k : Fin d, ((Complex.normSq (c k) : ℝ) : ℂ) *
          Complex.exp (-Complex.I * ((E k * (τ - τ) / hbar : ℝ) : ℂ))) =
        ∑ k : Fin d, ((Complex.normSq (c k) : ℝ) : ℂ) := by
      apply Finset.sum_congr rfl
      intro k _hk
      simp [sub_self]
    rw [hsum, ← Complex.ofReal_sum, hnorm, Complex.ofReal_one]
  rw [hov, Complex.normSq_one, Real.sqrt_one]

/-- A clock prepared in a single internal energy eigenstate suffers no visibility drop. -/
theorem clockVisibility_eq_one_of_eigenstate {d : ℕ} (E : Fin d → ℝ) (c : Fin d → ℂ)
    (τ₁ τ₂ hbar : ℝ) (hnorm : ∑ k : Fin d, Complex.normSq (c k) = 1)
    (heig : ∃ k₀ : Fin d, ∀ k : Fin d, k ≠ k₀ → c k = 0) :
    clockVisibility E c τ₁ τ₂ hbar = 1 := by
  rcases heig with ⟨k₀, hk₀⟩
  have hpop : Complex.normSq (c k₀) = 1 := by
    have hsingle : ∑ k : Fin d, Complex.normSq (c k) = Complex.normSq (c k₀) := by
      apply Finset.sum_eq_single k₀
      · intro k _hk hne
        rw [hk₀ k hne, Complex.normSq_zero]
      · intro hk0
        exact False.elim (hk0 (Finset.mem_univ k₀))
    rw [hnorm] at hsingle
    exact hsingle.symm
  unfold clockVisibility clockVisibilitySq
  rw [clockOverlap_eq]
  have hov :
      (∑ k : Fin d, ((Complex.normSq (c k) : ℝ) : ℂ) *
        Complex.exp (-Complex.I * ((E k * (τ₂ - τ₁) / hbar : ℝ) : ℂ))) =
      Complex.exp (-Complex.I * ((E k₀ * (τ₂ - τ₁) / hbar : ℝ) : ℂ)) := by
    rw [Finset.sum_eq_single k₀]
    · rw [hpop, Complex.ofReal_one, one_mul]
    · intro k _hk hne
      rw [hk₀ k hne, Complex.normSq_zero, Complex.ofReal_zero, zero_mul]
    · intro hk0
      exact False.elim (hk0 (Finset.mem_univ k₀))
  have hns : Complex.normSq (Complex.exp (-Complex.I * ((E k₀ * (τ₂ - τ₁) / hbar : ℝ) : ℂ))) = 1 := by
    have hn : ‖Complex.exp (-Complex.I * ((E k₀ * (τ₂ - τ₁) / hbar : ℝ) : ℂ))‖ = 1 :=
      norm_exp_neg_I_mul_ofReal _
    rw [Complex.normSq_eq_norm_sq, hn, one_pow]
  rw [hov, hns, Real.sqrt_one]

private lemma clockOverlap_re_im {d : ℕ} (E : Fin d → ℝ) (c : Fin d → ℂ) (τ₁ τ₂ hbar : ℝ) :
    (clockOverlap E c τ₁ τ₂ hbar).re =
      ∑ k : Fin d, Complex.normSq (c k) * Real.cos (E k * (τ₂ - τ₁) / hbar) ∧
    (clockOverlap E c τ₁ τ₂ hbar).im =
      ∑ k : Fin d, -(Complex.normSq (c k) * Real.sin (E k * (τ₂ - τ₁) / hbar)) := by
  rw [clockOverlap_eq]
  have hterm : ∀ k : Fin d,
      ((Complex.normSq (c k) : ℝ) : ℂ) *
        Complex.exp (-Complex.I * ((E k * (τ₂ - τ₁) / hbar : ℝ) : ℂ)) =
      ((Complex.normSq (c k) * Real.cos (E k * (τ₂ - τ₁) / hbar) : ℝ) : ℂ) +
        (-(Complex.normSq (c k) * Real.sin (E k * (τ₂ - τ₁) / hbar)) : ℝ) * Complex.I := by
    intro k
    have hexp : Complex.exp (-Complex.I * ((E k * (τ₂ - τ₁) / hbar : ℝ) : ℂ)) =
        (Real.cos (E k * (τ₂ - τ₁) / hbar) : ℂ) +
          ((-Real.sin (E k * (τ₂ - τ₁) / hbar) : ℝ) : ℂ) * Complex.I := by
      rw [show -Complex.I * ((E k * (τ₂ - τ₁) / hbar : ℝ) : ℂ) =
          ((-(E k * (τ₂ - τ₁) / hbar) : ℝ) : ℂ) * Complex.I by push_cast; ring]
      rw [Complex.exp_ofReal_mul_I, Real.cos_neg, Real.sin_neg]
    rw [hexp]
    push_cast
    ring
  constructor
  · simp only [Complex.re_sum]
    apply Finset.sum_congr rfl
    intro k _hk
    rw [hterm k]
    simp only [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      Complex.I_re, Complex.I_im, mul_zero]
    ring
  · simp only [Complex.im_sum]
    apply Finset.sum_congr rfl
    intro k _hk
    rw [hterm k]
    simp only [Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
      Complex.I_re, Complex.I_im, mul_one, zero_mul, add_zero, zero_add]

private lemma clockVisibilitySq_gap_eq {d : ℕ} (E : Fin d → ℝ) (c : Fin d → ℂ) (τ₁ τ₂ hbar : ℝ) :
    (∑ k : Fin d, Complex.normSq (c k)) ^ 2 - clockVisibilitySq E c τ₁ τ₂ hbar =
      ∑ a : Fin d, ∑ b : Fin d,
        Complex.normSq (c a) * Complex.normSq (c b) *
          (1 - Real.cos ((E a - E b) * (τ₂ - τ₁) / hbar)) := by
  rcases clockOverlap_re_im E c τ₁ τ₂ hbar with ⟨hre, him⟩
  have hvis : clockVisibilitySq E c τ₁ τ₂ hbar =
      (clockOverlap E c τ₁ τ₂ hbar).re ^ 2 + (clockOverlap E c τ₁ τ₂ hbar).im ^ 2 := by
    unfold clockVisibilitySq
    rw [Complex.normSq_apply, sq, sq]
  rw [hvis, hre, him]
  have hcos_sq :
      (∑ k : Fin d, Complex.normSq (c k) * Real.cos (E k * (τ₂ - τ₁) / hbar)) ^ 2 +
        (∑ k : Fin d, -(Complex.normSq (c k) * Real.sin (E k * (τ₂ - τ₁) / hbar))) ^ 2 =
      ∑ a : Fin d, ∑ b : Fin d,
        Complex.normSq (c a) * Complex.normSq (c b) *
          Real.cos ((E a - E b) * (τ₂ - τ₁) / hbar) := by
    rw [sq, sq, Finset.sum_mul_sum, Finset.sum_mul_sum, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro a _ha
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro b _hb
    have hsub : Real.cos ((E a - E b) * (τ₂ - τ₁) / hbar) =
        Real.cos (E a * (τ₂ - τ₁) / hbar) * Real.cos (E b * (τ₂ - τ₁) / hbar) +
          Real.sin (E a * (τ₂ - τ₁) / hbar) * Real.sin (E b * (τ₂ - τ₁) / hbar) := by
      rw [show (E a - E b) * (τ₂ - τ₁) / hbar =
          E a * (τ₂ - τ₁) / hbar - E b * (τ₂ - τ₁) / hbar by ring]
      exact Real.cos_sub _ _
    rw [hsub]
    ring
  have hsum_sq :
      (∑ k : Fin d, Complex.normSq (c k)) ^ 2 =
        ∑ a : Fin d, ∑ b : Fin d, Complex.normSq (c a) * Complex.normSq (c b) := by
    rw [sq, Finset.sum_mul_sum]
  rw [hcos_sq, hsum_sq, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro a _ha
  rw [← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro b _hb
  ring

/-- **Multi-level gravitational time-dilation decoherence:**
whenever at least two populated levels `(j, k)` accumulate a non-trivial differential
clock phase `cos((E_j - E_k)(τ₂ - τ₁)/ħ) < 1`, the interferometric visibility
drops strictly below `1`. -/
theorem clockVisibility_strict_drop_multiLevel {d : ℕ} (E : Fin d → ℝ) (c : Fin d → ℂ)
    (τ₁ τ₂ hbar : ℝ) (hnorm : ∑ k : Fin d, Complex.normSq (c k) = 1)
    (j k : Fin d) (hjk : j ≠ k)
    (hj : 0 < Complex.normSq (c j)) (hk : 0 < Complex.normSq (c k))
    (hphase : Real.cos ((E j - E k) * (τ₂ - τ₁) / hbar) < 1) :
    clockVisibility E c τ₁ τ₂ hbar < 1 := by
  let f : Fin d → Fin d → ℝ := fun a b =>
    Complex.normSq (c a) * Complex.normSq (c b) *
      (1 - Real.cos ((E a - E b) * (τ₂ - τ₁) / hbar))
  have hf_nonneg : ∀ a b : Fin d, 0 ≤ f a b := by
    intro a b
    dsimp [f]
    refine mul_nonneg (mul_nonneg (Complex.normSq_nonneg _) (Complex.normSq_nonneg _)) ?_
    linarith [Real.cos_le_one ((E a - E b) * (τ₂ - τ₁) / hbar)]
  have hjk_pos : 0 < f j k := by
    dsimp [f]
    exact mul_pos (mul_pos hj hk) (sub_pos.mpr hphase)
  have hj_le : f j k ≤ ∑ b : Fin d, f j b :=
    Finset.single_le_sum (fun b _hb => hf_nonneg j b) (Finset.mem_univ k)
  have hk_le : f k j ≤ ∑ b : Fin d, f k b :=
    Finset.single_le_sum (fun b _hb => hf_nonneg k b) (Finset.mem_univ j)
  have hpair_le :
      (∑ b : Fin d, f j b) + (∑ b : Fin d, f k b) ≤ ∑ a : Fin d, ∑ b : Fin d, f a b := by
    have hpair_eq :
        ∑ a ∈ ({j, k} : Finset (Fin d)), (∑ b : Fin d, f a b) =
          (∑ b : Fin d, f j b) + (∑ b : Fin d, f k b) :=
      Finset.sum_pair hjk
    rw [← hpair_eq]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
      (fun a _ha _hna => Finset.sum_nonneg (fun b _hb => hf_nonneg a b))
  have hgap_pos : 0 < ∑ a : Fin d, ∑ b : Fin d, f a b :=
    lt_of_lt_of_le (add_pos_of_pos_of_nonneg hjk_pos (hf_nonneg k j))
      (le_trans (add_le_add hj_le hk_le) hpair_le)
  have hgap_eq := clockVisibilitySq_gap_eq E c τ₁ τ₂ hbar
  have hvis_lt_one : clockVisibilitySq E c τ₁ τ₂ hbar < 1 := by
    have hsum1 : (∑ a : Fin d, Complex.normSq (c a)) ^ 2 = 1 := by rw [hnorm, one_pow]
    change (∑ a : Fin d, Complex.normSq (c a)) ^ 2 - clockVisibilitySq E c τ₁ τ₂ hbar =
      ∑ a : Fin d, ∑ b : Fin d, f a b at hgap_eq
    linarith
  unfold clockVisibility
  rw [← Real.sqrt_one]
  exact Real.sqrt_lt_sqrt (Complex.normSq_nonneg _) hvis_lt_one

/-! ## 4. Exact 2-Level Clock Law & Bridge to `QuantumProperTimeHamiltonian` -/

/-- Exact 2-level squared visibility formula `V² = cos²((E₁ - E₀)(τ₂ - τ₁) / (2ħ))`. -/
theorem twoLevel_clockVisibilitySq_eq (E₀ E₁ τ₁ τ₂ hbar : ℝ) :
    clockVisibilitySq ![E₀, E₁] ![((Real.sqrt 2 : ℂ)⁻¹), ((Real.sqrt 2 : ℂ)⁻¹)] τ₁ τ₂ hbar =
      Real.cos ((E₁ - E₀) * (τ₂ - τ₁) / (2 * hbar)) ^ 2 := by
  have hns : Complex.normSq ((Real.sqrt 2 : ℂ)⁻¹) = 1 / 2 := by
    rw [show ((Real.sqrt 2 : ℂ)⁻¹) = (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) by push_cast; rfl]
    rw [Complex.normSq_ofReal, ← sq, inv_pow, Real.sq_sqrt (by norm_num)]
    norm_num
  have hsum :
      (∑ k : Fin 2, Complex.normSq ((![((Real.sqrt 2 : ℂ)⁻¹), ((Real.sqrt 2 : ℂ)⁻¹)]) k)) = 1 := by
    rw [Fin.sum_univ_two]
    simp [hns]
    norm_num
  have hgap := clockVisibilitySq_gap_eq ![E₀, E₁]
    ![((Real.sqrt 2 : ℂ)⁻¹), ((Real.sqrt 2 : ℂ)⁻¹)] τ₁ τ₂ hbar
  rw [hsum, one_pow] at hgap
  rw [Fin.sum_univ_two] at hgap
  simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
    hns, sub_self, zero_mul, zero_div, Real.cos_zero, mul_zero, add_zero, zero_add] at hgap
  have hcos_neg :
      Real.cos ((E₀ - E₁) * (τ₂ - τ₁) / hbar) = Real.cos ((E₁ - E₀) * (τ₂ - τ₁) / hbar) := by
    rw [show (E₀ - E₁) * (τ₂ - τ₁) / hbar = -((E₁ - E₀) * (τ₂ - τ₁) / hbar) by ring,
      Real.cos_neg]
  rw [hcos_neg] at hgap
  have hhalf : Real.cos ((E₁ - E₀) * (τ₂ - τ₁) / (2 * hbar)) ^ 2 =
      (1 + Real.cos ((E₁ - E₀) * (τ₂ - τ₁) / hbar)) / 2 := by
    have h2 := Real.cos_two_mul ((E₁ - E₀) * (τ₂ - τ₁) / (2 * hbar))
    rw [show 2 * ((E₁ - E₀) * (τ₂ - τ₁) / (2 * hbar)) = (E₁ - E₀) * (τ₂ - τ₁) / hbar by
      ring] at h2
    linarith [Real.cos_sq_add_sin_sq ((E₁ - E₀) * (τ₂ - τ₁) / (2 * hbar))]
  linarith

/-- Exact 2-level visibility formula `V = |cos((E₁ - E₀)(τ₂ - τ₁) / (2ħ))|`. -/
theorem twoLevel_clockVisibility_eq (E₀ E₁ τ₁ τ₂ hbar : ℝ) :
    clockVisibility ![E₀, E₁] ![((Real.sqrt 2 : ℂ)⁻¹), ((Real.sqrt 2 : ℂ)⁻¹)] τ₁ τ₂ hbar =
      |Real.cos ((E₁ - E₀) * (τ₂ - τ₁) / (2 * hbar))| := by
  unfold clockVisibility
  rw [twoLevel_clockVisibilitySq_eq, Real.sqrt_sq_eq_abs]

/-- **Bridge to `QuantumProperTimeHamiltonian`:**
For `E_k = ħ ω_k` (`ħ ≠ 0`), the 2-level clock visibility squared equals the normalized
off-diagonal coherence `4 |ρ_path(0, 1)|²` and determines the reduced path purity
`Tr(ρ_path²) = 1/2 + 1/2 * V²`, independent of the COW mass `m`. -/
theorem twoLevel_visibility_bridges_reducedPathRho
    (m ω₀ ω₁ τ₁ τ₂ hbar : ℝ) (hh : hbar ≠ 0) :
    clockVisibilitySq ![hbar * ω₀, hbar * ω₁]
        ![((Real.sqrt 2 : ℂ)⁻¹), ((Real.sqrt 2 : ℂ)⁻¹)] τ₁ τ₂ hbar =
      4 * Complex.normSq (reducedPathRho m ω₀ ω₁ τ₁ τ₂ 0 1) ∧
    purity2 (reducedPathRho m ω₀ ω₁ τ₁ τ₂) =
      1 / 2 + (1 / 2 : ℝ) *
        clockVisibilitySq ![hbar * ω₀, hbar * ω₁]
          ![((Real.sqrt 2 : ℂ)⁻¹), ((Real.sqrt 2 : ℂ)⁻¹)] τ₁ τ₂ hbar := by
  have hfreq : (hbar * ω₁ - hbar * ω₀) * (τ₂ - τ₁) / (2 * hbar) =
      (ω₁ - ω₀) * (τ₂ - τ₁) / 2 := by
    field_simp [hh]
  have hvis :
      clockVisibilitySq ![hbar * ω₀, hbar * ω₁]
        ![((Real.sqrt 2 : ℂ)⁻¹), ((Real.sqrt 2 : ℂ)⁻¹)] τ₁ τ₂ hbar =
      Real.cos ((ω₁ - ω₀) * (τ₂ - τ₁) / 2) ^ 2 := by
    rw [twoLevel_clockVisibilitySq_eq, hfreq]
  constructor
  · rw [hvis, evolved_path_visibility_squared]
  · rw [hvis, evolved_reducedPathPurity_exact]

/-- Visibility loss and reduced path purity are invariant under shifts of the
rest-mass parameter `m` entering the COW phase. -/
theorem twoLevel_visibility_cow_mass_invariant
    (m₁ m₂ ω₀ ω₁ τ₁ τ₂ hbar : ℝ) (hh : hbar ≠ 0) :
    4 * Complex.normSq (reducedPathRho m₁ ω₀ ω₁ τ₁ τ₂ 0 1) =
      4 * Complex.normSq (reducedPathRho m₂ ω₀ ω₁ τ₁ τ₂ 0 1) ∧
    purity2 (reducedPathRho m₁ ω₀ ω₁ τ₁ τ₂) =
      purity2 (reducedPathRho m₂ ω₀ ω₁ τ₁ τ₂) := by
  have h1 := twoLevel_visibility_bridges_reducedPathRho m₁ ω₀ ω₁ τ₁ τ₂ hbar hh
  have h2 := twoLevel_visibility_bridges_reducedPathRho m₂ ω₀ ω₁ τ₁ τ₂ hbar hh
  constructor
  · rw [← h1.1, h2.1]
  · rw [h1.2, h2.2]

/-- **Pure COW Limit vs. Clock Time-Dilation:**
When internal levels are degenerate (`E₁ = E₀`), `V = 1` and the reduced path state
stays pure (`Tr(ρ_path²) = 1`), even when the rest-mass COW phase
`m * (Φ₂ - Φ₁) * t / ħ` and weak-field proper-time difference are strictly nonzero. -/
theorem twoLevel_pure_cow_limit_unit_visibility
    (m E₀ Φ₁ Φ₂ t hbar c : ℝ)
    (hm : m ≠ 0) (hΦ : Φ₂ ≠ Φ₁) (ht : t ≠ 0) (hh : hbar ≠ 0) (hc : c ≠ 0) :
    m * (Φ₂ - Φ₁) * t / hbar ≠ 0 ∧
    weakFieldProperTime t c m Φ₂ 0 - weakFieldProperTime t c m Φ₁ 0 ≠ 0 ∧
    clockVisibility ![E₀, E₀] ![((Real.sqrt 2 : ℂ)⁻¹), ((Real.sqrt 2 : ℂ)⁻¹)]
      (weakFieldProperTime t c m Φ₁ 0) (weakFieldProperTime t c m Φ₂ 0) hbar = 1 ∧
    purity2 (reducedPathRho m (E₀ / hbar) (E₀ / hbar)
      (weakFieldProperTime t c m Φ₁ 0) (weakFieldProperTime t c m Φ₂ 0)) = 1 := by
  have hΦdiff : Φ₂ - Φ₁ ≠ 0 := sub_ne_zero.mpr hΦ
  have hcow : m * (Φ₂ - Φ₁) * t / hbar ≠ 0 :=
    div_ne_zero (mul_ne_zero (mul_ne_zero hm hΦdiff) ht) hh
  have htau : weakFieldProperTime t c m Φ₂ 0 - weakFieldProperTime t c m Φ₁ 0 ≠ 0 := by
    rw [weakFieldProperTime_diff t c m Φ₁ Φ₂ 0 0 hc hm]
    have hc2 : c ^ 2 ≠ 0 := pow_ne_zero 2 hc
    have hsub0 : (0 : ℝ) ^ 2 - (0 : ℝ) ^ 2 = 0 := by norm_num
    rw [hsub0, mul_zero, zero_div, sub_zero]
    exact div_ne_zero (mul_ne_zero ht hΦdiff) hc2
  have hvis :
      clockVisibility ![E₀, E₀] ![((Real.sqrt 2 : ℂ)⁻¹), ((Real.sqrt 2 : ℂ)⁻¹)]
        (weakFieldProperTime t c m Φ₁ 0) (weakFieldProperTime t c m Φ₂ 0) hbar = 1 := by
    rw [twoLevel_clockVisibility_eq]
    simp
  have hpurity :
      purity2 (reducedPathRho m (E₀ / hbar) (E₀ / hbar)
        (weakFieldProperTime t c m Φ₁ 0) (weakFieldProperTime t c m Φ₂ 0)) = 1 :=
    cow_limit_remains_pure m (E₀ / hbar) (E₀ / hbar)
      (weakFieldProperTime t c m Φ₁ 0) (weakFieldProperTime t c m Φ₂ 0) (Or.inl rfl)
  exact ⟨hcow, htau, hvis, hpurity⟩

end InfoGeometry.QuantumGravity.QuantumClockProperTimeOperator
