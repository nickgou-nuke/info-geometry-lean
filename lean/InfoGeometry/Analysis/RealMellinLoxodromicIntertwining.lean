/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import Mathlib
import Mathlib.Analysis.Normed.Algebra.MatrixExponential
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Topology.Instances.AddCircle.Defs
import Mathlib.Topology.Instances.AddCircle.Real
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.Tactic

/-!
# Real Mellin intertwining, loxodromic exponential, dyadic scale quotient, and causal-diamond flow

This owner formalizes four concrete bridges connecting logarithmic scale, signal analysis,
loxodromic `2 × 2` rotations, and causal-diamond geometric modular flow:

1. **Real-operator Mellin intertwining:** For `(D_s f)(r) = f (exp (-s) * r)` and
   `M_ω[f] = (∫_{0}^{∞} f(r) cos(ω log r) dr/r, ∫_{0}^{∞} f(r) sin(ω log r) dr/r)`,
   we prove the log-coordinate identification with the Fourier integral on `ℝ` and
   `M_ω[D_s f] = R_{ω s} *ᵥ M_ω[f]`.
2. **Loxodromic matrix exponential:** For `J₂ = [[0, -1], [1, 0]]`,
   `exp (u • (α • 1 + β • J₂)) = exp (α u) • (cos (β u) • 1 + sin (β u) • J₂)`.
3. **Discrete scale invariance & dyadic quotient:** Characterization `f(λ r) = λ^α f(r)`
   via 1-periodic `P(v)`, mantissa-exponent decomposition `r = 2^k m` (`1 ≤ m < 2`),
   and equivalence `(ℝ_{>0} / 2^ℤ) ≃ AddCircle (Real.log 2)`.
4. **Causal-diamond `(0, 1, ∞)` modular flow:** Fractional linear coordinates
   `q_± = (R + x_±)/(R - x_±)` sending `-R ↦ 0, 0 ↦ 1, R⁻ ↦ +∞`, the flow
   `q_±(s) = exp(2π s) q_±(0)`, its group law, diamond preservation, exact ODEs
   `dt/ds = (π/R)(R² - t² - r²)`, `dr/ds = -(2π/R) t r`, and expansion-peak-contraction.
-/

set_option autoImplicit false

noncomputable section

namespace InfoGeometry.Analysis.RealMellinLoxodromicIntertwining

open MeasureTheory Filter Topology Real Matrix
open scoped BigOperators Nat

/-! ## 1. Real-operator Mellin transform and dilation-rotation intertwining -/

/-- Multiplicative dilation `(D_s f)(r) = f (exp (-s) * r)`. -/
def dilation (s : ℝ) (f : ℝ → ℝ) (r : ℝ) : ℝ :=
  f (Real.exp (-s) * r)

/-- Real `2 × 2` rotation matrix `R_θ`. -/
def rot2 (θ : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![Real.cos θ, -Real.sin θ; Real.sin θ, Real.cos θ]

/-- Cosine component of the real Mellin operator with Haar measure `dr / r`. -/
def mellinCos (ω : ℝ) (f : ℝ → ℝ) : ℝ :=
  ∫ r in Set.Ioi (0 : ℝ), r⁻¹ * (f r * Real.cos (ω * Real.log r))

/-- Sine component of the real Mellin operator with Haar measure `dr / r`. -/
def mellinSin (ω : ℝ) (f : ℝ → ℝ) : ℝ :=
  ∫ r in Set.Ioi (0 : ℝ), r⁻¹ * (f r * Real.sin (ω * Real.log r))

/-- Two-component real Mellin readout `M_ω[f]`. -/
def mellinVec (ω : ℝ) (f : ℝ → ℝ) : Fin 2 → ℝ :=
  ![mellinCos ω f, mellinSin ω f]

/-- Log-coordinate equivalence for `mellinCos`: `u = log r`. -/
theorem mellinCos_eq_integral_exp (ω : ℝ) (f : ℝ → ℝ) :
    mellinCos ω f = ∫ u : ℝ, f (Real.exp u) * Real.cos (ω * u) := by
  have h := integral_comp_log_Ioi_zero (fun u : ℝ => f (Real.exp u) * Real.cos (ω * u))
  have hcongr : (fun r : ℝ => r⁻¹ • (f (Real.exp (Real.log r)) * Real.cos (ω * Real.log r))) =ᵐ[volume.restrict (Set.Ioi (0 : ℝ))]
      (fun r : ℝ => r⁻¹ * (f r * Real.cos (ω * Real.log r))) := by
    refine (ae_restrict_iff' measurableSet_Ioi).mpr ?_
    filter_upwards with r hr
    rw [smul_eq_mul, Real.exp_log (Set.mem_Ioi.mp hr)]
  rw [mellinCos, ← integral_congr_ae hcongr]
  exact h

/-- Log-coordinate equivalence for `mellinSin`: `u = log r`. -/
theorem mellinSin_eq_integral_exp (ω : ℝ) (f : ℝ → ℝ) :
    mellinSin ω f = ∫ u : ℝ, f (Real.exp u) * Real.sin (ω * u) := by
  have h := integral_comp_log_Ioi_zero (fun u : ℝ => f (Real.exp u) * Real.sin (ω * u))
  have hcongr : (fun r : ℝ => r⁻¹ • (f (Real.exp (Real.log r)) * Real.sin (ω * Real.log r))) =ᵐ[volume.restrict (Set.Ioi (0 : ℝ))]
      (fun r : ℝ => r⁻¹ * (f r * Real.sin (ω * Real.log r))) := by
    refine (ae_restrict_iff' measurableSet_Ioi).mpr ?_
    filter_upwards with r hr
    rw [smul_eq_mul, Real.exp_log (Set.mem_Ioi.mp hr)]
  rw [mellinSin, ← integral_congr_ae hcongr]
  exact h

private lemma integral_Ioi_mul_haar (g : ℝ → ℝ) {b : ℝ} (hb : 0 < b) :
    ∫ r in Set.Ioi (0 : ℝ), r⁻¹ * g (b * r) = ∫ u in Set.Ioi (0 : ℝ), u⁻¹ * g u := by
  have h := integral_comp_mul_left_Ioi (fun u : ℝ => u⁻¹ * g u) 0 hb
  rw [mul_zero] at h
  have hcongr : (fun r : ℝ => (b * r)⁻¹ * g (b * r)) = fun r : ℝ => b⁻¹ * (r⁻¹ * g (b * r)) := by
    funext r
    rw [mul_inv, mul_assoc]
  rw [hcongr, integral_const_mul, smul_eq_mul] at h
  exact (mul_left_cancel₀ (inv_ne_zero hb.ne') h)

private lemma integrableOn_Ioi_mul_haar_iff (g : ℝ → ℝ) {b : ℝ} (hb : 0 < b) :
    IntegrableOn (fun r : ℝ => r⁻¹ * g (b * r)) (Set.Ioi (0 : ℝ)) ↔
      IntegrableOn (fun u : ℝ => u⁻¹ * g u) (Set.Ioi (0 : ℝ)) := by
  have h := (MeasureTheory.integrableOn_Ioi_comp_mul_left_iff (fun u : ℝ => u⁻¹ * g u) 0 hb)
  rw [mul_zero] at h
  have hcongr : (fun r : ℝ => (b * r)⁻¹ * g (b * r)) = fun r : ℝ => b⁻¹ * (r⁻¹ * g (b * r)) := by
    funext r
    rw [mul_inv, mul_assoc]
  rw [hcongr] at h
  exact (integrable_const_mul_iff (isUnit_iff_ne_zero.mpr (inv_ne_zero hb.ne')) _).symm.trans h

theorem mellinCos_dilation (ω s : ℝ) (f : ℝ → ℝ)
    (hc : IntegrableOn (fun r : ℝ => r⁻¹ * (f r * Real.cos (ω * Real.log r))) (Set.Ioi (0 : ℝ)))
    (hs : IntegrableOn (fun r : ℝ => r⁻¹ * (f r * Real.sin (ω * Real.log r))) (Set.Ioi (0 : ℝ))) :
    mellinCos ω (dilation s f) =
      Real.cos (ω * s) * mellinCos ω f - Real.sin (ω * s) * mellinSin ω f := by
  let b := Real.exp (-s)
  have hb : 0 < b := Real.exp_pos _
  have hsub :
      mellinCos ω (dilation s f) =
        ∫ u in Set.Ioi (0 : ℝ), u⁻¹ * (f u * Real.cos (ω * Real.log (u * Real.exp s))) := by
    have hcongr : (fun r : ℝ => r⁻¹ * (dilation s f r * Real.cos (ω * Real.log r))) =ᵐ[volume.restrict (Set.Ioi (0 : ℝ))]
        (fun r : ℝ => r⁻¹ * (f (b * r) * Real.cos (ω * Real.log ((b * r) * Real.exp s)))) := by
      refine (ae_restrict_iff' measurableSet_Ioi).mpr ?_
      filter_upwards with r _
      have hb_inv : b * r * Real.exp s = r := by
        dsimp [b]
        rw [mul_right_comm, ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_mul]
      rw [dilation, hb_inv]
    rw [mellinCos, integral_congr_ae hcongr]
    exact integral_Ioi_mul_haar (fun u => f u * Real.cos (ω * Real.log (u * Real.exp s))) hb
  rw [hsub]
  have hsplit : (fun u : ℝ => u⁻¹ * (f u * Real.cos (ω * Real.log (u * Real.exp s)))) =ᵐ[volume.restrict (Set.Ioi (0 : ℝ))]
      (fun u : ℝ => Real.cos (ω * s) * (u⁻¹ * (f u * Real.cos (ω * Real.log u))) -
        Real.sin (ω * s) * (u⁻¹ * (f u * Real.sin (ω * Real.log u)))) := by
    refine (ae_restrict_iff' measurableSet_Ioi).mpr ?_
    filter_upwards with u hu
    have hu_pos : 0 < u := Set.mem_Ioi.mp hu
    rw [Real.log_mul hu_pos.ne' (Real.exp_ne_zero s), Real.log_exp, mul_add, Real.cos_add]
    ring
  rw [integral_congr_ae hsplit,
    integral_sub (hc.const_mul (Real.cos (ω * s))) (hs.const_mul (Real.sin (ω * s))),
    integral_const_mul, integral_const_mul]
  rfl

theorem mellinSin_dilation (ω s : ℝ) (f : ℝ → ℝ)
    (hc : IntegrableOn (fun r : ℝ => r⁻¹ * (f r * Real.cos (ω * Real.log r))) (Set.Ioi (0 : ℝ)))
    (hs : IntegrableOn (fun r : ℝ => r⁻¹ * (f r * Real.sin (ω * Real.log r))) (Set.Ioi (0 : ℝ))) :
    mellinSin ω (dilation s f) =
      Real.sin (ω * s) * mellinCos ω f + Real.cos (ω * s) * mellinSin ω f := by
  let b := Real.exp (-s)
  have hb : 0 < b := Real.exp_pos _
  have hsub :
      mellinSin ω (dilation s f) =
        ∫ u in Set.Ioi (0 : ℝ), u⁻¹ * (f u * Real.sin (ω * Real.log (u * Real.exp s))) := by
    have hcongr : (fun r : ℝ => r⁻¹ * (dilation s f r * Real.sin (ω * Real.log r))) =ᵐ[volume.restrict (Set.Ioi (0 : ℝ))]
        (fun r : ℝ => r⁻¹ * (f (b * r) * Real.sin (ω * Real.log ((b * r) * Real.exp s)))) := by
      refine (ae_restrict_iff' measurableSet_Ioi).mpr ?_
      filter_upwards with r _
      have hb_inv : b * r * Real.exp s = r := by
        dsimp [b]
        rw [mul_right_comm, ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_mul]
      rw [dilation, hb_inv]
    rw [mellinSin, integral_congr_ae hcongr]
    exact integral_Ioi_mul_haar (fun u => f u * Real.sin (ω * Real.log (u * Real.exp s))) hb
  rw [hsub]
  have hsplit : (fun u : ℝ => u⁻¹ * (f u * Real.sin (ω * Real.log (u * Real.exp s)))) =ᵐ[volume.restrict (Set.Ioi (0 : ℝ))]
      (fun u : ℝ => Real.sin (ω * s) * (u⁻¹ * (f u * Real.cos (ω * Real.log u))) +
        Real.cos (ω * s) * (u⁻¹ * (f u * Real.sin (ω * Real.log u)))) := by
    refine (ae_restrict_iff' measurableSet_Ioi).mpr ?_
    filter_upwards with u hu
    have hu_pos : 0 < u := Set.mem_Ioi.mp hu
    rw [Real.log_mul hu_pos.ne' (Real.exp_ne_zero s), Real.log_exp, mul_add, Real.sin_add]
    ring
  rw [integral_congr_ae hsplit,
    integral_add (hc.const_mul (Real.sin (ω * s))) (hs.const_mul (Real.cos (ω * s))),
    integral_const_mul, integral_const_mul]
  rfl

/-- Real Mellin intertwining law `M_ω[D_s f] = R_{ω s} M_ω[f]`. -/
theorem mellinVec_dilation (ω s : ℝ) (f : ℝ → ℝ)
    (hc : IntegrableOn (fun r : ℝ => r⁻¹ * (f r * Real.cos (ω * Real.log r))) (Set.Ioi (0 : ℝ)))
    (hs : IntegrableOn (fun r : ℝ => r⁻¹ * (f r * Real.sin (ω * Real.log r))) (Set.Ioi (0 : ℝ))) :
    mellinVec ω (dilation s f) = rot2 (ω * s) *ᵥ mellinVec ω f := by
  ext i
  fin_cases i
  · simp [mellinVec, rot2, Matrix.mulVec, dotProduct, Fin.sum_univ_two,
      mellinCos_dilation ω s f hc hs, sub_eq_add_neg]
  · simp [mellinVec, rot2, Matrix.mulVec, dotProduct, Fin.sum_univ_two,
      mellinSin_dilation ω s f hc hs]

/-! ## 2. Loxodromic `2 × 2` exponential -/

/-- Canonical real `2 × 2` complex-structure matrix `J₂² = -I₂`. -/
def J2 : Matrix (Fin 2) (Fin 2) ℝ := !![0, -1; 1, 0]

theorem J2_sq : J2 * J2 = -(1 : Matrix (Fin 2) (Fin 2) ℝ) := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [J2, Matrix.mul_apply, Fin.sum_univ_two]

/-- Explicit noncommutativity witness on the `2 × 2` real matrix carrier. -/
theorem J2_noncomm_witness :
    ∃ A B : Matrix (Fin 2) (Fin 2) ℝ, A * B ≠ B * A := by
  refine ⟨J2, !![1, 0; 0, 0], ?_⟩
  intro h
  have h01 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℝ => M 0 1) h
  simp [J2, Matrix.mul_apply, Fin.sum_univ_two] at h01

private lemma exp_smul_one_mat2 (c : ℝ) :
    NormedSpace.exp (c • (1 : Matrix (Fin 2) (Fin 2) ℝ)) =
      Real.exp c • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
  rw [NormedSpace.exp_eq_tsum_rat]
  have hsum_real :
      HasSum (fun n : ℕ => ((n ! : ℝ)⁻¹) * c ^ n) (Real.exp c) := by
    rw [Real.exp_eq_exp_ℝ]
    simpa [smul_eq_mul] using (NormedSpace.exp_series_hasSum_exp' (𝕂 := ℝ) c)
  have hsum_mat :
      HasSum (fun n : ℕ => (n !⁻¹ : ℚ) • (c • (1 : Matrix (Fin 2) (Fin 2) ℝ)) ^ n)
        (Real.exp c • (1 : Matrix (Fin 2) (Fin 2) ℝ)) := by
    have hfun :
        (fun n : ℕ => (n !⁻¹ : ℚ) • (c • (1 : Matrix (Fin 2) (Fin 2) ℝ)) ^ n) =
          (fun n : ℕ => (((n ! : ℝ)⁻¹) * c ^ n) • (1 : Matrix (Fin 2) (Fin 2) ℝ)) := by
      ext n i j
      simp [smul_pow, one_pow, Rat.smul_def, mul_assoc]
    rw [hfun]
    exact hsum_real.smul_const (1 : Matrix (Fin 2) (Fin 2) ℝ)
  exact hsum_mat.tsum_eq

private lemma J2_pow_two_mul (n : ℕ) :
    J2 ^ (2 * n) = ((-1 : ℝ) ^ n) • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
  rw [pow_mul, sq, J2_sq]
  induction n with
  | zero => simp
  | succ n ih =>
      rw [pow_succ, ih, pow_succ]
      simp [mul_neg, neg_smul]

private lemma J2_pow_two_mul_add_one (n : ℕ) :
    J2 ^ (2 * n + 1) = ((-1 : ℝ) ^ n) • J2 := by
  rw [pow_succ, J2_pow_two_mul]
  simp

private lemma rat_inv_fact_even_term (θ : ℝ) (n : ℕ) :
    ((2 * n)!⁻¹ : ℚ) • (θ ^ (2 * n) * (-1 : ℝ) ^ n) =
      (-1 : ℝ) ^ n * θ ^ (2 * n) / ((2 * n)! : ℝ) := by
  rw [← smul_one_smul ℝ ((2 * n)!⁻¹ : ℚ), Rat.smul_def, mul_one, smul_eq_mul]
  push_cast
  ring

private lemma rat_inv_fact_odd_term (θ : ℝ) (n : ℕ) :
    ((2 * n + 1)!⁻¹ : ℚ) • (θ ^ (2 * n + 1) * (-1 : ℝ) ^ n) =
      (-1 : ℝ) ^ n * θ ^ (2 * n + 1) / ((2 * n + 1)! : ℝ) := by
  rw [← smul_one_smul ℝ ((2 * n + 1)!⁻¹ : ℚ), Rat.smul_def, mul_one, smul_eq_mul]
  push_cast
  ring

private lemma exp_smul_J2 (θ : ℝ) :
    NormedSpace.exp (θ • J2) = Real.cos θ • (1 : Matrix (Fin 2) (Fin 2) ℝ) + Real.sin θ • J2 := by
  rw [NormedSpace.exp_eq_tsum_rat]
  refine HasSum.tsum_eq ?_
  refine HasSum.even_add_odd ?_ ?_
  · have hfun : ∀ n : ℕ,
        ((2 * n)!⁻¹ : ℚ) • (θ • J2) ^ (2 * n) =
          ((-1 : ℝ) ^ n * θ ^ (2 * n) / ((2 * n)! : ℝ)) • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
      intro n
      rw [smul_pow, J2_pow_two_mul, smul_smul, ← smul_assoc, rat_inv_fact_even_term θ n]
    simpa only [hfun] using (Real.hasSum_cos θ).smul_const (1 : Matrix (Fin 2) (Fin 2) ℝ)
  · have hfun : ∀ n : ℕ,
        ((2 * n + 1)!⁻¹ : ℚ) • (θ • J2) ^ (2 * n + 1) =
          ((-1 : ℝ) ^ n * θ ^ (2 * n + 1) / ((2 * n + 1)! : ℝ)) • J2 := by
      intro n
      rw [smul_pow, J2_pow_two_mul_add_one, smul_smul, ← smul_assoc, rat_inv_fact_odd_term θ n]
    simpa only [hfun] using (Real.hasSum_sin θ).smul_const J2

/-- Exact loxodromic `2 × 2` exponential `exp(u(α I + β J)) = e^{αu}(cos(βu) I + sin(βu) J)`. -/
theorem exp_loxodromic2 (u α β : ℝ) :
    NormedSpace.exp (u • (α • (1 : Matrix (Fin 2) (Fin 2) ℝ) + β • J2)) =
      Real.exp (α * u) • (Real.cos (β * u) • (1 : Matrix (Fin 2) (Fin 2) ℝ) + Real.sin (β * u) • J2) := by
  have hsplit : u • (α • (1 : Matrix (Fin 2) (Fin 2) ℝ) + β • J2) =
      (α * u) • (1 : Matrix (Fin 2) (Fin 2) ℝ) + (β * u) • J2 := by
    rw [smul_add, smul_smul, smul_smul, mul_comm u α, mul_comm u β]
  have hcomm : Commute ((α * u) • (1 : Matrix (Fin 2) (Fin 2) ℝ)) ((β * u) • J2) := by
    simpa using ((Commute.one_left J2).smul_left (α * u)).smul_right (β * u)
  rw [hsplit, Matrix.exp_add_of_commute _ _ hcomm, exp_smul_one_mat2, exp_smul_J2]
  simp [smul_add, smul_smul]

/-! ## 3. Discrete scale invariance and dyadic quotient `ℝ_{>0} / 2^ℤ ≃ S¹` -/

/-- Discrete scale invariance `f(λ r) = λ^α f(r)` characterizes log-periodic `P(v)`. -/
theorem discreteScaleInvariant_iff {lam α : ℝ} (hlam : 1 < lam) (f : ℝ → ℝ) :
    (∀ r : ℝ, 0 < r → f (lam * r) = lam ^ α * f r) ↔
      (∀ v : ℝ, (lam ^ (v + 1)) ^ (-α) * f (lam ^ (v + 1)) = (lam ^ v) ^ (-α) * f (lam ^ v)) := by
  have hlam0 : 0 < lam := lt_trans zero_lt_one hlam
  have hlam1 : lam ≠ 1 := ne_of_gt hlam
  constructor
  · intro h v
    have hv_pos : 0 < lam ^ v := Real.rpow_pos_of_pos hlam0 v
    have hadd : lam ^ (v + 1) = lam * lam ^ v := by
      rw [Real.rpow_add hlam0, Real.rpow_one, mul_comm]
    rw [hadd, h (lam ^ v) hv_pos, Real.mul_rpow hlam0.le hv_pos.le,
      Real.rpow_neg hlam0.le]
    have hpow0 : lam ^ α ≠ 0 := (Real.rpow_pos_of_pos hlam0 α).ne'
    calc
      (lam ^ α)⁻¹ * (lam ^ v) ^ (-α) * (lam ^ α * f (lam ^ v))
          = ((lam ^ α)⁻¹ * lam ^ α) * ((lam ^ v) ^ (-α) * f (lam ^ v)) := by ring
      _ = (lam ^ v) ^ (-α) * f (lam ^ v) := by rw [inv_mul_cancel₀ hpow0, one_mul]
  · intro hP r hr
    let v := Real.log r / Real.log lam
    have hlog : Real.log lam ≠ 0 := Real.log_ne_zero_of_pos_of_ne_one hlam0 hlam1
    have hr_eq : lam ^ v = r := by
      dsimp [v]
      rw [Real.rpow_def_of_pos hlam0, mul_div_cancel₀ _ hlog, Real.exp_log hr]
    have hv1 : lam ^ (v + 1) = lam * r := by
      rw [Real.rpow_add hlam0, Real.rpow_one, hr_eq, mul_comm]
    have hstep := hP v
    rw [hv1, hr_eq] at hstep
    have hpow : (lam * r) ^ (-α) = (lam ^ α)⁻¹ * r ^ (-α) := by
      rw [Real.mul_rpow hlam0.le hr.le, Real.rpow_neg hlam0.le]
    rw [hpow] at hstep
    have hrpow : r ^ (-α) ≠ 0 := (Real.rpow_pos_of_pos hr (-α)).ne'
    have hlam_pow : lam ^ α ≠ 0 := (Real.rpow_pos_of_pos hlam0 α).ne'
    have hstep' : (lam ^ α)⁻¹ * f (lam * r) = f r := by
      apply mul_right_cancel₀ hrpow
      calc
        ((lam ^ α)⁻¹ * f (lam * r)) * r ^ (-α)
            = (lam ^ α)⁻¹ * r ^ (-α) * f (lam * r) := by ring
        _ = r ^ (-α) * f r := hstep
        _ = f r * r ^ (-α) := mul_comm _ _
    calc
      f (lam * r) = lam ^ α * ((lam ^ α)⁻¹ * f (lam * r)) := by
        rw [← mul_assoc, mul_inv_cancel₀ hlam_pow, one_mul]
      _ = lam ^ α * f r := by rw [hstep']

/-- Mantissa-exponent decomposition `r = 2^k * m` with `1 ≤ m < 2` for every `r > 0`. -/
theorem dyadic_mantissa_decomp {r : ℝ} (hr : 0 < r) :
    let k : ℤ := ⌊Real.log r / Real.log 2⌋
    let m : ℝ := r * (2 : ℝ) ^ (-k : ℝ)
    r = (2 : ℝ) ^ (k : ℝ) * m ∧ 1 ≤ m ∧ m < 2 := by
  intro k m
  have h2 : (0 : ℝ) < 2 := by norm_num
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hrec : (2 : ℝ) ^ (k : ℝ) * m = r := by
    dsimp [m]
    rw [mul_left_comm, ← Real.rpow_add h2, add_neg_cancel, Real.rpow_zero, mul_one]
  have hk_le : (k : ℝ) ≤ Real.log r / Real.log 2 := Int.floor_le _
  have hlt_k1 : Real.log r / Real.log 2 < (k : ℝ) + 1 := Int.lt_floor_add_one _
  have hk_log : (k : ℝ) * Real.log 2 ≤ Real.log r := (le_div_iff₀ hlog2).mp hk_le
  have hlog_lt : Real.log r < ((k : ℝ) + 1) * Real.log 2 := (div_lt_iff₀ hlog2).mp hlt_k1
  have hm_pos_ge : 1 ≤ m := by
    have h2k_le : (2 : ℝ) ^ (k : ℝ) ≤ r := by
      rw [Real.rpow_def_of_pos h2, ← Real.exp_log hr]
      exact Real.exp_le_exp.mpr (by simpa [mul_comm] using hk_log)
    have h2k_pos : 0 < (2 : ℝ) ^ (k : ℝ) := Real.rpow_pos_of_pos h2 _
    have hm_eq : m = r * ((2 : ℝ) ^ (k : ℝ))⁻¹ := by
      rw [← Real.rpow_neg h2.le]
    rw [hm_eq, ← div_eq_mul_inv, one_le_div h2k_pos]
    exact h2k_le
  have hm_lt : m < 2 := by
    have hr_lt : r < (2 : ℝ) ^ (k : ℝ) * 2 := by
      have h2k1 : (2 : ℝ) ^ ((k : ℝ) + 1) = (2 : ℝ) ^ (k : ℝ) * 2 := by
        rw [Real.rpow_add h2, Real.rpow_one]
      rw [← h2k1, Real.rpow_def_of_pos h2, ← Real.exp_log hr]
      exact Real.exp_lt_exp.mpr (by simpa [mul_comm] using hlog_lt)
    have h2k_pos : 0 < (2 : ℝ) ^ (k : ℝ) := Real.rpow_pos_of_pos h2 _
    have hm_eq : m = r / (2 : ℝ) ^ (k : ℝ) := by
      rw [div_eq_mul_inv, ← Real.rpow_neg h2.le]
    rw [hm_eq, div_lt_iff₀ h2k_pos]
    simpa [mul_comm] using hr_lt
  exact ⟨hrec.symm, hm_pos_ge, hm_lt⟩

/-- Equivalence identifying `r ~ 2^k r` on `ℝ_{>0}` via `log`. -/
def dyadicScaleSetoid : Setoid { r : ℝ // 0 < r } where
  r a b := ∃ k : ℤ, a.1 = (2 : ℝ) ^ (k : ℝ) * b.1
  iseqv :=
    { refl := fun a => ⟨0, by simp⟩
      symm := by
        rintro a b ⟨k, hk⟩
        refine ⟨-k, ?_⟩
        have h2 : (0 : ℝ) < 2 := by norm_num
        calc
          b.1 = (2 : ℝ) ^ (-k : ℝ) * ((2 : ℝ) ^ (k : ℝ) * b.1) := by
            rw [← mul_assoc, ← Real.rpow_add h2, neg_add_cancel, Real.rpow_zero, one_mul]
          _ = (2 : ℝ) ^ (-k : ℝ) * a.1 := by rw [← hk]
          _ = (2 : ℝ) ^ ((-k : ℤ) : ℝ) * a.1 := by simp
      trans := by
        rintro a b c ⟨k₁, hk₁⟩ ⟨k₂, hk₂⟩
        refine ⟨k₁ + k₂, ?_⟩
        have h2 : (0 : ℝ) < 2 := by norm_num
        rw [hk₁, hk₂, ← mul_assoc, ← Real.rpow_add h2]
        simp }

/-- Quotient bijection `ℝ_{>0} / 2^ℤ ≃ AddCircle (Real.log 2)`. -/
def dyadicQuotientEquivAddCircle :
    Quotient dyadicScaleSetoid ≃ AddCircle (Real.log 2) where
  toFun := Quotient.lift (fun r => (Real.log r.1 : AddCircle (Real.log 2))) (by
    rintro a b ⟨k, hk⟩
    have h2 : (0 : ℝ) < 2 := by norm_num
    have hpow_pos : 0 < (2 : ℝ) ^ (k : ℝ) := Real.rpow_pos_of_pos h2 _
    have hlog : Real.log a.1 = Real.log b.1 + (k : ℝ) * Real.log 2 := by
      rw [hk, Real.log_mul hpow_pos.ne' b.2.ne', Real.log_rpow h2, add_comm]
    change (Real.log a.1 : AddCircle (Real.log 2)) = (Real.log b.1 : AddCircle (Real.log 2))
    rw [hlog, QuotientAddGroup.eq]
    have hdiff : -(Real.log b.1 + (k : ℝ) * Real.log 2) + Real.log b.1 =
        (-k : ℤ) • Real.log 2 := by
      simp [zsmul_eq_mul]
    rw [hdiff]
    exact AddSubgroup.zsmul_mem _ (AddSubgroup.mem_zmultiples _) (-k))
  invFun := Quotient.lift
    (fun u => Quotient.mk dyadicScaleSetoid ⟨Real.exp u, Real.exp_pos u⟩) (by
      intro u v huv
      change QuotientAddGroup.leftRel (AddSubgroup.zmultiples (Real.log 2)) u v at huv
      rw [QuotientAddGroup.leftRel_apply] at huv
      rcases AddSubgroup.mem_zmultiples_iff.mp huv with ⟨k, hk⟩
      apply Quotient.sound
      refine ⟨-k, ?_⟩
      have h2 : (0 : ℝ) < 2 := by norm_num
      have huv' : u = ((-k : ℤ) : ℝ) * Real.log 2 + v := by
        rw [zsmul_eq_mul] at hk
        push_cast
        linarith
      have hexp : Real.exp (((-k : ℤ) : ℝ) * Real.log 2) = (2 : ℝ) ^ ((-k : ℤ) : ℝ) := by
        rw [Real.rpow_def_of_pos h2, mul_comm]
      change Real.exp u = (2 : ℝ) ^ ((-k : ℤ) : ℝ) * Real.exp v
      rw [huv', Real.exp_add, hexp])
  left_inv := by
    refine Quotient.ind fun r => ?_
    change Quotient.mk dyadicScaleSetoid ⟨Real.exp (Real.log r.1), Real.exp_pos _⟩ =
      Quotient.mk dyadicScaleSetoid r
    congr 1
    exact Subtype.ext (Real.exp_log r.2)
  right_inv := fun x => Quotient.inductionOn x fun u => by
    change ((Real.log (Real.exp u) : ℝ) : AddCircle (Real.log 2)) = (u : AddCircle (Real.log 2))
    rw [Real.log_exp]

/-! ## 4. Causal-diamond `(0, 1, ∞)` geometric modular flow -/

/-- Causal diamond `D_R = {(t, r) : |t| + r < R, r ≥ 0}` in radial coordinates. -/
def InDiamond (R : ℝ) (p : ℝ × ℝ) : Prop :=
  |p.1| + p.2 < R ∧ 0 ≤ p.2

/-- Fractional-linear coordinate `q(x) = (R + x) / (R - x)` sending `-R ↦ 0`, `0 ↦ 1`, `R⁻ ↦ +∞`. -/
def diamondCoord (R x : ℝ) : ℝ := (R + x) / (R - x)

theorem diamondCoord_neg_R (R : ℝ) : diamondCoord R (-R) = 0 := by
  simp [diamondCoord]

theorem diamondCoord_zero {R : ℝ} (hR : R ≠ 0) : diamondCoord R 0 = 1 := by
  simp [diamondCoord, div_self hR]

theorem diamondCoord_tendsto_top {R : ℝ} (hR : 0 < R) :
    Tendsto (diamondCoord R) (𝓝[<] R) atTop := by
  have hnum : Tendsto (fun x : ℝ => R + x) (𝓝[<] R) (𝓝 (2 * R)) := by
    have hc : Continuous (fun x : ℝ => R + x) := continuous_const.add continuous_id
    simpa [two_mul] using (hc.continuousWithinAt (s := Set.Iio R) (x := R)).tendsto
  have hden : Tendsto (fun x : ℝ => R - x) (𝓝[<] R) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
    · have hc : Continuous (fun x : ℝ => R - x) := continuous_const.sub continuous_id
      simpa using (hc.continuousWithinAt (s := Set.Iio R) (x := R)).tendsto
    · filter_upwards [self_mem_nhdsWithin] with x hx
      exact sub_pos.mpr (Set.mem_Iio.mp hx)
  have hinv : Tendsto (fun x : ℝ => (R - x)⁻¹) (𝓝[<] R) atTop :=
    tendsto_inv_nhdsGT_zero.comp hden
  change Tendsto (fun x : ℝ => (R + x) * (R - x)⁻¹) (𝓝[<] R) atTop
  exact hnum.pos_mul_atTop (by linarith [hR]) hinv

/-- Inverse fractional-linear coordinate `x(q) = R (q - 1) / (q + 1)`. -/
def invDiamondCoord (R q : ℝ) : ℝ := R * (q - 1) / (q + 1)

theorem invDiamondCoord_diamondCoord {R x : ℝ} (hx : |x| < R) :
    invDiamondCoord R (diamondCoord R x) = x := by
  have hRm : R - x ≠ 0 := sub_ne_zero.mpr (abs_lt.mp hx).2.ne'
  have hR : 0 < R := lt_of_le_of_lt (abs_nonneg x) hx
  have hqp1 : diamondCoord R x + 1 ≠ 0 := by
    dsimp [diamondCoord]
    have : (R + x) / (R - x) + 1 = 2 * R / (R - x) := by field_simp [hRm]; ring
    rw [this]
    exact div_ne_zero (by linarith [hR]) hRm
  dsimp [invDiamondCoord, diamondCoord]
  field_simp [hR.ne', hRm, hqp1]
  ring

theorem diamondCoord_invDiamondCoord {R q : ℝ} (hR : 0 < R) (hq : 0 < q) :
    diamondCoord R (invDiamondCoord R q) = q := by
  have hqp1 : q + 1 ≠ 0 := by linarith [hq]
  have hRm : R - invDiamondCoord R q ≠ 0 := by
    dsimp [invDiamondCoord]
    have : R - R * (q - 1) / (q + 1) = 2 * R / (q + 1) := by field_simp [hqp1]; ring
    rw [this]
    exact div_ne_zero (by linarith [hR]) hqp1
  dsimp [diamondCoord, invDiamondCoord]
  field_simp [hqp1, hRm]
  ring

/-- Null fractional-linear coordinates `(q₊, q₋)` on `D_R`. -/
def diamondNullCoords (R : ℝ) (p : ℝ × ℝ) : ℝ × ℝ :=
  (diamondCoord R (p.1 + p.2), diamondCoord R (p.1 - p.2))

/-- Geometric modular flow `q_±(s) = exp(2π s) q_±(0)` mapped back to `(t, r)`. -/
def diamondFlow (R s : ℝ) (p : ℝ × ℝ) : ℝ × ℝ :=
  let q := diamondNullCoords R p
  let xPlus := invDiamondCoord R (Real.exp (2 * Real.pi * s) * q.1)
  let xMinus := invDiamondCoord R (Real.exp (2 * Real.pi * s) * q.2)
  ((xPlus + xMinus) / 2, (xPlus - xMinus) / 2)

private lemma diamond_abs_null {R : ℝ} {p : ℝ × ℝ} (hp : InDiamond R p) :
    |p.1 + p.2| < R ∧ |p.1 - p.2| < R := by
  rcases hp with ⟨htr, hr⟩
  have h1 : p.1 + p.2 < R := by linarith [le_abs_self p.1]
  have h2 : -R < p.1 + p.2 := by linarith [neg_abs_le p.1]
  have h3 : p.1 - p.2 < R := by linarith [le_abs_self p.1]
  have h4 : -R < p.1 - p.2 := by linarith [neg_abs_le p.1]
  exact ⟨abs_lt.mpr ⟨h2, h1⟩, abs_lt.mpr ⟨h4, h3⟩⟩

theorem diamondNullCoords_pos {R : ℝ} {p : ℝ × ℝ} (hp : InDiamond R p) :
    0 < (diamondNullCoords R p).1 ∧ 0 < (diamondNullCoords R p).2 := by
  rcases diamond_abs_null hp with ⟨hp1, hp2⟩
  rcases abs_lt.mp hp1 with ⟨h1a, h1b⟩
  rcases abs_lt.mp hp2 with ⟨h2a, h2b⟩
  exact ⟨div_pos (by linarith) (by linarith), div_pos (by linarith) (by linarith)⟩

theorem diamondCoord_diamondFlow {R : ℝ} (hR : 0 < R) (s : ℝ) {p : ℝ × ℝ}
    (hp : InDiamond R p) :
    diamondNullCoords R (diamondFlow R s p) =
      (Real.exp (2 * Real.pi * s) * (diamondNullCoords R p).1,
        Real.exp (2 * Real.pi * s) * (diamondNullCoords R p).2) := by
  have hq := diamondNullCoords_pos hp
  have he1 : 0 < Real.exp (2 * Real.pi * s) * (diamondNullCoords R p).1 :=
    mul_pos (Real.exp_pos _) hq.1
  have he2 : 0 < Real.exp (2 * Real.pi * s) * (diamondNullCoords R p).2 :=
    mul_pos (Real.exp_pos _) hq.2
  dsimp [diamondNullCoords, diamondFlow]
  have hadd : (invDiamondCoord R (Real.exp (2 * Real.pi * s) * (diamondNullCoords R p).1) +
      invDiamondCoord R (Real.exp (2 * Real.pi * s) * (diamondNullCoords R p).2)) / 2 +
      (invDiamondCoord R (Real.exp (2 * Real.pi * s) * (diamondNullCoords R p).1) -
        invDiamondCoord R (Real.exp (2 * Real.pi * s) * (diamondNullCoords R p).2)) / 2 =
      invDiamondCoord R (Real.exp (2 * Real.pi * s) * (diamondNullCoords R p).1) := by ring
  have hsub : (invDiamondCoord R (Real.exp (2 * Real.pi * s) * (diamondNullCoords R p).1) +
      invDiamondCoord R (Real.exp (2 * Real.pi * s) * (diamondNullCoords R p).2)) / 2 -
      (invDiamondCoord R (Real.exp (2 * Real.pi * s) * (diamondNullCoords R p).1) -
        invDiamondCoord R (Real.exp (2 * Real.pi * s) * (diamondNullCoords R p).2)) / 2 =
      invDiamondCoord R (Real.exp (2 * Real.pi * s) * (diamondNullCoords R p).2) := by ring
  dsimp [diamondNullCoords] at hadd hsub he1 he2
  rw [hadd, hsub, diamondCoord_invDiamondCoord hR he1, diamondCoord_invDiamondCoord hR he2]

theorem log_diamondCoord_diamondFlow {R : ℝ} (hR : 0 < R) (s : ℝ) {p : ℝ × ℝ}
    (hp : InDiamond R p) :
    Real.log (diamondNullCoords R (diamondFlow R s p)).1 =
        Real.log (diamondNullCoords R p).1 + 2 * Real.pi * s ∧
      Real.log (diamondNullCoords R (diamondFlow R s p)).2 =
        Real.log (diamondNullCoords R p).2 + 2 * Real.pi * s := by
  have hq := diamondNullCoords_pos hp
  rw [diamondCoord_diamondFlow hR s hp]
  refine ⟨?_, ?_⟩ <;>
    · rw [Real.log_mul (Real.exp_ne_zero _) (by linarith [hq.1, hq.2]), Real.log_exp, add_comm]

theorem diamondFlow_zero {R : ℝ} {p : ℝ × ℝ} (hp : InDiamond R p) :
    diamondFlow R 0 p = p := by
  rcases diamond_abs_null hp with ⟨hp1, hp2⟩
  dsimp [diamondFlow, diamondNullCoords]
  simp only [mul_zero, Real.exp_zero, one_mul,
    invDiamondCoord_diamondCoord hp1, invDiamondCoord_diamondCoord hp2]
  ext <;> ring

theorem diamondFlow_mem {R : ℝ} (s : ℝ) {p : ℝ × ℝ} (hp : InDiamond R p) :
    InDiamond R (diamondFlow R s p) := by
  have hR : 0 < R := lt_of_le_of_lt (add_nonneg (abs_nonneg p.1) hp.2) hp.1
  have hq := diamondNullCoords_pos hp
  have hq12 : (diamondNullCoords R p).2 ≤ (diamondNullCoords R p).1 := by
    rcases diamond_abs_null hp with ⟨hp1, hp2⟩
    rcases hp with ⟨_, hr⟩
    have hm1 : 0 < R - (p.1 + p.2) := sub_pos.mpr (abs_lt.mp hp1).2
    have hm2 : 0 < R - (p.1 - p.2) := sub_pos.mpr (abs_lt.mp hp2).2
    dsimp [diamondNullCoords, diamondCoord]
    rw [div_le_div_iff₀ hm2 hm1]
    nlinarith
  let q1 := Real.exp (2 * Real.pi * s) * (diamondNullCoords R p).1
  let q2 := Real.exp (2 * Real.pi * s) * (diamondNullCoords R p).2
  have hq1 : 0 < q1 := mul_pos (Real.exp_pos _) hq.1
  have hq2 : 0 < q2 := mul_pos (Real.exp_pos _) hq.2
  have hle : q2 ≤ q1 := mul_le_mul_of_nonneg_left hq12 (Real.exp_pos _).le
  have hx1_lt : |invDiamondCoord R q1| < R := by
    rw [abs_lt]
    have hd : 0 < q1 + 1 := by linarith
    dsimp [invDiamondCoord]
    constructor <;> [rw [lt_div_iff₀ hd]; rw [div_lt_iff₀ hd]] <;> nlinarith
  have hx2_lt : |invDiamondCoord R q2| < R := by
    rw [abs_lt]
    have hd : 0 < q2 + 1 := by linarith
    dsimp [invDiamondCoord]
    constructor <;> [rw [lt_div_iff₀ hd]; rw [div_lt_iff₀ hd]] <;> nlinarith
  have hx_le : invDiamondCoord R q2 ≤ invDiamondCoord R q1 := by
    dsimp [invDiamondCoord]
    have hd1 : 0 < q1 + 1 := by linarith
    have hd2 : 0 < q2 + 1 := by linarith
    rw [div_le_div_iff₀ hd2 hd1]
    nlinarith
  have hr_nonneg : 0 ≤ (diamondFlow R s p).2 := by
    change 0 ≤ (invDiamondCoord R q1 - invDiamondCoord R q2) / 2
    linarith
  have htr_lt : |(diamondFlow R s p).1| + (diamondFlow R s p).2 < R := by
    change |(invDiamondCoord R q1 + invDiamondCoord R q2) / 2| +
      (invDiamondCoord R q1 - invDiamondCoord R q2) / 2 < R
    rcases abs_lt.mp hx1_lt with ⟨hx1a, hx1b⟩
    rcases abs_lt.mp hx2_lt with ⟨hx2a, hx2b⟩
    rcases le_or_gt 0 ((invDiamondCoord R q1 + invDiamondCoord R q2) / 2) with hpos | hneg
    · rw [abs_of_nonneg hpos]
      linarith
    · rw [abs_of_neg hneg]
      linarith
  exact ⟨htr_lt, hr_nonneg⟩

theorem diamondFlow_add {R : ℝ} (hR : 0 < R) (s₁ s₂ : ℝ) {p : ℝ × ℝ} (hp : InDiamond R p) :
    diamondFlow R (s₁ + s₂) p = diamondFlow R s₁ (diamondFlow R s₂ p) := by
  have hp2 : InDiamond R (diamondFlow R s₂ p) := diamondFlow_mem s₂ hp
  have h1 := diamondCoord_diamondFlow hR (s₁ + s₂) hp
  have h2 := diamondCoord_diamondFlow hR s₁ hp2
  rw [diamondCoord_diamondFlow hR s₂ hp] at h2
  have hmul : ∀ a : ℝ, Real.exp (2 * Real.pi * (s₁ + s₂)) * a =
      Real.exp (2 * Real.pi * s₁) * (Real.exp (2 * Real.pi * s₂) * a) := by
    intro a
    rw [mul_add, Real.exp_add, mul_assoc]
  rw [hmul, hmul] at h1
  have heq : diamondNullCoords R (diamondFlow R (s₁ + s₂) p) =
      diamondNullCoords R (diamondFlow R s₁ (diamondFlow R s₂ p)) := h1.trans h2.symm
  rcases diamond_abs_null (diamondFlow_mem (s₁ + s₂) hp) with ⟨ha1, ha2⟩
  rcases diamond_abs_null (diamondFlow_mem s₁ hp2) with ⟨hb1, hb2⟩
  have hx1 := congrArg (invDiamondCoord R) (congrArg Prod.fst heq)
  have hx2 := congrArg (invDiamondCoord R) (congrArg Prod.snd heq)
  dsimp [diamondNullCoords] at hx1 hx2
  rw [invDiamondCoord_diamondCoord ha1, invDiamondCoord_diamondCoord hb1] at hx1
  rw [invDiamondCoord_diamondCoord ha2, invDiamondCoord_diamondCoord hb2] at hx2
  ext <;> linarith

private lemma hasDerivAt_invDiamondCoord_exp {R q₀ : ℝ} (hR : 0 < R) (hq : 0 < q₀) (s : ℝ) :
    let q := Real.exp (2 * Real.pi * s) * q₀
    let x := invDiamondCoord R q
    HasDerivAt (fun u => invDiamondCoord R (Real.exp (2 * Real.pi * u) * q₀))
      ((Real.pi / R) * (R ^ 2 - x ^ 2)) s := by
  intro q x
  have hq_pos : 0 < q := mul_pos (Real.exp_pos _) hq
  have hqp1 : q + 1 ≠ 0 := by linarith
  have hq_deriv : HasDerivAt (fun u => Real.exp (2 * Real.pi * u) * q₀) (2 * Real.pi * q) s := by
    have h1 := ((hasDerivAt_id s).const_mul (2 * Real.pi)).exp.mul_const q₀
    refine h1.congr_deriv ?_
    dsimp [q]
    ring
  have hx_deriv : HasDerivAt (fun u => R * (u - 1) / (u + 1))
      (2 * R / (q + 1) ^ 2) q := by
    have hnum : HasDerivAt (fun u : ℝ => R * (u - 1)) R q := by
      simpa using (((hasDerivAt_id q).sub_const 1).const_mul R)
    have hden : HasDerivAt (fun u : ℝ => u + 1) 1 q := by
      simpa using ((hasDerivAt_id q).add_const 1)
    have hdiv := hnum.div hden hqp1
    refine hdiv.congr_deriv ?_
    field_simp [hqp1]
    ring
  have hcomp := hx_deriv.comp s hq_deriv
  refine hcomp.congr_deriv ?_
  dsimp [x, invDiamondCoord]
  have hR0 : R ≠ 0 := hR.ne'
  field_simp [hqp1, hR0]
  ring

/-- Exact causal-diamond time ODE `dt/ds = (π/R)(R² - t² - r²)`. -/
theorem hasDerivAt_diamondFlow_t {R : ℝ} (hR : 0 < R) (s : ℝ) {p : ℝ × ℝ} (hp : InDiamond R p) :
    HasDerivAt (fun u => (diamondFlow R u p).1)
      ((Real.pi / R) * (R ^ 2 - (diamondFlow R s p).1 ^ 2 - (diamondFlow R s p).2 ^ 2)) s := by
  have hq := diamondNullCoords_pos hp
  have hp_plus := hasDerivAt_invDiamondCoord_exp hR hq.1 s
  have hp_minus := hasDerivAt_invDiamondCoord_exp hR hq.2 s
  have hsum := (hp_plus.add hp_minus).div_const 2
  refine hsum.congr_deriv ?_
  dsimp [diamondFlow]
  ring

/-- Exact causal-diamond radius ODE `dr/ds = -(2π/R) t r`. -/
theorem hasDerivAt_diamondFlow_r {R : ℝ} (hR : 0 < R) (s : ℝ) {p : ℝ × ℝ} (hp : InDiamond R p) :
    HasDerivAt (fun u => (diamondFlow R u p).2)
      (-(2 * Real.pi / R) * (diamondFlow R s p).1 * (diamondFlow R s p).2) s := by
  have hq := diamondNullCoords_pos hp
  have hp_plus := hasDerivAt_invDiamondCoord_exp hR hq.1 s
  have hp_minus := hasDerivAt_invDiamondCoord_exp hR hq.2 s
  have hsub := (hp_plus.sub hp_minus).div_const 2
  refine hsub.congr_deriv ?_
  dsimp [diamondFlow]
  ring

/-- Expansion for `t(s) < 0`, stationary peak at `t(s) = 0`, and contraction for `t(s) > 0`. -/
theorem diamondFlow_expand_peak_contract {R : ℝ} (hR : 0 < R) (s : ℝ) {p : ℝ × ℝ}
    (hp : InDiamond R p) (hr_pos : 0 < (diamondFlow R s p).2) :
    ((diamondFlow R s p).1 < 0 → 0 < deriv (fun u => (diamondFlow R u p).2) s) ∧
    ((diamondFlow R s p).1 = 0 → deriv (fun u => (diamondFlow R u p).2) s = 0) ∧
    (0 < (diamondFlow R s p).1 → deriv (fun u => (diamondFlow R u p).2) s < 0) := by
  have hdr : deriv (fun u => (diamondFlow R u p).2) s =
      -(2 * Real.pi / R) * (diamondFlow R s p).1 * (diamondFlow R s p).2 :=
    (hasDerivAt_diamondFlow_r hR s hp).deriv
  have hc : 0 < 2 * Real.pi / R := div_pos (mul_pos (by norm_num) Real.pi_pos) hR
  rw [hdr]
  refine ⟨fun ht => ?_, fun ht => ?_, fun ht => ?_⟩
  · have h1 : 0 < -(2 * Real.pi / R) * (diamondFlow R s p).1 := by nlinarith [hc, ht]
    exact mul_pos h1 hr_pos
  · simp [ht]
  · have h1 : -(2 * Real.pi / R) * (diamondFlow R s p).1 < 0 := by nlinarith [hc, ht]
    exact mul_neg_of_neg_of_pos h1 hr_pos

end InfoGeometry.Analysis.RealMellinLoxodromicIntertwining
