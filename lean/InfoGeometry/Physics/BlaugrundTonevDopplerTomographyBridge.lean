/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/

import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic

/-!
# Blaugrund–Petkov–Tonev Time-Resolved Doppler Tomography & Sinkhorn–Bregman Radon Bridge

Formalizes in native Mathlib v4.36.0:
1. **Blaugrund Stopping-Time Cocycle & LSS Closed Form:**
   Under the Blaugrund straight-line CSDA slowing-down approximation `r(v) = M / (Sₑ(v) + Sₙ(v))`,
   the elapsed time between recoil velocities `v₁` and `v₂` satisfies exact additivity
   `Δt(v₁, v₂) + Δt(v₂, v₃) = Δt(v₁, v₃)`, strict positivity for `v₂ < v₁`, the closed-form
   Lindhard–Scharff–Schiøtt (LSS, `S(v) = k * v`) logarithmic law
   `∫ v in v₂..v₁, M / (k * v) = (M / k) * Real.log (v₁ / v₂)`, and the closed-form DSAM
   attenuation factor `τ_s / (τ + τ_s)` with strict monotonicity in `τ`.
2. **Stopped-Cascade Sinkhorn Ratio Invariance & Relativistic Doppler Boost (Trap 1):**
   Global scale invariance of Sinkhorn efficiency correction `(S₁ / (α * ε₁)) / (S₂ / (α * ε₂))`
   and strict forward-backward relativistic solid-angle enhancement `((1 + β c) / (1 - β c))² > 1`.
3. **Bregman / Richardson–Lucy Multiplicative Tomography Kernel (Trap 2):**
   Exact non-negativity and total-mass conservation `∑ j, s j * rlStep A y f j = ∑ i, y i`
   for limited-angle 3D / 2D coincidence Radon inversion across AGATA beam-pipe cones.
-/

namespace InfoGeometry.Physics.BlaugrundTonevDopplerTomographyBridge

open MeasureTheory intervalIntegral Finset

noncomputable section

/-! ### 1. Blaugrund Stopping-Time Cocycle & LSS Analytical Slowing-Down -/

/-- Blaugrund CSDA elapsed time between emission velocities `v₁` and `v₂` (`v₂ < v₁`)
given inverse deceleration rate `r(v) = M / (Sₑ(v) + Sₙ(v))`. -/
def blaugrundDeltaT (r : ℝ → ℝ) (v₁ v₂ : ℝ) : ℝ :=
  ∫ v in v₂..v₁, r v

theorem blaugrundDeltaT_self (r : ℝ → ℝ) (v : ℝ) :
    blaugrundDeltaT r v v = 0 :=
  intervalIntegral.integral_same

theorem blaugrundDeltaT_anti (r : ℝ → ℝ) (v₁ v₂ : ℝ) :
    blaugrundDeltaT r v₁ v₂ = -blaugrundDeltaT r v₂ v₁ :=
  intervalIntegral.integral_symm v₁ v₂

theorem blaugrundDeltaT_add {r : ℝ → ℝ} {v₁ v₂ v₃ : ℝ}
    (h₂₁ : IntervalIntegrable r volume v₂ v₁)
    (h₃₂ : IntervalIntegrable r volume v₃ v₂) :
    blaugrundDeltaT r v₁ v₂ + blaugrundDeltaT r v₂ v₃ = blaugrundDeltaT r v₁ v₃ := by
  unfold blaugrundDeltaT
  rw [add_comm]
  exact intervalIntegral.integral_add_adjacent_intervals h₃₂ h₂₁

theorem blaugrundDeltaT_pos {r : ℝ → ℝ} {v₁ v₂ : ℝ}
    (hv : v₂ < v₁)
    (hr_cont : ContinuousOn r (Set.Icc v₂ v₁))
    (hr_pos : ∀ v ∈ Set.Icc v₂ v₁, 0 < r v) :
    0 < blaugrundDeltaT r v₁ v₂ := by
  unfold blaugrundDeltaT
  rw [intervalIntegral.integral_of_le hv.le]
  have h_nonneg : (0 : ℝ → ℝ) ≤ᵐ[volume.restrict (Set.Ioc v₂ v₁)] r := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with v hv_mem
    exact (hr_pos v ⟨hv_mem.1.le, hv_mem.2⟩).le
  have h_int : IntegrableOn r (Set.Ioc v₂ v₁) volume :=
    hr_cont.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self
  have h_sub : Set.Ioc v₂ v₁ ⊆ Function.support r ∩ Set.Ioc v₂ v₁ := fun v hv_mem =>
    ⟨ne_of_gt (hr_pos v ⟨hv_mem.1.le, hv_mem.2⟩), hv_mem⟩
  have h_meas : 0 < volume (Set.Ioc v₂ v₁) := by
    rw [Real.volume_Ioc]
    exact ENNReal.ofReal_pos.mpr (sub_pos.mpr hv)
  exact (setIntegral_pos_iff_support_of_nonneg_ae h_nonneg h_int).mpr
    (lt_of_lt_of_le h_meas (measure_mono h_sub))

/-- Closed-form Blaugrund slowing-down integral for Lindhard–Scharff–Schiøtt (LSS) stopping
`S(v) = k * v` (`k > 0`) and recoil mass `M > 0`: `Δt(v₁, v₂) = (M / k) * log(v₁ / v₂)`. -/
theorem blaugrundDeltaT_lss_eq_log {M k v₁ v₂ : ℝ}
    (hv₂ : 0 < v₂) (hv₁₂ : v₂ ≤ v₁) :
    blaugrundDeltaT (fun v => M / (k * v)) v₁ v₂ = (M / k) * Real.log (v₁ / v₂) := by
  unfold blaugrundDeltaT
  have h_eq : (fun v : ℝ => M / (k * v)) = fun v : ℝ => (M / k) * v⁻¹ := by
    ext v
    ring
  rw [h_eq, intervalIntegral.integral_const_mul]
  have h_not_zero : (0 : ℝ) ∉ Set.uIcc v₂ v₁ := by
    rw [Set.uIcc_of_le hv₁₂]
    rintro ⟨h0, _⟩
    exact hv₂.not_ge h0
  rw [integral_inv h_not_zero, Real.log_div (lt_of_lt_of_le hv₂ hv₁₂).ne' hv₂.ne']

/-- Exponential DSAM attenuation identity under LSS stopping `v(t) = v₀ exp(-t / τₛ)`:
`(1 / τ) * (1 / (1 / τ + 1 / τₛ)) = τₛ / (τ + τₛ)`. -/
theorem blaugrund_dsam_lss_attenuation {τ τₛ : ℝ} (hτ : 0 < τ) (hτₛ : 0 < τₛ) :
    (1 / τ) * (1 / (1 / τ + 1 / τₛ)) = τₛ / (τ + τₛ) := by
  field_simp [hτ.ne', hτₛ.ne', (add_pos hτ hτₛ).ne']
  ring

theorem blaugrund_dsam_lss_strictAnti {τ₁ τ₂ τₛ : ℝ}
    (hτ₁ : 0 < τ₁) (hτ₁₂ : τ₁ < τ₂) (hτₛ : 0 < τₛ) :
    τₛ / (τ₂ + τₛ) < τₛ / (τ₁ + τₛ) :=
  div_lt_div_of_pos_left hτₛ (add_pos hτ₁ hτₛ) (by linarith [hτ₁₂])

/-! ### 2. Stopped-Cascade Sinkhorn Ratio Invariance & Relativistic Boost (Trap 1) -/

/-- Any global scalar normalization `α ≠ 0` of the Sinkhorn calibration vector `ε`
cancels identically in forward/backward efficiency-corrected yield ratios. -/
theorem sinkhorn_ratio_scale_invariant {S₁ S₂ ε₁ ε₂ α : ℝ}
    (hε₁ : ε₁ ≠ 0) (hε₂ : ε₂ ≠ 0) (hα : α ≠ 0) :
    (S₁ / (α * ε₁)) / (S₂ / (α * ε₂)) = (S₁ / ε₁) / (S₂ / ε₂) := by
  field_simp [hε₁, hε₂, hα]

/-- Forward vs. backward relativistic solid-angle boost `(dΩ_lab / dΩ_cm)₊ / (dΩ_lab / dΩ_cm)₋`
is strictly greater than `1` for any non-zero velocity `0 < β < 1` and detector direction `0 < cθ ≤ 1`. -/
theorem relativistic_doppler_boost_gt_one {β cθ : ℝ}
    (hβ0 : 0 < β) (hβ1 : β < 1) (hc0 : 0 < cθ) (hc1 : cθ ≤ 1) :
    1 < ((1 + β * cθ) / (1 - β * cθ)) ^ 2 := by
  have hbc_pos : 0 < β * cθ := mul_pos hβ0 hc0
  have hbc_le : β * cθ ≤ β := by
    simpa [mul_one] using mul_le_mul_of_nonneg_left hc1 hβ0.le
  have hbc_lt : β * cθ < 1 := lt_of_le_of_lt hbc_le hβ1
  have h_den : 0 < 1 - β * cθ := sub_pos.mpr hbc_lt
  have h_gt1 : 1 < (1 + β * cθ) / (1 - β * cθ) := by
    rw [one_lt_div h_den]
    linarith [hbc_pos]
  nlinarith [h_gt1]

/-! ### 3. Bregman / Richardson–Lucy Multiplicative Step: Non-Negativity & Mass Conservation -/

/-- One multiplicative Richardson–Lucy (Bregman/KL) update on forward Radon matrix `A`. -/
def rlStep {m g : ℕ} (A : Fin m → Fin g → ℝ) (y : Fin m → ℝ) (f : Fin g → ℝ)
    (j : Fin g) : ℝ :=
  let sens := ∑ i : Fin m, A i j
  f j * (∑ i : Fin m, A i j * (y i / (∑ k : Fin g, A i k * f k))) / sens

theorem rlStep_nonneg {m g : ℕ} (A : Fin m → Fin g → ℝ) (y : Fin m → ℝ) (f : Fin g → ℝ)
    (hA : ∀ i j, 0 ≤ A i j) (hy : ∀ i, 0 ≤ y i) (hf : ∀ j, 0 ≤ f j) (j : Fin g) :
    0 ≤ rlStep A y f j := by
  unfold rlStep
  apply div_nonneg
  · apply mul_nonneg (hf j)
    apply Finset.sum_nonneg
    intro i _
    apply mul_nonneg (hA i j)
    apply div_nonneg (hy i)
    exact Finset.sum_nonneg fun k _ => mul_nonneg (hA i k) (hf k)
  · exact Finset.sum_nonneg fun i _ => hA i j

/-- Exact total-mass conservation of the Bregman / Richardson–Lucy step across limited-angle
AGATA cones: `∑ j, s(j) * rlStep(f)(j) = ∑ i, y(i)`. -/
theorem rlStep_mass_conservation {m g : ℕ} (A : Fin m → Fin g → ℝ)
    (y : Fin m → ℝ) (f : Fin g → ℝ)
    (hs : ∀ j : Fin g, (∑ i : Fin m, A i j) ≠ 0)
    (hp : ∀ i : Fin m, (∑ k : Fin g, A i k * f k) ≠ 0) :
    ∑ j : Fin g, (∑ i : Fin m, A i j) * rlStep A y f j = ∑ i : Fin m, y i := by
  have hterm : ∀ j : Fin g,
      (∑ i : Fin m, A i j) * rlStep A y f j =
      f j * (∑ i : Fin m, A i j * (y i / (∑ k : Fin g, A i k * f k))) := by
    intro j
    unfold rlStep
    exact mul_div_cancel₀ _ (hs j)
  simp_rw [hterm, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  have h_rearr :
      (∑ j : Fin g, f j * (A i j * (y i / (∑ k : Fin g, A i k * f k)))) =
      (∑ j : Fin g, A i j * f j) * (y i / (∑ k : Fin g, A i k * f k)) := by
    rw [Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro j _
    ring
  rw [h_rearr]
  field_simp [hp i]

/-- If `A` has nonnegative entries and every column has positive sensitivity `∑ i, A i j > 0`,
and `y`, `f`, `A f` are strictly positive, then `rlStep A y f j > 0`. -/
theorem rlStep_pos {m g : ℕ} (A : Fin m → Fin g → ℝ) (y : Fin m → ℝ) (f : Fin g → ℝ)
    (hA : ∀ i j, 0 ≤ A i j)
    (hs : ∀ j : Fin g, 0 < ∑ i : Fin m, A i j)
    (hy : ∀ i : Fin m, 0 < y i)
    (hf : ∀ j : Fin g, 0 < f j)
    (hp : ∀ i : Fin m, 0 < ∑ k : Fin g, A i k * f k)
    (j : Fin g) :
    0 < rlStep A y f j := by
  unfold rlStep
  apply div_pos _ (hs j)
  apply mul_pos (hf j)
  obtain ⟨i₀, _, hi₀⟩ := Finset.exists_ne_zero_of_sum_ne_zero (hs j).ne'
  have hAi₀ : 0 < A i₀ j := lt_of_le_of_ne (hA i₀ j) (Ne.symm hi₀)
  have h_term : 0 < A i₀ j * (y i₀ / ∑ k : Fin g, A i₀ k * f k) :=
    mul_pos hAi₀ (div_pos (hy i₀) (hp i₀))
  refine lt_of_lt_of_le h_term ?_
  exact Finset.single_le_sum
    (fun i _ => mul_nonneg (hA i j) (div_pos (hy i) (hp i)).le) (Finset.mem_univ i₀)

/-- Forward-projected prediction `∑ j, A i j * rlStep A y f j` stays strictly positive. -/
theorem rlStep_pred_pos {m g : ℕ} (A : Fin m → Fin g → ℝ) (y : Fin m → ℝ) (f : Fin g → ℝ)
    (hA : ∀ i j, 0 ≤ A i j)
    (hs : ∀ j : Fin g, 0 < ∑ i : Fin m, A i j)
    (hy : ∀ i : Fin m, 0 < y i)
    (hf : ∀ j : Fin g, 0 < f j)
    (hp : ∀ i : Fin m, 0 < ∑ k : Fin g, A i k * f k)
    (i : Fin m) :
    0 < ∑ j : Fin g, A i j * rlStep A y f j := by
  obtain ⟨j₀, _, hj₀⟩ := Finset.exists_ne_zero_of_sum_ne_zero (hp i).ne'
  have h_pos_prod : 0 < A i j₀ * f j₀ := lt_of_le_of_ne
    (mul_nonneg (hA i j₀) (hf j₀).le) (Ne.symm hj₀)
  have hA_pos : 0 < A i j₀ := by
    by_contra hle
    have h0 : A i j₀ = 0 := le_antisymm (not_lt.mp hle) (hA i j₀)
    simp [h0] at h_pos_prod
  have hq_pos : 0 < rlStep A y f j₀ := rlStep_pos A y f hA hs hy hf hp j₀
  refine lt_of_lt_of_le (mul_pos hA_pos hq_pos) ?_
  exact Finset.single_le_sum
    (fun j _ => mul_nonneg (hA i j) (rlStep_pos A y f hA hs hy hf hp j).le) (Finset.mem_univ j₀)

/-- Poisson KL (Bregman I-divergence) between data `y` and model prediction `p`. -/
def poissonKL {m : ℕ} (y p : Fin m → ℝ) : ℝ :=
  ∑ i : Fin m, (y i * Real.log (y i / p i) - y i + p i)

/-- **Lucy–Shepp–Vardi Monotone KL-Descent Theorem:**
One multiplicative Richardson–Lucy step never increases the Poisson KL divergence `D_KL(y ‖ A f)`,
even without assuming initial total mass `∑ A f = ∑ y`. -/
theorem rlStep_kl_descent {m g : ℕ} (A : Fin m → Fin g → ℝ) (y : Fin m → ℝ) (f : Fin g → ℝ)
    (hA : ∀ i j, 0 ≤ A i j)
    (hs : ∀ j : Fin g, 0 < ∑ i : Fin m, A i j)
    (hy : ∀ i : Fin m, 0 < y i)
    (hf : ∀ j : Fin g, 0 < f j)
    (hp : ∀ i : Fin m, 0 < ∑ k : Fin g, A i k * f k) :
    poissonKL y (fun i => ∑ j : Fin g, A i j * rlStep A y f j) ≤
      poissonKL y (fun i => ∑ j : Fin g, A i j * f j) := by
  let q : Fin g → ℝ := rlStep A y f
  let p : Fin m → ℝ := fun i => ∑ j : Fin g, A i j * f j
  let p' : Fin m → ℝ := fun i => ∑ j : Fin g, A i j * q j
  have hq : ∀ j, 0 < q j := fun j => rlStep_pos A y f hA hs hy hf hp j
  have hp' : ∀ i, 0 < p' i := fun i => rlStep_pred_pos A y f hA hs hy hf hp i
  -- Step 1: Jensen for `log` on row `i` with weights `w i j = A i j * f j / p i`
  have hjensen : ∀ i : Fin m,
      ∑ j : Fin g, (A i j * f j / p i) * Real.log (q j / f j) ≤ Real.log (p' i / p i) := by
    intro i
    have h_sum_w : ∑ j : Fin g, A i j * f j / p i = 1 := by
      rw [← Finset.sum_div, div_self (hp i).ne']
    have h_pt : ∀ j : Fin g,
        (A i j * f j / p i) * (Real.log (q j / f j) - Real.log (p' i / p i)) ≤
        (A i j * f j / p i) * ((q j / f j) / (p' i / p i) - 1) := by
      intro j
      have hw : 0 ≤ A i j * f j / p i := div_nonneg (mul_nonneg (hA i j) (hf j).le) (hp i).le
      refine mul_le_mul_of_nonneg_left ?_ hw
      have hratio : 0 < (q j / f j) / (p' i / p i) :=
        div_pos (div_pos (hq j) (hf j)) (div_pos (hp' i) (hp i))
      have hlog := Real.log_le_sub_one_of_pos hratio
      rw [Real.log_div (div_pos (hq j) (hf j)).ne' (div_pos (hp' i) (hp i)).ne'] at hlog
      exact hlog
    have hsum := Finset.sum_le_sum fun j (_ : j ∈ Finset.univ) => h_pt j
    have h_lhs :
        (∑ j : Fin g, (A i j * f j / p i) * (Real.log (q j / f j) - Real.log (p' i / p i))) =
        (∑ j : Fin g, (A i j * f j / p i) * Real.log (q j / f j)) - Real.log (p' i / p i) := by
      simp_rw [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, h_sum_w, one_mul]
    have h_rhs :
        (∑ j : Fin g, (A i j * f j / p i) * ((q j / f j) / (p' i / p i) - 1)) = 0 := by
      have h_simp : ∀ j : Fin g,
          (A i j * f j / p i) * ((q j / f j) / (p' i / p i) - 1) =
          (A i j * q j) / p' i - (A i j * f j) / p i := by
        intro j
        have hfj : f j ≠ 0 := (hf j).ne'
        have hpi : p i ≠ 0 := (hp i).ne'
        have hpi' : p' i ≠ 0 := (hp' i).ne'
        field_simp [hfj, hpi, hpi']
      simp_rw [h_simp, Finset.sum_sub_distrib, ← Finset.sum_div]
      rw [div_self (hp' i).ne', div_self (hp i).ne', sub_self]
    linarith [hsum, h_lhs, h_rhs]
  -- Step 2: Weight by `y i > 0` and swap finite sums `(i, j) ↔ (j, i)`
  have h_weighted :
      ∑ j : Fin g, (∑ i : Fin m, A i j) * q j * Real.log (q j / f j) ≤
      ∑ i : Fin m, y i * Real.log (p' i / p i) := by
    have h_i : ∑ i : Fin m, y i * (∑ j : Fin g, (A i j * f j / p i) * Real.log (q j / f j)) ≤
        ∑ i : Fin m, y i * Real.log (p' i / p i) :=
      Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hjensen i) (hy i).le
    have h_swap :
        (∑ i : Fin m, y i * (∑ j : Fin g, (A i j * f j / p i) * Real.log (q j / f j))) =
        ∑ j : Fin g, (∑ i : Fin m, A i j) * q j * Real.log (q j / f j) := by
      simp_rw [Finset.mul_sum]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro j _
      have h_col : (∑ i : Fin m, y i * ((A i j * f j / p i) * Real.log (q j / f j))) =
          (f j * (∑ i : Fin m, A i j * (y i / p i))) * Real.log (q j / f j) := by
        rw [Finset.mul_sum, Finset.sum_mul]
        apply Finset.sum_congr rfl
        intro i _
        ring
      have h_sq : (∑ i : Fin m, A i j) * q j = f j * (∑ i : Fin m, A i j * (y i / p i)) := by
        dsimp [q, rlStep, p]
        exact mul_div_cancel₀ _ (hs j).ne'
      rw [h_col, h_sq]
    linarith [h_i, h_swap]
  -- Step 3: Non-negativity of `∑ j, s j * q j * (log(q j / f j) + f j / q j - 1)`
  have h_pos_kl :
      0 ≤ ∑ j : Fin g, (∑ i : Fin m, A i j) * q j * (Real.log (q j / f j) + f j / q j - 1) := by
    apply Finset.sum_nonneg
    intro j _
    refine mul_nonneg (mul_pos (hs j) (hq j)).le ?_
    have h_inv : 0 < f j / q j := div_pos (hf j) (hq j)
    have hlog := Real.log_le_sub_one_of_pos h_inv
    have hneg : Real.log (f j / q j) = -Real.log (q j / f j) := by
      rw [Real.log_div (hf j).ne' (hq j).ne', Real.log_div (hq j).ne' (hf j).ne']
      ring
    linarith [hlog, hneg]
  -- Step 4: Expand `∑ j, s j * q j * (f j / q j - 1) = ∑ i, (p i - p' i)` and combine
  have h_mass :
      (∑ j : Fin g, (∑ i : Fin m, A i j) * q j * (f j / q j - 1)) =
      ∑ i : Fin m, (p i - p' i) := by
    have h_j : ∀ j : Fin g,
        (∑ i : Fin m, A i j) * q j * (f j / q j - 1) =
        (∑ i : Fin m, A i j) * f j - (∑ i : Fin m, A i j) * q j := by
      intro j
      have hqj := (hq j).ne'
      field_simp [hqj]
    simp_rw [h_j, Finset.sum_sub_distrib, Finset.sum_mul]
    rw [Finset.sum_comm]
    nth_rewrite 2 [Finset.sum_comm]
    rw [← Finset.sum_sub_distrib]
  have h_diff_split :
      (∑ j : Fin g, (∑ i : Fin m, A i j) * q j * (Real.log (q j / f j) + f j / q j - 1)) =
      (∑ j : Fin g, (∑ i : Fin m, A i j) * q j * Real.log (q j / f j)) +
      (∑ j : Fin g, (∑ i : Fin m, A i j) * q j * (f j / q j - 1)) := by
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro j _
    ring
  have h_kl_diff :
      poissonKL y p - poissonKL y p' =
      (∑ i : Fin m, y i * Real.log (p' i / p i)) + ∑ i : Fin m, (p i - p' i) := by
    unfold poissonKL
    rw [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    have hlog_eq : Real.log (y i / p i) - Real.log (y i / p' i) = Real.log (p' i / p i) := by
      rw [Real.log_div (hy i).ne' (hp i).ne', Real.log_div (hy i).ne' (hp' i).ne',
          Real.log_div (hp' i).ne' (hp i).ne']
      ring
    calc (y i * Real.log (y i / p i) - y i + p i) - (y i * Real.log (y i / p' i) - y i + p' i)
        = y i * (Real.log (y i / p i) - Real.log (y i / p' i)) + (p i - p' i) := by ring
      _ = y i * Real.log (p' i / p i) + (p i - p' i) := by rw [hlog_eq]
  linarith [h_pos_kl, h_diff_split, h_mass, h_weighted, h_kl_diff]

end

end InfoGeometry.Physics.BlaugrundTonevDopplerTomographyBridge
