/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import InfoGeometry.ModularForms.OperatorSiegelModularForms
import InfoGeometry.Algebraic.PeirceCornerCurvatureCocycle
import InfoGeometry.Modular.ProjectionModularLogitHessian
import InfoGeometry.OperatorAlgebra.NoncommutativePowerDerivative
import InfoGeometry.OperatorAlgebra.NoncommutativeDuhamelDerivative
import InfoGeometry.Topology.NoncommBanachExpComponent
import InfoGeometry.NoncommTopology.NoncommBanachSpectrumResolvent
import Mathlib.Analysis.Normed.Algebra.Logarithm
import Mathlib.Analysis.Normed.Ring.InfiniteSum
import Mathlib.Analysis.Normed.Ring.Units
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.CompCLM
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Tactic.NoncommRing

/-!
# Noncommutative Banach-Algebra Operator Logarithm Fréchet Derivative and Trace Hessian

This module develops the noncommutative Fréchet differential calculus of inversion and of the
Banach-algebra logarithm `NormedSpace.log` over an arbitrary noncommutative real Banach algebra
`[NormedRing A] [NormedAlgebra ℝ A] [CompleteSpace A] [NormOneClass A]`, with zero commutativity,
finite-dimensionality, or diagonalization assumptions:

1. **First and Second Fréchet Derivatives of `Ring.inverse`**:
   - `hasFDerivAt_ringInverse_unit`: `HasFDerivAt Ring.inverse (-ContinuousLinearMap.mulLeftRight ℝ A ↑u⁻¹ ↑u⁻¹) (u : A)`.
   - `invSecondFDeriv`: the bilinear second Fréchet derivative sending `(h₁, h₂)` to
     `↑u⁻¹ * h₂ * ↑u⁻¹ * h₁ * ↑u⁻¹ + ↑u⁻¹ * h₁ * ↑u⁻¹ * h₂ * ↑u⁻¹`.
   - `hasFDerivAt_neg_mulLeftRight_ringInverse`: exact Fréchet differentiability of the first
     derivative map `x ↦ -ContinuousLinearMap.mulLeftRight ℝ A (Ring.inverse x) (Ring.inverse x)`.
2. **Noncommutative Fréchet Derivative of `NormedSpace.log` on `‖a - 1‖ < 1`**:
   - `logIntegral` and `log_eq_logIntegral`: `NormedSpace.log a = ∫ t in 0..1, (a - 1) * (1 + t • (a - 1))⁻¹`.
   - `logFDerivSeries` and `logFDeriv`: termwise power-series Fréchet derivative and integral
     representation `∫ t in 0..1, mulLeftRight (1 + t • (a - 1))⁻¹ (1 + t • (a - 1))⁻¹`.
   - `hasFDerivAt_log_ball`: `HasFDerivAt NormedSpace.log (logFDeriv a) a` on `‖a - 1‖ < 1`.
   - `hasFDerivAt_exp_duhamel_bridge`: re-export of `HasFDerivAt NormedSpace.exp (duhamelDerivative a) a`.
3. **Trace-Cyclic First and Second Fréchet Derivatives (`δ τ(log A)` and `δ² τ(log A)`)**:
   - `integral_inv_sq_segment`: `∫ t in 0..1, (1 + t • (a - 1))⁻¹ * (1 + t • (a - 1))⁻¹ = a⁻¹`.
   - `trace_logFDeriv_eq`, `hasFDerivAt_trace_log`: `fderiv ℝ (fun x => τ (log x)) a h = τ (a⁻¹ * h)`.
   - `traceLogHessian`, `hasFDerivAt_fderiv_trace_log`:
     `fderiv ℝ (fderiv ℝ (fun x => τ (log x))) a h₁ h₂ = -τ (a⁻¹ * h₁ * a⁻¹ * h₂)`.
4. **Cross-Module Bridges**:
   - To `OperatorSiegelModularForms`: `paraHessian` equals `-fderiv²(τ ∘ log)` and inherits
     `SymplecticBlock2` Möbius invariance.
   - To `PeirceCornerCurvatureCocycle`: off-diagonal antisymmetrization of `traceLogHessian`
     equals `-τ (cornerCurv 1 E (a⁻¹ * X) (a⁻¹ * Y))` and satisfies the cyclic 2-cocycle law.
   - To `ProjectionModularLogitHessian`: specialization `A = ℝ`, `τ = id` at `a = 1 - b ^ 2`
     recovers `hasDerivAt_phiMod` and `pullback_hessian_factor_cancel`.
-/

open MeasureTheory Filter
open scoped Interval Topology

namespace InfoGeometry.Analysis.NoncommBanachLogFrechetHessian

section InversionFrechet

variable {A : Type*} [NormedRing A] [NormedAlgebra ℝ A] [CompleteSpace A]

/-- First Fréchet derivative of `Ring.inverse` at a unit `u : Aˣ`:
`D(Ring.inverse)(u)(h) = -↑u⁻¹ * h * ↑u⁻¹`. -/
theorem hasFDerivAt_ringInverse_unit (u : Aˣ) :
    HasFDerivAt Ring.inverse
      (-ContinuousLinearMap.mulLeftRight ℝ A ((u⁻¹ : Aˣ) : A) ((u⁻¹ : Aˣ) : A)) (u : A) :=
  hasFDerivAt_ringInverse u

/-- Second Fréchet derivative of `Ring.inverse` at a unit `u : Aˣ`, sending `(h₁, h₂)` to
`↑u⁻¹ * h₂ * ↑u⁻¹ * h₁ * ↑u⁻¹ + ↑u⁻¹ * h₁ * ↑u⁻¹ * h₂ * ↑u⁻¹`. -/
noncomputable def invSecondFDeriv (u : Aˣ) : A →L[ℝ] (A →L[ℝ] A) :=
  -((ContinuousLinearMap.mulLeftRight ℝ A ((u⁻¹ : Aˣ) : A)).comp
      (-ContinuousLinearMap.mulLeftRight ℝ A ((u⁻¹ : Aˣ) : A) ((u⁻¹ : Aˣ) : A)) +
    ((ContinuousLinearMap.mulLeftRight ℝ A).comp
      (-ContinuousLinearMap.mulLeftRight ℝ A ((u⁻¹ : Aˣ) : A) ((u⁻¹ : Aˣ) : A))).flip
      ((u⁻¹ : Aˣ) : A))

omit [CompleteSpace A] in
@[simp]
theorem invSecondFDeriv_apply (u : Aˣ) (h₁ h₂ : A) :
    invSecondFDeriv u h₁ h₂ =
      ((u⁻¹ : Aˣ) : A) * h₂ * ((u⁻¹ : Aˣ) : A) * h₁ * ((u⁻¹ : Aˣ) : A) +
        ((u⁻¹ : Aˣ) : A) * h₁ * ((u⁻¹ : Aˣ) : A) * h₂ * ((u⁻¹ : Aˣ) : A) := by
  simp only [invSecondFDeriv, neg_apply, add_apply,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.flip_apply,
    ContinuousLinearMap.mulLeftRight_apply]
  noncomm_ring

/-- Fréchet derivative of `x ↦ -mulLeftRight ℝ A (Ring.inverse x) (Ring.inverse x)` at `u : Aˣ`
equals `invSecondFDeriv u`. -/
theorem hasFDerivAt_neg_mulLeftRight_ringInverse (u : Aˣ) :
    HasFDerivAt
      (fun x : A => -ContinuousLinearMap.mulLeftRight ℝ A (Ring.inverse x) (Ring.inverse x))
      (invSecondFDeriv u) (u : A) := by
  have hInv := hasFDerivAt_ringInverse_unit u
  have hL : HasFDerivAt
      (fun x : A => ContinuousLinearMap.mulLeftRight ℝ A (Ring.inverse x))
      ((ContinuousLinearMap.mulLeftRight ℝ A).comp
        (-ContinuousLinearMap.mulLeftRight ℝ A ((u⁻¹ : Aˣ) : A) ((u⁻¹ : Aˣ) : A))) (u : A) :=
    (ContinuousLinearMap.mulLeftRight ℝ A).hasFDerivAt.comp (u : A) hInv
  convert (hL.clm_apply hInv).neg using 1
  ext h₁ h₂
  simp [invSecondFDeriv_apply]
  noncomm_ring

end InversionFrechet

section LogFrechet

variable {A : Type*} [NormedRing A] [NormedAlgebra ℝ A] [CompleteSpace A] [NormOneClass A]

/-- Unit lift of `1 + y` when `‖y‖ < 1`. -/
noncomputable def unitOneAdd {y : A} (hy : ‖y‖ < 1) : Aˣ :=
  Units.mk (1 + y) (↑(Units.oneSub (-y) (by simpa [norm_neg] using hy))⁻¹ : A)
    (by
      have h := Units.mul_inv (Units.oneSub (-y) (by simpa [norm_neg] using hy))
      simp only [Units.val_oneSub, sub_neg_eq_add] at h
      exact h)
    (by
      have h := Units.inv_mul (Units.oneSub (-y) (by simpa [norm_neg] using hy))
      simp only [Units.val_oneSub, sub_neg_eq_add] at h
      exact h)

omit [NormedAlgebra ℝ A] [NormOneClass A] in
@[simp]
theorem coe_unitOneAdd {y : A} (hy : ‖y‖ < 1) : (unitOneAdd hy : A) = 1 + y := rfl

omit [NormedAlgebra ℝ A] [NormOneClass A] in
theorem isUnit_one_add_of_norm_lt_one {y : A} (hy : ‖y‖ < 1) : IsUnit (1 + y) :=
  ⟨unitOneAdd hy, rfl⟩

omit [NormedAlgebra ℝ A] [NormOneClass A] in
/-- On `‖y‖ < 1`, `Ring.inverse (1 + y)` equals the Neumann series `∑' k, (-y) ^ k`. -/
theorem ringInverse_one_add_eq_tsum {y : A} (hy : ‖y‖ < 1) :
    Ring.inverse (1 + y) = ∑' k : ℕ, (-y) ^ k := by
  have hu : (unitOneAdd hy : A) = 1 + y := rfl
  have hmul : (1 + y) * (∑' k : ℕ, (-y) ^ k) = 1 :=
    InfoGeometry.Topology.NoncommBanachExpComponent.neumann_mul_one_add hy
  have hinvL : Ring.inverse (1 + y) * (1 + y) = 1 := by
    rw [← hu, Ring.inverse_unit]
    exact Units.inv_mul (unitOneAdd hy)
  calc
    Ring.inverse (1 + y)
        = Ring.inverse (1 + y) * ((1 + y) * ∑' k : ℕ, (-y) ^ k) := by rw [hmul, mul_one]
    _ = (Ring.inverse (1 + y) * (1 + y)) * ∑' k : ℕ, (-y) ^ k := by rw [mul_assoc]
    _ = ∑' k : ℕ, (-y) ^ k := by rw [hinvL, one_mul]

/-- Integral formula for the noncommutative Banach logarithm:
`logIntegral a = ∫ t in 0..1, (a - 1) * Ring.inverse (1 + t • (a - 1))`. -/
noncomputable def logIntegral (a : A) : A :=
  ∫ t in (0 : ℝ)..1, (a - 1) * Ring.inverse (1 + t • (a - 1))

omit [CompleteSpace A] [NormOneClass A] in
private theorem norm_smul_lt_one_on_uIcc {x : A} (hx : ‖x‖ < 1) {t : ℝ}
    (ht : t ∈ Set.uIcc (0 : ℝ) 1) : ‖t • x‖ < 1 := by
  rw [Set.uIcc_of_le zero_le_one] at ht
  have ht_abs : |t| ≤ 1 := abs_le.mpr ⟨by linarith [ht.1], ht.2⟩
  calc
    ‖t • x‖ = |t| * ‖x‖ := by rw [norm_smul, Real.norm_eq_abs]
    _ ≤ 1 * ‖x‖ := mul_le_mul_of_nonneg_right ht_abs (norm_nonneg x)
    _ = ‖x‖ := one_mul _
    _ < 1 := hx

omit [NormOneClass A] in
private theorem continuousOn_ringInverse_segment {x : A} (hx : ‖x‖ < 1) :
    ContinuousOn (fun t : ℝ => Ring.inverse (1 + t • x)) (Set.uIcc (0 : ℝ) 1) := by
  intro t ht
  have ht_norm : ‖t • x‖ < 1 := norm_smul_lt_one_on_uIcc hx ht
  have hContInv : ContinuousAt Ring.inverse (1 + t • x) := by
    simpa [coe_unitOneAdd] using NormedRing.inverse_continuousAt (unitOneAdd ht_norm)
  have hContLine : ContinuousAt (fun s : ℝ => 1 + s • x) t :=
    continuousAt_const.add (continuousAt_id.smul continuousAt_const)
  exact (ContinuousAt.comp (g := Ring.inverse) (f := fun s : ℝ => 1 + s • x)
    hContInv hContLine).continuousWithinAt

omit [NormOneClass A] in
private lemma intervalIntegrable_mulLeftRight_segment {a : A} (ha : ‖a - 1‖ < 1) :
    IntervalIntegrable
      (fun t : ℝ =>
        ContinuousLinearMap.mulLeftRight ℝ A
          (Ring.inverse (1 + t • (a - 1))) (Ring.inverse (1 + t • (a - 1))))
      volume 0 1 := by
  have hseg := continuousOn_ringInverse_segment ha
  have hL : ContinuousOn
      (fun t : ℝ => ContinuousLinearMap.mulLeftRight ℝ A (Ring.inverse (1 + t • (a - 1))))
      (Set.uIcc (0 : ℝ) 1) :=
    (ContinuousLinearMap.mulLeftRight ℝ A).continuous.comp_continuousOn hseg
  exact (ContinuousOn.clm_apply hL hseg).intervalIntegrable

omit [NormOneClass A] in
/-- Fundamental Theorem of Calculus integral representation of `NormedSpace.log a`
for `‖a - 1‖ < 1` in any noncommutative real Banach algebra. -/
theorem log_eq_logIntegral {a : A} (ha : ‖a - 1‖ < 1) :
    NormedSpace.log a = logIntegral a := by
  set x : A := a - 1
  have hx : ‖x‖ < 1 := ha
  let r : ℝ := (1 + ‖x‖) / 2
  let R : ℝ := if ‖x‖ = 0 then 2 else r / ‖x‖
  have hr_pos : 0 < r := by dsimp [r]; linarith [norm_nonneg x]
  have hr_lt : r < 1 := by dsimp [r]; linarith
  have h1_lt_R : 1 < R := by
    by_cases hx0 : ‖x‖ = 0
    · simp [R, hx0]
    · have hx_pos : 0 < ‖x‖ := lt_of_le_of_ne (norm_nonneg x) (Ne.symm hx0)
      have hxr_lt : ‖x‖ < r := by dsimp [r]; linarith
      simpa [R, hx0] using (one_lt_div hx_pos).mpr hxr_lt
  have hR_pos : 0 < R := by linarith
  have hIcc_sub : Set.uIcc (0 : ℝ) 1 ⊆ Set.Ioo (-R) R := by
    intro t ht
    rw [Set.uIcc_of_le zero_le_one] at ht
    exact ⟨by linarith [ht.1], by linarith [ht.2]⟩
  have hDeriv : ∀ t ∈ Set.uIcc (0 : ℝ) 1,
      HasDerivAt (fun s : ℝ => NormedSpace.log (1 + s • x))
        (x * Ring.inverse (1 + t • x)) t := by
    intro t ht
    have hbase :=
      InfoGeometry.Topology.NoncommBanachExpComponent.hasDerivAt_log_one_add_smul hx t (hIcc_sub ht)
    have ht_norm : ‖t • x‖ < 1 := norm_smul_lt_one_on_uIcc hx ht
    rwa [← ringInverse_one_add_eq_tsum ht_norm] at hbase
  have hCont : ContinuousOn (fun t : ℝ => x * Ring.inverse (1 + t • x)) (Set.uIcc (0 : ℝ) 1) :=
    continuousOn_const.mul (continuousOn_ringInverse_segment hx)
  have hFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt hDeriv hCont.intervalIntegrable
  have h1 : (1 : A) + (1 : ℝ) • x = a := by simp [x]
  have h0 : (1 : A) + (0 : ℝ) • x = 1 := by simp
  rw [h1, h0, NormedSpace.log_one, sub_zero] at hFTC
  simpa [logIntegral, x] using hFTC.symm

/-- Termwise Fréchet derivative of the Mercator power series for `NormedSpace.log`. -/
noncomputable def logTermFDeriv (n : ℕ) (a : A) : A →L[ℝ] A :=
  ((-1 : ℝ) ^ (n + 1) / (n : ℝ)) •
    InfoGeometry.OperatorAlgebra.powerDerivative (𝕜 := ℝ) n (a - 1)

/-- Formal Fréchet derivative series `logFDerivSeries a = ∑' n, logTermFDeriv n a`. -/
noncomputable def logFDerivSeries (a : A) : A →L[ℝ] A :=
  ∑' n : ℕ, logTermFDeriv n a

/-- Integral representation of the Fréchet derivative of `NormedSpace.log`:
`logFDeriv a h = ∫ t in 0..1, (1 + t • (a - 1))⁻¹ * h * (1 + t • (a - 1))⁻¹`. -/
noncomputable def logFDeriv (a : A) : A →L[ℝ] A :=
  ∫ t in (0 : ℝ)..1,
    ContinuousLinearMap.mulLeftRight ℝ A
      (Ring.inverse (1 + t • (a - 1))) (Ring.inverse (1 + t • (a - 1)))

omit [CompleteSpace A] [NormOneClass A] in
private lemma powerDerivative_apply_eq (n : ℕ) (b h : A) :
    InfoGeometry.OperatorAlgebra.powerDerivative (𝕜 := ℝ) n b h =
      ∑ i ∈ Finset.range n, b ^ (n.pred - i) * h * b ^ i := by
  simp [InfoGeometry.OperatorAlgebra.powerDerivative]

omit [CompleteSpace A] in
private lemma norm_powerDerivative_le (k : ℕ) (b : A) :
    ‖InfoGeometry.OperatorAlgebra.powerDerivative (𝕜 := ℝ) (k + 1) b‖ ≤
      ((k + 1 : ℕ) : ℝ) * ‖b‖ ^ k := by
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun h => ?_
  rw [powerDerivative_apply_eq]
  have hle : ∀ i ∈ Finset.range (k + 1), ‖b ^ (k - i) * h * b ^ i‖ ≤ ‖b‖ ^ k * ‖h‖ := by
    intro i hi
    have hik : i ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    calc
      ‖b ^ (k - i) * h * b ^ i‖
          ≤ ‖b ^ (k - i) * h‖ * ‖b ^ i‖ := norm_mul_le _ _
      _ ≤ (‖b ^ (k - i)‖ * ‖h‖) * ‖b ^ i‖ :=
            mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _)
      _ ≤ (‖b‖ ^ (k - i) * ‖h‖) * ‖b‖ ^ i := by
            gcongr
            · exact norm_pow_le b (k - i)
            · exact norm_pow_le b i
      _ = (‖b‖ ^ (k - i) * ‖b‖ ^ i) * ‖h‖ := by ring
      _ = ‖b‖ ^ ((k - i) + i) * ‖h‖ := by rw [← pow_add]
      _ = ‖b‖ ^ k * ‖h‖ := by rw [Nat.sub_add_cancel hik]
  calc
    ‖∑ i ∈ Finset.range (k + 1), b ^ ((k + 1).pred - i) * h * b ^ i‖
        ≤ ∑ i ∈ Finset.range (k + 1), ‖b ^ (k - i) * h * b ^ i‖ := norm_sum_le _ _
    _ ≤ ∑ _i ∈ Finset.range (k + 1), ‖b‖ ^ k * ‖h‖ := Finset.sum_le_sum hle
    _ = ((k + 1 : ℕ) : ℝ) * ‖b‖ ^ k * ‖h‖ := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; ring

omit [CompleteSpace A] in
private lemma norm_logTermFDeriv_le (n : ℕ) (b : A) :
    ‖logTermFDeriv n (1 + b)‖ ≤ if n = 0 then 0 else ‖b‖ ^ (n - 1) := by
  cases n with
  | zero =>
    simp only [logTermFDeriv, InfoGeometry.OperatorAlgebra.powerDerivative_zero, ↓reduceIte]
    rw [norm_smul, norm_zero, mul_zero]
  | succ k =>
    simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, Nat.add_sub_cancel]
    have hk_pos : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := by positivity
    calc
      ‖logTermFDeriv (k + 1) (1 + b)‖
          = ‖(-1 : ℝ) ^ (k + 1 + 1) / ((k + 1 : ℕ) : ℝ)‖ *
              ‖InfoGeometry.OperatorAlgebra.powerDerivative (𝕜 := ℝ) (k + 1) b‖ := by
            simp only [logTermFDeriv, add_sub_cancel_left]
            exact norm_smul _ _
      _ = (1 / ((k + 1 : ℕ) : ℝ)) *
            ‖InfoGeometry.OperatorAlgebra.powerDerivative (𝕜 := ℝ) (k + 1) b‖ := by
            rw [Real.norm_eq_abs, abs_div, abs_pow, abs_neg, abs_one, one_pow,
              abs_of_pos hk_pos]
      _ ≤ (1 / ((k + 1 : ℕ) : ℝ)) * (((k + 1 : ℕ) : ℝ) * ‖b‖ ^ k) :=
            mul_le_mul_of_nonneg_left (norm_powerDerivative_le k b) (by positivity)
      _ = ‖b‖ ^ k := by field_simp [hk_pos.ne']

omit [CompleteSpace A] [NormOneClass A] in
private lemma hasFDerivAt_logTerm (n : ℕ) (x : A) :
    HasFDerivAt (fun y : A => ((-1 : ℝ) ^ (n + 1) / (n : ℝ)) • (y - 1) ^ n)
      (logTermFDeriv n x) x := by
  have hsub : HasFDerivAt (fun y : A => y - 1) (ContinuousLinearMap.id ℝ A) x :=
    (hasFDerivAt_id x).sub_const (1 : A)
  have hpow : HasFDerivAt (fun y : A => (y - 1) ^ n)
      (InfoGeometry.OperatorAlgebra.powerDerivative (𝕜 := ℝ) n (x - 1)) x := by
    have hp := InfoGeometry.OperatorAlgebra.hasFDerivAt_power_noncommutative (𝕜 := ℝ) n (x - 1)
    simpa [Function.comp_def] using hp.comp x hsub
  exact hpow.const_smul ((-1 : ℝ) ^ (n + 1) / (n : ℝ))

/-- On `‖a - 1‖ < 1`, `NormedSpace.log` has Fréchet derivative `logFDerivSeries a`. -/
theorem hasFDerivAt_log_ball_series {a : A} (ha : ‖a - 1‖ < 1) :
    HasFDerivAt NormedSpace.log (logFDerivSeries a) a := by
  let r : ℝ := (1 + ‖a - 1‖) / 2
  have hr_nonneg : 0 ≤ r := by dsimp [r]; linarith [norm_nonneg (a - 1)]
  have hr_pos : 0 < r := by dsimp [r]; linarith [norm_nonneg (a - 1)]
  have hr_lt : r < 1 := by dsimp [r]; linarith [ha]
  let u : ℕ → ℝ := fun n => if n = 0 then 0 else r ^ (n - 1)
  have hu : Summable u := by
    rw [← summable_nat_add_iff 1]
    simpa [u] using summable_geometric_of_lt_one hr_nonneg hr_lt
  have ha_ball : a ∈ Metric.ball (1 : A) r := by
    rw [Metric.mem_ball, dist_eq_norm]
    dsimp [r]
    linarith [ha]
  have h1_ball : (1 : A) ∈ Metric.ball (1 : A) r := Metric.mem_ball_self hr_pos
  have hf : ∀ (n : ℕ) (x : A), x ∈ Metric.ball (1 : A) r →
      HasFDerivAt (fun y : A => ((-1 : ℝ) ^ (n + 1) / (n : ℝ)) • (y - 1) ^ n)
        (logTermFDeriv n x) x :=
    fun n x _ => hasFDerivAt_logTerm n x
  have hf' : ∀ (n : ℕ) (x : A), x ∈ Metric.ball (1 : A) r →
      ‖logTermFDeriv n x‖ ≤ u n := by
    intro n x hx
    rw [Metric.mem_ball, dist_eq_norm] at hx
    have h1 : x = 1 + (x - 1) := (add_sub_cancel 1 x).symm
    have hnorm := norm_logTermFDeriv_le n (x - 1)
    rw [← h1] at hnorm
    refine hnorm.trans ?_
    cases n with
    | zero => simp [u]
    | succ k =>
      simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, Nat.add_sub_cancel, u]
      exact pow_le_pow_left₀ (norm_nonneg _) hx.le k
  have h0 : Summable fun n : ℕ => ((-1 : ℝ) ^ (n + 1) / (n : ℝ)) • ((1 : A) - 1) ^ n := by
    have hz : (fun n : ℕ => ((-1 : ℝ) ^ (n + 1) / (n : ℝ)) • ((1 : A) - 1) ^ n) = 0 := by
      ext n
      cases n with
      | zero => simp
      | succ k => simp [sub_self, zero_pow (Nat.succ_ne_zero k)]
    rw [hz]
    exact summable_zero
  have htsum := hasFDerivAt_tsum_of_isPreconnected hu Metric.isOpen_ball
    (convex_ball (1 : A) r).isPreconnected hf hf' h1_ball h0 ha_ball
  have hfun : (fun y : A => ∑' n : ℕ, ((-1 : ℝ) ^ (n + 1) / (n : ℝ)) • (y - 1) ^ n) =
      NormedSpace.log := by
    ext y
    rw [NormedSpace.log_eq_tsum ℝ]
  rw [hfun] at htsum
  exact htsum

omit [CompleteSpace A] in
private lemma summable_norm_neg_smul_pow {x : A} (hx : ‖x‖ < 1) (t : ℝ)
    (ht : t ∈ Set.uIcc (0 : ℝ) 1) :
    Summable fun k : ℕ => ‖(-(t • x)) ^ k‖ := by
  have ht_norm : ‖t • x‖ < 1 := norm_smul_lt_one_on_uIcc hx ht
  refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun k => ?_)
    (summable_geometric_of_lt_one (norm_nonneg (t • x)) ht_norm)
  calc
    ‖(-(t • x)) ^ k‖ ≤ ‖-(t • x)‖ ^ k := norm_pow_le _ k
    _ = ‖t • x‖ ^ k := by rw [norm_neg]

omit [CompleteSpace A] [NormOneClass A] in
private lemma powerDerivative_sum_reflect (k : ℕ) (x h : A) :
    (∑ i ∈ Finset.range (k + 1), x ^ i * h * x ^ (k - i)) =
      InfoGeometry.OperatorAlgebra.powerDerivative (𝕜 := ℝ) (k + 1) x h := by
  rw [powerDerivative_apply_eq]
  have href := (Finset.sum_range_reflect (fun i => x ^ i * h * x ^ (k - i)) (k + 1)).symm
  refine href.trans (Finset.sum_congr rfl fun i hi => ?_)
  have hik : i ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
  simp [Nat.pred_eq_sub_one, Nat.sub_sub_self hik]

private lemma mulLeftRight_inv_one_add_eq_tsum {x : A} (hx : ‖x‖ < 1) (h : A) {t : ℝ}
    (ht : t ∈ Set.uIcc (0 : ℝ) 1) :
    Ring.inverse (1 + t • x) * h * Ring.inverse (1 + t • x) =
      ∑' k : ℕ, (-t) ^ k • InfoGeometry.OperatorAlgebra.powerDerivative (𝕜 := ℝ) (k + 1) x h := by
  have ht_norm : ‖t • x‖ < 1 := norm_smul_lt_one_on_uIcc hx ht
  have hf : Summable fun i : ℕ => ‖(-(t • x)) ^ i‖ := summable_norm_neg_smul_pow hx t ht
  have hg : Summable fun j : ℕ => ‖h * (-(t • x)) ^ j‖ := by
    refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun j => norm_mul_le h _) ?_
    exact hf.mul_left ‖h‖
  have hinv_eq := ringInverse_one_add_eq_tsum ht_norm
  have hg_sum : Summable fun j : ℕ => (-(t • x)) ^ j := hf.of_norm
  calc
    Ring.inverse (1 + t • x) * h * Ring.inverse (1 + t • x)
        = (∑' i : ℕ, (-(t • x)) ^ i) * (h * ∑' j : ℕ, (-(t • x)) ^ j) := by
          rw [hinv_eq, mul_assoc]
    _ = (∑' i : ℕ, (-(t • x)) ^ i) * (∑' j : ℕ, h * (-(t • x)) ^ j) := by
          rw [← hg_sum.tsum_mul_left]
    _ = ∑' k : ℕ, ∑ i ∈ Finset.range (k + 1),
          (-(t • x)) ^ i * (h * (-(t • x)) ^ (k - i)) :=
          tsum_mul_tsum_eq_tsum_sum_range_of_summable_norm hf hg
    _ = ∑' k : ℕ, (-t) ^ k •
          InfoGeometry.OperatorAlgebra.powerDerivative (𝕜 := ℝ) (k + 1) x h := by
          refine tsum_congr fun k => ?_
          rw [← powerDerivative_sum_reflect k x h, Finset.smul_sum]
          refine Finset.sum_congr rfl fun i hi => ?_
          have hik : i ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
          have hpow1 : (-(t • x)) ^ i = (-t) ^ i • x ^ i := by
            rw [← neg_smul, smul_pow]
          have hpow2 : (-(t • x)) ^ (k - i) = (-t) ^ (k - i) • x ^ (k - i) := by
            rw [← neg_smul, smul_pow]
          rw [hpow1, hpow2, ← mul_assoc]
          calc
            (-t) ^ i • x ^ i * h * ((-t) ^ (k - i) • x ^ (k - i))
                = ((-t) ^ i * (-t) ^ (k - i)) • (x ^ i * h * x ^ (k - i)) := by
                  simp only [smul_mul_assoc, mul_smul_comm, smul_smul]; ring_nf
            _ = (-t) ^ (i + (k - i)) • (x ^ i * h * x ^ (k - i)) := by rw [← pow_add]
            _ = (-t) ^ k • (x ^ i * h * x ^ (k - i)) := by
                  rw [Nat.add_sub_cancel' hik]

private lemma summable_succ_mul_pow {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) :
    Summable fun k : ℕ => ((k + 1 : ℕ) : ℝ) * r ^ k := by
  have hr_norm : ‖r‖ < 1 := by
    rw [Real.norm_eq_abs, abs_of_nonneg hr0]
    exact hr1
  have h1 : Summable fun k : ℕ => (k : ℝ) ^ 1 * r ^ k :=
    summable_pow_mul_geometric_of_norm_lt_one (R := ℝ) 1 hr_norm
  have h1' : Summable fun k : ℕ => (k : ℝ) * r ^ k := by
    simpa only [pow_one] using h1
  have h2 : Summable fun k : ℕ => r ^ k :=
    summable_geometric_of_lt_one hr0 hr1
  have hadd := h1'.add h2
  refine hadd.congr fun k => ?_
  simp only [Nat.cast_add, Nat.cast_one, add_mul, one_mul]

/-- On `‖a - 1‖ < 1`, the termwise Fréchet derivative series `logFDerivSeries a` equals the
integral operator `logFDeriv a`. -/
theorem logFDerivSeries_eq_logFDeriv {a : A} (ha : ‖a - 1‖ < 1) :
    logFDerivSeries a = logFDeriv a := by
  ext h
  rw [logFDeriv,
    ContinuousLinearMap.intervalIntegral_apply (intervalIntegrable_mulLeftRight_segment ha) h]
  have hIntegrandEq :
      (∫ t in (0 : ℝ)..1,
        (ContinuousLinearMap.mulLeftRight ℝ A
          (Ring.inverse (1 + t • (a - 1))) (Ring.inverse (1 + t • (a - 1)))) h) =
      ∫ t in (0 : ℝ)..1,
        ∑' k : ℕ, (-t) ^ k • InfoGeometry.OperatorAlgebra.powerDerivative (𝕜 := ℝ) (k + 1) (a - 1) h := by
    refine intervalIntegral.integral_congr fun t ht => ?_
    simp only [ContinuousLinearMap.mulLeftRight_apply]
    exact mulLeftRight_inv_one_add_eq_tsum ha h ht
  rw [hIntegrandEq]
  let f : ℕ → C(ℝ, A) := fun k =>
    ⟨fun t => (-t) ^ k • InfoGeometry.OperatorAlgebra.powerDerivative (𝕜 := ℝ) (k + 1) (a - 1) h,
      by fun_prop⟩
  have hf_sum :
      Summable fun k : ℕ =>
        ‖(f k).restrict (⟨Set.uIcc (0 : ℝ) 1, isCompact_uIcc⟩ : TopologicalSpace.Compacts ℝ)‖ := by
    have hbound_geom : Summable fun k : ℕ => (((k + 1 : ℕ) : ℝ) * ‖a - 1‖ ^ k) * ‖h‖ :=
      (summable_succ_mul_pow (norm_nonneg (a - 1)) ha).mul_right ‖h‖
    refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun k => ?_) hbound_geom
    rw [ContinuousMap.norm_le _ (by positivity)]
    rintro ⟨t, ht⟩
    have ht_abs : |t| ≤ 1 := by
      simp only [TopologicalSpace.Compacts.coe_mk, Set.uIcc_of_le zero_le_one, Set.mem_Icc] at ht
      exact abs_le.mpr ⟨by linarith [ht.1], ht.2⟩
    have ht_pow : |(-t) ^ k| ≤ 1 := by
      rw [abs_pow, abs_neg]
      exact pow_le_one₀ (abs_nonneg t) ht_abs
    calc
      ‖(f k).restrict _ ⟨t, ht⟩‖
          = ‖(-t) ^ k‖ *
              ‖InfoGeometry.OperatorAlgebra.powerDerivative (𝕜 := ℝ) (k + 1) (a - 1) h‖ := by
            simp only [ContinuousMap.restrict_apply, ContinuousMap.coe_mk, f, norm_smul]
      _ ≤ 1 * (‖InfoGeometry.OperatorAlgebra.powerDerivative (𝕜 := ℝ) (k + 1) (a - 1)‖ * ‖h‖) := by
            gcongr
            · simpa [Real.norm_eq_abs] using ht_pow
            · exact ContinuousLinearMap.le_opNorm _ _
      _ ≤ (((k + 1 : ℕ) : ℝ) * ‖a - 1‖ ^ k) * ‖h‖ := by
            rw [one_mul]
            exact mul_le_mul_of_nonneg_right (norm_powerDerivative_le k (a - 1)) (norm_nonneg h)
  have htsum_int := intervalIntegral.tsum_intervalIntegral_eq_of_summable_norm hf_sum
  have hseries_apply :
      logFDerivSeries a h =
        ∑' k : ℕ, ∫ t in (0 : ℝ)..1,
          (-t) ^ k • InfoGeometry.OperatorAlgebra.powerDerivative (𝕜 := ℝ) (k + 1) (a - 1) h := by
    have hlog_sum : Summable fun n : ℕ => logTermFDeriv n a := by
      have hu_norm : Summable fun n : ℕ => if n = 0 then (0 : ℝ) else ‖a - 1‖ ^ (n - 1) := by
        rw [← summable_nat_add_iff 1]
        simpa using summable_geometric_of_lt_one (norm_nonneg (a - 1)) ha
      refine Summable.of_norm_bounded hu_norm fun n => ?_
      have h1 : a = 1 + (a - 1) := (add_sub_cancel 1 a).symm
      simpa [← h1] using norm_logTermFDeriv_le n (a - 1)
    have happly :
        (∑' n : ℕ, logTermFDeriv n a) h = ∑' n : ℕ, logTermFDeriv n a h :=
      (ContinuousLinearMap.apply ℝ A h).map_tsum hlog_sum
    have hlog_apply_sum : Summable fun n : ℕ => logTermFDeriv n a h :=
      hlog_sum.mapL (ContinuousLinearMap.apply ℝ A h)
    have hterm0 : logTermFDeriv 0 a h = 0 := by
      simp [logTermFDeriv, InfoGeometry.OperatorAlgebra.powerDerivative_zero]
    rw [logFDerivSeries, happly, hlog_apply_sum.tsum_eq_zero_add, hterm0, zero_add]
    refine tsum_congr fun k => ?_
    have hint_pow : (∫ t in (0 : ℝ)..1, (-t) ^ k) = (-1 : ℝ) ^ k / ((k + 1 : ℕ) : ℝ) := by
      have hneg : (fun t : ℝ => (-t) ^ k) = fun t => (-1 : ℝ) ^ k * t ^ k := by
        ext t; rw [neg_eq_neg_one_mul, mul_pow]
      have hderiv : ∀ t ∈ Set.uIcc (0 : ℝ) 1,
          HasDerivAt (fun s : ℝ => s ^ (k + 1) / ((k + 1 : ℕ) : ℝ)) (t ^ k) t := by
        intro t _
        have hk0 : ((k + 1 : ℕ) : ℝ) ≠ 0 := by positivity
        convert (hasDerivAt_pow (k + 1) t).div_const ((k + 1 : ℕ) : ℝ) using 1
        rw [Nat.add_sub_cancel]
        field_simp [hk0]
      have hftc : (∫ t in (0 : ℝ)..1, t ^ k) = 1 / ((k + 1 : ℕ) : ℝ) := by
        have h := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
          ((continuous_pow k).intervalIntegrable 0 1)
        simpa [zero_pow (Nat.succ_ne_zero k)] using h
      rw [hneg, intervalIntegral.integral_const_mul, hftc, mul_one_div]
    have hsign : (-1 : ℝ) ^ (k + 1 + 1) = (-1 : ℝ) ^ k := by
      rw [add_assoc, pow_add]
      norm_num
    rw [intervalIntegral.integral_smul_const, hint_pow]
    simp only [logTermFDeriv, smul_apply, hsign]
  change logFDerivSeries a h = ∫ t in (0 : ℝ)..1, ∑' k : ℕ, f k t
  rw [hseries_apply]
  exact htsum_int

/-- **Noncommutative Fréchet Derivative of `NormedSpace.log` on `‖a - 1‖ < 1`**:
`HasFDerivAt NormedSpace.log (logFDeriv a) a`. -/
theorem hasFDerivAt_log_ball {a : A} (ha : ‖a - 1‖ < 1) :
    HasFDerivAt NormedSpace.log (logFDeriv a) a := by
  rw [← logFDerivSeries_eq_logFDeriv ha]
  exact hasFDerivAt_log_ball_series ha

omit [NormOneClass A] in
/-- Re-export of the noncommutative Duhamel Fréchet derivative of `NormedSpace.exp`:
`HasFDerivAt NormedSpace.exp (duhamelDerivative a) a`. -/
theorem hasFDerivAt_exp_duhamel_bridge (a : A) :
    HasFDerivAt NormedSpace.exp (InfoGeometry.OperatorAlgebra.duhamelDerivative a) a := by
  rw [← InfoGeometry.OperatorAlgebra.exponentialDerivative_eq_duhamelDerivative a]
  exact InfoGeometry.OperatorAlgebra.hasFDerivAt_exp_noncommutative (𝕜 := ℝ) a

end LogFrechet

section TraceLogHessian

variable {A R : Type*}
  [NormedRing A] [NormedAlgebra ℝ A] [CompleteSpace A] [NormOneClass A]
  [NormedAddCommGroup R] [NormedSpace ℝ R] [CompleteSpace R]

omit [NormOneClass A] in
/-- Fundamental Theorem of Calculus along `t ↦ t • (1 + t • (a - 1))⁻¹`:
`∫ t in 0..1, (1 + t • (a - 1))⁻¹ * (1 + t • (a - 1))⁻¹ = a⁻¹` for `‖a - 1‖ < 1`. -/
theorem integral_inv_sq_segment {a : A} (ha : ‖a - 1‖ < 1) :
    (∫ t in (0 : ℝ)..1,
      Ring.inverse (1 + t • (a - 1)) * Ring.inverse (1 + t • (a - 1))) =
      Ring.inverse a := by
  set x : A := a - 1
  have hx : ‖x‖ < 1 := ha
  let F : ℝ → A := fun t => t • Ring.inverse (1 + t • x)
  have hDeriv : ∀ t ∈ Set.uIcc (0 : ℝ) 1,
      HasDerivAt F (Ring.inverse (1 + t • x) * Ring.inverse (1 + t • x)) t := by
    intro t ht
    have ht_norm : ‖t • x‖ < 1 := norm_smul_lt_one_on_uIcc hx ht
    let u := unitOneAdd ht_norm
    have hu_val : (u : A) = 1 + t • x := rfl
    have hline : HasDerivAt (fun s : ℝ => 1 + s • x) x t := by
      simpa using ((hasDerivAt_id t).smul_const x).const_add (1 : A)
    have hinv_fderiv :
        HasFDerivAt Ring.inverse
          (-ContinuousLinearMap.mulLeftRight ℝ A ((u⁻¹ : Aˣ) : A) ((u⁻¹ : Aˣ) : A))
          (1 + t • x) := by
      simpa [hu_val] using hasFDerivAt_ringInverse_unit u
    have hinv_u : ((u⁻¹ : Aˣ) : A) = Ring.inverse (1 + t • x) := by
      rw [← hu_val, Ring.inverse_unit]
    have hinv_deriv :
        HasDerivAt (fun s : ℝ => Ring.inverse (1 + s • x))
          (-(Ring.inverse (1 + t • x) * x * Ring.inverse (1 + t • x))) t := by
      have hc := hinv_fderiv.comp_hasDerivAt t hline
      simpa [Function.comp_def, hinv_u] using hc
    have hprod := (hasDerivAt_id t).smul hinv_deriv
    have hsimp :
        (1 : ℝ) • Ring.inverse (1 + t • x) +
            t • (-(Ring.inverse (1 + t • x) * x * Ring.inverse (1 + t • x))) =
          Ring.inverse (1 + t • x) * Ring.inverse (1 + t • x) := by
      have hL : Ring.inverse (1 + t • x) * (1 + t • x) = 1 := by
        rw [← hu_val, Ring.inverse_unit]
        exact Units.inv_mul u
      calc
        (1 : ℝ) • Ring.inverse (1 + t • x) +
            t • (-(Ring.inverse (1 + t • x) * x * Ring.inverse (1 + t • x)))
            = Ring.inverse (1 + t • x) -
                Ring.inverse (1 + t • x) * (t • x) * Ring.inverse (1 + t • x) := by
              simp only [one_smul, smul_neg, mul_smul_comm, smul_mul_assoc]; abel
        _ = (Ring.inverse (1 + t • x) * (1 + t • x)) * Ring.inverse (1 + t • x) -
              Ring.inverse (1 + t • x) * (t • x) * Ring.inverse (1 + t • x) := by
              rw [hL, one_mul]
        _ = Ring.inverse (1 + t • x) * ((1 + t • x) - t • x) * Ring.inverse (1 + t • x) := by
              noncomm_ring
        _ = Ring.inverse (1 + t • x) * Ring.inverse (1 + t • x) := by
              rw [add_sub_cancel_right, mul_one]
    have hsimp' :
        id t • -(Ring.inverse (1 + t • x) * x * Ring.inverse (1 + t • x)) +
            (1 : ℝ) • Ring.inverse (1 + t • x) =
          Ring.inverse (1 + t • x) * Ring.inverse (1 + t • x) := by
      rw [id_eq, add_comm]
      exact hsimp
    convert hprod.congr_deriv hsimp' using 1
    rfl
  have hCont :
      ContinuousOn (fun t : ℝ => Ring.inverse (1 + t • x) * Ring.inverse (1 + t • x))
        (Set.uIcc (0 : ℝ) 1) :=
    (continuousOn_ringInverse_segment hx).mul (continuousOn_ringInverse_segment hx)
  have hFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt hDeriv hCont.intervalIntegrable
  have hF1 : F 1 = Ring.inverse a := by simp [F, x]
  have hF0 : F 0 = 0 := by simp [F]
  rw [hF1, hF0, sub_zero] at hFTC
  exact hFTC

omit [NormOneClass A] in
/-- Cyclic trace reduction of the logarithm Fréchet derivative:
`τ (logFDeriv a h) = τ (Ring.inverse a * h)`. -/
theorem trace_logFDeriv_eq (τ : A →L[ℝ] R)
    (hcyc : ∀ x y : A, τ (x * y) = τ (y * x))
    {a : A} (ha : ‖a - 1‖ < 1) (h : A) :
    τ (logFDeriv a h) = τ (Ring.inverse a * h) := by
  have hContApply :
      ContinuousOn (fun t : ℝ => Ring.inverse (1 + t • (a - 1)) * h * Ring.inverse (1 + t • (a - 1)))
        (Set.uIcc (0 : ℝ) 1) :=
    ((continuousOn_ringInverse_segment ha).mul continuousOn_const).mul
      (continuousOn_ringInverse_segment ha)
  have hContSq :
      ContinuousOn (fun t : ℝ => Ring.inverse (1 + t • (a - 1)) * Ring.inverse (1 + t • (a - 1)))
        (Set.uIcc (0 : ℝ) 1) :=
    (continuousOn_ringInverse_segment ha).mul (continuousOn_ringInverse_segment ha)
  rw [logFDeriv,
    ContinuousLinearMap.intervalIntegral_apply (intervalIntegrable_mulLeftRight_segment ha) h]
  simp only [ContinuousLinearMap.mulLeftRight_apply]
  rw [← τ.intervalIntegral_comp_comm hContApply.intervalIntegrable]
  have hPoint :
      (∫ t in (0 : ℝ)..1,
        τ (Ring.inverse (1 + t • (a - 1)) * h * Ring.inverse (1 + t • (a - 1)))) =
      ∫ t in (0 : ℝ)..1,
        (τ.comp ((ContinuousLinearMap.mul ℝ A).flip h))
          (Ring.inverse (1 + t • (a - 1)) * Ring.inverse (1 + t • (a - 1))) := by
    refine intervalIntegral.integral_congr fun t _ => ?_
    simp only [ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.flip_apply, ContinuousLinearMap.mul_apply']
    calc
      τ (Ring.inverse (1 + t • (a - 1)) * h * Ring.inverse (1 + t • (a - 1)))
          = τ (Ring.inverse (1 + t • (a - 1)) * (Ring.inverse (1 + t • (a - 1)) * h)) := hcyc _ _
      _ = τ (Ring.inverse (1 + t • (a - 1)) * Ring.inverse (1 + t • (a - 1)) * h) := by
            rw [mul_assoc]
  rw [hPoint, (τ.comp ((ContinuousLinearMap.mul ℝ A).flip h)).intervalIntegral_comp_comm
    hContSq.intervalIntegrable]
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.flip_apply,
    ContinuousLinearMap.mul_apply']
  rw [integral_inv_sq_segment ha]

/-- First Fréchet derivative of `x ↦ τ (NormedSpace.log x)` on `‖a - 1‖ < 1`:
`HasFDerivAt (fun x => τ (NormedSpace.log x)) (τ.comp (ContinuousLinearMap.mul ℝ A (Ring.inverse a))) a`. -/
theorem hasFDerivAt_trace_log (τ : A →L[ℝ] R)
    (hcyc : ∀ x y : A, τ (x * y) = τ (y * x))
    {a : A} (ha : ‖a - 1‖ < 1) :
    HasFDerivAt (fun x : A => τ (NormedSpace.log x))
      (τ.comp (ContinuousLinearMap.mul ℝ A (Ring.inverse a))) a := by
  have hcomp : HasFDerivAt (fun x : A => τ (NormedSpace.log x)) (τ.comp (logFDeriv a)) a :=
    τ.hasFDerivAt.comp a (hasFDerivAt_log_ball ha)
  have heq : τ.comp (logFDeriv a) = τ.comp (ContinuousLinearMap.mul ℝ A (Ring.inverse a)) := by
    ext h
    exact trace_logFDeriv_eq τ hcyc ha h
  rwa [heq] at hcomp

theorem fderiv_trace_log_apply (τ : A →L[ℝ] R)
    (hcyc : ∀ x y : A, τ (x * y) = τ (y * x))
    {a : A} (ha : ‖a - 1‖ < 1) (h : A) :
    fderiv ℝ (fun x : A => τ (NormedSpace.log x)) a h = τ (Ring.inverse a * h) := by
  rw [(hasFDerivAt_trace_log τ hcyc ha).fderiv]
  simp

/-- Second Fréchet derivative (Hessian) of `x ↦ τ (NormedSpace.log x)`:
`traceLogHessian τ a h₁ h₂ = -τ (Ring.inverse a * h₁ * Ring.inverse a * h₂)`. -/
noncomputable def traceLogHessian (τ : A →L[ℝ] R) (a : A) : A →L[ℝ] (A →L[ℝ] R) :=
  (ContinuousLinearMap.compL ℝ A A R τ).comp
    ((ContinuousLinearMap.mul ℝ A).comp
      (-ContinuousLinearMap.mulLeftRight ℝ A (Ring.inverse a) (Ring.inverse a)))

omit [CompleteSpace A] [NormOneClass A] [CompleteSpace R] in
@[simp]
theorem traceLogHessian_apply (τ : A →L[ℝ] R) (a h₁ h₂ : A) :
    traceLogHessian τ a h₁ h₂ = -τ (Ring.inverse a * h₁ * Ring.inverse a * h₂) := by
  simp only [traceLogHessian, ContinuousLinearMap.comp_apply, ContinuousLinearMap.compL_apply,
    neg_apply, ContinuousLinearMap.mulLeftRight_apply,
    ContinuousLinearMap.mul_apply', map_neg, mul_assoc]

/-- **Second Fréchet Derivative Theorem for `τ (NormedSpace.log x)`**:
On `‖a - 1‖ < 1`, `fderiv ℝ (fun x => τ (NormedSpace.log x))` has Fréchet derivative
`traceLogHessian τ a` at `a`. -/
theorem hasFDerivAt_fderiv_trace_log (τ : A →L[ℝ] R)
    (hcyc : ∀ x y : A, τ (x * y) = τ (y * x))
    {a : A} (ha : ‖a - 1‖ < 1) :
    HasFDerivAt (fderiv ℝ (fun x : A => τ (NormedSpace.log x))) (traceLogHessian τ a) a := by
  let u : Aˣ := Units.oneSub (1 - a) (by simpa [norm_sub_rev] using ha)
  have hu : (u : A) = a := by simp [u]
  let L₁ : A →L[ℝ] (A →L[ℝ] R) :=
    (ContinuousLinearMap.compL ℝ A A R τ).comp (ContinuousLinearMap.mul ℝ A)
  have hInv : HasFDerivAt (fun x : A => L₁ (Ring.inverse x))
      (L₁.comp (-ContinuousLinearMap.mulLeftRight ℝ A ((u⁻¹ : Aˣ) : A) ((u⁻¹ : Aˣ) : A)))
      (u : A) :=
    L₁.hasFDerivAt.comp (u : A) (hasFDerivAt_ringInverse_unit u)
  rw [hu] at hInv
  have hDerivEq :
      L₁.comp (-ContinuousLinearMap.mulLeftRight ℝ A ((u⁻¹ : Aˣ) : A) ((u⁻¹ : Aˣ) : A)) =
        traceLogHessian τ a := by
    have hinv_a : ((u⁻¹ : Aˣ) : A) = Ring.inverse a := by
      rw [← hu, Ring.inverse_unit]
    rw [hinv_a]
    rfl
  rw [hDerivEq] at hInv
  refine hInv.congr_of_eventuallyEq ?_
  have ha_mem : a ∈ Metric.ball (1 : A) 1 := by
    rwa [Metric.mem_ball, dist_eq_norm]
  have hball : Metric.ball (1 : A) 1 ∈ 𝓝 a := Metric.isOpen_ball.mem_nhds ha_mem
  filter_upwards [hball] with x hx
  rw [Metric.mem_ball, dist_eq_norm] at hx
  exact (hasFDerivAt_trace_log τ hcyc hx).fderiv

theorem fderiv_fderiv_trace_log_apply (τ : A →L[ℝ] R)
    (hcyc : ∀ x y : A, τ (x * y) = τ (y * x))
    {a : A} (ha : ‖a - 1‖ < 1) (δ₁ δ₂ : A) :
    fderiv ℝ (fderiv ℝ (fun x : A => τ (NormedSpace.log x))) a δ₁ δ₂ =
      -τ (Ring.inverse a * δ₁ * Ring.inverse a * δ₂) := by
  rw [(hasFDerivAt_fderiv_trace_log τ hcyc ha).fderiv, traceLogHessian_apply]

end TraceLogHessian

section Bridges

section SiegelBridge

variable {A R : Type*}
  [NormedRing A] [NormedAlgebra ℝ A] [CompleteSpace A] [NormOneClass A]
  [NormedAddCommGroup R] [NormedSpace ℝ R] [CompleteSpace R]

/-- **Bridge to `OperatorSiegelModularForms`**: the noncommutative para-Kähler mixed Hessian
`paraHessian τ (Ring.inverse a) δX δY` equals the negative second Fréchet derivative of
`x ↦ τ (NormedSpace.log x)` at `a` on `‖a - 1‖ < 1`. -/
theorem paraHessian_eq_neg_fderiv_fderiv_trace_log (τ : A →L[ℝ] R)
    (hcyc : ∀ x y : A, τ (x * y) = τ (y * x))
    {a : A} (ha : ‖a - 1‖ < 1) (δX δY : A) :
    InfoGeometry.ModularForms.OperatorSiegel.paraHessian τ.toAddMonoidHom (Ring.inverse a) δX δY =
      -(fderiv ℝ (fderiv ℝ (fun x : A => τ (NormedSpace.log x))) a δX δY) := by
  rw [fderiv_fderiv_trace_log_apply τ hcyc ha δX δY, neg_neg]
  rfl

/-- **Möbius Invariance of the Second Fréchet Derivative of `τ ∘ log`**:
Connecting `hasFDerivAt_fderiv_trace_log` directly to
`SymplecticBlock2.paraHessian_moebius_invariant_of_right`. -/
theorem fderiv_fderiv_trace_log_moebius_invariant [StarRing A] (τ : A →L[ℝ] R)
    (hcyc : ∀ x y : A, τ (x * y) = τ (y * x))
    (M : InfoGeometry.ModularForms.OperatorSiegel.SymplecticBlock2 A)
    {X Y X' Y' JXinv JYinv δX δY : A}
    (hXY : ‖(X - Y) - 1‖ < 1) (hXY' : ‖(X' - Y') - 1‖ < 1)
    (hRX : X' * M.autJ X = M.A * X + M.B₀)
    (hRY : Y' * M.autJ Y = M.A * Y + M.B₀)
    (hJXL : JXinv * M.autJ X = 1) (hJXR : M.autJ X * JXinv = 1)
    (hJYL : JYinv * M.autJ Y = 1) (hJYR : M.autJ Y * JYinv = 1) :
    let JTXinv := M.A - X' * M.C
    let JTYinv := M.A - Y' * M.C
    let δX' := JTXinv * δX * JXinv
    let δY' := JTYinv * δY * JYinv
    fderiv ℝ (fderiv ℝ (fun x : A => τ (NormedSpace.log x))) (X' - Y') δX' δY' =
      fderiv ℝ (fderiv ℝ (fun x : A => τ (NormedSpace.log x))) (X - Y) δX δY := by
  intro JTXinv JTYinv δX' δY'
  let u := unitOneAdd (by simpa [sub_add_cancel] using hXY : ‖(X - Y) - 1‖ < 1)
  let u' := unitOneAdd (by simpa [sub_add_cancel] using hXY' : ‖(X' - Y') - 1‖ < 1)
  have hu_val : (u : A) = X - Y := by simp [u]
  have hu'_val : (u' : A) = X' - Y' := by simp [u']
  have hUL : Ring.inverse (X - Y) * (X - Y) = 1 := by
    rw [← hu_val, Ring.inverse_unit]
    exact Units.inv_mul u
  have hU'R : (X' - Y') * Ring.inverse (X' - Y') = 1 := by
    rw [← hu'_val, Ring.inverse_unit]
    exact Units.mul_inv u'
  have hmoeb :=
    InfoGeometry.ModularForms.OperatorSiegel.paraHessian_moebius_invariant_of_right
      τ.toAddMonoidHom hcyc M hRX hRY hUL hU'R hJXL hJXR hJYL hJYR (δX := δX) (δY := δY)
  have h1 := paraHessian_eq_neg_fderiv_fderiv_trace_log τ hcyc hXY δX δY
  have h2 := paraHessian_eq_neg_fderiv_fderiv_trace_log τ hcyc hXY' δX' δY'
  dsimp only at hmoeb
  rw [h2, h1] at hmoeb
  exact neg_inj.mp hmoeb

end SiegelBridge

section PeirceCurvatureBridge

variable {A R : Type*}
  [NormedRing A] [NormedAlgebra ℝ A] [CompleteSpace A] [NormOneClass A]
  [NormedAddCommGroup R] [NormedSpace ℝ R] [CompleteSpace R]

omit [NormedAlgebra ℝ A] [NormOneClass A] in
private lemma commute_ringInverse_of_commute {a E : A} (ha : ‖a - 1‖ < 1)
    (haE : Commute a E) : Commute (Ring.inverse a) E := by
  let u : Aˣ := Units.oneSub (1 - a) (by simpa [norm_sub_rev] using ha)
  have hu : (u : A) = a := by simp [u]
  have hL : Ring.inverse a * a = 1 := by
    rw [← hu, Ring.inverse_unit]; exact Units.inv_mul u
  have hR : a * Ring.inverse a = 1 := by
    rw [← hu, Ring.inverse_unit]; exact Units.mul_inv u
  calc
    Ring.inverse a * E = Ring.inverse a * E * (a * Ring.inverse a) := by rw [hR, mul_one]
    _ = Ring.inverse a * (E * a) * Ring.inverse a := by noncomm_ring
    _ = Ring.inverse a * (a * E) * Ring.inverse a := by rw [haE.symm.eq]
    _ = (Ring.inverse a * a) * E * Ring.inverse a := by noncomm_ring
    _ = E * Ring.inverse a := by rw [hL, one_mul]

/-- Off-diagonal antisymmetrization of `traceLogHessian` across complementary Peirce blocks
`E * X * Q` and `Q * Y * E` (`Q = 1 - E`). -/
noncomputable def traceLogHessianOffDiagCurv (τ : A →L[ℝ] R) (a E X Y : A) : R :=
  let Q := InfoGeometry.Algebraic.PeirceCornerCurvatureCocycle.qComp (1 : ℝ) E
  traceLogHessian τ a (E * X * Q) (Q * Y * E) -
    traceLogHessian τ a (E * Y * Q) (Q * X * E)

omit [NormOneClass A] [CompleteSpace R] in
/-- **Bridge to `PeirceCornerCurvatureCocycle`**: when `E * E = E` and `Commute a E`, the
off-diagonal antisymmetrized `traceLogHessian` equals `-τ (cornerCurv 1 E (a⁻¹ * X) (a⁻¹ * Y))`. -/
theorem traceLogHessianOffDiagCurv_eq_neg_trace_cornerCurv (τ : A →L[ℝ] R)
    {a E : A} (ha : ‖a - 1‖ < 1) (hE : E * E = (1 : ℝ) • E) (haE : Commute a E) (X Y : A) :
    traceLogHessianOffDiagCurv τ a E X Y =
      -τ (InfoGeometry.Algebraic.PeirceCornerCurvatureCocycle.cornerCurv (1 : ℝ) E
        (Ring.inverse a * X) (Ring.inverse a * Y)) := by
  let Q := InfoGeometry.Algebraic.PeirceCornerCurvatureCocycle.qComp (1 : ℝ) E
  have hQsq : Q * Q = Q := by
    simpa [Q, one_smul] using InfoGeometry.Algebraic.PeirceCornerCurvatureCocycle.qComp_sq hE
  have hUCommE : Commute (Ring.inverse a) E := commute_ringInverse_of_commute ha haE
  have hUCommQ : Commute (Ring.inverse a) Q := by
    have hQeq : Q = 1 - E := by
      simp [Q, InfoGeometry.Algebraic.PeirceCornerCurvatureCocycle.qComp]
    rw [hQeq]
    exact (Commute.one_right (Ring.inverse a)).sub_right hUCommE
  have hterm : ∀ U V : A,
      Ring.inverse a * (E * U * Q) * Ring.inverse a * (Q * V * E) =
        E * (Ring.inverse a * U) * Q * (Ring.inverse a * V) * E := by
    intro U V
    calc
      Ring.inverse a * (E * U * Q) * Ring.inverse a * (Q * V * E)
          = (Ring.inverse a * E) * U * Q * (Ring.inverse a * Q) * V * E := by noncomm_ring
      _ = (E * Ring.inverse a) * U * (Q * Q) * Ring.inverse a * V * E := by
            rw [hUCommE.eq, hUCommQ.eq]; noncomm_ring
      _ = E * (Ring.inverse a * U) * Q * (Ring.inverse a * V) * E := by
            rw [hQsq]; noncomm_ring
  dsimp only [traceLogHessianOffDiagCurv]
  simp only [traceLogHessian_apply]
  rw [hterm X Y, hterm Y X]
  have hcurv := InfoGeometry.Algebraic.PeirceCornerCurvatureCocycle.homogeneous_peirce_curvature_id
    hE (Ring.inverse a * X) (Ring.inverse a * Y)
  rw [one_smul] at hcurv
  rw [hcurv, map_sub]
  abel

omit [NormOneClass A] [CompleteSpace R] in
/-- **Cyclic 2-Cocycle Law for the Off-Diagonal Logarithm Hessian**:
Evaluated at the identity `a = 1`, `traceLogHessianOffDiagCurv τ 1 E` satisfies the exact
cyclic 2-cocycle identity via `cornerCurv_cyclic_two_cocycle`. -/
theorem traceLogHessianOffDiagCurv_cyclic_two_cocycle (τ : A →L[ℝ] R)
    (hcyc : ∀ x y : A, τ (x * y) = τ (y * x))
    {E : A} (hE : E * E = (1 : ℝ) • E) (X Y W : A) :
    traceLogHessianOffDiagCurv τ (1 : A) E
        (InfoGeometry.Algebraic.PeirceCornerCurvatureCocycle.comm X Y) W +
      traceLogHessianOffDiagCurv τ (1 : A) E
        (InfoGeometry.Algebraic.PeirceCornerCurvatureCocycle.comm Y W) X +
      traceLogHessianOffDiagCurv τ (1 : A) E
        (InfoGeometry.Algebraic.PeirceCornerCurvatureCocycle.comm W X) Y = 0 := by
  have h1 : ‖(1 : A) - 1‖ < 1 := by simp
  have hcomm : Commute (1 : A) E := Commute.one_left E
  have hinv1 : Ring.inverse (1 : A) = 1 := Ring.inverse_one A
  rw [traceLogHessianOffDiagCurv_eq_neg_trace_cornerCurv τ h1 hE hcomm,
    traceLogHessianOffDiagCurv_eq_neg_trace_cornerCurv τ h1 hE hcomm,
    traceLogHessianOffDiagCurv_eq_neg_trace_cornerCurv τ h1 hE hcomm, hinv1]
  simp only [one_mul]
  have hcoc := InfoGeometry.Algebraic.PeirceCornerCurvatureCocycle.cornerCurv_cyclic_two_cocycle
    τ.toAddMonoidHom hcyc (1 : ℝ) E X Y W
  simp only [one_smul] at hcoc ⊢
  have hsum :
      -τ (InfoGeometry.Algebraic.PeirceCornerCurvatureCocycle.cornerCurv (1 : ℝ) E
          (InfoGeometry.Algebraic.PeirceCornerCurvatureCocycle.comm X Y) W) +
        -τ (InfoGeometry.Algebraic.PeirceCornerCurvatureCocycle.cornerCurv (1 : ℝ) E
          (InfoGeometry.Algebraic.PeirceCornerCurvatureCocycle.comm Y W) X) +
        -τ (InfoGeometry.Algebraic.PeirceCornerCurvatureCocycle.cornerCurv (1 : ℝ) E
          (InfoGeometry.Algebraic.PeirceCornerCurvatureCocycle.comm W X) Y) =
      -τ (InfoGeometry.Algebraic.PeirceCornerCurvatureCocycle.cornerCurv (1 : ℝ) E
          (InfoGeometry.Algebraic.PeirceCornerCurvatureCocycle.comm X Y) W +
        InfoGeometry.Algebraic.PeirceCornerCurvatureCocycle.cornerCurv (1 : ℝ) E
          (InfoGeometry.Algebraic.PeirceCornerCurvatureCocycle.comm Y W) X +
        InfoGeometry.Algebraic.PeirceCornerCurvatureCocycle.cornerCurv (1 : ℝ) E
          (InfoGeometry.Algebraic.PeirceCornerCurvatureCocycle.comm W X) Y) := by
    simp only [map_add]; abel
  rw [hsum, show τ _ = 0 from hcoc, neg_zero]

omit [NormOneClass A] [CompleteSpace R] in
/-- Corner specialization of `traceLogHessian`: when `E * E = E` and `Commute a E`,
`traceLogHessian τ a (E * X * E) (E * Y * E)` factors through the corner inverse `E * a⁻¹ * E`. -/
theorem traceLogHessian_peirce_corner (τ : A →L[ℝ] R)
    {a E : A} (ha : ‖a - 1‖ < 1) (hE : E * E = E) (haE : Commute a E) (X Y : A) :
    traceLogHessian τ a (E * X * E) (E * Y * E) =
      -τ ((E * Ring.inverse a * E) * (E * X * E) * (E * Ring.inverse a * E) * (E * Y * E)) := by
  have hUCommE : Commute (Ring.inverse a) E := commute_ringInverse_of_commute ha haE
  have hER : E * Ring.inverse a * E = Ring.inverse a * E := by
    rw [← hUCommE.eq, mul_assoc, hE]
  have hprod :
      Ring.inverse a * (E * X * E) * Ring.inverse a * (E * Y * E) =
        (E * Ring.inverse a * E) * (E * X * E) * (E * Ring.inverse a * E) * (E * Y * E) := by
    have hE2 : ∀ Z : A, E * (E * Z) = E * Z := fun Z => by rw [← mul_assoc, hE]
    rw [hER]
    simp only [mul_assoc, hE2]
  simp only [traceLogHessian_apply, hprod]

end PeirceCurvatureBridge

section LogitBridge

/-- On `‖x - 1‖ < 1` in `ℝ`, `NormedSpace.log x = Real.log x`. -/
theorem normedSpaceLog_eq_realLog {x : ℝ} (hx : ‖x - 1‖ < 1) :
    NormedSpace.log x = Real.log x := by
  have hexp := InfoGeometry.Topology.NoncommBanachExpComponent.exp_log_one_add hx
  rw [add_sub_cancel] at hexp
  have hreal : Real.exp (NormedSpace.log x) = x := by
    rwa [Real.exp_eq_exp_ℝ]
  calc
    NormedSpace.log x = Real.log (Real.exp (NormedSpace.log x)) := (Real.log_exp _).symm
    _ = Real.log x := by rw [hreal]

private theorem norm_one_sub_sq_sub_one_lt_one {b : ℝ} (hb : |b| < 1) :
    ‖(1 - b ^ 2) - 1‖ < 1 := by
  have hsq : b ^ 2 < 1 := by nlinarith [abs_lt.mp hb]
  rw [show (1 - b ^ 2) - 1 = -b ^ 2 by ring, Real.norm_eq_abs, abs_neg,
    abs_of_nonneg (sq_nonneg b)]
  exact hsq

/-- On `|b| < 1`, the first Fréchet derivative of `Real.log` at `1 - b ^ 2` agrees with
the Banach-algebra `NormedSpace.log` derivative `(1 - b ^ 2)⁻¹`, matching `hasDerivAt_phiMod`. -/
theorem fderiv_realLog_at_one_sub_sq {b : ℝ} (hb : |b| < 1) :
    fderiv ℝ (fun x : ℝ => Real.log x) (1 - b ^ 2) 1 = (1 - b ^ 2)⁻¹ ∧
      HasDerivAt InfoGeometry.Modular.ProjectionModularLogitHessian.phiMod
        (2 * b * fderiv ℝ (fun x : ℝ => Real.log x) (1 - b ^ 2) 1) b := by
  have ha : ‖(1 - b ^ 2) - 1‖ < 1 := norm_one_sub_sq_sub_one_lt_one hb
  have ha_mem : (1 - b ^ 2) ∈ Metric.ball (1 : ℝ) 1 := by
    rwa [Metric.mem_ball, dist_eq_norm]
  have hball : Metric.ball (1 : ℝ) 1 ∈ 𝓝 (1 - b ^ 2) := Metric.isOpen_ball.mem_nhds ha_mem
  have hev : (fun x : ℝ => Real.log x) =ᶠ[𝓝 (1 - b ^ 2)] NormedSpace.log := by
    filter_upwards [hball] with x hx
    rw [Metric.mem_ball, dist_eq_norm] at hx
    exact (normedSpaceLog_eq_realLog hx).symm
  have hfderiv_eq :
      fderiv ℝ (fun x : ℝ => Real.log x) (1 - b ^ 2) =
        fderiv ℝ NormedSpace.log (1 - b ^ 2) :=
    hev.fderiv_eq
  have htrace := fderiv_trace_log_apply (ContinuousLinearMap.id ℝ ℝ)
    (fun x y => mul_comm x y) ha (1 : ℝ)
  have hlog1 : fderiv ℝ (fun x : ℝ => Real.log x) (1 - b ^ 2) 1 = (1 - b ^ 2)⁻¹ := by
    rw [hfderiv_eq]
    simpa using htrace
  have hne : 1 - b ^ 2 ≠ 0 := by
    have hsq : b ^ 2 < 1 := by nlinarith [abs_lt.mp hb]
    linarith
  have hphi := InfoGeometry.Modular.ProjectionModularLogitHessian.hasDerivAt_phiMod hne
  refine ⟨hlog1, ?_⟩
  simpa [hlog1, div_eq_mul_inv] using hphi

/-- **Bridge to `ProjectionModularLogitHessian`**:
For `A = ℝ`, `τ = ContinuousLinearMap.id ℝ ℝ`, and `a = 1 - b ^ 2` (`|b| < 1`),
`-fderiv ℝ (fderiv ℝ (fun x : ℝ => Real.log x)) (1 - b ^ 2) 1 1` equals `(1 - b ^ 2)⁻¹ ^ 2`,
matching the squared pullback Hessian factor from `pullback_hessian_factor_cancel`. -/
theorem neg_fderiv_fderiv_realLog_at_one_sub_sq {b : ℝ} (hb : |b| < 1) :
    -fderiv ℝ (fderiv ℝ (fun x : ℝ => Real.log x)) (1 - b ^ 2) 1 1 = (1 - b ^ 2)⁻¹ ^ 2 ∧
      ((1 / (((1 + b) / 2) * (1 - (1 + b) / 2))) * (1 / 2) ^ 2) ^ 2 =
        -fderiv ℝ (fderiv ℝ (fun x : ℝ => Real.log x)) (1 - b ^ 2) 1 1 := by
  have ha : ‖(1 - b ^ 2) - 1‖ < 1 := norm_one_sub_sq_sub_one_lt_one hb
  have hev_fderiv :
      fderiv ℝ (fun x : ℝ => Real.log x) =ᶠ[𝓝 (1 - b ^ 2)] fderiv ℝ NormedSpace.log := by
    have ha_mem : (1 - b ^ 2) ∈ Metric.ball (1 : ℝ) 1 := by
      rwa [Metric.mem_ball, dist_eq_norm]
    have hball : Metric.ball (1 : ℝ) 1 ∈ 𝓝 (1 - b ^ 2) := Metric.isOpen_ball.mem_nhds ha_mem
    filter_upwards [hball] with y hy
    have hy_ball : Metric.ball (1 : ℝ) 1 ∈ 𝓝 y := Metric.isOpen_ball.mem_nhds hy
    have hy_ev : (fun x : ℝ => Real.log x) =ᶠ[𝓝 y] NormedSpace.log := by
      filter_upwards [hy_ball] with z hz
      rw [Metric.mem_ball, dist_eq_norm] at hz
      exact (normedSpaceLog_eq_realLog hz).symm
    exact hy_ev.fderiv_eq
  have h2 := fderiv_fderiv_trace_log_apply (ContinuousLinearMap.id ℝ ℝ)
    (fun x y => mul_comm x y) ha (1 : ℝ) (1 : ℝ)
  have hhess :
      -fderiv ℝ (fderiv ℝ (fun x : ℝ => Real.log x)) (1 - b ^ 2) 1 1 = (1 - b ^ 2)⁻¹ ^ 2 := by
    rw [hev_fderiv.fderiv_eq]
    simpa [sq, Ring.inverse_eq_inv] using congrArg Neg.neg h2
  have hb_bounds := abs_lt.mp hb
  have hcancel := InfoGeometry.Modular.ProjectionModularLogitHessian.pullback_hessian_factor_cancel
    hb_bounds.1 hb_bounds.2
  refine ⟨hhess, ?_⟩
  rw [hcancel, hhess, one_div]

end LogitBridge

end Bridges

end InfoGeometry.Analysis.NoncommBanachLogFrechetHessian
