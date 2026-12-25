/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import InfoGeometry.Analysis.NoncommBanachLogFrechetHessian
import InfoGeometry.OperatorAlgebra.PeirceTowerBKMPetzContraction
import InfoGeometry.OperatorAlgebra.IwasawaWeylConePeirce
import Mathlib.Analysis.Matrix.Normed
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NoncommRing
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

set_option autoImplicit false

/-!
# Fréchet Differential Calculus of Quantum Information Geometry

Complementary noncommutative Fréchet differential calculus over real Banach algebras
`[NormedRing A] [NormedAlgebra ℝ A] [CompleteSpace A] [NormOneClass A]` (and Banach `*`-algebras
`[StarRing A] [ContinuousStar A]`), composing `NoncommBanachLogFrechetHessian`,
`OperatorSiegelModularForms`, `PeirceTowerBKMPetzContraction`, and `IwasawaWeylConePeirce`
without re-proving positive-cone Weyl-gauge / Peirce-tower contraction identities:

1. **Noncommutative Duhamel / Resolvent Fréchet Calculus & Inverse Duality (`ExpLogDuhamelInversion`)**:
   - Exact inverse relation between `duhamelDerivative` (`D_H exp`) and `logFDeriv` (`D_ρ log`):
     `duhamelDerivative (log ρ) ∘L logFDeriv ρ = id` on `‖ρ - 1‖ < 1`, and
     `logFDeriv (exp H) ∘L duhamelDerivative H = id` on `‖H‖ < Real.log 2`.
   - Cyclic trace collapse `τ (duhamelDerivative H X) = τ (exp H * X)` and explicit `2 × 2`
     noncommuting matrix witnesses proving `D_H exp(X) ≠ exp(H) * X` and
     `D_ρ log(ρ̇) ≠ ρ⁻¹ * ρ̇` before trace.
2. **Para-Kähler Primal–Dual Potentials, Bregman Divergence & Symplectic 2-Form**:
   - Unnormalized cone Legendre pair `(conePsi, conePhi)` (`τ(exp H)` and `τ(ρ log ρ - ρ)`),
     proving `fderiv ℝ (conePhi τ) ρ δρ = τ (log ρ * δρ)` with zero Lagrange multiplier/centering,
     and composing with `IwasawaWeylConePeirce` and `PeirceTowerBKMPetzContraction` for Weyl gauge
     invariance and horizontal projection.
   - Normalized Legendre pair `(normPsi, normPhi)` and Bregman relative entropy `bregmanDiv`,
     proving stationarity at the Gibbs state `ρ = (τ (exp Hσ))⁻¹ • exp Hσ` on traceless tangents
     and exact second-derivative symmetry (`gBKM` and `gBKMInv`) with Legendre pullback duality.
   - Mixed second Fréchet derivatives generating `paraMetric` and `paraSymp` (`ω`) via
     `traceLogHessian` and canonical Darboux `(δρ, δH)` symplectic pairing.
3. **Cartan-Slice Collapse, Pure-State `t = 0` Resolvent Pole & Interior Free-Energy Flow**:
   - Commuting Cartan-slice collapse `gBKM τ ρ δ₁ δ₂ = τ (ρ⁻¹ * δ₁ * δ₂)` (classical Fisher–Rao)
     alongside `PeirceTowerBKMPetzContraction`'s pinching monotonicity and diagonal collapse.
   - Pure-state projector `t = 0` resolvent pole (`ρ * ρ = ρ`, `ρ ≠ 1` ⇒ `¬ IsUnit ρ`,
     `1 ≤ ‖1 - ρ‖`, explicit `(ρ + t • 1)⁻¹`, lower bound `|t|⁻¹ ≤ ‖(ρ + t • 1)⁻¹‖`, and
     `Tendsto` blow-up as `t → 0⁺`), contrasted with smooth interior metriplectic free-energy
     gradient flow `F(ρ) = τ (ρ * H') + β⁻¹ * Φ(ρ)` and monotone dissipation `-g_BKM(∇F, ∇F) ≤ 0`.
-/

open MeasureTheory Filter
open scoped Interval Topology RightActions

namespace InfoGeometry.Analysis.QuantumInfoFrechetCalculus

open InfoGeometry.Analysis.NoncommBanachLogFrechetHessian
open InfoGeometry.OperatorAlgebra
open InfoGeometry.ModularForms.OperatorSiegel

section ExpLogDuhamelInversion

variable {A : Type*} [NormedRing A] [NormedAlgebra ℝ A] [CompleteSpace A] [NormOneClass A]

omit [NormedAlgebra ℝ A] [CompleteSpace A] [NormOneClass A] in
private lemma commute_ringInverse_of_isUnit {a b : A} (ha : IsUnit a) (hab : Commute a b) :
    Commute (Ring.inverse a) b := by
  have hL : Ring.inverse a * a = 1 := Ring.inverse_mul_cancel a ha
  have hR : a * Ring.inverse a = 1 := Ring.mul_inverse_cancel a ha
  calc
    Ring.inverse a * b
        = Ring.inverse a * b * (a * Ring.inverse a) := by rw [hR, mul_one]
    _ = Ring.inverse a * (b * a) * Ring.inverse a := by noncomm_ring
    _ = Ring.inverse a * (a * b) * Ring.inverse a := by rw [hab.symm.eq]
    _ = (Ring.inverse a * a) * b * Ring.inverse a := by noncomm_ring
    _ = b * Ring.inverse a := by rw [hL, one_mul]

omit [CompleteSpace A] [NormOneClass A] in
private lemma norm_smul_lt_one_uIcc {x : A} (hx : ‖x‖ < 1) {t : ℝ}
    (ht : t ∈ Set.uIcc (0 : ℝ) 1) : ‖t • x‖ < 1 := by
  rw [Set.uIcc_of_le zero_le_one] at ht
  have ht_abs : |t| ≤ 1 := abs_le.mpr ⟨by linarith [ht.1], ht.2⟩
  calc
    ‖t • x‖ = |t| * ‖x‖ := by rw [norm_smul, Real.norm_eq_abs]
    _ ≤ 1 * ‖x‖ := mul_le_mul_of_nonneg_right ht_abs (norm_nonneg x)
    _ = ‖x‖ := one_mul _
    _ < 1 := hx

omit [NormOneClass A] in
private lemma continuousOn_ringInverse_ball {x : A} (hx : ‖x‖ < 1) :
    ContinuousOn (fun t : ℝ => Ring.inverse (1 + t • x)) (Set.uIcc (0 : ℝ) 1) := by
  intro t ht
  have ht_norm : ‖t • x‖ < 1 := norm_smul_lt_one_uIcc hx ht
  have hContInv : ContinuousAt Ring.inverse (1 + t • x) := by
    simpa [coe_unitOneAdd] using NormedRing.inverse_continuousAt (unitOneAdd ht_norm)
  have hContLine : ContinuousAt (fun s : ℝ => 1 + s • x) t :=
    continuousAt_const.add (continuousAt_id.smul continuousAt_const)
  exact (ContinuousAt.comp (g := Ring.inverse) (f := fun s : ℝ => 1 + s • x)
    hContInv hContLine).continuousWithinAt

omit [NormOneClass A] in
private lemma intervalIntegrable_ringInverse_sq {a : A} (ha : ‖a - 1‖ < 1) :
    IntervalIntegrable
      (fun t : ℝ =>
        Ring.inverse (1 + t • (a - 1)) * Ring.inverse (1 + t • (a - 1)))
      volume 0 1 :=
  ((continuousOn_ringInverse_ball ha).mul (continuousOn_ringInverse_ball ha)).intervalIntegrable

omit [NormOneClass A] in
private lemma intervalIntegrable_logFDeriv {a : A} (ha : ‖a - 1‖ < 1) :
    IntervalIntegrable
      (fun t : ℝ =>
        ContinuousLinearMap.mulLeftRight ℝ A
          (Ring.inverse (1 + t • (a - 1))) (Ring.inverse (1 + t • (a - 1))))
      volume 0 1 := by
  have hseg := continuousOn_ringInverse_ball ha
  have hL : ContinuousOn
      (fun t : ℝ => ContinuousLinearMap.mulLeftRight ℝ A (Ring.inverse (1 + t • (a - 1))))
      (Set.uIcc (0 : ℝ) 1) :=
    (ContinuousLinearMap.mulLeftRight ℝ A).continuous.comp_continuousOn hseg
  exact (ContinuousOn.clm_apply hL hseg).intervalIntegrable

omit [NormOneClass A] in
/-- **Cartan-Slice Collapse of `logFDeriv`**:
When `‖a - 1‖ < 1` and `Commute a h`, the noncommutative Fréchet derivative `logFDeriv a h`
collapses to `Ring.inverse a * h` without taking a trace. -/
theorem logFDeriv_apply_of_commute {a h : A} (ha : ‖a - 1‖ < 1) (hcomm : Commute a h) :
    logFDeriv a h = Ring.inverse a * h := by
  rw [logFDeriv, ContinuousLinearMap.intervalIntegral_apply (intervalIntegrable_logFDeriv ha) h]
  simp only [ContinuousLinearMap.mulLeftRight_apply]
  have hcomm_sub : Commute (a - 1) h := hcomm.sub_left (Commute.one_left h)
  have hPoint :
      Set.EqOn
        (fun t : ℝ => Ring.inverse (1 + t • (a - 1)) * h * Ring.inverse (1 + t • (a - 1)))
        (fun t : ℝ => (Ring.inverse (1 + t • (a - 1)) * Ring.inverse (1 + t • (a - 1))) * h)
        (Set.uIcc (0 : ℝ) 1) := by
    intro t ht
    have ht_norm : ‖t • (a - 1)‖ < 1 := norm_smul_lt_one_uIcc ha ht
    have hu : IsUnit (1 + t • (a - 1)) := isUnit_one_add_of_norm_lt_one ht_norm
    have hc1 : Commute (1 + t • (a - 1)) h :=
      (Commute.one_left h).add_left (hcomm_sub.smul_left t)
    have hc2 : Commute (Ring.inverse (1 + t • (a - 1))) h :=
      commute_ringInverse_of_isUnit hu hc1
    dsimp only
    rw [mul_assoc, ← hc2.eq, ← mul_assoc]
  rw [intervalIntegral.integral_congr hPoint]
  have hR := ((ContinuousLinearMap.mul ℝ A).flip h).intervalIntegral_comp_comm
    (intervalIntegrable_ringInverse_sq ha)
  simp only [ContinuousLinearMap.flip_apply, ContinuousLinearMap.mul_apply'] at hR
  rw [hR, integral_inv_sq_segment ha]

omit [NormOneClass A] in
/-- **Cyclic Trace Collapse of the Noncommutative Duhamel Derivative**:
`τ (duhamelDerivative H X) = τ (NormedSpace.exp H * X)` for any cyclic continuous linear map `τ`. -/
theorem trace_duhamelDerivative_eq {R : Type*}
    [NormedAddCommGroup R] [NormedSpace ℝ R] [CompleteSpace R]
    (τ : A →L[ℝ] R) (hcyc : ∀ x y : A, τ (x * y) = τ (y * x)) (H X : A) :
    τ (duhamelDerivative H X) = τ (NormedSpace.exp H * X) := by
  let +nondep : NormedAlgebra ℚ A := .restrictScalars ℚ ℝ A
  rw [duhamelDerivative_apply_integral]
  have hCont :
      Continuous fun t : ℝ =>
        NormedSpace.exp ((1 - t) • H) * X * NormedSpace.exp (t • H) := by
    fun_prop
  rw [← τ.intervalIntegral_comp_comm (hCont.intervalIntegrable 0 1)]
  have hPoint :
      (∫ t in (0 : ℝ)..1, τ (NormedSpace.exp ((1 - t) • H) * X * NormedSpace.exp (t • H))) =
        ∫ _t in (0 : ℝ)..1, τ (NormedSpace.exp H * X) := by
    refine intervalIntegral.integral_congr fun t _ => ?_
    have hcomm : Commute (t • H) ((1 - t) • H) :=
      ((Commute.refl H).smul_left t).smul_right (1 - t)
    have hsum : t • H + (1 - t) • H = H := by
      rw [← add_smul, add_sub_cancel, one_smul]
    calc
      τ (NormedSpace.exp ((1 - t) • H) * X * NormedSpace.exp (t • H))
          = τ (NormedSpace.exp (t • H) * (NormedSpace.exp ((1 - t) • H) * X)) := hcyc _ _
      _ = τ ((NormedSpace.exp (t • H) * NormedSpace.exp ((1 - t) • H)) * X) := by
            rw [mul_assoc]
      _ = τ (NormedSpace.exp (t • H + (1 - t) • H) * X) := by
            rw [NormedSpace.exp_add_of_commute hcomm]
      _ = τ (NormedSpace.exp H * X) := by rw [hsum]
  rw [hPoint, intervalIntegral.integral_const, sub_zero, one_smul]

omit [NormOneClass A] in
/-- Norm bound `‖exp x - 1‖ ≤ Real.exp ‖x‖ - 1` in any noncommutative real Banach algebra
with `NormOneClass`. -/
theorem norm_exp_sub_one_le (x : A) :
    ‖NormedSpace.exp x - 1‖ ≤ Real.exp ‖x‖ - 1 := by
  let +nondep : NormedAlgebra ℚ A := .restrictScalars ℚ ℝ A
  have hexp_A : NormedSpace.exp x = ∑' n : ℕ, ((n.factorial : ℝ)⁻¹) • x ^ n := by
    rw [NormedSpace.exp_eq_tsum (𝔸 := A) (𝕂 := ℝ)]
  have hexp_R : Real.exp ‖x‖ = ∑' n : ℕ, ((n.factorial : ℝ)⁻¹) * ‖x‖ ^ n := by
    rw [Real.exp_eq_exp_ℝ, NormedSpace.exp_eq_tsum (𝔸 := ℝ) (𝕂 := ℝ)]
    simp [smul_eq_mul]
  have hsum_A : Summable fun n : ℕ => ((n.factorial : ℝ)⁻¹) • x ^ n :=
    NormedSpace.expSeries_summable' x
  have hsum_R : Summable fun n : ℕ => ((n.factorial : ℝ)⁻¹) * ‖x‖ ^ n := by
    simpa [smul_eq_mul] using (NormedSpace.expSeries_summable' (𝕂 := ℝ) ‖x‖)
  have hdiff_A :
      NormedSpace.exp x - 1 = ∑' n : ℕ, ((n + 1).factorial : ℝ)⁻¹ • x ^ (n + 1) := by
    rw [hexp_A, hsum_A.tsum_eq_zero_add]
    simp
  have hdiff_R :
      Real.exp ‖x‖ - 1 = ∑' n : ℕ, ((n + 1).factorial : ℝ)⁻¹ * ‖x‖ ^ (n + 1) := by
    rw [hexp_R, hsum_R.tsum_eq_zero_add]
    simp
  rw [hdiff_A, hdiff_R]
  have hsum_R' : Summable fun n : ℕ => ((n + 1).factorial : ℝ)⁻¹ * ‖x‖ ^ (n + 1) :=
    (summable_nat_add_iff 1).mpr hsum_R
  have hterm_le (n : ℕ) :
      ‖((n + 1).factorial : ℝ)⁻¹ • x ^ (n + 1)‖ ≤
        ((n + 1).factorial : ℝ)⁻¹ * ‖x‖ ^ (n + 1) := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    exact mul_le_mul_of_nonneg_left (norm_pow_le' x (Nat.succ_pos n)) (by positivity)
  have hsum_norm : Summable fun n : ℕ => ‖((n + 1).factorial : ℝ)⁻¹ • x ^ (n + 1)‖ :=
    Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hterm_le hsum_R'
  exact (norm_tsum_le_tsum_norm hsum_norm).trans (hsum_norm.tsum_le_tsum hterm_le hsum_R')

omit [NormOneClass A] in
/-- Whenever `‖x‖ < Real.log 2`, `NormedSpace.exp x` lies strictly inside the unit ball
around `1`: `‖NormedSpace.exp x - 1‖ < 1`. -/
theorem norm_exp_sub_one_lt_one_of_norm_lt_log_two {x : A} (hx : ‖x‖ < Real.log 2) :
    ‖NormedSpace.exp x - 1‖ < 1 := by
  have hlt : Real.exp ‖x‖ < 2 := by
    calc
      Real.exp ‖x‖ < Real.exp (Real.log 2) := Real.exp_lt_exp.mpr hx
      _ = 2 := Real.exp_log (by norm_num)
  linarith [norm_exp_sub_one_le x]

/-- **Noncommutative Inverse Identity on `‖x‖ < Real.log 2`**:
`NormedSpace.log (NormedSpace.exp x) = x` without commutativity assumptions. -/
theorem log_exp_of_norm_lt_log_two {x : A} (hx : ‖x‖ < Real.log 2) :
    NormedSpace.log (NormedSpace.exp x) = x := by
  let +nondep : NormedAlgebra ℚ A := .restrictScalars ℚ ℝ A
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  let R : ℝ := if ‖x‖ = 0 then 2 else (Real.log 2 + ‖x‖) / (2 * ‖x‖)
  have h1_lt_R : 1 < R := by
    by_cases hx0 : ‖x‖ = 0
    · simp [R, hx0]
    · have hx_pos : 0 < ‖x‖ := lt_of_le_of_ne (norm_nonneg x) (Ne.symm hx0)
      have hnum : 2 * ‖x‖ < Real.log 2 + ‖x‖ := by linarith [hx]
      simpa [R, hx0] using (one_lt_div (by positivity : 0 < 2 * ‖x‖)).mpr hnum
  have h0_mem : (0 : ℝ) ∈ Set.Ioo (-R) R := ⟨by linarith, by linarith⟩
  have h1_mem : (1 : ℝ) ∈ Set.Ioo (-R) R := ⟨by linarith, h1_lt_R⟩
  have hbound : ∀ t ∈ Set.Ioo (-R) R, ‖t • x‖ < Real.log 2 := by
    intro t ht
    by_cases hx0 : ‖x‖ = 0
    · simpa [norm_smul, hx0] using hlog2_pos
    · have hx_pos : 0 < ‖x‖ := lt_of_le_of_ne (norm_nonneg x) (Ne.symm hx0)
      have ht_abs : |t| < (Real.log 2 + ‖x‖) / (2 * ‖x‖) := by
        simpa [R, hx0] using abs_lt.mpr ht
      have hr_lt : (Real.log 2 + ‖x‖) / 2 < Real.log 2 := by linarith
      calc
        ‖t • x‖ = |t| * ‖x‖ := by rw [norm_smul, Real.norm_eq_abs]
        _ < ((Real.log 2 + ‖x‖) / (2 * ‖x‖)) * ‖x‖ := mul_lt_mul_of_pos_right ht_abs hx_pos
        _ = (Real.log 2 + ‖x‖) / 2 := by field_simp [hx_pos.ne']
        _ < Real.log 2 := hr_lt
  let g : ℝ → A := fun t => NormedSpace.log (NormedSpace.exp (t • x)) - t • x
  have hg_deriv : ∀ t ∈ Set.Ioo (-R) R, HasDerivAt g 0 t := by
    intro t ht
    have hball : ‖NormedSpace.exp (t • x) - 1‖ < 1 :=
      norm_exp_sub_one_lt_one_of_norm_lt_log_two (hbound t ht)
    have hexp_d : HasDerivAt (fun s : ℝ => NormedSpace.exp (s • x))
        (NormedSpace.exp (t • x) * x) t :=
      (hasStrictDerivAt_exp_smul_const x t).hasDerivAt
    have hlog_d : HasDerivAt (fun s : ℝ => NormedSpace.log (NormedSpace.exp (s • x)))
        (logFDeriv (NormedSpace.exp (t • x)) (NormedSpace.exp (t • x) * x)) t := by
      simpa only [Function.comp_def] using (hasFDerivAt_log_ball hball).comp_hasDerivAt t hexp_d
    have hcomm_x : Commute (NormedSpace.exp (t • x)) x :=
      ((Commute.refl x).smul_left t).exp_left
    have hcomm_prod : Commute (NormedSpace.exp (t • x)) (NormedSpace.exp (t • x) * x) :=
      (Commute.refl _).mul_right hcomm_x
    have hsimp : logFDeriv (NormedSpace.exp (t • x)) (NormedSpace.exp (t • x) * x) = x := by
      rw [logFDeriv_apply_of_commute hball hcomm_prod]
      have hu : IsUnit (NormedSpace.exp (t • x)) := by
        simpa [add_sub_cancel] using isUnit_one_add_of_norm_lt_one hball
      rw [← mul_assoc, Ring.inverse_mul_cancel _ hu, one_mul]
    have hlin : HasDerivAt (fun s : ℝ => s • x) x t := by
      simpa using (hasDerivAt_id t).smul_const x
    have hsub := (hlog_d.sub hlin).congr_deriv (by rw [hsimp, sub_self])
    exact hsub
  have hconst : g 1 = g 0 :=
    isOpen_Ioo.is_const_of_deriv_eq_zero isPreconnected_Ioo
      (fun t ht => (hg_deriv t ht).differentiableAt.differentiableWithinAt)
      (fun t ht => (hg_deriv t ht).deriv) h1_mem h0_mem
  have hg0 : g 0 = 0 := by simp [g, NormedSpace.exp_zero, NormedSpace.log_one]
  have hg1 : NormedSpace.log (NormedSpace.exp x) - x = 0 := by
    simpa [g, hg0] using hconst
  exact sub_eq_zero.mp hg1

/-- **Right Inverse of Noncommutative Exponential/Logarithm Fréchet Derivatives**:
For every `ρ` in the open ball `‖ρ - 1‖ < 1`,
`duhamelDerivative (NormedSpace.log ρ) ∘L logFDeriv ρ = ContinuousLinearMap.id ℝ A`. -/
theorem duhamelDerivative_comp_logFDeriv {ρ : A} (hρ : ‖ρ - 1‖ < 1) :
    (duhamelDerivative (NormedSpace.log ρ)).comp (logFDeriv ρ) = ContinuousLinearMap.id ℝ A := by
  have hev : (fun x : A => NormedSpace.exp (NormedSpace.log x)) =ᶠ[𝓝 ρ] id := by
    have hmem : ρ ∈ Metric.ball (1 : A) 1 := by rwa [Metric.mem_ball, dist_eq_norm]
    filter_upwards [Metric.isOpen_ball.mem_nhds hmem] with x hx
    rw [Metric.mem_ball, dist_eq_norm] at hx
    have h1 := InfoGeometry.Topology.NoncommBanachExpComponent.exp_log_one_add hx
    simpa [add_sub_cancel] using h1
  have hcomp : HasFDerivAt (fun x : A => NormedSpace.exp (NormedSpace.log x))
      ((duhamelDerivative (NormedSpace.log ρ)).comp (logFDeriv ρ)) ρ :=
    (hasFDerivAt_exp_duhamel_bridge (NormedSpace.log ρ)).comp ρ (hasFDerivAt_log_ball hρ)
  have hid : HasFDerivAt (id : A → A) (ContinuousLinearMap.id ℝ A) ρ := hasFDerivAt_id ρ
  exact (hcomp.congr_of_eventuallyEq hev.symm).unique hid

@[simp]
theorem duhamelDerivative_logFDeriv_apply {ρ : A} (hρ : ‖ρ - 1‖ < 1) (δ : A) :
    duhamelDerivative (NormedSpace.log ρ) (logFDeriv ρ δ) = δ :=
  congrArg (fun f : A →L[ℝ] A => f δ) (duhamelDerivative_comp_logFDeriv hρ)

/-- **Left Inverse of Noncommutative Exponential/Logarithm Fréchet Derivatives**:
For every `H` with `‖H‖ < Real.log 2`,
`logFDeriv (NormedSpace.exp H) ∘L duhamelDerivative H = ContinuousLinearMap.id ℝ A`. -/
theorem logFDeriv_comp_duhamelDerivative {H : A} (hH : ‖H‖ < Real.log 2) :
    (logFDeriv (NormedSpace.exp H)).comp (duhamelDerivative H) = ContinuousLinearMap.id ℝ A := by
  have hev : (fun x : A => NormedSpace.log (NormedSpace.exp x)) =ᶠ[𝓝 H] id := by
    have hmem : H ∈ Metric.ball (0 : A) (Real.log 2) := by
      rwa [Metric.mem_ball, dist_zero_right]
    filter_upwards [Metric.isOpen_ball.mem_nhds hmem] with x hx
    rw [Metric.mem_ball, dist_zero_right] at hx
    exact log_exp_of_norm_lt_log_two hx
  have hball : ‖NormedSpace.exp H - 1‖ < 1 := norm_exp_sub_one_lt_one_of_norm_lt_log_two hH
  have hcomp : HasFDerivAt (fun x : A => NormedSpace.log (NormedSpace.exp x))
      ((logFDeriv (NormedSpace.exp H)).comp (duhamelDerivative H)) H :=
    (hasFDerivAt_log_ball hball).comp H (hasFDerivAt_exp_duhamel_bridge H)
  have hid : HasFDerivAt (id : A → A) (ContinuousLinearMap.id ℝ A) H := hasFDerivAt_id H
  exact (hcomp.congr_of_eventuallyEq hev.symm).unique hid

@[simp]
theorem logFDeriv_duhamelDerivative_apply {H : A} (hH : ‖H‖ < Real.log 2) (X : A) :
    logFDeriv (NormedSpace.exp H) (duhamelDerivative H X) = X :=
  congrArg (fun f : A →L[ℝ] A => f X) (logFDeriv_comp_duhamelDerivative hH)

end ExpLogDuhamelInversion

section NoncommDuhamelLogWitnesses

open scoped Matrix.Norms.Operator

private abbrev Mat2R := Matrix (Fin 2) (Fin 2) ℝ

private noncomputable def mat2TraceCLM : Mat2R →L[ℝ] ℝ :=
  LinearMap.toContinuousLinearMap (Matrix.traceLinearMap (Fin 2) ℝ ℝ)

private lemma mat2_norm_e01_smul (c : ℝ) :
    ‖(c • !![(0 : ℝ), 1; 0, 0] : Mat2R)‖ = |c| := by
  rw [norm_smul, Real.norm_eq_abs]
  have h1nn : ‖(!![(0 : ℝ), 1; 0, 0] : Mat2R)‖₊ = 1 := by
    rw [Matrix.linfty_opNNNorm_def]
    simp [Fin.univ_succ]
  have h1 : ‖(!![(0 : ℝ), 1; 0, 0] : Mat2R)‖ = 1 := by
    simpa using congrArg NNReal.toReal h1nn
  rw [h1, mul_one]

/-- **Explicit Noncommutative Duhamel Witness (`D_H exp(X) ≠ exp(H) * X` before trace)**:
In `Matrix (Fin 2) (Fin 2) ℝ` with nilpotent `H = !![0, 1; 0, 0]` and `X = !![1, 0; 0, 0]`,
`[H, X] ≠ 0`, `duhamelDerivative H X = X + (1/2) • H ≠ exp H * X`, while after `Matrix.trace`
they coincide: `Matrix.trace (duhamelDerivative H X) = Matrix.trace (exp H * X)`. -/
theorem duhamelDerivative_strict_noncomm_witness :
    let H : Mat2R := !![0, 1; 0, 0]
    let X : Mat2R := !![1, 0; 0, 0]
    H * X ≠ X * H ∧
      duhamelDerivative H X = X + (1 / 2 : ℝ) • H ∧
      NormedSpace.exp H * X = X ∧
      duhamelDerivative H X ≠ NormedSpace.exp H * X ∧
      Matrix.trace (duhamelDerivative H X) = Matrix.trace (NormedSpace.exp H * X) := by
  intro H X
  have hH2 : H * H = 0 := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [H]
  have hHX : H * X = 0 := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [H, X]
  have hXH : X * H = H := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [H, X]
  have hcomm_ne : H * X ≠ X * H := by
    rw [hHX, hXH]
    intro h0
    have h01 := congrArg (fun M : Mat2R => M 0 1) h0
    simp [H] at h01
  have hexp_smul (s : ℝ) : NormedSpace.exp (s • H) = 1 + s • H := by
    let +nondep : NormedAlgebra ℚ Mat2R := .restrictScalars ℚ ℝ Mat2R
    have hexp_eq : NormedSpace.exp (s • H) = ∑' n : ℕ, ((n.factorial : ℝ)⁻¹) • (s • H) ^ n := by
      rw [NormedSpace.exp_eq_tsum (𝔸 := Mat2R) (𝕂 := ℝ)]
    have hsum : Summable fun n : ℕ => ((n.factorial : ℝ)⁻¹) • (s • H) ^ n :=
      NormedSpace.expSeries_summable' (s • H)
    have htail : ∀ n : ℕ, (s • H) ^ (n + 2) = 0 := by
      intro n
      have h2 : (s • H) ^ 2 = 0 := by
        rw [sq, smul_mul_smul_comm, hH2, smul_zero]
      rw [pow_add, h2, mul_zero]
    rw [hexp_eq, ← hsum.sum_add_tsum_nat_add 2]
    have hzero : (∑' n : ℕ, ((n + 2).factorial : ℝ)⁻¹ • (s • H) ^ (n + 2)) = 0 := by
      have hfun : (fun n : ℕ => ((n + 2).factorial : ℝ)⁻¹ • (s • H) ^ (n + 2)) = fun _ => 0 := by
        funext n
        rw [htail n, smul_zero]
      rw [hfun]
      exact tsum_zero
    rw [hzero, add_zero, Finset.sum_range_succ, Finset.sum_range_one]
    simp
  have hduh : duhamelDerivative H X = X + (1 / 2 : ℝ) • H := by
    rw [duhamelDerivative_apply_integral]
    have hfun :
        (fun t : ℝ => NormedSpace.exp ((1 - t) • H) * X * NormedSpace.exp (t • H)) =
          fun t : ℝ => X + t • H := by
      funext t
      rw [hexp_smul (1 - t), hexp_smul t]
      ext i j
      fin_cases i <;> fin_cases j <;> simp [H, X]
    have hi : (∫ t in (0 : ℝ)..1, (X + t • H)) =
        (∫ _t in (0 : ℝ)..1, X) + ∫ t in (0 : ℝ)..1, t • H :=
      intervalIntegral.integral_add (continuous_const.intervalIntegrable 0 1)
        ((continuous_id.smul continuous_const).intervalIntegrable 0 1)
    calc
      (∫ t in (0 : ℝ)..1, NormedSpace.exp ((1 - t) • H) * X * NormedSpace.exp (t • H))
          = ∫ t in (0 : ℝ)..1, (X + t • H) :=
            intervalIntegral.integral_congr fun t _ => congrFun hfun t
      _ = (∫ _t in (0 : ℝ)..1, X) + ∫ t in (0 : ℝ)..1, t • H := hi
      _ = X + (1 / 2 : ℝ) • H := by
            rw [intervalIntegral.integral_const, sub_zero, one_smul,
              intervalIntegral.integral_smul_const]
            have hit : (∫ t in (0 : ℝ)..1, t) = 1 / 2 := by simp
            rw [hit]
  have hexpX : NormedSpace.exp H * X = X := by
    have h1 := hexp_smul 1
    rw [one_smul] at h1
    rw [h1, add_mul, one_mul, hHX, add_zero]
  have hne : duhamelDerivative H X ≠ NormedSpace.exp H * X := by
    rw [hduh, hexpX]
    intro heq
    have h01 := congrArg (fun M : Mat2R => M 0 1) heq
    simp [H, X] at h01
  have htr : Matrix.trace (duhamelDerivative H X) = Matrix.trace (NormedSpace.exp H * X) :=
    trace_duhamelDerivative_eq mat2TraceCLM (fun a b => Matrix.trace_mul_comm a b) H X
  exact ⟨hcomm_ne, hduh, hexpX, hne, htr⟩

/-- **Explicit Noncommutative `logFDeriv` Witness (`D_ρ log(ρ̇) ≠ ρ⁻¹ * ρ̇` before trace)**:
In `Matrix (Fin 2) (Fin 2) ℝ` with `N = !![0, 1/2; 0, 0]`, `ρ = 1 + N`, and `ρ̇ = !![1, 0; 0, 0]`,
`‖ρ - 1‖ < 1`, `[ρ, ρ̇] ≠ 0`, `logFDeriv ρ ρ̇ = ρ̇ - (1/2) • N ≠ Ring.inverse ρ * ρ̇`,
while `Matrix.trace (logFDeriv ρ ρdot) = Matrix.trace (Ring.inverse ρ * ρdot)`. -/
theorem logFDeriv_strict_noncomm_witness :
    let N : Mat2R := (1 / 2 : ℝ) • !![0, 1; 0, 0]
    let ρ : Mat2R := 1 + N
    let ρdot : Mat2R := !![1, 0; 0, 0]
    ‖ρ - 1‖ < 1 ∧
      ρ * ρdot ≠ ρdot * ρ ∧
      logFDeriv ρ ρdot = ρdot - (1 / 2 : ℝ) • N ∧
      Ring.inverse ρ * ρdot = ρdot ∧
      logFDeriv ρ ρdot ≠ Ring.inverse ρ * ρdot ∧
      Matrix.trace (logFDeriv ρ ρdot) = Matrix.trace (Ring.inverse ρ * ρdot) := by
  intro N ρ ρdot
  have hball : ‖ρ - 1‖ < 1 := by
    change ‖(1 + N) - 1‖ < 1
    rw [add_sub_cancel_left, mat2_norm_e01_smul (1 / 2 : ℝ)]
    norm_num
  have hN2 : N * N = 0 := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [N]
  have hNdot : N * ρdot = 0 := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [N, ρdot]
  have hdotN : ρdot * N = N := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [N, ρdot]
  have hcomm_ne : ρ * ρdot ≠ ρdot * ρ := by
    have h1 : ρ * ρdot = ρdot := by simp [ρ, add_mul, hNdot]
    have h2 : ρdot * ρ = ρdot + N := by simp [ρ, mul_add, hdotN]
    rw [h1, h2]
    intro heq
    have h01 := congrArg (fun M : Mat2R => M 0 1) heq
    simp [N, ρdot] at h01
  have hinv_line (t : ℝ) : Ring.inverse (1 + t • N) = 1 - t • N := by
    let u : Mat2Rˣ :=
      { val := 1 + t • N
        inv := 1 - t • N
        val_inv := by
          ext i j
          fin_cases i <;> fin_cases j <;> simp [N]
        inv_val := by
          ext i j
          fin_cases i <;> fin_cases j <;> simp [N] }
    change Ring.inverse (u : Mat2R) = (u⁻¹ : Mat2Rˣ)
    rw [Ring.inverse_unit]
  have hinvρ : Ring.inverse ρ * ρdot = ρdot := by
    have h1 := hinv_line 1
    rw [one_smul] at h1
    change Ring.inverse (1 + N) * ρdot = ρdot
    rw [h1, sub_mul, one_mul, hNdot, sub_zero]
  have hlog : logFDeriv ρ ρdot = ρdot - (1 / 2 : ℝ) • N := by
    rw [logFDeriv, ContinuousLinearMap.intervalIntegral_apply
      (intervalIntegrable_logFDeriv hball) ρdot]
    simp only [ContinuousLinearMap.mulLeftRight_apply]
    have hsub : ρ - 1 = N := add_sub_cancel_left 1 N
    rw [hsub]
    have hfun :
        (fun t : ℝ => Ring.inverse (1 + t • N) * ρdot * Ring.inverse (1 + t • N)) =
          fun t : ℝ => ρdot - t • N := by
      funext t
      rw [hinv_line t]
      ext i j
      fin_cases i <;> fin_cases j <;> simp [N, ρdot]
    calc
      (∫ t in (0 : ℝ)..1, Ring.inverse (1 + t • N) * ρdot * Ring.inverse (1 + t • N))
          = ∫ t in (0 : ℝ)..1, (ρdot - t • N) :=
            intervalIntegral.integral_congr fun t _ => congrFun hfun t
      _ = (∫ _t in (0 : ℝ)..1, ρdot) - ∫ t in (0 : ℝ)..1, t • N :=
            intervalIntegral.integral_sub ((continuous_const (y := ρdot)).intervalIntegrable 0 1)
              ((continuous_id.smul continuous_const).intervalIntegrable 0 1)
      _ = ρdot - (1 / 2 : ℝ) • N := by
            rw [intervalIntegral.integral_const, sub_zero, one_smul,
              intervalIntegral.integral_smul_const]
            have hit : (∫ t in (0 : ℝ)..1, t) = 1 / 2 := by simp
            rw [hit]
  have hne : logFDeriv ρ ρdot ≠ Ring.inverse ρ * ρdot := by
    rw [hlog, hinvρ]
    intro heq
    have h01 := congrArg (fun M : Mat2R => M 0 1) heq
    simp [N, ρdot] at h01
  have htr : Matrix.trace (logFDeriv ρ ρdot) = Matrix.trace (Ring.inverse ρ * ρdot) :=
    trace_logFDeriv_eq mat2TraceCLM (fun a b => Matrix.trace_mul_comm a b) hball ρdot
  exact ⟨hball, hcomm_ne, hlog, hinvρ, hne, htr⟩

end NoncommDuhamelLogWitnesses

section ParaKahlerPotentialsAndBregman

variable {A : Type*} [NormedRing A] [NormedAlgebra ℝ A] [CompleteSpace A] [NormOneClass A]

/-- Unnormalized cone log-partition potential `Ψ̃(H) = τ (exp H)` on `𝒫₊`. -/
noncomputable def conePsi (τ : A →L[ℝ] ℝ) (H : A) : ℝ :=
  τ (NormedSpace.exp H)

/-- Unnormalized cone negative entropy `Φ̃(ρ̃) = τ (ρ̃ * log ρ̃ - ρ̃)` on `𝒫₊`. -/
noncomputable def conePhi (τ : A →L[ℝ] ℝ) (ρ : A) : ℝ :=
  τ (ρ * NormedSpace.log ρ - ρ)

/-- Normalized cumulant generating / log-partition potential `Ψ(H) = log τ (exp H)`. -/
noncomputable def normPsi (τ : A →L[ℝ] ℝ) (H : A) : ℝ :=
  Real.log (τ (NormedSpace.exp H))

/-- Normalized von Neumann negative entropy `Φ(ρ) = τ (ρ * log ρ)`. -/
noncomputable def normPhi (τ : A →L[ℝ] ℝ) (ρ : A) : ℝ :=
  τ (ρ * NormedSpace.log ρ)

/-- Noncommutative Bregman relative entropy `D(ρ ‖ σ) = Φ(ρ) + Ψ(H_σ) - τ (ρ * H_σ)`. -/
noncomputable def bregmanDiv (τ : A →L[ℝ] ℝ) (ρ Hσ : A) : ℝ :=
  normPhi τ ρ + normPsi τ Hσ - τ (ρ * Hσ)

omit [NormOneClass A] in
/-- **First Fréchet Derivative of `conePsi` (`Ψ̃(H) = τ (exp H)`)**:
`D_H Ψ̃(δH) = τ (exp H * δH)`. -/
theorem hasFDerivAt_conePsi (τ : A →L[ℝ] ℝ)
    (hcyc : ∀ x y : A, τ (x * y) = τ (y * x)) (H : A) :
    HasFDerivAt (conePsi τ) (τ.comp (ContinuousLinearMap.mul ℝ A (NormedSpace.exp H))) H := by
  have hcomp : HasFDerivAt (conePsi τ) (τ.comp (duhamelDerivative H)) H :=
    τ.hasFDerivAt.comp H (hasFDerivAt_exp_duhamel_bridge H)
  have heq : τ.comp (duhamelDerivative H) =
      τ.comp (ContinuousLinearMap.mul ℝ A (NormedSpace.exp H)) := by
    ext X
    exact trace_duhamelDerivative_eq τ hcyc H X
  rwa [heq] at hcomp

omit [NormOneClass A] in
theorem fderiv_conePsi_apply (τ : A →L[ℝ] ℝ)
    (hcyc : ∀ x y : A, τ (x * y) = τ (y * x)) (H δH : A) :
    fderiv ℝ (conePsi τ) H δH = τ (NormedSpace.exp H * δH) := by
  rw [(hasFDerivAt_conePsi τ hcyc H).fderiv]
  rfl

omit [NormOneClass A] in
/-- Key cyclic trace cancellation for `D_ρ(ρ log ρ)`:
`τ (ρ * logFDeriv ρ δρ) = τ δρ` on `‖ρ - 1‖ < 1`. -/
theorem trace_mul_logFDeriv_eq (τ : A →L[ℝ] ℝ)
    (hcyc : ∀ x y : A, τ (x * y) = τ (y * x))
    {ρ : A} (hρ : ‖ρ - 1‖ < 1) (δρ : A) :
    τ (ρ * logFDeriv ρ δρ) = τ δρ := by
  have hu : IsUnit ρ := by
    simpa [add_sub_cancel] using isUnit_one_add_of_norm_lt_one hρ
  have hContApply :
      ContinuousOn
        (fun t : ℝ => Ring.inverse (1 + t • (ρ - 1)) * δρ * Ring.inverse (1 + t • (ρ - 1)))
        (Set.uIcc (0 : ℝ) 1) :=
    ((continuousOn_ringInverse_ball hρ).mul continuousOn_const).mul
      (continuousOn_ringInverse_ball hρ)
  rw [logFDeriv, ContinuousLinearMap.intervalIntegral_apply (intervalIntegrable_logFDeriv hρ) δρ]
  simp only [ContinuousLinearMap.mulLeftRight_apply]
  let L : A →L[ℝ] ℝ := τ.comp (ContinuousLinearMap.mul ℝ A ρ)
  change L (∫ t in (0 : ℝ)..1,
      Ring.inverse (1 + t • (ρ - 1)) * δρ * Ring.inverse (1 + t • (ρ - 1))) = τ δρ
  rw [← L.intervalIntegral_comp_comm hContApply.intervalIntegrable]
  have hPoint :
      Set.EqOn
        (fun t : ℝ => L (Ring.inverse (1 + t • (ρ - 1)) * δρ * Ring.inverse (1 + t • (ρ - 1))))
        (fun t : ℝ =>
          (τ.comp (((ContinuousLinearMap.mul ℝ A).flip δρ).comp
            (ContinuousLinearMap.mul ℝ A ρ)))
            (Ring.inverse (1 + t • (ρ - 1)) * Ring.inverse (1 + t • (ρ - 1))))
        (Set.uIcc (0 : ℝ) 1) := by
    intro t ht
    have ht_norm : ‖t • (ρ - 1)‖ < 1 := norm_smul_lt_one_uIcc hρ ht
    have hut : IsUnit (1 + t • (ρ - 1)) := isUnit_one_add_of_norm_lt_one ht_norm
    have hcomm_sub : Commute ρ (ρ - 1) := (Commute.refl ρ).sub_right (Commute.one_right ρ)
    have hcomm_line : Commute ρ (1 + t • (ρ - 1)) :=
      (Commute.one_right ρ).add_right (hcomm_sub.smul_right t)
    have hcomm_inv : Commute ρ (Ring.inverse (1 + t • (ρ - 1))) :=
      commute_ringInverse_of_isUnit hut hcomm_line.symm |>.symm
    simp only [L, ContinuousLinearMap.comp_apply, ContinuousLinearMap.flip_apply,
      ContinuousLinearMap.mul_apply']
    calc
      τ (ρ * (Ring.inverse (1 + t • (ρ - 1)) * δρ * Ring.inverse (1 + t • (ρ - 1))))
          = τ ((ρ * (Ring.inverse (1 + t • (ρ - 1)) * δρ)) *
              Ring.inverse (1 + t • (ρ - 1))) := by
            congr 1; noncomm_ring
      _ = τ (Ring.inverse (1 + t • (ρ - 1)) *
            (ρ * (Ring.inverse (1 + t • (ρ - 1)) * δρ))) := hcyc _ _
      _ = τ ((Ring.inverse (1 + t • (ρ - 1)) * ρ * Ring.inverse (1 + t • (ρ - 1))) * δρ) := by
            congr 1; noncomm_ring
      _ = τ ((ρ * (Ring.inverse (1 + t • (ρ - 1)) * Ring.inverse (1 + t • (ρ - 1)))) * δρ) := by
            rw [← hcomm_inv.eq]; congr 1; noncomm_ring
  rw [intervalIntegral.integral_congr hPoint]
  rw [(τ.comp (((ContinuousLinearMap.mul ℝ A).flip δρ).comp
      (ContinuousLinearMap.mul ℝ A ρ))).intervalIntegral_comp_comm
    (intervalIntegrable_ringInverse_sq hρ)]
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.flip_apply,
    ContinuousLinearMap.mul_apply']
  rw [integral_inv_sq_segment hρ, Ring.mul_inverse_cancel _ hu, one_mul]

/-- **First Fréchet Derivative of Normalized `normPhi` (`Φ(ρ) = τ (ρ * log ρ)`)**:
`D_ρ Φ(δρ) = τ ((log ρ + 1) * δρ)` on `‖ρ - 1‖ < 1`. -/
theorem hasFDerivAt_normPhi (τ : A →L[ℝ] ℝ)
    (hcyc : ∀ x y : A, τ (x * y) = τ (y * x))
    {ρ : A} (hρ : ‖ρ - 1‖ < 1) :
    HasFDerivAt (normPhi τ)
      (τ.comp (ContinuousLinearMap.mul ℝ A (NormedSpace.log ρ + 1))) ρ := by
  have hmul : HasFDerivAt (fun x : A => x * NormedSpace.log x)
      (((ContinuousLinearMap.mul ℝ A).isBoundedBilinearMap.deriv (ρ, NormedSpace.log ρ)).comp
        ((ContinuousLinearMap.id ℝ A).prod (logFDeriv ρ))) ρ := by
    simpa only [Function.comp_def, ContinuousLinearMap.mul_apply', id_eq] using
      ((ContinuousLinearMap.mul ℝ A).isBoundedBilinearMap.hasFDerivAt
        (ρ, NormedSpace.log ρ)).comp ρ ((hasFDerivAt_id ρ).prodMk (hasFDerivAt_log_ball hρ))
  have hcomp := τ.hasFDerivAt.comp ρ hmul
  have heq :
      τ.comp (((ContinuousLinearMap.mul ℝ A).isBoundedBilinearMap.deriv (ρ, NormedSpace.log ρ)).comp
          ((ContinuousLinearMap.id ℝ A).prod (logFDeriv ρ))) =
        τ.comp (ContinuousLinearMap.mul ℝ A (NormedSpace.log ρ + 1)) := by
    ext δρ
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply,
      ContinuousLinearMap.id_apply, IsBoundedBilinearMap.deriv_apply,
      ContinuousLinearMap.mul_apply']
    rw [τ.map_add, trace_mul_logFDeriv_eq τ hcyc hρ δρ, hcyc δρ (NormedSpace.log ρ),
      add_mul, one_mul, τ.map_add, add_comm]
  rwa [heq] at hcomp

theorem fderiv_normPhi_apply (τ : A →L[ℝ] ℝ)
    (hcyc : ∀ x y : A, τ (x * y) = τ (y * x))
    {ρ : A} (hρ : ‖ρ - 1‖ < 1) (δρ : A) :
    fderiv ℝ (normPhi τ) ρ δρ = τ ((NormedSpace.log ρ + 1) * δρ) := by
  rw [(hasFDerivAt_normPhi τ hcyc hρ).fderiv]
  rfl

/-- **First Fréchet Derivative of Unnormalized Cone `conePhi` (`Φ̃(ρ̃) = τ (ρ̃ * log ρ̃ - ρ̃)`)**:
`D_{ρ̃} Φ̃(δρ̃) = τ (log ρ̃ * δρ̃)` directly with zero Lagrange multiplier / centering. -/
theorem hasFDerivAt_conePhi (τ : A →L[ℝ] ℝ)
    (hcyc : ∀ x y : A, τ (x * y) = τ (y * x))
    {ρ : A} (hρ : ‖ρ - 1‖ < 1) :
    HasFDerivAt (conePhi τ)
      (τ.comp (ContinuousLinearMap.mul ℝ A (NormedSpace.log ρ))) ρ := by
  have hsub := (hasFDerivAt_normPhi τ hcyc hρ).sub (τ.hasFDerivAt.comp ρ (hasFDerivAt_id ρ))
  have heq :
      τ.comp (ContinuousLinearMap.mul ℝ A (NormedSpace.log ρ + 1)) -
          τ.comp (ContinuousLinearMap.id ℝ A) =
        τ.comp (ContinuousLinearMap.mul ℝ A (NormedSpace.log ρ)) := by
    ext δρ
    simp only [sub_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.mul_apply', ContinuousLinearMap.id_apply]
    rw [add_mul, one_mul, τ.map_add, add_sub_cancel_right]
  rw [heq] at hsub
  convert hsub using 1
  ext x
  simp [normPhi, conePhi, τ.map_sub]

theorem fderiv_conePhi_apply (τ : A →L[ℝ] ℝ)
    (hcyc : ∀ x y : A, τ (x * y) = τ (y * x))
    {ρ : A} (hρ : ‖ρ - 1‖ < 1) (δρ : A) :
    fderiv ℝ (conePhi τ) ρ δρ = τ (NormedSpace.log ρ * δρ) := by
  rw [(hasFDerivAt_conePhi τ hcyc hρ).fderiv]
  rfl

/-- At `ρ̃ = exp H` (`‖H‖ < Real.log 2`), the unnormalized cone Fréchet derivative equals
`τ (H * δρ̃)` with zero centering or Lagrange multiplier. -/
theorem fderiv_conePhi_exp_apply (τ : A →L[ℝ] ℝ)
    (hcyc : ∀ x y : A, τ (x * y) = τ (y * x))
    {H : A} (hH : ‖H‖ < Real.log 2) (δρ : A) :
    fderiv ℝ (conePhi τ) (NormedSpace.exp H) δρ = τ (H * δρ) := by
  rw [fderiv_conePhi_apply τ hcyc (norm_exp_sub_one_lt_one_of_norm_lt_log_two hH),
    log_exp_of_norm_lt_log_two hH]

omit [NormOneClass A] in
/-- **First Fréchet Derivative of Normalized `normPsi` (`Ψ(H) = log τ (exp H)`)**:
`D_H Ψ(δH) = (τ (exp H))⁻¹ * τ (exp H * δH)` whenever `τ (exp H) ≠ 0`. -/
theorem hasFDerivAt_normPsi (τ : A →L[ℝ] ℝ)
    (hcyc : ∀ x y : A, τ (x * y) = τ (y * x))
    {H : A} (hne : τ (NormedSpace.exp H) ≠ 0) :
    HasFDerivAt (normPsi τ)
      ((τ (NormedSpace.exp H))⁻¹ •
        τ.comp (ContinuousLinearMap.mul ℝ A (NormedSpace.exp H))) H := by
  have hlog : HasDerivAt Real.log (τ (NormedSpace.exp H))⁻¹ (τ (NormedSpace.exp H)) :=
    Real.hasDerivAt_log hne
  have hcomp := hlog.comp_hasFDerivAt H (hasFDerivAt_conePsi τ hcyc H)
  exact hcomp

omit [NormOneClass A] in
theorem fderiv_normPsi_apply (τ : A →L[ℝ] ℝ)
    (hcyc : ∀ x y : A, τ (x * y) = τ (y * x))
    {H : A} (hne : τ (NormedSpace.exp H) ≠ 0) (δH : A) :
    fderiv ℝ (normPsi τ) H δH = (τ (NormedSpace.exp H))⁻¹ * τ (NormedSpace.exp H * δH) := by
  rw [(hasFDerivAt_normPsi τ hcyc hne).fderiv]
  simp only [smul_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.mul_apply',
    smul_eq_mul]

/-- **First Fréchet Derivative of Bregman Relative Entropy `x ↦ D(x ‖ σ)`**:
`D_ρ D(ρ ‖ σ)(δρ) = τ ((log ρ + 1 - Hσ) * δρ)` on `‖ρ - 1‖ < 1`. -/
theorem hasFDerivAt_bregmanDiv_left (τ : A →L[ℝ] ℝ)
    (hcyc : ∀ x y : A, τ (x * y) = τ (y * x))
    {ρ : A} (hρ : ‖ρ - 1‖ < 1) (Hσ : A) :
    HasFDerivAt (fun x : A => bregmanDiv τ x Hσ)
      (τ.comp (ContinuousLinearMap.mul ℝ A (NormedSpace.log ρ + 1 - Hσ))) ρ := by
  have h1 := (hasFDerivAt_normPhi τ hcyc hρ).add_const (normPsi τ Hσ)
  have hlin : HasFDerivAt (fun x : A => τ (x * Hσ))
      (τ.comp ((ContinuousLinearMap.mul ℝ A).flip Hσ)) ρ :=
    (τ.comp ((ContinuousLinearMap.mul ℝ A).flip Hσ)).hasFDerivAt
  have hsub := h1.sub hlin
  have heq :
      τ.comp (ContinuousLinearMap.mul ℝ A (NormedSpace.log ρ + 1)) -
          τ.comp ((ContinuousLinearMap.mul ℝ A).flip Hσ) =
        τ.comp (ContinuousLinearMap.mul ℝ A (NormedSpace.log ρ + 1 - Hσ)) := by
    ext δρ
    simp only [sub_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.mul_apply', ContinuousLinearMap.flip_apply, map_sub,
      hcyc δρ Hσ]
  rw [heq] at hsub
  exact hsub

omit [NormOneClass A] in
/-- **Gibbs Normalization Identity**:
`exp (Hσ - (log τ (exp Hσ)) • 1) = (τ (exp Hσ))⁻¹ • exp Hσ` whenever `0 < τ (exp Hσ)`. -/
theorem exp_sub_normPsi_eq_gibbs (τ : A →L[ℝ] ℝ)
    {Hσ : A} (hpos : 0 < τ (NormedSpace.exp Hσ)) :
    NormedSpace.exp (Hσ - normPsi τ Hσ • (1 : A)) =
      (τ (NormedSpace.exp Hσ))⁻¹ • NormedSpace.exp Hσ := by
  let +nondep : NormedAlgebra ℚ A := .restrictScalars ℚ ℝ A
  have hcomm : Commute Hσ (-(normPsi τ Hσ • (1 : A))) :=
    (Commute.one_right Hσ).smul_right (normPsi τ Hσ) |>.neg_right
  have hscalar : NormedSpace.exp (-(normPsi τ Hσ • (1 : A))) =
      (Real.exp (-normPsi τ Hσ)) • (1 : A) := by
    rw [← neg_smul, ← Algebra.algebraMap_eq_smul_one (R := ℝ) (A := A),
      ← NormedSpace.algebraMap_exp_comm (𝔸 := A) (-normPsi τ Hσ),
      ← Real.exp_eq_exp_ℝ, Algebra.algebraMap_eq_smul_one (R := ℝ) (A := A)]
  rw [sub_eq_add_neg, NormedSpace.exp_add_of_commute hcomm, hscalar, mul_smul_comm, mul_one,
    normPsi, Real.exp_neg, Real.exp_log hpos]

/-- **Bregman Divergence Stationarity at the Gibbs State**:
At `ρ = (τ (exp Hσ))⁻¹ • exp Hσ` (with `‖Hσ - normPsi τ Hσ • 1‖ < Real.log 2`),
1. For every traceless tangent `δρ` (`τ δρ = 0`), `fderiv ℝ (fun x => bregmanDiv τ x Hσ) ρ δρ = 0`;
2. The dual derivative `fderiv ℝ (fun H => bregmanDiv τ ρ H) Hσ δH` vanishes identically for all `δH`. -/
theorem bregmanDiv_stationary_at_gibbs (τ : A →L[ℝ] ℝ)
    (hcyc : ∀ x y : A, τ (x * y) = τ (y * x))
    {Hσ : A} (hpos : 0 < τ (NormedSpace.exp Hσ))
    (hsmall : ‖Hσ - normPsi τ Hσ • (1 : A)‖ < Real.log 2) :
    let ρ := (τ (NormedSpace.exp Hσ))⁻¹ • NormedSpace.exp Hσ
    (∀ δρ : A, τ δρ = 0 → fderiv ℝ (fun x => bregmanDiv τ x Hσ) ρ δρ = 0) ∧
      (∀ δH : A, fderiv ℝ (fun H => bregmanDiv τ ρ H) Hσ δH = 0) := by
  intro ρ
  have hρ_eq : ρ = NormedSpace.exp (Hσ - normPsi τ Hσ • (1 : A)) :=
    (exp_sub_normPsi_eq_gibbs τ hpos).symm
  have hball : ‖ρ - 1‖ < 1 := by
    rw [hρ_eq]
    exact norm_exp_sub_one_lt_one_of_norm_lt_log_two hsmall
  have hlog : NormedSpace.log ρ = Hσ - normPsi τ Hσ • (1 : A) := by
    rw [hρ_eq]
    exact log_exp_of_norm_lt_log_two hsmall
  refine ⟨?_, ?_⟩
  · intro δρ htr
    rw [(hasFDerivAt_bregmanDiv_left τ hcyc hball Hσ).fderiv]
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.mul_apply', hlog]
    have halg : (Hσ - normPsi τ Hσ • (1 : A) + 1 - Hσ) * δρ =
        (1 - normPsi τ Hσ) • δρ := by
      rw [sub_smul, one_smul]
      simp only [sub_mul, add_mul, one_mul, smul_mul_assoc]
      abel
    rw [halg, τ.map_smul, htr, smul_zero]
  · intro δH
    have hD_psi := hasFDerivAt_normPsi τ hcyc hpos.ne'
    have hD_lin : HasFDerivAt (fun H : A => τ (ρ * H))
        (τ.comp (ContinuousLinearMap.mul ℝ A ρ)) Hσ :=
      (τ.comp (ContinuousLinearMap.mul ℝ A ρ)).hasFDerivAt
    have hD_sub : HasFDerivAt (fun H : A => bregmanDiv τ ρ H)
        ((τ (NormedSpace.exp Hσ))⁻¹ •
          τ.comp (ContinuousLinearMap.mul ℝ A (NormedSpace.exp Hσ)) -
          τ.comp (ContinuousLinearMap.mul ℝ A ρ)) Hσ :=
      (hD_psi.const_add (normPhi τ ρ)).sub hD_lin
    rw [hD_sub.fderiv]
    simp only [sub_apply, smul_apply,
      ContinuousLinearMap.comp_apply, ContinuousLinearMap.mul_apply', smul_eq_mul, ρ]
    rw [smul_mul_assoc, τ.map_smul, smul_eq_mul, sub_self]

/-- **Noncommutative BKM Metric Tensor (`g_BKM`)**:
Second Fréchet derivative of `Φ(ρ) = τ (ρ * log ρ)`, sending `(δ₁, δ₂)` to `τ (logFDeriv ρ δ₁ * δ₂)`. -/
noncomputable def gBKM (τ : A →L[ℝ] ℝ) (ρ : A) : A →L[ℝ] (A →L[ℝ] ℝ) :=
  ((ContinuousLinearMap.compL ℝ A A ℝ τ).comp (ContinuousLinearMap.mul ℝ A)).comp (logFDeriv ρ)

omit [CompleteSpace A] [NormOneClass A] in
@[simp]
theorem gBKM_apply (τ : A →L[ℝ] ℝ) (ρ δ₁ δ₂ : A) :
    gBKM τ ρ δ₁ δ₂ = τ (logFDeriv ρ δ₁ * δ₂) := by
  simp only [gBKM, ContinuousLinearMap.comp_apply, ContinuousLinearMap.compL_apply,
    ContinuousLinearMap.mul_apply']

omit [NormOneClass A] in
/-- Symmetry of `gBKM`: `gBKM τ ρ δ₁ δ₂ = gBKM τ ρ δ₂ δ₁` on `‖ρ - 1‖ < 1`. -/
theorem gBKM_symm (τ : A →L[ℝ] ℝ) (hcyc : ∀ x y : A, τ (x * y) = τ (y * x))
    {ρ : A} (hρ : ‖ρ - 1‖ < 1) (δ₁ δ₂ : A) :
    gBKM τ ρ δ₁ δ₂ = gBKM τ ρ δ₂ δ₁ := by
  simp only [gBKM_apply]
  have hCont (X Y : A) :
      ContinuousOn
        (fun t : ℝ => Ring.inverse (1 + t • (ρ - 1)) * X * Ring.inverse (1 + t • (ρ - 1)) * Y)
        (Set.uIcc (0 : ℝ) 1) :=
    (((continuousOn_ringInverse_ball hρ).mul continuousOn_const).mul
      (continuousOn_ringInverse_ball hρ)).mul continuousOn_const
  have hEval (X Y : A) :
      τ (logFDeriv ρ X * Y) =
        ∫ t in (0 : ℝ)..1,
          τ (Ring.inverse (1 + t • (ρ - 1)) * X * Ring.inverse (1 + t • (ρ - 1)) * Y) := by
    rw [logFDeriv, ContinuousLinearMap.intervalIntegral_apply (intervalIntegrable_logFDeriv hρ) X]
    simp only [ContinuousLinearMap.mulLeftRight_apply]
    let L : A →L[ℝ] ℝ := τ.comp ((ContinuousLinearMap.mul ℝ A).flip Y)
    have hInt :
        IntervalIntegrable
          (fun t : ℝ => Ring.inverse (1 + t • (ρ - 1)) * X * Ring.inverse (1 + t • (ρ - 1)))
          volume 0 1 :=
      (((continuousOn_ringInverse_ball hρ).mul continuousOn_const).mul
        (continuousOn_ringInverse_ball hρ)).intervalIntegrable
    have hL := L.intervalIntegral_comp_comm hInt
    simp only [L, ContinuousLinearMap.comp_apply, ContinuousLinearMap.flip_apply,
      ContinuousLinearMap.mul_apply'] at hL
    exact hL.symm
  rw [hEval δ₁ δ₂, hEval δ₂ δ₁]
  refine intervalIntegral.integral_congr fun t _ => ?_
  calc
    τ (Ring.inverse (1 + t • (ρ - 1)) * δ₁ * Ring.inverse (1 + t • (ρ - 1)) * δ₂)
        = τ ((Ring.inverse (1 + t • (ρ - 1)) * δ₁) * (Ring.inverse (1 + t • (ρ - 1)) * δ₂)) := by
          congr 1; noncomm_ring
    _ = τ ((Ring.inverse (1 + t • (ρ - 1)) * δ₂) * (Ring.inverse (1 + t • (ρ - 1)) * δ₁)) :=
          hcyc _ _
    _ = τ (Ring.inverse (1 + t • (ρ - 1)) * δ₂ * Ring.inverse (1 + t • (ρ - 1)) * δ₁) := by
          congr 1; noncomm_ring

/-- **Second Fréchet Derivative Theorem for `normPhi` (`Φ(ρ) = τ (ρ * log ρ)`)**:
On `‖ρ - 1‖ < 1`, `HasFDerivAt (fderiv ℝ (normPhi τ)) (gBKM τ ρ) ρ`. -/
theorem hasFDerivAt_fderiv_normPhi (τ : A →L[ℝ] ℝ)
    (hcyc : ∀ x y : A, τ (x * y) = τ (y * x))
    {ρ : A} (hρ : ‖ρ - 1‖ < 1) :
    HasFDerivAt (fderiv ℝ (normPhi τ)) (gBKM τ ρ) ρ := by
  let L : A →L[ℝ] (A →L[ℝ] ℝ) :=
    (ContinuousLinearMap.compL ℝ A A ℝ τ).comp (ContinuousLinearMap.mul ℝ A)
  have hlog1 : HasFDerivAt (fun x : A => NormedSpace.log x + 1) (logFDeriv ρ) ρ :=
    (hasFDerivAt_log_ball hρ).add_const 1
  have hcomp : HasFDerivAt (fun x : A => L (NormedSpace.log x + 1)) (L.comp (logFDeriv ρ)) ρ :=
    L.hasFDerivAt.comp ρ hlog1
  refine hcomp.congr_of_eventuallyEq ?_
  have hmem : ρ ∈ Metric.ball (1 : A) 1 := by rwa [Metric.mem_ball, dist_eq_norm]
  filter_upwards [Metric.isOpen_ball.mem_nhds hmem] with x hx
  rw [Metric.mem_ball, dist_eq_norm] at hx
  exact (hasFDerivAt_normPhi τ hcyc hx).fderiv

theorem fderiv_fderiv_normPhi_apply (τ : A →L[ℝ] ℝ)
    (hcyc : ∀ x y : A, τ (x * y) = τ (y * x))
    {ρ : A} (hρ : ‖ρ - 1‖ < 1) (δ₁ δ₂ : A) :
    fderiv ℝ (fderiv ℝ (normPhi τ)) ρ δ₁ δ₂ = gBKM τ ρ δ₁ δ₂ := by
  rw [(hasFDerivAt_fderiv_normPhi τ hcyc hρ).fderiv]

/-- **Dual Duhamel Covariance Tensor (`g_BKM⁻¹`)**:
Second Fréchet derivative of `Ψ̃(H) = τ (exp H)`, sending `(A₁, A₂)` to
`τ (duhamelDerivative H A₁ * A₂) = ∫₀¹ τ (exp ((1 - t) • H) * A₁ * exp (t • H) * A₂) dt`. -/
noncomputable def gBKMInv (τ : A →L[ℝ] ℝ) (H : A) : A →L[ℝ] (A →L[ℝ] ℝ) :=
  ((ContinuousLinearMap.compL ℝ A A ℝ τ).comp (ContinuousLinearMap.mul ℝ A)).comp
    (duhamelDerivative H)

omit [CompleteSpace A] [NormOneClass A] in
@[simp]
theorem gBKMInv_apply (τ : A →L[ℝ] ℝ) (H A₁ A₂ : A) :
    gBKMInv τ H A₁ A₂ = τ (duhamelDerivative H A₁ * A₂) := by
  simp only [gBKMInv, ContinuousLinearMap.comp_apply, ContinuousLinearMap.compL_apply,
    ContinuousLinearMap.mul_apply']

omit [NormOneClass A] in
theorem gBKMInv_eq_integral (τ : A →L[ℝ] ℝ) (H A₁ A₂ : A) :
    gBKMInv τ H A₁ A₂ =
      ∫ t in (0 : ℝ)..1,
        τ (NormedSpace.exp ((1 - t) • H) * A₁ * NormedSpace.exp (t • H) * A₂) := by
  let +nondep : NormedAlgebra ℚ A := .restrictScalars ℚ ℝ A
  rw [gBKMInv_apply, duhamelDerivative_apply_integral]
  have hCont :
      Continuous fun t : ℝ =>
        NormedSpace.exp ((1 - t) • H) * A₁ * NormedSpace.exp (t • H) := by
    fun_prop
  let L : A →L[ℝ] ℝ := τ.comp ((ContinuousLinearMap.mul ℝ A).flip A₂)
  have hInt :
      IntervalIntegrable
        (fun t : ℝ => NormedSpace.exp ((1 - t) • H) * A₁ * NormedSpace.exp (t • H))
        volume 0 1 :=
    hCont.intervalIntegrable 0 1
  have hL := L.intervalIntegral_comp_comm hInt
  simp only [L, ContinuousLinearMap.comp_apply, ContinuousLinearMap.flip_apply,
    ContinuousLinearMap.mul_apply'] at hL
  exact hL.symm

omit [NormOneClass A] in
/-- Symmetry of `gBKMInv`: `gBKMInv τ H A₁ A₂ = gBKMInv τ H A₂ A₁`. -/
theorem gBKMInv_symm (τ : A →L[ℝ] ℝ) (hcyc : ∀ x y : A, τ (x * y) = τ (y * x))
    (H A₁ A₂ : A) :
    gBKMInv τ H A₁ A₂ = gBKMInv τ H A₂ A₁ := by
  rw [gBKMInv_eq_integral, gBKMInv_eq_integral]
  have href :
      (∫ t in (0 : ℝ)..1,
        τ (NormedSpace.exp ((1 - t) • H) * A₂ * NormedSpace.exp (t • H) * A₁)) =
      ∫ t in (0 : ℝ)..1,
        τ (NormedSpace.exp (t • H) * A₂ * NormedSpace.exp ((1 - t) • H) * A₁) := by
    simpa only [sub_sub_cancel, sub_self, sub_zero] using
      (intervalIntegral.integral_comp_sub_left
        (f := fun t : ℝ =>
          τ (NormedSpace.exp (t • H) * A₂ * NormedSpace.exp ((1 - t) • H) * A₁))
        (a := (0 : ℝ)) (b := 1) 1)
  rw [href]
  refine intervalIntegral.integral_congr fun t _ => ?_
  calc
    τ (NormedSpace.exp ((1 - t) • H) * A₁ * NormedSpace.exp (t • H) * A₂)
        = τ ((NormedSpace.exp ((1 - t) • H) * A₁) * (NormedSpace.exp (t • H) * A₂)) := by
          congr 1; noncomm_ring
    _ = τ ((NormedSpace.exp (t • H) * A₂) * (NormedSpace.exp ((1 - t) • H) * A₁)) := hcyc _ _
    _ = τ (NormedSpace.exp (t • H) * A₂ * NormedSpace.exp ((1 - t) • H) * A₁) := by
          congr 1; noncomm_ring

omit [NormOneClass A] in
/-- **Second Fréchet Derivative Theorem for `conePsi` (`Ψ̃(H) = τ (exp H)`)**:
`HasFDerivAt (fderiv ℝ (conePsi τ)) (gBKMInv τ H) H`. -/
theorem hasFDerivAt_fderiv_conePsi (τ : A →L[ℝ] ℝ)
    (hcyc : ∀ x y : A, τ (x * y) = τ (y * x)) (H : A) :
    HasFDerivAt (fderiv ℝ (conePsi τ)) (gBKMInv τ H) H := by
  let L : A →L[ℝ] (A →L[ℝ] ℝ) :=
    (ContinuousLinearMap.compL ℝ A A ℝ τ).comp (ContinuousLinearMap.mul ℝ A)
  have hcomp : HasFDerivAt (fun x : A => L (NormedSpace.exp x))
      (L.comp (duhamelDerivative H)) H :=
    L.hasFDerivAt.comp H (hasFDerivAt_exp_duhamel_bridge H)
  refine hcomp.congr_of_eventuallyEq (Filter.Eventually.of_forall fun x => ?_)
  exact (hasFDerivAt_conePsi τ hcyc x).fderiv

omit [NormOneClass A] in
theorem fderiv_fderiv_conePsi_apply (τ : A →L[ℝ] ℝ)
    (hcyc : ∀ x y : A, τ (x * y) = τ (y * x)) (H A₁ A₂ : A) :
    fderiv ℝ (fderiv ℝ (conePsi τ)) H A₁ A₂ = gBKMInv τ H A₁ A₂ := by
  rw [(hasFDerivAt_fderiv_conePsi τ hcyc H).fderiv]

/-- **Exact `g_BKM` / `g_BKM⁻¹` Legendre Pullback Duality**:
1. Along `H ↦ exp H` (`‖H‖ < Real.log 2`), `gBKM` pulls back to `gBKMInv`.
2. Along `ρ ↦ log ρ` (`‖ρ - 1‖ < 1`), `gBKMInv` pulls back to `gBKM`.
3. Cross-duality pairings evaluate identically to `τ (A₁ * δ₂)` and `τ (δ₁ * A₂)`. -/
theorem gBKM_gBKMInv_legendre_duality (τ : A →L[ℝ] ℝ)
    (hcyc : ∀ x y : A, τ (x * y) = τ (y * x)) :
    (∀ {H : A}, ‖H‖ < Real.log 2 → ∀ A₁ A₂ : A,
      gBKM τ (NormedSpace.exp H) (duhamelDerivative H A₁) (duhamelDerivative H A₂) =
        gBKMInv τ H A₁ A₂) ∧
    (∀ {ρ : A}, ‖ρ - 1‖ < 1 → ∀ δ₁ δ₂ : A,
      gBKMInv τ (NormedSpace.log ρ) (logFDeriv ρ δ₁) (logFDeriv ρ δ₂) =
        gBKM τ ρ δ₁ δ₂) ∧
    (∀ {H : A}, ‖H‖ < Real.log 2 → ∀ A₁ δ₂ : A,
      gBKM τ (NormedSpace.exp H) (duhamelDerivative H A₁) δ₂ = τ (A₁ * δ₂)) ∧
    (∀ {ρ : A}, ‖ρ - 1‖ < 1 → ∀ δ₁ A₂ : A,
      gBKMInv τ (NormedSpace.log ρ) (logFDeriv ρ δ₁) A₂ = τ (δ₁ * A₂)) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro H hH A₁ A₂
    rw [gBKM_apply, logFDeriv_duhamelDerivative_apply hH A₁, hcyc, ← gBKMInv_apply,
      gBKMInv_symm τ hcyc H A₂ A₁]
  · intro ρ hρ δ₁ δ₂
    rw [gBKMInv_apply, duhamelDerivative_logFDeriv_apply hρ δ₁, hcyc, ← gBKM_apply,
      gBKM_symm τ hcyc hρ δ₂ δ₁]
  · intro H hH A₁ δ₂
    rw [gBKM_apply, logFDeriv_duhamelDerivative_apply hH A₁]
  · intro ρ hρ δ₁ A₂
    rw [gBKMInv_apply, duhamelDerivative_logFDeriv_apply hρ δ₁]

omit [NormOneClass A] in
/-- **Second Fréchet Derivative of Normalized `normPsi` (`Ψ(H) = log τ (exp H)`)**:
Equals the centered Duhamel covariance `(τ (exp H))⁻¹ * gBKMInv τ H A₁ A₂ - (τ (exp H))⁻² * τ (exp H * A₁) * τ (exp H * A₂)`. -/
theorem hasFDerivAt_fderiv_normPsi (τ : A →L[ℝ] ℝ)
    (hcyc : ∀ x y : A, τ (x * y) = τ (y * x))
    {H : A} (hpos : 0 < τ (NormedSpace.exp H)) :
    let z := τ (NormedSpace.exp H)
    HasFDerivAt (fderiv ℝ (normPsi τ))
      (z⁻¹ • gBKMInv τ H -
        (z ^ 2)⁻¹ • ((ContinuousLinearMap.smulRight
          (τ.comp (ContinuousLinearMap.mul ℝ A (NormedSpace.exp H)))
          (τ.comp (ContinuousLinearMap.mul ℝ A (NormedSpace.exp H)))))) H := by
  intro z
  have hcont : Continuous fun x : A => τ (NormedSpace.exp x) := by
    let +nondep : NormedAlgebra ℚ A := .restrictScalars ℚ ℝ A
    exact τ.continuous.comp (NormedSpace.exp_continuous (𝔸 := A))
  have hne : ∀ᶠ x in 𝓝 H, τ (NormedSpace.exp x) ≠ 0 :=
    hcont.continuousAt.eventually_ne hpos.ne'
  let invTau : A → ℝ := fun x => (τ (NormedSpace.exp x))⁻¹
  let dTau : A → (A →L[ℝ] ℝ) := fun x =>
    τ.comp (ContinuousLinearMap.mul ℝ A (NormedSpace.exp x))
  have h_invTau : HasFDerivAt invTau
      ((-(z ^ 2)⁻¹) • τ.comp (ContinuousLinearMap.mul ℝ A (NormedSpace.exp H))) H := by
    have hinv := (hasDerivAt_inv hpos.ne').comp_hasFDerivAt H (hasFDerivAt_conePsi τ hcyc H)
    simpa only [Function.comp_def, invTau, conePsi, z] using hinv
  have h_dTau : HasFDerivAt dTau (gBKMInv τ H) H := by
    let L : A →L[ℝ] (A →L[ℝ] ℝ) :=
      (ContinuousLinearMap.compL ℝ A A ℝ τ).comp (ContinuousLinearMap.mul ℝ A)
    have hcomp : HasFDerivAt (fun x : A => L (NormedSpace.exp x))
        (L.comp (duhamelDerivative H)) H :=
      L.hasFDerivAt.comp H (hasFDerivAt_exp_duhamel_bridge H)
    exact hcomp
  have hprod := h_invTau.smul h_dTau
  have hderiv_eq :
      (invTau H • gBKMInv τ H +
        (-(z ^ 2)⁻¹ • τ.comp (ContinuousLinearMap.mul ℝ A (NormedSpace.exp H))).smulRight
          (dTau H)) =
        z⁻¹ • gBKMInv τ H -
          (z ^ 2)⁻¹ • (ContinuousLinearMap.smulRight
            (τ.comp (ContinuousLinearMap.mul ℝ A (NormedSpace.exp H)))
            (τ.comp (ContinuousLinearMap.mul ℝ A (NormedSpace.exp H)))) := by
    ext A₁ A₂
    simp [invTau, dTau, z, sub_eq_add_neg, neg_mul, mul_assoc]
  rw [hderiv_eq] at hprod
  refine hprod.congr_of_eventuallyEq ?_
  filter_upwards [hne] with x hx
  exact (hasFDerivAt_normPsi τ hcyc hx).fderiv

/-- **Para-Kähler Mixed Second-Derivative Metric & Symplectic 2-Form**:
Generated by `traceLogHessian` (second Fréchet derivative of `τ ∘ log`) via `OperatorSiegel.paraMetric`
and `OperatorSiegel.paraSymp`. -/
noncomputable def bkmParaMetric (τ : A →L[ℝ] ℝ) (a : A) (v₁ v₂ : A × A) : ℝ :=
  paraMetric τ.toAddMonoidHom (Ring.inverse a) v₁ v₂

noncomputable def bkmParaSymp (τ : A →L[ℝ] ℝ) (a : A) (v₁ v₂ : A × A) : ℝ :=
  paraSymp τ.toAddMonoidHom (Ring.inverse a) v₁ v₂

/-- Exact identification of `bkmParaSymp` with the antisymmetrized second Fréchet derivative
`traceLogHessian` (`fderiv² (τ ∘ log)`), plus `paraK` compatibility and diagonal Lagrangian
vanishing. -/
theorem bkmParaSymp_from_traceLogHessian (τ : A →L[ℝ] ℝ)
    (hcyc : ∀ x y : A, τ (x * y) = τ (y * x))
    {a : A} (ha : ‖a - 1‖ < 1) (v₁ v₂ : A × A) :
    bkmParaSymp τ a v₁ v₂ =
      fderiv ℝ (fderiv ℝ (fun x : A => τ (NormedSpace.log x))) a v₂.1 v₁.2 -
        fderiv ℝ (fderiv ℝ (fun x : A => τ (NormedSpace.log x))) a v₁.1 v₂.2 ∧
    bkmParaSymp τ a v₁ v₂ = bkmParaMetric τ a (paraK v₁) v₂ ∧
    bkmParaSymp τ a v₁ v₂ = -bkmParaSymp τ a v₂ v₁ ∧
    bkmParaSymp τ a (v₁.1, v₁.1) (v₂.1, v₂.1) = 0 := by
  refine ⟨?_, paraSymp_eq_metric_K τ.toAddMonoidHom (Ring.inverse a) v₁ v₂, ?_, ?_⟩
  · unfold bkmParaSymp paraSymp
    rw [paraHessian_eq_neg_fderiv_fderiv_trace_log τ hcyc ha v₁.1 v₂.2,
      paraHessian_eq_neg_fderiv_fderiv_trace_log τ hcyc ha v₂.1 v₁.2]
    ring
  · unfold bkmParaSymp paraSymp
    ring
  · exact paraSymp_diag_graph τ.toAddMonoidHom hcyc (Ring.inverse a) v₁.1 v₂.1

omit [CompleteSpace A] [NormOneClass A] in
/-- **Canonical Darboux Symplectic 2-Form in Primal–Dual `(ρ, H)` Coordinates**:
The primal–dual symplectic pairing `ω((δρ₁, δH₁), (δρ₂, δH₂)) = τ (δρ₁ * δH₂) - τ (δρ₂ * δH₁)`
equals both the `gBKMInv`-pulled pairing on `‖ρ - 1‖ < 1` and the `gBKM`-pushed pairing on
`‖H‖ < Real.log 2`. -/
noncomputable def bregmanDarbouxSymp (τ : A →L[ℝ] ℝ) (v₁ v₂ : A × A) : ℝ :=
  τ (v₁.1 * v₂.2) - τ (v₂.1 * v₁.2)

theorem bregmanDarbouxSymp_eq_gBKMInv (τ : A →L[ℝ] ℝ)
    {ρ : A} (hρ : ‖ρ - 1‖ < 1) (v₁ v₂ : A × A) :
    bregmanDarbouxSymp τ v₁ v₂ =
      gBKMInv τ (NormedSpace.log ρ) (logFDeriv ρ v₁.1) v₂.2 -
        gBKMInv τ (NormedSpace.log ρ) (logFDeriv ρ v₂.1) v₁.2 := by
  unfold bregmanDarbouxSymp
  rw [gBKMInv_apply, gBKMInv_apply,
    duhamelDerivative_logFDeriv_apply hρ v₁.1,
    duhamelDerivative_logFDeriv_apply hρ v₂.1]

theorem bregmanDarbouxSymp_eq_gBKM (τ : A →L[ℝ] ℝ)
    (hcyc : ∀ x y : A, τ (x * y) = τ (y * x))
    {H : A} (hH : ‖H‖ < Real.log 2) (v₁ v₂ : A × A) :
    bregmanDarbouxSymp τ v₁ v₂ =
      gBKM τ (NormedSpace.exp H) (duhamelDerivative H v₂.2) v₁.1 -
        gBKM τ (NormedSpace.exp H) (duhamelDerivative H v₁.2) v₂.1 := by
  unfold bregmanDarbouxSymp
  rw [gBKM_apply, gBKM_apply,
    logFDeriv_duhamelDerivative_apply hH v₂.2,
    logFDeriv_duhamelDerivative_apply hH v₁.2,
    hcyc v₂.2 v₁.1, hcyc v₁.2 v₂.1]

/-- **Unnormalized Cone `𝒫₊` Weyl-Gauge, Iwasawa `N` & Horizontal Projection Bridge**:
Composes `conePhi` (`D_{ρ̃} Φ̃ = τ(log ρ̃ · δρ̃)` with zero Lagrange multiplier) with
`PeirceTowerBKMPetzContraction.affineInvariantMetric_weylInvariant`,
`PeirceTowerBKMPetzContraction.uncenteredBkm_horizontal_div_trace_eq_normalized`, and
`IwasawaWeylConePeirce.expNPlus_mul_expNPlus_neg` / `affine_metric_weyl_invariant`. -/
theorem cone_weyl_gauge_and_horizontal_bridge
    (τ : A →L[ℝ] ℝ) (hcyc : ∀ x y : A, τ (x * y) = τ (y * x))
    {ρ : A} (hρ : ‖ρ - 1‖ < 1) (u : Aˣ) {lam : ℝ} (hlam : lam ≠ 0) (φ : ℝ)
    (ρ_inv V₁ V₂ δρ : A)
    (T : InfoGeometry.OperatorAlgebra.RecursivePeirceTowerFiveGrading.ThreePeircePartition A)
    (X : A) :
    (fderiv ℝ (conePhi τ) ρ δρ = τ (NormedSpace.log ρ * δρ)) ∧
    (τ δρ = 0 → fderiv ℝ (normPhi τ) ρ δρ = fderiv ℝ (conePhi τ) ρ δρ) ∧
    (τ (Ring.inverse (Real.exp φ • (u : A)) * (Real.exp φ • V₁) *
        Ring.inverse (Real.exp φ • (u : A)) * (Real.exp φ • V₂)) =
      τ (Ring.inverse (u : A) * V₁ * Ring.inverse (u : A) * V₂)) ∧
    (((lam⁻¹ • ρ_inv) * (lam • V₁)) * ((lam⁻¹ • ρ_inv) * (lam • V₂)) =
      (ρ_inv * V₁) * (ρ_inv * V₂)) ∧
    (IwasawaWeylConePeirce.expNPlus T X * IwasawaWeylConePeirce.expNPlus T (-X) = 1) := by
  refine ⟨fderiv_conePhi_apply τ hcyc hρ δρ, ?_, ?_, ?_, ?_⟩
  · intro htr
    rw [fderiv_normPhi_apply τ hcyc hρ, fderiv_conePhi_apply τ hcyc hρ, add_mul, one_mul,
      τ.map_add, htr, add_zero]
  · exact PeirceTowerBKMPetzContraction.affineInvariantMetric_weylInvariant
      τ.toLinearMap u φ V₁ V₂
  · exact IwasawaWeylConePeirce.affine_metric_weyl_invariant ρ_inv V₁ V₂ hlam
  · exact IwasawaWeylConePeirce.expNPlus_mul_expNPlus_neg T X

omit [CompleteSpace A] [NormOneClass A] in
/-- **Noncommutative `StarRing` Para-Kähler Symplectic Non-Vanishing & Horizontal BKM Recovery**:
Pairs the skew-symmetric `paraSymp` non-vanishing criterion on `[StarRing A]` with the
horizontal projection recovery of the normalized BKM metric from `PeirceTowerBKMPetzContraction`. -/
theorem paraSymp_star_witness_and_horizontal_bkm
    [StarRing A] (τ : A →L[ℝ] ℝ) (hcyc : ∀ x y : A, τ (x * y) = τ (y * x))
    {I : A} (hI : star I = -I) (e : A)
    {n : ℕ} [NeZero n] (D : PeirceTowerBKMPetzContraction.UnnormalizedDensityOperator n)
    (h_rpow : Continuous D.rpow)
    (D_norm : SouriauOnsagerBKM.FaithfulDensityOperator n)
    (h_norm : D_norm.rho =
      (SouriauOnsagerBKM.finiteOperatorTrace D.rho)⁻¹ • D.rho)
    (h_rpow_norm : Continuous D_norm.rpow)
    (X Y : SouriauOnsagerBKM.FiniteOperatorAlgebra n) :
    bkmParaSymp τ 1 (e, star e) (I * e, star (I * e)) =
      -((2 : ℤ) • τ (I * (e * star e))) ∧
    D.uncenteredBkmRealBilinForm h_rpow
        (PeirceTowerBKMPetzContraction.weylHorizontalProj D X)
        (PeirceTowerBKMPetzContraction.weylHorizontalProj D Y) /
        (SouriauOnsagerBKM.finiteOperatorTrace D.rho).re =
      D_norm.bkmRealBilinForm h_rpow_norm
        (PeirceTowerBKMPetzContraction.weylHorizontalProj D X)
        (PeirceTowerBKMPetzContraction.weylHorizontalProj D Y) := by
  refine ⟨?_, ?_⟩
  · unfold bkmParaSymp
    rw [Ring.inverse_one]
    exact paraSymp_conj_slice_skew_witness τ.toAddMonoidHom hcyc hI e
  · exact PeirceTowerBKMPetzContraction.uncenteredBkm_horizontal_div_trace_eq_normalized
      D h_rpow D_norm h_norm h_rpow_norm X Y

end ParaKahlerPotentialsAndBregman

section CartanCollapseAndResolventPoleVsFlow

section CartanSliceCollapse

variable {A : Type*} [NormedRing A] [NormedAlgebra ℝ A] [CompleteSpace A] [NormOneClass A]

omit [NormOneClass A] in
/-- **Cartan-Slice Collapse of `g_BKM` to Classical Fisher–Rao**:
When `‖ρ - 1‖ < 1` and `Commute ρ δ₁`, `gBKM τ ρ δ₁ δ₂` collapses to `τ (Ring.inverse ρ * δ₁ * δ₂)`. -/
theorem gBKM_cartan_collapse (τ : A →L[ℝ] ℝ) {ρ : A} (hρ : ‖ρ - 1‖ < 1)
    {δ₁ : A} (hcomm : Commute ρ δ₁) (δ₂ : A) :
    gBKM τ ρ δ₁ δ₂ = τ (Ring.inverse ρ * δ₁ * δ₂) := by
  rw [gBKM_apply, logFDeriv_apply_of_commute hρ hcomm]

omit [NormOneClass A] in
/-- **Cartan-Slice Collapse of `g_BKM⁻¹`**:
When `Commute H A₁`, `gBKMInv τ H A₁ A₂` collapses to `τ (NormedSpace.exp H * A₁ * A₂)`. -/
theorem gBKMInv_cartan_collapse (τ : A →L[ℝ] ℝ) {H A₁ : A} (hcomm : Commute H A₁) (A₂ : A) :
    gBKMInv τ H A₁ A₂ = τ (NormedSpace.exp H * A₁ * A₂) := by
  rw [gBKMInv_apply, duhamelDerivative_apply_of_commute H A₁ hcomm.symm]

/-- **Spectral Diagonal Cartan Collapse & Peirce Pinching Contraction**:
Bridges `GNSRepresentationAndPetzMonotoneMetrics.bkmTangentMetric` and
`PeirceTowerBKMPetzContraction.bkmTangentMetric_pinch_le` with exact collapse of
`bkmTangentMetric` to the classical Fisher–Rao metric `∑ i, ‖v i‖ ^ 2 / p_i` on diagonal
observables `Matrix.diagonal v`. -/
theorem spectral_bkm_pinch_and_cartan_fisher_collapse {n ι : Type*}
    [Fintype n] [DecidableEq n] [Fintype ι] [DecidableEq ι]
    (ρ : KuboMoriBogoliubov.FaithfulDensityState n) (block : n → ι)
    (X : Matrix n n ℂ) (v : n → ℂ) :
    GNSRepresentationAndPetzMonotoneMetrics.bkmTangentMetric ρ
        ((PeirceTowerBKMPetzContraction.blockPeircePartition block).pinch X) ≤
      GNSRepresentationAndPetzMonotoneMetrics.bkmTangentMetric ρ X ∧
    GNSRepresentationAndPetzMonotoneMetrics.bkmTangentMetric ρ (Matrix.diagonal v) =
      ∑ i : n, ‖v i‖ ^ 2 / ρ.eigenvalues i := by
  refine ⟨PeirceTowerBKMPetzContraction.bkmTangentMetric_pinch_le ρ block X, ?_⟩
  unfold GNSRepresentationAndPetzMonotoneMetrics.bkmTangentMetric
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_eq_single i]
  · simp [KuboMoriBogoliubov.FaithfulDensityState.bkmWeight, Complex.normSq_eq_norm_sq]
  · intro j _ hji
    simp [Matrix.diagonal_apply_ne _ hji.symm]
  · intro hi
    exact (hi (Finset.mem_univ i)).elim

end CartanSliceCollapse

section PureProjectorResolventPole

variable {A : Type*} [NormedRing A] [NormedAlgebra ℝ A] [CompleteSpace A] [NormOneClass A]

omit [NormedAlgebra ℝ A] [CompleteSpace A] [NormOneClass A] in
/-- A nontrivial idempotent projector (`ρ * ρ = ρ`, `ρ ≠ 1`) is never invertible. -/
theorem projector_not_isUnit {ρ : A} (hidem : ρ * ρ = ρ) (hne : ρ ≠ 1) : ¬ IsUnit ρ := by
  rintro ⟨u, rfl⟩
  apply hne
  calc
    (u : A) = ((u⁻¹ : Aˣ) : A) * ((u : A) * (u : A)) := by
      rw [← mul_assoc, ← Units.val_mul, inv_mul_cancel, Units.val_one, one_mul]
    _ = ((u⁻¹ : Aˣ) : A) * (u : A) := by rw [hidem]
    _ = 1 := by rw [← Units.val_mul, inv_mul_cancel, Units.val_one]

omit [CompleteSpace A] [NormOneClass A] in
theorem zero_mem_spectrum_projector {ρ : A} (hidem : ρ * ρ = ρ) (hne : ρ ≠ 1) :
    (0 : ℝ) ∈ spectrum ℝ ρ := by
  rw [spectrum.mem_iff, map_zero, zero_sub]
  intro hneg
  exact projector_not_isUnit hidem hne (by simpa using hneg.neg)

omit [NormedAlgebra ℝ A] [CompleteSpace A] [NormOneClass A] in
/-- Every nontrivial idempotent projector (`ρ * ρ = ρ`, `ρ ≠ 1`) satisfies `1 ≤ ‖1 - ρ‖`, hence
lies strictly outside the open logarithm ball `‖ρ - 1‖ < 1`. -/
theorem norm_one_sub_projector_ge_one {ρ : A} (hidem : ρ * ρ = ρ) (hne : ρ ≠ 1) :
    1 ≤ ‖1 - ρ‖ ∧ ¬ (‖ρ - 1‖ < 1) := by
  have h1m_ne : 1 - ρ ≠ 0 := sub_ne_zero.mpr hne.symm
  have h1m_pos : 0 < ‖1 - ρ‖ := norm_pos_iff.mpr h1m_ne
  have h1m_idem : (1 - ρ) * (1 - ρ) = 1 - ρ := by
    calc
      (1 - ρ) * (1 - ρ) = 1 - ρ - ρ + ρ * ρ := by noncomm_ring
      _ = 1 - ρ := by rw [hidem]; abel
  have hsq : ‖1 - ρ‖ ≤ ‖1 - ρ‖ * ‖1 - ρ‖ := by
    calc
      ‖1 - ρ‖ = ‖(1 - ρ) * (1 - ρ)‖ := by rw [h1m_idem]
      _ ≤ ‖1 - ρ‖ * ‖1 - ρ‖ := norm_mul_le _ _
  have hge : 1 ≤ ‖1 - ρ‖ := by
    nlinarith [h1m_pos]
  refine ⟨hge, ?_⟩
  rw [norm_sub_rev]
  linarith

omit [CompleteSpace A] [NormOneClass A] in
/-- **Explicit Noncommutative Regularized Resolvent of a Pure Projector**:
For any `ρ * ρ = ρ` and `t ≠ 0, t ≠ -1`, `ρ + t • 1` is a unit with exact inverse
`t⁻¹ • (1 - ρ) + (1 + t)⁻¹ • ρ`. -/
theorem projector_add_smul_isUnit_and_inverse {ρ : A} (hidem : ρ * ρ = ρ)
    {t : ℝ} (ht0 : t ≠ 0) (ht1 : t ≠ -1) :
    IsUnit (ρ + t • (1 : A)) ∧
      Ring.inverse (ρ + t • (1 : A)) = t⁻¹ • (1 - ρ) + (1 + t)⁻¹ • ρ := by
  have h1t : 1 + t ≠ 0 := fun h => ht1 (by linarith)
  let cand : A := t⁻¹ • (1 - ρ) + (1 + t)⁻¹ • ρ
  have hρ_one_sub : ρ * (1 - ρ) = 0 := by rw [mul_sub, mul_one, hidem, sub_self]
  have hone_sub_ρ : (1 - ρ) * ρ = 0 := by rw [sub_mul, one_mul, hidem, sub_self]
  have hR : (ρ + t • (1 : A)) * cand = 1 := by
    calc
      (ρ + t • (1 : A)) * (t⁻¹ • (1 - ρ) + (1 + t)⁻¹ • ρ)
          = t⁻¹ • (ρ * (1 - ρ)) + (1 + t)⁻¹ • (ρ * ρ) +
              (t * t⁻¹) • (1 - ρ) + (t * (1 + t)⁻¹) • ρ := by
            simp only [add_mul, mul_add, smul_mul_assoc, mul_smul_comm, one_mul, smul_add, smul_smul]
            rw [mul_comm t⁻¹ t, mul_comm (1 + t)⁻¹ t]
            abel
      _ = 0 + (1 + t)⁻¹ • ρ + (1 : ℝ) • (1 - ρ) + (t * (1 + t)⁻¹) • ρ := by
            rw [hρ_one_sub, smul_zero, hidem, mul_inv_cancel₀ ht0]
      _ = (1 - ρ) + ((1 + t)⁻¹ + t * (1 + t)⁻¹) • ρ := by
            rw [zero_add, one_smul, add_smul]; abel
      _ = (1 - ρ) + (1 : ℝ) • ρ := by
            have hc : (1 + t)⁻¹ + t * (1 + t)⁻¹ = 1 := by field_simp [h1t]
            rw [hc]
      _ = 1 := by rw [one_smul]; abel
  have hL : cand * (ρ + t • (1 : A)) = 1 := by
    calc
      (t⁻¹ • (1 - ρ) + (1 + t)⁻¹ • ρ) * (ρ + t • (1 : A))
          = t⁻¹ • ((1 - ρ) * ρ) + (t⁻¹ * t) • (1 - ρ) +
              (1 + t)⁻¹ • (ρ * ρ) + ((1 + t)⁻¹ * t) • ρ := by
            simp only [add_mul, mul_add, smul_mul_assoc, mul_smul_comm, mul_one, smul_add, smul_smul]
            rw [mul_comm t t⁻¹, mul_comm t (1 + t)⁻¹]
            abel
      _ = 0 + (1 : ℝ) • (1 - ρ) + (1 + t)⁻¹ • ρ + ((1 + t)⁻¹ * t) • ρ := by
            rw [hone_sub_ρ, smul_zero, hidem, inv_mul_cancel₀ ht0]
      _ = (1 - ρ) + ((1 + t)⁻¹ + (1 + t)⁻¹ * t) • ρ := by
            rw [zero_add, one_smul, add_smul]; abel
      _ = (1 - ρ) + (1 : ℝ) • ρ := by
            have hc : (1 + t)⁻¹ + (1 + t)⁻¹ * t = 1 := by field_simp [h1t]
            rw [hc]
      _ = 1 := by rw [one_smul]; abel
  let u : Aˣ := ⟨ρ + t • (1 : A), cand, hR, hL⟩
  refine ⟨⟨u, rfl⟩, ?_⟩
  change Ring.inverse (u : A) = (u⁻¹ : Aˣ)
  rw [Ring.inverse_unit]

omit [CompleteSpace A] [NormOneClass A] in
/-- **Pure-State `t = 0` Resolvent Pole Lower Bound**:
For any nontrivial projector `ρ * ρ = ρ`, `ρ ≠ 1`, `‖Ring.inverse (ρ + t • 1)‖ ≥ |t|⁻¹`. -/
theorem norm_ringInverse_projector_add_smul_ge {ρ : A} (hidem : ρ * ρ = ρ) (hne : ρ ≠ 1)
    {t : ℝ} (ht0 : t ≠ 0) (ht1 : t ≠ -1) :
    |t|⁻¹ ≤ ‖Ring.inverse (ρ + t • (1 : A))‖ := by
  have hinv := (projector_add_smul_isUnit_and_inverse hidem ht0 ht1).2
  have h1m_pos : 0 < ‖1 - ρ‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hne.symm)
  have h1m_idem : (1 - ρ) * (1 - ρ) = 1 - ρ := by
    calc
      (1 - ρ) * (1 - ρ) = 1 - ρ - ρ + ρ * ρ := by noncomm_ring
      _ = 1 - ρ := by rw [hidem]; abel
  have h1m_ρ : (1 - ρ) * ρ = 0 := by rw [sub_mul, one_mul, hidem, sub_self]
  have hproj_mul : (1 - ρ) * Ring.inverse (ρ + t • (1 : A)) = t⁻¹ • (1 - ρ) := by
    rw [hinv, mul_add, mul_smul_comm, mul_smul_comm, h1m_idem, h1m_ρ, smul_zero, add_zero]
  have hnorm_eq : |t|⁻¹ * ‖1 - ρ‖ = ‖(1 - ρ) * Ring.inverse (ρ + t • (1 : A))‖ := by
    rw [hproj_mul, norm_smul, Real.norm_eq_abs, abs_inv]
  have hle : |t|⁻¹ * ‖1 - ρ‖ ≤ ‖1 - ρ‖ * ‖Ring.inverse (ρ + t • (1 : A))‖ := by
    rw [hnorm_eq]
    exact norm_mul_le _ _
  have hle' : |t|⁻¹ * ‖1 - ρ‖ ≤ ‖Ring.inverse (ρ + t • (1 : A))‖ * ‖1 - ρ‖ := by
    simpa [mul_comm] using hle
  exact le_of_mul_le_mul_right hle' h1m_pos

omit [CompleteSpace A] [NormOneClass A] in
/-- **Divergence of the Pure-State Resolvent at `t → 0⁺`**:
Together with `PeirceTowerBKMPetzContraction.tendsto_logDividedDifference_shift_zero_atTop`,
certifies the `t = 0` resolvent pole at pure projectors `ρ² = ρ, ρ ≠ 1`. -/
theorem tendsto_norm_ringInverse_projector_atTop {ρ : A} (hidem : ρ * ρ = ρ) (hne : ρ ≠ 1) :
    Tendsto (fun t : ℝ => ‖Ring.inverse (ρ + t • (1 : A))‖) (𝓝[>] 0) atTop ∧
    Tendsto (fun ε : ℝ => InfoGeometry.Analysis.logDividedDifference (0 + ε) (0 + ε))
      (𝓝[>] 0) atTop := by
  refine ⟨?_, PeirceTowerBKMPetzContraction.tendsto_logDividedDifference_shift_zero_atTop⟩
  refine tendsto_atTop_mono' (𝓝[>] 0) ?_ tendsto_inv_nhdsGT_zero
  filter_upwards [self_mem_nhdsWithin] with t ht
  have ht_pos : (0 : ℝ) < t := ht
  have hle := norm_ringInverse_projector_add_smul_ge hidem hne ht_pos.ne' (by linarith)
  simpa [abs_of_pos ht_pos] using hle

end PureProjectorResolventPole

section InteriorMetriplecticFreeEnergyFlow

variable {A : Type*} [NormedRing A] [NormedAlgebra ℝ A] [CompleteSpace A] [NormOneClass A]

/-- Helmholtz free-energy functional `F(ρ) = τ (ρ * H') + β⁻¹ * Φ(ρ)` on the interior of the
state manifold. -/
noncomputable def freeEnergy (τ : A →L[ℝ] ℝ) (H' : A) (β : ℝ) (ρ : A) : ℝ :=
  τ (ρ * H') + β⁻¹ * normPhi τ ρ

/-- **First Fréchet Derivative of Helmholtz Free Energy**:
On `‖ρ - 1‖ < 1`, `fderiv ℝ (freeEnergy τ H' β) ρ δρ = τ ((H' + β⁻¹ • (log ρ + 1)) * δρ)`. -/
theorem hasFDerivAt_freeEnergy (τ : A →L[ℝ] ℝ)
    (hcyc : ∀ x y : A, τ (x * y) = τ (y * x))
    (H' : A) (β : ℝ) {ρ : A} (hρ : ‖ρ - 1‖ < 1) :
    HasFDerivAt (freeEnergy τ H' β)
      (τ.comp (ContinuousLinearMap.mul ℝ A (H' + β⁻¹ • (NormedSpace.log ρ + 1)))) ρ := by
  have hlin : HasFDerivAt (fun x : A => τ (x * H'))
      (τ.comp ((ContinuousLinearMap.mul ℝ A).flip H')) ρ :=
    (τ.comp ((ContinuousLinearMap.mul ℝ A).flip H')).hasFDerivAt
  have hent : HasFDerivAt (fun x : A => β⁻¹ * normPhi τ x)
      (β⁻¹ • (τ.comp (ContinuousLinearMap.mul ℝ A (NormedSpace.log ρ + 1)))) ρ :=
    (hasFDerivAt_normPhi τ hcyc hρ).const_smul β⁻¹
  have hadd := hlin.add hent
  have heq :
      τ.comp ((ContinuousLinearMap.mul ℝ A).flip H') +
          β⁻¹ • (τ.comp (ContinuousLinearMap.mul ℝ A (NormedSpace.log ρ + 1))) =
        τ.comp (ContinuousLinearMap.mul ℝ A (H' + β⁻¹ • (NormedSpace.log ρ + 1))) := by
    ext δρ
    simp only [add_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.flip_apply, ContinuousLinearMap.mul_apply', smul_apply,
      smul_eq_mul, add_mul, smul_mul_assoc, τ.map_add, τ.map_smul, hcyc δρ H']
  rw [heq] at hadd
  exact hadd

theorem fderiv_freeEnergy_apply (τ : A →L[ℝ] ℝ)
    (hcyc : ∀ x y : A, τ (x * y) = τ (y * x))
    (H' : A) (β : ℝ) {ρ : A} (hρ : ‖ρ - 1‖ < 1) (δρ : A) :
    fderiv ℝ (freeEnergy τ H' β) ρ δρ =
      τ ((H' + β⁻¹ • (NormedSpace.log ρ + 1)) * δρ) := by
  rw [(hasFDerivAt_freeEnergy τ hcyc H' β hρ).fderiv]
  rfl

omit [NormOneClass A] in
/-- **Positivity of `gBKMInv` on Self-Adjoint Elements under a Positive Cyclic Trace**:
In any `[StarRing A] [ContinuousStar A] [StarModule ℝ A]` with `∀ x, 0 ≤ τ (star x * x)`,
`0 ≤ gBKMInv τ H G G` whenever `star H = H` and `star G = G`. -/
theorem gBKMInv_self_nonneg_of_star [StarRing A] [ContinuousStar A] [StarModule ℝ A]
    (τ : A →L[ℝ] ℝ) (hcyc : ∀ x y : A, τ (x * y) = τ (y * x))
    (hpos : ∀ x : A, 0 ≤ τ (star x * x))
    {H G : A} (hH : star H = H) (hG : star G = G) :
    0 ≤ gBKMInv τ H G G := by
  let +nondep : NormedAlgebra ℚ A := .restrictScalars ℚ ℝ A
  rw [gBKMInv_eq_integral]
  refine intervalIntegral.integral_nonneg (by norm_num) fun t _ => ?_
  let X : A := NormedSpace.exp ((t / 2) • H) * G * NormedSpace.exp (((1 - t) / 2) • H)
  have hstar_half1 : star (NormedSpace.exp ((t / 2) • H)) = NormedSpace.exp ((t / 2) • H) := by
    rw [NormedSpace.star_exp, star_smul, star_trivial, hH]
  have hstar_half2 : star (NormedSpace.exp (((1 - t) / 2) • H)) =
      NormedSpace.exp (((1 - t) / 2) • H) := by
    rw [NormedSpace.star_exp, star_smul, star_trivial, hH]
  have hcomm1 : Commute (((1 - t) / 2) • H) (((1 - t) / 2) • H) := Commute.refl _
  have hcomm2 : Commute ((t / 2) • H) ((t / 2) • H) := Commute.refl _
  have hmul1 : NormedSpace.exp (((1 - t) / 2) • H) * NormedSpace.exp (((1 - t) / 2) • H) =
      NormedSpace.exp ((1 - t) • H) := by
    rw [← NormedSpace.exp_add_of_commute hcomm1, ← add_smul]
    congr 2; ring
  have hmul2 : NormedSpace.exp ((t / 2) • H) * NormedSpace.exp ((t / 2) • H) =
      NormedSpace.exp (t • H) := by
    rw [← NormedSpace.exp_add_of_commute hcomm2, ← add_smul]
    congr 2; ring
  have hrew : τ (NormedSpace.exp ((1 - t) • H) * G * NormedSpace.exp (t • H) * G) =
      τ (star X * X) := by
    have hstarX : star X =
        NormedSpace.exp (((1 - t) / 2) • H) * G * NormedSpace.exp ((t / 2) • H) := by
      simp only [X, star_mul, hstar_half1, hstar_half2, hG, mul_assoc]
    rw [hstarX]
    calc
      τ (NormedSpace.exp ((1 - t) • H) * G * NormedSpace.exp (t • H) * G)
          = τ ((NormedSpace.exp (((1 - t) / 2) • H) *
              NormedSpace.exp (((1 - t) / 2) • H)) * G *
              (NormedSpace.exp ((t / 2) • H) * NormedSpace.exp ((t / 2) • H)) * G) := by
            rw [hmul1, hmul2]
      _ = τ (NormedSpace.exp (((1 - t) / 2) • H) *
            (NormedSpace.exp (((1 - t) / 2) • H) * G * NormedSpace.exp ((t / 2) • H) *
              NormedSpace.exp ((t / 2) • H) * G)) := by
            congr 1; noncomm_ring
      _ = τ ((NormedSpace.exp (((1 - t) / 2) • H) * G * NormedSpace.exp ((t / 2) • H) *
              NormedSpace.exp ((t / 2) • H) * G) *
            NormedSpace.exp (((1 - t) / 2) • H)) := hcyc _ _
      _ = τ ((NormedSpace.exp (((1 - t) / 2) • H) * G * NormedSpace.exp ((t / 2) • H)) *
            (NormedSpace.exp ((t / 2) • H) * G * NormedSpace.exp (((1 - t) / 2) • H))) := by
            congr 1; noncomm_ring
  rw [hrew]
  exact hpos X

/-- **Smooth Interior Metriplectic Free-Energy Gradient Flow Dissipation**:
For any interior state `ρ` (`‖ρ - 1‖ < 1`), let `G := H' + β⁻¹ • (log ρ + 1)` be the
thermodynamic affinity and `gradF := -duhamelDerivative (log ρ) G` be the negative BKM gradient.
1. `fderiv ℝ (freeEnergy τ H' β) ρ gradF = -gBKMInv τ (log ρ) G G`.
2. When `‖log ρ‖ < Real.log 2`, `fderiv ℝ (freeEnergy τ H' β) ρ gradF = -gBKM τ ρ gradF gradF`.
3. Under `[StarRing A] [ContinuousStar A] [StarModule ℝ A]`, positive trace `∀ x, 0 ≤ τ (star x * x)`,
   and self-adjoint `star ρ = ρ`, `star H' = H'`, free-energy dissipation is monotone nonpositive:
   `fderiv ℝ (freeEnergy τ H' β) ρ gradF ≤ 0` (and `-gBKM τ ρ gradF gradF ≤ 0`). -/
theorem freeEnergy_metriplectic_dissipation [StarRing A] [ContinuousStar A] [StarModule ℝ A]
    (τ : A →L[ℝ] ℝ) (hcyc : ∀ x y : A, τ (x * y) = τ (y * x))
    (hpos : ∀ x : A, 0 ≤ τ (star x * x))
    (H' : A) (β : ℝ) {ρ : A} (hρ : ‖ρ - 1‖ < 1)
    (hH' : star H' = H') (hρ_star : star ρ = ρ) :
    let G := H' + β⁻¹ • (NormedSpace.log ρ + 1)
    let gradF := -duhamelDerivative (NormedSpace.log ρ) G
    fderiv ℝ (freeEnergy τ H' β) ρ gradF = -gBKMInv τ (NormedSpace.log ρ) G G ∧
      fderiv ℝ (freeEnergy τ H' β) ρ gradF ≤ 0 ∧
      (‖NormedSpace.log ρ‖ < Real.log 2 →
        fderiv ℝ (freeEnergy τ H' β) ρ gradF = -gBKM τ ρ gradF gradF ∧
          -gBKM τ ρ gradF gradF ≤ 0) := by
  intro G gradF
  have hderiv : fderiv ℝ (freeEnergy τ H' β) ρ gradF = -gBKMInv τ (NormedSpace.log ρ) G G := by
    rw [fderiv_freeEnergy_apply τ hcyc H' β hρ gradF]
    change τ (G * (-duhamelDerivative (NormedSpace.log ρ) G)) = -gBKMInv τ (NormedSpace.log ρ) G G
    rw [mul_neg, τ.map_neg, gBKMInv_apply, hcyc G (duhamelDerivative (NormedSpace.log ρ) G)]
  have hlog_star : star (NormedSpace.log ρ) = NormedSpace.log ρ := by
    rw [NormedSpace.star_log, hρ_star]
  have hG_star : star G = G := by
    dsimp only [G]
    rw [star_add, hH', star_smul, star_trivial, star_add, star_one, hlog_star]
  have hnonneg : 0 ≤ gBKMInv τ (NormedSpace.log ρ) G G :=
    gBKMInv_self_nonneg_of_star τ hcyc hpos hlog_star hG_star
  have hdiss : fderiv ℝ (freeEnergy τ H' β) ρ gradF ≤ 0 := by
    rw [hderiv]
    exact neg_nonpos.mpr hnonneg
  refine ⟨hderiv, hdiss, ?_⟩
  intro hsmall
  have hρ_eq : NormedSpace.exp (NormedSpace.log ρ) = ρ := by
    have h1 := InfoGeometry.Topology.NoncommBanachExpComponent.exp_log_one_add hρ
    simpa [add_sub_cancel] using h1
  have hg : gBKM τ ρ gradF gradF = gBKMInv τ (NormedSpace.log ρ) G G := by
    have hpull := (gBKM_gBKMInv_legendre_duality τ hcyc).1 hsmall G G
    rw [hρ_eq] at hpull
    have hneg : gBKM τ ρ (-duhamelDerivative (NormedSpace.log ρ) G)
        (-duhamelDerivative (NormedSpace.log ρ) G) =
        gBKM τ ρ (duhamelDerivative (NormedSpace.log ρ) G)
          (duhamelDerivative (NormedSpace.log ρ) G) := by
      conv_lhs =>
        arg 1
        rw [ContinuousLinearMap.map_neg]
      rw [neg_apply, ContinuousLinearMap.map_neg, neg_neg]
    exact hneg.trans hpull
  refine ⟨?_, ?_⟩
  · rw [hderiv, hg]
  · rw [hg]; exact neg_nonpos.mpr hnonneg

end InteriorMetriplecticFreeEnergyFlow

end CartanCollapseAndResolventPoleVsFlow

end InfoGeometry.Analysis.QuantumInfoFrechetCalculus

