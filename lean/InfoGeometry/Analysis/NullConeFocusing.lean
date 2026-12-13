/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import InfoGeometry.Geometry.NullConeScreenFisher

/-!
# Weighted screen energy and the null-cone clock functional

Source: V. Chandrasekaran, *An algebraic quantization of gravity from the
null cone*, arXiv:2611.34924v1, equations (3.26c), (3.27), and (4.21).

The conformal screen metric in logarithmic coordinates has squared speed
`dz1 ^ 2 + exp (2 * z1) * dz2 ^ 2`. This owner evaluates that expression on
actual derivatives of real curves, identifies it with upper-half-plane
speed under `x = z2`, `y = exp (-z1)`, and studies the corresponding genuine
interval integrals. Continuity hypotheses supply the integrability needed
for comparison; the focusing primitive has its actual derivative by FTC.

The results below concern these explicitly defined scalar functionals. They
do not construct a Lorentzian spacetime or prove that a metric solves the
Einstein or Raychaudhuri equations. The identification of this functional
with a physical null-cone clock requires the geometric reduction in the
source paper. No quantum operator domain or state-counting claim is made.
-/

noncomputable section

namespace InfoGeometry.Analysis.NullConeFocusing

open Set MeasureTheory
open scoped Matrix.Norms.Elementwise

/-- Squared speed for `dz1² + exp (2 z1) dz2²`, the screen shape metric. -/
def screenSpeedSq (z dz1 dz2 : ℝ) : ℝ :=
  dz1 ^ 2 + Real.exp (2 * z) * dz2 ^ 2

/-- Screen energy of a real curve, using Mathlib's actual derivatives. -/
def screenEnergy (z1 z2 : ℝ → ℝ) (s : ℝ) : ℝ :=
  screenSpeedSq (z1 s) (deriv z1 s) (deriv z2 s)

/-- The weighted focusing primitive, with the paper's factor `1 / 4`. -/
def focusing (energy : ℝ → ℝ) (ε v : ℝ) : ℝ :=
  (1 / 4 : ℝ) * ∫ s in ε..v, s * energy s

/-- Clock functional on the capped interval from `ε` to `1`. -/
def clock (energy : ℝ → ℝ) (ε radius : ℝ) : ℝ :=
  radius * ∫ v in ε..1, Real.exp (focusing energy ε v)

/-- The defined energy is the native matrix Fisher pullback evaluated on
the actual coordinate derivatives. -/
theorem screenEnergy_eq_fisher_pullback (z1 z2 : ℝ → ℝ) (s : ℝ) :
    InfoGeometry.Architecture.MatrixSymmetricCone.fisherRaoMetric
      (InfoGeometry.Geometry.NullConeScreenFisher.screenMatrix
        (InfoGeometry.Geometry.NullConeScreenFisher.logScreenCoordinates (z1 s, z2 s)))⁻¹
      (fderiv ℝ (fun q => InfoGeometry.Geometry.NullConeScreenFisher.screenMatrix
        (InfoGeometry.Geometry.NullConeScreenFisher.logScreenCoordinates q))
        (z1 s, z2 s) (deriv z1 s, deriv z2 s))
      (fderiv ℝ (fun q => InfoGeometry.Geometry.NullConeScreenFisher.screenMatrix
        (InfoGeometry.Geometry.NullConeScreenFisher.logScreenCoordinates q))
        (z1 s, z2 s) (deriv z1 s, deriv z2 s)) = screenEnergy z1 z2 s := by
  simpa [screenEnergy, screenSpeedSq, pow_two, mul_assoc] using
    InfoGeometry.Geometry.NullConeScreenFisher.fisherRaoMetric_fderiv_logScreen_pullback
      (z1 s, z2 s) (deriv z1 s, deriv z2 s) (deriv z1 s, deriv z2 s)

theorem screenSpeedSq_nonneg (z dz1 dz2 : ℝ) :
    0 ≤ screenSpeedSq z dz1 dz2 := by
  exact add_nonneg (sq_nonneg dz1)
    (mul_nonneg (Real.exp_pos (2 * z)).le (sq_nonneg dz2))

theorem screenEnergy_nonneg (z1 z2 : ℝ → ℝ) (s : ℝ) :
    0 ≤ screenEnergy z1 z2 s :=
  screenSpeedSq_nonneg _ _ _

/-- Derivative hypotheses identify the energy with the specified velocities. -/
theorem screenEnergy_eq_of_hasDerivAt
    {z1 z2 : ℝ → ℝ} {s dz1 dz2 : ℝ}
    (h1 : HasDerivAt z1 dz1 s) (h2 : HasDerivAt z2 dz2 s) :
    screenEnergy z1 z2 s = screenSpeedSq (z1 s) dz1 dz2 := by
  simp only [screenEnergy, h1.deriv, h2.deriv]

/-- The exponential-coordinate change pulls upper-half-plane speed back
to the logarithmic screen metric. -/
theorem log_coordinates_speed_identity (z dz1 dz2 : ℝ) :
    (dz2 ^ 2 + (Real.exp (-z) * (-dz1)) ^ 2) /
        Real.exp (-z) ^ 2 = screenSpeedSq z dz1 dz2 := by
  unfold screenSpeedSq
  rw [show (2 : ℝ) * z = z + z by ring, Real.exp_add, Real.exp_neg]
  field_simp [Real.exp_ne_zero]
  ring

/-- The coordinate-speed identity for actual differentiable curves. -/
theorem upperHalfPlane_energy_eq_screenEnergy
    {z1 z2 : ℝ → ℝ} {s dz1 dz2 : ℝ}
    (h1 : HasDerivAt z1 dz1 s) (h2 : HasDerivAt z2 dz2 s) :
    ((deriv z2 s) ^ 2 +
        (deriv (fun t => Real.exp (-z1 t)) s) ^ 2) /
        Real.exp (-z1 s) ^ 2 = screenEnergy z1 z2 s := by
  have hexp : HasDerivAt (fun t => Real.exp (-z1 t))
      (Real.exp (-z1 s) * (-dz1)) s := by
    simpa only [Pi.neg_apply] using h1.neg.exp
  rw [h2.deriv, hexp.deriv, screenEnergy_eq_of_hasDerivAt h1 h2]
  exact log_coordinates_speed_identity (z1 s) dz1 dz2

theorem continuous_screenEnergy {z1 z2 : ℝ → ℝ}
    (hz1 : Continuous z1) (hd1 : Continuous (deriv z1))
    (hd2 : Continuous (deriv z2)) : Continuous (screenEnergy z1 z2) := by
  unfold screenEnergy screenSpeedSq
  exact (hd1.pow 2).add
    ((Real.continuous_exp.comp (continuous_const.mul hz1)).mul (hd2.pow 2))

/-- Continuous velocity fields tied to actual derivatives give continuous
screen energy; no equation of motion is postulated. -/
theorem continuous_screenEnergy_of_hasDerivAt
    {z1 z2 v1 v2 : ℝ → ℝ}
    (h1 : ∀ s, HasDerivAt z1 (v1 s) s)
    (h2 : ∀ s, HasDerivAt z2 (v2 s) s)
    (hv1 : Continuous v1) (hv2 : Continuous v2) :
    Continuous (screenEnergy z1 z2) := by
  have hz1 : Continuous z1 := continuous_iff_continuousAt.mpr fun s =>
    (h1 s).continuousAt
  have hd1 : deriv z1 = v1 := funext fun s => (h1 s).deriv
  have hd2 : deriv z2 = v2 := funext fun s => (h2 s).deriv
  apply continuous_screenEnergy hz1
  · simpa only [hd1] using hv1
  · simpa only [hd2] using hv2

@[simp]
theorem focusing_same (energy : ℝ → ℝ) (ε : ℝ) :
    focusing energy ε ε = 0 := by
  simp [focusing]

@[simp]
theorem focusing_zero_energy (ε v : ℝ) :
    focusing (fun _ => 0) ε v = 0 := by
  simp [focusing]

/-- The focusing primitive has its native real derivative. -/
theorem hasDerivAt_focusing {energy : ℝ → ℝ}
    (he : Continuous energy) (ε v : ℝ) :
    HasDerivAt (focusing energy ε) ((1 / 4 : ℝ) * (v * energy v)) v := by
  unfold focusing
  simpa only [Pi.mul_apply, id_eq] using
    ((continuous_id.mul he).integral_hasStrictDerivAt ε v).hasDerivAt.const_mul
      (1 / 4 : ℝ)

theorem continuous_focusing {energy : ℝ → ℝ}
    (he : Continuous energy) (ε : ℝ) : Continuous (focusing energy ε) :=
  continuous_iff_continuousAt.mpr fun v => (hasDerivAt_focusing he ε v).continuousAt

theorem clock_integrand_intervalIntegrable {energy : ℝ → ℝ}
    (he : Continuous energy) (ε : ℝ) :
    IntervalIntegrable (fun v => Real.exp (focusing energy ε v)) volume ε 1 :=
  (Real.continuous_exp.comp (continuous_focusing he ε)).intervalIntegrable ε 1

theorem focusing_congr {energy₁ energy₂ : ℝ → ℝ} {ε v : ℝ}
    (hεv : ε ≤ v) (h : EqOn energy₁ energy₂ (Icc ε v)) :
    focusing energy₁ ε v = focusing energy₂ ε v := by
  unfold focusing
  congr 1
  apply intervalIntegral.integral_congr
  rw [uIcc_of_le hεv]
  intro s hs
  change s * energy₁ s = s * energy₂ s
  rw [h hs]

theorem focusing_nonneg {energy : ℝ → ℝ} {ε v : ℝ}
    (hε : 0 ≤ ε) (hεv : ε ≤ v)
    (he : ∀ s ∈ Icc ε v, 0 ≤ energy s) : 0 ≤ focusing energy ε v := by
  apply mul_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 4)
  apply intervalIntegral.integral_nonneg hεv
  intro s hs
  exact mul_nonneg (hε.trans hs.1) (he s hs)

/-- Positive screen energy accumulates along the capped interval. -/
theorem focusing_monotoneOn {energy : ℝ → ℝ} {ε : ℝ}
    (hε : 0 ≤ ε) (hc : Continuous energy)
    (he : ∀ s ∈ Icc ε 1, 0 ≤ energy s) :
    MonotoneOn (focusing energy ε) (Icc ε 1) := by
  intro a ha b hb hab
  have hw : Continuous (fun s : ℝ => s * energy s) := continuous_id.mul hc
  have hadd := intervalIntegral.integral_add_adjacent_intervals
    (μ := volume)
    (hw.intervalIntegrable ε a) (hw.intervalIntegrable a b)
  have hn : 0 ≤ ∫ s in a..b, s * energy s := by
    apply intervalIntegral.integral_nonneg hab
    intro s hs
    exact mul_nonneg (hε.trans (ha.1.trans hs.1))
      (he s ⟨ha.1.trans hs.1, hs.2.trans hb.2⟩)
  unfold focusing
  linarith

/-- Pointwise energy dominance gives focusing dominance on a nonnegative interval. -/
theorem focusing_le_of_energy_le {energy₁ energy₂ : ℝ → ℝ} {ε v : ℝ}
    (hε : 0 ≤ ε) (hεv : ε ≤ v)
    (h1 : Continuous energy₁) (h2 : Continuous energy₂)
    (he : ∀ s ∈ Icc ε v, energy₁ s ≤ energy₂ s) :
    focusing energy₁ ε v ≤ focusing energy₂ ε v := by
  apply mul_le_mul_of_nonneg_left _ (by norm_num : (0 : ℝ) ≤ 1 / 4)
  apply intervalIntegral.integral_mono_on hεv
    ((continuous_id.mul h1).intervalIntegrable ε v)
    ((continuous_id.mul h2).intervalIntegrable ε v)
  intro s hs
  exact mul_le_mul_of_nonneg_left (he s hs) (hε.trans hs.1)

theorem clock_congr {energy₁ energy₂ : ℝ → ℝ} {ε radius : ℝ}
    (hε1 : ε ≤ 1) (h : EqOn energy₁ energy₂ (Icc ε 1)) :
    clock energy₁ ε radius = clock energy₂ ε radius := by
  unfold clock
  refine congrArg (radius * ·) ?_
  apply intervalIntegral.integral_congr
  rw [uIcc_of_le hε1]
  intro v hv
  exact congrArg Real.exp
    (focusing_congr hv.1 (fun _ hs => h ⟨hs.1, hs.2.trans hv.2⟩))

@[simp]
theorem clock_zero_energy (ε radius : ℝ) :
    clock (fun _ => 0) ε radius = radius * (1 - ε) := by
  simp [clock, smul_eq_mul]

theorem clock_eq_of_energy_zero {energy : ℝ → ℝ} {ε radius : ℝ}
    (hε1 : ε ≤ 1) (he : ∀ s ∈ Icc ε 1, energy s = 0) :
    clock energy ε radius = radius * (1 - ε) := by
  calc
    clock energy ε radius = clock (fun _ => 0) ε radius := clock_congr hε1 he
    _ = radius * (1 - ε) := clock_zero_energy ε radius

theorem clock_nonneg (energy : ℝ → ℝ) {ε radius : ℝ}
    (hε1 : ε ≤ 1) (hr : 0 ≤ radius) : 0 ≤ clock energy ε radius := by
  exact mul_nonneg hr
    (intervalIntegral.integral_nonneg hε1 fun v _ => (Real.exp_pos _).le)

/-- The clock is at least the zero-energy reading. Continuity ensures that
the exponential focusing integrand is genuinely integrable. -/
theorem clock_lower_bound {energy : ℝ → ℝ} {ε radius : ℝ}
    (hε : 0 ≤ ε) (hε1 : ε ≤ 1) (hr : 0 ≤ radius)
    (hc : Continuous energy) (he : ∀ s ∈ Icc ε 1, 0 ≤ energy s) :
    radius * (1 - ε) ≤ clock energy ε radius := by
  have hi : (∫ v in ε..1, (1 : ℝ)) ≤
      ∫ v in ε..1, Real.exp (focusing energy ε v) := by
    apply intervalIntegral.integral_mono_on hε1
      (continuous_const.intervalIntegrable ε 1)
      (clock_integrand_intervalIntegrable hc ε)
    intro v hv
    apply Real.one_le_exp_iff.mpr
    exact focusing_nonneg hε hv.1 fun s hs => he s ⟨hs.1, hs.2.trans hv.2⟩
  have hi' : 1 - ε ≤ ∫ v in ε..1, Real.exp (focusing energy ε v) := by
    simpa only [intervalIntegral.integral_const, smul_eq_mul, mul_one] using hi
  exact mul_le_mul_of_nonneg_left hi' hr

/-- Increasing the energy cannot decrease the clock functional. -/
theorem clock_le_of_energy_le {energy₁ energy₂ : ℝ → ℝ} {ε radius : ℝ}
    (hε : 0 ≤ ε) (hε1 : ε ≤ 1) (hr : 0 ≤ radius)
    (h1 : Continuous energy₁) (h2 : Continuous energy₂)
    (he : ∀ s ∈ Icc ε 1, energy₁ s ≤ energy₂ s) :
    clock energy₁ ε radius ≤ clock energy₂ ε radius := by
  apply mul_le_mul_of_nonneg_left _ hr
  apply intervalIntegral.integral_mono_on hε1
    (clock_integrand_intervalIntegrable h1 ε)
    (clock_integrand_intervalIntegrable h2 ε)
  intro v hv
  apply Real.exp_le_exp.mpr
  exact focusing_le_of_energy_le hε hv.1 h1 h2
    fun s hs => he s ⟨hs.1, hs.2.trans hv.2⟩

/-- Zero actual coordinate derivatives give the zero-shear clock exactly. -/
theorem clock_screenEnergy_eq_of_hasDerivAt_zero
    {z1 z2 : ℝ → ℝ} {ε radius : ℝ} (hε1 : ε ≤ 1)
    (h1 : ∀ s ∈ Icc ε 1, HasDerivAt z1 0 s)
    (h2 : ∀ s ∈ Icc ε 1, HasDerivAt z2 0 s) :
    clock (screenEnergy z1 z2) ε radius = radius * (1 - ε) := by
  apply clock_eq_of_energy_zero hε1
  intro s hs
  rw [screenEnergy_eq_of_hasDerivAt (h1 s hs) (h2 s hs)]
  simp [screenSpeedSq]

/-- Lower bound for actual continuously differentiable screen profiles. -/
theorem clock_screenEnergy_lower_bound
    {z1 z2 v1 v2 : ℝ → ℝ} {ε radius : ℝ}
    (hε : 0 ≤ ε) (hε1 : ε ≤ 1) (hr : 0 ≤ radius)
    (h1 : ∀ s, HasDerivAt z1 (v1 s) s)
    (h2 : ∀ s, HasDerivAt z2 (v2 s) s)
    (hv1 : Continuous v1) (hv2 : Continuous v2) :
    radius * (1 - ε) ≤ clock (screenEnergy z1 z2) ε radius := by
  apply clock_lower_bound hε hε1 hr
    (continuous_screenEnergy_of_hasDerivAt h1 h2 hv1 hv2)
  intro s _
  exact screenEnergy_nonneg z1 z2 s

end InfoGeometry.Analysis.NullConeFocusing
