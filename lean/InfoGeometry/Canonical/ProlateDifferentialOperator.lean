/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/

import Mathlib.Analysis.Distribution.SchwartzSpace.Deriv
import Mathlib.MeasureTheory.Function.L2Space
import InfoGeometry.OperatorAlgebra.LinearPMapClosureAndPolar
import InfoGeometry.OperatorAlgebra.UnboundedLagrangeGreenBoundary

set_option autoImplicit false

/-!
# The prolate differential expression on its Schwartz core

This file starts the analytic owner for
`W_lam = -∂ₓ((lam² - x²)∂ₓ) + (2πlam)²x²`.

It constructs the differential expression as a continuous linear endomorphism of
`SchwartzMap ℝ ℂ`, then realizes its graph as a partially defined operator on
`L²(ℝ)` whose domain is the actual image of Schwartz space under the L² embedding.
The definitions here do not identify the adjoint domain or claim deficiency
indices; those require the separate endpoint analysis requested in the theorem
contract.
-/

noncomputable section

namespace InfoGeometry.Canonical.ProlateDifferentialOperator

open MeasureTheory LinearPMap Filter
open scoped Topology InnerProductSpace ComplexConjugate
open InfoGeometry.OperatorAlgebra.LinearPMapClosureAndPolar

local notation "𝓢" => SchwartzMap ℝ ℂ
local notation "L²" => Lp ℂ 2 (volume : Measure ℝ)

/-- The polynomial potential coefficient `(2πλ)² x²`. -/
def potentialCoeff (lam x : ℝ) : ℝ := (2 * Real.pi * lam) ^ 2 * x ^ 2

/-- The actual L² interval-jump vector `1_{[-λ,λ]}`. Its finite norm follows
from local finiteness of Lebesgue measure on compact intervals. -/
noncomputable def betaPlusL2 (lam : ℝ) : L² :=
  MeasureTheory.indicatorConstLp (s := Set.Icc (-lam) lam) 2 measurableSet_Icc
    (isCompact_Icc.measure_lt_top.ne) (1 : ℂ)

/-- The representative of `betaPlusL2` is the interval indicator almost everywhere. -/
theorem betaPlusL2_coeFn (lam : ℝ) :
    (betaPlusL2 lam : ℝ → ℂ) =ᵐ[volume]
      (Set.Icc (-lam) lam).indicator (fun _ : ℝ => (1 : ℂ)) := by
  exact MeasureTheory.indicatorConstLp_coeFn
    (p := 2) (hs := measurableSet_Icc)
    (hμs := isCompact_Icc.measure_lt_top.ne) (c := (1 : ℂ))

/-- Pairing the even jump vector against an `L²` vector is integration over
its support interval. -/
theorem betaPlusL2_inner_eq_setIntegral (lam : ℝ) (f : L²) :
    ⟪betaPlusL2 lam, f⟫_ℂ =
      ∫ x in Set.Icc (-lam) lam, ⟪(1 : ℂ), f x⟫_ℂ ∂volume := by
  rw [MeasureTheory.L2.inner_def, ← integral_indicator measurableSet_Icc]
  apply integral_congr_ae
  filter_upwards [betaPlusL2_coeFn lam] with x hx
  by_cases hxs : x ∈ Set.Icc (-lam) lam <;> simp [hx, hxs]

/-- The odd interval-jump vector `x 1_{[-λ,λ]}` is an actual L² class.
Its finiteness is obtained by restricting the coordinate function to the
finite-measure interval, where its absolute value is bounded by `λ`. -/
noncomputable def betaMinusL2 (lam : ℝ) : L² :=
  MemLp.toLp ((Set.Icc (-lam) lam).indicator fun x : ℝ => (x : ℂ)) (by
    rw [memLp_indicator_iff_restrict measurableSet_Icc.nullMeasurableSet]
    apply MemLp.of_bound (Complex.measurable_ofReal.aestronglyMeasurable)
    filter_upwards [ae_restrict_mem measurableSet_Icc] with x hx
    change ‖(x : ℂ)‖ ≤ lam
    rw [Complex.norm_real]
    rcases hx with ⟨hlo, hhi⟩
    exact abs_le.mpr ⟨hlo, hhi⟩)

/-- The representative of `betaMinusL2` is the odd interval indicator a.e. -/
theorem betaMinusL2_coeFn (lam : ℝ) :
    (betaMinusL2 lam : ℝ → ℂ) =ᵐ[volume]
      (Set.Icc (-lam) lam).indicator (fun x : ℝ => (x : ℂ)) :=
  MemLp.coeFn_toLp _

/-- A measurable function bounded on `[-λ,λ]`, cut off to that interval,
defines an actual L² vector.  This is the reusable finite-interval estimate
needed for the concrete differential images of the jump candidates. -/
theorem memLp_interval_indicator (lam : ℝ) (g : ℝ → ℂ)
    (hg : Measurable g) (C : ℝ)
    (hbound : ∀ x ∈ Set.Icc (-lam) lam, ‖g x‖ ≤ C) :
    MemLp ((Set.Icc (-lam) lam).indicator g) 2 volume := by
  rw [memLp_indicator_iff_restrict measurableSet_Icc.nullMeasurableSet]
  apply MemLp.of_bound hg.aestronglyMeasurable C
  filter_upwards [ae_restrict_mem measurableSet_Icc] with x hx
  exact hbound x hx

/-- The (L²) vector prescribed by applying the potential term to the even
interval indicator. -/
noncomputable def betaPlusImageL2 (lam : ℝ) (hl : 0 < lam) : L² :=
  MemLp.toLp ((Set.Icc (-lam) lam).indicator
    (fun x : ℝ => (potentialCoeff lam x : ℂ)))
    (memLp_interval_indicator lam _ (by fun_prop [potentialCoeff])
      ((2 * Real.pi * lam) ^ 2 * lam ^ 2) (by
        intro x hx
        have hxabs : |x| ≤ lam := abs_le.mpr hx
        have hsq : x ^ 2 ≤ lam ^ 2 := by
          have hleft : 0 ≤ lam - |x| := sub_nonneg.mpr hxabs
          have hright : 0 ≤ lam + |x| := by positivity
          nlinarith [sq_abs x, mul_nonneg hleft hright]
        have hcoef : 0 ≤ potentialCoeff lam x := by
          unfold potentialCoeff
          positivity
        rw [Complex.norm_real, Real.norm_of_nonneg hcoef]
        unfold potentialCoeff
        exact mul_le_mul_of_nonneg_left hsq (sq_nonneg (2 * Real.pi * lam))))

/-- The even candidate image has its claimed cutoff-polynomial representative. -/
theorem betaPlusImageL2_coeFn (lam : ℝ) (hl : 0 < lam) :
    (betaPlusImageL2 lam hl : ℝ → ℂ) =ᵐ[volume]
      (Set.Icc (-lam) lam).indicator
        (fun x : ℝ => (potentialCoeff lam x : ℂ)) :=
  MemLp.coeFn_toLp _

/-- Pairing the even candidate image against an L² vector is integration of
the cutoff polynomial over the interval. This fixes the function-level
meaning of the L² representative used in the adjoint calculation. -/
theorem betaPlusImageL2_inner_eq_setIntegral (lam : ℝ) (hl : 0 < lam)
    (f : L²) :
    ⟪betaPlusImageL2 lam hl, f⟫_ℂ =
      ∫ x in Set.Icc (-lam) lam,
        ⟪(potentialCoeff lam x : ℂ), f x⟫_ℂ ∂volume := by
  rw [MeasureTheory.L2.inner_def, ← integral_indicator measurableSet_Icc]
  apply integral_congr_ae
  filter_upwards [betaPlusImageL2_coeFn lam hl] with x hx
  by_cases hxs : x ∈ Set.Icc (-lam) lam <;> simp [hx, hxs]

/-- The (L²) vector prescribed by applying the differential expression to
the odd interval indicator: the interior expression is `2x + Vλ(x)x`. -/
noncomputable def betaMinusImageL2 (lam : ℝ) (hl : 0 < lam) : L² :=
  MemLp.toLp ((Set.Icc (-lam) lam).indicator
    (fun x : ℝ => ((2 * x + potentialCoeff lam x * x : ℝ) : ℂ)))
    (memLp_interval_indicator lam _ (by fun_prop [potentialCoeff])
      (2 * lam + (2 * Real.pi * lam) ^ 2 * lam ^ 3) (by
        intro x hx
        have hxabs : |x| ≤ lam := abs_le.mpr hx
        have hlam : 0 ≤ lam := le_of_lt hl
        rw [Complex.norm_real]
        calc
          |2 * x + potentialCoeff lam x * x| ≤
              |2 * x| + |potentialCoeff lam x * x| := abs_add_le _ _
          _ = 2 * |x| + (2 * Real.pi * lam) ^ 2 * |x| ^ 3 := by
            rw [abs_mul, abs_of_nonneg (by norm_num : 0 ≤ (2 : ℝ)), abs_mul]
            unfold potentialCoeff
            rw [abs_mul, abs_of_nonneg (sq_nonneg (2 * Real.pi * lam)),
              abs_of_nonneg (sq_nonneg x), ← sq_abs x]
            ring
          _ ≤ 2 * lam + (2 * Real.pi * lam) ^ 2 * lam ^ 3 := by
            have hcx : 0 ≤ (2 * Real.pi * lam) ^ 2 := sq_nonneg _
            have hx3 : |x| ^ 3 ≤ lam ^ 3 :=
              pow_le_pow_left₀ (abs_nonneg x) hxabs 3
            exact add_le_add
              (mul_le_mul_of_nonneg_left hxabs (by norm_num : 0 ≤ (2 : ℝ)))
              (mul_le_mul_of_nonneg_left hx3 hcx)))

/-- **Falsification witness for the proposed even infinity boundary condition.**
On the candidate profile `sin(2πλx)/(πx)`, the displayed boundary functional
is the nonzero constant `2λ`, not zero. Thus that zero-limit condition cannot
hold on a domain containing this profile when `λ > 0`. This is an algebraic
calculus identity; it does not assert here that the profile is in the concrete
maximal domain or identify it as an actual Fourier image. -/
theorem sinc_even_infinity_functional_eq_two_lam (lam : ℝ) {x : ℝ} (hx : x ≠ 0) :
    x * Real.cos (2 * Real.pi * lam * x) *
        deriv (fun y : ℝ => Real.sin (2 * Real.pi * lam * y) / (Real.pi * y)) x +
      (2 * Real.pi * lam * x * Real.sin (2 * Real.pi * lam * x) +
        Real.cos (2 * Real.pi * lam * x)) *
          (Real.sin (2 * Real.pi * lam * x) / (Real.pi * x)) = 2 * lam := by
  have harg : HasDerivAt (fun y : ℝ => (2 * Real.pi * lam) * y)
      (2 * Real.pi * lam) x := hasDerivAt_const_mul (2 * Real.pi * lam)
  have hnum : HasDerivAt (fun y : ℝ => Real.sin ((2 * Real.pi * lam) * y))
      (Real.cos ((2 * Real.pi * lam) * x) * (2 * Real.pi * lam)) x :=
    (Real.hasDerivAt_sin ((2 * Real.pi * lam) * x)).comp x harg
  have hden : HasDerivAt (fun y : ℝ => Real.pi * y) Real.pi x :=
    hasDerivAt_const_mul Real.pi
  have hquot := hnum.div hden (mul_ne_zero Real.pi_ne_zero hx)
  have hargx : (2 * Real.pi * lam) * x = 2 * Real.pi * lam * x := by ring
  have hquot_deriv :
      deriv (fun y : ℝ => Real.sin (2 * Real.pi * lam * y) / (Real.pi * y)) x =
        (Real.cos (2 * Real.pi * lam * x) * (2 * Real.pi * lam) * (Real.pi * x) -
          Real.sin (2 * Real.pi * lam * x) * Real.pi) / (Real.pi * x) ^ 2 := by
    have h := hquot.deriv
    convert h using 1 <;> congr 1 <;> ring
  rw [hquot_deriv, hargx]
  field_simp [hx, Real.pi_ne_zero]
  ring_nf
  let z : ℝ := x * Real.pi * lam * 2
  have htrig : Real.cos z ^ 2 + Real.sin z ^ 2 = 1 := by
    nlinarith [Real.sin_sq_add_cos_sq z]
  have hidentity :
      Real.cos z * (z * Real.cos z - Real.sin z) +
        Real.sin z * (z * Real.sin z + Real.cos z) = z := by
    calc
      _ = z * (Real.cos z ^ 2 + Real.sin z ^ 2) := by ring
      _ = z := by rw [htrig]; ring
  dsimp only [z] at hidentity
  have hsum : z * Real.cos z ^ 2 + z * Real.sin z ^ 2 = z := by
    calc
      z * Real.cos z ^ 2 + z * Real.sin z ^ 2 =
          z * (Real.cos z ^ 2 + Real.sin z ^ 2) := by ring
      _ = z := by rw [htrig]; ring
  dsimp only [z] at hsum
  ring_nf at hsum
  linarith [hidentity, hsum]

/-- The continuous real-bilinear pairing `(z,w) ↦ conj(z) * w`, packaged in
the form accepted by Schwartz integration by parts. -/
def sesquiMulCLM : ℂ →L[ℝ] ℂ →L[ℝ] ℂ :=
  (ContinuousLinearMap.mul ℝ ℂ).comp (starL' ℝ).toContinuousLinearMap

/-- Schwartz integration by parts for the complex Hilbert-space pairing. -/
theorem integral_star_mul_deriv (f g : 𝓢) :
    ∫ x : ℝ, star (f x) * deriv (g : ℝ → ℂ) x =
      -∫ x : ℝ, star (deriv (f : ℝ → ℂ) x) * g x := by
  have h := SchwartzMap.integral_bilinear_deriv_right_eq_neg_left f g sesquiMulCLM
  simpa [sesquiMulCLM, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.mul_apply'] using h

/-- The principal coefficient `p_lam(x) = lam² - x²`. -/
def principalCoeff (lam x : ℝ) : ℝ := lam ^ 2 - x ^ 2

/-- The potential coefficient `v_lam(x) = (2πlam)²x²`. -/
private theorem principalCoeff_complex_temperate (lam : ℝ) :
    (fun x : ℝ => (principalCoeff lam x : ℂ)).HasTemperateGrowth := by
  unfold principalCoeff
  fun_prop

private theorem potentialCoeff_complex_temperate (lam : ℝ) :
    (fun x : ℝ => (potentialCoeff lam x : ℂ)).HasTemperateGrowth := by
  unfold potentialCoeff
  fun_prop

/-- Positivity of the principal coefficient on the regular interior. -/
theorem principalCoeff_pos_of_abs_lt {lam x : ℝ} (h : |x| < lam) :
    0 < principalCoeff lam x := by
  have hlam : 0 < lam := lt_of_le_of_lt (abs_nonneg x) h
  unfold principalCoeff
  nlinarith [sq_abs x, abs_nonneg x, h, hlam]

/-- The principal coefficient vanishes exactly at the two singular endpoints. -/
theorem principalCoeff_eq_zero_iff {lam x : ℝ} (hlam : 0 ≤ lam) :
    principalCoeff lam x = 0 ↔ |x| = lam := by
  unfold principalCoeff
  constructor
  · intro h
    have hmul : (|x| - lam) * (|x| + lam) = 0 := by nlinarith [sq_abs x]
    rcases mul_eq_zero.mp hmul with hleft | hright
    · linarith
    · have hsum : 0 ≤ |x| + lam := add_nonneg (abs_nonneg x) hlam
      have : |x| + lam = 0 := hright
      have hx : |x| = 0 := by
        exact (add_eq_zero_iff_of_nonneg (abs_nonneg x) hlam).mp this |>.1
      have hl : lam = 0 := by
        exact (add_eq_zero_iff_of_nonneg (abs_nonneg x) hlam).mp this |>.2
      simp [hx, hl]
  · intro h
    rw [← sq_abs x, h]
    ring

/-- Negativity of the principal coefficient in the exterior. -/
theorem principalCoeff_neg_of_lt_abs {lam x : ℝ} (hlam : 0 ≤ lam) (h : lam < |x|) :
    principalCoeff lam x < 0 := by
  unfold principalCoeff
  nlinarith [sq_abs x, abs_nonneg x, hlam, h]

/-- The principal coefficient has slope `-2λ` at the right horizon. -/
theorem principalCoeff_deriv_at_right_horizon (lam : ℝ) :
    deriv (fun x : ℝ => principalCoeff lam x) lam = -2 * lam := by
  have hconst : HasDerivAt (fun _ : ℝ => lam ^ 2) 0 lam := hasDerivAt_const lam (lam ^ 2)
  have hsq : HasDerivAt (fun x : ℝ => x ^ 2) (2 * lam) lam := by
    convert (hasDerivAt_id lam).pow 2 using 1 <;> norm_num <;> funext x <;> rfl
  have h := hconst.sub hsq
  have h' : HasDerivAt (fun x : ℝ => principalCoeff lam x) (-2 * lam) lam := by
    unfold principalCoeff
    convert h using 1 <;> norm_num
  simpa using h'.deriv

/-- The principal coefficient has slope `+2λ` at the left horizon. -/
theorem principalCoeff_deriv_at_left_horizon (lam : ℝ) :
    deriv (fun x : ℝ => principalCoeff lam x) (-lam) = 2 * lam := by
  have hconst : HasDerivAt (fun _ : ℝ => lam ^ 2) 0 (-lam) := hasDerivAt_const (-lam) (lam ^ 2)
  have hsq : HasDerivAt (fun x : ℝ => x ^ 2) (2 * -lam) (-lam) := by
    convert (hasDerivAt_id (-lam)).pow 2 using 1 <;> norm_num <;> funext x <;> rfl
  have h := hconst.sub hsq
  have h' : HasDerivAt (fun x : ℝ => principalCoeff lam x) (2 * lam) (-lam) := by
    unfold principalCoeff
    convert h using 1 <;> norm_num
  simpa using h'.deriv

/-- For a positive scale the two horizons are simple zeros of the principal
coefficient, as required by the local regular-singular analysis. -/
theorem principalCoeff_horizons_simple (lam : ℝ) (hlam : 0 < lam) :
    deriv (fun x : ℝ => principalCoeff lam x) lam ≠ 0 ∧
      deriv (fun x : ℝ => principalCoeff lam x) (-lam) ≠ 0 := by
  rw [principalCoeff_deriv_at_right_horizon, principalCoeff_deriv_at_left_horizon]
  exact ⟨mul_ne_zero (by norm_num) (ne_of_gt hlam),
    mul_ne_zero (by norm_num) (ne_of_gt hlam)⟩

/-- Exact factorization of the logarithmic-flux coefficient near the right
horizon: division by the linear factor leaves `-(λ + x)`. -/
theorem principalCoeff_div_right_factor {lam x : ℝ} (hx : x ≠ lam) :
    principalCoeff lam x / (x - lam) = -(lam + x) := by
  unfold principalCoeff
  field_simp [sub_ne_zero.mpr hx]
  ring

/-- Exact factorization of the logarithmic-flux coefficient near the left
horizon: division by its linear factor leaves `λ - x`. -/
theorem principalCoeff_div_left_factor {lam x : ℝ} (hx : x ≠ -lam) :
    principalCoeff lam x / (x + lam) = lam - x := by
  unfold principalCoeff
  have hden : x + lam ≠ 0 := by
    intro h
    apply hx
    linarith
  field_simp [hden]
  ring

/-- The right-horizon quotient has the exact limit dictated by the simple
zero of the principal coefficient.  This is the actual coefficient multiplying
the derivative of the logarithmic Frobenius mode. -/
theorem principalCoeff_right_logFlux_tendsto (lam : ℝ) :
    Tendsto (fun x : ℝ => principalCoeff lam x / (x - lam))
      (nhdsWithin lam {lam}ᶜ)
      (𝓝 (-2 * lam)) := by
  have hder : HasDerivAt (fun x : ℝ => principalCoeff lam x) (-2 * lam) lam := by
    have hconst : HasDerivAt (fun _ : ℝ => lam ^ 2) 0 lam := hasDerivAt_const lam (lam ^ 2)
    have hsq : HasDerivAt (fun x : ℝ => x ^ 2) (2 * lam) lam := by
      convert (hasDerivAt_id lam).pow 2 using 1 <;> norm_num <;> funext x <;> rfl
    have h := hconst.sub hsq
    have h' : HasDerivAt (fun x : ℝ => principalCoeff lam x) (-2 * lam) lam := by
      unfold principalCoeff
      convert h using 1 <;> norm_num
    exact h'
  have hslope := hder.tendsto_slope
  have hform : (fun x : ℝ => slope (fun y => principalCoeff lam y) lam x) =
      fun x => principalCoeff lam x / (x - lam) := by
    funext x
    by_cases hx : x = lam
    · subst x
      rw [slope_def_field]
      simp [principalCoeff]
    · rw [slope_def_field]
      simp only [principalCoeff]
      have hden : x - lam ≠ 0 := sub_ne_zero.mpr hx
      field_simp [hden]
      ring
  simpa only [hform] using hslope

/-- The left-horizon logarithmic-flux coefficient tends to `+2λ`. -/
theorem principalCoeff_left_logFlux_tendsto (lam : ℝ) :
    Tendsto (fun x : ℝ => principalCoeff lam x / (x + lam))
      (nhdsWithin (-lam) {-lam}ᶜ)
      (𝓝 (2 * lam)) := by
  have hder : HasDerivAt (fun x : ℝ => principalCoeff lam x) (2 * lam) (-lam) := by
    have hconst : HasDerivAt (fun _ : ℝ => lam ^ 2) 0 (-lam) := hasDerivAt_const (-lam) (lam ^ 2)
    have hsq : HasDerivAt (fun x : ℝ => x ^ 2) (2 * -lam) (-lam) := by
      convert (hasDerivAt_id (-lam)).pow 2 using 1 <;> norm_num <;> funext x <;> rfl
    have h := hconst.sub hsq
    have h' : HasDerivAt (fun x : ℝ => principalCoeff lam x) (2 * lam) (-lam) := by
      unfold principalCoeff
      convert h using 1 <;> norm_num
    exact h'
  have hslope := hder.tendsto_slope
  have hform : (fun x : ℝ => slope (fun y => principalCoeff lam y) (-lam) x) =
      fun x => principalCoeff lam x / (x + lam) := by
    funext x
    by_cases hx : x = -lam
    · subst x
      rw [slope_def_field]
      simp [principalCoeff]
    · rw [slope_def_field]
      simp only [principalCoeff]
      have hden : x + lam ≠ 0 := by intro h; apply hx; linarith
      field_simp [hden]
      ring
  simpa only [hform] using hslope

/-- Away from the right horizon, the coefficient times the derivative of the
logarithmic Frobenius mode is precisely the quotient whose horizon limit was
computed above. -/
theorem right_logarithmic_mode_flux (lam x : ℝ) (hx : x ≠ lam) :
    principalCoeff lam x * deriv (fun y : ℝ => Real.log |y - lam|) x =
      principalCoeff lam x / (x - lam) := by
  have hsub : HasDerivAt (fun y : ℝ => y - lam) 1 x := by
    simpa using (hasDerivAt_id x).sub_const lam
  have hlog := (Real.hasDerivAt_log (sub_ne_zero.mpr hx)).comp x hsub
  have hfun : (fun y : ℝ => Real.log |y - lam|) =
      fun y : ℝ => Real.log (y - lam) := by
    funext y
    exact Real.log_abs (y - lam)
  rw [hfun]
  change principalCoeff lam x * deriv (Real.log ∘ fun y : ℝ => y - lam) x = _
  rw [hlog.deriv]
  field_simp [sub_ne_zero.mpr hx]

/-- The actual logarithmic mode carries a finite limiting flux at the right
horizon. This is the coefficient that a distributional matching condition
must compare across the two sides. -/
theorem right_logarithmic_mode_flux_tendsto (lam : ℝ) :
    Tendsto
      (fun x : ℝ => principalCoeff lam x *
        deriv (fun y : ℝ => Real.log |y - lam|) x)
      (nhdsWithin lam {lam}ᶜ) (𝓝 (-2 * lam)) := by
  apply Tendsto.congr' ?_ (principalCoeff_right_logFlux_tendsto lam)
  filter_upwards [self_mem_nhdsWithin] with x hx
  exact (right_logarithmic_mode_flux lam x (by simpa using hx)).symm

/-- The left logarithmic mode has the analogous exact flux formula. -/
theorem left_logarithmic_mode_flux (lam x : ℝ) (hx : x ≠ -lam) :
    principalCoeff lam x * deriv (fun y : ℝ => Real.log |y + lam|) x =
      principalCoeff lam x / (x + lam) := by
  have hsub : HasDerivAt (fun y : ℝ => y + lam) 1 x := by
    simpa using (hasDerivAt_id x).add_const lam
  have hne : x + lam ≠ 0 := by
    intro h
    apply hx
    linarith
  have hlog := (Real.hasDerivAt_log hne).comp x hsub
  have hfun : (fun y : ℝ => Real.log |y + lam|) =
      fun y : ℝ => Real.log (y + lam) := by
    funext y
    exact Real.log_abs (y + lam)
  rw [hfun]
  change principalCoeff lam x * deriv (Real.log ∘ fun y : ℝ => y + lam) x = _
  rw [hlog.deriv]
  field_simp [hne]

/-- The left logarithmic mode carries limiting flux `+2λ`. -/
theorem left_logarithmic_mode_flux_tendsto (lam : ℝ) :
    Tendsto (fun x : ℝ => principalCoeff lam x *
      deriv (fun y : ℝ => Real.log |y + lam|) x)
      (nhdsWithin (-lam) {-lam}ᶜ) (𝓝 (2 * lam)) := by
  apply Tendsto.congr' ?_ (principalCoeff_left_logFlux_tendsto lam)
  filter_upwards [self_mem_nhdsWithin] with x hx
  exact (left_logarithmic_mode_flux lam x (by simpa using hx)).symm

/-- The indicial expression obtained from the two leading terms
`p f'' + p' f'` at a simple zero `a` of `p`, after substituting the Frobenius
ansatz `f(x) = (x-a)^r`.  The potential is lower order at the endpoint and
does not enter this coefficient. -/
def horizonIndicialExpr (lam a r : ℝ) : ℝ :=
  deriv (fun x : ℝ => principalCoeff lam x) a * (r * (r - 1)) +
    deriv (fun x : ℝ => principalCoeff lam x) a * r

/-- The two leading Frobenius terms combine to the squared exponent. -/
theorem horizonIndicialExpr_eq_sq (lam a r : ℝ) :
    horizonIndicialExpr lam a r =
      deriv (fun x : ℝ => principalCoeff lam x) a * r ^ 2 := by
  simp only [horizonIndicialExpr]
  ring

/-- At either prolate horizon the indicial equation has only the exponent
`r = 0`; its leading expression is a nonzero multiple of `r²`.  This is the
algebraic indicial calculation, not a proof of existence of Frobenius
solutions or of the operator's deficiency indices. -/
theorem horizonIndicial_root_iff (lam : ℝ) (hlam : 0 < lam)
    (a : ℝ) (ha : a = lam ∨ a = -lam) (r : ℝ) :
    horizonIndicialExpr lam a r = 0 ↔ r = 0 := by
  rw [horizonIndicialExpr_eq_sq]
  have hderiv : deriv (fun x : ℝ => principalCoeff lam x) a ≠ 0 := by
    rcases ha with h | h
    · rw [h]
      exact (principalCoeff_horizons_simple lam hlam).1
    · rw [h]
      exact (principalCoeff_horizons_simple lam hlam).2
  constructor
  · intro h
    have hsq : r ^ 2 = 0 := (mul_eq_zero.mp h).resolve_left hderiv
    exact (sq_eq_zero_iff).mp hsq
  · rintro rfl
    simp

/-- The prolate differential expression as a continuous linear map on Schwartz space.

The composition order is `f ↦ f' ↦ p_lam f' ↦ -(p_lam f')'`, followed by
the potential multiplication. Polynomial multiplication and differentiation
preserve Schwartz space, so this is a genuine operator on the core. -/
def prolateFlux (lam : ℝ) : 𝓢 →L[ℂ] 𝓢 :=
  (SchwartzMap.smulLeftCLM ℂ (fun x : ℝ => (principalCoeff lam x : ℂ))).comp
    (SchwartzMap.derivCLM ℂ ℂ)

/-- Green's first identity for the principal part of the prolate expression.
This is weighted integration by parts on the actual Schwartz core, with the
polynomial coefficient `lam² - x²`. -/
theorem prolate_principal_green_identity (lam : ℝ) (f g : 𝓢) :
    ∫ x : ℝ, star (f x) * deriv (prolateFlux lam g : ℝ → ℂ) x =
      -∫ x : ℝ, star (deriv (f : ℝ → ℂ) x) *
        ((principalCoeff lam x : ℂ) * deriv g x) := by
  rw [integral_star_mul_deriv f (prolateFlux lam g)]
  rw [neg_inj]
  apply integral_congr_ae
  filter_upwards with x
  simp [prolateFlux, principalCoeff_complex_temperate,
    SchwartzMap.derivCLM_apply, smul_eq_mul]

private def conjugateSchwartz (f : 𝓢) : 𝓢 :=
  f.postcompCLM (starL' ℝ).toContinuousLinearMap

/-- Green's second identity for the principal part on Schwartz functions.
It follows from the one-dimensional Schwartz integration-by-parts theorem,
with no endpoint conditions assumed or supplied. -/
theorem prolate_principal_green_symmetric (lam : ℝ) (f g : 𝓢) :
    ∫ x : ℝ, star (deriv (prolateFlux lam f : ℝ → ℂ) x) * g x =
      -∫ x : ℝ, star (deriv f x) * prolateFlux lam g x := by
  have h := SchwartzMap.integral_mul_deriv_eq_neg_deriv_mul
    (conjugateSchwartz (prolateFlux lam f)) g
  have hfun : (conjugateSchwartz (prolateFlux lam f) : ℝ → ℂ) =
      fun x => star (prolateFlux lam f x) := by
    funext x
    simp [conjugateSchwartz, SchwartzMap.postcompCLM_apply]
  have h' : ∫ x : ℝ, star (prolateFlux lam f x) * deriv g x =
      -∫ x : ℝ, star (deriv (prolateFlux lam f : ℝ → ℂ) x) * g x := by
    rw [hfun, deriv.star'] at h
    exact h
  have hflux : (prolateFlux lam f : ℝ → ℂ) =
      fun x => (principalCoeff lam x : ℂ) * deriv f x := by
    funext x
    simp [prolateFlux, SchwartzMap.smulLeftCLM_apply
      (principalCoeff_complex_temperate lam), SchwartzMap.derivCLM_apply, smul_eq_mul]
  have hpair :
      ∫ x : ℝ, star (prolateFlux lam f x) * deriv g x =
        ∫ x : ℝ, star (deriv f x) * prolateFlux lam g x := by
    apply integral_congr_ae
    filter_upwards with x
    rw [hflux]
    simp [prolateFlux, SchwartzMap.smulLeftCLM_apply
      (principalCoeff_complex_temperate lam), SchwartzMap.derivCLM_apply, smul_eq_mul]
    ring
  rw [hpair] at h'
  simpa using (congrArg (fun z : ℂ => -z) h').symm

def prolateKinetic (lam : ℝ) : 𝓢 →L[ℂ] 𝓢 :=
  -((SchwartzMap.derivCLM ℂ ℂ).comp (prolateFlux lam))

def prolatePotential (lam : ℝ) : 𝓢 →L[ℂ] 𝓢 :=
  SchwartzMap.smulLeftCLM ℂ (fun x : ℝ => (potentialCoeff lam x : ℂ))

def prolateSchwartz (lam : ℝ) : 𝓢 →L[ℂ] 𝓢 :=
  prolateKinetic lam + prolatePotential lam

/-- Schwartz sesquilinear integral, linear in its second argument. -/
noncomputable def schwartzPairIntegral (f : 𝓢) : 𝓢 →ₗ[ℝ] ℂ :=
  (SchwartzMap.integralCLM ℝ (volume : Measure ℝ)).toLinearMap.comp
    (SchwartzMap.pairing sesquiMulCLM f).toLinearMap

private theorem schwartzPairIntegral_apply (f g : 𝓢) :
    schwartzPairIntegral f g = ∫ x : ℝ, star (f x) * g x := by
  simp [schwartzPairIntegral, SchwartzMap.integralCLM_apply,
    sesquiMulCLM, ContinuousLinearMap.comp_apply, ContinuousLinearMap.mul_apply']

/-- The L² embedding of the Schwartz core. -/
def schwartzToL2 : 𝓢 →ₗ[ℂ] L² :=
  (SchwartzMap.toLpCLM ℂ ℂ 2 (volume : Measure ℝ)).toLinearMap

private theorem schwartzToL2_inner (f g : 𝓢) :
    ⟪schwartzToL2 f, schwartzToL2 g⟫_ℂ =
      ∫ x : ℝ, star (f x) * g x := by
  change ⟪f.toLp 2 volume, g.toLp 2 volume⟫_ℂ = _
  rw [MeasureTheory.L2.inner_def]
  apply integral_congr_ae
  filter_upwards [f.coeFn_toLp 2 volume, g.coeFn_toLp 2 volume] with x hf hg
  change inner ℂ ((f.toLp 2 volume) x) ((g.toLp 2 volume) x) = _
  rw [hf, hg]
  simp only [RCLike.inner_apply, starRingEnd_apply]
  ring

private theorem pair_integrable (f g : 𝓢) :
    Integrable (fun x : ℝ => star (f x) * g x) (volume : Measure ℝ) := by
  have h := MeasureTheory.L2.integrable_inner (𝕜 := ℂ)
    (schwartzToL2 f) (schwartzToL2 g)
  apply h.congr
  filter_upwards [f.coeFn_toLp 2 volume, g.coeFn_toLp 2 volume] with x hf hg
  change inner ℂ ((f.toLp 2 volume) x) ((g.toLp 2 volume) x) = _
  rw [hf, hg]
  simp only [RCLike.inner_apply, starRingEnd_apply]
  ring

/-- Pointwise realization through the flux `p_lam f'`. -/
theorem prolateSchwartz_apply_flux (lam : ℝ) (f : 𝓢) (x : ℝ) :
    prolateSchwartz lam f x =
      -deriv (prolateFlux lam f : ℝ → ℂ) x +
        (potentialCoeff lam x : ℂ) * f x := by
  simp only [prolateSchwartz, _root_.add_apply, prolateKinetic,
    prolatePotential, _root_.neg_apply, ContinuousLinearMap.comp_apply]
  rw [SchwartzMap.derivCLM_apply,
    SchwartzMap.smulLeftCLM_apply (potentialCoeff_complex_temperate lam)]
  simp only [smul_eq_mul]

private theorem pairIntegral_add_left (f g h : 𝓢) :
    schwartzPairIntegral (f + g) h =
      schwartzPairIntegral f h + schwartzPairIntegral g h := by
  rw [schwartzPairIntegral_apply, schwartzPairIntegral_apply,
    schwartzPairIntegral_apply]
  calc
    ∫ x : ℝ, star ((f + g) x) * h x =
        ∫ x : ℝ, (star (f x) * h x + star (g x) * h x) := by
          apply integral_congr_ae
          filter_upwards with x
          simp [star_add, add_mul]
    _ = (∫ x : ℝ, star (f x) * h x) +
        (∫ x : ℝ, star (g x) * h x) :=
          integral_add (pair_integrable f h) (pair_integrable g h)

private theorem pairIntegral_add_right (f g h : 𝓢) :
    schwartzPairIntegral f (g + h) =
      schwartzPairIntegral f g + schwartzPairIntegral f h :=
  map_add (schwartzPairIntegral f) g h

private theorem prolateKinetic_pair_symmetric (lam : ℝ) (f g : 𝓢) :
    schwartzPairIntegral f (prolateKinetic lam g) =
      schwartzPairIntegral (prolateKinetic lam f) g := by
  rw [schwartzPairIntegral_apply, schwartzPairIntegral_apply]
  simp only [prolateKinetic, _root_.neg_apply, ContinuousLinearMap.comp_apply,
    SchwartzMap.derivCLM_apply, star_neg, neg_mul, mul_neg]
  have hfluxg : (prolateFlux lam g : ℝ → ℂ) =
      fun x => (principalCoeff lam x : ℂ) * deriv g x := by
    funext x
    simp [prolateFlux,
      principalCoeff_complex_temperate, SchwartzMap.derivCLM_apply, smul_eq_mul]
  rw [integral_neg, integral_neg]
  calc
    -∫ x : ℝ, star (f x) * deriv (prolateFlux lam g : ℝ → ℂ) x
        = ∫ x : ℝ, star (deriv f x) * prolateFlux lam g x := by
            rw [prolate_principal_green_identity]
            rw [hfluxg]
            simp only [neg_neg]
    _ = -∫ x : ℝ, star (deriv (prolateFlux lam f : ℝ → ℂ) x) * g x := by
          rw [prolate_principal_green_symmetric]
          ring

private theorem prolatePotential_pair_symmetric (lam : ℝ) (f g : 𝓢) :
    schwartzPairIntegral f (prolatePotential lam g) =
      schwartzPairIntegral (prolatePotential lam f) g := by
  rw [schwartzPairIntegral_apply, schwartzPairIntegral_apply]
  apply integral_congr_ae
  filter_upwards with x
  simp [prolatePotential,
    potentialCoeff_complex_temperate, smul_eq_mul, mul_assoc]
  ring

/-- The complete prolate differential expression is symmetric on the actual Schwartz core. -/
theorem prolateSchwartz_formal_symmetry (lam : ℝ) (f g : 𝓢) :
    schwartzPairIntegral (prolateSchwartz lam f) g =
      schwartzPairIntegral f (prolateSchwartz lam g) := by
  change schwartzPairIntegral (prolateKinetic lam f + prolatePotential lam f) g =
    schwartzPairIntegral f (prolateKinetic lam g + prolatePotential lam g)
  rw [pairIntegral_add_left, pairIntegral_add_right]
  rw [prolateKinetic_pair_symmetric, prolatePotential_pair_symmetric]

/-- The exact pointwise differential expression represented by `prolateSchwartz`. -/
theorem prolateSchwartz_apply (lam : ℝ) (f : 𝓢) (x : ℝ) :
    prolateSchwartz lam f x =
      -deriv (fun y : ℝ => (principalCoeff lam y : ℂ) * deriv f y) x
        + (potentialCoeff lam x : ℂ) * f x := by
  rw [prolateSchwartz_apply_flux]
  have hflux : (prolateFlux lam f : ℝ → ℂ) =
      fun y : ℝ => (principalCoeff lam y : ℂ) * deriv f y := by
    funext y
    simp [prolateFlux, SchwartzMap.smulLeftCLM_apply
      (principalCoeff_complex_temperate lam), SchwartzMap.derivCLM_apply, smul_eq_mul]
  rw [hflux]

/-- Expanding the divergence form gives the usual second-order expression. -/
theorem prolateSchwartz_apply_expanded (lam : ℝ) (f : 𝓢) (x : ℝ) :
    prolateSchwartz lam f x =
      ((x ^ 2 - lam ^ 2 : ℝ) : ℂ) * deriv (deriv f) x
        + (2 * x : ℂ) * deriv f x
        + (potentialCoeff lam x : ℂ) * f x := by
  rw [prolateSchwartz_apply]
  have hp : HasDerivAt (fun y : ℝ => (principalCoeff lam y : ℂ))
      ((-2 * x : ℝ) : ℂ) x := by
    have hconst : HasDerivAt (fun _ : ℝ => lam ^ 2) 0 x := hasDerivAt_const x (lam ^ 2)
    have hsq : HasDerivAt (fun y : ℝ => y ^ 2) (2 * x) x := by
      convert (hasDerivAt_id x).pow 2 using 1 <;> norm_num <;> funext y <;> rfl
    have hreal : HasDerivAt (fun y : ℝ => lam ^ 2 - y ^ 2) (-2 * x) x := by
      convert hconst.sub hsq using 1 <;> norm_num
    simpa [principalCoeff] using hreal.ofReal_comp
  have hprod := hp.mul ((SchwartzMap.derivCLM ℂ ℂ f).hasDerivAt x)
  have h := hprod.deriv
  have hfun : ⇑(SchwartzMap.derivCLM ℂ ℂ f) = deriv f := by
    ext y
    rfl
  rw [hfun] at h
  change -deriv ((fun y : ℝ => (principalCoeff lam y : ℂ)) * deriv f) x
      + (potentialCoeff lam x : ℂ) * f x = _
  rw [h]
  change -(((-2 * x : ℝ) : ℂ) * deriv f x
      + (principalCoeff lam x : ℂ) * deriv (deriv f) x)
      + (potentialCoeff lam x : ℂ) * f x = _
  simp only [principalCoeff]
  push_cast
  ring

/-- The differential expression followed by the same L² embedding. -/
def prolateSchwartzToL2 (lam : ℝ) : 𝓢 →ₗ[ℂ] L² :=
  schwartzToL2.comp (prolateSchwartz lam).toLinearMap

/-- Graph submodule generated by the actual pairs `(f, W_lam f)` from the Schwartz core. -/
def prolateCoreGraph (lam : ℝ) : Submodule ℂ (L² × L²) :=
  LinearMap.range (schwartzToL2.prod (prolateSchwartzToL2 lam))

/-- The Schwartz-core operator viewed as a partially defined operator on `L²(ℝ)`.

Its domain is exactly the image of Schwartz space in L², and its graph is the
range of the concrete differential-expression graph map above. -/
def prolateCore (lam : ℝ) : L² →ₗ.[ℂ] L² :=
  (prolateCoreGraph lam).toLinearPMap

/-- The graph construction is functional because the Schwartz embedding into L² is injective. -/
theorem prolateCoreGraph_functional (lam : ℝ) :
    ∀ z : L² × L², z ∈ prolateCoreGraph lam → z.1 = 0 → z.2 = 0 := by
  intro z hz hfirst
  rcases LinearMap.mem_range.mp hz with ⟨f, hf⟩
  have htoLp : schwartzToL2 f = 0 := by
    calc
      schwartzToL2 f = (schwartzToL2.prod (prolateSchwartzToL2 lam) f).1 := rfl
      _ = z.1 := congrArg Prod.fst hf
      _ = 0 := hfirst
  have hf0 : f = 0 := by
    apply (SchwartzMap.injective_toLp 2 (volume : Measure ℝ))
    exact htoLp
  subst f
  have hsnd := congrArg Prod.snd hf
  rw [← hsnd]
  simp [prolateSchwartzToL2]

/-- The partially defined core operator has exactly the graph generated by the
Schwartz differential expression. -/
theorem prolateCore_graph_eq (lam : ℝ) :
    (prolateCore lam).graph = prolateCoreGraph lam :=
  Submodule.toLinearPMap_graph_eq _ (prolateCoreGraph_functional lam)

/-- The operator domain is exactly the L² image of Schwartz space, not an
abstractly postulated dense subspace. -/
theorem prolateCore_domain_eq (lam : ℝ) :
    (prolateCore lam).domain = LinearMap.range schwartzToL2 := by
  rw [prolateCore, Submodule.toLinearPMap_domain]
  change (LinearMap.range (schwartzToL2.prod (prolateSchwartzToL2 lam))).map
      (LinearMap.fst ℂ L² L²) = LinearMap.range schwartzToL2
  rw [← LinearMap.range_comp, LinearMap.fst_prod]

/-- On every Schwartz-core vector, the partially defined `L²` operator acts by the
same `L²` class as the differential expression. -/
theorem prolateCore_apply (lam : ℝ) (f : 𝓢)
    (hdom : schwartzToL2 f ∈ (prolateCore lam).domain) :
    prolateCore lam ⟨schwartzToL2 f, hdom⟩ = prolateSchwartzToL2 lam f := by
  have hgraph : (schwartzToL2 f, prolateSchwartzToL2 lam f) ∈ (prolateCore lam).graph := by
    rw [prolateCore_graph_eq]
    exact LinearMap.mem_range.mpr ⟨f, rfl⟩
  rw [LinearPMap.mem_graph_iff] at hgraph
  obtain ⟨x, hx, hout⟩ := hgraph
  have hx' : x = ⟨schwartzToL2 f, hdom⟩ := Subtype.ext hx
  rw [hx'] at hout
  exact hout

/-- The operator on the concrete Schwartz image is symmetric in the L² inner product. -/
theorem prolateCore_isSymmetric (lam : ℝ) : IsSymmetric (prolateCore lam) := by
  intro x y
  have hxdom : (x : L²) ∈ LinearMap.range schwartzToL2 := by
    rw [← prolateCore_domain_eq lam]
    exact x.property
  have hydom : (y : L²) ∈ LinearMap.range schwartzToL2 := by
    rw [← prolateCore_domain_eq lam]
    exact y.property
  obtain ⟨f, hf⟩ := LinearMap.mem_range.mp hxdom
  obtain ⟨g, hg⟩ := LinearMap.mem_range.mp hydom
  have hdomf : schwartzToL2 f ∈ (prolateCore lam).domain := by
    rw [prolateCore_domain_eq]
    exact LinearMap.mem_range.mpr ⟨f, rfl⟩
  have hdomg : schwartzToL2 g ∈ (prolateCore lam).domain := by
    rw [prolateCore_domain_eq]
    exact LinearMap.mem_range.mpr ⟨g, rfl⟩
  have hxf : x = ⟨schwartzToL2 f,
      hdomf⟩ :=
    Subtype.ext hf.symm
  have hyg : y = ⟨schwartzToL2 g,
      hdomg⟩ :=
    Subtype.ext hg.symm
  rw [hxf, hyg]
  rw [prolateCore_apply lam f hdomf, prolateCore_apply lam g hdomg]
  change ⟪schwartzToL2 (prolateSchwartz lam f), schwartzToL2 g⟫_ℂ =
    ⟪schwartzToL2 f, schwartzToL2 (prolateSchwartz lam g)⟫_ℂ
  rw [schwartzToL2_inner, schwartzToL2_inner]
  exact prolateSchwartz_formal_symmetry lam f g

/-- The core operator has dense domain in `L²(ℝ)`. -/
theorem prolateCore_hasDenseDomain (lam : ℝ) : HasDenseDomain (prolateCore lam) := by
  rw [HasDenseDomain, prolateCore_domain_eq]
  change Dense (Set.range (fun f : 𝓢 => f.toLp 2 volume))
  exact SchwartzMap.denseRange_toLpCLM (p := 2) (μ := volume) (by norm_num)

/-- The concrete Schwartz-core realization of the prolate expression is
closable: its proved symmetry and dense domain satisfy the hypotheses of the
general closability theorem. -/
theorem prolateCore_isClosable (lam : ℝ) : (prolateCore lam).IsClosable :=
  isClosable_of_isSymmetric (prolateCore_isSymmetric lam)
    (prolateCore_hasDenseDomain lam)

/-- The minimal candidate is the graph closure of the concrete Schwartz-core
operator. This definition records the actual operator whose adjoint boundary
quotient must be analyzed; it does not identify that quotient with a coordinate
model. -/
def prolateWMin (lam : ℝ) : L² →ₗ.[ℂ] L² := (prolateCore lam).closure

/-- The graph closure still has dense domain because it extends the dense
Schwartz-core domain. -/
theorem prolateWMin_hasDenseDomain (lam : ℝ)
    : HasDenseDomain (prolateWMin lam) := by
  change HasDenseDomain ((prolateCore lam).closure)
  exact hasDenseDomain_closure (prolateCore_hasDenseDomain lam)

/-- Under its explicit closability witness, the minimal operator is exactly
closed by the graph-closure construction. -/
theorem prolateWMin_isClosed (lam : ℝ) : (prolateWMin lam).IsClosed := by
  change ((prolateCore lam).closure).IsClosed
  exact (prolateCore_isClosable lam).closure_isClosed

/-- The graph closure is symmetric because the dense Schwartz core is symmetric. -/
theorem prolateWMin_isSymmetric (lam : ℝ) : IsSymmetric (prolateWMin lam) := by
  change IsSymmetric ((prolateCore lam).closure)
  exact isSymmetric_closure (prolateCore_isSymmetric lam)
    (prolateCore_hasDenseDomain lam)

/-- Taking the adjoint commutes with the graph closure of this densely defined
closable Schwartz operator. -/
theorem prolateWMin_adjoint_eq_core_adjoint (lam : ℝ) :
    (prolateWMin lam)† = (prolateCore lam)† := by
  change ((prolateCore lam).closure)† = (prolateCore lam)†
  exact adjoint_closure_eq_adjoint
    ⟨prolateCore_hasDenseDomain lam, prolateCore_isClosable lam⟩

/-- The maximal operator associated with the concrete prolate Schwartz core is
its Hilbert-space adjoint. -/
def prolateWMax (lam : ℝ) : L² →ₗ.[ℂ] L² := (prolateCore lam)†

/-- The maximal operator is the adjoint of the closed minimal operator as
well as the adjoint of the Schwartz core. -/
theorem prolateWMax_eq_WMin_adjoint (lam : ℝ) :
    prolateWMax lam = (prolateWMin lam)† :=
  (prolateWMin_adjoint_eq_core_adjoint lam).symm

/-- The maximal domain is dense, since the symmetric core embeds in its
adjoint and the adjoint is unchanged by graph closure. -/
theorem prolateWMax_hasDenseDomain (lam : ℝ) : HasDenseDomain (prolateWMax lam) := by
  change HasDenseDomain ((prolateCore lam)†)
  have hd : Dense ((prolateCore lam).domain : Set L²) := prolateCore_hasDenseDomain lam
  have hle : prolateCore lam ≤ (prolateCore lam)† :=
    (prolateCore_isSymmetric lam).le_adjoint hd
  exact (prolateCore_hasDenseDomain lam).mono hle.1

/-- Weak, distributional characterization of the maximal domain: `ξ` belongs
to the adjoint domain exactly when applying the differential expression to
every Schwartz test function pairs against `ξ` as an L² vector `η`. -/
theorem prolateWMax_domain_iff_distributional (lam : ℝ) (ξ : L²) :
    ξ ∈ (prolateWMax lam).domain ↔
      ∃ η : L², ∀ f : 𝓢,
        ⟪η, schwartzToL2 f⟫_ℂ = ⟪ξ, prolateSchwartzToL2 lam f⟫_ℂ := by
  change ξ ∈ ((prolateCore lam)†).domain ↔ _
  constructor
  · intro hξ
    let y : (prolateCore lam)†.domain := ⟨ξ, hξ⟩
    refine ⟨(prolateCore lam)† y, fun f => ?_⟩
    have hfdom : schwartzToL2 f ∈ (prolateCore lam).domain := by
      rw [prolateCore_domain_eq]
      exact LinearMap.mem_range.mpr ⟨f, rfl⟩
    have hfa := adjoint_isFormalAdjoint
      (T := prolateCore lam) (prolateCore_hasDenseDomain lam) y
        ⟨schwartzToL2 f, hfdom⟩
    rw [prolateCore_apply lam f hfdom] at hfa
    exact hfa
  · rintro ⟨η, hη⟩
    apply mem_adjoint_domain_of_exists
    refine ⟨η, ?_⟩
    intro x
    obtain ⟨f, hf⟩ := LinearMap.mem_range.mp (by
      rw [← prolateCore_domain_eq lam]
      exact x.property)
    have hdom : schwartzToL2 f ∈ (prolateCore lam).domain := by
      rw [prolateCore_domain_eq]
      exact LinearMap.mem_range.mpr ⟨f, rfl⟩
    have hx : x = ⟨schwartzToL2 f, hdom⟩ := Subtype.ext hf.symm
    rw [hx, prolateCore_apply lam f hdom]
    exact hη f

/-- The interval indicator belongs to the maximal domain: its distributional
image is the cutoff potential. The proof uses the actual endpoint Green identity,
with the vanishing principal coefficient eliminating both endpoint terms. -/
theorem betaPlusL2_mem_WMax (lam : ℝ) (hl : 0 < lam) :
    betaPlusL2 lam ∈ (prolateWMax lam).domain := by
  apply (prolateWMax_domain_iff_distributional lam (betaPlusL2 lam)).2
  refine ⟨betaPlusImageL2 lam hl, ?_⟩
  intro f
  rw [betaPlusImageL2_inner_eq_setIntegral, betaPlusL2_inner_eq_setIntegral]
  have hcoe : (schwartzToL2 f : ℝ → ℂ) =ᵐ[volume] fun x => f x :=
    f.coeFn_toLp 2 volume
  have hleft :
      (∫ x in Set.Icc (-lam) lam,
        ⟪(potentialCoeff lam x : ℂ), (schwartzToL2 f : ℝ → ℂ) x⟫_ℂ ∂volume) =
      ∫ x in Set.Icc (-lam) lam, (potentialCoeff lam x : ℂ) * f x ∂volume := by
    apply setIntegral_congr_ae measurableSet_Icc
    filter_upwards [hcoe] with x hx
    intro _
    rw [RCLike.inner_apply, hx, Complex.conj_ofReal]
    ring
  rw [hleft]
  have hcoeW :
      (prolateSchwartzToL2 lam f : ℝ → ℂ) =ᵐ[volume]
        fun x => prolateSchwartz lam f x :=
    (prolateSchwartz lam f).coeFn_toLp 2 volume
  have hright :
      (∫ x in Set.Icc (-lam) lam,
        ⟪(1 : ℂ), (prolateSchwartzToL2 lam f : ℝ → ℂ) x⟫_ℂ ∂volume) =
      ∫ x in Set.Icc (-lam) lam, prolateSchwartz lam f x ∂volume := by
    apply setIntegral_congr_ae measurableSet_Icc
    filter_upwards [hcoeW] with x hx
    intro _
    rw [hx]
    simp [RCLike.inner_apply]
  rw [hright]
  have hpoint : ∀ x ∈ Set.Icc (-lam) lam,
      prolateSchwartz lam f x =
        -deriv (fun y : ℝ => (principalCoeff lam y : ℂ) * deriv f y) x
          + (potentialCoeff lam x : ℂ) * f x := by
    intro x _
    exact prolateSchwartz_apply lam f x
  rw [setIntegral_congr_fun measurableSet_Icc hpoint]
  let g : ℝ → ℂ := fun y => (principalCoeff lam y : ℂ) * deriv f y
  have hcoeffTop : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞)
      (fun y : ℝ => (principalCoeff lam y : ℂ)) := by
    change ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞)
      (Complex.ofRealCLM ∘ fun y : ℝ => principalCoeff lam y)
    exact Complex.ofRealCLM.contDiff.comp (by
      unfold principalCoeff
      fun_prop)
  have hcoeff : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞)
      (fun y : ℝ => (principalCoeff lam y : ℂ)) :=
    hcoeffTop
  have hderivf : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞)
      (deriv (f : ℝ → ℂ)) := by
    have hsmooth : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (f : ℝ → ℂ) := by
      exact_mod_cast f.smooth (⊤ : ℕ∞)
    exact (contDiff_infty_iff_deriv.mp hsmooth).2
  have hg : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) g := by
    dsimp [g]
    exact hcoeff.mul hderivf
  have hgd : ∀ x ∈ Set.uIcc (-lam) lam, DifferentiableAt ℝ g x := by
    intro x _
    exact hg.differentiable (by norm_num) x
  have hgc : Continuous (deriv g) := hg.continuous_deriv (by norm_num)
  have hderiv :
      ∫ x in Set.Icc (-lam) lam, deriv g x ∂volume = 0 := by
    rw [integral_Icc_eq_integral_Ioc,
      ← intervalIntegral.integral_of_le (by linarith : -lam ≤ lam)]
    rw [intervalIntegral.integral_deriv_eq_sub hgd hgc.continuousOn.intervalIntegrable]
    simp [g, principalCoeff]
  have hpotc : ContinuousOn
      (fun x : ℝ => (potentialCoeff lam x : ℂ) * f x) (Set.Icc (-lam) lam) := by
    fun_prop [potentialCoeff]
  have hderiv_neg :
      ∫ x in Set.Icc (-lam) lam, -deriv g x ∂volume = 0 := by
    calc
      ∫ x in Set.Icc (-lam) lam, -deriv g x ∂volume =
          -(∫ x in Set.Icc (-lam) lam, deriv g x ∂volume) := integral_neg _
      _ = 0 := by rw [hderiv]; simp
  rw [integral_add]
  · simpa [g] using hderiv_neg
  · exact hgc.continuousOn.neg.integrableOn_Icc
  · exact hpotc.integrableOn_Icc

/-- Schwartz functions lie in the adjoint domain by the actual integration by
parts symmetry proved on the core. -/
theorem prolateWMax_schwartz_mem_domain (lam : ℝ) (f : 𝓢) :
    schwartzToL2 f ∈ (prolateWMax lam).domain := by
  change schwartzToL2 f ∈ ((prolateCore lam)†).domain
  have hcore : schwartzToL2 f ∈ (prolateCore lam).domain := by
    rw [prolateCore_domain_eq]
    exact LinearMap.mem_range.mpr ⟨f, rfl⟩
  apply mem_adjoint_domain_of_exists
  refine ⟨prolateSchwartzToL2 lam f, ?_⟩
  intro x
  have h := (prolateCore_isSymmetric lam) ⟨schwartzToL2 f, hcore⟩ x
  rw [prolateCore_apply lam f hcore] at h
  exact h

/-- The maximal operator acts on every Schwartz vector by the original
differential expression. This is the operator-specific inclusion of the core
into its Hilbert-space adjoint. -/
theorem prolateWMax_apply_schwartz (lam : ℝ) (f : 𝓢) :
    prolateWMax lam ⟨schwartzToL2 f, prolateWMax_schwartz_mem_domain lam f⟩ =
      prolateSchwartzToL2 lam f := by
  have hcore : schwartzToL2 f ∈ (prolateCore lam).domain := by
    rw [prolateCore_domain_eq]
    exact LinearMap.mem_range.mpr ⟨f, rfl⟩
  apply adjoint_apply_eq (T := prolateCore lam) (prolateCore_hasDenseDomain lam)
    ⟨schwartzToL2 f, prolateWMax_schwartz_mem_domain lam f⟩
  intro x
  have h := (prolateCore_isSymmetric lam) ⟨schwartzToL2 f, hcore⟩ x
  rw [prolateCore_apply lam f hcore] at h
  exact h

/-- A weak `L²` eigenfunction for the differential expression is an actual
eigenvector of the maximal operator. This turns the distributional equation
tested on Schwartz functions into the operator-theoretic deficiency equation. -/
theorem prolateWMax_of_weak_eigenfunction (lam : ℝ) (μ : ℂ) (ξ : L²)
    (hweak : ∀ f : 𝓢,
      ⟪μ • ξ, schwartzToL2 f⟫_ℂ = ⟪ξ, prolateSchwartzToL2 lam f⟫_ℂ) :
    ∃ hξ : ξ ∈ (prolateWMax lam).domain,
      prolateWMax lam ⟨ξ, hξ⟩ = μ • ξ := by
  have hξ : ξ ∈ (prolateWMax lam).domain :=
    (prolateWMax_domain_iff_distributional lam ξ).2 ⟨μ • ξ, hweak⟩
  refine ⟨hξ, ?_⟩
  apply adjoint_apply_eq (T := prolateCore lam) (prolateCore_hasDenseDomain lam)
    ⟨ξ, hξ⟩
  intro x
  obtain ⟨f, hf⟩ := LinearMap.mem_range.mp (by
    rw [← prolateCore_domain_eq lam]
    exact x.property)
  have hdom : schwartzToL2 f ∈ (prolateCore lam).domain := by
    rw [prolateCore_domain_eq]
    exact LinearMap.mem_range.mpr ⟨f, rfl⟩
  have hx : x = ⟨schwartzToL2 f, hdom⟩ := Subtype.ext hf.symm
  rw [hx, prolateCore_apply lam f hdom]
  exact hweak f

/-- Exact weak formulation of maximal-operator eigenvectors, including the
deficiency parameters `μ = ±i`. -/
theorem prolateWMax_eigenvector_iff_weak (lam : ℝ) (μ : ℂ) (ξ : L²)
    (hξ : ξ ∈ (prolateWMax lam).domain) :
    prolateWMax lam ⟨ξ, hξ⟩ = μ • ξ ↔
      ∀ f : 𝓢,
        ⟪μ • ξ, schwartzToL2 f⟫_ℂ = ⟪ξ, prolateSchwartzToL2 lam f⟫_ℂ := by
  constructor
  · intro heig f
    have hfdom : schwartzToL2 f ∈ (prolateCore lam).domain := by
      rw [prolateCore_domain_eq]
      exact LinearMap.mem_range.mpr ⟨f, rfl⟩
    have hfa := adjoint_isFormalAdjoint (prolateCore_hasDenseDomain lam)
      ⟨ξ, hξ⟩ ⟨schwartzToL2 f, hfdom⟩
    have heig' : (prolateCore lam)† ⟨ξ, hξ⟩ = μ • ξ := heig
    rw [heig', prolateCore_apply lam f hfdom] at hfa
    exact hfa
  · intro hweak
    obtain ⟨hξ', hval⟩ := prolateWMax_of_weak_eigenfunction lam μ ξ hweak
    have hsub : (⟨ξ, hξ⟩ : (prolateWMax lam).domain) = ⟨ξ, hξ'⟩ :=
      Subtype.ext rfl
    rw [hsub]
    exact hval

/-- The Schwartz-core operator is included in its graph closure. -/
theorem prolateCore_le_WMin (lam : ℝ) : prolateCore lam ≤ prolateWMin lam := by
  change prolateCore lam ≤ (prolateCore lam).closure
  exact (prolateCore lam).le_closure

/-- Schwartz functions form a graph core for the actual minimal operator. -/
theorem prolateCore_isCore_for_WMin (lam : ℝ) :
    (prolateWMin lam).HasCore (prolateCore lam).domain := by
  change ((prolateCore lam).closure).HasCore (prolateCore lam).domain
  exact (prolateCore lam).closureHasCore

/-- The generic Lagrange boundary form of the actual closed minimal operator. -/
noncomputable def prolateBoundaryForm (lam : ℝ) :
    InfoGeometry.OperatorAlgebra.UnboundedLagrangeGreenBoundary.BoundarySpace
      (prolateWMin lam) →
    InfoGeometry.OperatorAlgebra.UnboundedLagrangeGreenBoundary.BoundarySpace
      (prolateWMin lam) → ℂ :=
  InfoGeometry.OperatorAlgebra.UnboundedLagrangeGreenBoundary.boundaryForm
    (prolateWMin lam) (prolateWMin_isSymmetric lam) (prolateWMin_hasDenseDomain lam)

end InfoGeometry.Canonical.ProlateDifferentialOperator
