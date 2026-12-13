/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/

import InfoGeometry.Analysis.BipolarSimplePoleResidues
import InfoGeometry.Analysis.TwoSheetPoleCancellation
import InfoGeometry.Analysis.SimplePoleRegularPart
import InfoGeometry.Analysis.BipolarWindingPeriodLattice
import InfoGeometry.Analysis.MeromorphicPolarLiouvilleCylinder
import InfoGeometry.Arithmetic.MeromorphicLogLocalSystem
import InfoGeometry.OperatorAlgebra.MeasuredGroupoidCocycle
import InfoGeometry.OperatorAlgebra.GerbeTwistedCurvatureTorsion
import InfoGeometry.Geometry.BilingualAnalyticity
import InfoGeometry.Canonical.ZeroHolonomyAnalyticity
import InfoGeometry.Canonical.BilingualRealHestenesDictionary
import InfoGeometry.Canonical.FiniteIncidenceGaussBonnetStokes
import InfoGeometry.Canonical.DiscreteGaussBonnetKleinBridge
import Mathlib.Analysis.Meromorphic.Order
import Mathlib.Analysis.Meromorphic.TrailingCoefficient
import Mathlib.Analysis.Meromorphic.Divisor
import Mathlib.Analysis.Meromorphic.LogDeriv
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.Topology.Covering.Basic
import Mathlib.Topology.Covering.Deck
import Mathlib.Topology.Covering.Quotient
import Mathlib.Analysis.Complex.CoveringMap

/-!
# Meromorphic residue, covering deck, and unified obstruction bridge (Corridor 2)

Bridges Corridor 2's meromorphic anomaly and covering-system owners to native Mathlib APIs
(`Analysis.Meromorphic.*`, `circleIntegral`, `Topology.Covering.*`, `Analysis.Complex.CoveringMap`)
and packages the 5-locus cohomological obstruction comparison across Corridor 2, `H²(G, 𝕋)`,
bundle-gerbe torsion, Krein signature flips vs. zero-holonomy, and discrete Gauss–Bonnet.

## `BUCKET 1 / 2 / 3` Scope
- **BUCKET 1:** `dlog01` simple-pole orders `-1` (`±1`);
  `_root_.deck expPunctured ≃* Multiplicative ℤ`; fiberwise `ℤ`-deck-equivariant `LogSheet ℂ`
  equivalence; `complexPowerCylinder` covering map; algebraic/finite 5-locus witnesses.
- **BUCKET 2:** `∮ z in C(a, R), f z = 2πi · r` under disc regularity hypotheses and
  `twin_pole_circleIntegral_cancellation` preserving channel `no_continuous_extension`.
- **BUCKET 3 (Quarantined):** Global Riemann–Hilbert monodromy equivalence on Riemann surfaces,
  arbitrary homologous-cycle residues, and Jankov–von Neumann standard Borel selection.
- **Topological note:** `LogSheet ℂ` is disconnected while `ℂ` is connected, so the bridge is a
  fiberwise `ℤ`-deck-equivariant bijection (continuous on `Complex.slitPlane`), never
  `LogSheet ℂ ≃ₜ ℂ`.
-/

noncomputable section

set_option autoImplicit false

open Filter Set Metric
open scoped Topology
open InfoGeometry.Analysis.BipolarLogDifferential
open InfoGeometry.Analysis.BipolarSimplePoleResidues
open InfoGeometry.Analysis.SimplePoleRegularPart
open InfoGeometry.Analysis.BipolarWindingPeriodLattice
open InfoGeometry.Analysis.MeromorphicPolarLiouvilleCylinder
open InfoGeometry.Arithmetic.MeromorphicLogLocalSystem

namespace InfoGeometry.Analysis.MeromorphicResidueCoveringBridge

/-! ## §1. Meromorphic pole order, trailing coefficient, and `circleIntegral` residue bridge -/

/-- A simple pole (`meromorphicOrderAt f a = -1`) certifies `HasSimplePoleCoefficientAt` with
its `meromorphicTrailingCoeffAt`. -/
theorem meromorphicAt_hasSimplePoleCoefficientAt
    {f : ℂ → ℂ} {a : ℂ} (hf : MeromorphicAt f a)
    (ho : meromorphicOrderAt f a = (-1 : ℤ)) :
    HasSimplePoleCoefficientAt f a (meromorphicTrailingCoeffAt f a) := by
  have ht := hf.tendsto_nhds_meromorphicTrailingCoeffAt
  have huntop : (meromorphicOrderAt f a).untop₀ = (-1 : ℤ) := by rw [ho]; simp
  refine ht.congr fun z => ?_
  simp [huntop, smul_eq_mul]

/-- When `meromorphicOrderAt f a = -1`, any `HasSimplePoleCoefficientAt f a r` agrees with the
nonzero `meromorphicTrailingCoeffAt`. -/
theorem meromorphicTrailingCoeffAt_eq_of_hasSimplePoleCoefficientAt
    {f : ℂ → ℂ} {a r : ℂ} (hf : MeromorphicAt f a)
    (ho : meromorphicOrderAt f a = (-1 : ℤ))
    (hr : HasSimplePoleCoefficientAt f a r) :
    meromorphicTrailingCoeffAt f a = r ∧ r ≠ 0 := by
  have heq : meromorphicTrailingCoeffAt f a = r :=
    (meromorphicAt_hasSimplePoleCoefficientAt hf ho).unique hr
  have hne : meromorphicTrailingCoeffAt f a ≠ 0 :=
    hf.meromorphicTrailingCoeffAt_ne_zero (by rw [ho]; exact WithTop.coe_ne_top)
  exact ⟨heq, heq ▸ hne⟩

/-- Local Laurent simple-pole decomposition into `r / (z - a) + g z` with analytic remainder `g`
constructed via `SimplePoleRegularPart.dslope`. -/
theorem meromorphicAt_simplePole_local_decomposition
    {f : ℂ → ℂ} {a r : ℂ} (hf : MeromorphicAt f a)
    (ho : meromorphicOrderAt f a = (-1 : ℤ))
    (hr : HasSimplePoleCoefficientAt f a r) :
    ∃ g : ℂ → ℂ, AnalyticAt ℂ g a ∧ f =ᶠ[𝓝[≠] a] fun z => r / (z - a) + g z := by
  obtain ⟨h, hh, _, hfeq⟩ := (meromorphicOrderAt_eq_int_iff hf).1 ho
  have hquot : HasSimplePoleCoefficientAt (fun z => h z / (z - a)) a (h a) :=
    quotient_coefficient hh.continuousAt
  have hquot_f : HasSimplePoleCoefficientAt (fun z => h z / (z - a)) a r := by
    apply hr.congr'
    filter_upwards [hfeq, self_mem_nhdsWithin] with z hfz hz
    have hza : z - a ≠ 0 := sub_ne_zero.mpr (by simpa using hz)
    rw [hfz, smul_eq_mul, zpow_neg, zpow_one]
    field_simp [hza]
  have har : h a = r := hquot.unique hquot_f
  refine ⟨dslope h a, analytic_regularPart hh, ?_⟩
  filter_upwards [hfeq, self_mem_nhdsWithin] with z hfz hz
  rw [hfz, smul_eq_mul, zpow_neg, zpow_one, mul_comm _ (h z), ← div_eq_mul_inv,
    quotient_eq_principal_add_regular h a z (by simpa using hz), har]

private lemma analyticAt_add_fn {f g : ℂ → ℂ} {z : ℂ}
    (hf : AnalyticAt ℂ f z) (hg : AnalyticAt ℂ g z) : AnalyticAt ℂ (fun w => f w + g w) z :=
  hf.add hg

private lemma analyticAt_sub_fn {f g : ℂ → ℂ} {z : ℂ}
    (hf : AnalyticAt ℂ f z) (hg : AnalyticAt ℂ g z) : AnalyticAt ℂ (fun w => f w - g w) z :=
  hf.sub hg

private lemma analyticAt_div_fn {f g : ℂ → ℂ} {z : ℂ}
    (hf : AnalyticAt ℂ f z) (hg : AnalyticAt ℂ g z) (h0 : g z ≠ 0) :
    AnalyticAt ℂ (fun w => f w / g w) z :=
  hf.div hg h0

private lemma meromorphicAt_zpow_smul_fn {f g : ℂ → ℂ} {a : ℂ} {n : ℤ}
    (hf : MeromorphicAt f a) (hg : MeromorphicAt g a) :
    MeromorphicAt (fun w => f w ^ n • g w) a :=
  (hf.zpow n).smul hg

private lemma meromorphicAt_sub_fn {f g : ℂ → ℂ} {a : ℂ}
    (hf : MeromorphicAt f a) (hg : MeromorphicAt g a) :
    MeromorphicAt (fun w => f w - g w) a :=
  hf.sub hg

private lemma continuousAt_div_fn {f g : ℂ → ℂ} {z : ℂ}
    (hf : ContinuousAt f z) (hg : ContinuousAt g z) (h0 : g z ≠ 0) :
    ContinuousAt (fun w => f w / g w) z :=
  hf.div hg h0

private lemma differentiableAt_div_fn {f g : ℂ → ℂ} {z : ℂ}
    (hf : DifferentiableAt ℂ f z) (hg : DifferentiableAt ℂ g z) (h0 : g z ≠ 0) :
    DifferentiableAt ℂ (fun w => f w / g w) z :=
  hf.div hg h0

/-- `dlog01` is meromorphic of order `-1` at `0` with trailing coefficient `+1`. -/
theorem dlog01_meromorphic_and_order_zero :
    MeromorphicAt dlog01 0 ∧
      meromorphicOrderAt dlog01 0 = (-1 : ℤ) ∧
      meromorphicTrailingCoeffAt dlog01 0 = 1 := by
  let g : ℂ → ℂ := fun z => 1 + z / (1 - z)
  have hg : AnalyticAt ℂ g 0 :=
    analyticAt_add_fn analyticAt_const
      (analyticAt_div_fn analyticAt_id (analyticAt_sub_fn analyticAt_const analyticAt_id) (by norm_num))
  have hg0 : g 0 = 1 := by simp [g]
  have heq : dlog01 =ᶠ[𝓝[≠] (0 : ℂ)] fun z => (z - 0) ^ (-1 : ℤ) • g z := by
    filter_upwards [self_mem_nhdsWithin] with z hz
    have hz0 : z ≠ 0 := by simpa using hz
    simp only [g, sub_zero, zpow_neg, zpow_one, smul_eq_mul, dlog01]
    rw [mul_add, mul_one, mul_div_assoc', inv_mul_cancel₀ hz0, one_div]
  have hm : MeromorphicAt dlog01 0 := by
    rw [MeromorphicAt.meromorphicAt_congr heq]
    exact meromorphicAt_zpow_smul_fn (meromorphicAt_sub_fn (MeromorphicAt.id 0) (MeromorphicAt.const 0 0)) hg.meromorphicAt
  exact ⟨hm, (meromorphicOrderAt_eq_int_iff hm).2 ⟨g, hg, by rw [hg0]; exact one_ne_zero, heq⟩,
    by rw [hg.meromorphicTrailingCoeffAt_of_ne_zero_of_eq_nhdsNE
      (by rw [hg0]; exact one_ne_zero) heq, hg0]⟩

/-- `dlog01` is meromorphic of order `-1` at `1` with trailing coefficient `-1`. -/
theorem dlog01_meromorphic_and_order_one :
    MeromorphicAt dlog01 1 ∧
      meromorphicOrderAt dlog01 1 = (-1 : ℤ) ∧
      meromorphicTrailingCoeffAt dlog01 1 = -1 := by
  let g : ℂ → ℂ := fun z => (z - 1) / z - 1
  have hg : AnalyticAt ℂ g 1 :=
    ((analyticAt_id.sub analyticAt_const).div analyticAt_id one_ne_zero).sub analyticAt_const
  have hg1 : g 1 = -1 := by simp [g]
  have hg_ne : g 1 ≠ 0 := by rw [hg1]; exact neg_ne_zero.mpr one_ne_zero
  have heq : dlog01 =ᶠ[𝓝[≠] (1 : ℂ)] fun z => (z - 1) ^ (-1 : ℤ) • g z := by
    filter_upwards [self_mem_nhdsWithin,
      nhdsWithin_le_nhds (eventually_ne_nhds (show (1 : ℂ) ≠ 0 by norm_num))] with z hz hz0
    have hz1 : z - 1 ≠ 0 := sub_ne_zero.mpr (by simpa using hz)
    simp only [g, zpow_neg, zpow_one, smul_eq_mul, dlog01, div_eq_mul_inv, mul_sub, mul_one]
    rw [show (1 - z)⁻¹ = -(z - 1)⁻¹ by rw [show 1 - z = -(z - 1) by ring, inv_neg]]
    field_simp [hz0, hz1]; ring
  have hm : MeromorphicAt dlog01 1 := by
    rw [MeromorphicAt.meromorphicAt_congr heq]
    exact meromorphicAt_zpow_smul_fn (meromorphicAt_sub_fn (MeromorphicAt.id 1) (MeromorphicAt.const 1 1)) hg.meromorphicAt
  exact ⟨hm, (meromorphicOrderAt_eq_int_iff hm).2 ⟨g, hg, hg_ne, heq⟩,
    by rw [hg.meromorphicTrailingCoeffAt_of_ne_zero_of_eq_nhdsNE hg_ne heq, hg1]⟩

/-- Exact Cauchy `circleIntegral` residue formula `∮ z in C(a, R), f z = 2πi · r` from
`HasSimplePoleCoefficientAt`. -/
theorem circleIntegral_eq_two_pi_I_mul_of_hasSimplePoleCoefficientAt
    {f : ℂ → ℂ} {a r : ℂ} {R : ℝ} {s : Set ℂ}
    (hR : 0 < R) (hs : s.Countable)
    (hc : ContinuousOn f (closedBall a R \ {a}))
    (hd : ∀ z ∈ (ball a R \ {a}) \ s, DifferentiableAt ℂ f z)
    (hr : HasSimplePoleCoefficientAt f a r) :
    (∮ z in C(a, R), f z) = (2 * Real.pi * Complex.I : ℂ) * r := by
  have hci :=
    Complex.circleIntegral_sub_center_inv_smul_of_differentiable_on_off_countable_of_tendsto
      hR hs ((continuousOn_id.sub continuousOn_const).mul hc)
      (fun z hz => (differentiableAt_id.sub_const a).mul (hd z hz)) hr
  simpa [smul_eq_mul] using (circleIntegral.integral_sub_inv_smul_sub_smul f a a R).symm.trans hci

/-- Specialization of `circleIntegral_eq_two_pi_I_mul_of_hasSimplePoleCoefficientAt` to
meromorphic order `-1` and `meromorphicTrailingCoeffAt`. -/
theorem circleIntegral_eq_two_pi_I_mul_meromorphicTrailingCoeffAt
    {f : ℂ → ℂ} {a : ℂ} {R : ℝ} {s : Set ℂ}
    (hR : 0 < R) (hs : s.Countable)
    (hc : ContinuousOn f (closedBall a R \ {a}))
    (hd : ∀ z ∈ (ball a R \ {a}) \ s, DifferentiableAt ℂ f z)
    (hf : MeromorphicAt f a) (ho : meromorphicOrderAt f a = (-1 : ℤ)) :
    (∮ z in C(a, R), f z) =
      (2 * Real.pi * Complex.I : ℂ) * meromorphicTrailingCoeffAt f a :=
  circleIntegral_eq_two_pi_I_mul_of_hasSimplePoleCoefficientAt hR hs hc hd
    (meromorphicAt_hasSimplePoleCoefficientAt hf ho)

private theorem dlog01_circleIntegral_of_hne {a r : ℂ} {R : ℝ} (hR0 : 0 < R)
    (hne : ∀ z ∈ closedBall a R \ {a}, z ≠ 0 ∧ 1 - z ≠ 0)
    (hr : HasSimplePoleCoefficientAt dlog01 a r) :
    (∮ z in C(a, R), dlog01 z) = (2 * Real.pi * Complex.I : ℂ) * r := by
  have hc : ContinuousOn dlog01 (closedBall a R \ {a}) := fun z hz => by
    have h1 : ContinuousAt (fun w : ℂ => 1 / w) z :=
      continuousAt_div_fn continuousAt_const continuousAt_id (hne z hz).1
    have h2 : ContinuousAt (fun w : ℂ => 1 / (1 - w)) z :=
      continuousAt_div_fn continuousAt_const (continuousAt_const.sub continuousAt_id) (hne z hz).2
    exact (h1.add h2).continuousWithinAt
  have hd : ∀ z ∈ (ball a R \ {a}) \ (∅ : Set ℂ), DifferentiableAt ℂ dlog01 z := fun z hz =>
    have hp := hne z ⟨ball_subset_closedBall hz.1.1, hz.1.2⟩
    (differentiableAt_div_fn (differentiableAt_const _) differentiableAt_id hp.1).add
      (differentiableAt_div_fn (differentiableAt_const _)
        ((differentiableAt_const _).sub differentiableAt_id) hp.2)
  exact circleIntegral_eq_two_pi_I_mul_of_hasSimplePoleCoefficientAt hR0 countable_empty hc hd hr

/-- For `0 < R < 1`, the contour integral of `dlog01` around `0` equals
`circulationPeriod originWinding` (`= 2πi`). -/
theorem circleIntegral_dlog01_zero {R : ℝ} (hR0 : 0 < R) (hR1 : R < 1) :
    (∮ z in C(0, R), dlog01 z) = circulationPeriod originWinding := by
  have hI := dlog01_circleIntegral_of_hne hR0 (fun z hz => ⟨by simpa using hz.2, fun h => by
    have hn : ‖z‖ < 1 := lt_of_le_of_lt (by simpa [mem_closedBall_iff_norm] using hz.1) hR1
    have h1 : z = 1 := by linear_combination -h
    rw [h1, norm_one] at hn; linarith⟩) dlog01_hasSimplePoleCoefficientAt_zero
  simpa [circulationPeriod_origin] using hI

/-- For `0 < R < 1`, the contour integral of `dlog01` around `1` equals
`circulationPeriod oneWinding` (`= -2πi`). -/
theorem circleIntegral_dlog01_one {R : ℝ} (hR0 : 0 < R) (hR1 : R < 1) :
    (∮ z in C(1, R), dlog01 z) = circulationPeriod oneWinding := by
  have hI := dlog01_circleIntegral_of_hne hR0 (fun z hz => ⟨fun h => by
    have hn : ‖z - 1‖ < 1 := lt_of_le_of_lt (mem_closedBall_iff_norm.mp hz.1) hR1
    rw [h, zero_sub, norm_neg, norm_one] at hn; linarith,
    sub_ne_zero.mpr (by simpa [eq_comm] using hz.2)⟩) dlog01_hasSimplePoleCoefficientAt_one
  rw [hI, circulationPeriod_one]; ring

/-- Twin-sheet reflection cancellation of contour integrals, preserving individual-channel
non-removability when the simple-pole residue is nonzero. -/
theorem twin_pole_circleIntegral_cancellation
    {uL uR : ℂ → ℂ} {a c rL rR : ℂ} {RL RR : ℝ} {sL sR : Set ℂ}
    (hRL : 0 < RL) (hRR : 0 < RR) (hsL : sL.Countable) (hsR : sR.Countable)
    (hcL : ContinuousOn uL (closedBall a RL \ {a}))
    (hcR : ContinuousOn uR (closedBall (c - a) RR \ {c - a}))
    (hdL : ∀ z ∈ (ball a RL \ {a}) \ sL, DifferentiableAt ℂ uL z)
    (hdR : ∀ z ∈ (ball (c - a) RR \ {c - a}) \ sR, DifferentiableAt ℂ uR z)
    (hL : HasSimplePoleCoefficientAt uL a rL) (hR : HasSimplePoleCoefficientAt uR (c - a) rR)
    (hseam : ∀ z, uR z = uL (c - z)) (hrL : rL ≠ 0) :
    (∮ z in C(a, RL), uL z) + (∮ z in C(c - a, RR), uR z) = 0 ∧
      (¬ ∃ g : ℂ → ℂ, ContinuousAt g a ∧ g =ᶠ[𝓝[≠] a] uL) ∧
      (¬ ∃ g : ℂ → ℂ, ContinuousAt g (c - a) ∧ g =ᶠ[𝓝[≠] (c - a)] uR) := by
  have hsum : rL + rR = 0 := twin_pole_cancellation hL hR hseam
  have hrR : rR ≠ 0 := fun hz => hrL (by simpa [hz] using hsum)
  rw [circleIntegral_eq_two_pi_I_mul_of_hasSimplePoleCoefficientAt hRL hsL hcL hdL hL,
    circleIntegral_eq_two_pi_I_mul_of_hasSimplePoleCoefficientAt hRR hsR hcR hdR hR]
  exact ⟨by rw [← mul_add, hsum, mul_zero],
    hL.no_continuous_extension hrL, hR.no_continuous_extension hrR⟩

/-! ## §2. Covering-space, `_root_.deck`, `LogSheet ℂ`, and cylinder covering bridge -/

/-- Punctured-plane exponential projection landing directly in `PuncturedCoordinate ℂ`. -/
def expPunctured (z : ℂ) : PuncturedCoordinate ℂ := ⟨Complex.exp z, z.exp_ne_zero⟩

/-- Deck translation `z ↦ z + k * (2πi)` as a self-homeomorphism of `ℂ`. -/
def expDeckTranslateHomeo (k : ℤ) : ℂ ≃ₜ ℂ where
  toFun z := z + (k : ℂ) * (2 * Real.pi * Complex.I)
  invFun z := z - (k : ℂ) * (2 * Real.pi * Complex.I)
  left_inv z := by ring
  right_inv z := by ring
  continuous_toFun := continuous_id.add continuous_const
  continuous_invFun := continuous_id.sub continuous_const

/-- Each integer translation `z ↦ z + k * (2πi)` lies in `_root_.deck expPunctured`. -/
def expDeckTranslate (k : ℤ) : _root_.deck expPunctured :=
  ⟨expDeckTranslateHomeo k, by
    ext z
    simp [expPunctured, expDeckTranslateHomeo, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I]⟩

private theorem two_pi_I_ne_zero : (2 * Real.pi * Complex.I : ℂ) ≠ 0 := by
  simp [Real.pi_ne_zero, Complex.I_ne_zero]

private theorem exp_deck_eval_zero (h : _root_.deck expPunctured) :
    Complex.exp ((h : ℂ ≃ₜ ℂ) 0) = 1 := by
  have hc := congrArg Subtype.val (congrFun h.2 0)
  simpa [expPunctured, Complex.exp_zero] using hc

private def expDeckKey (h : _root_.deck expPunctured) : ℤ :=
  Classical.choose (Complex.exp_eq_one_iff.mp (exp_deck_eval_zero h))

private theorem expDeckKey_spec (h : _root_.deck expPunctured) :
    (h : ℂ ≃ₜ ℂ) 0 = (expDeckKey h : ℂ) * (2 * Real.pi * Complex.I) :=
  Classical.choose_spec (Complex.exp_eq_one_iff.mp (exp_deck_eval_zero h))

/-- Multiplicative isomorphism `Multiplicative ℤ ≃* _root_.deck expPunctured`. -/
def intToExpDeck : Multiplicative ℤ ≃* _root_.deck expPunctured where
  toFun m := expDeckTranslate (Multiplicative.toAdd m)
  invFun h := Multiplicative.ofAdd (expDeckKey h)
  left_inv m := by
    have h0 : (expDeckTranslate (Multiplicative.toAdd m) : ℂ ≃ₜ ℂ) 0 =
        ((Multiplicative.toAdd m : ℤ) : ℂ) * (2 * Real.pi * Complex.I) := by
      simp [expDeckTranslate, expDeckTranslateHomeo]
    have hex := (expDeckKey_spec (expDeckTranslate (Multiplicative.toAdd m))).symm.trans h0
    have hℤ : expDeckKey (expDeckTranslate (Multiplicative.toAdd m)) = Multiplicative.toAdd m :=
      Int.cast_injective (mul_right_cancel₀ two_pi_I_ne_zero hex)
    change Multiplicative.ofAdd (expDeckKey (expDeckTranslate (Multiplicative.toAdd m))) = m
    rw [hℤ]
    exact ofAdd_toAdd m
  right_inv h := by
    let k : ℤ := expDeckKey h
    have hcomp : expPunctured ∘ (h : ℂ → ℂ) = expPunctured ∘ (expDeckTranslate k : ℂ → ℂ) := by
      rw [h.2, (expDeckTranslate k).2]
    have h0 : (h : ℂ ≃ₜ ℂ) 0 = (expDeckTranslate k : ℂ ≃ₜ ℂ) 0 := by
      rw [expDeckKey_spec h]
      simp [k, expDeckTranslate, expDeckTranslateHomeo]
    ext z
    exact (congrFun (Complex.isCoveringMap_exp.eq_of_comp_eq (h : ℂ ≃ₜ ℂ).continuous
      (expDeckTranslate k : ℂ ≃ₜ ℂ).continuous hcomp 0 h0) z).symm
  map_mul' m n := by
    ext z
    change z + ((Multiplicative.toAdd (m * n) : ℤ) : ℂ) * (2 * Real.pi * Complex.I) =
      (z + ((Multiplicative.toAdd n : ℤ) : ℂ) * (2 * Real.pi * Complex.I)) +
        ((Multiplicative.toAdd m : ℤ) : ℂ) * (2 * Real.pi * Complex.I)
    simp only [toAdd_mul, Int.cast_add]
    ring

/-- Explicit group isomorphism `_root_.deck expPunctured ≃* Multiplicative ℤ`. -/
def expDeckEquivInt : _root_.deck expPunctured ≃* Multiplicative ℤ := intToExpDeck.symm

/-- `_root_.deck expPunctured` agrees canonically with `_root_.deck Complex.exp`. -/
def expDeckEquivExp : _root_.deck expPunctured ≃* _root_.deck Complex.exp where
  toFun h := ⟨(h : ℂ ≃ₜ ℂ), by ext z; exact congrArg Subtype.val (congrFun h.2 z)⟩
  invFun h := ⟨(h : ℂ ≃ₜ ℂ), by ext z; exact congrFun h.2 z⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_mul' _ _ := rfl

/-- Each fiber of `expPunctured` over `w : PuncturedCoordinate ℂ` is equivalent to `ℤ` via
Mathlib's `IsAddQuotientCoveringMap.fiberEquivAddGroup`. -/
def expFiberEquivInt (w : PuncturedCoordinate ℂ) : (expPunctured ⁻¹' {w}) ≃ ℤ :=
  let base : expPunctured ⁻¹' {w} := ⟨Complex.log w.1, Subtype.ext (Complex.exp_log w.2)⟩
  let e1 := Complex.isAddQuotientCoveringMap_exp.fiberEquivAddGroup base
  let e2 : ℤ ≃ AddSubgroup.zmultiples (2 * Real.pi * Complex.I) :=
    Equiv.ofBijective (fun k : ℤ => (⟨k • (2 * Real.pi * Complex.I), k, rfl⟩ : _))
      ⟨fun a b hab => Int.cast_injective (mul_right_cancel₀ two_pi_I_ne_zero
          (by simpa [zsmul_eq_mul] using congrArg Subtype.val hab)),
       fun ⟨_, k, hk⟩ => ⟨k, Subtype.ext hk⟩⟩
  e1.trans e2.symm

private theorem exp_fiber_eq (p : {p : PuncturedCoordinate ℂ × ℂ // expPunctured p.2 = p.1}) :
    Complex.exp p.1.2 = Complex.exp (Complex.log p.1.1.1) :=
  (congrArg Subtype.val p.2).trans (Complex.exp_log p.1.1.2).symm

private def expFiberKey (p : {p : PuncturedCoordinate ℂ × ℂ // expPunctured p.2 = p.1}) : ℤ :=
  Classical.choose (Complex.exp_eq_exp_iff_exists_int.mp (exp_fiber_eq p))

private theorem expFiberKey_spec
    (p : {p : PuncturedCoordinate ℂ × ℂ // expPunctured p.2 = p.1}) :
    p.1.2 = Complex.log p.1.1.1 + (expFiberKey p : ℂ) * (2 * Real.pi * Complex.I) :=
  Classical.choose_spec (Complex.exp_eq_exp_iff_exists_int.mp (exp_fiber_eq p))

/-- Fiberwise `ℤ`-deck-equivariant equivalence between `LogSheet ℂ` and the pullback bundle of
`expPunctured` fibers. (Discrete fiber bijection; NOT a global homeomorphism `LogSheet ℂ ≃ₜ ℂ`.) -/
def logSheetEquivExpFiber :
    LogSheet ℂ ≃ {p : PuncturedCoordinate ℂ × ℂ // expPunctured p.2 = p.1} where
  toFun x :=
    ⟨(x.1, Complex.log x.1.1 + (x.2 : ℂ) * (2 * Real.pi * Complex.I)), by
      ext; simp [expPunctured, Complex.exp_add, Complex.exp_log x.1.2,
        Complex.exp_int_mul_two_pi_mul_I]⟩
  invFun p := (p.1.1, expFiberKey p)
  left_inv x := by
    ext
    · rfl
    · let p : {p : PuncturedCoordinate ℂ × ℂ // expPunctured p.2 = p.1} :=
        ⟨(x.1, Complex.log x.1.1 + (x.2 : ℂ) * (2 * Real.pi * Complex.I)), by
          ext; simp [expPunctured, Complex.exp_add, Complex.exp_log x.1.2,
            Complex.exp_int_mul_two_pi_mul_I]⟩
      have hex : Complex.log x.1.1 + (x.2 : ℂ) * (2 * Real.pi * Complex.I) =
          Complex.log x.1.1 + (expFiberKey p : ℂ) * (2 * Real.pi * Complex.I) :=
        expFiberKey_spec p
      have hex' : (expFiberKey p : ℂ) * (2 * Real.pi * Complex.I) =
          (x.2 : ℂ) * (2 * Real.pi * Complex.I) := by
        linear_combination -hex
      exact Int.cast_injective (mul_right_cancel₀ two_pi_I_ne_zero hex')
  right_inv p := by
    ext
    · rfl
    · change Complex.log p.1.1.1 + (expFiberKey p : ℂ) * (2 * Real.pi * Complex.I) = p.1.2
      exact (expFiberKey_spec p).symm

/-- `logSheetEquivExpFiber` intertwines `(logSheetDeckAction ℂ).deck n` with `intToExpDeck`. -/
theorem logSheetEquivExpFiber_deck_equivariant (n : ℤ) (x : LogSheet ℂ) :
    (logSheetEquivExpFiber ((logSheetDeckAction ℂ).deck n x)).1.2 =
      (intToExpDeck (Multiplicative.ofAdd n) : ℂ → ℂ) (logSheetEquivExpFiber x).1.2 := by
  change Complex.log x.1.1 + ((x.2 + n : ℤ) : ℂ) * (2 * Real.pi * Complex.I) =
    (Complex.log x.1.1 + (x.2 : ℂ) * (2 * Real.pi * Complex.I)) +
      ((Multiplicative.toAdd (Multiplicative.ofAdd n) : ℤ) : ℂ) * (2 * Real.pi * Complex.I)
  rw [toAdd_ofAdd]
  push_cast
  ring

/-- On `{x : LogSheet ℂ | x.1.1 ∈ Complex.slitPlane}`, the lifted coordinate is continuous. -/
theorem logSheetEquivExpFiber_continuousOn_slitPlane :
    ContinuousOn (fun x : LogSheet ℂ => (logSheetEquivExpFiber x).1.2)
      {x : LogSheet ℂ | x.1.1 ∈ Complex.slitPlane} := by
  intro x hx
  have hlog : ContinuousAt (fun y : LogSheet ℂ => Complex.log y.1.1) x :=
    ((continuousAt_clog hx).comp continuous_subtype_val.continuousAt).comp
      continuous_fst.continuousAt
  have hshift : ContinuousAt (fun y : LogSheet ℂ => (y.2 : ℂ) * (2 * Real.pi * Complex.I)) x :=
    ((continuous_of_discreteTopology (α := ℤ)).continuousAt.comp continuous_snd.continuousAt).mul
      continuousAt_const
  exact (hlog.add hshift).continuousWithinAt

/-- The power cylinder `s ↦ b * q ^ (-s)` from `exists_complexPowerCylinder` is a genuine
Mathlib `IsAddQuotientCoveringMap` onto `PuncturedCoordinate ℂ`. -/
theorem complexPowerCylinder_isAddQuotientCoveringMap (q : ℝ) (hq : 1 < q) (b : ℂˣ) :
    let P := AddSubgroup.zmultiples (2 * (Real.pi : ℂ) * Complex.I / (Real.log q : ℂ))
    IsAddQuotientCoveringMap
      (fun s : ℂ =>
        (⟨(b : ℂ) * (q : ℂ) ^ (-s),
          mul_ne_zero b.ne_zero (Complex.cpow_ne_zero_iff.mpr
            (Or.inl (Complex.ofReal_ne_zero.mpr (zero_lt_one.trans hq).ne')))⟩ :
          PuncturedCoordinate ℂ)) P := by
  intro P
  obtain ⟨e, he⟩ := exists_complexPowerCylinder q hq b
  have hdisc : IsDiscrete (P : Set ℂ) :=
    ⟨NormedSpace.discreteTopology_zmultiples (2 * (Real.pi : ℂ) * Complex.I / (Real.log q : ℂ))⟩
  have hcov := (AddSubgroup.isAddQuotientCoveringMap_of_comm P hdisc).homeomorph_comp
    (e.trans (unitsHomeomorphNeZero (G₀ := ℂ)))
  convert hcov using 1
  ext s
  exact (he s).symm

/-! ## §3. Unified 5-Locus Cohomological Obstruction Comparison & `BUCKET 1/2/3` Scope -/

section ObstructionComparison

open InfoGeometry.OperatorAlgebra.MeasuredGroupoidCocycle
open InfoGeometry.OperatorAlgebra.GerbeTwistedCurvatureTorsion
open InfoGeometry.Canonical.BilingualRealHestenesDictionary
open InfoGeometry.Canonical.ZeroHolonomyAnalyticity
open InfoGeometry.Canonical.FiniteIncidenceGaussBonnetStokes
open DiscreteGaussBonnetKleinBridge

/-- Locus (a): Meromorphic simple-pole residue, non-removability, and `ℤ`-deck monodromy. -/
def MeromorphicZDeckObstructionLocus : Prop :=
  (HasSimplePoleCoefficientAt dlog01 0 1 ∧ HasSimplePoleCoefficientAt dlog01 1 (-1)) ∧
    (¬ ∃ g : ℂ → ℂ, ContinuousAt g 0 ∧ g =ᶠ[𝓝[≠] 0] dlog01) ∧
    (¬ ∃ g : ℂ → ℂ, ContinuousAt g 1 ∧ g =ᶠ[𝓝[≠] 1] dlog01) ∧
    Nonempty (_root_.deck expPunctured ≃* Multiplicative ℤ)

/-- Locus (b): Groupoid 2-cocycle twist `[σ] ∈ H²(G, 𝕋)` (`MeasuredGroupoidCocycle`). -/
def GroupoidTwoCocycleObstructionLocus : Prop :=
  (∀ t, (trivialTwoCocycle kleinFourRelation).toFun t = 1) ∧
    (kleinFourTwoCocycle.toFun
      ⟨(kleinFourPt (0, 0), kleinFourPt (1, 1), kleinFourPt (1, 0)), trivial, trivial⟩ ≠ 1)

/-- Locus (c): Čech bundle-gerbe transition defect & order-4 torsion anomaly. -/
def BundleGerbeCurvingObstructionLocus : Prop :=
  (torsionAnomaly ≠ 1 ∧ torsionAnomaly ^ 2 = -1 ∧ torsionAnomaly ^ 4 = 1) ∧
    (∀ (G : Type) [Group G] (a b c d e f : G),
      gerbeDefect a b d * gerbeDefect d c f = conjugate a (gerbeDefect b c e) * gerbeDefect a e f)

/-- Locus (d): `Cl(1,1)` Krein signature flip paired with regular zero-holonomy analyticity. -/
def KreinAndRegularZeroHolonomyLocus : Prop :=
  (∀ (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
      (u v : InfoGeometry.Krein.DoubledSpace E),
      InfoGeometry.Krein.KreinSpace.kreinInner ((InfoGeometry.Krein.clockAxis (E := E)) u)
          ((InfoGeometry.Krein.clockAxis (E := E)) v) =
        -InfoGeometry.Krein.KreinSpace.kreinInner u v) ∧
    (∀ (f : ℂ → ℂ) (U : Set ℂ), Complex.IsConservativeOn f U ↔ ZeroRectangularHolonomyOn f U)

/-- Locus (e): Discrete Gauss–Bonnet incidence curvature & Klein-bottle `5–7` dipole pairing. -/
def DiscreteGaussBonnetObstructionLocus : Prop :=
  (∀ L : HexagonalLatticeWithDefects,
    L.totalDiscreteCurvature = 6 * HexagonalLatticeWithDefects.eulerCharacteristicKleinBottle →
      L.N5 = L.N7) ∧
    (∀ (horizontal vertical : ℕ → ℕ → ℝ) (M N : ℕ),
      (∑ i ∈ Finset.range M, ∑ j ∈ Finset.range N, cellCirculation horizontal vertical i j) =
        (∑ i ∈ Finset.range M, (horizontal i 0 - horizontal i N)) +
          (∑ j ∈ Finset.range N, (vertical M j - vertical 0 j)))

/-- Unified 5-locus cohomological obstruction comparison across Corridor 2, `H²(G, 𝕋)`,
bundle-gerbe torsion, Krein/zero-holonomy duality, and discrete Gauss–Bonnet defects. -/
theorem corridor2_unified_obstruction_comparison :
    MeromorphicZDeckObstructionLocus ∧ GroupoidTwoCocycleObstructionLocus ∧
      BundleGerbeCurvingObstructionLocus ∧ KreinAndRegularZeroHolonomyLocus ∧
      DiscreteGaussBonnetObstructionLocus :=
  ⟨⟨dlog01_simplePoleCoefficient_pair, bipolar_balanced_but_no_continuous_extensions.1,
      bipolar_balanced_but_no_continuous_extensions.2, ⟨expDeckEquivInt⟩⟩,
   ⟨fun _ => rfl, kleinFourTwoCocycle_nontrivial⟩,
   ⟨⟨torsionAnomaly_exact_order_four.1, torsionAnomaly_exact_order_four.2.1,
        torsionAnomaly_exact_order_four.2.2.2⟩,
      fun _ _ a b c d e f => gerbeDefect_tetrahedral a b c d e f⟩,
   ⟨fun _ _ _ _ u v => realPhaseAxis_kreinInner_comp u v,
      fun _ _ => isConservativeOn_iff_zeroRectangularHolonomyOn⟩,
   ⟨fun L h => HexagonalLatticeWithDefects.klein_bottle_forces_5_7_dipole_pairing L h,
      fun horizontal vertical M N => rectangular_stokes horizontal vertical M N⟩⟩

/-- Explicit `BUCKET 1 / 2` boundary certificate: diagonal winding `(n, n)` cancels the
global period readout while each puncture retains its contour residue and non-removability. -/
theorem corridor2_bucket2_cancellation_boundary (n : ℤ) {R : ℝ} (hR0 : 0 < R) (hR1 : R < 1) :
    circulationPeriod (diagonalWinding n) = 0 ∧
      (∮ z in C(0, R), dlog01 z) + (∮ z in C(1, R), dlog01 z) = 0 ∧
      (¬ ∃ g : ℂ → ℂ, ContinuousAt g 0 ∧ g =ᶠ[𝓝[≠] 0] dlog01) := by
  refine ⟨circulationPeriod_diagonal n, ?_, bipolar_balanced_but_no_continuous_extensions.1⟩
  rw [circleIntegral_dlog01_zero hR0 hR1, circleIntegral_dlog01_one hR0 hR1,
    circulationPeriod_origin, circulationPeriod_one, add_neg_cancel]

end ObstructionComparison

end InfoGeometry.Analysis.MeromorphicResidueCoveringBridge
