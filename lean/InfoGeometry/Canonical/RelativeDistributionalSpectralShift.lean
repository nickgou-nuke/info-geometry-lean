/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/

import InfoGeometry.Canonical.VirtualSpectralMeasure
import InfoGeometry.Canonical.KleinVirtualSpectrumDescent
import InfoGeometry.Canonical.PrimeWeakHessian

set_option autoImplicit false
noncomputable section
namespace InfoGeometry.Canonical.RelativeDistributionalSpectralShift
open VirtualSpectralMeasure KleinVirtualSpectrumDescent MeasureTheory intervalIntegral
open scoped BigOperators

/-- Relative spectral multiplicity is an actual signed atomic spectrum. -/
def relative (w v : Spectrum) : Spectrum := w-v

/-- Sign convention: reference count minus perturbed count. -/
def shift (w : Spectrum) (x : ℝ) : ℝ :=
  -pairing (fun a => if a ≤ x then 1 else 0) w

theorem relative_cocycle (u v w : Spectrum) :
    relative u v + relative v w = relative u w := by
  unfold relative
  abel

theorem shift_add (u v : Spectrum) (x : ℝ) :
    shift (u+v) x = shift u x + shift v x := by
  unfold shift
  rw [map_add, neg_add]

theorem shift_relative (u v : Spectrum) (x : ℝ) :
    shift (relative u v) x = shift u x - shift v x := by
  unfold shift relative
  rw [map_sub]
  ring

theorem shift_single (a x : ℝ) (m : ℤ) :
    shift (Finsupp.single a m) x = -((m : ℝ) * if a ≤ x then 1 else 0) := by
  rw [shift, pairing_single]

/-- Changing the even/odd grading negates the relative spectral shift. -/
theorem relative_grade_swap_spectrum {ι κ : Type*} [Fintype ι] [Fintype κ]
    (e r : ι → ℝ) (o s : κ → ℝ) :
    relative (virtualSpectrum o e) (virtualSpectrum s r) =
      -relative (virtualSpectrum e o) (virtualSpectrum r s) := by
  rw [grade_swap_measure e o, grade_swap_measure r s]
  unfold relative
  abel

theorem relative_orientation_compatible (w v : Spectrum)
    (hw : EquivariantPolarizedPositivity.orientationCompatible w)
    (hv : EquivariantPolarizedPositivity.orientationCompatible v) :
    EquivariantPolarizedPositivity.orientationCompatible (relative w v) := by
  unfold EquivariantPolarizedPositivity.orientationCompatible at *
  change Finsupp.mapDomain (fun a : ℝ => -a) (w-v) = -(w-v)
  rw [Finsupp.mapDomain_sub]
  change EquivariantPolarizedPositivity.reflect w - EquivariantPolarizedPositivity.reflect v = -(w-v)
  rw [hw,hv]
  abel

theorem relative_orientation_chamber (w v : Spectrum)
    (hw : EquivariantPolarizedPositivity.orientationCompatible w)
    (hv : EquivariantPolarizedPositivity.orientationCompatible v) :
    relative w v = EquivariantPolarizedPositivity.positiveHalf (relative w v) -
      EquivariantPolarizedPositivity.reflect (EquivariantPolarizedPositivity.positiveHalf (relative w v)) :=
  EquivariantPolarizedPositivity.orientation_reconstruction _ (relative_orientation_compatible w v hw hv)

/-- A rank-zero relative perturbation has zero cumulative tail. -/
theorem rank_pairing (w : Spectrum) :
    pairing (fun _ => 1) w = (virtualRank w : ℝ) := by
  classical
  induction w using Finsupp.induction with
  | zero => simp
  | single_add a m w ha hm ih =>
    rw [map_add, map_add, pairing_single, ih]
    simp [virtualRank, Finsupp.liftAddHom_apply, Finsupp.sum_single_index]

theorem shift_right_tail (w : Spectrum) (x : ℝ) (hx : ∀ a ∈ w.support, a ≤ x) :
    shift w x = -(virtualRank w : ℝ) := by
  rw [← rank_pairing, shift, pairing_sum, pairing_sum]
  congr 1
  apply Finset.sum_congr rfl
  intro a ha
  rw [if_pos (hx a ha)]

theorem shift_left_tail (w : Spectrum) (x : ℝ) (hx : ∀ a ∈ w.support, x < a) :
    shift w x = 0 := by
  rw [shift, pairing_sum]
  rw [neg_eq_zero]
  apply Finset.sum_eq_zero
  intro a ha
  rw [if_neg (not_le.mpr (hx a ha)), mul_zero]

/-- The oriented interval pairing is the usual finite trace formula,
independently of the order of the two eigenvalues. -/
theorem relative_trace_formula {ι : Type*} [Fintype ι]
    (e r : ι → ℝ) (f f' : ℝ → ℝ)
    (hd : ∀ x, HasDerivAt f (f' x) x) (hc : Continuous f') :
    pairing f (relative (multiplicity e) (multiplicity r)) =
      ∑ i, ∫ x in r i..e i, f' x := by
  rw [relative, map_sub, pairing_multiplicity, pairing_multiplicity, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro i hi
  rw [integral_eq_sub_of_hasDerivAt (fun x _ => hd x) (hc.intervalIntegrable _ _)]

theorem relative_virtual_trace_formula {ι κ : Type*} [Fintype ι] [Fintype κ]
    (e r : ι → ℝ) (o s : κ → ℝ) (f f' : ℝ → ℝ)
    (hd : ∀ x, HasDerivAt f (f' x) x) (hc : Continuous f') :
    pairing f (relative (virtualSpectrum e o) (virtualSpectrum r s)) =
      (∑ i, ∫ x in r i..e i, f' x) - (∑ j, ∫ x in s j..o j, f' x) := by
  have he : relative (virtualSpectrum e o) (virtualSpectrum r s) =
      relative (multiplicity e) (multiplicity r) - relative (multiplicity o) (multiplicity s) := by
    unfold virtualSpectrum relative
    abel
  rw [he, map_sub, relative_trace_formula e r f f' hd hc,
    relative_trace_formula o s f f' hd hc]

theorem relative_virtual_rank_zero {ι κ : Type*} [Fintype ι] [Fintype κ]
    (e r : ι → ℝ) (o s : κ → ℝ) :
    virtualRank (relative (virtualSpectrum e o) (virtualSpectrum r s)) = 0 := by
  rw [relative, map_sub, virtual_rank, virtual_rank, sub_self]

/-- The actual cumulative shift density integrates to the atomic pairing on
a bounding interval, with the explicit boundary term for nonzero rank. -/
theorem cumulative_shift_trace (w : Spectrum) (L U : ℝ)
    (hLU : L ≤ U) (hs : ∀ a ∈ w.support, a ∈ Set.Icc L U)
    (f f' : ℝ → ℝ) (hd : ∀ x, HasDerivAt f (f' x) x) (hc : Continuous f') :
    (∫ x in L..U, shift w x * f' x) =
      pairing f w - (virtualRank w : ℝ) * f U := by
  -- shift is reference minus perturbed count: each atom contributes
  -- minus the upper interval integral. Use the lower-interval indicator
  -- after subtracting the full interval.
  have hi (a : ℝ) (ha : a ∈ w.support) :
      IntervalIntegrable (Set.indicator (Set.Iic a) f') volume L U := by
    exact ⟨(hc.intervalIntegrable L U).1.indicator measurableSet_Iic,
      (hc.intervalIntegrable L U).2.indicator measurableSet_Iic⟩
  have he (a : ℝ) (ha : a ∈ w.support) :
      (∫ x in L..U, (w a : ℝ) * (Set.indicator (Set.Iic a) f' x - f' x)) =
        (w a : ℝ)*(f a-f U) := by
    rw [intervalIntegral.integral_const_mul,
      intervalIntegral.integral_sub (hi a ha) (hc.intervalIntegrable L U),
      (show (∫ x in L..U, Set.indicator (Set.Iic a) f' x) = ∫ x in L..a, f' x from
        intervalIntegral.integral_indicator (f := f') (μ := volume) (hs a ha)),
      integral_eq_sub_of_hasDerivAt (fun x _ => hd x) (hc.intervalIntegrable L a),
      integral_eq_sub_of_hasDerivAt (fun x _ => hd x) (hc.intervalIntegrable L U)]
    ring
  -- Cumulative step at its jump can differ from the complementary
  -- indicator on one point, which is Lebesgue-null.
  have hpoint : (fun x => shift w x * f' x) =ᵐ[volume]
      (fun x => ∑ a ∈ w.support, (w a : ℝ) * (Set.indicator (Set.Iic a) f' x - f' x)) := by
    have hne : ∀ᵐ x : ℝ ∂volume, ∀ a ∈ w.support, x ≠ a := by
      rw [Filter.eventually_all_finset]
      intro a ha
      rw [ae_iff]
      simp
    filter_upwards [hne] with x hx
    rw [shift,pairing_sum, neg_mul, Finset.sum_mul, ← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro a ha
    by_cases h : a ≤ x
    · have h' : ¬ x ≤ a := fun h' => hx a ha (le_antisymm h' h)
      simp [h, Set.indicator_of_notMem (show x ∉ Set.Iic a from h'), mul_comm]
    · have h' : x ≤ a := le_of_lt (lt_of_not_ge h)
      simp [h, Set.indicator_of_mem (show x ∈ Set.Iic a from h')]
  rw [intervalIntegral.integral_congr_ae (hpoint.mono fun x hx _ => hx)]
  rw [intervalIntegral.integral_finsetSum]
  · rw [Finset.sum_congr rfl (fun a ha => he a ha)]
    rw [pairing_sum, ← rank_pairing, pairing_sum, Finset.sum_mul, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro a ha
    ring
  · intro a ha
    exact ((hi a ha).sub (hc.intervalIntegrable L U)).const_mul _

/-- An equal-rank relative spectrum cannot be a nonzero positive measure. -/
theorem nonnegative_rank_zero (w : Spectrum) (hw : ∀ a, 0 ≤ w a)
    (hr : virtualRank w = 0) : w = 0 := by
  ext a
  by_contra ha
  have ha' : a ∈ w.support := Finsupp.mem_support_iff.mpr (by simpa using ha)
  have hp : 0 < (w a : ℝ) := by exact_mod_cast lt_of_le_of_ne (hw a) (Ne.symm (Finsupp.mem_support_iff.mp ha'))
  have hsum : 0 < pairing (fun _ => 1) w := by
    rw [pairing_sum]
    simp only [mul_one]
    exact Finset.sum_pos' (fun b _ => by exact_mod_cast hw b) ⟨a,ha',hp⟩
  rw [rank_pairing,hr,Int.cast_zero] at hsum
  exact (lt_irrefl 0 hsum)

end InfoGeometry.Canonical.RelativeDistributionalSpectralShift
