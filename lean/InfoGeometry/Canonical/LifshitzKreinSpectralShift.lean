/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/

import InfoGeometry.Canonical.PeirceSchurRelativeDeterminant
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

set_option autoImplicit false

open scoped BigOperators Matrix

namespace InfoGeometry.Canonical.LifshitzKreinSpectralShift

open PeirceSchurRelativeDeterminant GradedPeirceModularIndex

noncomputable section

/-! ## 0. Scalar Helpers & Non-Commutativity Witness -/

private lemma scalar_sq_sum_eq_zero_iff {ι : Type*} (s : Finset ι) (f : ι → ℝ) :
    (∑ i ∈ s, (f i) ^ 2) = 0 ↔ ∀ i ∈ s, f i = 0 := by
  constructor
  · intro h i hi
    have hnn : ∀ j ∈ s, 0 ≤ (f j) ^ 2 := fun j _ => sq_nonneg (f j)
    have hsq0 : (f i) ^ 2 = 0 := (Finset.sum_eq_zero_iff_of_nonneg hnn).mp h i hi
    exact sq_eq_zero_iff.mp hsq0
  · intro h
    exact Finset.sum_eq_zero fun i hi => by rw [h i hi]; ring

/-- Concrete 2×2 real matrix witness confirming non-commutativity of the carrier. -/
def lifshitzKreinWitnessA : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j => if i = 0 ∧ j = 1 then 1 else 0

/-- Second concrete 2×2 real matrix witness. -/
def lifshitzKreinWitnessB : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j => if i = 1 ∧ j = 0 then 1 else 0

theorem lifshitzKrein_mat2_noncomm_witness :
    lifshitzKreinWitnessA * lifshitzKreinWitnessB ≠
      lifshitzKreinWitnessB * lifshitzKreinWitnessA := by
  intro h
  have h00 := congr_fun (congr_fun h 0) 0
  simp [lifshitzKreinWitnessA, lifshitzKreinWitnessB, Matrix.mul_apply] at h00

/-! ## 1. Compactly Supported Krein Spectral Shift Step Function -/

/-- Krein spectral shift step function `ξ(t) = #{i : eH i > t} - #{i : eH₀ i > t}` for
    equal-dimension real spectra `eH, eH₀ : ι → ℝ`. -/
def spectralShift {ι : Type*} [Fintype ι] (eH eH0 : ι → ℝ) (t : ℝ) : ℝ :=
  ∑ i : ι, ((if t < eH i then (1 : ℝ) else 0) - (if t < eH0 i then (1 : ℝ) else 0))

/-- Compact support (left): below every eigenvalue, `ξ(t) = 0` by equal ambient dimensions. -/
theorem spectralShift_eq_zero_of_lt {ι : Type*} [Fintype ι] {eH eH0 : ι → ℝ} {t : ℝ}
    (hH : ∀ i, t < eH i) (hH0 : ∀ i, t < eH0 i) :
    spectralShift eH eH0 t = 0 := by
  unfold spectralShift
  refine Finset.sum_eq_zero fun i _ => ?_
  rw [ite_eq_left (hH i), ite_eq_left (hH0 i), sub_self]

/-- Compact support (right): above or at every eigenvalue, `ξ(t) = 0`. -/
theorem spectralShift_eq_zero_of_ge {ι : Type*} [Fintype ι] {eH eH0 : ι → ℝ} {t : ℝ}
    (hH : ∀ i, eH i ≤ t) (hH0 : ∀ i, eH0 i ≤ t) :
    spectralShift eH eH0 t = 0 := by
  unfold spectralShift
  refine Finset.sum_eq_zero fun i _ => ?_
  rw [ite_eq_right (not_lt_of_ge (hH i)), ite_eq_right (not_lt_of_ge (hH0 i)), sub_self]

private lemma intervalIntegral_finset_sum_lk {ι : Type*} (s : Finset ι) {f : ι → ℝ → ℝ}
    {a b : ℝ} (hf : ∀ i ∈ s, IntervalIntegrable (f i) MeasureTheory.volume a b) :
    (∫ t in a..b, ∑ i ∈ s, f i t) = ∑ i ∈ s, ∫ t in a..b, f i t := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    have h1 : IntervalIntegrable (f i) MeasureTheory.volume a b := hf i (Finset.mem_insert_self i s)
    have h2 : IntervalIntegrable (fun t => ∑ j ∈ s, f j t) MeasureTheory.volume a b := by
      have hsum : (∑ j ∈ s, f j) = fun t => ∑ j ∈ s, f j t := funext fun t => Finset.sum_apply t s f
      rw [← hsum]
      exact IntervalIntegrable.sum s fun j hj => hf j (Finset.mem_insert_of_mem hj)
    have hcongr :
        (∫ t in a..b, ∑ j ∈ insert i s, f j t) =
          ∫ t in a..b, f i t + ∑ j ∈ s, f j t :=
      intervalIntegral.integral_congr fun t _ => Finset.sum_insert hi
    rw [hcongr, intervalIntegral.integral_add h1 h2,
        ih fun j hj => hf j (Finset.mem_insert_of_mem hj), Finset.sum_insert hi]

private lemma step_mul_integrable {g : ℝ → ℝ} {a b r : ℝ}
    (har : a ≤ r) (hrb : r ≤ b) (hg : ContinuousOn g (Set.uIcc a r)) :
    IntervalIntegrable (fun t : ℝ => g t * (if t < r then (1 : ℝ) else 0))
      MeasureTheory.volume a b := by
  have hne : ∀ᵐ t ∂MeasureTheory.volume, t ≠ r := by
    rw [MeasureTheory.ae_iff]
    simp
  have hL : IntervalIntegrable (fun t : ℝ => g t * (if t < r then (1 : ℝ) else 0))
      MeasureTheory.volume a r := by
    refine hg.intervalIntegrable.congr_ae ?_
    change g =ᵐ[MeasureTheory.volume.restrict (Set.uIoc a r)] _
    rw [Set.uIoc_of_le har, Filter.EventuallyEq, MeasureTheory.ae_restrict_iff' measurableSet_Ioc]
    filter_upwards [hne] with t ht hmem
    rw [ite_eq_left (lt_of_le_of_ne hmem.2 ht), mul_one]
  have hR : IntervalIntegrable (fun t : ℝ => g t * (if t < r then (1 : ℝ) else 0))
      MeasureTheory.volume r b := by
    refine (intervalIntegrable_const (c := (0 : ℝ))).congr_ae ?_
    refine MeasureTheory.ae_restrict_of_forall_mem measurableSet_Ioc fun t ht => ?_
    rw [min_eq_left hrb, max_eq_right hrb] at ht
    dsimp only
    rw [ite_eq_right (not_lt_of_ge (le_of_lt ht.1)), mul_zero]
  exact hL.trans hR

private lemma step_mul_integral_eq {g F : ℝ → ℝ} {a b r : ℝ}
    (har : a ≤ r) (hrb : r ≤ b)
    (hg : ContinuousOn g (Set.uIcc a r))
    (hF : ∀ t ∈ Set.uIcc a r, HasDerivAt F (g t) t) :
    (∫ t in a..b, g t * (if t < r then (1 : ℝ) else 0)) = F r - F a := by
  have hne : ∀ᵐ t ∂MeasureTheory.volume, t ≠ r := by
    rw [MeasureTheory.ae_iff]
    simp
  have hL_int : IntervalIntegrable (fun t : ℝ => g t * (if t < r then (1 : ℝ) else 0))
      MeasureTheory.volume a r := by
    refine hg.intervalIntegrable.congr_ae ?_
    change g =ᵐ[MeasureTheory.volume.restrict (Set.uIoc a r)] _
    rw [Set.uIoc_of_le har, Filter.EventuallyEq, MeasureTheory.ae_restrict_iff' measurableSet_Ioc]
    filter_upwards [hne] with t ht hmem
    rw [ite_eq_left (lt_of_le_of_ne hmem.2 ht), mul_one]
  have hR_int : IntervalIntegrable (fun t : ℝ => g t * (if t < r then (1 : ℝ) else 0))
      MeasureTheory.volume r b := by
    refine (intervalIntegrable_const (c := (0 : ℝ))).congr_ae ?_
    refine MeasureTheory.ae_restrict_of_forall_mem measurableSet_Ioc fun t ht => ?_
    rw [min_eq_left hrb, max_eq_right hrb] at ht
    dsimp only
    rw [ite_eq_right (not_lt_of_ge (le_of_lt ht.1)), mul_zero]
  rw [← intervalIntegral.integral_add_adjacent_intervals hL_int hR_int]
  have hL : (∫ t in a..r, g t * (if t < r then (1 : ℝ) else 0)) = F r - F a := by
    have hcongr :
        (∫ t in a..r, g t * (if t < r then (1 : ℝ) else 0)) = ∫ t in a..r, g t := by
      refine intervalIntegral.integral_congr_ae ?_
      filter_upwards [hne] with t ht hmem
      rw [Set.uIoc_of_le har] at hmem
      rw [ite_eq_left (lt_of_le_of_ne hmem.2 ht), mul_one]
    rw [hcongr]
    exact intervalIntegral.integral_eq_sub_of_hasDerivAt hF hg.intervalIntegrable
  have hR : (∫ t in r..b, g t * (if t < r then (1 : ℝ) else 0)) = 0 := by
    have hcongr :
        (∫ t in r..b, g t * (if t < r then (1 : ℝ) else 0)) = ∫ _t in r..b, (0 : ℝ) := by
      refine intervalIntegral.integral_congr fun t ht => ?_
      rw [Set.uIcc_of_le hrb] at ht
      rw [ite_eq_right (not_lt_of_ge ht.1), mul_zero]
    rw [hcongr]
    simp
  rw [hL, hR, add_zero]

/-- **Lifshitz–Krein Trace Formula** for finite equal-dimension real spectra:
    `∑_i (φ(eH i) - φ(eH₀ i)) = ∫_a^b φ'(t) ξ(t) dt`. -/
theorem lifshitz_krein_trace {ι : Type*} [Fintype ι]
    {eH eH0 : ι → ℝ} {φ φ' : ℝ → ℝ} {a b : ℝ}
    (hHa : ∀ i, a ≤ eH i) (hHb : ∀ i, eH i ≤ b)
    (hH0a : ∀ i, a ≤ eH0 i) (hH0b : ∀ i, eH0 i ≤ b)
    (hφ : ∀ t, HasDerivAt φ (φ' t) t) (hφ'_cont : Continuous φ') :
    (∑ i : ι, (φ (eH i) - φ (eH0 i))) =
      ∫ t in a..b, φ' t * spectralShift eH eH0 t := by
  have hrew :
      (∫ t in a..b, φ' t * spectralShift eH eH0 t) =
        ∫ t in a..b,
          ∑ i : ι, φ' t *
            ((if t < eH i then (1 : ℝ) else 0) - (if t < eH0 i then (1 : ℝ) else 0)) :=
    intervalIntegral.integral_congr fun t _ => by unfold spectralShift; rw [Finset.mul_sum]
  have hint_i : ∀ i ∈ (Finset.univ : Finset ι),
      IntervalIntegrable
        (fun t : ℝ => φ' t *
          ((if t < eH i then (1 : ℝ) else 0) - (if t < eH0 i then (1 : ℝ) else 0)))
        MeasureTheory.volume a b := fun i _ =>
    ((step_mul_integrable (hHa i) (hHb i) hφ'_cont.continuousOn).sub
      (step_mul_integrable (hH0a i) (hH0b i) hφ'_cont.continuousOn)).congr
      fun t _ => (mul_sub _ _ _).symm
  rw [hrew, intervalIntegral_finset_sum_lk Finset.univ hint_i]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hsub :
      (∫ t in a..b, φ' t *
        ((if t < eH i then (1 : ℝ) else 0) - (if t < eH0 i then (1 : ℝ) else 0))) =
      ∫ t in a..b,
        (φ' t * (if t < eH i then (1 : ℝ) else 0) -
          φ' t * (if t < eH0 i then (1 : ℝ) else 0)) :=
    intervalIntegral.integral_congr fun t _ => mul_sub _ _ _
  rw [hsub,
      intervalIntegral.integral_sub
        (step_mul_integrable (hHa i) (hHb i) hφ'_cont.continuousOn)
        (step_mul_integrable (hH0a i) (hH0b i) hφ'_cont.continuousOn),
      step_mul_integral_eq (hHa i) (hHb i) hφ'_cont.continuousOn (fun t _ => hφ t),
      step_mul_integral_eq (hH0a i) (hH0b i) hφ'_cont.continuousOn (fun t _ => hφ t)]
  ring

/-- **Lifshitz–Krein Resolvent Trace Formula** on any real spectral parameter `z > b`:
    `∑_i ((z - eH i)⁻¹ - (z - eH₀ i)⁻¹) = ∫_a^b ξ(t) / (z - t)² dt`. -/
theorem lifshitz_krein_resolvent {ι : Type*} [Fintype ι]
    {eH eH0 : ι → ℝ} {a b z : ℝ}
    (hHa : ∀ i, a ≤ eH i) (hHb : ∀ i, eH i ≤ b)
    (hH0a : ∀ i, a ≤ eH0 i) (hH0b : ∀ i, eH0 i ≤ b)
    (hz : b < z) :
    (∑ i : ι, ((z - eH i)⁻¹ - (z - eH0 i)⁻¹)) =
      ∫ t in a..b, spectralShift eH eH0 t / (z - t) ^ 2 := by
  let g : ℝ → ℝ := fun t => ((z - t) ^ 2)⁻¹
  let F : ℝ → ℝ := fun t => (z - t)⁻¹
  have hg_cont : ∀ r : ℝ, a ≤ r → r ≤ b → ContinuousOn g (Set.uIcc a r) := by
    intro r har hrb
    refine ((continuous_const.sub continuous_id).pow 2).continuousOn.inv₀ fun t ht => ?_
    rw [Set.uIcc_of_le har] at ht
    change (z - t) ^ 2 ≠ 0
    exact pow_ne_zero 2 (by linarith [ht.2])
  have hF_deriv : ∀ r : ℝ, a ≤ r → r ≤ b → ∀ t ∈ Set.uIcc a r, HasDerivAt F (g t) t := by
    intro r har hrb t ht
    rw [Set.uIcc_of_le har] at ht
    have hne : z - t ≠ 0 := by linarith [ht.2]
    have hsub : HasDerivAt (fun s : ℝ => z - s) (-1) t :=
      ((hasDerivAt_const t z).fun_sub (hasDerivAt_id t)).congr_deriv (by ring)
    exact (hsub.inv hne).congr_deriv (by dsimp only [g]; ring)
  have hrew :
      (∫ t in a..b, spectralShift eH eH0 t / (z - t) ^ 2) =
        ∫ t in a..b,
          ∑ i : ι, g t *
            ((if t < eH i then (1 : ℝ) else 0) - (if t < eH0 i then (1 : ℝ) else 0)) := by
    refine intervalIntegral.integral_congr fun t _ => ?_
    unfold spectralShift
    rw [div_eq_mul_inv, mul_comm, Finset.mul_sum]
  have hint_i : ∀ i ∈ (Finset.univ : Finset ι),
      IntervalIntegrable
        (fun t : ℝ => g t *
          ((if t < eH i then (1 : ℝ) else 0) - (if t < eH0 i then (1 : ℝ) else 0)))
        MeasureTheory.volume a b := fun i _ =>
    ((step_mul_integrable (hHa i) (hHb i) (hg_cont _ (hHa i) (hHb i))).sub
      (step_mul_integrable (hH0a i) (hH0b i) (hg_cont _ (hH0a i) (hH0b i)))).congr
      fun t _ => (mul_sub _ _ _).symm
  rw [hrew, intervalIntegral_finset_sum_lk Finset.univ hint_i]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hsub :
      (∫ t in a..b, g t *
        ((if t < eH i then (1 : ℝ) else 0) - (if t < eH0 i then (1 : ℝ) else 0))) =
      ∫ t in a..b,
        (g t * (if t < eH i then (1 : ℝ) else 0) -
          g t * (if t < eH0 i then (1 : ℝ) else 0)) :=
    intervalIntegral.integral_congr fun t _ => mul_sub _ _ _
  rw [hsub,
      intervalIntegral.integral_sub
        (step_mul_integrable (hHa i) (hHb i) (hg_cont _ (hHa i) (hHb i)))
        (step_mul_integrable (hH0a i) (hH0b i) (hg_cont _ (hH0a i) (hH0b i))),
      step_mul_integral_eq (hHa i) (hHb i) (hg_cont _ (hHa i) (hHb i))
        (hF_deriv _ (hHa i) (hHb i)),
      step_mul_integral_eq (hH0a i) (hH0b i) (hg_cont _ (hH0a i) (hH0b i))
        (hF_deriv _ (hH0a i) (hH0b i))]
  dsimp only [F]
  ring

/-! ## 2. Peirce Coupling Moment Hierarchy (`μ₀ = 0`, `μ₁ = 0`, `μ₂ = 2 ‖PHQ‖_HS²`) -/

/-- First moment vanishes identically: `Tr(H - H₀) = Tr(V) = 0`. -/
theorem peirce_trace_diff_eq_zero {𝕜 ιP ιQ : Type*} [CommRing 𝕜]
    [Fintype ιP] [Fintype ιQ]
    (A : Matrix ιP ιP 𝕜) (B : Matrix ιP ιQ 𝕜)
    (C : Matrix ιQ ιP 𝕜) (D : Matrix ιQ ιQ 𝕜) :
    (Matrix.fromBlocks A B C D - Matrix.fromBlocks A 0 0 D).trace = 0 := by
  rw [Matrix.trace_sub]
  simp [Matrix.trace, Fintype.sum_sum_type]

/-- Second moment identity: `Tr(H² - H₀²) = 2 Tr(B C)`. -/
theorem peirce_sq_trace_diff {𝕜 ιP ιQ : Type*} [CommRing 𝕜]
    [Fintype ιP] [Fintype ιQ]
    (A : Matrix ιP ιP 𝕜) (B : Matrix ιP ιQ 𝕜)
    (C : Matrix ιQ ιP 𝕜) (D : Matrix ιQ ιQ 𝕜) :
    (Matrix.fromBlocks A B C D * Matrix.fromBlocks A B C D -
      Matrix.fromBlocks A 0 0 D * Matrix.fromBlocks A 0 0 D).trace =
        2 * (B * C).trace := by
  rw [Matrix.fromBlocks_multiply, Matrix.fromBlocks_multiply, Matrix.trace_sub]
  have h1 :
      (Matrix.fromBlocks (A * A + B * C) (A * B + B * D)
        (C * A + D * C) (C * B + D * D)).trace =
        (A * A + B * C).trace + (C * B + D * D).trace := by
    simp [Matrix.trace, Fintype.sum_sum_type]
  have h2 :
      (Matrix.fromBlocks (A * A + (0 : Matrix ιP ιQ 𝕜) * (0 : Matrix ιQ ιP 𝕜))
        (A * (0 : Matrix ιP ιQ 𝕜) + (0 : Matrix ιP ιQ 𝕜) * D)
        ((0 : Matrix ιQ ιP 𝕜) * A + D * (0 : Matrix ιQ ιP 𝕜))
        ((0 : Matrix ιQ ιP 𝕜) * (0 : Matrix ιP ιQ 𝕜) + D * D)).trace =
        (A * A).trace + (D * D).trace := by
    simp [Matrix.trace, Fintype.sum_sum_type]
  rw [h1, h2, Matrix.trace_add, Matrix.trace_add, Matrix.trace_mul_comm C B]
  ring

/-- Symmetric Hilbert–Schmidt positivity of the second Peirce moment:
    `Tr(H² - H₀²) = 2 ∑_{i, j} B_{ij}² ≥ 0`, vanishing iff the coupling `B = 0`. -/
theorem peirce_sq_trace_diff_symm {ιP ιQ : Type*} [Fintype ιP] [Fintype ιQ]
    (A : Matrix ιP ιP ℝ) (B : Matrix ιP ιQ ℝ) (D : Matrix ιQ ιQ ℝ) :
    let val := (Matrix.fromBlocks A B Bᵀ D * Matrix.fromBlocks A B Bᵀ D -
      Matrix.fromBlocks A 0 0 D * Matrix.fromBlocks A 0 0 D).trace
    val = 2 * ∑ i : ιP, ∑ j : ιQ, (B i j) ^ 2 ∧
      0 ≤ val ∧
      (val = 0 ↔ B = 0) := by
  dsimp only
  have htr :
      (Matrix.fromBlocks A B Bᵀ D * Matrix.fromBlocks A B Bᵀ D -
        Matrix.fromBlocks A 0 0 D * Matrix.fromBlocks A 0 0 D).trace =
        2 * ∑ i : ιP, ∑ j : ιQ, (B i j) ^ 2 := by
    rw [peirce_sq_trace_diff A B Bᵀ D]
    congr 1
    simp [Matrix.trace, Matrix.mul_apply, Matrix.transpose_apply, pow_two]
  refine ⟨htr, ?_, ?_⟩
  · rw [htr]
    exact mul_nonneg (by norm_num)
      (Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => sq_nonneg (B i j))
  · rw [htr]
    constructor
    · intro h
      have hs : (∑ i : ιP, ∑ j : ιQ, (B i j) ^ 2) = 0 := by linarith
      have hi0 : ∀ i ∈ (Finset.univ : Finset ιP), (∑ j : ιQ, (B i j) ^ 2) = 0 :=
        (Finset.sum_eq_zero_iff_of_nonneg
          (fun i _ => Finset.sum_nonneg fun j _ => sq_nonneg (B i j))).mp hs
      ext i j
      exact (scalar_sq_sum_eq_zero_iff Finset.univ (fun j => B i j)).mp
        (hi0 i (Finset.mem_univ i)) j (Finset.mem_univ j)
    · intro hB
      rw [hB]
      simp

end

end InfoGeometry.Canonical.LifshitzKreinSpectralShift
