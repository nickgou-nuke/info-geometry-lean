/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/

import InfoGeometry.Canonical.GradedModularKuboCurvature
import InfoGeometry.Canonical.QuantumEntropyDualLogMean

set_option autoImplicit false
noncomputable section
namespace InfoGeometry.Canonical.ModularExponentialTodd
open ModularLogarithmicMean FaithfulModularDrazin GradedModularKuboCurvature
open KleinEquivariantMaurerCartan DrazinPeirceSpectralResolvent GradedSpectralResolvent
open Matrix

def bernoulliKernel (x : ℝ) : ℝ := (exprel x)⁻¹
def toddKernel (x : ℝ) : ℝ := bernoulliKernel (-x)

@[simp] theorem bernoulliKernel_zero : bernoulliKernel 0 = 1 := by simp [bernoulliKernel]
@[simp] theorem toddKernel_zero : toddKernel 0 = 1 := by simp [toddKernel]

theorem bernoulliKernel_pos (x : ℝ) : 0 < bernoulliKernel x := inv_pos.mpr (exprel_pos x)
theorem toddKernel_pos (x : ℝ) : 0 < toddKernel x := bernoulliKernel_pos (-x)

theorem bernoulliKernel_continuous : Continuous bernoulliKernel :=
  exprel_continuous.inv₀ (fun x => (exprel_pos x).ne')
theorem toddKernel_continuous : Continuous toddKernel :=
  bernoulliKernel_continuous.comp continuous_neg

theorem bernoulliKernel_mul (x : ℝ) : bernoulliKernel x * exprel x = 1 :=
  inv_mul_cancel₀ (exprel_pos x).ne'

theorem exprel_reflection (x : ℝ) : exprel (-x) = Real.exp (-x) * exprel x := by
  by_cases hx : x=0
  · simp [hx]
  · rw [exprel_ne_zero_formula (neg_ne_zero.mpr hx), exprel_ne_zero_formula hx,
      Real.exp_neg]
    field_simp [hx, (Real.exp_pos x).ne']
    <;> ring

theorem todd_exp_bernoulli (x : ℝ) : toddKernel x = Real.exp x * bernoulliKernel x := by
  unfold toddKernel bernoulliKernel
  rw [exprel_reflection, Real.exp_neg, _root_.mul_inv_rev, inv_inv, mul_comm]

theorem todd_sub_bernoulli (x : ℝ) : toddKernel x - bernoulliKernel x = x := by
  rw [todd_exp_bernoulli, ← sub_one_mul]
  unfold bernoulliKernel
  rw [← exprel_mul, mul_assoc, mul_inv_cancel₀ (exprel_pos x).ne', mul_one]

theorem bernoulliKernel_formula {x : ℝ} (hx : x ≠ 0) :
    bernoulliKernel x = x/(Real.exp x-1) := by
  rw [bernoulliKernel, exprel_ne_zero_formula hx, inv_div]

theorem toddKernel_formula {x : ℝ} (hx : x ≠ 0) :
    toddKernel x = x/(1-Real.exp (-x)) := by
  rw [toddKernel, bernoulliKernel_formula (neg_ne_zero.mpr hx)]
  rw [← neg_sub, neg_div_neg_eq]

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

def spectralExp (g : ι → ℝ) : Matrix ι ι ℝ := diagonal (fun i => Real.exp (g i))
def spectralExprel (g : ι → ℝ) : Matrix ι ι ℝ := diagonal (fun i => exprel (g i))
def spectralBernoulli (g : ι → ℝ) : Matrix ι ι ℝ := diagonal (fun i => bernoulliKernel (g i))
def spectralTodd (g : ι → ℝ) : Matrix ι ι ℝ := diagonal (fun i => toddKernel (g i))

theorem spectral_inverse (g : ι → ℝ) :
    spectralBernoulli g * spectralExprel g = 1 ∧ spectralExprel g * spectralBernoulli g = 1 := by
  unfold spectralBernoulli spectralExprel
  rw [Matrix.diagonal_mul_diagonal, Matrix.diagonal_mul_diagonal]
  constructor <;> ext i j <;> by_cases h : i=j <;> simp [h, Matrix.one_apply, bernoulliKernel, (exprel_pos _).ne']

theorem spectral_todd_exp (g : ι → ℝ) :
    spectralTodd g = spectralExp g * spectralBernoulli g := by
  unfold spectralTodd spectralExp spectralBernoulli
  rw [Matrix.diagonal_mul_diagonal]
  congr 1
  funext i
  exact todd_exp_bernoulli (g i)

theorem spectral_todd_sub_bernoulli (g : ι → ℝ) :
    spectralTodd g - spectralBernoulli g = diagonal g := by
  unfold spectralTodd spectralBernoulli
  ext i j
  by_cases h : i=j
  · subst j
    simp [Matrix.sub_apply, todd_sub_bernoulli]
  · simp [Matrix.sub_apply, Matrix.diagonal_apply_ne _ h]

theorem spectral_todd_posDef (g : ι → ℝ) : (spectralTodd g).PosDef := by
  rw [spectralTodd, Matrix.posDef_diagonal_iff]
  exact fun i => toddKernel_pos (g i)

theorem spectral_bernoulli_posDef (g : ι → ℝ) : (spectralBernoulli g).PosDef := by
  rw [spectralBernoulli, Matrix.posDef_diagonal_iff]
  exact fun i => bernoulliKernel_pos (g i)

theorem delta_sub_one_diagonal (p : ι → ℝ) :
    delta p - 1 = diagonal (fun i : Mode ι => Real.exp (gap p i)-1) := by
  ext i j
  by_cases h : i=j
  · subst j; simp [delta, Matrix.sub_apply]
  · simp [delta, Matrix.sub_apply, Matrix.diagonal_apply_ne _ h, Matrix.one_apply, h]

/-- The Drazin certificate for exp(G)-I uses its actual diagonal spectrum. -/
def exponentialDifferenceDrazin (p : ι → ℝ) : DrazinWitness (delta p - 1) where
  inverse := diagonal (fun i => (Real.exp (gap p i)-1)⁻¹)
  index := 1
  commute := by
    rw [delta_sub_one_diagonal, Matrix.diagonal_mul_diagonal, Matrix.diagonal_mul_diagonal]
    congr 1; funext i; exact mul_comm _ _
  reflexive := by
    rw [delta_sub_one_diagonal, Matrix.diagonal_mul_diagonal, Matrix.diagonal_mul_diagonal]
    congr 1
    funext i
    by_cases h : Real.exp (gap p i)-1=0 <;> simp [h, inv_mul_cancel₀]
  power := by
    rw [delta_sub_one_diagonal, show (1:ℕ)+1=2 by decide, pow_two, pow_one,
      Matrix.diagonal_mul_diagonal, Matrix.diagonal_mul_diagonal]
    congr 1
    funext i
    by_cases h : Real.exp (gap p i)-1=0
    · simp [h]
    · rw [mul_assoc, mul_inv_cancel₀ h, mul_one]

theorem exp_sub_one_zero_iff (x : ℝ) : Real.exp x - 1 = 0 ↔ x=0 := by
  rw [sub_eq_zero, ← Real.exp_zero, Real.exp_eq_exp]

theorem exponentialDifference_inverse (p : ι → ℝ) :
    (exponentialDifferenceDrazin p).inverse =
      diagonal (fun i : Mode ι => (Real.exp (gap p i)-1)⁻¹) := by
  rfl

theorem exponentialDifference_radical (p : ι → ℝ) :
    (exponentialDifferenceDrazin p).radical = zeroProjector p := by
  unfold DrazinWitness.radical DrazinWitness.stable zeroProjector
  rw [exponentialDifference_inverse, delta_sub_one_diagonal, Matrix.diagonal_mul_diagonal]
  ext i j
  by_cases h : i=j
  · subst j
    by_cases hh : gap p i=0
    · simp [Matrix.sub_apply, hh]
    · have he : Real.exp (gap p i)-1 ≠ 0 := (exp_sub_one_zero_iff (gap p i)).not.mpr hh
      simp [Matrix.sub_apply, hh, mul_inv_cancel₀ he]
  · simp [Matrix.sub_apply, h]

/-- The entropy Hessian really is the inverse thermodynamic response in
the original faithful spectral coordinates. -/
theorem entropy_hessian_bernoulli (p : ι → ℝ) :
    QuantumEntropyDualLogMean.logHessian p =
      spectralBernoulli (gap p) * diagonal (fun i : Mode ι => (p i.2)⁻¹) := by
  unfold QuantumEntropyDualLogMean.logHessian spectralBernoulli
  rw [Matrix.diagonal_mul_diagonal]
  congr 1
  funext i
  simp [logMean, gap, bernoulliKernel, _root_.mul_inv_rev]

theorem bernoulli_drazin (p : ι → ℝ) :
    spectralBernoulli (gap p) =
      generator p * (exponentialDifferenceDrazin p).inverse + zeroProjector p := by
  rw [exponentialDifference_inverse]
  unfold spectralBernoulli generator zeroProjector
  rw [Matrix.diagonal_mul_diagonal]
  ext i j
  by_cases h : i=j
  · subst j
    simp only [Matrix.add_apply, Matrix.diagonal_apply_eq]
    by_cases hh : gap p i=0
    · simp [hh]
    · rw [if_neg hh, add_zero, bernoulliKernel_formula hh, div_eq_mul_inv]
  · simp [h, Matrix.add_apply, Matrix.diagonal_apply_ne _ h]

theorem todd_drazin (p : ι → ℝ) :
    spectralTodd (gap p) = delta p *
      (generator p * (exponentialDifferenceDrazin p).inverse + zeroProjector p) := by
  rw [← bernoulli_drazin, spectral_todd_exp]
  rfl

theorem todd_radical_identity (p : ι → ℝ) :
    spectralTodd (gap p) * zeroProjector p = zeroProjector p := by
  unfold spectralTodd zeroProjector
  rw [Matrix.diagonal_mul_diagonal]
  congr 1; funext i
  by_cases h : gap p i=0 <;> simp [h]

theorem bernoulli_radical_identity (p : ι → ℝ) :
    spectralBernoulli (gap p) * zeroProjector p = zeroProjector p := by
  unfold spectralBernoulli zeroProjector
  rw [Matrix.diagonal_mul_diagonal]
  congr 1; funext i
  by_cases h : gap p i=0 <;> simp [h]

end InfoGeometry.Canonical.ModularExponentialTodd
