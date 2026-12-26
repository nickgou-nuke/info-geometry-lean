/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/

import InfoGeometry.Canonical.ModularLogarithmicMean
import InfoGeometry.Canonical.DrazinPeirceSpectralResolvent
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Algebra.Order.Star.Real

set_option autoImplicit false
noncomputable section
namespace InfoGeometry.Canonical.FaithfulModularDrazin
open ModularLogarithmicMean DrazinPeirceSpectralResolvent GradedSpectralResolvent Matrix
open scoped BigOperators

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

abbrev Mode (ι : Type*) := ι × ι

def gap (p : ι → ℝ) (i : Mode ι) : ℝ := Real.log (p i.1)-Real.log (p i.2)
def generator (p : ι → ℝ) : Matrix (Mode ι) (Mode ι) ℝ := diagonal (gap p)
def delta (p : ι → ℝ) : Matrix (Mode ι) (Mode ι) ℝ :=
  diagonal (fun i => Real.exp (gap p i))
def rightWeight (p : ι → ℝ) : Matrix (Mode ι) (Mode ι) ℝ :=
  diagonal (fun i => p i.2)
def logMeanOperator (p : ι → ℝ) : Matrix (Mode ι) (Mode ι) ℝ :=
  diagonal (fun i => exprel (gap p i))
def kuboMatrix (p : ι → ℝ) : Matrix (Mode ι) (Mode ι) ℝ :=
  diagonal (fun i => logMean (p i.1) (p i.2))

theorem delta_ratio (p : ι → ℝ) (hp : ∀ i, 0 < p i) :
    delta p = diagonal (fun i => p i.1 / p i.2) := by
  unfold delta
  congr 1
  funext i
  rw [gap, Real.exp_sub, Real.exp_log (hp _), Real.exp_log (hp _)]

def generatorDrazin (p : ι → ℝ) : DrazinWitness (generator p) where
  inverse := diagonal (fun i => (gap p i)⁻¹)
  index := 1
  commute := by
    unfold generator
    rw [Matrix.diagonal_mul_diagonal, Matrix.diagonal_mul_diagonal]
    congr 1
    funext i
    exact mul_comm _ _
  reflexive := by
    unfold generator
    rw [Matrix.diagonal_mul_diagonal, Matrix.diagonal_mul_diagonal]
    congr 1
    funext i
    by_cases h : gap p i = 0
    · simp [h]
    · simp [inv_mul_cancel₀ h]
  power := by
    unfold generator
    rw [show (1:ℕ)+1=2 by decide, pow_two, pow_one, Matrix.diagonal_mul_diagonal,
      Matrix.diagonal_mul_diagonal]
    congr 1
    funext i
    by_cases h : gap p i=0
    · simp [h]
    · rw [mul_assoc, mul_inv_cancel₀ h, mul_one]

def zeroProjector (p : ι → ℝ) : Matrix (Mode ι) (Mode ι) ℝ :=
  diagonal (fun i => if gap p i=0 then 1 else 0)

theorem generator_radical (p : ι → ℝ) :
    (generatorDrazin p).radical = zeroProjector p := by
  unfold DrazinWitness.radical DrazinWitness.stable generatorDrazin generator zeroProjector
  rw [Matrix.diagonal_mul_diagonal]
  ext i j
  by_cases hij : i=j
  · subst j
    by_cases h : gap p i=0
    · simp [h, Matrix.sub_apply]
    · simp [h, Matrix.sub_apply, mul_inv_cancel₀ h]
  · simp [hij, Matrix.sub_apply, Matrix.one_apply, Matrix.diagonal_apply]

theorem generator_radical_zero (p : ι → ℝ) :
    generator p * zeroProjector p = 0 := by
  rw [← generator_radical]
  simpa [generatorDrazin] using (generatorDrazin p).power_radical_zero

theorem logarithmic_mean_drazin (p : ι → ℝ) :
    logMeanOperator p = (generatorDrazin p).inverse * (delta p - 1) + zeroProjector p := by
  unfold logMeanOperator delta zeroProjector generatorDrazin
  rw [Matrix.mul_sub, Matrix.mul_one, Matrix.diagonal_mul_diagonal]
  ext i j
  by_cases hij : i=j
  · subst j
    simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.diagonal_apply_eq]
    by_cases h : gap p i=0
    · simp [h]
    · rw [if_neg h, add_zero, exprel_ne_zero_formula h]
      ring
  · simp [Matrix.add_apply, Matrix.sub_apply, Matrix.diagonal_apply, hij]

theorem kubo_factorization (p : ι → ℝ) :
    kuboMatrix p = rightWeight p * logMeanOperator p := by
  unfold kuboMatrix rightWeight logMeanOperator
  rw [Matrix.diagonal_mul_diagonal]
  rfl

theorem kubo_drazin_correspondence (p : ι → ℝ) :
    kuboMatrix p = rightWeight p *
      ((generatorDrazin p).inverse * (delta p - 1) + (generatorDrazin p).radical) := by
  rw [kubo_factorization, logarithmic_mean_drazin, generator_radical]

theorem centralizer_response (p : ι → ℝ) :
    kuboMatrix p * zeroProjector p = rightWeight p * zeroProjector p := by
  unfold kuboMatrix rightWeight zeroProjector
  rw [Matrix.diagonal_mul_diagonal, Matrix.diagonal_mul_diagonal]
  congr 1
  funext i
  by_cases hi : gap p i=0
  · simp [hi, logMean, show Real.log (p i.1)-Real.log (p i.2)=0 from hi]
  · simp [hi]

theorem kubo_posDef (p : ι → ℝ) (hp : ∀ i, 0 < p i) : (kuboMatrix p).PosDef := by
  rw [kuboMatrix, Matrix.posDef_diagonal_iff]
  intro i
  exact logMean_pos (hp i.2)

theorem kubo_det_pos (p : ι → ℝ) (hp : ∀ i, 0 < p i) : 0 < (kuboMatrix p).det := by
  rw [kuboMatrix, Matrix.det_diagonal]
  exact Finset.prod_pos fun i _ => logMean_pos (hp i.2)

def kuboCertificate (p : ι → ℝ) (hp : ∀ i, 0 < p i) :
    InverseCertificate (kuboMatrix p) where
  inverse := diagonal (fun i => (logMean (p i.1) (p i.2))⁻¹)
  left := by
    unfold kuboMatrix
    rw [Matrix.diagonal_mul_diagonal]
    ext i j
    by_cases h : i=j
    · subst j
      simp [inv_mul_cancel₀ (logMean_pos (hp i.2)).ne']
    · simp [Matrix.diagonal_apply, Matrix.one_apply, h]
  right := by
    unfold kuboMatrix
    rw [Matrix.diagonal_mul_diagonal]
    ext i j
    by_cases h : i=j
    · subst j
      simp [mul_inv_cancel₀ (logMean_pos (hp i.2)).ne']
    · simp [Matrix.diagonal_apply, Matrix.one_apply, h]

theorem centralizer_iff (p : ι → ℝ) (v : Mode ι → ℝ) :
    generator p *ᵥ v = 0 ↔ zeroProjector p *ᵥ v = v := by
  constructor
  · intro h
    funext i
    have hh := congrFun h i
    simp only [generator, Matrix.mulVec_diagonal, Pi.zero_apply] at hh
    simp only [zeroProjector, Matrix.mulVec_diagonal]
    by_cases hi : gap p i=0
    · simp [hi]
    · simp [hi, (mul_eq_zero.mp hh).resolve_left hi]
  · intro h
    funext i
    have hh := congrFun h i
    simp only [zeroProjector, Matrix.mulVec_diagonal] at hh
    simp only [generator, Matrix.mulVec_diagonal, Pi.zero_apply]
    by_cases hi : gap p i=0
    · simp [hi]
    · simp [hi] at hh
      simp [← hh]

end InfoGeometry.Canonical.FaithfulModularDrazin
