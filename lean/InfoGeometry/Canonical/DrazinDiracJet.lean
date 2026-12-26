/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/

import InfoGeometry.Canonical.BernoulliToddFormalSeries
import Mathlib.Analysis.Distribution.TemperedDistribution

set_option autoImplicit false
noncomputable section
namespace InfoGeometry.Canonical.DrazinDiracJet
open scoped SchwartzMap BigOperators
open TemperedDistribution PowerSeries BernoulliToddFormalSeries

/-- The actual native tempered distribution derivative, not a formal symbol. -/
def deltaDerivative : ℕ → 𝓢'(ℝ, ℂ)
  | 0 => delta 0
  | j+1 => derivCLM ℂ (deltaDerivative j)

def testDerivative : ℕ → 𝓢(ℝ, ℂ) → 𝓢(ℝ, ℂ)
  | 0 => fun f => f
  | j+1 => fun f => testDerivative j (SchwartzMap.derivCLM ℂ ℂ f)

theorem testDerivative_neg (j : ℕ) (f : 𝓢(ℝ, ℂ)) :
    testDerivative j (-f) = -testDerivative j f := by
  induction j generalizing f with
  | zero => rfl
  | succ j ih => simp only [testDerivative, map_neg, ih]

theorem deltaDerivative_apply (j : ℕ) (f : 𝓢(ℝ, ℂ)) :
    deltaDerivative j f = (-1 : ℂ)^j * testDerivative j f 0 := by
  induction j generalizing f with
  | zero => simp [deltaDerivative, testDerivative]
  | succ j ih =>
    rw [deltaDerivative, derivCLM_apply_apply, ih, testDerivative_neg, testDerivative, pow_succ]
    simp

/-- An observable of a finite nilpotent operator is represented by a finite
sum of actual derivatives of the Dirac delta. The signs cancel the
distributional differentiation signs; factorials normalize Taylor coefficients. -/
def jet (c : ℕ → ℂ) (k : ℕ) : 𝓢'(ℝ, ℂ) :=
  ∑ j ∈ Finset.range k, ((-1 : ℂ)^j * c j / (j.factorial : ℂ)) • deltaDerivative j

theorem jet_apply (c : ℕ → ℂ) (k : ℕ) (f : 𝓢(ℝ, ℂ)) :
    jet c k f = ∑ j ∈ Finset.range k, c j * (testDerivative j f 0 / (j.factorial : ℂ)) := by
  unfold jet
  simp only [ContinuousLinearMap.sum_apply, ContinuousLinearMap.smul_apply, smul_eq_mul,
    deltaDerivative_apply]
  apply Finset.sum_congr rfl
  intro j hj
  have h : (-1 : ℂ)^j * (-1 : ℂ)^j = 1 := by
    rw [← mul_pow]; norm_num
  calc
    _ = ((-1 : ℂ)^j * (-1 : ℂ)^j) * (c j * (testDerivative j f 0 / (j.factorial : ℂ))) := by ring
    _ = _ := by rw [h, one_mul]

theorem jet_order_one (c : ℕ → ℂ) : jet c 1 = c 0 • delta 0 := by
  simp [jet, deltaDerivative]

theorem jet_zero_if_flat (c : ℕ → ℂ) (k : ℕ) (f : 𝓢(ℝ, ℂ))
    (hf : ∀ j < k, testDerivative j f 0 = 0) : jet c k f = 0 := by
  rw [jet_apply]
  apply Finset.sum_eq_zero
  intro j hj
  rw [hf j (Finset.mem_range.mp hj), zero_div, mul_zero]

variable {A : Type*} [Ring A] [Algebra ℚ A]

def operatorJet (N : A) (probe : A →ₗ[ℚ] ℂ) (k : ℕ) : 𝓢'(ℝ, ℂ) :=
  jet (fun j => probe (N^j)) k

/-- Exact compatibility with the native formal Todd/Bernoulli functional
calculus whenever the Schwartz test has the specified finite Taylor jet. -/
theorem operatorJet_nilEval (N : A) (probe : A →ₗ[ℚ] ℂ) (k : ℕ)
    (F : PowerSeries ℚ) (f : 𝓢(ℝ, ℂ))
    (hf : ∀ j < k, testDerivative j f 0 / (j.factorial : ℂ) = ((coeff j F : ℚ) : ℂ)) :
    operatorJet N probe k f = probe (nilEval N k F) := by
  rw [operatorJet, jet_apply, nilEval_sum, map_sum]
  apply Finset.sum_congr rfl
  intro j hj
  rw [hf j (Finset.mem_range.mp hj), ← Algebra.smul_def, map_smul]
  simp [Algebra.smul_def, mul_comm]

/-- On the stable/zero splitting the zero sector carries Q, not the identity
of the full algebra. The probe acts on N^j Q, including j = 0. -/
def radicalJet (G : A) (D : DrazinPeirceSpectralResolvent.DrazinWitness G)
    (probe : A →ₗ[ℚ] ℂ) (k : ℕ) : 𝓢'(ℝ, ℂ) :=
  jet (fun j => probe ((G*D.radical)^j * D.radical)) k

theorem radicalJet_nilEval (G : A) (D : DrazinPeirceSpectralResolvent.DrazinWitness G)
    (probe : A →ₗ[ℚ] ℂ) (k : ℕ) (F : PowerSeries ℚ) (f : 𝓢(ℝ, ℂ))
    (hf : ∀ j < k, testDerivative j f 0 / (j.factorial : ℂ) = ((coeff j F : ℚ) : ℂ)) :
    radicalJet G D probe k f = probe (nilEval (G*D.radical) k F * D.radical) := by
  rw [radicalJet, jet_apply, nilEval_sum, Finset.sum_mul, map_sum]
  apply Finset.sum_congr rfl
  intro j hj
  rw [hf j (Finset.mem_range.mp hj), mul_assoc, ← Algebra.smul_def, map_smul]
  simp [Algebra.smul_def, mul_comm]

theorem radicalJet_semisimple (G : A) (D : DrazinPeirceSpectralResolvent.DrazinWitness G)
    (probe : A →ₗ[ℚ] ℂ) (k : ℕ) (hk : 0 < k) (hG : G * D.radical = 0) :
    radicalJet G D probe k = probe D.radical • delta 0 := by
  unfold radicalJet jet
  rw [Finset.sum_eq_single 0]
  · simp [deltaDerivative]
  · intro j hj hj0
    simp [hG, zero_pow hj0]
    ext f
    simp [ContinuousLinearMap.smul_apply]
  · intro h
    exact (h (Finset.mem_range.mpr hk)).elim

/-- The order bound is stable under every larger jet cutoff. -/
theorem operatorJet_cutoff (N : A) (probe : A →ₗ[ℚ] ℂ) (k l : ℕ) (hN : N^k=0) :
    operatorJet N probe (k+l) = operatorJet N probe k := by
  unfold operatorJet jet
  rw [Finset.sum_range_add]
  have hs : (∑ j ∈ Finset.range l, ((-1 : ℂ)^(k+j) * probe (N^(k+j)) /
      ((k+j).factorial : ℂ)) • deltaDerivative (k+j)) = 0 := by
    apply Finset.sum_eq_zero
    intro j hj
    simp [pow_add, hN]
    ext f
    simp
  rw [hs, add_zero]

/-- Reflection, conjugation, or another algebra automorphism preserves the
distribution when the probe is transported contravariantly. -/
theorem operatorJet_equivariant (N : A) (e : A ≃ₐ[ℚ] A)
    (probe : A →ₗ[ℚ] ℂ) (k : ℕ) :
    operatorJet (e N) probe k = operatorJet N (probe.comp e.toLinearMap) k := by
  unfold operatorJet jet
  simp [map_pow]

theorem radicalJet_todd_difference (G : A)
    (D : DrazinPeirceSpectralResolvent.DrazinWitness G) (probe : A →ₗ[ℚ] ℂ)
    (k : ℕ) (hk : (G*D.radical)^k=0) (t b : 𝓢(ℝ, ℂ))
    (ht : ∀ j < k, testDerivative j t 0 / (j.factorial : ℂ) =
      ((coeff j toddSeries : ℚ) : ℂ))
    (hb : ∀ j < k, testDerivative j b 0 / (j.factorial : ℂ) =
      ((coeff j bernoulliSeries : ℚ) : ℂ)) :
    radicalJet G D probe k t - radicalJet G D probe k b =
      probe ((G*D.radical)*D.radical) := by
  rw [radicalJet_nilEval G D probe k toddSeries t ht,
    radicalJet_nilEval G D probe k bernoulliSeries b hb, ← map_sub, ← sub_mul,
    ← nilEval_sub, todd_series_sub, nilEval_X _ _ hk]

end InfoGeometry.Canonical.DrazinDiracJet
