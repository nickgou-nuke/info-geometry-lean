/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import InfoGeometry.Canonical.DeterminantBerezinianLineBundle

/-!
# Jaynes Determinant Normalization

Commuting finite strictly positive Gibbs distributions, logarithmic normalization,
relative entropy identity, entropy maximization, and negative-expectation Legendre sign.
-/

set_option autoImplicit false
noncomputable section
namespace InfoGeometry.Canonical.JaynesDeterminantNormalization
open scoped BigOperators

variable {n : Type*} [Fintype n] [Nonempty n]

/-- Commuting finite Gibbs model. The entries of E are the full
dimensionless Jaynes Hamiltonian, including Lagrange multipliers. -/
def partition (E : n → ℝ) : ℝ := ∑ i, Real.exp (-E i)

def probability (E : n → ℝ) (i : n) : ℝ :=
  Real.exp (-E i)/partition E

def entropy (p : n → ℝ) : ℝ := -∑ i, p i*Real.log (p i)

def expectation (p E : n → ℝ) : ℝ := ∑ i, p i*E i

def relativeEntropy (p q : n → ℝ) : ℝ :=
  ∑ i, p i*(Real.log (p i)-Real.log (q i))

theorem partition_pos (E : n → ℝ) : 0 < partition E := by
  unfold partition
  exact Finset.sum_pos (fun i _ => Real.exp_pos _) Finset.univ_nonempty

theorem probability_pos (E : n → ℝ) (i : n) : 0 < probability E i :=
  div_pos (Real.exp_pos _) (partition_pos E)

theorem probability_sum (E : n → ℝ) : ∑ i, probability E i = 1 := by
  unfold probability
  rw [← Finset.sum_div]
  change partition E / partition E = 1
  exact div_self (partition_pos E).ne' 

theorem log_probability (E : n → ℝ) (i : n) :
    Real.log (probability E i) = -E i-Real.log (partition E) := by
  rw [probability, Real.log_div (Real.exp_pos _).ne' (partition_pos E).ne', Real.log_exp]

/-- Gibbs free-entropy identity, with the sign appropriate to exp(-E). -/
theorem gibbs_relative_identity (E p : n → ℝ) (hp : ∑ i, p i=1) :
    relativeEntropy p (probability E)=
      Real.log (partition E)+expectation p E-entropy p := by
  unfold relativeEntropy expectation entropy
  simp_rw [log_probability]
  have h : ∀ i, p i*(Real.log (p i)-(-E i-Real.log (partition E))) =
      p i*Real.log (p i)+p i*E i+p i*Real.log (partition E) := by
    intro i
    ring
  simp_rw [h, Finset.sum_add_distrib, ← Finset.sum_mul, hp, one_mul]
  ring

theorem relative_nonneg (p q : n → ℝ)
    (hp : ∀ i, 0<p i) (hq : ∀ i, 0<q i)
    (hps : ∑ i, p i=1) (hqs : ∑ i, q i=1) :
    0 ≤ relativeEntropy p q := by
  have ht (i : n) : p i-q i ≤ p i*(Real.log (p i)-Real.log (q i)) := by
    have hh := Real.log_le_sub_one_of_pos (div_pos (hq i) (hp i))
    rw [Real.log_div (hq i).ne' (hp i).ne'] at hh
    have hm := mul_le_mul_of_nonneg_left hh (hp i).le
    have he : p i*(q i/p i-1)=q i-p i := by
      field_simp [(hp i).ne'] <;> ring
    rw [he] at hm
    linarith
  have h := Finset.sum_le_sum (fun i (_ : i ∈ Finset.univ) => ht i)
  rw [Finset.sum_sub_distrib,hps,hqs,sub_self] at h
  exact h

theorem entropy_gibbs (E : n → ℝ) :
    entropy (probability E) =
      Real.log (partition E)+expectation (probability E) E := by
  have h := gibbs_relative_identity E (probability E) (probability_sum E)
  simp only [relativeEntropy, sub_self, mul_zero, Finset.sum_const_zero] at h
  linarith

/-- Jaynes maximization among positive distributions with the same
expectation of the dimensionless Hamiltonian. This follows from the
log inequality rather than assuming a Fenchel supporting plane. -/
theorem jaynes_max_entropy (E p : n → ℝ)
    (hp : ∀ i, 0<p i) (hs : ∑ i, p i=1)
    (hc : expectation p E=expectation (probability E) E) :
    entropy p ≤ entropy (probability E) := by
  have h := relative_nonneg p (probability E) hp (probability_pos E) hs (probability_sum E)
  rw [gibbs_relative_identity E p hs, hc, ← entropy_gibbs E] at h
  linarith

/-- The equilibrium Fenchel value pairs β with NEGATIVE expectation
when the Massieu potential uses exp(-β·O). -/
theorem negative_entropy_dual (E : n → ℝ) :
    -expectation (probability E) E-Real.log (partition E)=
      -entropy (probability E) := by
  rw [entropy_gibbs]
  ring

end InfoGeometry.Canonical.JaynesDeterminantNormalization
