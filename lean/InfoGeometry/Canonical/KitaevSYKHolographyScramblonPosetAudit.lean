/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import InfoGeometry.Canonical.KitaevSYKHolographyScramblonPoset
import InfoGeometry.Quantum.ThermofieldDouble

/-!
# Axiom audit for the finite Kitaev/SYK Peirce identities

## i. Overview

Ask Lean to report the transitive axiom dependencies of each theorem in the
Kitaev/SYK archetype owner. These reports do not certify its physical
interpretations, which are explicitly outside that owner's formal scope.

## ii. Key results

- Axiom reports for the integer and real scalar scaling results, Peirce commutator identities,
  corner-defect/shear identities, and finite master synthesis.

## iii. Table of contents

1. Transitive axiom reports for the focused owner declarations.

## iv. References

- `InfoGeometry.Canonical.KitaevSYKHolographyScramblonPoset`
- `InfoGeometry.OperatorAlgebra.PeirceSpine.Basic`
-/

noncomputable section

namespace InfoGeometry.Quantum.ThermofieldDouble.FiniteQuantumSpectrum

private theorem tfdCoeff_zero_time_normSq
    {Level : Type*} [DecidableEq Level]
    (S : FiniteQuantumSpectrum Level) (β : ℝ) (n : Level) :
    Complex.normSq (S.tfdCoeff β 0 0 n) =
      Real.exp (-β * S.energy n) / S.partition β := by
  rw [tfdCoeff_zero_time]
  rw [Complex.normSq_div]
  have hexp : Complex.normSq (Complex.exp (-(β / 2 : ℂ) * (S.energy n : ℂ))) =
      Real.exp (-β * S.energy n) := by
    have harg : -(β / 2 : ℂ) * (S.energy n : ℂ) =
        (↑(-β / 2 * S.energy n) : ℂ) := by
      push_cast
      ring
    rw [Complex.normSq_eq_norm_sq, Complex.norm_exp, harg]
    simp only [Complex.ofReal_re]
    rw [pow_two]
    rw [← Real.exp_add]
    congr 1
    ring
  rw [hexp, Complex.normSq_ofReal]
  rw [Real.mul_self_sqrt (S.partition_nonneg β)]

private theorem tfdCoeff_zero_time_normSq_sum_eq_one
    {Level : Type*} [DecidableEq Level]
    (S : FiniteQuantumSpectrum Level) (β : ℝ) (hZ : S.levels.Nonempty) :
    ∑ n ∈ S.levels, Complex.normSq (S.tfdCoeff β 0 0 n) = 1 := by
  simp_rw [tfdCoeff_zero_time_normSq S β]
  rw [← Finset.sum_div]
  simp only [partition]
  exact div_self (ne_of_gt (S.partition_pos β hZ))

private theorem tfdCoeff_normSq
    {Level : Type*} [DecidableEq Level]
    (S : FiniteQuantumSpectrum Level) (β tL tR : ℝ) (n : Level) :
    Complex.normSq (S.tfdCoeff β tL tR n) =
      Real.exp (-β * S.energy n) / S.partition β := by
  rw [tfdCoeff, Complex.normSq_div]
  have hre :
      (-(β / 2 : ℂ) * (S.energy n : ℂ) -
        Complex.I * ((tL + tR : ℝ) : ℂ) * (S.energy n : ℂ)).re =
        -β / 2 * S.energy n := by
    simp only [Complex.sub_re, Complex.mul_re, Complex.neg_re, Complex.div_re,
      Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im]
    norm_num [Complex.normSq]
    ring
  have hexp :
      Complex.normSq (Complex.exp
        (-(β / 2 : ℂ) * (S.energy n : ℂ) -
          Complex.I * ((tL + tR : ℝ) : ℂ) * (S.energy n : ℂ))) =
        Real.exp (-β * S.energy n) := by
    rw [Complex.normSq_eq_norm_sq, Complex.norm_exp, hre, pow_two,
      ← Real.exp_add]
    congr 1
    ring
  rw [hexp, Complex.normSq_ofReal, Real.mul_self_sqrt (S.partition_nonneg β)]

private theorem tfdCoeff_normSq_sum_eq_one
    {Level : Type*} [DecidableEq Level]
    (S : FiniteQuantumSpectrum Level) (β tL tR : ℝ) (hZ : S.levels.Nonempty) :
    ∑ n ∈ S.levels, Complex.normSq (S.tfdCoeff β tL tR n) = 1 := by
  simp_rw [tfdCoeff_normSq S β tL tR]
  rw [← Finset.sum_div]
  simp only [partition]
  exact div_self (ne_of_gt (S.partition_pos β hZ))

end InfoGeometry.Quantum.ThermofieldDouble.FiniteQuantumSpectrum

#print axioms InfoGeometry.Canonical.KitaevSYKHolographyScramblonPoset.syk_probe_bath_conformal_dimension_lock
#print axioms InfoGeometry.Canonical.KitaevSYKHolographyScramblonPoset.syk_probe_bath_integer_dimension_lock
#print axioms InfoGeometry.Canonical.KitaevSYKHolographyScramblonPoset.finite_matrix_vectorized_commutant_iff
#print axioms InfoGeometry.Canonical.KitaevSYKHolographyScramblonPoset.finite_matrix_vectorize_norm_sq_eq_trace
#print axioms InfoGeometry.Canonical.KitaevSYKHolographyScramblonPoset.finite_gibbs_half_weight_posSemidef
#print axioms InfoGeometry.Canonical.KitaevSYKHolographyScramblonPoset.finite_gibbs_half_weight_mul_self_eq_density
#print axioms InfoGeometry.Canonical.KitaevSYKHolographyScramblonPoset.finite_gibbs_half_weight_commutes
#print axioms InfoGeometry.Canonical.KitaevSYKHolographyScramblonPoset.finite_gibbs_half_weight_vectorized_equilibrium
#print axioms InfoGeometry.Canonical.KitaevSYKHolographyScramblonPoset.finite_gibbs_half_weight_vectorized_norm_eq_partition
#print axioms InfoGeometry.Canonical.KitaevSYKHolographyScramblonPoset.sl2_rindler_wedge_and_tfd_scramblon_excitation
#print axioms InfoGeometry.Canonical.KitaevSYKHolographyScramblonPoset.peirce_horizon_bracket_matches_boost_iff_unit_foam
#print axioms InfoGeometry.Canonical.KitaevSYKHolographyScramblonPoset.wick_scramblon_ladder_and_shockwave_entanglement_action
#print axioms InfoGeometry.Canonical.KitaevSYKHolographyScramblonPoset.two_corner_shockwave_sheet_transfer_round_trip
#print axioms InfoGeometry.Canonical.KitaevSYKHolographyScramblonPoset.kitaev_syk_holography_and_elementary_expansion_master_synthesis
#print axioms InfoGeometry.Quantum.ThermofieldDouble.FiniteQuantumSpectrum.tfdCoeff_zero_time_normSq
#print axioms InfoGeometry.Quantum.ThermofieldDouble.FiniteQuantumSpectrum.tfdCoeff_zero_time_normSq_sum_eq_one
#print axioms InfoGeometry.Quantum.ThermofieldDouble.FiniteQuantumSpectrum.tfdCoeff_normSq
#print axioms InfoGeometry.Quantum.ThermofieldDouble.FiniteQuantumSpectrum.tfdCoeff_normSq_sum_eq_one
