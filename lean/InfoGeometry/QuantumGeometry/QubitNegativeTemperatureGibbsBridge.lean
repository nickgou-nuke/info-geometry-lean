/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import InfoGeometry.QuantumGeometry.QubitPetzRadialMetric
import InfoGeometry.Canonical.AitchisonRapidityWeylBridge
import InfoGeometry.Canonical.FiniteMatrixGibbsFunctional
import Mathlib.Analysis.Normed.Algebra.MatrixExponential

set_option autoImplicit false

/-!
# Inverse-temperature qubit Gibbs spectrum

This bridge identifies the existing real-parameter qubit family with the
normalized Boltzmann weights for the two-level Hamiltonian whose energies are
`-1` and `+1`. It proves spectral inversion under `β ↦ -β`; no reservoir
model or heat-flow law is assumed.
-/

noncomputable section

open InfoGeometry.QuantumGeometry.QubitPetzRadialMetric
open InfoGeometry.Canonical.AitchisonRapidityWeylBridge
open InfoGeometry.Canonical.AitchisonCLRCartanSimplexBridge
open InfoGeometry.Canonical.FiniteMatrixGibbsFunctional
open scoped Matrix MatrixOrder Matrix.Norms.L2Operator ComplexOrder

/-- The two-level Hamiltonian with energies `(-1,+1)` in the chosen basis. -/
def qubitHamiltonian : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.diagonal fun i => if i = 0 then (-1 : ℂ) else 1

/-- The explicit two-level Hamiltonian is Hermitian. -/
theorem qubitHamiltonian_isHermitian : qubitHamiltonian.IsHermitian := by
  apply Matrix.isHermitian_diagonal_of_self_adjoint
  funext i
  fin_cases i <;> simp

/-- The diagonal matrix realization of the existing spectral qubit state. -/
def qubitSpectrumMatrix (β : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.diagonal fun i => ((spectralQubitGibbsState β).eigenvalues i : ℂ)

/-- Trace-normalized matrix Gibbs state for `qubitHamiltonian`. -/
def qubitMatrixGibbsDensity (β : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  ((Matrix.trace (gibbsDensity qubitHamiltonian
    qubitHamiltonian_isHermitian β)).re)⁻¹ •
      gibbsDensity qubitHamiltonian qubitHamiltonian_isHermitian β

/-- The finite-matrix Gibbs weight is the matrix exponential of `-βH`. -/
theorem qubitGibbsDensity_eq_exp (β : ℝ) :
    gibbsDensity qubitHamiltonian qubitHamiltonian_isHermitian β =
      NormedSpace.exp ((-β) • qubitHamiltonian) := by
  have hscaled : IsSelfAdjoint ((-β) • qubitHamiltonian) :=
    (IsSelfAdjoint.all (-β)).smul qubitHamiltonian_isHermitian
  calc
    gibbsDensity qubitHamiltonian qubitHamiltonian_isHermitian β =
        cfc (expWeight β) qubitHamiltonian :=
      (qubitHamiltonian_isHermitian.cfc_eq _).symm
    _ = cfc Real.exp ((-β) • qubitHamiltonian) :=
      cfc_comp_smul (R := ℝ) (-β) Real.exp qubitHamiltonian (by fun_prop)
        qubitHamiltonian_isHermitian
    _ = NormedSpace.exp ((-β) • qubitHamiltonian) :=
      CFC.real_exp_eq_normedSpace_exp hscaled

private theorem complex_exp_of_neg_real_re (β : ℝ) :
    (Complex.exp (-(β : ℂ))).re = Real.exp (-β) := by
  simpa only [Complex.ofReal_neg] using Complex.exp_ofReal_re (-β)

/-- The matrix partition trace is the two-level partition function
`exp(β) + exp(-β)`, for every real inverse temperature. -/
theorem qubitGibbsPartition_eq_exp_sum (β : ℝ) :
    (Matrix.trace (gibbsDensity qubitHamiltonian
      qubitHamiltonian_isHermitian β)).re =
        Real.exp β + Real.exp (-β) := by
  rw [qubitGibbsDensity_eq_exp]
  have hscaled : (-β) • qubitHamiltonian =
      Matrix.diagonal (fun i =>
        (-(β : ℂ)) * (if i = 0 then (-1 : ℂ) else 1)) := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [qubitHamiltonian]
  rw [hscaled, Matrix.exp_diagonal]
  simp [Matrix.diagonal, Matrix.trace, Fin.sum_univ_succ,
    complex_exp_of_neg_real_re,
    Complex.exp_ofReal_re, ← Complex.exp_eq_exp_ℂ]

/-- The diagonal qubit spectrum is the normalized Boltzmann distribution for
energies `(-1, +1)` at inverse temperature `β`. -/
theorem qubitGibbsSpectrum_eq_normalizedBoltzmannWeights (β : ℝ) :
    (spectralQubitGibbsState β).eigenvalues 0 =
        Real.exp β / (Real.exp β + Real.exp (-β)) ∧
      (spectralQubitGibbsState β).eigenvalues 1 =
        Real.exp (-β) / (Real.exp β + Real.exp (-β)) := by
  constructor
  · calc
      (spectralQubitGibbsState β).eigenvalues 0 = probOfRapidity β := by
        simp [spectralQubitGibbsState, spectralQubitState, probOfRapidity]
      _ = Real.exp β / (Real.exp β + Real.exp (-β)) :=
        probOfRapidity_eq_softmax β
  · calc
      (spectralQubitGibbsState β).eigenvalues 1 = 1 - probOfRapidity β := by
        simp [spectralQubitGibbsState, spectralQubitState, probOfRapidity]
        ring
      _ = Real.exp (-β) / (Real.exp β + Real.exp (-β)) :=
        one_sub_probOfRapidity β

/-- At zero inverse temperature, both levels of the two-level Gibbs state
have equal population. This is the maximally mixed point of this spectral
probability simplex. -/
theorem qubitGibbsSpectrum_at_zero :
    (spectralQubitGibbsState 0).eigenvalues 0 = 1 / 2 ∧
      (spectralQubitGibbsState 0).eigenvalues 1 = 1 / 2 := by
  obtain ⟨h0, h1⟩ := qubitGibbsSpectrum_eq_normalizedBoltzmannWeights 0
  rw [h0, h1]
  norm_num [Real.exp_zero]

/-- The diagonal qubit family is the actual normalized matrix Gibbs state
for the two-level Hamiltonian with energies `(-1,+1)`. -/
theorem spectralQubitGibbsState_eq_matrixGibbs (β : ℝ) :
    qubitSpectrumMatrix β = qubitMatrixGibbsDensity β := by
  have hweights := qubitGibbsSpectrum_eq_normalizedBoltzmannWeights β
  unfold qubitSpectrumMatrix qubitMatrixGibbsDensity
  rw [qubitGibbsDensity_eq_exp]
  have hscaled : (-β) • qubitHamiltonian =
      Matrix.diagonal (fun i =>
        (-(β : ℂ)) * (if i = 0 then (-1 : ℂ) else 1)) := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [qubitHamiltonian]
  rw [hscaled, Matrix.exp_diagonal]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.diagonal, Matrix.trace,
      Fin.sum_univ_succ, hweights, Complex.ofReal_exp,
      complex_exp_of_neg_real_re, Complex.exp_ofReal_re,
      ← Complex.exp_eq_exp_ℂ] <;> ring_nf

/-- At `β = 0`, the actual trace-normalized matrix Gibbs state is the
maximally mixed qubit `I/2`, not only a probability vector with equal
populations. -/
theorem qubitMatrixGibbsDensity_at_zero_eq_half_identity :
    qubitMatrixGibbsDensity 0 =
      (1 / 2 : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
  rw [← spectralQubitGibbsState_eq_matrixGibbs 0]
  obtain ⟨h0, h1⟩ := qubitGibbsSpectrum_at_zero
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [qubitSpectrumMatrix, Matrix.diagonal, h0, h1]

/-- Reversing inverse temperature exchanges the two level populations. -/
theorem qubitGibbsSpectrum_neg_swaps (β : ℝ) :
    (spectralQubitGibbsState (-β)).eigenvalues 0 =
        (spectralQubitGibbsState β).eigenvalues 1 ∧
      (spectralQubitGibbsState (-β)).eigenvalues 1 =
        (spectralQubitGibbsState β).eigenvalues 0 := by
  obtain ⟨h0, h1⟩ := qubitGibbsSpectrum_eq_normalizedBoltzmannWeights β
  obtain ⟨hneg0, hneg1⟩ := qubitGibbsSpectrum_eq_normalizedBoltzmannWeights (-β)
  constructor
  · rw [hneg0, h1]
    simp [neg_neg, add_comm]
  · rw [hneg1, h0]
    simp [neg_neg, add_comm]

/-- At negative inverse temperature the higher energy level has greater
population in this `(-1, +1)` convention. -/
theorem qubitGibbsSpectrum_negative_beta_inverts (β : ℝ) (hβ : β < 0) :
    (spectralQubitGibbsState β).eigenvalues 0 <
      (spectralQubitGibbsState β).eigenvalues 1 := by
  obtain ⟨h0, h1⟩ := qubitGibbsSpectrum_eq_normalizedBoltzmannWeights β
  rw [h0, h1]
  have he : Real.exp β < Real.exp (-β) := Real.exp_lt_exp.mpr (by linarith [hβ])
  have hden : 0 < Real.exp β + Real.exp (-β) := by positivity
  exact div_lt_div_of_pos_right he hden

/-- In the two-level convention of this file, population inversion is
equivalent to negative inverse temperature. -/
theorem qubitGibbsSpectrum_populationInversion_iff_negative_beta (β : ℝ) :
    (spectralQubitGibbsState β).eigenvalues 0 <
        (spectralQubitGibbsState β).eigenvalues 1 ↔ β < 0 := by
  obtain ⟨h0, h1⟩ := qubitGibbsSpectrum_eq_normalizedBoltzmannWeights β
  rw [h0, h1]
  have hden : 0 < Real.exp β + Real.exp (-β) := by positivity
  constructor
  · intro h
    have h' : Real.exp β < Real.exp (-β) :=
      (div_lt_div_iff_of_pos_right hden).mp h
    have h'' : β < -β := (Real.exp_lt_exp).mp h'
    linarith
  · intro hβ
    apply div_lt_div_of_pos_right _ hden
    exact Real.exp_lt_exp.mpr (by linarith)

/-- The inverse-temperature parameter is the one-dimensional exponential
coordinate: the log-odds of the lower-energy population equal `2 * β`. -/
theorem qubitGibbsSpectrum_logit_eq_two_beta (β : ℝ) :
    logit ((spectralQubitGibbsState β).eigenvalues 0) = 2 * β := by
  have hpop : (spectralQubitGibbsState β).eigenvalues 0 = probOfRapidity β := by
    simp [spectralQubitGibbsState, spectralQubitState, probOfRapidity]
  rw [hpop]
  exact logit_probOfRapidity β

end
