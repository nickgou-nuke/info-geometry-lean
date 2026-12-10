/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Finset.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import InfoGeometry.Analytic.LogSumExp
set_option autoImplicit false

/-!
# Finite-spectrum thermofield double partial trace

For a nonempty finite energy spectrum, the normalized thermofield vector has
amplitudes `exp(-β E_i / 2) / sqrt(Z)`. Its partial trace is proved directly
to be the diagonal Gibbs density with weights `exp(-β E_i) / Z`.
-/

namespace InfoGeometry.Canonical.ThermofieldDoubleStateBridge

open Finset

/-- Finite canonical partition function for a real energy function. -/
noncomputable def partitionFunction {I : Type*} [Fintype I] (β : ℝ) (E : I → ℝ) : ℝ :=
  ∑ i : I, Real.exp (-β * E i)

lemma partitionFunction_pos {I : Type*} [Fintype I] [DecidableEq I] [Nonempty I]
    (β : ℝ) (E : I → ℝ) : 0 < partitionFunction β E := by
  unfold partitionFunction
  exact Finset.sum_pos (fun i _ => Real.exp_pos _) Finset.univ_nonempty

/-- A normalized real thermofield amplitude on the doubled finite spectrum. -/
noncomputable def tfdAmplitude {I : Type*} [Fintype I] [DecidableEq I] [Nonempty I]
    (β : ℝ) (E : I → ℝ) (i j : I) : ℝ :=
  if i = j then
    Real.exp (-β * E i / 2) / Real.sqrt (partitionFunction β E)
  else 0

/-- Partial trace over the second copy of the finite spectrum. -/
noncomputable def reducedDensity {I : Type*} [Fintype I] [DecidableEq I] [Nonempty I]
    (β : ℝ) (E : I → ℝ) (j l : I) : ℝ :=
  ∑ i : I, tfdAmplitude β E i j * tfdAmplitude β E i l

/-- The thermofield vector is normalized: its squared norm is one. -/
theorem tfd_norm_sq_eq_one {I : Type*} [Fintype I] [DecidableEq I] [Nonempty I]
    (β : ℝ) (E : I → ℝ) :
    (∑ i : I, (tfdAmplitude β E i i) ^ 2) = 1 := by
  have hZpos := partitionFunction_pos β E
  have hterm (i : I) : (tfdAmplitude β E i i) ^ 2 =
      Real.exp (-β * E i) / partitionFunction β E := by
    simp [tfdAmplitude]
    have hsqrt_sq : (Real.sqrt (partitionFunction β E)) ^ 2 = partitionFunction β E :=
      Real.sq_sqrt (le_of_lt hZpos)
    have hexp : (Real.exp (-(β * E i) / 2)) ^ 2 = Real.exp (-(β * E i)) := by
      rw [sq, ← Real.exp_add]
      congr 1
      ring
    rw [div_pow, hexp, hsqrt_sq]
  calc
    (∑ i : I, (tfdAmplitude β E i i) ^ 2)
        = ∑ i : I, Real.exp (-β * E i) / partitionFunction β E := by
            apply Finset.sum_congr rfl
            intro i hi
            exact hterm i
    _ = partitionFunction β E / partitionFunction β E := by
          simp_rw [div_eq_mul_inv]
          rw [← Finset.sum_mul]
          rfl
    _ = 1 := div_self (ne_of_gt hZpos)

/-- The actual reduced density matrix is diagonal with normalized Gibbs weights. -/
theorem tfd_partial_trace_eq_gibbs_density {I : Type*} [Fintype I] [DecidableEq I] [Nonempty I]
    (β : ℝ) (E : I → ℝ) (j l : I) :
    reducedDensity β E j l =
      if j = l then Real.exp (-β * E j) / partitionFunction β E else 0 := by
  classical
  by_cases hjl : j = l
  · subst l
    unfold reducedDensity
    have hZpos := partitionFunction_pos β E
    have hsqrt_ne : Real.sqrt (partitionFunction β E) ≠ 0 :=
      ne_of_gt (Real.sqrt_pos.mpr hZpos)
    have hsqrt_sq : (Real.sqrt (partitionFunction β E)) ^ 2 = partitionFunction β E :=
      Real.sq_sqrt (le_of_lt hZpos)
    have hsum :
        (∑ i : I, tfdAmplitude β E i j * tfdAmplitude β E i j) =
          tfdAmplitude β E j j * tfdAmplitude β E j j := by
      apply Finset.sum_eq_single j
      · intro i hi hij
        simp [tfdAmplitude, hij]
      · intro hj
        simp at hj
    rw [hsum]
    simp only [tfdAmplitude, ↓reduceIte]
    have hexp : (Real.exp (-(β * E j) / 2)) ^ 2 = Real.exp (-(β * E j)) := by
      rw [sq, ← Real.exp_add]
      congr 1
      ring
    have hnum : Real.exp (-(β * E j) / 2) * Real.exp (-(β * E j) / 2) =
        Real.exp (-(β * E j)) := by
      rw [← sq, hexp]
    have hden : Real.sqrt (partitionFunction β E) * Real.sqrt (partitionFunction β E) =
        partitionFunction β E := by
      rw [← sq, hsqrt_sq]
    have hnum' : Real.exp (-β * E j / 2) * Real.exp (-β * E j / 2) =
        Real.exp (-β * E j) := by
      have harg : -β * E j / 2 = -(β * E j) / 2 := by ring
      calc
        Real.exp (-β * E j / 2) * Real.exp (-β * E j / 2) =
            Real.exp (-(β * E j) / 2) * Real.exp (-(β * E j) / 2) := by rw [harg]
        _ = Real.exp (-(β * E j)) := hnum
        _ = Real.exp (-β * E j) := by congr 1; ring
    rw [div_mul_div_comm, hnum', hden]
  · unfold reducedDensity
    rw [if_neg hjl]
    apply Finset.sum_eq_zero
    intro i hi
    by_cases hij : i = j
    · subst i
      simp [tfdAmplitude, hjl]
    · simp [tfdAmplitude, hij]

/-! ## Bernoulli information curvature of the two-level TFD -/

/-- Occupation statistic on the two energy levels `0` and `1`. -/
def binaryOccupation : Fin 2 → ℝ := fun i => (i : ℝ)

/-- Log-partition potential of a two-level fermionic mode, in natural parameter `x`. -/
noncomputable def binaryFermiPotential (x : ℝ) : ℝ :=
  InfoGeometry.Analytic.logSumExp (fun _ : Fin 2 => 1) binaryOccupation x

lemma binaryFermiPotential_eq (x : ℝ) :
    binaryFermiPotential x = Real.log (1 + Real.exp x) := by
  unfold binaryFermiPotential InfoGeometry.Analytic.logSumExp
    InfoGeometry.Analytic.logSumExpPartition binaryOccupation
  simp [Fin.sum_univ_two]

/-- The finite log-sum-exp Hessian theorem identifies this mode's curvature
with the variance of its occupation statistic. -/
theorem binaryFermi_curvature_eq_variance (x : ℝ) :
    deriv (fun t => deriv binaryFermiPotential t) x =
      InfoGeometry.Analytic.logSumExpVariance (fun _ : Fin 2 => 1)
        binaryOccupation x := by
  exact InfoGeometry.Analytic.logSumExp_secondDeriv_eq_variance
    (fun _ : Fin 2 => 1) binaryOccupation (fun _ => one_pos) x

/-- The first log-partition derivative is the occupation probability of the
excited level, which is the squared corresponding TFD amplitude. -/
theorem binaryFermi_deriv_eq_tfd_occupation (β ω : ℝ) :
    deriv binaryFermiPotential (-(β * ω)) =
      (tfdAmplitude β (fun i : Fin 2 => if i = 0 then 0 else ω) 1 1) ^ 2 := by
  change deriv (InfoGeometry.Analytic.logSumExp (fun _ : Fin 2 => 1)
    binaryOccupation) (-(β * ω)) = _
  rw [InfoGeometry.Analytic.logSumExp_deriv_eq_mean
    (fun _ : Fin 2 => 1) binaryOccupation (fun _ => one_pos)]
  simp only [InfoGeometry.Analytic.logSumExpMean,
    InfoGeometry.Analytic.logSumExpMoment1,
    InfoGeometry.Analytic.logSumExpPartition,
    binaryOccupation]
  simp [Fin.sum_univ_two]
  have hZ : partitionFunction β (fun i : Fin 2 => if i = 0 then 0 else ω) =
      1 + Real.exp (-(β * ω)) := by
    unfold partitionFunction
    simp [Fin.sum_univ_two]
  have hpos : 0 < 1 + Real.exp (-(β * ω)) := by positivity
  have hprob :
      (tfdAmplitude β (fun i : Fin 2 => if i = 0 then 0 else ω) 1 1) ^ 2 =
        Real.exp (-(β * ω)) / (1 + Real.exp (-(β * ω))) := by
    simp [tfdAmplitude, hZ]
    rw [div_pow]
    have hexp : (Real.exp (-(β * ω) / 2)) ^ 2 = Real.exp (-(β * ω)) := by
      rw [sq, ← Real.exp_add]
      congr 1
      ring
    rw [hexp, Real.sq_sqrt (le_of_lt hpos)]
  rw [hprob]

/-- In the TFD at energies `0` and `ω`, the Bernoulli Fisher curvature is the
product of the two reduced Gibbs probabilities, equivalently the product of
the squared normalized thermofield amplitudes. -/
theorem binaryFermi_curvature_eq_tfd_probability_product (β ω : ℝ) :
    deriv (fun t => deriv binaryFermiPotential t) (-(β * ω)) =
      (tfdAmplitude β (fun i : Fin 2 => if i = 0 then 0 else ω) 0 0) ^ 2 *
        (tfdAmplitude β (fun i : Fin 2 => if i = 0 then 0 else ω) 1 1) ^ 2 := by
  rw [binaryFermi_curvature_eq_variance]
  have hZ : partitionFunction β (fun i : Fin 2 => if i = 0 then 0 else ω) =
      1 + Real.exp (-(β * ω)) := by
    unfold partitionFunction
    simp [Fin.sum_univ_two]
  have hpos : 0 < 1 + Real.exp (-(β * ω)) := by positivity
  have hprob0 :
      (tfdAmplitude β (fun i : Fin 2 => if i = 0 then 0 else ω) 0 0) ^ 2 =
        1 / (1 + Real.exp (-(β * ω))) := by
    simp [tfdAmplitude, hZ, Real.sq_sqrt (le_of_lt hpos)]
  have hprob1 :
      (tfdAmplitude β (fun i : Fin 2 => if i = 0 then 0 else ω) 1 1) ^ 2 =
        Real.exp (-(β * ω)) / (1 + Real.exp (-(β * ω))) := by
    simp [tfdAmplitude, hZ]
    rw [div_pow]
    have hexp : (Real.exp (-(β * ω) / 2)) ^ 2 = Real.exp (-(β * ω)) := by
      rw [sq, ← Real.exp_add]
      congr 1
      ring
    rw [hexp, Real.sq_sqrt (le_of_lt hpos)]
  rw [hprob0, hprob1]
  simp only [InfoGeometry.Analytic.logSumExpVariance,
    InfoGeometry.Analytic.logSumExpSecondMoment,
    InfoGeometry.Analytic.logSumExpMean,
    InfoGeometry.Analytic.logSumExpMoment2,
    InfoGeometry.Analytic.logSumExpMoment1,
    InfoGeometry.Analytic.logSumExpPartition, binaryOccupation]
  simp [Fin.sum_univ_two]
  field_simp [ne_of_gt hpos]
  ring

/-- The unnormalized Thermofield Double state amplitude `c_n(β) = e^{-β E_n / 2}`. -/
noncomputable def tfdStateCoeff (β : ℝ) (E : ℕ → ℝ) (n : ℕ) : ℝ :=
  Real.exp (-β * E n / 2)

/-- The squared amplitude of `tfdStateCoeff` equals the Boltzmann weight. -/
theorem tfd_squared_amplitude_eq_boltzmann (β : ℝ) (E : ℕ → ℝ) (n : ℕ) :
    (tfdStateCoeff β E n) ^ 2 = Real.exp (-β * E n) := by
  dsimp [tfdStateCoeff]
  rw [sq, ← Real.exp_add]
  congr 1
  ring

/-- Finite sum of squared TFD amplitudes equals the canonical partition function `Z_N(β)`. -/
theorem tfd_norm_sq_eq_partition_function (β : ℝ) (E : ℕ → ℝ) (N : ℕ) :
    (range N).sum (fun n => (tfdStateCoeff β E n) ^ 2) =
      (range N).sum (fun n => Real.exp (-β * E n)) := by
  apply sum_congr rfl
  intro n _
  exact tfd_squared_amplitude_eq_boltzmann β E n

end InfoGeometry.Canonical.ThermofieldDoubleStateBridge
