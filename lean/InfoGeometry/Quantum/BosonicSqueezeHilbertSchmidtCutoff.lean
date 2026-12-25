/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Analysis.Normed.Ring.InfiniteSum
import InfoGeometry.Quantum.BosonicTwoModeSqueezeCCR
import InfoGeometry.Quantum.QuantumCramerRaoBound

/-!
# Finite-cutoff Hilbert–Schmidt cost of a uniform bosonic squeeze

The existing two-mode CCR owner proves that the coefficients
`(cosh r, sinh r)` preserve the canonical commutator. Here the same
antilinear coefficient is placed on each of `n` retained modes. Its finite
matrix Hilbert–Schmidt square is `n * sinh(r)^2`, so for positive rapidity the
cutoff costs have no uniform bound.

This is a finite-dimensional calculation for each cutoff. It does not define
an infinite-mode operator or Fock implementer, nor does it invoke or prove the
Shale implementability criterion.
-/

namespace InfoGeometry.Quantum.BosonicSqueezeHilbertSchmidtCutoff

open Matrix
open Filter
open scoped Topology

/-- The uniform antilinear block on a finite `n`-mode cutoff. -/
noncomputable def finiteAntilinearBlock (n : ℕ) (r : ℝ) :
    Matrix (Fin n) (Fin n) ℝ := Real.sinh r • (1 : Matrix (Fin n) (Fin n) ℝ)

private theorem frobNormSq_smul_one (n : ℕ) (x : ℝ) :
    InfoGeometry.Quantum.QuantumCramerRaoBound.frobNormSq
        (x • (1 : Matrix (Fin n) (Fin n) ℝ)) = x ^ 2 * (n : ℝ) := by
  simp [InfoGeometry.Quantum.QuantumCramerRaoBound.frobNormSq,
    InfoGeometry.Quantum.QuantumCramerRaoBound.frobInner,
    Matrix.transpose_smul, smul_eq_mul, sq, mul_assoc, mul_comm]

/-- The finite Hilbert–Schmidt square is the number of retained modes times
the squared single-mode antilinear coefficient. -/
theorem finiteAntilinearBlock_frobNormSq (n : ℕ) (r : ℝ) :
    InfoGeometry.Quantum.QuantumCramerRaoBound.frobNormSq
        (finiteAntilinearBlock n r) = (n : ℝ) * (Real.sinh r) ^ 2 := by
  simpa [finiteAntilinearBlock, mul_comm] using
    frobNormSq_smul_one n (Real.sinh r)

/-- The finite cutoff cost is the partial sum of the identical
single-mode coefficient squares. -/
theorem finiteAntilinearBlock_frobNormSq_eq_partialSum (n : ℕ) (r : ℝ) :
    InfoGeometry.Quantum.QuantumCramerRaoBound.frobNormSq
        (finiteAntilinearBlock n r) =
      ∑ _k ∈ Finset.range n, (Real.sinh r) ^ 2 := by
  rw [finiteAntilinearBlock_frobNormSq]
  simp

/-- For positive rapidity, the finite-cutoff Hilbert–Schmidt costs are
unbounded as the number of retained modes increases. -/
theorem finiteAntilinearBlock_frobNormSq_unbounded (r : ℝ) (hr : 0 < r) :
    ∀ M : ℝ, ∃ n : ℕ,
      M < InfoGeometry.Quantum.QuantumCramerRaoBound.frobNormSq
        (finiteAntilinearBlock n r) := by
  have hsinh : 0 < Real.sinh r := Real.sinh_pos_iff.mpr hr
  have hsinhSq : 0 < (Real.sinh r) ^ 2 := sq_pos_of_pos hsinh
  intro M
  obtain ⟨n, hn⟩ := exists_nat_gt (M / (Real.sinh r) ^ 2)
  refine ⟨n, ?_⟩
  rw [finiteAntilinearBlock_frobNormSq]
  exact (div_lt_iff₀ hsinhSq).mp hn

/-- Exact cutoff criterion for the uniform squeeze: the finite-mode
Hilbert–Schmidt costs are unbounded precisely when the rapidity is nonzero.
This is a statement about the sequence of finite cutoffs, not an
infinite-mode operator. -/
theorem finiteAntilinearBlock_frobNormSq_unbounded_iff (r : ℝ) :
    (∀ M : ℝ, ∃ n : ℕ,
      M < InfoGeometry.Quantum.QuantumCramerRaoBound.frobNormSq
        (finiteAntilinearBlock n r)) ↔ r ≠ 0 := by
  constructor
  · intro hun hzero
    subst r
    obtain ⟨n, hn⟩ := hun 0
    rw [finiteAntilinearBlock_frobNormSq] at hn
    simp at hn
  · intro hr M
    have hsinh : Real.sinh r ≠ 0 := Real.sinh_ne_zero.mpr hr
    have hsinhSq : 0 < (Real.sinh r) ^ 2 := sq_pos_of_ne_zero hsinh
    obtain ⟨n, hn⟩ := exists_nat_gt (M / (Real.sinh r) ^ 2)
    refine ⟨n, ?_⟩
    rw [finiteAntilinearBlock_frobNormSq]
    exact (div_lt_iff₀ hsinhSq).mp hn

/-- At positive rapidity, the constant sequence of squared antilinear
coefficients is not summable. This is the scalar series obstruction behind
the growing finite-cutoff costs; it does not assert an infinite-mode
operator or a Fock-space implementability theorem. -/
theorem antilinearCoefficientSq_not_summable (r : ℝ) (hr : 0 < r) :
    ¬ Summable (fun _ : ℕ => (Real.sinh r) ^ 2) := by
  intro hs
  have hzero : Filter.Tendsto (fun _ : ℕ => (Real.sinh r) ^ 2) atTop (𝓝 0) :=
    hs.tendsto_atTop_zero
  have hconst : Filter.Tendsto (fun _ : ℕ => (Real.sinh r) ^ 2) atTop
      (𝓝 ((Real.sinh r) ^ 2)) := tendsto_const_nhds
  have heq : (Real.sinh r) ^ 2 = 0 := tendsto_nhds_unique hconst hzero
  have hpos : 0 < (Real.sinh r) ^ 2 :=
    sq_pos_of_pos (Real.sinh_pos_iff.mpr hr)
  exact (ne_of_gt hpos) heq

/-- The CCR-preserving squeeze coefficients and their finite-cutoff
Hilbert–Schmidt cost are certified together. -/
theorem hyperbolic_squeeze_ccr_and_cutoff_cost
    {ι : Type*} [DecidableEq ι] {A : Type*} [Ring A] [Algebra ℝ A]
    (rpa : InfoGeometry.Physics.NuclearPhononRPA.PhononRPA ι A)
    (i j : ι) (n : ℕ) (r : ℝ) :
    InfoGeometry.Physics.NuclearPhononRPA.comm
        (InfoGeometry.Quantum.BosonicTwoModeSqueezeCCR.squeezedAnnihilator
          rpa i j (Real.cosh r) (Real.sinh r))
        (InfoGeometry.Quantum.BosonicTwoModeSqueezeCCR.squeezedCreator
          rpa i j (Real.cosh r) (Real.sinh r)) = 1 ∧
      InfoGeometry.Quantum.QuantumCramerRaoBound.frobNormSq
        (finiteAntilinearBlock n r) = (n : ℝ) * (Real.sinh r) ^ 2 := by
  exact ⟨InfoGeometry.Quantum.BosonicTwoModeSqueezeCCR.hyperbolic_squeezed_CCR
      rpa i j r,
    finiteAntilinearBlock_frobNormSq n r⟩

end InfoGeometry.Quantum.BosonicSqueezeHilbertSchmidtCutoff
