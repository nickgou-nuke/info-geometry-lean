/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import InfoGeometry.CausalFermion.FiniteSpinSpectrumBridge
import InfoGeometry.CausalFermion.FiniteComplexKernel
import InfoGeometry.CausalFermion.FiniteAlgebraicSpectrum

set_option autoImplicit false

noncomputable section

namespace InfoGeometry.CausalFermion

open InfoGeometry.CausalFermion

/-- The existing matrix root variance is exactly the pairwise-square variance
of its real root-modulus multiset. -/
theorem matrixRootModulusVariance_eq_moduli_pairwise
    {d : ℕ} (A : Matrix (Fin d) (Fin d) ℂ) :
    matrixRootModulusVariance A =
      (1 / (2 * ((algebraicSpectrumModuli A).card : ℝ))) *
        Multiset.sum ((algebraicSpectrumModuli A).map fun r =>
          Multiset.sum ((algebraicSpectrumModuli A).map fun s => (r - s) ^ 2)) := by
  simp [matrixRootModulusVariance, algebraicSpectrumModuli, algebraicSpectrum]

/-- The standard finite κ-corrected action is the direct pairwise-square
functional of the padded intrinsic range-chain modulus list. The hypothesis
that η is Hermitian is used by the root-to-modulus bridge. -/
theorem finiteClosedChainKappaLagrangian_eq_paddedRangeModuli
    (n : ℕ) {H : Type*} [Fintype H] [DecidableEq H] (κ : ℝ)
    (η : Matrix (Fin (2 * n)) (Fin (2 * n)) ℂ)
    (E F : Matrix (Fin (2 * n)) H ℂ) (hη : η.IsHermitian) :
    let μ : Multiset ℝ :=
      (finiteEvaluationClosedChainPaddedSpectrum (2 * n) η E F).map
        (fun z : ℂ => ‖z‖)
    finiteClosedChainKappaLagrangian n κ η E F =
      (1 / (2 * (μ.card : ℝ))) *
          Multiset.sum (μ.map fun r => Multiset.sum (μ.map fun s => (r - s) ^ 2))
        + κ * (Multiset.sum μ) ^ 2 := by
  dsimp
  have hμ :=
    finiteEvaluationClosedChainPaddedSpectrum_moduli_eq_algebraicSpectrumModuli_fin
      η E F hη
  have hroot :
      (algebraicSpectrum (complexClosedChain η E F)).map
          (fun z : ℂ => ‖z‖) =
        (finiteEvaluationClosedChainPaddedSpectrum (2 * n) η E F).map
          (fun z : ℂ => ‖z‖) := by
    simpa [algebraicSpectrumModuli] using hμ.symm
  unfold finiteClosedChainKappaLagrangian
  rw [matrixRootModulusVariance_eq_moduli_pairwise]
  rw [hμ.symm, hroot]

end InfoGeometry.CausalFermion
