/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import InfoGeometry.Quantum.QuantumProperTimeHamiltonian

set_option autoImplicit false

/-!
# Clock visibility and reduced-state purity

Consequences of the repository's balanced two-path, two-level clock evolution.
The proper times are parameters of the evolution. These statements do not
construct a quantum spacetime metric.
-/

namespace InfoGeometry.Quantum.ClockVisibilityInference

open InfoGeometry.Quantum.QuantumProperTimeHamiltonian

noncomputable section

/-- Linear entropy of the reduced path state is half the lost squared visibility. -/
theorem linearEntropy_eq_visibility (m ω₀ ω₁ τ₀ τ₁ : ℝ) :
    1 - purity2 (reducedPathRho m ω₀ ω₁ τ₀ τ₁) =
      (1 - 4 * Complex.normSq (reducedPathRho m ω₀ ω₁ τ₀ τ₁ 0 1)) / 2 := by
  rw [evolved_reducedPathPurity_exact, evolved_path_visibility_squared]
  ring

/-- For this family of states, visibility determines reduced path purity. -/
theorem purity_eq_iff_visibility_eq (m ω₀ ω₁ τ₀ τ₁ m' ω₀' ω₁' τ₀' τ₁' : ℝ) :
    purity2 (reducedPathRho m ω₀ ω₁ τ₀ τ₁) =
        purity2 (reducedPathRho m' ω₀' ω₁' τ₀' τ₁') ↔
      Complex.normSq (reducedPathRho m ω₀ ω₁ τ₀ τ₁ 0 1) =
        Complex.normSq (reducedPathRho m' ω₀' ω₁' τ₀' τ₁' 0 1) := by
  have h := linearEntropy_eq_visibility m ω₀ ω₁ τ₀ τ₁
  have h' := linearEntropy_eq_visibility m' ω₀' ω₁' τ₀' τ₁'
  constructor <;> intro heq <;> linarith

/-- A mass-dependent common phase cannot be inferred from path purity. -/
theorem purity_independent_of_mass (m m' ω₀ ω₁ τ₀ τ₁ : ℝ) :
    purity2 (reducedPathRho m ω₀ ω₁ τ₀ τ₁) =
      purity2 (reducedPathRho m' ω₀ ω₁ τ₀ τ₁) := by
  rw [evolved_reducedPathPurity_exact, evolved_reducedPathPurity_exact]

/-- A nonzero phase gap can give the same reduced purity as zero gap. -/
theorem purity_revival (m ω₀ ω₁ τ₀ τ₁ : ℝ)
    (h : (ω₁ - ω₀) * (τ₁ - τ₀) = 2 * Real.pi) :
    purity2 (reducedPathRho m ω₀ ω₁ τ₀ τ₁) = 1 := by
  rw [evolved_reducedPathPurity_exact, h]
  rw [show (2 * Real.pi) / 2 = Real.pi by ring, Real.cos_pi]
  norm_num

end

end InfoGeometry.Quantum.ClockVisibilityInference
