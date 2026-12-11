/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import InfoGeometry.Combinatorics.LeechEvenIntegral
set_option autoImplicit false

/-!
# Pointwise `T`-phase on the explicitly constructed even numerator

The Golay numerator owner proves that every vector in its scaled realization has an even
integer squared norm. This file transports that fact to the pointwise modular `T` phase. It does
not identify the numerator with the standard Leech lattice or sum the pointwise kernels into a
theta series.
-/

noncomputable section

namespace InfoGeometry.Canonical.Candidates.LeechEvenNumeratorTPhase

open Complex
open InfoGeometry.Combinatorics.LeechEvenIntegral

local notation "LeechWord" => InfoGeometry.Combinatorics.GolayConstructionA.IntegerWord24
local notation "leechNumerator" => InfoGeometry.Combinatorics.LeechLattice.numerator
local notation "leechScaledRealization" =>
  InfoGeometry.Combinatorics.LeechLattice.scaledRealization

/-- Every scaled vector in the explicitly constructed numerator has trivial pointwise
`T`-phase. This is the finite-carrier consequence of evenness; it is not a modularity theorem for
an infinite theta series. -/
theorem scaled_numerator_T_phase_trivial {a : LeechWord} (ha : a ∈ leechNumerator) :
    Complex.exp (Complex.I * Real.pi *
      ((∑ i, leechScaledRealization a i * leechScaledRealization a i : ℝ) : ℂ)) = 1 := by
  obtain ⟨k, hk⟩ := scaled_normSq_is_even_integer ha
  have hnormC :
      ((∑ i, leechScaledRealization a i * leechScaledRealization a i : ℝ) : ℂ) =
        (2 : ℂ) * (k : ℂ) := by
    rw [hk]
    push_cast
    rfl
  rw [hnormC]
  have harg : Complex.I * Real.pi * ((2 : ℂ) * (k : ℂ)) =
      (k : ℂ) * (2 * Real.pi * Complex.I) := by
    ring
  rw [harg]
  exact Complex.exp_int_mul_two_pi_mul_I k

/-- The theta summand of each scaled numerator vector is invariant under the modular
translation `τ ↦ τ + 1`. This is a pointwise statement; no convergence or infinite-sum
interchange is used. -/
theorem scaled_numerator_thetaSummand_T_invariant
    {a : LeechWord} (ha : a ∈ leechNumerator) (τ : ℂ) :
    Complex.exp (Complex.I * Real.pi * (τ + 1) *
        ((∑ i, leechScaledRealization a i * leechScaledRealization a i : ℝ) : ℂ)) =
      Complex.exp (Complex.I * Real.pi * τ *
        ((∑ i, leechScaledRealization a i * leechScaledRealization a i : ℝ) : ℂ)) := by
  obtain ⟨k, hk⟩ := scaled_normSq_is_even_integer ha
  have hnormC :
      ((∑ i, leechScaledRealization a i * leechScaledRealization a i : ℝ) : ℂ) =
        (2 : ℂ) * (k : ℂ) := by
    rw [hk]
    push_cast
    rfl
  rw [hnormC]
  have harg :
      Complex.I * Real.pi * (τ + 1) * ((2 : ℂ) * (k : ℂ)) =
        Complex.I * Real.pi * τ * ((2 : ℂ) * (k : ℂ)) +
          (k : ℂ) * (2 * Real.pi * Complex.I) := by
    ring
  rw [harg, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]

/-- The norm-four shell vectors from any of the candidate families also have trivial `T`-phase.
The conclusion uses only their proved membership in the numerator. -/
theorem shell_vector_T_phase_trivial {a : LeechWord}
    (ha : a ∈ leechNumerator)
    (hnorm : (∑ i, leechScaledRealization a i * leechScaledRealization a i : ℝ) = 4) :
    Complex.exp (Complex.I * Real.pi * (4 : ℂ)) = 1 := by
  have h := scaled_numerator_T_phase_trivial ha
  rw [hnorm] at h
  exact h

end InfoGeometry.Canonical.Candidates.LeechEvenNumeratorTPhase
