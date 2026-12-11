/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import Mathlib
set_option autoImplicit false

/-!
# Candidate finite-window diagonal trace on the Witt Finsupp carrier

This candidate proves the finite-window independence step for the trace
definition on `ℤ →₀ R`. It makes no claim yet about trace cyclicity for
operator commutators or about the Witt cocycle.
-/

namespace InfoGeometry.Canonical.Candidates.FinsuppDiagonalTrace

/-- A basis vector with explicitly supplied finite support. Unlike
`Finsupp.single`, this constructor does not ask for decidable equality on the
coefficient type. -/
def finiteBasisVector {R : Type*} [Semiring R] [Nontrivial R]
    [DecidableEq ℤ] (k : ℤ) : ℤ →₀ R where
  support := {k}
  toFun := fun j => if j = k then 1 else 0
  mem_support_toFun := by
    intro j
    by_cases h : j = k
    · subst j
      simp
    · simp [h]

@[simp] theorem finiteBasisVector_apply_self {R : Type*} [Semiring R] [Nontrivial R]
    [DecidableEq ℤ] (k : ℤ) :
    finiteBasisVector k k = 1 := by
  simp [finiteBasisVector]

@[simp] theorem finiteBasisVector_apply_ne {R : Type*} [Semiring R] [Nontrivial R]
    [DecidableEq ℤ]
    {j k : ℤ} (h : j ≠ k) : finiteBasisVector k j = 0 := by
  simp [finiteBasisVector, h]

/-- The diagonal sum of an endomorphism over a specified finite window. -/
def finDiagTrace {R : Type*} [Semiring R] [Nontrivial R] [DecidableEq ℤ]
    (F : Module.End R (ℤ →₀ R)) (S : Finset ℤ) : R :=
  ∑ k ∈ S, F (finiteBasisVector k) k

/-- Enlarging the window does not change the trace when every added diagonal
coefficient vanishes. -/
theorem finDiagTrace_window_independent {R : Type*} [Semiring R] [Nontrivial R]
    [DecidableEq ℤ]
    (F : Module.End R (ℤ →₀ R)) (S₁ S₂ : Finset ℤ)
    (hsub : S₁ ⊆ S₂)
    (hzero : ∀ k ∈ S₂ \ S₁, F (finiteBasisVector k) k = 0) :
    finDiagTrace F S₁ = finDiagTrace F S₂ := by
  unfold finDiagTrace
  apply Finset.sum_subset hsub
  intro k hk hknot
  exact hzero k (Finset.mem_sdiff.mpr ⟨hk, hknot⟩)

end InfoGeometry.Canonical.Candidates.FinsuppDiagonalTrace

#print axioms InfoGeometry.Canonical.Candidates.FinsuppDiagonalTrace.finiteBasisVector
#print axioms InfoGeometry.Canonical.Candidates.FinsuppDiagonalTrace.finDiagTrace_window_independent
