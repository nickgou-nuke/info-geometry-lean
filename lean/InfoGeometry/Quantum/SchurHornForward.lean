/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
module

public import InfoGeometry.Optimization.Majorization
public import Mathlib.Basic.Complex.BigOperators
public import Mathlib.LinearAlgebra.Matrix.ConjTranspose

@[expose] public section

/-!
# The forward Schur–Horn implication

Given an explicit unitary diagonalization, the diagonal entries are
majorized by the real spectrum. The matrix of squared moduli witnesses
the doubly stochastic action on the spectrum.
-/

namespace InfoGeometry.Quantum.SchurHornForward

open Matrix InfoGeometry.Optimization

variable {n : Type*}

/-- Squared transition amplitudes between the two coordinate bases. -/
noncomputable def modSquared (U : Matrix n n ℂ) : Matrix n n ℝ :=
  Matrix.of fun i j => Complex.normSq (U i j)

variable [Fintype n] [DecidableEq n]

theorem modSquared_mem_doublyStochastic (U : Matrix n n ℂ)
    (hrow : U * Uᴴ = 1) (hcol : Uᴴ * U = 1) :
    modSquared U ∈ doublyStochastic ℝ n := by
  rw [mem_doublyStochastic_iff_sum]
  refine ⟨fun i j => Complex.normSq_nonneg (U i j), ?_, ?_⟩
  · intro i
    apply Complex.ofReal_injective
    rw [Complex.ofReal_sum, Complex.ofReal_one]
    have h : (U * Uᴴ) i i = 1 := by rw [hrow, Matrix.one_apply_eq]
    simpa only [modSquared, Matrix.of_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
      Complex.star_def, Complex.mul_conj] using h
  · intro j
    apply Complex.ofReal_injective
    rw [Complex.ofReal_sum, Complex.ofReal_one]
    have h : (Uᴴ * U) j j = 1 := by rw [hcol, Matrix.one_apply_eq]
    simpa only [modSquared, Matrix.of_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
      Complex.star_def, Complex.normSq_eq_conj_mul_self] using h

/-- The entire complex diagonal is real and given by a matrix-vector product.
This identity itself does not require unitarity. -/
theorem diag_congruence (U : Matrix n n ℂ) (v : n → ℝ) (i : n) :
    (U * diagonal (fun j => (v j : ℂ)) * Uᴴ) i i = ((modSquared U *ᵥ v) i : ℂ) := by
  rw [Matrix.mul_apply, Matrix.mulVec_apply_eq_sum, Complex.ofReal_sum]
  refine Finset.sum_congr rfl ?_
  intro j _
  simp only [Matrix.mul_diagonal, Matrix.conjTranspose_apply, Complex.star_def,
    modSquared, Matrix.of_apply, Complex.ofReal_mul]
  rw [mul_right_comm, Complex.mul_conj]

/-- For an explicit unitary eigenbasis, every top diagonal sum is bounded by
the corresponding top eigenvalue sum and the totals agree. -/
theorem diagonal_majorized (U : Matrix n n ℂ) (v : n → ℝ)
    (hrow : U * Uᴴ = 1) (hcol : Uᴴ * U = 1) :
    majorized (fun i => ((U * diagonal (fun j => (v j : ℂ)) * Uᴴ) i i).re) v := by
  simp only [diag_congruence, Complex.ofReal_re]
  exact majorized_of_mem_doublyStochastic (modSquared_mem_doublyStochastic U hrow hcol) v

end InfoGeometry.Quantum.SchurHornForward
