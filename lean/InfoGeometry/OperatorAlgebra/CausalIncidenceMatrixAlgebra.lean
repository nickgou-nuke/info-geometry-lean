/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import Mathlib.Data.Matrix.Basic
import Mathlib.Tactic

set_option autoImplicit false

/-!
# Finite causal incidence matrices

A preorder-supported matrix algebra is closed under multiplication by
transitivity. Intersecting that triangular support with its transpose support
forces off-diagonal entries to vanish when the relation is antisymmetric.
This is a finite matrix theorem; it does not construct a C*-correspondence,
a measured groupoid, or a Stinespring dilation.
-/

namespace InfoGeometry.OperatorAlgebra.CausalIncidenceMatrixAlgebra

/-- Matrix support lies in a given directed relation. -/
def Supported {α : Type*} [DecidableEq α] {R : Type*} [Zero R]
    (r : α → α → Prop) (A : Matrix α α R) : Prop :=
  ∀ i j, A i j ≠ 0 → r i j

/-- Transitive support is closed under matrix multiplication. The proof uses
that a nonzero summand must have both factors nonzero, then applies relation
transitivity to the intermediate index. -/
theorem supported_mul {α : Type*} [Fintype α] [DecidableEq α]
    (r : α → α → Prop) (A B : Matrix α α ℝ)
    (htrans : ∀ i j k, r i j → r j k → r i k)
    (hA : Supported r A) (hB : Supported r B) :
    Supported r (A * B) := by
  intro i j hij
  by_contra hnot
  have hzero : (A * B) i j = 0 := by
    rw [Matrix.mul_apply]
    apply Finset.sum_eq_zero
    intro k hk
    by_cases hai : A i k = 0
    · simp [hai]
    · by_cases hbj : B k j = 0
      · simp [hbj]
      · exact False.elim (hnot (htrans i k j (hA i k hai) (hB k j hbj)))
  exact hij hzero

/-- If both a matrix and its transpose have support in an antisymmetric
relation, every off-diagonal entry vanishes. Thus the self-adjoint part of a
finite causal incidence support is diagonal. -/
theorem transpose_supported_is_diagonal {α : Type*} [DecidableEq α]
    (r : α → α → Prop) (A : Matrix α α ℝ)
    (hanti : ∀ i j, r i j → r j i → i = j)
    (hA : Supported r A) (hAT : Supported r (Matrix.transpose A)) :
    ∀ i j, i ≠ j → A i j = 0 := by
  intro i j hne
  by_contra hnonzero
  have hij := hA i j hnonzero
  have hji : r j i := by
    apply hAT j i
    simpa only [Matrix.transpose_apply] using hnonzero
  exact hne (hanti i j hij hji)

/-- Every diagonal matrix is supported in a reflexive relation. -/
theorem diagonal_supported {α : Type*} [DecidableEq α] {r : α → α → Prop}
    (href : ∀ i, r i i) (d : α → ℝ) :
    Supported r (Matrix.diagonal d) := by
  intro i j hij
  by_cases h : i = j
  · simpa [h] using href i
  · simp [Matrix.diagonal, h] at hij

end InfoGeometry.OperatorAlgebra.CausalIncidenceMatrixAlgebra

#print axioms InfoGeometry.OperatorAlgebra.CausalIncidenceMatrixAlgebra.supported_mul
#print axioms InfoGeometry.OperatorAlgebra.CausalIncidenceMatrixAlgebra.transpose_supported_is_diagonal
#print axioms InfoGeometry.OperatorAlgebra.CausalIncidenceMatrixAlgebra.diagonal_supported
