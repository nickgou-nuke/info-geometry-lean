/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import Mathlib.Algebra.Group.Action.End
import Mathlib.LinearAlgebra.Matrix.Permutation
import SelfReference.AgentTraceCategory

set_option autoImplicit false

/-!
# Permutation representations carried by agent symmetries

The representation-theory source advertises finite-dimensional linear
representations.  For a general deterministic agent, its state type need not
be a vector space, so the canonical unconditional object is instead the
permutation representation of a group action on states.  A second action on
inputs and one-step equivariance lift this representation to execution traces.
This module proves that exact algebraic fragment and makes no linearity or
finite-dimensionality claim.
-/

namespace SelfReference.AgentRepresentation

universe u v

variable (A : Agent.{u})

/-- A group action on agent states induces the canonical homomorphism to
permutations of the state space. -/
def statePermutationRepresentation {G : Type v} [Group G]
    [MulAction G A.State] : G →* Equiv.Perm A.State :=
  MulAction.toPermHom G A.State

/-- The permutation representation is injective exactly when the action on
states is faithful.  This identifies the upstream repository's faithfulness
check with Mathlib's native action predicate. -/
theorem statePermutationRepresentation_injective_iff_faithful
    {G : Type v} [Group G] [MulAction G A.State] :
    Function.Injective (statePermutationRepresentation (A := A) (G := G)) ↔
      FaithfulSMul G A.State := by
  constructor
  · intro hinj
    refine ⟨?_⟩
    intro g h hact
    apply hinj
    apply Equiv.ext
    intro s
    exact hact s
  · intro hfaithful g h hrep
    apply hfaithful.eq_of_smul_eq_smul
    intro s
    have hs := congrArg (fun p : Equiv.Perm A.State => p s) hrep
    simpa [statePermutationRepresentation] using hs

/-! ### Finite cyclic matrix representation from the Python entrypoint

The upstream `CyclicGroup.regular_representation` enumerates residues, acts by
addition modulo the group order, and stores a `1` in row `g + j`, column `j`.
The following matrix has exactly that row/column convention. It is an exact
rational matrix model of the Python's zero/one entries; it does not model NumPy
execution or its complex dtype.
-/

/-- Matrix of left translation by `g` on the cyclic group `ZMod (n + 1)`.
Rows are output basis indices and columns are input basis indices. -/
def cyclicRegularMatrix (n : ℕ) (g : ZMod (n + 1)) :
    Matrix (ZMod (n + 1)) (ZMod (n + 1)) ℚ :=
  Matrix.of fun i j => if i = g + j then 1 else 0

@[simp] theorem cyclicRegularMatrix_apply (n : ℕ) (g i j : ZMod (n + 1)) :
    cyclicRegularMatrix n g i j = if i = g + j then 1 else 0 := rfl

@[simp] theorem cyclicRegularMatrix_zero (n : ℕ) :
    cyclicRegularMatrix n (0 : ZMod (n + 1)) = 1 := by
  ext i j
  simp [cyclicRegularMatrix, Matrix.one_apply]

/-- Left-translation matrices respect the source's additive multiplication
order: applying `h` and then `g` gives translation by `g + h`. -/
theorem cyclicRegularMatrix_add (n : ℕ) (g h : ZMod (n + 1)) :
    cyclicRegularMatrix n g * cyclicRegularMatrix n h =
      cyclicRegularMatrix n (g + h) := by
  ext i j
  simp only [cyclicRegularMatrix_apply, Matrix.mul_apply]
  rw [Finset.sum_eq_single (h + j)]
  · simp [add_assoc]
  · intro k _ hk
    simp [hk]
  · intro hmem
    exact (hmem (Finset.mem_univ _)).elim

/-- The character of the cyclic regular matrix representation is the regular
character: its trace is the group order at the identity and zero elsewhere. -/
theorem cyclicRegularMatrix_trace (n : ℕ) (g : ZMod (n + 1)) :
    Matrix.trace (cyclicRegularMatrix n g) =
      if g = 0 then (n + 1 : ℚ) else 0 := by
  by_cases hg : g = 0
  · subst g
    simp [Matrix.trace, cyclicRegularMatrix, Matrix.diag, Matrix.of_apply]
  · simp only [Matrix.trace, cyclicRegularMatrix, Matrix.diag, Matrix.of_apply]
    rw [ite_eq_right hg]
    have hfixed : ∀ i : ZMod (n + 1), i ≠ g + i := by
      intro i h
      apply hg
      have heq : g + i = 0 + i := by simpa using h.symm
      exact add_right_cancel heq
    simp [hfixed]

/-! ### Natural symmetric-group representation from the Python entrypoint

The upstream `SymmetricGroup.permutation_representation` places a `1` in
row `σ(column)` and column `column`. Mathlib's `Equiv.Perm.permMatrix` uses
the transpose convention, so Mathlib's already-proved `permMatrixHom` is the
source-compatible representation. This is an exact rational matrix model of
the deterministic zero/one matrix semantics; it does not claim NumPy runtime
refinement or the source's bounded enumeration algorithm (`2 ≤ n ≤ 8`).
-/

/-- Source-oriented natural permutation matrices over `ℚ`.

The row index is the output basis index and the column index is the input
basis index, matching `matrix[element[column], column] = 1` in Python. -/
def symmetricNaturalMatrixRepresentation (n : ℕ) :
    Equiv.Perm (Fin n) →* Matrix (Fin n) (Fin n) ℚ :=
  Matrix.permMatrixHom (R := ℚ)

/-- The source-oriented representation is the transpose of Mathlib's native
permutation matrix. -/
theorem symmetricNaturalMatrixRepresentation_eq_transpose
    (n : ℕ) (σ : Equiv.Perm (Fin n)) :
    symmetricNaturalMatrixRepresentation n σ = (σ.permMatrix ℚ).transpose := by
  change (σ⁻¹).permMatrix ℚ = (σ.permMatrix ℚ).transpose
  exact (Matrix.transpose_permMatrix σ).symm

/-- Entrywise source convention: the matrix sends basis vector `j` to
`σ j`. -/
@[simp] theorem symmetricNaturalMatrixRepresentation_apply
    (n : ℕ) (σ : Equiv.Perm (Fin n)) (i j : Fin n) :
    symmetricNaturalMatrixRepresentation n σ i j = if σ j = i then 1 else 0 := by
  rw [symmetricNaturalMatrixRepresentation_eq_transpose]
  simp [Equiv.Perm.permMatrix, Equiv.toPEquiv_apply]

/-- Multiplication agrees with Python's `first ∘ second` convention: applying
`second`, then `first`, is the ordinary product `first * second`. -/
@[simp] theorem symmetricNaturalMatrixRepresentation_mul
    (n : ℕ) (σ τ : Equiv.Perm (Fin n)) :
    symmetricNaturalMatrixRepresentation n (σ * τ) =
      symmetricNaturalMatrixRepresentation n σ *
        symmetricNaturalMatrixRepresentation n τ := by
  exact (symmetricNaturalMatrixRepresentation n).map_mul σ τ

/-- The trace counts fixed basis indices, independently of the transpose
convention. -/
theorem symmetricNaturalMatrixRepresentation_trace
    (n : ℕ) (σ : Equiv.Perm (Fin n)) :
    Matrix.trace (symmetricNaturalMatrixRepresentation n σ) =
      (Function.fixedPoints σ).ncard := by
  rw [symmetricNaturalMatrixRepresentation_eq_transpose, Matrix.trace_transpose]
  exact Matrix.trace_permutation (R := ℚ) σ

/-- Concrete S₃ fixture: a transposition fixes exactly one of three indices,
so its natural permutation matrix has trace one. -/
theorem symmetricNaturalMatrixRepresentation_swap_trace :
    Matrix.trace
      (symmetricNaturalMatrixRepresentation 3 (Equiv.swap (0 : Fin 3) 1)) = 1 := by
  rw [symmetricNaturalMatrixRepresentation_trace]
  have hfixed :
      Function.fixedPoints (Equiv.swap (0 : Fin 3) 1) = ({(2 : Fin 3)} : Set (Fin 3)) := by
    ext x
    fin_cases x <;> simp [Function.fixedPoints, Function.IsFixedPt,
      Equiv.swap_apply_def]
  simp [hfixed]

end SelfReference.AgentRepresentation
