/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Matrix.Basic
public import Mathlib.LinearAlgebra.Matrix.Notation
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Recursive-NMU Underapproximation & Graph-Regularized NMF (GNMF) Laplacian Bridge

Formalizes the algebraic and matrix-analytic invariants for:

1. **Recursive Nonnegative Matrix Underapproximation (Recursive-NMU):**
   - Entrywise nonnegativity `entrywiseNonneg` and underapproximation invariant
     `isUnderapprox M U := entrywiseNonneg U ∧ entrywiseNonneg (M - U)`.
   - Nonnegativity of rank-1 outer peel `u ⊗ v`, pointwise `0 ≤ U i j ≤ M i j` bounds,
     recursive additive closure (`isUnderapprox M S → isUnderapprox (M - S) U → isUnderapprox M (S + U)`),
     monotone Frobenius residual decay `frobNormSq (R - U) ≤ frobNormSq R`, and exact `L₁`
     mass conservation.
2. **Graph-Regularized Nonnegative Matrix Factorization (GNMF):**
   - Degree matrix `graphDegree S` and combinatorial graph Laplacian `graphLaplacian S := D - S`.
   - Zero row sums `∑ j, L i j = 0` and symmetry `(L)ᵀ = L` for symmetric affinity `Sᵀ = S`.
   - Exact Dirichlet quadratic identity
     `∑ i, ∑ j, x i * L i j * x j = (1 / 2) * ∑ i, ∑ j, S i j * (x i - x j) ^ 2`
     and positive semidefiniteness for `entrywiseNonneg S`.
   - Exact trace identity `Matrix.trace (H * L * Hᵀ) = (1 / 2) * ∑ k, ∑ i, ∑ j, S i j * (H k i - H k j)^2`,
     nonnegativity of `(λ / 2) * Tr(H L Hᵀ)`, and multiplicative-update nonnegativity preservation.
-/

set_option autoImplicit false

noncomputable section

namespace InfoGeometry.OperatorAlgebra.RecursiveNMUAndGNMF

open Matrix

/-! ## Section 1: Recursive-NMU Underapproximation -/

section RecursiveNMU

/-- Entrywise nonnegativity predicate `∀ i j, 0 ≤ M i j`. -/
def entrywiseNonneg {m n : Type*} (M : Matrix m n ℝ) : Prop :=
  ∀ i j, 0 ≤ M i j

/-- Nonnegative underapproximation invariant `0 ≤ U ≤ M` entrywise. -/
def isUnderapprox {m n : Type*} (M U : Matrix m n ℝ) : Prop :=
  entrywiseNonneg U ∧ entrywiseNonneg (M - U)

/-- Squared Frobenius norm `∑ i, ∑ j, (M i j)^2`. -/
def frobNormSq {m n : Type*} [Fintype m] [Fintype n] (M : Matrix m n ℝ) : ℝ :=
  ∑ i : m, ∑ j : n, (M i j) ^ 2

/-- Rank-1 outer product `u vᵀ` (`Matrix.of fun i j => u i * v j`). -/
def rankOneOuter {m n : Type*} (u : m → ℝ) (v : n → ℝ) : Matrix m n ℝ :=
  Matrix.of fun i j => u i * v j

/-- A rank-1 outer product of nonnegative factors is entrywise nonnegative. -/
theorem rankOneOuter_nonneg {m n : Type*} {u : m → ℝ} {v : n → ℝ}
    (hu : ∀ i, 0 ≤ u i) (hv : ∀ j, 0 ≤ v j) :
    entrywiseNonneg (rankOneOuter u v) :=
  fun i j => mul_nonneg (hu i) (hv j)

/-- Entrywise bounds `0 ≤ U i j` and `U i j ≤ M i j` for any underapproximation `U` of `M`. -/
theorem underapprox_bounds {m n : Type*} {M U : Matrix m n ℝ}
    (h : isUnderapprox M U) (i : m) (j : n) :
    0 ≤ U i j ∧ U i j ≤ M i j := by
  refine ⟨h.1 i j, ?_⟩
  have hdiff : 0 ≤ M i j - U i j := h.2 i j
  linarith

/-- Recursive-NMU induction step: if `S` underapproximates `M` and `U` underapproximates `M - S`,
then `S + U` underapproximates `M`. -/
theorem recursive_nmu_step {m n : Type*} {M S U : Matrix m n ℝ}
    (hS : isUnderapprox M S) (hU : isUnderapprox (M - S) U) :
    isUnderapprox M (S + U) := by
  refine ⟨fun i j => add_nonneg (hS.1 i j) (hU.1 i j), fun i j => ?_⟩
  have hdiff : (M - (S + U)) i j = ((M - S) - U) i j := by
    simp [Matrix.sub_apply, Matrix.add_apply]
    ring
  rw [hdiff]
  exact hU.2 i j

/-- Algebraic residual update `M - (S + U) = (M - S) - U`. -/
theorem recursive_nmu_residual_eq {m n : Type*} (M S U : Matrix m n ℝ) :
    M - (S + U) = (M - S) - U := by
  ext i j
  simp [Matrix.sub_apply, Matrix.add_apply]
  ring

/-- Monotone squared-Frobenius descent under underapproximation peeling:
`isUnderapprox R U → frobNormSq (R - U) ≤ frobNormSq R`. -/
theorem recursive_nmu_frob_monotone {m n : Type*} [Fintype m] [Fintype n]
    {R U : Matrix m n ℝ} (h : isUnderapprox R U) :
    frobNormSq (R - U) ≤ frobNormSq R := by
  dsimp only [frobNormSq]
  refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
  obtain ⟨hU0, hUR⟩ := underapprox_bounds h i j
  simp only [Matrix.sub_apply]
  nlinarith

/-- Exact `L₁` mass conservation across each underapproximation peeling step. -/
theorem recursive_nmu_l1_conservation {m n : Type*} [Fintype m] [Fintype n]
    (R U : Matrix m n ℝ) :
    (∑ i : m, ∑ j : n, (R - U) i j) + (∑ i : m, ∑ j : n, U i j) =
      ∑ i : m, ∑ j : n, R i j := by
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp [Matrix.sub_apply]

end RecursiveNMU

/-! ## Section 2: GNMF Graph Laplacian & Dirichlet Energy -/

section GNMFLaplacian

/-- Row-sum degree matrix `D = diag (i ↦ ∑ j, S i j)` of an affinity matrix `S`. -/
def graphDegree {n : Type*} [Fintype n] [DecidableEq n] (S : Matrix n n ℝ) : Matrix n n ℝ :=
  Matrix.diagonal fun i => ∑ j : n, S i j

/-- Combinatorial graph Laplacian `L = D - S`. -/
def graphLaplacian {n : Type*} [Fintype n] [DecidableEq n] (S : Matrix n n ℝ) : Matrix n n ℝ :=
  graphDegree S - S

/-- Every row of `graphLaplacian S` sums to zero (`L * 1 = 0`). -/
theorem graphLaplacian_row_sum_zero {n : Type*} [Fintype n] [DecidableEq n]
    (S : Matrix n n ℝ) (i : n) :
    ∑ j : n, graphLaplacian S i j = 0 := by
  dsimp only [graphLaplacian, graphDegree]
  simp only [Matrix.sub_apply, Matrix.diagonal_apply, Finset.sum_sub_distrib]
  rw [Finset.sum_ite_eq Finset.univ i fun _ => ∑ k : n, S i k]
  simp

/-- Symmetry of the graph Laplacian `Lᵀ = L` when `Sᵀ = S`. -/
theorem graphLaplacian_symm {n : Type*} [Fintype n] [DecidableEq n]
    (S : Matrix n n ℝ) (hS : Sᵀ = S) :
    (graphLaplacian S)ᵀ = graphLaplacian S := by
  dsimp only [graphLaplacian, graphDegree]
  rw [Matrix.transpose_sub, Matrix.diagonal_transpose, hS]

/-- Exact Dirichlet energy identity for the graph Laplacian quadratic form:
`∑ i, ∑ j, x i * L i j * x j = (1 / 2) * ∑ i, ∑ j, S i j * (x i - x j)^2`. -/
theorem graphLaplacian_quadForm_eq_dirichlet {n : Type*} [Fintype n] [DecidableEq n]
    (S : Matrix n n ℝ) (hS : Sᵀ = S) (x : n → ℝ) :
    ∑ i : n, ∑ j : n, x i * graphLaplacian S i j * x j =
      (1 / 2 : ℝ) * ∑ i : n, ∑ j : n, S i j * (x i - x j) ^ 2 := by
  have hS_symm : ∀ i j : n, S i j = S j i := fun i j => by
    have h := congrArg (fun M : Matrix n n ℝ => M j i) hS
    simpa [Matrix.transpose_apply] using h
  have hdiag :
      ∑ i : n, ∑ j : n, x i * graphDegree S i j * x j =
        ∑ i : n, ∑ j : n, S i j * x i ^ 2 := by
    refine Finset.sum_congr rfl fun i _ => ?_
    have hrow :
        ∑ j : n, x i * graphDegree S i j * x j =
          ∑ j : n, (if i = j then x i * (∑ k : n, S i k) * x j else 0) := by
      refine Finset.sum_congr rfl fun j _ => ?_
      by_cases hij : i = j
      · simp [graphDegree, hij]
      · simp [graphDegree, hij]
    rw [hrow, Finset.sum_ite_eq Finset.univ i fun j => x i * (∑ k : n, S i k) * x j]
    simp only [Finset.mem_univ, ↓reduceIte]
    rw [Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun k _ => by ring
  have hswap :
      ∑ i : n, ∑ j : n, S i j * x j ^ 2 = ∑ i : n, ∑ j : n, S i j * x i ^ 2 := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => ?_
    rw [hS_symm i j]
  have hcross :
      ∑ i : n, ∑ j : n, S i j * (x i * x j) = ∑ i : n, ∑ j : n, x i * S i j * x j :=
    Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  have hlhs :
      ∑ i : n, ∑ j : n, x i * graphLaplacian S i j * x j =
        (∑ i : n, ∑ j : n, S i j * x i ^ 2) - ∑ i : n, ∑ j : n, x i * S i j * x j := by
    have hsplit :
        ∑ i : n, ∑ j : n, x i * graphLaplacian S i j * x j =
          (∑ i : n, ∑ j : n, x i * graphDegree S i j * x j) -
            ∑ i : n, ∑ j : n, x i * S i j * x j := by
      simp only [graphLaplacian, Matrix.sub_apply, mul_sub, sub_mul, Finset.sum_sub_distrib]
    rw [hsplit, hdiag]
  have hrhs :
      ∑ i : n, ∑ j : n, S i j * (x i - x j) ^ 2 =
        2 * (∑ i : n, ∑ j : n, S i j * x i ^ 2) -
          2 * ∑ i : n, ∑ j : n, x i * S i j * x j := by
    have hexp :
        ∑ i : n, ∑ j : n, S i j * (x i - x j) ^ 2 =
          (∑ i : n, ∑ j : n, S i j * x i ^ 2) -
            2 * (∑ i : n, ∑ j : n, S i j * (x i * x j)) +
            ∑ i : n, ∑ j : n, S i j * x j ^ 2 := by
      have hpoint : ∀ i j : n,
          S i j * (x i - x j) ^ 2 =
            S i j * x i ^ 2 - 2 * (S i j * (x i * x j)) + S i j * x j ^ 2 := fun i j => by ring
      simp_rw [hpoint, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
    rw [hexp, hswap, hcross]
    ring
  rw [hlhs, hrhs]
  ring

/-- Positive semidefiniteness of `graphLaplacian S` for symmetric nonnegative affinities `S`. -/
theorem graphLaplacian_quadForm_nonneg {n : Type*} [Fintype n] [DecidableEq n]
    (S : Matrix n n ℝ) (hS : Sᵀ = S) (hnn : entrywiseNonneg S) (x : n → ℝ) :
    0 ≤ ∑ i : n, ∑ j : n, x i * graphLaplacian S i j * x j := by
  rw [graphLaplacian_quadForm_eq_dirichlet S hS x]
  refine mul_nonneg (by norm_num) ?_
  exact Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ =>
    mul_nonneg (hnn i j) (sq_nonneg _)

/-- Exact GNMF trace regularization identity:
`Matrix.trace (H * graphLaplacian S * Hᵀ) = (1 / 2) * ∑ k, ∑ i, ∑ j, S i j * (H k i - H k j)^2`. -/
theorem gnmf_trace_eq_dirichlet {r n : Type*} [Fintype r] [Fintype n] [DecidableEq n]
    (S : Matrix n n ℝ) (hS : Sᵀ = S) (H : Matrix r n ℝ) :
    Matrix.trace (H * graphLaplacian S * Hᵀ) =
      (1 / 2 : ℝ) * ∑ k : r, ∑ i : n, ∑ j : n, S i j * (H k i - H k j) ^ 2 := by
  have hrow : ∀ k : r,
      (H * graphLaplacian S * Hᵀ) k k =
        ∑ i : n, ∑ j : n, H k i * graphLaplacian S i j * H k j := by
    intro k
    calc
      (H * graphLaplacian S * Hᵀ) k k
          = ∑ j : n, (H * graphLaplacian S) k j * Hᵀ j k := by simp [Matrix.mul_apply]
      _ = ∑ j : n, (∑ i : n, H k i * graphLaplacian S i j) * H k j := by
            refine Finset.sum_congr rfl fun j _ => ?_
            simp [Matrix.mul_apply, Matrix.transpose_apply]
      _ = ∑ j : n, ∑ i : n, H k i * graphLaplacian S i j * H k j := by
            refine Finset.sum_congr rfl fun j _ => ?_
            rw [Finset.sum_mul]
      _ = ∑ i : n, ∑ j : n, H k i * graphLaplacian S i j * H k j := Finset.sum_comm
  calc
    Matrix.trace (H * graphLaplacian S * Hᵀ)
        = ∑ k : r, (H * graphLaplacian S * Hᵀ) k k := rfl
    _ = ∑ k : r, ∑ i : n, ∑ j : n, H k i * graphLaplacian S i j * H k j :=
          Finset.sum_congr rfl fun k _ => hrow k
    _ = ∑ k : r, (1 / 2 : ℝ) * ∑ i : n, ∑ j : n, S i j * (H k i - H k j) ^ 2 :=
          Finset.sum_congr rfl fun k _ =>
            graphLaplacian_quadForm_eq_dirichlet S hS (fun i => H k i)
    _ = (1 / 2 : ℝ) * ∑ k : r, ∑ i : n, ∑ j : n, S i j * (H k i - H k j) ^ 2 := by
          rw [← Finset.mul_sum]

/-- Nonnegativity of the GNMF regularization term `(λ / 2) * Tr(H L Hᵀ)` for `0 ≤ λ` and
symmetric nonnegative affinity `S`. -/
theorem gnmf_reg_nonneg {r n : Type*} [Fintype r] [Fintype n] [DecidableEq n]
    (S : Matrix n n ℝ) (hS : Sᵀ = S) (hnn : entrywiseNonneg S)
    (H : Matrix r n ℝ) {lam : ℝ} (hlam : 0 ≤ lam) :
    0 ≤ (lam / 2) * Matrix.trace (H * graphLaplacian S * Hᵀ) := by
  rw [gnmf_trace_eq_dirichlet S hS H]
  refine mul_nonneg (div_nonneg hlam (by norm_num)) ?_
  refine mul_nonneg (by norm_num) ?_
  exact Finset.sum_nonneg fun k _ => Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ =>
    mul_nonneg (hnn i j) (sq_nonneg _)

/-- Multiplicative update step preserves nonnegativity whenever numerator and denominator are
nonnegative (total ℝ division at zero denominator returns `0 ≥ 0`). -/
theorem gnmf_mu_step_nonneg {h num den : ℝ} (hh : 0 ≤ h) (hnum : 0 ≤ num) (hden : 0 ≤ den) :
    0 ≤ h * (num / den) :=
  mul_nonneg hh (div_nonneg hnum hden)

end GNMFLaplacian

/-! ## Section 3: Non-Vacuity Witnesses -/

section NonVacuity

private def m2 : Matrix (Fin 2) (Fin 2) ℝ := !![4, 2; 1, 3]
private def s2 : Matrix (Fin 2) (Fin 2) ℝ := !![2, 1; 0, 1]
private def u2 : Matrix (Fin 2) (Fin 2) ℝ := !![1, 1; 1, 1]

example : isUnderapprox m2 (s2 + u2) := by
  refine recursive_nmu_step ⟨?_, ?_⟩ ⟨?_, ?_⟩ <;> intro i j <;>
    fin_cases i <;> fin_cases j <;> norm_num [m2, s2, u2, Matrix.sub_apply]

private def adj2 : Matrix (Fin 2) (Fin 2) ℝ := !![0, 3; 3, 0]

example :
    ∑ i : Fin 2, ∑ j : Fin 2,
      (fun k : Fin 2 => if k = 0 then (1 : ℝ) else 5) i *
        graphLaplacian adj2 i j *
        (fun k : Fin 2 => if k = 0 then (1 : ℝ) else 5) j = 48 := by
  have hS : adj2ᵀ = adj2 := by
    ext i j
    fin_cases i <;> fin_cases j <;> norm_num [adj2, Matrix.transpose_apply]
  rw [graphLaplacian_quadForm_eq_dirichlet adj2 hS]
  simp [Fin.sum_univ_two, adj2]
  norm_num

end NonVacuity

end InfoGeometry.OperatorAlgebra.RecursiveNMUAndGNMF
