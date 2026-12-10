/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import Mathlib.Analysis.Real.Sqrt
import Mathlib.LinearAlgebra.Matrix.Trace

/-!
# Elementary Kraus maps for rectangular Sinkhorn scaling

For a kernel `K : I → J → ℝ`, the forward map sends column observables to
row observables. Its operators are the transposes of those in the square
`ClassicalToOperatorInformationBridge.markovKraus` convention. The adjoint
therefore acts in the direction of the Markov pushforward.

The scaled entries `u i * K i j * v j` follow the transport plan convention
of `SinkhornSupportScaling`. No stochasticity or strict positivity is needed.
-/

namespace InfoGeometry.Physics.AmariSinkhornAlternatingProjections.ElementaryKraus

noncomputable section
open scoped BigOperators Matrix

variable {I J : Type*} [DecidableEq I] [DecidableEq J]

/-- The elementary operator from the column space to the row space. -/
def krausOp (K : I → J → ℝ) (i : I) (j : J) : Matrix I J ℝ :=
  Matrix.single i j (Real.sqrt (K i j))

variable [Fintype I] [Fintype J]

/-- The rectangular Kraus sum on arbitrary real input matrices. -/
def forward (K : I → J → ℝ) (X : Matrix J J ℝ) : Matrix I I ℝ :=
  ∑ i, ∑ j, krausOp K i j * X * (krausOp K i j)ᵀ

/-- The Kraus sum for the transposed operators. -/
def adjoint (K : I → J → ℝ) (Y : Matrix I I ℝ) : Matrix J J ℝ :=
  ∑ j, ∑ i, (krausOp K i j)ᵀ * Y * krausOp K i j

theorem adjoint_eq_forward_transpose (K : I → J → ℝ) (Y : Matrix I I ℝ) :
    adjoint K Y = forward (fun j i => K i j) Y := by
  simp only [adjoint, forward, krausOp, Matrix.transpose_single]

/-- The trace pairing holds for arbitrary inputs, including nonsymmetric ones. -/
theorem trace_adjoint (K : I → J → ℝ) (X : Matrix J J ℝ) (Y : Matrix I I ℝ) :
    Matrix.trace (forward K X * Y) = Matrix.trace (X * adjoint K Y) := by
  unfold forward adjoint
  simp only [Matrix.sum_mul, Matrix.mul_sum, Matrix.trace_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl ?_
  intro j _
  refine Finset.sum_congr rfl ?_
  intro i _
  rw [Matrix.mul_assoc (krausOp K i j * X), Matrix.mul_assoc (krausOp K i j),
    Matrix.trace_mul_comm (krausOp K i j), Matrix.mul_assoc X]

/-- Every off-diagonal input entry disappears in the elementary Kraus sum. -/
theorem forward_eq_diagonal (K : I → J → ℝ) (hK : ∀ i j, 0 ≤ K i j)
    (X : Matrix J J ℝ) :
    forward K X = Matrix.diagonal (fun i => ∑ j, K i j * X j j) := by
  have term (i : I) (j : J) :
      krausOp K i j * X * (krausOp K i j)ᵀ = Matrix.single i i (K i j * X j j) := by
    unfold krausOp
    rw [Matrix.transpose_single, Matrix.single_mul_mul_single, mul_right_comm,
      Real.mul_self_sqrt (hK i j)]
  unfold forward
  rw [← Matrix.sum_single_eq_diagonal]
  refine Finset.sum_congr rfl ?_
  intro i _
  simp only [term]
  exact (map_sum (Matrix.singleAddMonoidHom i i) (fun j => K i j * X j j) Finset.univ).symm

theorem adjoint_eq_diagonal (K : I → J → ℝ) (hK : ∀ i j, 0 ≤ K i j)
    (Y : Matrix I I ℝ) :
    adjoint K Y = Matrix.diagonal (fun j => ∑ i, K i j * Y i i) := by
  rw [adjoint_eq_forward_transpose]
  exact forward_eq_diagonal (fun j i => K i j) (fun j i => hK i j) Y

theorem forward_diagonal (K : I → J → ℝ) (hK : ∀ i j, 0 ≤ K i j) (v : J → ℝ) :
    forward K (Matrix.diagonal v) = Matrix.diagonal (fun i => ∑ j, K i j * v j) := by
  rw [forward_eq_diagonal K hK]
  simp only [Matrix.diagonal_apply_eq]

theorem adjoint_diagonal (K : I → J → ℝ) (hK : ∀ i j, 0 ≤ K i j) (u : I → ℝ) :
    adjoint K (Matrix.diagonal u) = Matrix.diagonal (fun j => ∑ i, K i j * u i) := by
  rw [adjoint_eq_diagonal K hK]
  simp only [Matrix.diagonal_apply_eq]

/-- Nonnegative row and column scalings act by their square roots on the operators. -/
theorem krausOp_scaled (K : I → J → ℝ) (u : I → ℝ) (v : J → ℝ)
    (hu : ∀ i, 0 ≤ u i) (hv : ∀ j, 0 ≤ v j) (i : I) (j : J) :
    krausOp (fun a b => u a * K a b * v b) i j =
      Matrix.diagonal (fun a => Real.sqrt (u a)) * krausOp K i j *
        Matrix.diagonal (fun b => Real.sqrt (v b)) := by
  apply Matrix.ext
  intro a b
  rw [Matrix.mul_diagonal, Matrix.diagonal_mul]
  simp only [krausOp, Matrix.single_apply]
  by_cases h : i = a ∧ j = b
  · rw [if_pos h, if_pos h, ← h.1, ← h.2, Real.sqrt_mul' _ (hv j), Real.sqrt_mul (hu i)]
  · rw [if_neg h, if_neg h, mul_zero, zero_mul]

/-- The forward action gives the row sums of the scaled plan. -/
theorem row_marginal (K : I → J → ℝ) (hK : ∀ i j, 0 ≤ K i j)
    (u : I → ℝ) (v : J → ℝ) :
    Matrix.diagonal u * forward K (Matrix.diagonal v) =
      Matrix.diagonal (fun i => ∑ j, u i * K i j * v j) := by
  rw [forward_diagonal K hK, Matrix.diagonal_mul_diagonal, Matrix.diagonal_eq_diagonal_iff]
  intro i
  simp only [Finset.mul_sum, mul_assoc]

/-- The adjoint action gives the column sums of the same scaled plan. -/
theorem col_marginal (K : I → J → ℝ) (hK : ∀ i j, 0 ≤ K i j)
    (u : I → ℝ) (v : J → ℝ) :
    adjoint K (Matrix.diagonal u) * Matrix.diagonal v =
      Matrix.diagonal (fun j => ∑ i, u i * K i j * v j) := by
  rw [adjoint_diagonal K hK, Matrix.diagonal_mul_diagonal, Matrix.diagonal_eq_diagonal_iff]
  intro j
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl ?_
  intro i _
  rw [mul_comm (K i j) (u i)]

/-- The two diagonal operator equations are equivalent to the prescribed marginals. -/
theorem scaling_iff (K : I → J → ℝ) (hK : ∀ i j, 0 ≤ K i j)
    (u r : I → ℝ) (v c : J → ℝ) :
    (Matrix.diagonal u * forward K (Matrix.diagonal v) = Matrix.diagonal r ∧
      adjoint K (Matrix.diagonal u) * Matrix.diagonal v = Matrix.diagonal c) ↔
    (∀ i, ∑ j, u i * K i j * v j = r i) ∧ (∀ j, ∑ i, u i * K i j * v j = c j) := by
  rw [row_marginal K hK, col_marginal K hK, Matrix.diagonal_eq_diagonal_iff,
    Matrix.diagonal_eq_diagonal_iff]

end

end InfoGeometry.Physics.AmariSinkhornAlternatingProjections.ElementaryKraus
