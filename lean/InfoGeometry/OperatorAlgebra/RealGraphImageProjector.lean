/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/

import Mathlib.Analysis.Matrix.Order
import Mathlib.Data.Matrix.ColumnRowPartitioned
import Mathlib.LinearAlgebra.UnitaryGroup

/-!
# Normalizing a real matrix graph

For a real rectangular matrix `R`, the graph matrix is `G = [I; R]` and its
Gram matrix is `M = I + Rᵀ R`. The latter is proved positive definite. Native
continuous functional calculus then constructs `S = sqrt (M⁻¹)`; invertibility
of the positive square root certifies `S M S = I`. Thus `W = G S` has
orthonormal columns and `W Wᵀ` is the orthogonal projection onto its image.

The graph embedding is rectangular. Even the zero graph has `W Wᵀ ≠ I`
when the complementary coordinate space is nonempty. Applying the same
normalization to `Rᵀ` constructs a complementary column and a full square
member of the native real orthogonal group, with transpose as its certified
inverse. The final theorem transports a supplied lower bound through the
graph isometry. No Hamiltonian decoupling or otherwise unspecified lower
bound is derived.
-/

noncomputable section

namespace InfoGeometry.OperatorAlgebra.RealGraphImageProjector

open Matrix
open scoped MatrixOrder

variable {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]

/-- The positive Gram matrix of the graph of `R`. -/
def graphMetric (R : Matrix m n ℝ) : Matrix n n ℝ :=
  1 + Rᵀ * R

/-- The unnormalized graph embedding, with its source coordinates on top. -/
def graphMatrix (R : Matrix m n ℝ) : Matrix (n ⊕ m) n ℝ :=
  Matrix.fromRows 1 R

/-- The inverse positive square root, constructed by native functional calculus. -/
def graphNormalizer (R : Matrix m n ℝ) : Matrix n n ℝ :=
  CFC.sqrt (graphMetric R)⁻¹

/-- The normalized graph embedding. -/
def normalizedGraph (R : Matrix m n ℝ) : Matrix (n ⊕ m) n ℝ :=
  graphMatrix R * graphNormalizer R

/-- Projection onto the image of the normalized graph. -/
def imageProjector (R : Matrix m n ℝ) : Matrix (n ⊕ m) (n ⊕ m) ℝ :=
  normalizedGraph R * (normalizedGraph R)ᵀ

/-- Positivity is derived from the identity plus a Gram matrix. -/
theorem graphMetric_posDef (R : Matrix m n ℝ) : (graphMetric R).PosDef := by
  unfold graphMetric
  apply (Matrix.PosDef.one : (1 : Matrix n n ℝ).PosDef).add_posSemidef
  simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
    Matrix.posSemidef_conjTranspose_mul_self R

/-- The displayed metric is the actual graph Gram matrix. -/
theorem graphMatrix_transpose_mul_self (R : Matrix m n ℝ) :
    (graphMatrix R)ᵀ * graphMatrix R = graphMetric R := by
  simp only [graphMatrix, graphMetric, Matrix.transpose_fromRows,
    Matrix.transpose_one, Matrix.fromCols_mul_fromRows, Matrix.one_mul]

theorem graphNormalizer_isSymm (R : Matrix m n ℝ) :
    (graphNormalizer R).IsSymm := by
  exact (Matrix.isHermitian_iff_isSymm).mp
    (CFC.sqrt_nonneg (graphMetric R)⁻¹).posSemidef.isHermitian

/-- The normalizer agrees with the actual nonsingular inverse of the positive root. -/
theorem graphNormalizer_eq_inverse_sqrt (R : Matrix m n ℝ) :
    graphNormalizer R = (CFC.sqrt (graphMetric R))⁻¹ :=
  (graphMetric_posDef R).posSemidef.inv_sqrt.symm

/-- The normalization identity follows from certified inverses, not a supplied field. -/
theorem graphNormalizer_conjugate_metric (R : Matrix m n ℝ) :
    graphNormalizer R * graphMetric R * graphNormalizer R = 1 := by
  have hM := graphMetric_posDef R
  have hS : IsUnit (CFC.sqrt (graphMetric R)) :=
    (CFC.isUnit_sqrt_iff (graphMetric R) hM.posSemidef.nonneg).mpr hM.isUnit
  have hSdet : IsUnit (CFC.sqrt (graphMetric R)).det :=
    (Matrix.isUnit_iff_isUnit_det _).mp hS
  have hsq : CFC.sqrt (graphMetric R) * CFC.sqrt (graphMetric R) = graphMetric R :=
    CFC.sqrt_mul_sqrt_self (graphMetric R) hM.posSemidef.nonneg
  simp only [graphNormalizer_eq_inverse_sqrt]
  calc
    (CFC.sqrt (graphMetric R))⁻¹ * graphMetric R * (CFC.sqrt (graphMetric R))⁻¹ =
        (CFC.sqrt (graphMetric R))⁻¹ *
          (CFC.sqrt (graphMetric R) * CFC.sqrt (graphMetric R)) *
            (CFC.sqrt (graphMetric R))⁻¹ := by rw [hsq]
    _ = ((CFC.sqrt (graphMetric R))⁻¹ * CFC.sqrt (graphMetric R)) *
        (CFC.sqrt (graphMetric R) * (CFC.sqrt (graphMetric R))⁻¹) := by
          simp only [Matrix.mul_assoc]
    _ = 1 := by
      rw [Matrix.nonsing_inv_mul _ hSdet, Matrix.mul_nonsing_inv _ hSdet, one_mul]

/-- The bottom coordinates remain `R` times the top coordinates. -/
theorem normalizedGraph_eq_fromRows (R : Matrix m n ℝ) :
    normalizedGraph R = Matrix.fromRows (graphNormalizer R) (R * graphNormalizer R) := by
  simp only [normalizedGraph, graphMatrix, Matrix.fromRows_mul, Matrix.one_mul]

/-- The constructed embedding has orthonormal columns. -/
theorem normalizedGraph_transpose_mul_self (R : Matrix m n ℝ) :
    (normalizedGraph R)ᵀ * normalizedGraph R = 1 := by
  rw [normalizedGraph, Matrix.transpose_mul, (graphNormalizer_isSymm R).eq]
  calc
    graphNormalizer R * (graphMatrix R)ᵀ * (graphMatrix R * graphNormalizer R) =
        graphNormalizer R * ((graphMatrix R)ᵀ * graphMatrix R) * graphNormalizer R := by
          simp only [Matrix.mul_assoc]
    _ = 1 := by rw [graphMatrix_transpose_mul_self, graphNormalizer_conjugate_metric]

/-- The image operator is symmetric. -/
theorem imageProjector_isSymm (R : Matrix m n ℝ) : (imageProjector R).IsSymm := by
  change (normalizedGraph R * (normalizedGraph R)ᵀ)ᵀ =
    normalizedGraph R * (normalizedGraph R)ᵀ
  simp only [Matrix.transpose_mul, Matrix.transpose_transpose]

/-- The image operator is idempotent because the columns are orthonormal. -/
theorem imageProjector_mul_self (R : Matrix m n ℝ) :
    imageProjector R * imageProjector R = imageProjector R := by
  unfold imageProjector
  calc
    (normalizedGraph R * (normalizedGraph R)ᵀ) *
        (normalizedGraph R * (normalizedGraph R)ᵀ) =
      normalizedGraph R * ((normalizedGraph R)ᵀ * normalizedGraph R) *
        (normalizedGraph R)ᵀ := by simp only [Matrix.mul_assoc]
    _ = normalizedGraph R * (normalizedGraph R)ᵀ := by
      rw [normalizedGraph_transpose_mul_self, Matrix.mul_one]

theorem imageProjector_posSemidef (R : Matrix m n ℝ) :
    (imageProjector R).PosSemidef := by
  simpa only [imageProjector, Matrix.conjTranspose_eq_transpose_of_trivial] using
    Matrix.posSemidef_self_mul_conjTranspose (normalizedGraph R)

omit [Fintype n] in
@[simp] theorem graphMetric_zero : graphMetric (0 : Matrix m n ℝ) = 1 := by
  simp [graphMetric]

@[simp] theorem graphNormalizer_zero : graphNormalizer (0 : Matrix m n ℝ) = 1 := by
  simp [graphNormalizer]

@[simp] theorem normalizedGraph_zero :
    normalizedGraph (0 : Matrix m n ℝ) = Matrix.fromRows 1 (0 : Matrix m n ℝ) := by
  simp [normalizedGraph, graphMatrix]

/-- At the zero graph, the image projector retains only the source coordinates. -/
theorem imageProjector_zero :
    imageProjector (0 : Matrix m n ℝ) =
      Matrix.fromBlocks (1 : Matrix n n ℝ) (0 : Matrix n m ℝ)
        (0 : Matrix m n ℝ) (0 : Matrix m m ℝ) := by
  simp only [imageProjector, normalizedGraph_zero, Matrix.transpose_fromRows,
    Matrix.transpose_one, Matrix.transpose_zero, Matrix.fromRows_mul_fromCols,
    Matrix.one_mul, Matrix.mul_zero, Matrix.zero_mul]

variable [DecidableEq m]

/-- An isometric graph embedding need not be a unitary onto the entire ambient space. -/
theorem imageProjector_zero_ne_one [Nonempty m] :
    imageProjector (0 : Matrix m n ℝ) ≠ 1 := by
  obtain ⟨i⟩ := ‹Nonempty m›
  intro h
  have hii := congrArg
    (fun A : Matrix (n ⊕ m) (n ⊕ m) ℝ => A (Sum.inr i) (Sum.inr i)) h
  simp [imageProjector_zero] at hii

/-- The complementary normalized graph column, in the same ambient coordinate order. -/
def complementaryGraph (R : Matrix m n ℝ) : Matrix (n ⊕ m) m ℝ :=
  Matrix.fromRows (-(Rᵀ * graphNormalizer Rᵀ)) (graphNormalizer Rᵀ)

/-- The full completion, with both positive normalizers actually constructed. -/
def orthogonalCompletion (R : Matrix m n ℝ) : Matrix (n ⊕ m) (n ⊕ m) ℝ :=
  Matrix.fromBlocks (graphNormalizer R) (-(Rᵀ * graphNormalizer Rᵀ))
    (R * graphNormalizer R) (graphNormalizer Rᵀ)

/-- The first block column is the previously constructed graph embedding. -/
theorem orthogonalCompletion_eq_fromCols (R : Matrix m n ℝ) :
    orthogonalCompletion R =
      Matrix.fromCols (normalizedGraph R) (complementaryGraph R) := by
  simp only [orthogonalCompletion, complementaryGraph, normalizedGraph_eq_fromRows,
    Matrix.fromCols_fromRows_eq_fromBlocks]

/-- The two column families are mutually orthogonal in one order. -/
theorem normalizedGraph_transpose_mul_complementaryGraph (R : Matrix m n ℝ) :
    (normalizedGraph R)ᵀ * complementaryGraph R = 0 := by
  simp only [normalizedGraph_eq_fromRows, complementaryGraph, Matrix.transpose_fromRows,
    Matrix.transpose_mul, (graphNormalizer_isSymm R).eq, Matrix.fromCols_mul_fromRows,
    Matrix.mul_neg, Matrix.mul_assoc, neg_add_cancel]

/-- Transposition gives the reverse cross-Gram identity. -/
theorem complementaryGraph_transpose_mul_normalizedGraph (R : Matrix m n ℝ) :
    (complementaryGraph R)ᵀ * normalizedGraph R = 0 := by
  have h := congrArg Matrix.transpose
    (normalizedGraph_transpose_mul_complementaryGraph R)
  simpa only [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.transpose_zero] using h

omit [DecidableEq n] in
/-- The complementary column is normalized by the independently constructed second metric. -/
theorem complementaryGraph_transpose_mul_self (R : Matrix m n ℝ) :
    (complementaryGraph R)ᵀ * complementaryGraph R = 1 := by
  calc
    (complementaryGraph R)ᵀ * complementaryGraph R =
        (graphNormalizer Rᵀ * R) * (Rᵀ * graphNormalizer Rᵀ) +
          graphNormalizer Rᵀ * graphNormalizer Rᵀ := by
      simp only [complementaryGraph, Matrix.transpose_fromRows, Matrix.transpose_neg,
        Matrix.transpose_mul, Matrix.transpose_transpose, (graphNormalizer_isSymm Rᵀ).eq,
        Matrix.fromCols_mul_fromRows, Matrix.neg_mul, Matrix.mul_neg, neg_neg]
    _ = graphNormalizer Rᵀ * (1 + R * Rᵀ) * graphNormalizer Rᵀ := by
      simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_one, Matrix.mul_assoc, add_comm]
    _ = 1 := by
      simpa only [graphMetric, Matrix.transpose_transpose] using
        graphNormalizer_conjugate_metric Rᵀ

/-- The full completion has orthonormal columns. -/
theorem orthogonalCompletion_transpose_mul_self (R : Matrix m n ℝ) :
    (orthogonalCompletion R)ᵀ * orthogonalCompletion R = 1 := by
  simp only [orthogonalCompletion_eq_fromCols, Matrix.transpose_fromCols,
    Matrix.fromRows_mul_fromCols, normalizedGraph_transpose_mul_self,
    normalizedGraph_transpose_mul_complementaryGraph,
    complementaryGraph_transpose_mul_normalizedGraph,
    complementaryGraph_transpose_mul_self, Matrix.fromBlocks_one]

/-- For these finite square real matrices, the transpose is also a right inverse. -/
theorem orthogonalCompletion_mul_transpose (R : Matrix m n ℝ) :
    orthogonalCompletion R * (orthogonalCompletion R)ᵀ = 1 :=
  mul_eq_one_comm.mp (orthogonalCompletion_transpose_mul_self R)

/-- The full completion is a genuine unit with its transpose as the certified inverse. -/
def orthogonalCompletionUnit (R : Matrix m n ℝ) :
    (Matrix (n ⊕ m) (n ⊕ m) ℝ)ˣ where
  val := orthogonalCompletion R
  inv := (orthogonalCompletion R)ᵀ
  val_inv := orthogonalCompletion_mul_transpose R
  inv_val := orthogonalCompletion_transpose_mul_self R

theorem orthogonalCompletion_isUnit (R : Matrix m n ℝ) :
    IsUnit (orthogonalCompletion R) :=
  ⟨orthogonalCompletionUnit R, rfl⟩

/-- Native orthogonal-group membership records the full, square isometry. -/
theorem orthogonalCompletion_mem_orthogonalGroup (R : Matrix m n ℝ) :
    orthogonalCompletion R ∈ Matrix.orthogonalGroup (n ⊕ m) ℝ :=
  (Matrix.mem_orthogonalGroup_iff' (n := n ⊕ m) (R := ℝ)).mpr
    (orthogonalCompletion_transpose_mul_self R)

/-- The constructed matrix packaged in Mathlib's orthogonal group. -/
def orthogonalCompletionGroupElement (R : Matrix m n ℝ) :
    Matrix.orthogonalGroup (n ⊕ m) ℝ :=
  ⟨orthogonalCompletion R, orthogonalCompletion_mem_orthogonalGroup R⟩

/-- At the zero graph, the full completion is the ambient identity. -/
@[simp] theorem orthogonalCompletion_zero :
    orthogonalCompletion (0 : Matrix m n ℝ) = 1 := by
  simp only [orthogonalCompletion, Matrix.transpose_zero, graphNormalizer_zero,
    Matrix.zero_mul, neg_zero, Matrix.fromBlocks_one]

/-- A supplied ambient scalar lower bound passes to the normalized graph compression. -/
theorem compressed_lower_bound (R : Matrix m n ℝ)
    (H : Matrix (n ⊕ m) (n ⊕ m) ℝ) (b : ℝ)
    (hH : (H - b • (1 : Matrix (n ⊕ m) (n ⊕ m) ℝ)).PosSemidef) :
    ((normalizedGraph R)ᵀ * H * normalizedGraph R -
      b • (1 : Matrix n n ℝ)).PosSemidef := by
  have hpos :
      ((normalizedGraph R)ᵀ * (H - b • (1 : Matrix (n ⊕ m) (n ⊕ m) ℝ)) *
        normalizedGraph R).PosSemidef := by
    simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
      hH.conjTranspose_mul_mul_same (normalizedGraph R)
  simpa only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one,
    normalizedGraph_transpose_mul_self] using hpos

end InfoGeometry.OperatorAlgebra.RealGraphImageProjector
