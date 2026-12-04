/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import Mathlib.Analysis.Matrix.Order
import Mathlib.Data.Matrix.ColumnRowPartitioned
import Mathlib.LinearAlgebra.Matrix.Symmetric

/-!
# Normalized real matrix graphs and exact compression

For every real rectangular matrix `R`, the positive Gram matrix `I + RᵀR`
has an actual native continuous-functional-calculus square root. Its inverse
normalizes the column graph `[I; R]`. No whitening or isometry law is supplied
as a hypothesis. The complementary graph gives a full orthogonal completion.

Graph invariance is equivalent to the ordered column Riccati equation. A
symmetric ambient matrix gives a symmetric compression, and an explicitly
assumed quadratic lower bound on the graph transfers to the compression.
These are finite matrix theorems. They do not construct a continuum Dirac
positive-energy subspace or prove stability of an interacting no-pair model.
-/

noncomputable section

namespace InfoGeometry.OperatorAlgebra.RealGraphNormalization

open Matrix
open scoped MatrixOrder

variable {p q : Type*} [Fintype p] [Fintype q] [DecidableEq p] [DecidableEq q]

/-- The unnormalized column graph `x ↦ (x, R x)`. -/
def graphColumn (R : Matrix q p ℝ) : Matrix (p ⊕ q) p ℝ :=
  Matrix.fromRows 1 R

/-- The strictly positive Gram matrix of the column graph. -/
def graphGram (R : Matrix q p ℝ) : Matrix p p ℝ :=
  1 + Rᵀ * R

omit [DecidableEq q] in
theorem graphColumn_gram (R : Matrix q p ℝ) :
    (graphColumn R)ᵀ * graphColumn R = graphGram R := by
  simp [graphColumn, graphGram, Matrix.transpose_fromRows,
    Matrix.fromCols_mul_fromRows]

omit [DecidableEq q] in
theorem graphGram_posDef (R : Matrix q p ℝ) : (graphGram R).PosDef := by
  have hR : (Rᵀ * R).PosSemidef := by
    simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
      Matrix.posSemidef_conjTranspose_mul_self R
  exact Matrix.PosDef.one.add_posSemidef hR

/-- The actual positive matrix square root, constructed by native CFC. -/
def graphRoot (R : Matrix q p ℝ) : Matrix p p ℝ :=
  CFC.sqrt (graphGram R)

omit [DecidableEq q] in
theorem graphRoot_mul_self (R : Matrix q p ℝ) :
    graphRoot R * graphRoot R = graphGram R :=
  CFC.sqrt_mul_sqrt_self _ (graphGram_posDef R).posSemidef.nonneg

omit [DecidableEq q] in
theorem graphRoot_posDef (R : Matrix q p ℝ) : (graphRoot R).PosDef := by
  have hs : (graphRoot R).PosSemidef := (CFC.sqrt_nonneg (graphGram R)).posSemidef
  apply hs.posDef_iff_isUnit.mpr
  exact (CFC.isUnit_sqrt_iff (graphGram R)
    (graphGram_posDef R).posSemidef.nonneg).mpr (graphGram_posDef R).isUnit

omit [DecidableEq q] in
@[simp] theorem graphRoot_transpose (R : Matrix q p ℝ) :
    (graphRoot R)ᵀ = graphRoot R := by
  simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
    (graphRoot_posDef R).isHermitian.eq

/-- The inverse of the constructed positive square root. -/
def graphNormalizer (R : Matrix q p ℝ) : Matrix p p ℝ :=
  (graphRoot R)⁻¹

omit [DecidableEq q] in
theorem graphNormalizer_eq_sqrt_inverse (R : Matrix q p ℝ) :
    graphNormalizer R = CFC.sqrt (graphGram R)⁻¹ :=
  (graphGram_posDef R).posSemidef.inv_sqrt

omit [DecidableEq q] in
theorem graphNormalizer_posDef (R : Matrix q p ℝ) :
    (graphNormalizer R).PosDef :=
  (graphRoot_posDef R).inv

omit [DecidableEq q] in
@[simp] theorem graphNormalizer_transpose (R : Matrix q p ℝ) :
    (graphNormalizer R)ᵀ = graphNormalizer R := by
  simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
    (graphNormalizer_posDef R).isHermitian.eq

omit [DecidableEq q] in
@[simp] theorem graphRoot_mul_normalizer (R : Matrix q p ℝ) :
    graphRoot R * graphNormalizer R = 1 := by
  let := (graphRoot_posDef R).isUnit.invertible
  exact Matrix.mul_inv_of_invertible (graphRoot R)

omit [DecidableEq q] in
@[simp] theorem graphNormalizer_mul_root (R : Matrix q p ℝ) :
    graphNormalizer R * graphRoot R = 1 := by
  let := (graphRoot_posDef R).isUnit.invertible
  exact Matrix.inv_mul_of_invertible (graphRoot R)

omit [DecidableEq q] in
theorem graphNormalizer_gram_normalizer (R : Matrix q p ℝ) :
    graphNormalizer R * graphGram R * graphNormalizer R = 1 := by
  calc
    graphNormalizer R * graphGram R * graphNormalizer R =
        graphNormalizer R * (graphRoot R * graphRoot R) * graphNormalizer R := by
      rw [graphRoot_mul_self]
    _ = (graphNormalizer R * graphRoot R) *
        (graphRoot R * graphNormalizer R) := by simp only [Matrix.mul_assoc]
    _ = 1 := by rw [graphNormalizer_mul_root, graphRoot_mul_normalizer, Matrix.one_mul]

/-- The normalized graph embedding `[I; R] (I + RᵀR)^(-1/2)`. -/
def graphEmbedding (R : Matrix q p ℝ) : Matrix (p ⊕ q) p ℝ :=
  graphColumn R * graphNormalizer R

omit [DecidableEq q] in
/-- The normalized column graph is an isometry for the real dot product. -/
theorem graphEmbedding_gram (R : Matrix q p ℝ) :
    (graphEmbedding R)ᵀ * graphEmbedding R = 1 := by
  unfold graphEmbedding
  rw [Matrix.transpose_mul, graphNormalizer_transpose]
  calc
    graphNormalizer R * (graphColumn R)ᵀ *
        (graphColumn R * graphNormalizer R) =
        graphNormalizer R * ((graphColumn R)ᵀ * graphColumn R) * graphNormalizer R := by
      simp only [Matrix.mul_assoc]
    _ = 1 := by rw [graphColumn_gram, graphNormalizer_gram_normalizer]

/-- The actual graph in the ambient real vector space. -/
def columnGraph (R : Matrix q p ℝ) : Set ((p ⊕ q) → ℝ) :=
  {z | z ∘ Sum.inr = R *ᵥ (z ∘ Sum.inl)}

omit [Fintype q] [DecidableEq q] in
theorem graphColumn_mem (R : Matrix q p ℝ) (x : p → ℝ) :
    graphColumn R *ᵥ x ∈ columnGraph R := by
  simp [columnGraph, graphColumn, Matrix.fromRows_mulVec, Function.comp_def]

omit [Fintype q] [DecidableEq q] in
theorem mem_columnGraph_iff_exists (R : Matrix q p ℝ) (z : (p ⊕ q) → ℝ) :
    z ∈ columnGraph R ↔ ∃ x : p → ℝ, graphColumn R *ᵥ x = z := by
  constructor
  · intro hz
    refine ⟨z ∘ Sum.inl, ?_⟩
    apply funext
    intro i
    cases i with
    | inl i => simp [graphColumn, Matrix.fromRows_mulVec, Function.comp_def]
    | inr i =>
      have h := congrFun hz i
      simpa [graphColumn, Matrix.fromRows_mulVec, Function.comp_def] using h.symm
  · rintro ⟨x, rfl⟩
    exact graphColumn_mem R x

omit [DecidableEq q] in
/-- Normalization preserves the entire column graph, not just individual norms. -/
theorem mem_columnGraph_iff_embedding (R : Matrix q p ℝ) (z : (p ⊕ q) → ℝ) :
    z ∈ columnGraph R ↔ ∃ x : p → ℝ, graphEmbedding R *ᵥ x = z := by
  rw [mem_columnGraph_iff_exists]
  constructor
  · rintro ⟨x, rfl⟩
    refine ⟨graphRoot R *ᵥ x, ?_⟩
    calc
      graphEmbedding R *ᵥ (graphRoot R *ᵥ x) =
          graphColumn R *ᵥ (graphNormalizer R *ᵥ (graphRoot R *ᵥ x)) := by
        rw [graphEmbedding, ← Matrix.mulVec_mulVec]
      _ = graphColumn R *ᵥ x := by
        rw [Matrix.mulVec_mulVec x (graphNormalizer R) (graphRoot R),
          graphNormalizer_mul_root, Matrix.one_mulVec]
  · rintro ⟨x, rfl⟩
    refine ⟨graphNormalizer R *ᵥ x, ?_⟩
    exact Matrix.mulVec_mulVec x (graphColumn R) (graphNormalizer R)

omit [DecidableEq q] in
theorem graphEmbedding_mem (R : Matrix q p ℝ) (x : p → ℝ) :
    graphEmbedding R *ᵥ x ∈ columnGraph R :=
  (mem_columnGraph_iff_embedding R _).mpr ⟨x, rfl⟩

/-- The orthogonal projector onto the column graph. -/
def graphProjector (R : Matrix q p ℝ) : Matrix (p ⊕ q) (p ⊕ q) ℝ :=
  graphEmbedding R * (graphEmbedding R)ᵀ

omit [DecidableEq q] in
@[simp] theorem graphProjector_transpose (R : Matrix q p ℝ) :
    (graphProjector R)ᵀ = graphProjector R := by
  simp only [graphProjector, Matrix.transpose_mul, Matrix.transpose_transpose]

omit [DecidableEq q] in
theorem graphProjector_idempotent (R : Matrix q p ℝ) :
    graphProjector R * graphProjector R = graphProjector R := by
  calc
    graphProjector R * graphProjector R =
        graphEmbedding R * ((graphEmbedding R)ᵀ * graphEmbedding R) *
          (graphEmbedding R)ᵀ := by simp only [graphProjector, Matrix.mul_assoc]
    _ = graphProjector R := by rw [graphEmbedding_gram, Matrix.mul_one]; rfl

omit [DecidableEq q] in
theorem graphProjector_mul_embedding (R : Matrix q p ℝ) :
    graphProjector R * graphEmbedding R = graphEmbedding R := by
  rw [graphProjector, Matrix.mul_assoc, graphEmbedding_gram, Matrix.mul_one]

omit [DecidableEq q] in
theorem graphProjector_fixed_iff (R : Matrix q p ℝ) (z : (p ⊕ q) → ℝ) :
    graphProjector R *ᵥ z = z ↔ z ∈ columnGraph R := by
  rw [mem_columnGraph_iff_embedding]
  constructor
  · intro hz
    refine ⟨(graphEmbedding R)ᵀ *ᵥ z, ?_⟩
    rw [Matrix.mulVec_mulVec]
    exact hz
  · rintro ⟨x, rfl⟩
    rw [Matrix.mulVec_mulVec, graphProjector_mul_embedding]

/-- A column parametrization of the orthogonal complementary graph. -/
def complementColumn (R : Matrix q p ℝ) : Matrix (p ⊕ q) q ℝ :=
  Matrix.fromRows (-Rᵀ) 1

omit [DecidableEq p] in
theorem complementColumn_gram (R : Matrix q p ℝ) :
    (complementColumn R)ᵀ * complementColumn R = graphGram Rᵀ := by
  simp [complementColumn, graphGram, Matrix.transpose_fromRows,
    Matrix.fromCols_mul_fromRows, add_comm]

theorem graphColumn_transpose_mul_complement (R : Matrix q p ℝ) :
    (graphColumn R)ᵀ * complementColumn R = 0 := by
  simp [graphColumn, complementColumn, Matrix.transpose_fromRows,
    Matrix.fromCols_mul_fromRows]

/-- The complementary normalized graph `[-Rᵀ; I] (I + RRᵀ)^(-1/2)`. -/
def complementEmbedding (R : Matrix q p ℝ) : Matrix (p ⊕ q) q ℝ :=
  complementColumn R * graphNormalizer Rᵀ

omit [DecidableEq p] in
theorem complementEmbedding_gram (R : Matrix q p ℝ) :
    (complementEmbedding R)ᵀ * complementEmbedding R = 1 := by
  unfold complementEmbedding
  rw [Matrix.transpose_mul, graphNormalizer_transpose]
  calc
    graphNormalizer Rᵀ * (complementColumn R)ᵀ *
        (complementColumn R * graphNormalizer Rᵀ) =
        graphNormalizer Rᵀ * ((complementColumn R)ᵀ * complementColumn R) *
          graphNormalizer Rᵀ := by simp only [Matrix.mul_assoc]
    _ = 1 := by rw [complementColumn_gram, graphNormalizer_gram_normalizer]

theorem graphEmbedding_transpose_mul_complement (R : Matrix q p ℝ) :
    (graphEmbedding R)ᵀ * complementEmbedding R = 0 := by
  unfold graphEmbedding complementEmbedding
  rw [Matrix.transpose_mul, graphNormalizer_transpose]
  calc
    graphNormalizer R * (graphColumn R)ᵀ *
        (complementColumn R * graphNormalizer Rᵀ) =
        graphNormalizer R * ((graphColumn R)ᵀ * complementColumn R) *
          graphNormalizer Rᵀ := by simp only [Matrix.mul_assoc]
    _ = 0 := by rw [graphColumn_transpose_mul_complement, Matrix.mul_zero, Matrix.zero_mul]

theorem complementEmbedding_transpose_mul_graph (R : Matrix q p ℝ) :
    (complementEmbedding R)ᵀ * graphEmbedding R = 0 := by
  have h := congrArg Matrix.transpose (graphEmbedding_transpose_mul_complement R)
  simpa only [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.transpose_zero] using h

/-- A full square orthogonal completion of the normalized graph embedding. -/
def orthogonalCompletion (R : Matrix q p ℝ) : Matrix (p ⊕ q) (p ⊕ q) ℝ :=
  Matrix.fromCols (graphEmbedding R) (complementEmbedding R)

theorem orthogonalCompletion_transpose_mul (R : Matrix q p ℝ) :
    (orthogonalCompletion R)ᵀ * orthogonalCompletion R = 1 := by
  rw [orthogonalCompletion, Matrix.transpose_fromCols, Matrix.fromRows_mul_fromCols,
    graphEmbedding_gram, graphEmbedding_transpose_mul_complement,
    complementEmbedding_transpose_mul_graph, complementEmbedding_gram,
    Matrix.fromBlocks_one]

theorem orthogonalCompletion_mul_transpose (R : Matrix q p ℝ) :
    orthogonalCompletion R * (orthogonalCompletion R)ᵀ = 1 :=
  mul_eq_one_comm.mp (orthogonalCompletion_transpose_mul R)

/-! ## Ordered column Riccati equation and actual graph invariance -/

omit [DecidableEq q] in
theorem block_mul_graphColumn (R : Matrix q p ℝ)
    (A : Matrix p p ℝ) (B : Matrix p q ℝ)
    (C : Matrix q p ℝ) (D : Matrix q q ℝ) :
    Matrix.fromBlocks A B C D * graphColumn R =
      Matrix.fromRows (A + B * R) (C + D * R) := by
  simp only [graphColumn, Matrix.fromBlocks_mul_fromRows, Matrix.mul_one]

omit [DecidableEq q] in
/-- The exact intertwining identity for a column graph is the ordered Riccati equation. -/
theorem graphColumn_intertwining_iff (R : Matrix q p ℝ)
    (A : Matrix p p ℝ) (B : Matrix p q ℝ)
    (C : Matrix q p ℝ) (D : Matrix q q ℝ) :
    Matrix.fromBlocks A B C D * graphColumn R = graphColumn R * (A + B * R) ↔
      C + D * R = R * (A + B * R) := by
  rw [block_mul_graphColumn]
  simp only [graphColumn, Matrix.fromRows_mul, Matrix.one_mul,
    Matrix.fromRows_ext_iff, true_and]

omit [DecidableEq q] in
/-- This is invariance of the actual graph as a set of ambient vectors. -/
theorem columnGraph_invariant_iff (R : Matrix q p ℝ)
    (A : Matrix p p ℝ) (B : Matrix p q ℝ)
    (C : Matrix q p ℝ) (D : Matrix q q ℝ) :
    Set.MapsTo (fun z => Matrix.fromBlocks A B C D *ᵥ z)
      (columnGraph R) (columnGraph R) ↔
        C + D * R = R * (A + B * R) := by
  constructor
  · intro h
    apply Matrix.ext_iff_mulVec.mpr
    intro x
    have hx := h (graphColumn_mem R x)
    change (Matrix.fromBlocks A B C D *ᵥ (graphColumn R *ᵥ x)) ∘ Sum.inr =
      R *ᵥ ((Matrix.fromBlocks A B C D *ᵥ (graphColumn R *ᵥ x)) ∘ Sum.inl) at hx
    simp only [Matrix.mulVec_mulVec, block_mul_graphColumn, Matrix.fromRows_mulVec] at hx
    simpa [Function.comp_def, Matrix.mulVec_mulVec] using hx
  · intro h z hz
    rcases (mem_columnGraph_iff_exists R z).mp hz with ⟨x, rfl⟩
    have hJ := (graphColumn_intertwining_iff R A B C D).mpr h
    change Matrix.fromBlocks A B C D *ᵥ (graphColumn R *ᵥ x) ∈ columnGraph R
    rw [Matrix.mulVec_mulVec, hJ, ← Matrix.mulVec_mulVec]
    exact graphColumn_mem R ((A + B * R) *ᵥ x)

/-! ## Symmetric compression and explicit lower-bound transfer -/

/-- Compression through the constructed isometric graph embedding. -/
def effectiveHamiltonian (R : Matrix q p ℝ)
    (H : Matrix (p ⊕ q) (p ⊕ q) ℝ) : Matrix p p ℝ :=
  (graphEmbedding R)ᵀ * H * graphEmbedding R

omit [DecidableEq q] in
theorem effectiveHamiltonian_transpose (R : Matrix q p ℝ)
    (H : Matrix (p ⊕ q) (p ⊕ q) ℝ) (hH : Hᵀ = H) :
    (effectiveHamiltonian R H)ᵀ = effectiveHamiltonian R H := by
  simp only [effectiveHamiltonian, Matrix.transpose_mul, Matrix.transpose_transpose,
    hH, Matrix.mul_assoc]

omit [DecidableEq q] in
/-- Invariance makes compression an exact intertwining on the normalized graph. -/
theorem graphEmbedding_intertwines_effective (R : Matrix q p ℝ)
    (H : Matrix (p ⊕ q) (p ⊕ q) ℝ)
    (hInv : Set.MapsTo (fun z => H *ᵥ z) (columnGraph R) (columnGraph R)) :
    H * graphEmbedding R = graphEmbedding R * effectiveHamiltonian R H := by
  apply Matrix.ext_iff_mulVec.mpr
  intro x
  have hP := (graphProjector_fixed_iff R (H *ᵥ (graphEmbedding R *ᵥ x))).mpr
    (hInv (graphEmbedding_mem R x))
  calc
    (H * graphEmbedding R) *ᵥ x = H *ᵥ (graphEmbedding R *ᵥ x) :=
      (Matrix.mulVec_mulVec x H (graphEmbedding R)).symm
    _ = graphProjector R *ᵥ (H *ᵥ (graphEmbedding R *ᵥ x)) := hP.symm
    _ = (graphEmbedding R * effectiveHamiltonian R H) *ᵥ x := by
      simp only [graphProjector, effectiveHamiltonian, Matrix.mulVec_mulVec, Matrix.mul_assoc]

/-- An invariant graph has zero matrix coupling into its orthogonal complement. -/
theorem complementEmbedding_transpose_H_mul_graph (R : Matrix q p ℝ)
    (H : Matrix (p ⊕ q) (p ⊕ q) ℝ)
    (hInv : Set.MapsTo (fun z => H *ᵥ z) (columnGraph R) (columnGraph R)) :
    (complementEmbedding R)ᵀ * H * graphEmbedding R = 0 := by
  calc
    (complementEmbedding R)ᵀ * H * graphEmbedding R =
        (complementEmbedding R)ᵀ * (H * graphEmbedding R) := Matrix.mul_assoc _ _ _
    _ = (complementEmbedding R)ᵀ *
        (graphEmbedding R * effectiveHamiltonian R H) := by
      rw [graphEmbedding_intertwines_effective R H hInv]
    _ = ((complementEmbedding R)ᵀ * graphEmbedding R) * effectiveHamiltonian R H :=
      (Matrix.mul_assoc _ _ _).symm
    _ = 0 := by rw [complementEmbedding_transpose_mul_graph, Matrix.zero_mul]

/-- Symmetry eliminates the reverse coupling as well. -/
theorem graphEmbedding_transpose_H_mul_complement (R : Matrix q p ℝ)
    (H : Matrix (p ⊕ q) (p ⊕ q) ℝ) (hH : Hᵀ = H)
    (hInv : Set.MapsTo (fun z => H *ᵥ z) (columnGraph R) (columnGraph R)) :
    (graphEmbedding R)ᵀ * H * complementEmbedding R = 0 := by
  have h := congrArg Matrix.transpose (complementEmbedding_transpose_H_mul_graph R H hInv)
  simpa only [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.transpose_zero,
    hH, Matrix.mul_assoc] using h

/-- The constructed orthogonal matrix exactly block diagonalizes a symmetric
ambient matrix whenever the actual graph is invariant. -/
theorem orthogonalCompletion_block_diagonal (R : Matrix q p ℝ)
    (H : Matrix (p ⊕ q) (p ⊕ q) ℝ) (hH : Hᵀ = H)
    (hInv : Set.MapsTo (fun z => H *ᵥ z) (columnGraph R) (columnGraph R)) :
    (orthogonalCompletion R)ᵀ * H * orthogonalCompletion R =
      Matrix.fromBlocks (effectiveHamiltonian R H) 0 0
        ((complementEmbedding R)ᵀ * H * complementEmbedding R) := by
  unfold orthogonalCompletion
  rw [Matrix.transpose_fromCols, Matrix.fromRows_mul, Matrix.fromRows_mul_fromCols,
    graphEmbedding_transpose_H_mul_complement R H hH hInv,
    complementEmbedding_transpose_H_mul_graph R H hInv]
  rfl

/-- Ordered Riccati data supply the invariant graph needed for exact orthogonal
block decoupling. Existence of such a solution is a separate question. -/
theorem orthogonalCompletion_block_diagonal_of_riccati (R : Matrix q p ℝ)
    (A : Matrix p p ℝ) (B : Matrix p q ℝ)
    (C : Matrix q p ℝ) (D : Matrix q q ℝ)
    (hH : (Matrix.fromBlocks A B C D)ᵀ = Matrix.fromBlocks A B C D)
    (hR : C + D * R = R * (A + B * R)) :
    (orthogonalCompletion R)ᵀ * Matrix.fromBlocks A B C D * orthogonalCompletion R =
      Matrix.fromBlocks (effectiveHamiltonian R (Matrix.fromBlocks A B C D)) 0 0
        ((complementEmbedding R)ᵀ * Matrix.fromBlocks A B C D * complementEmbedding R) :=
  orthogonalCompletion_block_diagonal R _ hH
    ((columnGraph_invariant_iff R A B C D).mpr hR)

private theorem dotProduct_transpose_apply {a b : Type*} [Fintype a] [Fintype b]
    (T : Matrix b a ℝ) (x : a → ℝ) (y : b → ℝ) :
    x ⬝ᵥ (Tᵀ *ᵥ y) = (T *ᵥ x) ⬝ᵥ y := by
  rw [Matrix.dotProduct_mulVec, Matrix.vecMul_transpose]

omit [DecidableEq q] in
theorem graphEmbedding_dotProduct (R : Matrix q p ℝ) (x y : p → ℝ) :
    (graphEmbedding R *ᵥ x) ⬝ᵥ (graphEmbedding R *ᵥ y) = x ⬝ᵥ y := by
  calc
    (graphEmbedding R *ᵥ x) ⬝ᵥ (graphEmbedding R *ᵥ y) =
        x ⬝ᵥ ((graphEmbedding R)ᵀ *ᵥ (graphEmbedding R *ᵥ y)) :=
      (dotProduct_transpose_apply _ _ _).symm
    _ = x ⬝ᵥ y := by
      rw [Matrix.mulVec_mulVec, graphEmbedding_gram, Matrix.one_mulVec]

omit [DecidableEq q] in
theorem effectiveHamiltonian_quadratic (R : Matrix q p ℝ)
    (H : Matrix (p ⊕ q) (p ⊕ q) ℝ) (x : p → ℝ) :
    x ⬝ᵥ (effectiveHamiltonian R H *ᵥ x) =
      (graphEmbedding R *ᵥ x) ⬝ᵥ (H *ᵥ (graphEmbedding R *ᵥ x)) := by
  unfold effectiveHamiltonian
  rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
    dotProduct_transpose_apply]

omit [DecidableEq q] in
/-- A lower bound must be established on the selected graph. Normalization
transfers it exactly; it does not manufacture positivity or spectral selection. -/
theorem effectiveHamiltonian_lower_bound (R : Matrix q p ℝ)
    (H : Matrix (p ⊕ q) (p ⊕ q) ℝ) (lower : ℝ)
    (hLower : ∀ z ∈ columnGraph R, lower * (z ⬝ᵥ z) ≤ z ⬝ᵥ (H *ᵥ z))
    (x : p → ℝ) :
    lower * (x ⬝ᵥ x) ≤ x ⬝ᵥ (effectiveHamiltonian R H *ᵥ x) := by
  have h := hLower (graphEmbedding R *ᵥ x) (graphEmbedding_mem R x)
  rw [graphEmbedding_dotProduct, ← effectiveHamiltonian_quadratic] at h
  exact h

end InfoGeometry.OperatorAlgebra.RealGraphNormalization

end
