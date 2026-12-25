/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/

import OAI.LinearAlgebra.SpectralBooks.CutSpectrum
import OAI.LinearAlgebra.SpectralBooks.RawLogPrice
import OAI.LinearAlgebra.SpectralBooks.TriangleWidth

/-!
# Full matrices as genuine two-site spectral tensors

Every entry of a rectangular matrix is retained as a coefficient of the
upstream finite-site tensor. Its proper-cut spectral evaluation is exactly
matrix rank. The price is the upstream scaled logarithm, with its explicit
total-log convention at zero. No Lorentzian interval is used as a metric.

The pair normalization is linked to the upstream Gaussian mean-width
integral. This does not identify the price of an arbitrary multisite tensor
with the mean width of its sites.
-/

noncomputable section

namespace InfoGeometry.Spectral.MatrixCutPrice

open OAI.LinearAlgebra.SpectralBooks
open scoped Classical Kronecker NNReal

universe u v

/-- Separate row and column coordinates, without flattening away any entry. -/
def matrixLeg (m n : Type u) : Bool → Type u
  | false => m
  | true => n

instance {m n : Type u} [Fintype m] [Fintype n] (b : Bool) :
    Fintype (matrixLeg m n b) := by
  cases b
  · exact (inferInstance : Fintype m)
  · exact (inferInstance : Fintype n)

/-- A full matrix as the coefficient array of a native two-site tensor. -/
def matrixRaw {K : Type v} {m n : Type u} [Fintype m] [Fintype n]
    (A : Matrix m n K) : SiteTensor.Raw.{u} Bool K where
  Leg := matrixLeg m n
  finiteLeg := fun _ => inferInstance
  coeff := fun a => A (a false) (a true)

def rowCutEquiv (m n : Type u) :
    (∀ i : {b : Bool // b = false}, matrixLeg m n i) ≃ m where
  toFun r := r ⟨false, rfl⟩
  invFun a i := by rcases i with ⟨i, hi⟩; subst i; exact a
  left_inv r := by funext i; rcases i with ⟨i, hi⟩; subst i; rfl
  right_inv a := rfl

def columnCutEquiv (m n : Type u) :
    (∀ i : {b : Bool // ¬ b = false}, matrixLeg m n i) ≃ n where
  toFun c := c ⟨true, Bool.noConfusion⟩
  invFun a i := by
    rcases i with ⟨i, hi⟩
    cases i
    · exact (hi rfl).elim
    · exact a
  left_inv c := by
    funext i
    rcases i with ⟨i, hi⟩
    cases i
    · exact (hi rfl).elim
    · rfl
  right_inv a := rfl

variable {K : Type v} [Field K] {m n p q : Type u}
  [Fintype m] [Fintype n] [Fintype p] [Fintype q]

omit [Field K] in
/-- The upstream flattening is the original matrix with bijective index changes. -/
theorem cutMatrix_matrixRaw (A : Matrix m n K) :
    Crossing.cutMatrix (fun b : Bool => b = false) (matrixRaw A).coeff =
      A.submatrix (rowCutEquiv m n) (columnCutEquiv m n) := by
  ext r c
  change A ((Equiv.piEquivPiSubtypeProd (fun b : Bool => b = false)
      (matrixLeg m n)).symm (r, c) false)
      ((Equiv.piEquivPiSubtypeProd (fun b : Bool => b = false)
      (matrixLeg m n)).symm (r, c) true) = A (r ⟨false, rfl⟩) (c ⟨true, by decide⟩)
  simp [Equiv.piEquivPiSubtypeProd]

theorem cutMatrix_matrixRaw_rank (A : Matrix m n K) :
    (Crossing.cutMatrix (fun b : Bool => b = false) (matrixRaw A).coeff).rank = A.rank := by
  calc
    _ = (A.submatrix (rowCutEquiv m n) (columnCutEquiv m n)).rank :=
      congrArg Matrix.rank (cutMatrix_matrixRaw A)
    _ = A.rank := Matrix.rank_submatrix A (rowCutEquiv m n) (columnCutEquiv m n)

/-- The actual normalized OAI spectral point for the proper two-site cut. -/
def matrixSpectrum (K : Type v) [Field K] :
    normalizedSpectrum ((· ≤ ·) : SiteTensor.TensorClass.{u} Bool K → _ → _) := by
  letI : Nonempty {b : Bool // b = false} := ⟨⟨false, rfl⟩⟩
  letI : Nonempty {b : Bool // ¬ b = false} := ⟨⟨true, Bool.noConfusion⟩⟩
  exact SiteTensor.cutSpectrum (fun b : Bool => b = false) K

theorem matrixSpectrum_matrixRaw (A : Matrix m n K) :
    (matrixSpectrum K).val (SiteTensor.ofRaw (matrixRaw A)) = (A.rank : ℝ≥0) := by
  unfold matrixSpectrum
  rw [SiteTensor.cutSpectrum_ofRaw]
  simpa only [Matrix.rank_eq_finrank_span_cols] using
    congrArg (fun r : ℕ => (r : ℝ≥0)) (cutMatrix_matrixRaw_rank A)

theorem matrixRaw_coeff_eq_zero_iff (A : Matrix m n K) :
    (matrixRaw A).coeff = 0 ↔ A = 0 := by
  constructor
  · intro h
    ext i j
    let a : ∀ b : Bool, matrixLeg m n b := fun b => Bool.rec i j b
    have ha := congrFun h a
    exact ha
  · rintro rfl
    rfl

/-- Grouping two native tensor legs is exactly the full Kronecker product. -/
theorem matrixRaw_kronecker_equivalent (A : Matrix m n K) (B : Matrix p q K) :
    (matrixRaw (A ⊗ₖ B)).Equivalent ((matrixRaw A).mul (matrixRaw B)) := by
  apply SiteTensor.Raw.reindex_equivalent (fun b => by cases b <;> exact Equiv.refl _)
  intro a
  rfl

/-- Scaled base-two logarithm of the constructed cut spectral point. -/
def matrixPrice (c : ℝ) (A : Matrix m n K) : ℝ :=
  SiteTensor.rawLogPrice (matrixSpectrum K) c (matrixRaw A)

theorem matrixPrice_eq_rank (c : ℝ) (A : Matrix m n K) :
    matrixPrice c A = c * Real.logb 2 (A.rank : ℝ) := by
  simp only [matrixPrice, SiteTensor.rawLogPrice, matrixSpectrum_matrixRaw, NNReal.coe_natCast]

theorem matrixPrice_nonneg {c : ℝ} (hc : 0 ≤ c) (A : Matrix m n K) :
    0 ≤ matrixPrice c A :=
  SiteTensor.rawLogPrice_nonneg (matrixSpectrum K) hc (matrixRaw A)

theorem matrixPrice_zero (c : ℝ) : matrixPrice c (0 : Matrix m n K) = 0 := by
  rw [matrixPrice_eq_rank, Matrix.rank_zero, Nat.cast_zero, Real.logb_zero, mul_zero]

/-- Restriction is the upstream family of local linear maps, not an assumed price inequality. -/
theorem matrixPrice_mono_of_restriction {c : ℝ} (hc : 0 ≤ c)
    (A : Matrix m n K) (B : Matrix p q K)
    (h : (matrixRaw A).Restricts (matrixRaw B)) :
    matrixPrice c A ≤ matrixPrice c B :=
  SiteTensor.rawLogPrice_mono (matrixSpectrum K) hc h

/-- Tensor-product additivity retains the necessary nonzero hypotheses. -/
theorem matrixPrice_kronecker (c : ℝ) (A : Matrix m n K) (B : Matrix p q K)
    (hA : A ≠ 0) (hB : B ≠ 0) :
    matrixPrice c (A ⊗ₖ B) = matrixPrice c A + matrixPrice c B := by
  have he := SiteTensor.ofRaw_eq_iff.mpr (matrixRaw_kronecker_equivalent A B)
  have hp : matrixPrice c (A ⊗ₖ B) =
      SiteTensor.rawLogPrice (matrixSpectrum K) c ((matrixRaw A).mul (matrixRaw B)) := by
    simp only [matrixPrice, SiteTensor.rawLogPrice, he]
  rw [hp]
  exact SiteTensor.rawLogPrice_mul (matrixSpectrum K) c (matrixRaw A) (matrixRaw B)
    (fun h => hA ((matrixRaw_coeff_eq_zero_iff A).mp h))
    (fun h => hB ((matrixRaw_coeff_eq_zero_iff B).mp h))

theorem matrixPrice_identity (c : ℝ) (r : ℕ) :
    matrixPrice c (1 : Matrix (Fin r) (Fin r) K) = c * Real.logb 2 r := by
  simp [matrixPrice_eq_rank, Matrix.rank_one]

theorem matrixPrice_binary (c : ℝ) :
    matrixPrice c (1 : Matrix (Fin 2) (Fin 2) K) = c := by
  rw [matrixPrice_identity]
  norm_num [Real.logb_self_eq_one]

/-- The two-site scale uses an ordinary metric, with no causal-sign substitution. -/
def twoSitePrice {E : Type*} [PseudoMetricSpace E] (a b : E) (A : Matrix m n K) : ℝ :=
  matrixPrice (dist a b) A

theorem twoSitePrice_binary {E : Type*} [PseudoMetricSpace E] (a b : E) :
    twoSitePrice a b (1 : Matrix (Fin 2) (Fin 2) K) = dist a b :=
  matrixPrice_binary (dist a b)

/-- Binary sharing agrees with the actual normalized Gaussian mean width of a segment. -/
theorem twoSitePrice_binary_eq_meanWidth {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] [DecidableEq E] (a b : E) :
    twoSitePrice a b (1 : Matrix (Fin 2) (Fin 2) K) =
      meanWidth {a, b} (Finset.insert_nonempty _ _) := by
  rw [twoSitePrice_binary, meanWidth_pair]

end InfoGeometry.Spectral.MatrixCutPrice
