/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/

import Mathlib.Tactic
import InfoGeometry.Algebra.FiniteSpinAlgebra

/-!
# InfoGeometry.Projective.Quadrics.SignatureDeterminant

Determinant-sign invariants and congruence non-equivalence for canonical
homogeneous quadrics over `ℝ`:

* explicit determinant values and symmetry of `ellipsoidQuadric`,
  `hyperboloidQuadric`, and `paraboloidQuadric`;
* matrix congruence `Q ↦ Pᵀ Q P` determinant scaling `det(Pᵀ Q P) = (det P)² det Q`
  and sign/nondegeneracy preservation under invertible real linear changes of coordinates;
* impossibility of congruence (`Pᵀ ellipsoidQuadric P ≠ hyperboloidQuadric` for all `P`)
  and explicit quadratic-form evaluations.
-/

namespace InfoGeometry.Projective.Quadrics.SignatureDeterminant

open Matrix

/-- Canonical homogeneous representative for the ellipsoid-type quadric. -/
def ellipsoidQuadric : Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.diagonal ![1, 1, 1, (-1 : ℝ)]

/-- Canonical homogeneous representative for the one-sheet hyperboloid-type quadric. -/
def hyperboloidQuadric : Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.diagonal ![1, 1, (-1 : ℝ), (-1 : ℝ)]

/--
Canonical homogeneous representative for the paraboloid-type projective slice.

The block `!![0, -1; -1, 0]` is a scaled symmetric representative of the
`-zw` cross-term; the scalar factor is irrelevant projectively, while the
determinant sign is stable under nonzero scaling.
-/
def paraboloidQuadric : Matrix (Fin 2 × Bool) (Fin 2 × Bool) ℝ :=
  Matrix.blockDiagonal (fun b : Bool =>
    if b then !![0, (-1 : ℝ); -1, 0]
         else !![1, 0; 0, 1])

/-- The ellipsoid packet has determinant `-1`. -/
theorem det_ellipsoidQuadric : Matrix.det ellipsoidQuadric = (-1 : ℝ) := by
  simp [ellipsoidQuadric, Matrix.det_diagonal, Fin.prod_univ_four]

/-- The one-sheet hyperboloid packet has determinant `+1`. -/
theorem det_hyperboloidQuadric : Matrix.det hyperboloidQuadric = (1 : ℝ) := by
  simp [hyperboloidQuadric, Matrix.det_diagonal, Fin.prod_univ_four]

/-- The paraboloid packet has negative determinant. -/
theorem det_paraboloidQuadric : Matrix.det paraboloidQuadric = (-1 : ℝ) := by
  simp [paraboloidQuadric, Matrix.det_blockDiagonal, Matrix.det_fin_two]

/-- Determinant sign packet for the three canonical homogeneous quadric forms. -/
theorem determinant_sign_packet :
    Matrix.det ellipsoidQuadric = (-1 : ℝ) ∧
    Matrix.det hyperboloidQuadric = (1 : ℝ) ∧
    Matrix.det paraboloidQuadric = (-1 : ℝ) := by
  exact ⟨det_ellipsoidQuadric, det_hyperboloidQuadric, det_paraboloidQuadric⟩

section CongruenceInvariance

/-- Congruence action `Q ↦ Pᵀ * Q * P` of a linear change of homogeneous coordinates. -/
def congruenceTransform {n : Type*} [Fintype n] [DecidableEq n]
    (P Q : Matrix n n ℝ) : Matrix n n ℝ :=
  Pᵀ * Q * P

/-- Congruence preserves matrix symmetry. -/
theorem congruenceTransform_isSymm {n : Type*} [Fintype n] [DecidableEq n]
    (P Q : Matrix n n ℝ) (hQ : Qᵀ = Q) :
    (congruenceTransform P Q)ᵀ = congruenceTransform P Q := by
  unfold congruenceTransform
  rw [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose, hQ, Matrix.mul_assoc]

/-- Identity congruence leaves every quadric unchanged. -/
theorem congruenceTransform_one {n : Type*} [Fintype n] [DecidableEq n]
    (Q : Matrix n n ℝ) :
    congruenceTransform (1 : Matrix n n ℝ) Q = Q := by
  simp [congruenceTransform]

/-- Composition law for congruence transforms. -/
theorem congruenceTransform_mul {n : Type*} [Fintype n] [DecidableEq n]
    (P₁ P₂ Q : Matrix n n ℝ) :
    congruenceTransform (P₁ * P₂) Q = congruenceTransform P₂ (congruenceTransform P₁ Q) := by
  unfold congruenceTransform
  rw [Matrix.transpose_mul]
  simp only [Matrix.mul_assoc]

/-- Fundamental congruence determinant identity: `det(Pᵀ Q P) = (det P)² · det Q`. -/
theorem det_congruenceTransform {n : Type*} [Fintype n] [DecidableEq n]
    (P Q : Matrix n n ℝ) :
    (congruenceTransform P Q).det = (P.det) ^ 2 * Q.det := by
  unfold congruenceTransform
  rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose]
  ring

/-- Invertible congruence preserves positive determinant sign. -/
theorem det_congruence_pos_iff {n : Type*} [Fintype n] [DecidableEq n]
    {P Q : Matrix n n ℝ} (hP : P.det ≠ 0) :
    0 < (congruenceTransform P Q).det ↔ 0 < Q.det := by
  rw [det_congruenceTransform]
  exact mul_pos_iff_of_pos_left (sq_pos_of_ne_zero hP)

/-- Invertible congruence preserves negative determinant sign. -/
theorem det_congruence_neg_iff {n : Type*} [Fintype n] [DecidableEq n]
    {P Q : Matrix n n ℝ} (hP : P.det ≠ 0) :
    (congruenceTransform P Q).det < 0 ↔ Q.det < 0 := by
  rw [det_congruenceTransform]
  constructor
  · intro h
    exact neg_of_mul_neg_right h (sq_nonneg P.det)
  · intro h
    exact mul_neg_of_pos_of_neg (sq_pos_of_ne_zero hP) h

/-- Invertible congruence preserves non-degeneracy (`det ≠ 0`). -/
theorem det_congruence_ne_zero_iff {n : Type*} [Fintype n] [DecidableEq n]
    {P Q : Matrix n n ℝ} (hP : P.det ≠ 0) :
    (congruenceTransform P Q).det ≠ 0 ↔ Q.det ≠ 0 := by
  rw [det_congruenceTransform]
  simp [hP]

theorem ellipsoidQuadric_isSymm : ellipsoidQuadricᵀ = ellipsoidQuadric := by
  unfold ellipsoidQuadric
  exact Matrix.diagonal_transpose _

theorem hyperboloidQuadric_isSymm : hyperboloidQuadricᵀ = hyperboloidQuadric := by
  unfold hyperboloidQuadric
  exact Matrix.diagonal_transpose _

theorem paraboloidQuadric_isSymm : paraboloidQuadricᵀ = paraboloidQuadric := by
  ext ⟨i, bi⟩ ⟨j, bj⟩
  fin_cases bi <;> fin_cases bj <;> fin_cases i <;> fin_cases j <;>
    simp [paraboloidQuadric, Matrix.blockDiagonal_apply]

/-- Every invertible congruence transform of `ellipsoidQuadric` has strictly negative determinant. -/
theorem det_congruence_ellipsoidQuadric_neg (P : Matrix (Fin 4) (Fin 4) ℝ) (hP : P.det ≠ 0) :
    (congruenceTransform P ellipsoidQuadric).det < 0 := by
  rw [det_congruence_neg_iff hP, det_ellipsoidQuadric]
  norm_num

/-- Every invertible congruence transform of `hyperboloidQuadric` has strictly positive determinant. -/
theorem det_congruence_hyperboloidQuadric_pos (P : Matrix (Fin 4) (Fin 4) ℝ) (hP : P.det ≠ 0) :
    0 < (congruenceTransform P hyperboloidQuadric).det := by
  rw [det_congruence_pos_iff hP, det_hyperboloidQuadric]
  norm_num

/-- Projective classification obstruction: no linear transformation maps `ellipsoidQuadric` to `hyperboloidQuadric`. -/
theorem ellipsoid_not_congruent_to_hyperboloid :
    ¬ ∃ P : Matrix (Fin 4) (Fin 4) ℝ, congruenceTransform P ellipsoidQuadric = hyperboloidQuadric := by
  rintro ⟨P, hP⟩
  have hdet := congrArg Matrix.det hP
  rw [det_congruenceTransform, det_ellipsoidQuadric, det_hyperboloidQuadric] at hdet
  have hneg : P.det * P.det * (-1) ≤ 0 := by
    nlinarith [sq_nonneg P.det]
  exact absurd hdet (ne_of_lt (lt_of_le_of_lt hneg zero_lt_one))

/-- Explicit quadratic-form evaluation of `ellipsoidQuadric`. -/
theorem ellipsoidQuadric_eval (v : Fin 4 → ℝ) :
    dotProduct v (ellipsoidQuadric.mulVec v) =
      v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2 - v 3 ^ 2 := by
  simp only [ellipsoidQuadric, dotProduct, Matrix.mulVec_diagonal, Fin.sum_univ_four,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  ring

/-- Explicit quadratic-form evaluation of `hyperboloidQuadric`. -/
theorem hyperboloidQuadric_eval (v : Fin 4 → ℝ) :
    dotProduct v (hyperboloidQuadric.mulVec v) =
      v 0 ^ 2 + v 1 ^ 2 - v 2 ^ 2 - v 3 ^ 2 := by
  simp only [hyperboloidQuadric, dotProduct, Matrix.mulVec_diagonal, Fin.sum_univ_four,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  ring

end CongruenceInvariance

end InfoGeometry.Projective.Quadrics.SignatureDeterminant
