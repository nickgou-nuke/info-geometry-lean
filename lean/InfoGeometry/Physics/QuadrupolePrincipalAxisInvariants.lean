/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Contributors
-/
module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Data.Matrix.Basic
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.Matrix.Permutation
public import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Quadrupole Tensor Principal-Axis Frame Invariants

This module formalizes the `O(3)` similarity-action invariants of real `3 × 3` symmetric
traceless quadrupole tensors and their principal-axis relabeling under coordinate permutations:

1. **Quadrupole Tensor & `O(3)` Conjugation (`IsQuadrupoleTensor`, `IsOrthogonal3`, `rotQuad`)**:
   - Preservation of symmetry (`rotQuad_transpose`), tracelessness (`rotQuad_trace_zero`),
     and the full `IsQuadrupoleTensor` predicate (`isQuadrupoleTensor_rotQuad`).
   - Rotational invariance of the squared Frobenius norm `quadNormSq Q = Matrix.trace (Q * Q)`
     (`rotQuad_trace_sq`) and determinant (`rotQuad_det`).

2. **Diagonal Principal-Axis Normal Form (`diagQuad q₁ q₂`)**:
   - `diagQuad q₁ q₂ = !![q₁, 0, 0; 0, q₂, 0; 0, 0, -(q₁ + q₂)]` is symmetric traceless
     (`diagQuad_transpose`, `diagQuad_trace`, `isQuadrupoleTensor_diagQuad`).
   - Exact invariants: `diagQuad_trace_sq` (`2 * (q₁ ^ 2 + q₁ * q₂ + q₂ ^ 2)`) and
     `diagQuad_det` (`-(q₁ * q₂ * (q₁ + q₂))`).

3. **Principal-Axis Permutation & Sign-Flip Invariance**:
   - Any `σ : Equiv.Perm (Fin 3)` yields an orthogonal matrix `σ.permMatrix ℝ`
     (`permMatrix_isOrthogonal3`) acting by entry relabeling (`permQuad_apply`) while preserving
     `trace (Q * Q)` (`permQuad_trace_sq`) and `det Q` (`permQuad_det`).
   - Swapping axes `0` and `2` (`Equiv.swap 0 2`) flips the sign of `Q₃₃` from `-(q₁ + q₂) < 0`
     to `q₁ > 0` while keeping `trace (Q * Q)` and `det Q` invariant
     (`principal_axis_flip_invariance`, `principal_axis_flip_sign`).
-/

namespace InfoGeometry.Physics.QuadrupolePrincipalAxisInvariants

open Matrix

/-- Predicate for a real `3 × 3` quadrupole tensor: symmetric and traceless. -/
structure IsQuadrupoleTensor (Q : Matrix (Fin 3) (Fin 3) ℝ) : Prop where
  symm : Qᵀ = Q
  traceless : Q.trace = 0

/-- Predicate for a real `3 × 3` orthogonal matrix `O ∈ O(3)`. -/
structure IsOrthogonal3 (O : Matrix (Fin 3) (Fin 3) ℝ) : Prop where
  left_inv : Oᵀ * O = 1
  right_inv : O * Oᵀ = 1

/-- Conjugation action `O * Q * Oᵀ` of a `3 × 3` matrix `O` on a quadrupole tensor `Q`. -/
def rotQuad (O Q : Matrix (Fin 3) (Fin 3) ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  O * Q * Oᵀ

/-- Squared Frobenius norm `Tr(Q²)` of a `3 × 3` matrix `Q` (for symmetric `Q`, `∑ᵢⱼ Qᵢⱼ²`). -/
def quadNormSq (Q : Matrix (Fin 3) (Fin 3) ℝ) : ℝ :=
  Matrix.trace (Q * Q)

/-- Principal-axis diagonal traceless quadrupole tensor `diag(q₁, q₂, -(q₁ + q₂))`. -/
def diagQuad (q₁ q₂ : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  !![q₁, 0, 0; 0, q₂, 0; 0, 0, -(q₁ + q₂)]

section OrthogonalInvariance

/-- Conjugation `O * Q * Oᵀ` preserves symmetry. -/
theorem rotQuad_transpose (O : Matrix (Fin 3) (Fin 3) ℝ) {Q : Matrix (Fin 3) (Fin 3) ℝ}
    (hQ : Qᵀ = Q) : (rotQuad O Q)ᵀ = rotQuad O Q := by
  unfold rotQuad
  rw [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose, hQ,
    ← Matrix.mul_assoc]

/-- Orthogonal conjugation `O * Q * Oᵀ` preserves tracelessness. -/
theorem rotQuad_trace_zero {O Q : Matrix (Fin 3) (Fin 3) ℝ}
    (hO : Oᵀ * O = 1) (hQ : Q.trace = 0) : (rotQuad O Q).trace = 0 := by
  calc
    (rotQuad O Q).trace = Matrix.trace (O * Q * Oᵀ) := rfl
    _ = Matrix.trace (Oᵀ * O * Q) := Matrix.trace_mul_cycle O Q Oᵀ
    _ = Matrix.trace (1 * Q) := by rw [hO]
    _ = Q.trace := by rw [Matrix.one_mul]
    _ = 0 := hQ

/-- Orthogonal conjugation preserves the `IsQuadrupoleTensor` predicate. -/
theorem isQuadrupoleTensor_rotQuad {O Q : Matrix (Fin 3) (Fin 3) ℝ}
    (hO : IsOrthogonal3 O) (hQ : IsQuadrupoleTensor Q) :
    IsQuadrupoleTensor (rotQuad O Q) where
  symm := rotQuad_transpose O hQ.symm
  traceless := rotQuad_trace_zero hO.left_inv hQ.traceless

/-- Orthogonal conjugation preserves `Tr(Q²)`. -/
theorem rotQuad_trace_sq {O : Matrix (Fin 3) (Fin 3) ℝ} (Q : Matrix (Fin 3) (Fin 3) ℝ)
    (hO : Oᵀ * O = 1) :
    Matrix.trace (rotQuad O Q * rotQuad O Q) = Matrix.trace (Q * Q) := by
  have hmul : rotQuad O Q * rotQuad O Q = O * (Q * Q) * Oᵀ := by
    calc
      (O * Q * Oᵀ) * (O * Q * Oᵀ)
          = O * Q * (Oᵀ * O) * Q * Oᵀ := by simp only [Matrix.mul_assoc]
      _ = O * Q * 1 * Q * Oᵀ := by rw [hO]
      _ = O * (Q * Q) * Oᵀ := by simp only [Matrix.mul_one, Matrix.mul_assoc]
  rw [hmul, Matrix.trace_mul_cycle, hO, Matrix.one_mul]

/-- Orthogonal conjugation preserves `quadNormSq`. -/
theorem quadNormSq_rotQuad {O : Matrix (Fin 3) (Fin 3) ℝ} (Q : Matrix (Fin 3) (Fin 3) ℝ)
    (hO : Oᵀ * O = 1) :
    quadNormSq (rotQuad O Q) = quadNormSq Q :=
  rotQuad_trace_sq Q hO

/-- Orthogonal conjugation preserves `det Q`. -/
theorem rotQuad_det {O : Matrix (Fin 3) (Fin 3) ℝ} (Q : Matrix (Fin 3) (Fin 3) ℝ)
    (hO : Oᵀ * O = 1) : (rotQuad O Q).det = Q.det := by
  have hdetO : Oᵀ.det * O.det = 1 := by
    rw [← Matrix.det_mul, hO, Matrix.det_one]
  calc
    (rotQuad O Q).det = (O * Q * Oᵀ).det := rfl
    _ = O.det * Q.det * Oᵀ.det := by rw [Matrix.det_mul, Matrix.det_mul]
    _ = (Oᵀ.det * O.det) * Q.det := by ring
    _ = 1 * Q.det := by rw [hdetO]
    _ = Q.det := one_mul _

end OrthogonalInvariance

section DiagonalPrincipalForm

/-- `diagQuad q₁ q₂` is symmetric. -/
theorem diagQuad_transpose (q₁ q₂ : ℝ) : (diagQuad q₁ q₂)ᵀ = diagQuad q₁ q₂ := by
  ext i j
  fin_cases i <;> fin_cases j <;> rfl

/-- `diagQuad q₁ q₂` is traceless. -/
theorem diagQuad_trace (q₁ q₂ : ℝ) : (diagQuad q₁ q₂).trace = 0 := by
  rw [diagQuad, Matrix.trace_fin_three_of]
  ring

/-- `diagQuad q₁ q₂` satisfies `IsQuadrupoleTensor`. -/
theorem isQuadrupoleTensor_diagQuad (q₁ q₂ : ℝ) : IsQuadrupoleTensor (diagQuad q₁ q₂) where
  symm := diagQuad_transpose q₁ q₂
  traceless := diagQuad_trace q₁ q₂

/-- Squared trace invariant of `diagQuad q₁ q₂`: `Tr(Q²) = 2 (q₁² + q₁ q₂ + q₂²)`. -/
theorem diagQuad_trace_sq (q₁ q₂ : ℝ) :
    Matrix.trace (diagQuad q₁ q₂ * diagQuad q₁ q₂) = 2 * (q₁ ^ 2 + q₁ * q₂ + q₂ ^ 2) := by
  rw [diagQuad, Matrix.mul_fin_three, Matrix.trace_fin_three_of]
  ring

/-- `quadNormSq` of `diagQuad q₁ q₂`. -/
theorem quadNormSq_diagQuad (q₁ q₂ : ℝ) :
    quadNormSq (diagQuad q₁ q₂) = 2 * (q₁ ^ 2 + q₁ * q₂ + q₂ ^ 2) :=
  diagQuad_trace_sq q₁ q₂

/-- Determinant invariant of `diagQuad q₁ q₂`: `det Q = -q₁ q₂ (q₁ + q₂)`. -/
theorem diagQuad_det (q₁ q₂ : ℝ) :
    (diagQuad q₁ q₂).det = -(q₁ * q₂ * (q₁ + q₂)) := by
  rw [diagQuad, Matrix.det_fin_three]
  simp only [Matrix.of_apply, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val]
  ring

end DiagonalPrincipalForm

section PrincipalAxisPermutations

/-- Every permutation `σ : Equiv.Perm (Fin 3)` yields an orthogonal `3 × 3` matrix. -/
theorem permMatrix_isOrthogonal3 (σ : Equiv.Perm (Fin 3)) :
    IsOrthogonal3 (σ.permMatrix ℝ) where
  left_inv := by
    rw [Matrix.transpose_permMatrix, ← Matrix.permMatrix_mul, mul_inv_cancel,
      Matrix.permMatrix_one]
  right_inv := by
    rw [Matrix.transpose_permMatrix, ← Matrix.permMatrix_mul, inv_mul_cancel,
      Matrix.permMatrix_one]

/-- Principal-axis permutation preserves `Tr(Q²)`. -/
theorem permQuad_trace_sq (σ : Equiv.Perm (Fin 3)) (Q : Matrix (Fin 3) (Fin 3) ℝ) :
    Matrix.trace (rotQuad (σ.permMatrix ℝ) Q * rotQuad (σ.permMatrix ℝ) Q) =
      Matrix.trace (Q * Q) :=
  rotQuad_trace_sq Q (permMatrix_isOrthogonal3 σ).left_inv

/-- Principal-axis permutation preserves `quadNormSq`. -/
theorem quadNormSq_permQuad (σ : Equiv.Perm (Fin 3)) (Q : Matrix (Fin 3) (Fin 3) ℝ) :
    quadNormSq (rotQuad (σ.permMatrix ℝ) Q) = quadNormSq Q :=
  permQuad_trace_sq σ Q

/-- Principal-axis permutation preserves `det Q`. -/
theorem permQuad_det (σ : Equiv.Perm (Fin 3)) (Q : Matrix (Fin 3) (Fin 3) ℝ) :
    (rotQuad (σ.permMatrix ℝ) Q).det = Q.det :=
  rotQuad_det Q (permMatrix_isOrthogonal3 σ).left_inv

/-- Permutation conjugation acts entrywise by permuting both indices:
`(Pσ Q Pσᵀ)ᵢⱼ = Q_{σ i, σ j}`. -/
theorem permQuad_apply (σ : Equiv.Perm (Fin 3)) (Q : Matrix (Fin 3) (Fin 3) ℝ) (i j : Fin 3) :
    rotQuad (σ.permMatrix ℝ) Q i j = Q (σ i) (σ j) := by
  rw [rotQuad, Matrix.transpose_permMatrix]
  dsimp only [Equiv.Perm.permMatrix]
  rw [PEquiv.toMatrix_toPEquiv_mul, PEquiv.mul_toMatrix_toPEquiv]
  simp only [Matrix.submatrix_apply, id_eq, Equiv.Perm.inv_def, Equiv.symm_symm]

/-- Swapping principal axes `0` and `2` moves `q₁` into the `(2, 2)` entry while leaving
`Tr(Q²)` and `det Q` invariant. -/
theorem principal_axis_flip_invariance (q₁ q₂ : ℝ) :
    rotQuad ((Equiv.swap (0 : Fin 3) 2).permMatrix ℝ) (diagQuad q₁ q₂) 2 2 = q₁ ∧
    diagQuad q₁ q₂ 2 2 = -(q₁ + q₂) ∧
    Matrix.trace (rotQuad ((Equiv.swap (0 : Fin 3) 2).permMatrix ℝ) (diagQuad q₁ q₂) *
      rotQuad ((Equiv.swap (0 : Fin 3) 2).permMatrix ℝ) (diagQuad q₁ q₂)) =
      Matrix.trace (diagQuad q₁ q₂ * diagQuad q₁ q₂) ∧
    (rotQuad ((Equiv.swap (0 : Fin 3) 2).permMatrix ℝ) (diagQuad q₁ q₂)).det =
      (diagQuad q₁ q₂).det := by
  refine ⟨?_, ?_, permQuad_trace_sq _ _, permQuad_det _ _⟩
  · rw [permQuad_apply, Equiv.swap_apply_right]
    rfl
  · simp only [diagQuad, Matrix.of_apply, Fin.isValue, Matrix.cons_val]

/-- When `0 < q₁` and `0 < q₂`, swapping principal axes `0` and `2` flips the sign of `Q₃₃`
from `Q 2 2 < 0` to `0 < (Pσ Q Pσᵀ) 2 2` while preserving `Tr(Q²)` and `det Q`. -/
theorem principal_axis_flip_sign {q₁ q₂ : ℝ} (hq₁ : 0 < q₁) (hq₂ : 0 < q₂) :
    diagQuad q₁ q₂ 2 2 < 0 ∧
    0 < rotQuad ((Equiv.swap (0 : Fin 3) 2).permMatrix ℝ) (diagQuad q₁ q₂) 2 2 ∧
    Matrix.trace (rotQuad ((Equiv.swap (0 : Fin 3) 2).permMatrix ℝ) (diagQuad q₁ q₂) *
      rotQuad ((Equiv.swap (0 : Fin 3) 2).permMatrix ℝ) (diagQuad q₁ q₂)) =
      Matrix.trace (diagQuad q₁ q₂ * diagQuad q₁ q₂) ∧
    (rotQuad ((Equiv.swap (0 : Fin 3) 2).permMatrix ℝ) (diagQuad q₁ q₂)).det =
      (diagQuad q₁ q₂).det := by
  have h := principal_axis_flip_invariance q₁ q₂
  refine ⟨?_, ?_, h.2.2.1, h.2.2.2⟩
  · rw [h.2.1]
    exact neg_lt_zero.mpr (add_pos hq₁ hq₂)
  · rw [h.1]
    exact hq₁

end PrincipalAxisPermutations

end InfoGeometry.Physics.QuadrupolePrincipalAxisInvariants

end
