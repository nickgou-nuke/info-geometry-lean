/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic

set_option autoImplicit false

namespace InfoGeometry.Canonical.ZeroVolumeNullSpaceBridge

abbrev Matrix2 := Matrix (Fin 2) (Fin 2) ℂ

/-- Projection onto the first coordinate of the two-dimensional carrier. -/
def regularProjection : Matrix2 := !![(1 : ℂ), 0; 0, 0]

/-- Projection onto the second coordinate of the two-dimensional carrier. -/
def defectProjection : Matrix2 := !![(0 : ℂ), 0; 0, 1]

/-- Squared Hilbert–Schmidt size of the first projected row. -/
def compressedVolume (A : Matrix2) : ℝ :=
  ∑ i : Fin 2, ∑ j : Fin 2,
    Complex.normSq ((regularProjection * A) i j)

theorem regularProjection_idempotent :
    regularProjection * regularProjection = regularProjection := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [regularProjection, Matrix.mul_apply, Fin.sum_univ_two]

theorem defectProjection_idempotent :
    defectProjection * defectProjection = defectProjection := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [defectProjection, Matrix.mul_apply, Fin.sum_univ_two]

theorem regular_defect_complementary :
    regularProjection + defectProjection = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [regularProjection, defectProjection]

theorem regular_defect_orthogonal :
    regularProjection * defectProjection = 0 ∧
      defectProjection * regularProjection = 0 := by
  constructor
  · ext i j
    fin_cases i <;> fin_cases j <;>
      simp [regularProjection, defectProjection, Matrix.mul_apply,
        Fin.sum_univ_two]
  · ext i j
    fin_cases i <;> fin_cases j <;>
      simp [regularProjection, defectProjection, Matrix.mul_apply,
        Fin.sum_univ_two]

theorem compressedVolume_eq_projected_row_energy (A : Matrix2) :
    compressedVolume A = Complex.normSq (A 0 0) + Complex.normSq (A 0 1) := by
  simp [compressedVolume, regularProjection, Matrix.mul_apply,
    Fin.sum_univ_two]

theorem compressedVolume_nonneg (A : Matrix2) :
    0 ≤ compressedVolume A := by
  rw [compressedVolume_eq_projected_row_energy]
  exact add_nonneg (Complex.normSq_nonneg _) (Complex.normSq_nonneg _)

/-- Vanishing projected Hilbert–Schmidt size is exactly membership in the
defect subspace for every complex two-by-two matrix. -/
theorem compressedVolume_eq_zero_iff_defect_fixed (A : Matrix2) :
    compressedVolume A = 0 ↔ defectProjection * A = A := by
  rw [compressedVolume_eq_projected_row_energy]
  constructor
  · intro h
    have hsum := (add_eq_zero_iff_of_nonneg
      (Complex.normSq_nonneg (A 0 0))
      (Complex.normSq_nonneg (A 0 1))).mp h
    have h00 : A 0 0 = 0 := Complex.normSq_eq_zero.mp hsum.1
    have h01 : A 0 1 = 0 := Complex.normSq_eq_zero.mp hsum.2
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [defectProjection, Matrix.mul_apply, Fin.sum_univ_two, h00, h01]
  · intro h
    have h00 := congrArg (fun M : Matrix2 => M 0 0) h
    have h01 := congrArg (fun M : Matrix2 => M 0 1) h
    have h00' : A 0 0 = 0 := by
      simpa [defectProjection, Matrix.mul_apply, Fin.sum_univ_two] using h00.symm
    have h01' : A 0 1 = 0 := by
      simpa [defectProjection, Matrix.mul_apply, Fin.sum_univ_two] using h01.symm
    rw [h00', h01']
    simp

private def zvMatA : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.of fun i j => if i = 0 ∧ j = 0 then 1 else 0

private def zvMatB : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.of fun i j => if i = 0 ∧ j = 1 then 1 else 0

theorem zvMat_noncomm : zvMatA * zvMatB ≠ zvMatB * zvMatA := by
  intro h
  have h01 := congr_fun (congr_fun h 0) 1
  simp only [zvMatA, zvMatB, Matrix.mul_apply, Matrix.of_apply, Fin.sum_univ_two] at h01
  norm_num at h01

end InfoGeometry.Canonical.ZeroVolumeNullSpaceBridge
