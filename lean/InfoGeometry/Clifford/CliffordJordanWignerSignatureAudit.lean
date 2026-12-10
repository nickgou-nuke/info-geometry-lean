/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import Mathlib.LinearAlgebra.Matrix.Kronecker
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Basic.Real.Basic

/-!
# Signature audit for two-site Jordan–Wigner strings

The parity string enforces inter-site anticommutation for either signature.
What depends on the volume square is the signature of the later-site
generators.  This file gives a concrete real-matrix counterexample to the
claim that cross-site anticommutation fails in definite signature.

For the positive pair `X,Z`, their product `J = XZ` squares to `-1`.  The
later-site generators `J ⊗ X` and `J ⊗ Z` therefore square to `-1`, while
still anticommuting with `X ⊗ 1` and `Z ⊗ 1`.
-/

open Matrix
open scoped Kronecker

namespace InfoGeometry.Clifford.CliffordJordanWignerSignatureAudit

abbrev Mat2 := Matrix (Fin 2) (Fin 2) ℝ
abbrev Mat4 := Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℝ

/-- Two positive Clifford generators in the real matrix representation. -/
def posX : Mat2 := !![0, 1; 1, 0]
def posZ : Mat2 := !![1, 0; 0, -1]

/-- Their oriented volume element, whose square is `-1`. -/
def posVolume : Mat2 := posX * posZ

theorem positive_pair_relations :
    posX * posX = 1 ∧ posZ * posZ = 1 ∧
    posX * posZ + posZ * posX = 0 ∧ posVolume * posVolume = -1 := by
  have hX : posX * posX = 1 := by
    ext i j; fin_cases i <;> fin_cases j <;>
      norm_num [posX, Matrix.mul_apply, Fin.sum_univ_two]
  have hZ : posZ * posZ = 1 := by
    ext i j; fin_cases i <;> fin_cases j <;>
      norm_num [posZ, Matrix.mul_apply, Fin.sum_univ_two]
  have hXZ : posX * posZ + posZ * posX = 0 := by
    ext i j; fin_cases i <;> fin_cases j <;>
      norm_num [posX, posZ, Matrix.mul_apply, Fin.sum_univ_two]
  have hVol : posVolume * posVolume = -1 := by
    ext i j; fin_cases i <;> fin_cases j <;>
      norm_num [posVolume, posX, posZ, Matrix.mul_apply, Fin.sum_univ_two]
  exact ⟨hX, hZ, hXZ, hVol⟩

def site1X : Mat4 := posX ⊗ₖ (1 : Mat2)
def site1Z : Mat4 := posZ ⊗ₖ (1 : Mat2)
def site2X : Mat4 := posVolume ⊗ₖ posX
def site2Z : Mat4 := posVolume ⊗ₖ posZ

/-- In definite signature, the parity string preserves cross-site
anticommutation but reverses the squares of both later-site generators. -/
theorem positive_signature_jordan_wigner_relations :
    site1X * site1X = 1 ∧ site1Z * site1Z = 1 ∧
    site2X * site2X = -1 ∧ site2Z * site2Z = -1 ∧
    site1X * site2X + site2X * site1X = 0 ∧
    site1X * site2Z + site2Z * site1X = 0 ∧
    site1Z * site2X + site2X * site1Z = 0 ∧
    site1Z * site2Z + site2Z * site1Z = 0 := by
  have h := positive_pair_relations
  have hXvol : posX * posVolume = -(posVolume * posX) := by
    ext i j; fin_cases i <;> fin_cases j <;>
      norm_num [posVolume, posX, posZ, Matrix.mul_apply, Fin.sum_univ_two]
  have hZvol : posZ * posVolume = -(posVolume * posZ) := by
    ext i j; fin_cases i <;> fin_cases j <;>
      norm_num [posVolume, posX, posZ, Matrix.mul_apply, Fin.sum_univ_two]
  have negTensor (A : Mat2) (B : Mat2) :
      (-A) ⊗ₖ B = -(A ⊗ₖ B) := by
    ext ⟨i, k⟩ ⟨j, l⟩
    simp only [Matrix.kroneckerMap_apply, Matrix.neg_apply]
    ring
  have negOneTensor : (-(1 : Mat2)) ⊗ₖ (1 : Mat2) = -(1 : Mat4) := by
    ext ⟨i, k⟩ ⟨j, l⟩
    simp only [Matrix.kroneckerMap_apply, Matrix.one_apply]
    by_cases hij : i = j <;> by_cases hkl : k = l <;> simp [hij, hkl]
  have h2X : site2X * site2X = -1 := by
    unfold site2X
    rw [← mul_kronecker_mul, h.2.2.2, h.1]
    exact negOneTensor
  have h2Z : site2Z * site2Z = -1 := by
    unfold site2Z
    rw [← mul_kronecker_mul, h.2.2.2, h.2.1]
    exact negOneTensor
  have hCross (A : Mat2) (hA : A = posX ∨ A = posZ)
      (B : Mat2) (hB : B = posX ∨ B = posZ) :
      (A ⊗ₖ (1 : Mat2)) * (posVolume ⊗ₖ B) +
        (posVolume ⊗ₖ B) * (A ⊗ₖ (1 : Mat2)) = 0 := by
    rw [← mul_kronecker_mul, ← mul_kronecker_mul]
    rw [mul_one, one_mul]
    rcases hA with rfl | rfl
    · rw [hXvol, negTensor]
      exact neg_add_cancel _
    · rw [hZvol, negTensor]
      exact neg_add_cancel _
  refine ⟨?_, ?_, h2X, h2Z, ?_, ?_, ?_, ?_⟩
  · unfold site1X
    rw [← mul_kronecker_mul, h.1]
    simp
  · unfold site1Z
    rw [← mul_kronecker_mul, h.2.1]
    simp
  · exact hCross posX (Or.inl rfl) posX (Or.inl rfl)
  · exact hCross posX (Or.inl rfl) posZ (Or.inr rfl)
  · exact hCross posZ (Or.inr rfl) posX (Or.inl rfl)
  · exact hCross posZ (Or.inr rfl) posZ (Or.inr rfl)

/-- Single-site positive Clifford generators `posX` and `posZ` do not commute. -/
theorem posX_posZ_noncommute : posX * posZ ≠ posZ * posX := by
  intro h
  have h01 := congrArg (fun M => M 0 1) h
  norm_num [posX, posZ, Matrix.mul_apply, Fin.sum_univ_two] at h01

/-- Two-site generators `site1X` and `site1Z` do not commute in `Mat4`. -/
theorem site1X_site1Z_noncommute : site1X * site1Z ≠ site1Z * site1X := by
  intro h
  have h1 : (posX * posZ) ⊗ₖ (1 : Mat2) = (posZ * posX) ⊗ₖ (1 : Mat2) := by
    simpa [site1X, site1Z, ← mul_kronecker_mul] using h
  have h01 := congrArg (fun M => M (0, 0) (1, 0)) h1
  norm_num [Matrix.kroneckerMap_apply, posX, posZ, Matrix.mul_apply,
    Fin.sum_univ_two, Matrix.one_apply] at h01

/-! The split seed identities also hold over an arbitrary, possibly
noncommutative, coefficient ring.  This is a statement about explicit
`2 × 2` matrices; it does not assert a Clifford universal property over a
noncommutative base ring. -/
namespace NoncommutativeCoefficients

section

variable (R : Type*) [Ring R]

abbrev RingMat2 := Matrix (Fin 2) (Fin 2) R

/-- Realized split generators with entries in the central integer image. -/
def ePlus : RingMat2 R := !![0, 1; 1, 0]
def eMinus : RingMat2 R := !![0, -1; 1, 0]
def omegaVol : RingMat2 R := ePlus R * eMinus R

/-- The split matrix identities need only a ring, not commutative coefficients. -/
theorem cl11_relations_noncommutative :
    (ePlus R * ePlus R = 1) ∧
    (eMinus R * eMinus R = -1) ∧
    (ePlus R * eMinus R + eMinus R * ePlus R = 0) ∧
    (omegaVol R = !![1, 0; 0, -1]) ∧
    (omegaVol R * omegaVol R = 1) ∧
    (omegaVol R * ePlus R = -(ePlus R * omegaVol R)) ∧
    (omegaVol R * eMinus R = -(eMinus R * omegaVol R)) := by
  have h1 : ePlus R * ePlus R = 1 := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [ePlus, Matrix.mul_apply, Fin.sum_univ_two]
  have h2 : eMinus R * eMinus R = -1 := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [eMinus, Matrix.mul_apply, Fin.sum_univ_two]
  have h3 : ePlus R * eMinus R + eMinus R * ePlus R = 0 := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [ePlus, eMinus]
  have h4 : omegaVol R = !![1, 0; 0, -1] := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [omegaVol, ePlus, eMinus, Matrix.mul_apply, Fin.sum_univ_two]
  have h5 : omegaVol R * omegaVol R = 1 := by
    rw [h4]
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_two]
  have h6 : omegaVol R * ePlus R = -(ePlus R * omegaVol R) := by
    rw [h4]
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [ePlus, Matrix.mul_apply, Fin.sum_univ_two]
  have h7 : omegaVol R * eMinus R = -(eMinus R * omegaVol R) := by
    rw [h4]
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [eMinus, Matrix.mul_apply, Fin.sum_univ_two]
  exact ⟨h1, h2, h3, h4, h5, h6, h7⟩

end

/-- Over any nontrivial ring, `2 × 2` matrices do not commute. -/
theorem ringMat2_noncommute {R : Type*} [Ring R] [Nontrivial R] :
    ∃ A B : Matrix (Fin 2) (Fin 2) R, A * B ≠ B * A := by
  refine ⟨ePlus R, !![(1 : R), 0; 0, 0], ?_⟩
  intro h
  have h01 := congrArg (fun M => M 0 1) h
  simp [ePlus, Matrix.mul_apply, Fin.sum_univ_two] at h01

end NoncommutativeCoefficients

end InfoGeometry.Clifford.CliffordJordanWignerSignatureAudit
