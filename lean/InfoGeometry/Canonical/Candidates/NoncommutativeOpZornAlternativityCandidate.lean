/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import InfoGeometry.Canonical.AlbertCayleyDickson
set_option autoImplicit false

/-!
# Candidate: a concrete noncommutative coefficient obstruction for operator Zorn

The operator-valued Zorn product in `AlbertCayleyDickson` uses
`OpVec3.skewCross`, not the naive cross product.  Consequently the proposed
self-cross calculation is not the product used by `OpZornMatrix`.  This
candidate gives a checked-coordinate target for the actual carrier: its
associator has a nonzero `(a)` coefficient over `M₂(ℤ)`.
-/

namespace InfoGeometry.Canonical.Candidates.NoncommutativeOpZornAlternativity

open InfoGeometry.Canonical.AlbertCayleyDickson.SplitQuaternion

local notation "Mat2Z" => Matrix (Fin 2) (Fin 2) ℤ

def e11 : Mat2Z := Matrix.single 0 0 1
def e12 : Mat2Z := Matrix.single 0 1 1

def upperX : OpVec3 Mat2Z := ⟨e11, e12, 0⟩
def upperZ : OpVec3 Mat2Z := ⟨0, 0, 1⟩

def X : OpZornMatrix Mat2Z := ⟨0, upperX, 0, 0⟩
def Z : OpZornMatrix Mat2Z := ⟨0, upperZ, 0, 0⟩

theorem e11_mul_e12 : e11 * e12 = e12 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [e11, e12, Matrix.mul_apply, Fin.sum_univ_two]

theorem e12_mul_e11 : e12 * e11 = 0 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [e11, e12, Matrix.mul_apply, Fin.sum_univ_two]

theorem opAssociator_X_X_Z_a : (opAssociator X X Z).a = (2 : ℤ) • e12 := by
  simp [X, Z, upperX, upperZ,
    opAssociator, OpZornMatrix.mul_a, OpZornMatrix.mul_v, OpZornMatrix.mul_w,
    OpVec3.dot, OpVec3.skewCross, OpVec3.naiveCross,
    OpVec3.leftScale, OpVec3.rightScale, e11, e12]
  ext i j
  fin_cases i <;> fin_cases j <;> norm_num [e12]

theorem two_e12_ne_zero : (2 : ℤ) • e12 ≠ 0 := by
  intro h
  have h01 := congrArg (fun M : Mat2Z => M 0 1) h
  norm_num [e12] at h01

theorem opAssociator_X_X_Z_ne_zero : opAssociator X X Z ≠ 0 := by
  intro h
  have ha := congrArg OpZornMatrix.a h
  rw [opAssociator_X_X_Z_a] at ha
  exact two_e12_ne_zero (by simpa [two_smul] using ha)

/-- The actual skew-cross operator Zorn algebra fails left alternativity for
these noncommuting `M₂(ℤ)` coefficients.  The coefficient is `2 e₁₂`; the
naive-cross commutator formula in the prompt does not apply to this carrier. -/
theorem not_left_alternative_witness : opAssociator X X Z ≠ 0 :=
  opAssociator_X_X_Z_ne_zero

end InfoGeometry.Canonical.Candidates.NoncommutativeOpZornAlternativity
