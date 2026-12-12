/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import InfoGeometry.Core.PeirceCompressionDefect
import Mathlib.Data.Matrix.Basic
import Mathlib.Tactic

/-!
# Cartan Cylinder Walk, Channel Averaging Loss, and Second-Order Return

Formalizes the binary two-state `{X, Z}` module, reversible cylinder branching
`{0, 1}^{n+1} ≃ {0, 1}^n × {0, 1}`, Cartan projectors `P₊ = (I + X)/2` and
`P₋ = (I - X)/2`, averaging information loss under `P₊` alone versus injective
joint recovery `ψ = P₊ ψ + P₋ ψ`, and second-order odd-sector return
`P₊ Z (I - P₊) Z P₊ = P₊` via `PeirceCompressionDefect.compression_mul_defect`.
-/

namespace InfoGeometry.Canonical.CartanCylinderWalk

open Matrix
open InfoGeometry.Core.PeirceCompressionDefect

set_option autoImplicit false

/-- Bit-flip / branch-exchange involution `X`. -/
def pauliX : Matrix (Fin 2) (Fin 2) ℝ :=
  !![0, 1; 1, 0]

/-- Grading / relative-phase involution `Z`. -/
def pauliZ : Matrix (Fin 2) (Fin 2) ℝ :=
  !![1, 0; 0, -1]

theorem pauliX_sq : pauliX * pauliX = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [pauliX, Matrix.mul_apply]

theorem pauliZ_sq : pauliZ * pauliZ = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [pauliZ, Matrix.mul_apply]

theorem pauliX_mul_pauliZ : pauliX * pauliZ = -(pauliZ * pauliX) := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [pauliX, pauliZ, Matrix.mul_apply]

theorem pauliX_mul_pauliZ_ne_comm : pauliX * pauliZ ≠ pauliZ * pauliX := by
  intro h
  have h01 := congrFun (congrFun h 0) 1
  simp [pauliX, pauliZ, Matrix.mul_apply, Fin.sum_univ_two] at h01
  norm_num at h01

/-- Reversible branching equivalence `{0, 1}^{n+1} ≃ {0, 1}^n × {0, 1}`. -/
def branchEquiv (n : ℕ) : (Fin (n + 1) → Bool) ≃ (Fin n → Bool) × Bool where
  toFun w := (fun i => w i.castSucc, w (Fin.last n))
  invFun p := Fin.snoc p.1 p.2
  left_inv w := by
    ext k
    refine Fin.lastCases ?_ ?_ k
    · simp
    · intro i
      simp
  right_inv p := by
    ext
    · simp
    · simp

/-- Symmetric Cartan projector `P₊ = (I + X) / 2`. -/
noncomputable def projPlus : Matrix (Fin 2) (Fin 2) ℝ :=
  (1 / 2 : ℝ) • (1 + pauliX)

/-- Antisymmetric Cartan projector `P₋ = (I - X) / 2`. -/
noncomputable def projMinus : Matrix (Fin 2) (Fin 2) ℝ :=
  (1 / 2 : ℝ) • (1 - pauliX)

theorem projPlus_sq : projPlus * projPlus = projPlus := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [projPlus, pauliX, Matrix.mul_apply] <;> norm_num

theorem projMinus_sq : projMinus * projMinus = projMinus := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [projMinus, pauliX, Matrix.mul_apply] <;> norm_num

theorem projPlus_mul_projMinus : projPlus * projMinus = 0 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [projPlus, projMinus, pauliX, Matrix.mul_apply]

theorem projMinus_mul_projPlus : projMinus * projPlus = 0 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [projPlus, projMinus, pauliX, Matrix.mul_apply]

theorem projPlus_add_projMinus : projPlus + projMinus = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [projPlus, projMinus, pauliX] <;> norm_num

theorem one_sub_projPlus : 1 - projPlus = projMinus := by
  rw [← projPlus_add_projMinus]
  abel

theorem projPlus_averaging_loss :
    projPlus.mulVec ![1, 0] = ![1 / 2, 1 / 2] ∧
      projPlus.mulVec ![0, 1] = ![1 / 2, 1 / 2] ∧
      projPlus.mulVec ![1, 0] = projPlus.mulVec ![0, 1] := by
  have h1 : projPlus.mulVec ![1, 0] = ![1 / 2, 1 / 2] := by
    ext i
    fin_cases i <;> simp [projPlus, pauliX, Matrix.mulVec, dotProduct]
  have h2 : projPlus.mulVec ![0, 1] = ![1 / 2, 1 / 2] := by
    ext i
    fin_cases i <;> simp [projPlus, pauliX, Matrix.mulVec, dotProduct]
  exact ⟨h1, h2, h1.trans h2.symm⟩

theorem joint_channel_reconstruction (ψ : Fin 2 → ℝ) :
    ψ = projPlus.mulVec ψ + projMinus.mulVec ψ := by
  rw [← Matrix.add_mulVec, projPlus_add_projMinus, Matrix.one_mulVec]

theorem projPlus_pauliZ_projPlus :
    projPlus * pauliZ * projPlus = 0 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [projPlus, pauliX, pauliZ, Matrix.mul_apply, Fin.sum_univ_two]

theorem projPlus_pauliZ_return :
    projPlus * pauliZ * (1 - projPlus) * pauliZ * projPlus = projPlus := by
  have hdef := compression_mul_defect projPlus pauliZ pauliZ projPlus_sq
  rw [projPlus_pauliZ_projPlus, mul_zero, sub_zero] at hdef
  have hsq : projPlus * (pauliZ * pauliZ) * projPlus = projPlus := by
    rw [pauliZ_sq, mul_one, projPlus_sq]
  simpa [mul_assoc] using hdef.symm.trans hsq

theorem projPlus_pauliZ_defect :
    projPlus * (pauliZ * pauliZ) * projPlus -
      (projPlus * pauliZ * projPlus) * (projPlus * pauliZ * projPlus) = projPlus := by
  rw [compression_mul_defect projPlus pauliZ pauliZ projPlus_sq]
  simpa [mul_assoc] using projPlus_pauliZ_return

end InfoGeometry.Canonical.CartanCylinderWalk
