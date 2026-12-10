/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import Mathlib.Algebra.Ring.Equiv
import Mathlib.Analysis.Complex.Basic
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Basic
import Mathlib.Tactic.NoncommRing

set_option autoImplicit false

noncomputable section

namespace InfoGeometry.Canonical.FullOperatorModularConjugation

/-- The group of invertible complex matrices acting by modular conjugation. -/
@[reducible] def InvertibleMatrixParameter (n : ℕ) :=
  Matrix.GeneralLinearGroup (Fin n) ℂ

namespace InvertibleMatrixParameter

variable {n : ℕ} (D : InvertibleMatrixParameter n)

theorem coe_inv_mul_coe :
    ((D⁻¹ : InvertibleMatrixParameter n) : Matrix (Fin n) (Fin n) ℂ) *
      (D : Matrix (Fin n) (Fin n) ℂ) = 1 := by
  simp

theorem coe_mul_inv_coe :
    (D : Matrix (Fin n) (Fin n) ℂ) *
      ((D⁻¹ : InvertibleMatrixParameter n) : Matrix (Fin n) (Fin n) ℂ) = 1 := by
  simp

/-- Inner conjugation by an invertible matrix, acting on the full matrix ring. -/
def modularOperator (X : Matrix (Fin n) (Fin n) ℂ) :
    Matrix (Fin n) (Fin n) ℂ :=
  (D : Matrix (Fin n) (Fin n) ℂ) * X *
    ((D⁻¹ : InvertibleMatrixParameter n) : Matrix (Fin n) (Fin n) ℂ)

theorem modularOperator_add (X Y : Matrix (Fin n) (Fin n) ℂ) :
    modularOperator D (X + Y) = modularOperator D X + modularOperator D Y := by
  dsimp [modularOperator]
  noncomm_ring

theorem modularOperator_zero :
    modularOperator D 0 = 0 := by
  simp [modularOperator]

theorem modularOperator_one :
    modularOperator D 1 = 1 := by
  dsimp [modularOperator]
  rw [mul_one, coe_mul_inv_coe]

theorem modularOperator_mul (X Y : Matrix (Fin n) (Fin n) ℂ) :
    modularOperator D (X * Y) = modularOperator D X * modularOperator D Y := by
  dsimp [modularOperator]
  calc
    (D : Matrix (Fin n) (Fin n) ℂ) * (X * Y) *
        ((D⁻¹ : InvertibleMatrixParameter n) : Matrix (Fin n) (Fin n) ℂ) =
        (D : Matrix (Fin n) (Fin n) ℂ) * X * 1 * Y *
          ((D⁻¹ : InvertibleMatrixParameter n) : Matrix (Fin n) (Fin n) ℂ) := by
          noncomm_ring
    _ = (D : Matrix (Fin n) (Fin n) ℂ) * X *
          (((D⁻¹ : InvertibleMatrixParameter n) : Matrix (Fin n) (Fin n) ℂ) *
            (D : Matrix (Fin n) (Fin n) ℂ)) * Y *
          ((D⁻¹ : InvertibleMatrixParameter n) : Matrix (Fin n) (Fin n) ℂ) := by
          rw [coe_inv_mul_coe]
    _ = ((D : Matrix (Fin n) (Fin n) ℂ) * X *
          ((D⁻¹ : InvertibleMatrixParameter n) : Matrix (Fin n) (Fin n) ℂ)) *
          ((D : Matrix (Fin n) (Fin n) ℂ) * Y *
            ((D⁻¹ : InvertibleMatrixParameter n) : Matrix (Fin n) (Fin n) ℂ)) := by
          noncomm_ring

theorem modularOperator_leftInverse (X : Matrix (Fin n) (Fin n) ℂ) :
    modularOperator D⁻¹ (modularOperator D X) = X := by
  simp [modularOperator, mul_assoc]

theorem modularOperator_rightInverse (X : Matrix (Fin n) (Fin n) ℂ) :
    modularOperator D (modularOperator D⁻¹ X) = X := by
  simp [modularOperator, mul_assoc]

/-- Conjugation by `D` is a ring equivalence, with conjugation by `D⁻¹` as
its inverse. The matrix entries need not commute with `D`. -/
def modularConjugationEquiv :
    Matrix (Fin n) (Fin n) ℂ ≃+* Matrix (Fin n) (Fin n) ℂ where
  toFun := modularOperator D
  invFun := modularOperator D⁻¹
  left_inv := modularOperator_leftInverse D
  right_inv := modularOperator_rightInverse D
  map_mul' := modularOperator_mul D
  map_add' := modularOperator_add D

theorem modularConjugationEquiv_map_one :
    modularConjugationEquiv D 1 = 1 :=
  modularOperator_one D

end InvertibleMatrixParameter

end InfoGeometry.Canonical.FullOperatorModularConjugation
