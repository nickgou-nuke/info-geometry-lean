/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import Mathlib.Data.Matrix.Basic
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NoncommRing
set_option autoImplicit false

/-!
# Associative Riccati fields and the Peirce Jordan triple

This owner proves the finite algebraic KKT identities over an arbitrary
associative ring. It does not construct an analytic flow, a bounded domain, or
a Jordan triple structure on a non-associative Cayley--Dickson carrier.
-/

namespace InfoGeometry.Canonical.OperatorRiccatiJordanTripleBridge

open Matrix

@[reducible] def Block2 (A : Type*) := Matrix (Fin 2) (Fin 2) A

variable {A : Type*} [Ring A]

/-- The projective Riccati vector field associated with a block matrix. -/
def riccatiField (X : Block2 A) (z : A) : A :=
  X 0 1 + X 0 0 * z - z * X 1 1 - z * X 1 0 * z

/-- Its algebraic directional derivative. -/
def riccatiDerivative (X : Block2 A) (z v : A) : A :=
  X 0 0 * v - v * X 1 1 - v * X 1 0 * z - z * X 1 0 * v

/-- Vector-field bracket using `D R_X[R_Y] - D R_Y[R_X]`. -/
def riccatiFieldBracket (X Y : Block2 A) (z : A) : A :=
  riccatiDerivative X z (riccatiField Y z) -
    riccatiDerivative Y z (riccatiField X z)

/-- The Riccati vector-field assignment preserves matrix commutators with the
stated derivative-bracket convention, over any associative ring. -/
theorem riccatiFieldBracket_eq_matrix_commutator (X Y : Block2 A) (z : A) :
    riccatiFieldBracket X Y z = riccatiField (X * Y - Y * X) z := by
  simp only [riccatiFieldBracket, riccatiDerivative, riccatiField,
    Matrix.sub_apply, Matrix.mul_apply, Fin.sum_univ_two]
  noncomm_ring

/-- Upper Peirce root space. -/
def rootPlus (b : A) : Block2 A := !![(0 : A), b; 0, 0]

/-- Lower Peirce root space. -/
def rootMinus (c : A) : Block2 A := !![(0 : A), 0; c, 0]

/-- The associative Jordan triple product arising from the double Peirce
bracket. -/
def jordanTriple (b c d : A) : A := b * c * d + d * c * b

/-- The double bracket of opposite Peirce root spaces is exactly the Jordan
triple `b c d + d c b`. -/
theorem root_double_bracket_eq_jordanTriple (b c d : A) :
    let H := rootPlus b * rootMinus c - rootMinus c * rootPlus b
    H * rootPlus d - rootPlus d * H = rootPlus (jordanTriple b c d) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [rootPlus, rootMinus, jordanTriple]
  all_goals noncomm_ring

/-- Outer symmetry of this associative Jordan triple product. -/
theorem jordanTriple_outer_symm (b c d : A) :
    jordanTriple b c d = jordanTriple d c b := by
  simp [jordanTriple, add_comm]

private def orjMatA : Matrix (Fin 2) (Fin 2) ℤ :=
  Matrix.of fun i j => if i = 0 ∧ j = 0 then 1 else 0

private def orjMatB : Matrix (Fin 2) (Fin 2) ℤ :=
  Matrix.of fun i j => if i = 0 ∧ j = 1 then 1 else 0

theorem orjMat_noncomm : orjMatA * orjMatB ≠ orjMatB * orjMatA := by
  intro h
  have h01 := congr_fun (congr_fun h 0) 1
  simp [orjMatA, orjMatB, Matrix.mul_apply] at h01

theorem orjMatA_noncomm {A : Type*} [Ring A] [Nontrivial A] :
    ∃ a b : Matrix (Fin 2) (Fin 2) A, a * b ≠ b * a := by
  refine ⟨Matrix.of fun i j => if i = 0 ∧ j = 0 then 1 else 0,
    Matrix.of fun i j => if i = 0 ∧ j = 1 then 1 else 0, ?_⟩
  intro h
  have h01 := congr_fun (congr_fun h 0) 1
  simp [Matrix.mul_apply] at h01

end InfoGeometry.Canonical.OperatorRiccatiJordanTripleBridge
