/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import Mathlib.Data.Matrix.Block
import Mathlib.Tactic.Abel
import Mathlib.Tactic.NoncommRing
import InfoGeometry.Canonical.Drazin

set_option autoImplicit false

/-!
# Schur–Sylvester realization of an index-two Drazin split

For an upper triangular block operator `T = [[A, B], [0, C]]`, a solution
`X` of `A X - X C = B` determines the commuting core and radical projectors.
When `A` is invertible and `C² = 0`, the displayed block operator below is an
index-two Drazin inverse of `T`. This is a finite algebraic identity; it does
not construct a numerical Schur decomposition or a spectral ordering.
-/

namespace InfoGeometry.Algebraic.DrazinSchurSylvester

open Matrix

section BlockAlgebra

variable {R m n : Type*} [Ring R]
  [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]

local notation "BMat" => Matrix (m ⊕ n) (m ⊕ n) R

/-- An upper block-triangular operator with active block `A` and radical block `C`. -/
def transition (A : Matrix m m R) (B : Matrix m n R) (C : Matrix n n R) : BMat :=
  Matrix.fromBlocks A B 0 C

/-- Core projector associated with a Sylvester solution `X`. -/
def coreProjector (X : Matrix m n R) : BMat :=
  Matrix.fromBlocks 1 X 0 0

/-- Complementary radical projector associated with `X`. -/
def radicalProjector (X : Matrix m n R) : BMat :=
  Matrix.fromBlocks 0 (-X) 0 1

omit [Fintype m] [Fintype n] in
/-- The two block projectors sum to the identity. -/
theorem projectors_sum (X : Matrix m n R) :
    coreProjector X + radicalProjector X = (1 : BMat) := by
  simp [coreProjector, radicalProjector, Matrix.fromBlocks_add,
    Matrix.fromBlocks_one]

/-- The core and radical projectors are mutually annihilating in this order. -/
theorem core_mul_radical (X : Matrix m n R) :
    coreProjector X * radicalProjector X = 0 := by
  simp [coreProjector, radicalProjector, Matrix.fromBlocks_multiply]

/-- The core and radical projectors are mutually annihilating in the reverse order. -/
theorem radical_mul_core (X : Matrix m n R) :
    radicalProjector X * coreProjector X = 0 := by
  simp [coreProjector, radicalProjector, Matrix.fromBlocks_multiply]

omit [DecidableEq m] [DecidableEq n] in
/-- The Sylvester equation has the sign `A X - X C = B`. -/
theorem sylvester_rhs {A : Matrix m m R} {B : Matrix m n R}
    {C : Matrix n n R} {X : Matrix m n R}
    (hSyl : A * X - X * C = B) : B + X * C = A * X := by
  rw [← hSyl]
  abel

/-- The core projector is idempotent. -/
theorem core_idempotent (X : Matrix m n R) :
    coreProjector X * coreProjector X = coreProjector X := by
  simp [coreProjector, Matrix.fromBlocks_multiply]

/-- Multiplication by the transition on the core side. -/
theorem transition_mul_core (A : Matrix m m R) (B : Matrix m n R)
    (C : Matrix n n R) (X : Matrix m n R) :
    transition A B C * coreProjector X =
      Matrix.fromBlocks A (A * X) 0 0 := by
  simp [transition, coreProjector, Matrix.fromBlocks_multiply]

/-- Multiplication by the core projector on the transition side, using the
Sylvester equation to establish commutation. -/
theorem core_mul_transition (A : Matrix m m R) (B : Matrix m n R)
    (C : Matrix n n R) (X : Matrix m n R)
    (hSyl : A * X - X * C = B) :
    coreProjector X * transition A B C =
      Matrix.fromBlocks A (A * X) 0 0 := by
  calc
    coreProjector X * transition A B C =
        Matrix.fromBlocks A (B + X * C) 0 0 := by
          simp [coreProjector, transition, Matrix.fromBlocks_multiply]
    _ = Matrix.fromBlocks A (A * X) 0 0 := by
          rw [sylvester_rhs hSyl]

/-- The Drazin core projector commutes with the upper block transition. -/
theorem core_commutes_transition (A : Matrix m m R) (B : Matrix m n R)
    (C : Matrix n n R) (X : Matrix m n R)
    (hSyl : A * X - X * C = B) :
    transition A B C * coreProjector X =
      coreProjector X * transition A B C := by
  rw [transition_mul_core, core_mul_transition A B C X hSyl]

/-- The transition acting on the radical projector has the Sylvester-corrected
upper-right block `-X C`. -/
theorem transition_mul_radical (A : Matrix m m R) (B : Matrix m n R)
    (C : Matrix n n R) (X : Matrix m n R)
    (hSyl : A * X - X * C = B) :
    transition A B C * radicalProjector X =
      Matrix.fromBlocks 0 (-X * C) 0 C := by
  have htop : -(A * X) + B = -(X * C) := by
    rw [← hSyl]
    abel
  calc
    transition A B C * radicalProjector X =
        Matrix.fromBlocks 0 (-(A * X) + B) 0 C := by
          simp [transition, radicalProjector, Matrix.fromBlocks_multiply]
    _ = Matrix.fromBlocks 0 (-X * C) 0 C := by
          rw [htop, Matrix.neg_mul]

/-- The radical projector also commutes with the transition. -/
theorem radical_mul_transition (A : Matrix m m R) (B : Matrix m n R)
    (C : Matrix n n R) (X : Matrix m n R) :
    radicalProjector X * transition A B C =
      Matrix.fromBlocks 0 (-X * C) 0 C := by
  simp [radicalProjector, transition, Matrix.fromBlocks_multiply]

/-- The Sylvester solution makes the radical projector commute with the
transition operator. -/
theorem radical_commutes_transition (A : Matrix m m R) (B : Matrix m n R)
    (C : Matrix n n R) (X : Matrix m n R)
    (hSyl : A * X - X * C = B) :
    transition A B C * radicalProjector X =
      radicalProjector X * transition A B C := by
  rw [transition_mul_radical A B C X hSyl,
    radical_mul_transition A B C X]

/-- On a square-zero lower block, the transition annihilates its radical
component after one further application. -/
theorem transition_mul_transition_radical_eq_zero
    (A : Matrix m m R) (B : Matrix m n R) (C : Matrix n n R)
    (X : Matrix m n R) (hSyl : A * X - X * C = B)
    (hC2 : C * C = 0) :
    transition A B C * (transition A B C * radicalProjector X) = 0 := by
  have htop : -(A * (X * C)) + B * C = 0 := by
    rw [← hSyl]
    calc
      -(A * (X * C)) + (A * X - X * C) * C
          = -(A * (X * C)) + (A * X) * C - (X * C) * C := by
              rw [Matrix.sub_mul]
              abel
      _ = -(A * (X * C)) + A * (X * C) - X * (C * C) := by
            rw [Matrix.mul_assoc A X C, Matrix.mul_assoc X C C]
      _ = 0 := by rw [hC2, Matrix.mul_zero, sub_zero]; abel
  rw [transition_mul_radical A B C X hSyl]
  simp [transition, Matrix.fromBlocks_multiply, htop, hC2]

/-- The transition squared kills the radical projector. -/
theorem transition_sq_mul_radical_eq_zero
    (A : Matrix m m R) (B : Matrix m n R) (C : Matrix n n R)
    (X : Matrix m n R) (hSyl : A * X - X * C = B)
    (hC2 : C * C = 0) :
    transition A B C ^ 2 * radicalProjector X = 0 := by
  calc
    transition A B C ^ 2 * radicalProjector X =
        transition A B C * (transition A B C * radicalProjector X) := by
          simp [pow_two, Matrix.mul_assoc]
    _ = 0 := transition_mul_transition_radical_eq_zero A B C X hSyl hC2

end BlockAlgebra

section DrazinRealization

variable {R m n : Type*} [Ring R]
  [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]

local notation "BMat" => Matrix (m ⊕ n) (m ⊕ n) R

/-- Block Drazin inverse for an invertible active block and a square-zero
radical block. -/
def drazinBlock (Ainv : Matrix m m R) (X : Matrix m n R) : BMat :=
  Matrix.fromBlocks Ainv (Ainv * X) 0 0

/-- The block Drazin inverse multiplied on the right by the transition is the
core projection. -/
theorem drazinBlock_mul_transition
    (A : Matrix m m R) (B : Matrix m n R) (C : Matrix n n R)
    (X : Matrix m n R) (Ainv : Matrix m m R)
    (hSyl : A * X - X * C = B)
    (hAinv : Ainv * A = 1) :
    drazinBlock Ainv X * transition A B C = coreProjector X := by
  calc
    drazinBlock Ainv X * transition A B C =
        Matrix.fromBlocks 1 (Ainv * B + (Ainv * X) * C) 0 0 := by
          simp [drazinBlock, transition, Matrix.fromBlocks_multiply,
            hAinv]
    _ = Matrix.fromBlocks 1 (Ainv * B + Ainv * (X * C)) 0 0 := by
          congr 1
          rw [Matrix.mul_assoc]
    _ = Matrix.fromBlocks 1 (Ainv * (B + X * C)) 0 0 := by
          congr 1
          rw [Matrix.mul_add]
    _ = Matrix.fromBlocks 1 (Ainv * (A * X)) 0 0 := by
          rw [sylvester_rhs hSyl]
    _ = coreProjector X := by
          congr 1
          rw [← Matrix.mul_assoc, hAinv, Matrix.one_mul]

/-- The transition multiplied by the block Drazin inverse is the core
projection. -/
theorem transition_mul_drazinBlock
    (A : Matrix m m R) (B : Matrix m n R) (C : Matrix n n R)
    (X : Matrix m n R) (Ainv : Matrix m m R)
    (hAAinv : A * Ainv = 1) :
    transition A B C * drazinBlock Ainv X = coreProjector X := by
  calc
    transition A B C * drazinBlock Ainv X =
        Matrix.fromBlocks (A * Ainv) (A * (Ainv * X)) 0 0 := by
          simp [transition, drazinBlock, Matrix.fromBlocks_multiply]
    _ = coreProjector X := by
          unfold coreProjector
          congr 1
          rw [← Matrix.mul_assoc, hAAinv, Matrix.one_mul]

/-- Left multiplication of the core projection fixes the block Drazin inverse. -/
theorem coreProjector_mul_drazinBlock
    (X : Matrix m n R) (Ainv : Matrix m m R) :
    coreProjector X * drazinBlock Ainv X = drazinBlock Ainv X := by
  simp [coreProjector, drazinBlock, Matrix.fromBlocks_multiply]

/-- The block formula is an index-two Drazin inverse when the active block has
both-sided inverse `Ainv`, the Sylvester equation holds, and `C² = 0`. -/
theorem drazinBlock_isDrazinInverse
    (A : Matrix m m R) (B : Matrix m n R) (C : Matrix n n R)
    (X : Matrix m n R) (Ainv : Matrix m m R)
    (hSyl : A * X - X * C = B)
    (hAinv : Ainv * A = 1) (hAAinv : A * Ainv = 1)
    (hC2 : C * C = 0) :
    InfoGeometry.Canonical.Drazin.IsDrazinInverse
      (transition A B C) (drazinBlock Ainv X) 2 := by
  refine InfoGeometry.Canonical.Drazin.IsDrazinInverse.mk ?_ ?_ ?_
  · rw [transition_mul_drazinBlock A B C X Ainv hAAinv,
      drazinBlock_mul_transition A B C X Ainv hSyl hAinv]
  · calc
      drazinBlock Ainv X * transition A B C * drazinBlock Ainv X
          = coreProjector X * drazinBlock Ainv X := by
              rw [drazinBlock_mul_transition A B C X Ainv hSyl hAinv]
      _ = drazinBlock Ainv X := coreProjector_mul_drazinBlock X Ainv
  · have hT2Q : transition A B C ^ 2 * radicalProjector X = 0 :=
      transition_sq_mul_radical_eq_zero A B C X hSyl hC2
    have hT2P : transition A B C ^ 2 * coreProjector X = transition A B C ^ 2 := by
      calc
        transition A B C ^ 2 * coreProjector X =
            transition A B C ^ 2 * coreProjector X +
              transition A B C ^ 2 * radicalProjector X := by rw [hT2Q, add_zero]
        _ = transition A B C ^ 2 := by
            rw [← Matrix.mul_add, projectors_sum, Matrix.mul_one]
    calc
      transition A B C ^ (2 + 1) * drazinBlock Ainv X =
          transition A B C ^ 2 *
            (transition A B C * drazinBlock Ainv X) := by
              rw [pow_succ]
              noncomm_ring
      _ = transition A B C ^ 2 * coreProjector X := by
            rw [transition_mul_drazinBlock A B C X Ainv hAAinv]
      _ = transition A B C ^ 2 := hT2P

end DrazinRealization

end InfoGeometry.Algebraic.DrazinSchurSylvester
