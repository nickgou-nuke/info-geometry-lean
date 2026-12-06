/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import Mathlib.Data.Matrix.Basic
import Mathlib.Tactic

set_option autoImplicit false

namespace Omega.Zeta

/-- Upper unipotent elementary matrix `[[1,n],[0,1]]`. -/
def sl2GeneratorR (n : ℕ) : Matrix (Fin 2) (Fin 2) ℤ := fun i j =>
  if i = 0 then if j = 0 then 1 else if j = 1 then (n : ℤ) else 0
  else if j = 0 then 0 else if j = 1 then 1 else 0

/-- Lower unipotent elementary matrix `[[1,0],[1,1]]`. -/
def sl2GeneratorL : Matrix (Fin 2) (Fin 2) ℤ := fun i j =>
  if i = 0 then if j = 0 then 1 else 0
  else if j = 0 then 1 else if j = 1 then 1 else 0

/-- The upper elementary generator has determinant one. -/
theorem sl2GeneratorR_det (n : ℕ) : Matrix.det (sl2GeneratorR n) = 1 := by
  simp [sl2GeneratorR, Matrix.det_fin_two]

/-- The lower elementary generator has determinant one. -/
theorem sl2GeneratorL_det : Matrix.det sl2GeneratorL = 1 := by
  simp [sl2GeneratorL, Matrix.det_fin_two]

/-- The matrix represented by a finite coefficient word.  Each coefficient is
used: the recursion appends the lower generator and then the corresponding
upper generator. -/
def sl2WordMatrix : (T : ℕ) → (Fin T → ℕ) → Matrix (Fin 2) (Fin 2) ℤ
  | 0, _ => 1
  | n + 1, a =>
      sl2WordMatrix n (fun i => a i.castSucc) * sl2GeneratorL *
        sl2GeneratorR (a (Fin.last n))

/-- Every finite word in these elementary generators has determinant one. -/
theorem sl2WordMatrix_det (T : ℕ) (a : Fin T → ℕ) :
    Matrix.det (sl2WordMatrix T a) = 1 := by
  induction T with
  | zero => simp [sl2WordMatrix]
  | succ n ih =>
      rw [sl2WordMatrix, Matrix.det_mul, Matrix.det_mul, ih,
        sl2GeneratorL_det, sl2GeneratorR_det]
      ring

/-- At length one, the upper-right entry records the supplied coefficient.
This witnesses that the word model depends on its input data. -/
theorem sl2WordMatrix_one_upperRight (a : Fin 1 → ℕ) :
    (sl2WordMatrix 1 a) 0 1 = (a 0 : ℤ) := by
  simp [sl2WordMatrix, sl2GeneratorL, sl2GeneratorR, Matrix.mul_apply,
    Fin.sum_univ_two]

end Omega.Zeta
