/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import InfoGeometry.Algebra.ElementaryShearRoundtrip
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Linarith

/-!
# The unit shear roundtrip and the figure-eight homology matrix

The knot interpretation supplies the matrix A. The results below concern integral
change of basis, the real roots of the characteristic polynomial and their
normalization. No construction of knot complements is assumed in the proofs.
-/

namespace InfoGeometry.Algebra.ShearMonodromy

open Matrix Polynomial InfoGeometry.Algebra.ElementaryShearRoundtrip

def A : Matrix (Fin 2) (Fin 2) ℤ := !![1, 1; 1, 2]
def P : Matrix (Fin 2) (Fin 2) ℤ := !![1, 1; 0, 1]

theorem det_P : P.det = 1 := by
  norm_num [P, Matrix.det_fin_two]

theorem change_of_basis_noncommutes : A * P ≠ P * A := by
  intro he
  have he00 := congrArg (fun B : Matrix (Fin 2) (Fin 2) ℤ => B 0 0) he
  norm_num [A, P, Matrix.mul_apply, Fin.sum_univ_two] at he00

theorem intertwine :
    A * P = P * (roundtrip (1 : ℤ) 1 : Matrix (Fin 2) (Fin 2) ℤ) := by
  rw [coe_roundtrip]
  ext i j
  fin_cases i <;> fin_cases j <;> norm_num [A, P, Matrix.mul_apply, Fin.sum_univ_two]

theorem roundtrip_charpoly :
    (roundtrip (1 : ℤ) 1 : Matrix (Fin 2) (Fin 2) ℤ).charpoly =
      X ^ 2 - 3 * X + 1 := by
  rw [Matrix.charpoly_fin_two, trace_roundtrip, det_roundtrip]
  norm_num

theorem charpoly_A : A.charpoly =
    (roundtrip (1 : ℤ) 1 : Matrix (Fin 2) (Fin 2) ℤ).charpoly := by
  rw [roundtrip_charpoly, Matrix.charpoly_fin_two]
  norm_num [A, Matrix.trace, Fin.sum_univ_two, Matrix.det_fin_two]

noncomputable section

def larger : ℝ := (3 + Real.sqrt 5) / 2
def smaller : ℝ := (3 - Real.sqrt 5) / 2

theorem roots_sum : larger + smaller = 3 := by
  unfold larger smaller
  ring

theorem roots_mul : larger * smaller = 1 := by
  unfold larger smaller
  calc
    _ = (9 - Real.sqrt 5 ^ 2) / 4 := by ring
    _ = 1 := by rw [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 5)]; norm_num

theorem real_charpoly_eval (x : ℝ) :
    (A.charpoly.map (Int.castRingHom ℝ)).eval x = (x - larger) * (x - smaller) := by
  rw [charpoly_A, roundtrip_charpoly]
  calc
    _ = x ^ 2 - 3 * x + 1 := by simp
    _ = x ^ 2 - (larger + smaller) * x + larger * smaller := by rw [roots_sum, roots_mul]
    _ = _ := by ring

def probability : ℝ := larger / 3

theorem probability_mem : 0 < probability ∧ probability < 1 := by
  have hp : 0 < larger := by
    unfold larger
    linarith [Real.sqrt_nonneg (5 : ℝ)]
  have hm : 0 < smaller := by
    apply lt_of_not_ge
    intro hn
    have hb := mul_nonpos_of_nonneg_of_nonpos hp.le hn
    rw [roots_mul] at hb
    norm_num at hb
  unfold probability
  constructor <;> linarith [roots_sum]

theorem spectral_odds : probability / (1 - probability) = larger ^ 2 := by
  apply (div_eq_iff (sub_pos.mpr probability_mem.2).ne').2
  unfold probability
  rw [show 1 - larger / 3 = smaller / 3 by linarith [roots_sum]]
  calc
    larger / 3 = larger * (larger * smaller) / 3 := by rw [roots_mul, mul_one]
    _ = _ := by ring

theorem spectral_logit :
    Real.log (probability / (1 - probability)) = 2 * Real.log larger := by
  rw [spectral_odds, Real.log_pow]
  norm_num

end
end InfoGeometry.Algebra.ShearMonodromy
