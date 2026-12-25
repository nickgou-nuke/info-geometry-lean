/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import Mathlib.Tactic
import InfoGeometry.Algebra.ElementaryShearRoundtrip
import InfoGeometry.Arithmetic.PrimeParityLogit
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff

/-!
# Integral Shear Monodromy, Figure-Eight Knot Class, and Spectral Logit

Connects the unit-parameter shear roundtrip matrix from
`ElementaryShearRoundtrip` (`M = !![0, -1; 1, 3]`) with the integral
homological monodromy matrix `A = !![1, 1; 1, 2]` (SL(2, ℤ) conjugacy),
computes its characteristic polynomial `T^2 - 3 T + 1`, and proves the
spectral logit identity `logit ((3 + √5)/6) = 2 * log ((3 + √5)/2)`.
-/

noncomputable section

namespace InfoGeometry.Algebra.ShearMonodromy

open InfoGeometry.Algebra.ElementaryShearRoundtrip
open InfoGeometry.Arithmetic.PrimeParityLogit

/-- Unit-parameter shear commutator `M = !![0, -1; 1, 3]`. -/
def shearM : Matrix (Fin 2) (Fin 2) ℤ :=
  !![0, -1; 1, 3]

/-- Integral torus/figure-eight monodromy representative `A = !![1, 1; 1, 2]`. -/
def figEightA : Matrix (Fin 2) (Fin 2) ℤ :=
  !![1, 1; 1, 2]

/-- Unimodular conjugating shear `P = !![1, 1; 0, 1]`. -/
def conjP : Matrix (Fin 2) (Fin 2) ℤ :=
  !![1, 1; 0, 1]

/-- Compatibility name for the integral figure-eight homology matrix. -/
abbrev A : Matrix (Fin 2) (Fin 2) ℤ := figEightA

/-- Compatibility name for the unimodular change-of-basis shear. -/
abbrev P : Matrix (Fin 2) (Fin 2) ℤ := conjP

theorem shearM_eq_roundtrip :
    shearM = (roundtrip (1 : ℤ) 1 : Matrix (Fin 2) (Fin 2) ℤ) := by
  rw [coe_roundtrip]
  ext i j
  fin_cases i <;> fin_cases j <;> norm_num [shearM]

theorem det_conjP : conjP.det = 1 := by
  rw [Matrix.det_fin_two]
  norm_num [conjP]

theorem det_shearM : shearM.det = 1 := by
  rw [Matrix.det_fin_two]
  norm_num [shearM]

theorem trace_shearM : shearM.trace = 3 := by
  simp [Matrix.trace, Fin.sum_univ_two, shearM]

theorem figEightA_mul_conjP : figEightA * conjP = conjP * shearM := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [figEightA, conjP, shearM, Matrix.mul_apply, Fin.sum_univ_two]

theorem charpoly_shearM :
    shearM.charpoly = Polynomial.X ^ 2 - Polynomial.C 3 * Polynomial.X + 1 := by
  rw [Matrix.charpoly_fin_two, trace_shearM, det_shearM, map_one]

theorem det_P : P.det = 1 := det_conjP

theorem change_of_basis_noncommutes : A * P ≠ P * A := by
  intro h
  have h00 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℤ => M 0 0) h
  norm_num [A, P, figEightA, conjP, Matrix.mul_apply, Fin.sum_univ_two] at h00

theorem intertwine :
    A * P = P * (roundtrip (1 : ℤ) 1 : Matrix (Fin 2) (Fin 2) ℤ) := by
  change figEightA * conjP = conjP * (roundtrip (1 : ℤ) 1)
  rw [← shearM_eq_roundtrip]
  exact figEightA_mul_conjP

theorem roundtrip_charpoly :
    (roundtrip (1 : ℤ) 1 : Matrix (Fin 2) (Fin 2) ℤ).charpoly =
      Polynomial.X ^ 2 - 3 * Polynomial.X + 1 := by
  rw [← shearM_eq_roundtrip, charpoly_shearM]
  norm_num

theorem charpoly_A : A.charpoly =
    (roundtrip (1 : ℤ) 1 : Matrix (Fin 2) (Fin 2) ℤ).charpoly := by
  rw [roundtrip_charpoly, Matrix.charpoly_fin_two]
  norm_num [A, figEightA, Matrix.trace, Fin.sum_univ_two, Matrix.det_fin_two]

/-- Larger eigenvalue `(3 + √5) / 2` of `T^2 - 3 T + 1`. -/
def lambdaPlus : ℝ :=
  (3 + Real.sqrt 5) / 2

/-- Smaller eigenvalue `(3 - √5) / 2` of `T^2 - 3 T + 1`. -/
def lambdaMinus : ℝ :=
  (3 - Real.sqrt 5) / 2

theorem lambdaPlus_pos : 0 < lambdaPlus := by
  dsimp [lambdaPlus]
  positivity

theorem lambdaPlus_add_lambdaMinus : lambdaPlus + lambdaMinus = 3 := by
  dsimp [lambdaPlus, lambdaMinus]
  ring

theorem lambdaPlus_mul_lambdaMinus : lambdaPlus * lambdaMinus = 1 := by
  dsimp [lambdaPlus, lambdaMinus]
  nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 5 by norm_num)]

theorem lambdaPlus_sq : lambdaPlus ^ 2 = 3 * lambdaPlus - 1 := by
  dsimp [lambdaPlus]
  nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 5 by norm_num)]

theorem lambdaMinus_sq : lambdaMinus ^ 2 = 3 * lambdaMinus - 1 := by
  dsimp [lambdaMinus]
  nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 5 by norm_num)]

theorem lambdaMinus_eq_inv_lambdaPlus : lambdaMinus = lambdaPlus⁻¹ := by
  exact eq_inv_of_mul_eq_one_right lambdaPlus_mul_lambdaMinus

theorem spectral_centered : 2 * (lambdaPlus / 3) - 1 = Real.sqrt 5 / 3 := by
  dsimp [lambdaPlus]
  ring

/-- Spectral logit identity: `logit (λ₊ / 3) = 2 * log λ₊`. -/
theorem spectral_logit : logit (lambdaPlus / 3) = 2 * Real.log lambdaPlus := by
  have h1 : 1 - lambdaPlus / 3 = lambdaMinus / 3 := by
    linarith [lambdaPlus_add_lambdaMinus]
  rw [logit, h1, div_div_div_cancel_right₀ (by norm_num : (3 : ℝ) ≠ 0),
    lambdaMinus_eq_inv_lambdaPlus, div_inv_eq_mul, ← sq,
    Real.log_pow, Nat.cast_ofNat]

/-- Historical name for the larger characteristic root. -/
abbrev larger : ℝ := lambdaPlus

/-- Historical name for the smaller characteristic root. -/
abbrev smaller : ℝ := lambdaMinus

theorem roots_sum : larger + smaller = 3 := lambdaPlus_add_lambdaMinus

theorem roots_mul : larger * smaller = 1 := lambdaPlus_mul_lambdaMinus

theorem real_charpoly_eval (x : ℝ) :
    (A.charpoly.map (Int.castRingHom ℝ)).eval x = (x - larger) * (x - smaller) := by
  rw [charpoly_A, roundtrip_charpoly]
  calc
    _ = x ^ 2 - 3 * x + 1 := by simp
    _ = x ^ 2 - (larger + smaller) * x + larger * smaller := by
      rw [roots_sum, roots_mul]
    _ = _ := by ring

/-- Compatibility name for the normalized larger-root probability. -/
abbrev probability : ℝ := lambdaPlus / 3

theorem probability_mem : 0 < probability ∧ probability < 1 := by
  have hp : 0 < lambdaPlus := lambdaPlus_pos
  have hm : 0 < lambdaMinus := by
    have hprod : 0 < lambdaPlus * lambdaMinus := by rw [lambdaPlus_mul_lambdaMinus]; norm_num
    exact (mul_pos_iff_of_pos_left hp).mp hprod
  unfold probability
  constructor <;> linarith [lambdaPlus_add_lambdaMinus]

theorem spectral_odds : probability / (1 - probability) = larger ^ 2 := by
  apply (div_eq_iff (sub_pos.mpr probability_mem.2).ne').2
  unfold probability larger
  rw [show 1 - lambdaPlus / 3 = lambdaMinus / 3 by
    linarith [lambdaPlus_add_lambdaMinus]]
  calc
    lambdaPlus / 3 = lambdaPlus * (lambdaPlus * lambdaMinus) / 3 := by
      rw [lambdaPlus_mul_lambdaMinus, mul_one]
    _ = _ := by ring

/-- The odds identity expressed directly with the real logarithm. -/
theorem spectral_logit_real :
    Real.log (probability / (1 - probability)) = 2 * Real.log larger := by
  change logit (lambdaPlus / 3) = 2 * Real.log lambdaPlus
  exact spectral_logit

/-- Compatibility spelling for the repository's `PrimeParityLogit.logit` API. -/
theorem spectral_logit_lambdaPlus :
    logit (lambdaPlus / 3) = 2 * Real.log lambdaPlus :=
  spectral_logit

end InfoGeometry.Algebra.ShearMonodromy
