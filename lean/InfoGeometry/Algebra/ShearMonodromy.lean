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

end InfoGeometry.Algebra.ShearMonodromy
