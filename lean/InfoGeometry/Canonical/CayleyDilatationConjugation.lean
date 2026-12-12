/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import Mathlib.Basic.Complex.Basic
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Tactic

/-!
# Explicit Cayley Conjugation Mapping Non-Compact Dilatation to Compact U(1)

Constructs the concrete unitary Cayley conjugation matrix `cayleyUnitary` sending
the non-compact `so(1,1)` / `p`-sector dilatation generator `dilatationGen = diag(1, -1)`
into `i • compactU1Gen` in `k`, proves the Cartan involution `θ(A) = -Aᵀ` flips parity
between `dilatationGen` (`θ = -1`) and `compactU1Gen` (`θ = +1`), and proves exact
`2π` periodicity of the compactified one-parameter `U(1)` flow `expPhase`.
-/

namespace InfoGeometry.Canonical.CayleyDilatationConjugation

open scoped Matrix

set_option autoImplicit false

/-- Non-compact Cartan-odd dilatation generator `diag(1, -1)`. -/
def dilatationGen : Matrix (Fin 2) (Fin 2) ℂ :=
  !![1, 0; 0, -1]

/-- Compact `so(2) ≃ u(1)` generator `!![0, -1; 1, 0]`. -/
def compactU1Gen : Matrix (Fin 2) (Fin 2) ℂ :=
  !![0, -1; 1, 0]

/-- Unitary Cayley matrix conjugating `dilatationGen` into `i • compactU1Gen`. -/
noncomputable def cayleyUnitary : Matrix (Fin 2) (Fin 2) ℂ :=
  ((Real.sqrt 2 : ℂ)⁻¹) • !![1, 1; Complex.I, -Complex.I]

theorem dilatationGen_sq : dilatationGen * dilatationGen = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [dilatationGen]

theorem compactU1Gen_sq : compactU1Gen * compactU1Gen = -1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [compactU1Gen]

theorem dilatationGen_mul_compactU1Gen_ne_comm :
    dilatationGen * compactU1Gen ≠ compactU1Gen * dilatationGen := by
  intro h
  have h01 := congrFun (congrFun h 0) 1
  simp [dilatationGen, compactU1Gen, Matrix.mul_apply, Fin.sum_univ_two] at h01
  norm_num at h01

private theorem sqrt2_mul_sqrt2_complex : (Real.sqrt 2 : ℂ) * (Real.sqrt 2 : ℂ) = 2 := by
  norm_cast
  exact Real.mul_self_sqrt (by norm_num)

theorem cayleyUnitary_conjTranspose_mul :
    cayleyUnitary.conjTranspose * cayleyUnitary = 1 := by
  rw [cayleyUnitary, Matrix.conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul]
  have hstar : star ((Real.sqrt 2 : ℂ)⁻¹) = (Real.sqrt 2 : ℂ)⁻¹ := by simp
  have hhalf : (Real.sqrt 2 : ℂ)⁻¹ * (Real.sqrt 2 : ℂ)⁻¹ = (2 : ℂ)⁻¹ := by
    rw [← mul_inv, sqrt2_mul_sqrt2_complex]
  rw [hstar, hhalf]
  ext i j
  fin_cases i <;> fin_cases j <;> apply Complex.ext <;>
    simp [Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_two] <;> ring

theorem cayleyUnitary_mul_conjTranspose :
    cayleyUnitary * cayleyUnitary.conjTranspose = 1 := by
  rw [cayleyUnitary, Matrix.conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul]
  have hstar : star ((Real.sqrt 2 : ℂ)⁻¹) = (Real.sqrt 2 : ℂ)⁻¹ := by simp
  have hhalf : (Real.sqrt 2 : ℂ)⁻¹ * (Real.sqrt 2 : ℂ)⁻¹ = (2 : ℂ)⁻¹ := by
    rw [← mul_inv, sqrt2_mul_sqrt2_complex]
  rw [hstar, hhalf]
  ext i j
  fin_cases i <;> fin_cases j <;> apply Complex.ext <;>
    simp [Matrix.vecMul, dotProduct, Matrix.conjTranspose_apply, Fin.sum_univ_two] <;> ring

/-- **Cayley Conjugation:** `Ad_C(D) = i J` trades non-compact dilatation `D` for compact `U(1)`. -/
theorem cayley_conj_dilatation :
    cayleyUnitary * dilatationGen * cayleyUnitary.conjTranspose =
      Complex.I • compactU1Gen := by
  simp only [cayleyUnitary, Matrix.conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul]
  have hstar : star ((Real.sqrt 2 : ℂ)⁻¹) = (Real.sqrt 2 : ℂ)⁻¹ := by simp
  have hhalf : (Real.sqrt 2 : ℂ)⁻¹ * (Real.sqrt 2 : ℂ)⁻¹ = (2 : ℂ)⁻¹ := by
    rw [← mul_inv, sqrt2_mul_sqrt2_complex]
  rw [hstar, hhalf]
  ext i j
  fin_cases i <;> fin_cases j <;> apply Complex.ext <;>
    simp [Matrix.vecMul, dotProduct, Matrix.conjTranspose_apply, Fin.sum_univ_two,
      dilatationGen, compactU1Gen]
  all_goals norm_num

theorem cayley_inv_conj_compactU1 :
    cayleyUnitary.conjTranspose * (Complex.I • compactU1Gen) * cayleyUnitary =
      dilatationGen := by
  calc
    cayleyUnitary.conjTranspose * (Complex.I • compactU1Gen) * cayleyUnitary
      = cayleyUnitary.conjTranspose *
          (cayleyUnitary * dilatationGen * cayleyUnitary.conjTranspose) * cayleyUnitary := by
          rw [cayley_conj_dilatation]
    _ = (cayleyUnitary.conjTranspose * cayleyUnitary) * dilatationGen *
          (cayleyUnitary.conjTranspose * cayleyUnitary) := by
          simp only [mul_assoc]
    _ = dilatationGen := by
          rw [cayleyUnitary_conjTranspose_mul, one_mul, mul_one]

/-- Cartan involution `θ(A) = -Aᵀ` on `2×2` matrices. -/
def cartanTheta (A : Matrix (Fin 2) (Fin 2) ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  -Aᵀ

theorem cartanTheta_involutive (A : Matrix (Fin 2) (Fin 2) ℂ) :
    cartanTheta (cartanTheta A) = A := by
  simp [cartanTheta]

theorem cartanTheta_dilatationGen :
    cartanTheta dilatationGen = -dilatationGen := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [cartanTheta, dilatationGen]

theorem cartanTheta_compactU1Gen :
    cartanTheta compactU1Gen = compactU1Gen := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [cartanTheta, compactU1Gen]

/-- Non-compact one-parameter dilatation boost `cosh(t) I + sinh(t) D`. -/
noncomputable def expBoost (t : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  (Real.cosh t : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) +
    (Real.sinh t : ℂ) • dilatationGen

/-- Compact `U(1)` rotation circle `cos(φ) I + sin(φ) J`. -/
noncomputable def expPhase (φ : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  (Real.cos φ : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) +
    (Real.sin φ : ℂ) • compactU1Gen

theorem expBoost_add (s t : ℝ) :
    expBoost (s + t) = expBoost s * expBoost t := by
  simp only [expBoost, add_mul, mul_add, Matrix.smul_mul, Matrix.mul_smul,
    one_mul, mul_one, smul_smul, dilatationGen_sq]
  have hc : (Real.cosh (s + t) : ℂ) =
      (Real.cosh s : ℂ) * (Real.cosh t : ℂ) + (Real.sinh s : ℂ) * (Real.sinh t : ℂ) := by
    exact_mod_cast Real.cosh_add s t
  have hs : (Real.sinh (s + t) : ℂ) =
      (Real.sinh s : ℂ) * (Real.cosh t : ℂ) + (Real.cosh s : ℂ) * (Real.sinh t : ℂ) := by
    exact_mod_cast Real.sinh_add s t
  rw [hc, hs]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [dilatationGen] <;> ring

theorem expPhase_add (α β : ℝ) :
    expPhase (α + β) = expPhase α * expPhase β := by
  simp only [expPhase, add_mul, mul_add, Matrix.smul_mul, Matrix.mul_smul,
    one_mul, mul_one, smul_smul, compactU1Gen_sq, smul_neg]
  have hc : (Real.cos (α + β) : ℂ) =
      (Real.cos α : ℂ) * (Real.cos β : ℂ) - (Real.sin α : ℂ) * (Real.sin β : ℂ) := by
    exact_mod_cast Real.cos_add α β
  have hs : (Real.sin (α + β) : ℂ) =
      (Real.sin α : ℂ) * (Real.cos β : ℂ) + (Real.cos α : ℂ) * (Real.sin β : ℂ) := by
    exact_mod_cast Real.sin_add α β
  rw [hc, hs]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [compactU1Gen] <;> ring

theorem expPhase_periodic (φ : ℝ) :
    expPhase (φ + 2 * Real.pi) = expPhase φ := by
  simp [expPhase, Real.cos_add_two_pi, Real.sin_add_two_pi]

theorem cayley_conj_expBoost (t : ℝ) :
    cayleyUnitary * expBoost t * cayleyUnitary.conjTranspose =
      (Real.cosh t : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) +
        (Complex.I * (Real.sinh t : ℂ)) • compactU1Gen := by
  rw [expBoost, mul_add, add_mul, Matrix.mul_smul, Matrix.smul_mul, mul_one,
    cayleyUnitary_mul_conjTranspose, Matrix.mul_smul, Matrix.smul_mul]
  rw [cayley_conj_dilatation, smul_smul, mul_comm (Real.sinh t : ℂ) Complex.I]

/-- Non-commutativity witness for `2 × 2` complex Lie-algebra matrices. -/
theorem exists_noncomm_cayley :
    ∃ A B : Matrix (Fin 2) (Fin 2) ℂ, A * B ≠ B * A := by
  refine ⟨!![1, 0; 0, 0], !![0, 1; 0, 0], ?_⟩
  intro h
  have h01 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℂ => M 0 1) h
  norm_num [Matrix.mul_apply] at h01

end InfoGeometry.Canonical.CayleyDilatationConjugation
