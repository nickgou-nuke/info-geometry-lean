/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import InfoGeometry.OperatorAlgebra.HomogeneousPeirceMorrisonCayley
import InfoGeometry.OperatorAlgebra.PeircePotapovGinzburgCayley
import InfoGeometry.Algebraic.PeircePotapovGinzburgCayley
import InfoGeometry.OperatorAlgebra.RedhefferFeedback
import InfoGeometry.OperatorAlgebra.PotapovGinzburgCStar
import Mathlib.Algebra.Order.Star.Basic
import Mathlib.Algebra.Star.StarProjection
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic.NoncommRing
import Mathlib.Tactic.FinCases

set_option autoImplicit false

/-!
# Multi-Constraint Positive Schur Complement and Noncommutative Darboux / Cayley Factorization

This module establishes:

1. **Noncommutative Block Schur Complement & Multi-Constraint Positivity**:
   Exact ordered UDL/LDU block factorizations (`matrix2_udl_factor`, `matrix2_ldu_factor`)
   over arbitrary associative rings `[Ring A]`, Hermitian quadratic-form congruence
   (`schur_congruence_star_form`), `StarOrderedRing` positivity equivalence
   (`schur_nonneg_iff`), the 3-block Crabtree–Haynsworth iterated Schur identity
   (`crabtree_haynsworth_three_block`), and inductive `Fin (n + 1)` multi-constraint
   Schur reduction preserving `StarOrderedRing` positivity (`quadFormN_nonneg_iff_reduceSchurLast`).

2. **Bridges to Redheffer Feedback, Potapov–Ginzburg, and Homogeneous Peirce / Morrison**:
   - `redheffer_eq_schur_coupling`: identifies `RedhefferFeedback.redheffer` with Schur
     elimination of the internal wave feedback coupling matrix.
   - `pg_defect_schur_bridge` and `pg_bicontractive_schur_bridge`: express
     `PeircePotapovGinzburgCayley.transferDefect`, `pg_contractive_iff`, and
     `PotapovGinzburgCStar.BiContractive` as `2 × 2` block Schur positivity.
   - `homogeneous_cayley_schur_bridge` and `constrainedMobility_eq_schurElim`: connect
     `HomogeneousPeirceMorrisonCayley.relative_cayley_certified` and `constrainedMobility`
     to rank-1 / idempotent Schur elimination.

3. **Noncommutative Darboux Factorization & Cartan Curvature Transport**:
   Intertwining (`darboux_intertwine_left`, `darboux_intertwine_right`), Jacobson
   resolvent covariance (`darboux_resolvent_covariance`), two-step Crum factorization
   (`darboux_two_step_factorization`), commuting algebraic derivations (`AlgDerivationPair`),
   exact noncommutative Cartan curvature gauge transport (`cartanCurvature_gauge_transport`),
   Maurer–Cartan flatness (`maurerCartan_flat`), and specializations to
   `pgDenominator` and `cayleyDenomUnit`.

4. **Constructive In-File Witnesses**:
   Noncommutative `Matrix (Fin 2) (Fin 2) ℝ` inner-derivation inhabitant for
   `AlgDerivationPair` and explicit Schur / Darboux witnesses.
-/

namespace InfoGeometry.OperatorAlgebra.MultiConstraintSchurDarboux

open Matrix

/-! ### 1. Noncommutative Block Schur Complement & Multi-Constraint Positivity -/

section BlockSchurRing

variable {A : Type*} [Ring A]

/-- Upper-left Schur complement `M₀₀ - M₀₁ M₁₁⁻¹ M₁₀` for a `2 × 2` matrix over `[Ring A]`. -/
def schurComp00 (M : Matrix (Fin 2) (Fin 2) A) (u₁₁ : Aˣ) : A :=
  M 0 0 - M 0 1 * (↑u₁₁⁻¹ : A) * M 1 0

/-- Lower-right Schur complement `M₁₁ - M₁₀ M₀₀⁻¹ M₀₁` for a `2 × 2` matrix over `[Ring A]`. -/
def schurComp11 (M : Matrix (Fin 2) (Fin 2) A) (u₀₀ : Aˣ) : A :=
  M 1 1 - M 1 0 * (↑u₀₀⁻¹ : A) * M 0 1

/-- Exact noncommutative UDL block factorization about an invertible `1,1` entry. -/
theorem matrix2_udl_factor (M : Matrix (Fin 2) (Fin 2) A) (u₁₁ : Aˣ)
    (hu₁₁ : (u₁₁ : A) = M 1 1) :
    M = !![1, M 0 1 * (↑u₁₁⁻¹ : A); 0, 1] *
          !![schurComp00 M u₁₁, 0; 0, M 1 1] *
          !![1, 0; (↑u₁₁⁻¹ : A) * M 1 0, 1] := by
  have hL : (↑u₁₁⁻¹ : A) * M 1 1 = 1 := by
    rw [← hu₁₁, Units.inv_mul]
  have hR : M 1 1 * (↑u₁₁⁻¹ : A) = 1 := by
    rw [← hu₁₁, Units.mul_inv]
  have h01 : M 0 1 * (↑u₁₁⁻¹ : A) * M 1 1 = M 0 1 := by
    rw [mul_assoc, hL, mul_one]
  have h10 : M 1 1 * ((↑u₁₁⁻¹ : A) * M 1 0) = M 1 0 := by
    rw [← mul_assoc, hR, one_mul]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_two, h01, h10]
  unfold schurComp00
  noncomm_ring

/-- Exact noncommutative LDU block factorization about an invertible `0,0` entry. -/
theorem matrix2_ldu_factor (M : Matrix (Fin 2) (Fin 2) A) (u₀₀ : Aˣ)
    (hu₀₀ : (u₀₀ : A) = M 0 0) :
    M = !![1, 0; M 1 0 * (↑u₀₀⁻¹ : A), 1] *
          !![M 0 0, 0; 0, schurComp11 M u₀₀] *
          !![1, (↑u₀₀⁻¹ : A) * M 0 1; 0, 1] := by
  have hL : (↑u₀₀⁻¹ : A) * M 0 0 = 1 := by
    rw [← hu₀₀, Units.inv_mul]
  have hR : M 0 0 * (↑u₀₀⁻¹ : A) = 1 := by
    rw [← hu₀₀, Units.mul_inv]
  have h10 : M 1 0 * (↑u₀₀⁻¹ : A) * M 0 0 = M 1 0 := by
    rw [mul_assoc, hL, mul_one]
  have h01 : M 0 0 * ((↑u₀₀⁻¹ : A) * M 0 1) = M 0 1 := by
    rw [← mul_assoc, hR, one_mul]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_two, h01, h10]
  unfold schurComp11
  noncomm_ring

/-- Explicit matrix unit for `M : Matrix (Fin 2) (Fin 2) A` from invertible `M 1 1` and
invertible Schur complement `schurComp00 M u₁₁`. -/
def matrix2UnitOfSchur00 (M : Matrix (Fin 2) (Fin 2) A) (u₁₁ s₀₀ : Aˣ)
    (hu₁₁ : (u₁₁ : A) = M 1 1) (hs₀₀ : (s₀₀ : A) = schurComp00 M u₁₁) :
    (Matrix (Fin 2) (Fin 2) A)ˣ where
  val := M
  inv := !![1, 0; -((↑u₁₁⁻¹ : A) * M 1 0), 1] *
    !![(↑s₀₀⁻¹ : A), 0; 0, (↑u₁₁⁻¹ : A)] *
    !![1, -(M 0 1 * (↑u₁₁⁻¹ : A)); 0, 1]
  val_inv := by
    have hsR : schurComp00 M u₁₁ * (↑s₀₀⁻¹ : A) = 1 := by
      rw [← hs₀₀, Units.mul_inv]
    have hsL : (↑s₀₀⁻¹ : A) * schurComp00 M u₁₁ = 1 := by
      rw [← hs₀₀, Units.inv_mul]
    have huR : M 1 1 * (↑u₁₁⁻¹ : A) = 1 := by
      rw [← hu₁₁, Units.mul_inv]
    have huL : (↑u₁₁⁻¹ : A) * M 1 1 = 1 := by
      rw [← hu₁₁, Units.inv_mul]
    have hFac := matrix2_udl_factor M u₁₁ hu₁₁
    have hD : !![schurComp00 M u₁₁, 0; 0, M 1 1] * !![(↑s₀₀⁻¹ : A), 0; 0, (↑u₁₁⁻¹ : A)] = 1 := by
      ext i j
      fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two, hsR, huR]
    have hL : !![1, 0; (↑u₁₁⁻¹ : A) * M 1 0, 1] *
        !![1, 0; -((↑u₁₁⁻¹ : A) * M 1 0), 1] = 1 := by
      ext i j
      fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
    have hU : !![1, M 0 1 * (↑u₁₁⁻¹ : A); 0, 1] *
        !![1, -(M 0 1 * (↑u₁₁⁻¹ : A)); 0, 1] = 1 := by
      ext i j
      fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
    calc
      M * (!![1, 0; -((↑u₁₁⁻¹ : A) * M 1 0), 1] * !![(↑s₀₀⁻¹ : A), 0; 0, (↑u₁₁⁻¹ : A)] *
          !![1, -(M 0 1 * (↑u₁₁⁻¹ : A)); 0, 1])
          = (!![1, M 0 1 * (↑u₁₁⁻¹ : A); 0, 1] * !![schurComp00 M u₁₁, 0; 0, M 1 1] *
              !![1, 0; (↑u₁₁⁻¹ : A) * M 1 0, 1]) *
              (!![1, 0; -((↑u₁₁⁻¹ : A) * M 1 0), 1] * !![(↑s₀₀⁻¹ : A), 0; 0, (↑u₁₁⁻¹ : A)] *
              !![1, -(M 0 1 * (↑u₁₁⁻¹ : A)); 0, 1]) := by
                rw [← hFac]
      _ = !![1, M 0 1 * (↑u₁₁⁻¹ : A); 0, 1] * !![schurComp00 M u₁₁, 0; 0, M 1 1] *
              (!![1, 0; (↑u₁₁⁻¹ : A) * M 1 0, 1] * !![1, 0; -((↑u₁₁⁻¹ : A) * M 1 0), 1]) *
              !![(↑s₀₀⁻¹ : A), 0; 0, (↑u₁₁⁻¹ : A)] * !![1, -(M 0 1 * (↑u₁₁⁻¹ : A)); 0, 1] := by
                simp only [mul_assoc]
      _ = !![1, M 0 1 * (↑u₁₁⁻¹ : A); 0, 1] *
            (!![schurComp00 M u₁₁, 0; 0, M 1 1] * !![(↑s₀₀⁻¹ : A), 0; 0, (↑u₁₁⁻¹ : A)]) *
            !![1, -(M 0 1 * (↑u₁₁⁻¹ : A)); 0, 1] := by
              rw [hL, mul_one]; simp only [mul_assoc]
      _ = !![1, M 0 1 * (↑u₁₁⁻¹ : A); 0, 1] * !![1, -(M 0 1 * (↑u₁₁⁻¹ : A)); 0, 1] := by
            rw [hD, mul_one]
      _ = 1 := hU
  inv_val := by
    have hsL : (↑s₀₀⁻¹ : A) * schurComp00 M u₁₁ = 1 := by
      rw [← hs₀₀, Units.inv_mul]
    have huL : (↑u₁₁⁻¹ : A) * M 1 1 = 1 := by
      rw [← hu₁₁, Units.inv_mul]
    have hFac := matrix2_udl_factor M u₁₁ hu₁₁
    have hD : !![(↑s₀₀⁻¹ : A), 0; 0, (↑u₁₁⁻¹ : A)] * !![schurComp00 M u₁₁, 0; 0, M 1 1] = 1 := by
      ext i j
      fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two, hsL, huL]
    have hU : !![1, -(M 0 1 * (↑u₁₁⁻¹ : A)); 0, 1] *
        !![1, M 0 1 * (↑u₁₁⁻¹ : A); 0, 1] = 1 := by
      ext i j
      fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
    have hL : !![1, 0; -((↑u₁₁⁻¹ : A) * M 1 0), 1] *
        !![1, 0; (↑u₁₁⁻¹ : A) * M 1 0, 1] = 1 := by
      ext i j
      fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
    calc
      (!![1, 0; -((↑u₁₁⁻¹ : A) * M 1 0), 1] * !![(↑s₀₀⁻¹ : A), 0; 0, (↑u₁₁⁻¹ : A)] *
          !![1, -(M 0 1 * (↑u₁₁⁻¹ : A)); 0, 1]) * M
          = (!![1, 0; -((↑u₁₁⁻¹ : A) * M 1 0), 1] * !![(↑s₀₀⁻¹ : A), 0; 0, (↑u₁₁⁻¹ : A)] *
              !![1, -(M 0 1 * (↑u₁₁⁻¹ : A)); 0, 1]) *
              (!![1, M 0 1 * (↑u₁₁⁻¹ : A); 0, 1] * !![schurComp00 M u₁₁, 0; 0, M 1 1] *
              !![1, 0; (↑u₁₁⁻¹ : A) * M 1 0, 1]) := by
                rw [← hFac]
      _ = !![1, 0; -((↑u₁₁⁻¹ : A) * M 1 0), 1] * !![(↑s₀₀⁻¹ : A), 0; 0, (↑u₁₁⁻¹ : A)] *
              (!![1, -(M 0 1 * (↑u₁₁⁻¹ : A)); 0, 1] * !![1, M 0 1 * (↑u₁₁⁻¹ : A); 0, 1]) *
              !![schurComp00 M u₁₁, 0; 0, M 1 1] * !![1, 0; (↑u₁₁⁻¹ : A) * M 1 0, 1] := by
                simp only [mul_assoc]
      _ = !![1, 0; -((↑u₁₁⁻¹ : A) * M 1 0), 1] *
            (!![(↑s₀₀⁻¹ : A), 0; 0, (↑u₁₁⁻¹ : A)] * !![schurComp00 M u₁₁, 0; 0, M 1 1]) *
            !![1, 0; (↑u₁₁⁻¹ : A) * M 1 0, 1] := by
              rw [hU, mul_one]; simp only [mul_assoc]
      _ = !![1, 0; -((↑u₁₁⁻¹ : A) * M 1 0), 1] * !![1, 0; (↑u₁₁⁻¹ : A) * M 1 0, 1] := by
            rw [hD, mul_one]
      _ = 1 := hL

theorem matrix2_isUnit_of_schur00 (M : Matrix (Fin 2) (Fin 2) A) (u₁₁ s₀₀ : Aˣ)
    (hu₁₁ : (u₁₁ : A) = M 1 1) (hs₀₀ : (s₀₀ : A) = schurComp00 M u₁₁) :
    IsUnit M :=
  ⟨matrix2UnitOfSchur00 M u₁₁ s₀₀ hu₁₁ hs₀₀, rfl⟩

end BlockSchurRing

section BlockSchurStar

variable {A : Type*} [Ring A] [StarRing A]

/-- Hermitian block quadratic form `x⋆ M₀₀ x + x⋆ M₀₁ y + y⋆ M₁₀ x + y⋆ M₁₁ y`. -/
def matrix2QuadForm (M : Matrix (Fin 2) (Fin 2) A) (x y : A) : A :=
  star x * M 0 0 * x + star x * M 0 1 * y + star y * M 1 0 * x + star y * M 1 1 * y

theorem star_unit_inv_eq_of_star_val (u : Aˣ) (hstar : star (u : A) = (u : A)) :
    star (↑u⁻¹ : A) = (↑u⁻¹ : A) := by
  have h1 : star (↑u⁻¹ : A) * (u : A) = 1 := by
    rw [← hstar, ← star_mul, Units.mul_inv, star_one]
  calc
    star (↑u⁻¹ : A) = star (↑u⁻¹ : A) * ((u : A) * (↑u⁻¹ : A)) := by
      rw [Units.mul_inv, mul_one]
    _ = (star (↑u⁻¹ : A) * (u : A)) * (↑u⁻¹ : A) := by rw [mul_assoc]
    _ = (↑u⁻¹ : A) := by rw [h1, one_mul]

/-- Exact noncommutative Schur congruence quadratic-form identity about `M 1 1`. -/
theorem schur_congruence_star_form (M : Matrix (Fin 2) (Fin 2) A) (u₁₁ : Aˣ)
    (hu₁₁ : (u₁₁ : A) = M 1 1)
    (hM₁₀ : star (M 1 0) = M 0 1) (hM₁₁ : star (M 1 1) = M 1 1)
    (x y : A) :
    star x * M 0 0 * x + star x * M 0 1 * y + star y * M 1 0 * x + star y * M 1 1 * y =
      star x * schurComp00 M u₁₁ * x +
        star (y + (↑u₁₁⁻¹ : A) * M 1 0 * x) * M 1 1 * (y + (↑u₁₁⁻¹ : A) * M 1 0 * x) := by
  have hStarU : star (u₁₁ : A) = (u₁₁ : A) := by rw [hu₁₁, hM₁₁]
  have hStarInv : star (↑u₁₁⁻¹ : A) = (↑u₁₁⁻¹ : A) := star_unit_inv_eq_of_star_val u₁₁ hStarU
  have hL : (↑u₁₁⁻¹ : A) * M 1 1 = 1 := by rw [← hu₁₁, Units.inv_mul]
  have hR : M 1 1 * (↑u₁₁⁻¹ : A) = 1 := by rw [← hu₁₁, Units.mul_inv]
  have hMR : M 1 1 * ((↑u₁₁⁻¹ : A) * M 1 0 * x) = M 1 0 * x := by
    rw [← mul_assoc, ← mul_assoc, hR, one_mul]
  have hLM : star x * M 0 1 * (↑u₁₁⁻¹ : A) * M 1 1 = star x * M 0 1 := by
    rw [mul_assoc, hL, mul_one]
  unfold schurComp00
  simp only [star_add, star_mul, hM₁₀, hStarInv]
  calc
    star x * M 0 0 * x + star x * M 0 1 * y + star y * M 1 0 * x + star y * M 1 1 * y
        = star x * (M 0 0 - M 0 1 * (↑u₁₁⁻¹ : A) * M 1 0) * x +
            (star y * M 1 1 * y +
              star y * (M 1 1 * ((↑u₁₁⁻¹ : A) * M 1 0 * x)) +
              (star x * M 0 1 * (↑u₁₁⁻¹ : A) * M 1 1) * y +
              (star x * M 0 1 * (↑u₁₁⁻¹ : A) * M 1 1) * ((↑u₁₁⁻¹ : A) * M 1 0 * x)) := by
          rw [hMR, hLM]
          noncomm_ring
    _ = star x * (M 0 0 - M 0 1 * (↑u₁₁⁻¹ : A) * M 1 0) * x +
          (star y + star x * (M 0 1 * (↑u₁₁⁻¹ : A))) * M 1 1 *
            (y + (↑u₁₁⁻¹ : A) * M 1 0 * x) := by
          noncomm_ring

/-- Dual Schur congruence quadratic-form identity about `M 0 0`. -/
theorem schur_congruence_star_form_11 (M : Matrix (Fin 2) (Fin 2) A) (u₀₀ : Aˣ)
    (hu₀₀ : (u₀₀ : A) = M 0 0)
    (hM₀₁ : star (M 0 1) = M 1 0) (hM₀₀ : star (M 0 0) = M 0 0)
    (x y : A) :
    star x * M 0 0 * x + star x * M 0 1 * y + star y * M 1 0 * x + star y * M 1 1 * y =
      star (x + (↑u₀₀⁻¹ : A) * M 0 1 * y) * M 0 0 * (x + (↑u₀₀⁻¹ : A) * M 0 1 * y) +
        star y * schurComp11 M u₀₀ * y := by
  have hStarU : star (u₀₀ : A) = (u₀₀ : A) := by rw [hu₀₀, hM₀₀]
  have hStarInv : star (↑u₀₀⁻¹ : A) = (↑u₀₀⁻¹ : A) := star_unit_inv_eq_of_star_val u₀₀ hStarU
  have hL : (↑u₀₀⁻¹ : A) * M 0 0 = 1 := by rw [← hu₀₀, Units.inv_mul]
  have hR : M 0 0 * (↑u₀₀⁻¹ : A) = 1 := by rw [← hu₀₀, Units.mul_inv]
  have hMR : M 0 0 * ((↑u₀₀⁻¹ : A) * M 0 1 * y) = M 0 1 * y := by
    rw [← mul_assoc, ← mul_assoc, hR, one_mul]
  have hLM : star y * M 1 0 * (↑u₀₀⁻¹ : A) * M 0 0 = star y * M 1 0 := by
    rw [mul_assoc, hL, mul_one]
  unfold schurComp11
  simp only [star_add, star_mul, hM₀₁, hStarInv]
  calc
    star x * M 0 0 * x + star x * M 0 1 * y + star y * M 1 0 * x + star y * M 1 1 * y
        = (star x * M 0 0 * x +
            star x * (M 0 0 * ((↑u₀₀⁻¹ : A) * M 0 1 * y)) +
            (star y * M 1 0 * (↑u₀₀⁻¹ : A) * M 0 0) * x +
            (star y * M 1 0 * (↑u₀₀⁻¹ : A) * M 0 0) * ((↑u₀₀⁻¹ : A) * M 0 1 * y)) +
            star y * (M 1 1 - M 1 0 * (↑u₀₀⁻¹ : A) * M 0 1) * y := by
          rw [hMR, hLM]
          noncomm_ring
    _ = (star x + star y * (M 1 0 * (↑u₀₀⁻¹ : A))) * M 0 0 *
            (x + (↑u₀₀⁻¹ : A) * M 0 1 * y) +
          star y * (M 1 1 - M 1 0 * (↑u₀₀⁻¹ : A) * M 0 1) * y := by
          noncomm_ring

end BlockSchurStar

section BlockSchurOrder

variable {A : Type*} [Ring A] [StarRing A] [PartialOrder A] [StarOrderedRing A]

/-- Noncommutative Schur complement positivity characterization in an arbitrary
`[StarOrderedRing A]`. -/
theorem schur_nonneg_iff (M : Matrix (Fin 2) (Fin 2) A) (u₁₁ : Aˣ)
    (hu₁₁ : (u₁₁ : A) = M 1 1) (hM₁₀ : star (M 1 0) = M 0 1) :
    (∀ x y : A, 0 ≤ star x * M 0 0 * x + star x * M 0 1 * y +
        star y * M 1 0 * x + star y * M 1 1 * y) ↔
      0 ≤ M 1 1 ∧ 0 ≤ schurComp00 M u₁₁ := by
  constructor
  · intro hQuad
    have h11 : 0 ≤ M 1 1 := by
      simpa using hQuad 0 1
    have h11Star : star (M 1 1) = M 1 1 := h11.star_eq
    have hSchur : 0 ≤ schurComp00 M u₁₁ := by
      have h0 := hQuad 1 (-((↑u₁₁⁻¹ : A) * M 1 0))
      rw [schur_congruence_star_form M u₁₁ hu₁₁ hM₁₀ h11Star 1 (-((↑u₁₁⁻¹ : A) * M 1 0))] at h0
      simpa [mul_one, star_one, neg_add_cancel, star_zero, zero_mul, mul_zero, add_zero] using h0
    exact ⟨h11, hSchur⟩
  · rintro ⟨h11, hSchur⟩ x y
    have h11Star : star (M 1 1) = M 1 1 := h11.star_eq
    rw [schur_congruence_star_form M u₁₁ hu₁₁ hM₁₀ h11Star x y]
    exact add_nonneg (star_left_conjugate_nonneg hSchur x)
      (star_left_conjugate_nonneg h11 (y + (↑u₁₁⁻¹ : A) * M 1 0 * x))

/-- Dual Schur complement positivity characterization about `M 0 0`. -/
theorem schur_nonneg_iff_11 (M : Matrix (Fin 2) (Fin 2) A) (u₀₀ : Aˣ)
    (hu₀₀ : (u₀₀ : A) = M 0 0) (hM₀₁ : star (M 0 1) = M 1 0) :
    (∀ x y : A, 0 ≤ star x * M 0 0 * x + star x * M 0 1 * y +
        star y * M 1 0 * x + star y * M 1 1 * y) ↔
      0 ≤ M 0 0 ∧ 0 ≤ schurComp11 M u₀₀ := by
  constructor
  · intro hQuad
    have h00 : 0 ≤ M 0 0 := by
      simpa using hQuad 1 0
    have h00Star : star (M 0 0) = M 0 0 := h00.star_eq
    have hSchur : 0 ≤ schurComp11 M u₀₀ := by
      have h0 := hQuad (-((↑u₀₀⁻¹ : A) * M 0 1)) 1
      rw [schur_congruence_star_form_11 M u₀₀ hu₀₀ hM₀₁ h00Star
        (-((↑u₀₀⁻¹ : A) * M 0 1)) 1] at h0
      simpa [mul_one, star_one, neg_add_cancel, star_zero, zero_mul, mul_zero, zero_add] using h0
    exact ⟨h00, hSchur⟩
  · rintro ⟨h00, hSchur⟩ x y
    have h00Star : star (M 0 0) = M 0 0 := h00.star_eq
    rw [schur_congruence_star_form_11 M u₀₀ hu₀₀ hM₀₁ h00Star x y]
    exact add_nonneg (star_left_conjugate_nonneg h00 (x + (↑u₀₀⁻¹ : A) * M 0 1 * y))
      (star_left_conjugate_nonneg hSchur y)

end BlockSchurOrder

/-! ### 1b. Multi-Constraint Iterated Schur Reduction (Crabtree–Haynsworth & General `Fin (n + 1)`) -/

section MultiConstraintSchur

section ThreeBlockRing

variable {A : Type*} [Ring A]

/-- One-step elimination of the last (`2`) constraint in a `3 × 3` operator block matrix. -/
def reduceLast3 (T : Matrix (Fin 3) (Fin 3) A) (u₂₂ : Aˣ) : Matrix (Fin 2) (Fin 2) A :=
  fun i j => T i.castSucc j.castSucc - T i.castSucc 2 * (↑u₂₂⁻¹ : A) * T 2 j.castSucc

/-- Bottom-right `2 × 2` constraint submatrix of `T : Matrix (Fin 3) (Fin 3) A`. -/
def bottomRight2 (T : Matrix (Fin 3) (Fin 3) A) : Matrix (Fin 2) (Fin 2) A :=
  !![T 1 1, T 1 2; T 2 1, T 2 2]

/-- Single-step block Schur complement `T₀₀ - [T₀₁, T₀₂] D⁻¹ [T₁₀; T₂₀]` against an invertible
`2 × 2` bottom-right block `D = bottomRight2 T`. -/
def singleStepSchur3 (T : Matrix (Fin 3) (Fin 3) A) (U₂ : (Matrix (Fin 2) (Fin 2) A)ˣ) : A :=
  let invD := (↑U₂⁻¹ : Matrix (Fin 2) (Fin 2) A)
  T 0 0 - (T 0 1 * invD 0 0 * T 1 0 + T 0 1 * invD 0 1 * T 2 0 +
    T 0 2 * invD 1 0 * T 1 0 + T 0 2 * invD 1 1 * T 2 0)

/-- **Crabtree–Haynsworth Quotient Identity (Noncommutative `3`-Block)**:
Iteratively eliminating constraint `2` (via `u₂₂`) and then constraint `1` (via `v₁₁`)
equals the single-step `2 × 2` block Schur complement against `bottomRight2 T`. -/
theorem crabtree_haynsworth_three_block
    (T : Matrix (Fin 3) (Fin 3) A)
    (u₂₂ v₁₁ : Aˣ) (U₂ : (Matrix (Fin 2) (Fin 2) A)ˣ)
    (hu₂₂ : (u₂₂ : A) = T 2 2)
    (hv₁₁ : (v₁₁ : A) = reduceLast3 T u₂₂ 1 1)
    (hU₂ : (U₂ : Matrix (Fin 2) (Fin 2) A) = bottomRight2 T) :
    schurComp00 (reduceLast3 T u₂₂) v₁₁ = singleStepSchur3 T U₂ := by
  let D := bottomRight2 T
  have hD₁₁ : (u₂₂ : A) = D 1 1 := hu₂₂
  have hS₀₀ : (v₁₁ : A) = schurComp00 D u₂₂ := by
    simpa [D, bottomRight2, schurComp00, reduceLast3] using hv₁₁
  let W : (Matrix (Fin 2) (Fin 2) A)ˣ := matrix2UnitOfSchur00 D u₂₂ v₁₁ hD₁₁ hS₀₀
  have hWU : W = U₂ := Units.ext hU₂.symm
  have hInv : (↑U₂⁻¹ : Matrix (Fin 2) (Fin 2) A) = (↑W⁻¹ : Matrix (Fin 2) (Fin 2) A) := by
    rw [hWU]
  have hW00 : (↑W⁻¹ : Matrix (Fin 2) (Fin 2) A) 0 0 = (↑v₁₁⁻¹ : A) := by
    change (matrix2UnitOfSchur00 D u₂₂ v₁₁ hD₁₁ hS₀₀).inv 0 0 = (↑v₁₁⁻¹ : A)
    simp [matrix2UnitOfSchur00]
  have hW01 : (↑W⁻¹ : Matrix (Fin 2) (Fin 2) A) 0 1 =
      -((↑v₁₁⁻¹ : A) * (T 1 2 * (↑u₂₂⁻¹ : A))) := by
    change (matrix2UnitOfSchur00 D u₂₂ v₁₁ hD₁₁ hS₀₀).inv 0 1 = _
    simp [matrix2UnitOfSchur00, D, bottomRight2]
  have hW10 : (↑W⁻¹ : Matrix (Fin 2) (Fin 2) A) 1 0 =
      -((↑u₂₂⁻¹ : A) * T 2 1) * (↑v₁₁⁻¹ : A) := by
    change (matrix2UnitOfSchur00 D u₂₂ v₁₁ hD₁₁ hS₀₀).inv 1 0 = _
    simp [matrix2UnitOfSchur00, D, bottomRight2]
  have hW11 : (↑W⁻¹ : Matrix (Fin 2) (Fin 2) A) 1 1 =
      ((↑u₂₂⁻¹ : A) * T 2 1) * (↑v₁₁⁻¹ : A) * (T 1 2 * (↑u₂₂⁻¹ : A)) + (↑u₂₂⁻¹ : A) := by
    change (matrix2UnitOfSchur00 D u₂₂ v₁₁ hD₁₁ hS₀₀).inv 1 1 = _
    simp [matrix2UnitOfSchur00, D, bottomRight2]
  unfold singleStepSchur3 schurComp00 reduceLast3
  dsimp only
  rw [hInv, hW00, hW01, hW10, hW11]
  simp only [Fin.castSucc_zero, Fin.castSucc_one]
  noncomm_ring

end ThreeBlockRing

section InductiveMultiConstraint

variable {A : Type*} [Ring A] [StarRing A]

/-- Eliminate the last constraint `(Fin.last n)` from an `(n + 1) × (n + 1)` operator matrix. -/
def reduceSchurLast {n : ℕ} (M : Matrix (Fin (n + 1)) (Fin (n + 1)) A) (u : Aˣ) :
    Matrix (Fin n) (Fin n) A :=
  fun i j => M i.castSucc j.castSucc -
    M i.castSucc (Fin.last n) * (↑u⁻¹ : A) * M (Fin.last n) j.castSucc

/-- Quadratic form of an `n × n` operator matrix `M`. -/
def quadFormN {n : ℕ} (M : Matrix (Fin n) (Fin n) A) (x : Fin n → A) : A :=
  ∑ i : Fin n, ∑ j : Fin n, star (x i) * M i j * x j

theorem isHermitian_reduceSchurLast {n : ℕ}
    (M : Matrix (Fin (n + 1)) (Fin (n + 1)) A) (u : Aˣ)
    (hu : (u : A) = M (Fin.last n) (Fin.last n))
    (hHerm : ∀ i j, star (M j i) = M i j) :
    ∀ i j : Fin n, star (reduceSchurLast M u j i) = reduceSchurLast M u i j := by
  intro i j
  have hStarU : star (u : A) = (u : A) := by
    rw [hu, hHerm]
  have hStarInv : star (↑u⁻¹ : A) = (↑u⁻¹ : A) := star_unit_inv_eq_of_star_val u hStarU
  unfold reduceSchurLast
  rw [star_sub, star_mul, star_mul, hHerm, hHerm, hHerm, hStarInv, mul_assoc]

/-- Exact block congruence splitting off the last constraint in `quadFormN`. -/
theorem quadFormN_reduceSchurLast {n : ℕ}
    (M : Matrix (Fin (n + 1)) (Fin (n + 1)) A) (u : Aˣ)
    (hu : (u : A) = M (Fin.last n) (Fin.last n))
    (hHerm : ∀ i j, star (M j i) = M i j)
    (x : Fin (n + 1) → A) :
    quadFormN M x =
      quadFormN (reduceSchurLast M u) (fun i => x i.castSucc) +
        star (x (Fin.last n) +
            (↑u⁻¹ : A) * ∑ j : Fin n, M (Fin.last n) j.castSucc * x j.castSucc) *
          M (Fin.last n) (Fin.last n) *
          (x (Fin.last n) +
            (↑u⁻¹ : A) * ∑ j : Fin n, M (Fin.last n) j.castSucc * x j.castSucc) := by
  have hStarU : star (u : A) = (u : A) := by rw [hu, hHerm]
  have hStarInv : star (↑u⁻¹ : A) = (↑u⁻¹ : A) := star_unit_inv_eq_of_star_val u hStarU
  have hL : (↑u⁻¹ : A) * M (Fin.last n) (Fin.last n) = 1 := by rw [← hu, Units.inv_mul]
  have hR : M (Fin.last n) (Fin.last n) * (↑u⁻¹ : A) = 1 := by rw [← hu, Units.mul_inv]
  let s : A := ∑ j : Fin n, M (Fin.last n) j.castSucc * x j.castSucc
  have hsStar : star s = ∑ i : Fin n, star (x i.castSucc) * M i.castSucc (Fin.last n) := by
    simp only [s, star_sum, star_mul, hHerm]
  have hQuadExpand : quadFormN M x =
      (∑ i : Fin n, ∑ j : Fin n, star (x i.castSucc) * M i.castSucc j.castSucc * x j.castSucc) +
        star s * x (Fin.last n) +
        star (x (Fin.last n)) * s +
        star (x (Fin.last n)) * M (Fin.last n) (Fin.last n) * x (Fin.last n) := by
    unfold quadFormN
    rw [Fin.sum_univ_castSucc]
    have hRow : (∑ i : Fin n, ∑ j : Fin (n + 1), star (x i.castSucc) * M i.castSucc j * x j) =
        (∑ i : Fin n, ∑ j : Fin n,
          star (x i.castSucc) * M i.castSucc j.castSucc * x j.castSucc) +
          star s * x (Fin.last n) := by
      simp_rw [Fin.sum_univ_castSucc, Finset.sum_add_distrib, hsStar, Finset.sum_mul]
    have hLast : (∑ j : Fin (n + 1), star (x (Fin.last n)) * M (Fin.last n) j * x j) =
        star (x (Fin.last n)) * s +
          star (x (Fin.last n)) * M (Fin.last n) (Fin.last n) * x (Fin.last n) := by
      rw [Fin.sum_univ_castSucc]
      congr 1
      simp only [s, Finset.mul_sum, mul_assoc]
    rw [hRow, hLast]
    abel
  have hReducedExpand : quadFormN (reduceSchurLast M u) (fun i => x i.castSucc) =
      (∑ i : Fin n, ∑ j : Fin n, star (x i.castSucc) * M i.castSucc j.castSucc * x j.castSucc) -
        star s * (↑u⁻¹ : A) * s := by
    unfold quadFormN reduceSchurLast
    have hTerm : ∀ i j : Fin n,
        star (x i.castSucc) *
            (M i.castSucc j.castSucc -
              M i.castSucc (Fin.last n) * (↑u⁻¹ : A) * M (Fin.last n) j.castSucc) *
            x j.castSucc =
          star (x i.castSucc) * M i.castSucc j.castSucc * x j.castSucc -
            (star (x i.castSucc) * M i.castSucc (Fin.last n)) * (↑u⁻¹ : A) *
              (M (Fin.last n) j.castSucc * x j.castSucc) := by
      intro i j
      noncomm_ring
    simp_rw [hTerm, Finset.sum_sub_distrib]
    congr 1
    rw [hsStar, Finset.sum_mul, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Finset.mul_sum]
  have hCorrExpand :
      star (x (Fin.last n) + (↑u⁻¹ : A) * s) * M (Fin.last n) (Fin.last n) *
          (x (Fin.last n) + (↑u⁻¹ : A) * s) =
        star (x (Fin.last n)) * M (Fin.last n) (Fin.last n) * x (Fin.last n) +
          star (x (Fin.last n)) * s + star s * x (Fin.last n) +
          star s * (↑u⁻¹ : A) * s := by
    rw [star_add, star_mul, hStarInv]
    calc
      (star (x (Fin.last n)) + star s * (↑u⁻¹ : A)) * M (Fin.last n) (Fin.last n) *
          (x (Fin.last n) + (↑u⁻¹ : A) * s)
          = star (x (Fin.last n)) * M (Fin.last n) (Fin.last n) * x (Fin.last n) +
              star (x (Fin.last n)) * (M (Fin.last n) (Fin.last n) * (↑u⁻¹ : A)) * s +
              star s * ((↑u⁻¹ : A) * M (Fin.last n) (Fin.last n)) * x (Fin.last n) +
              star s * ((↑u⁻¹ : A) * M (Fin.last n) (Fin.last n)) * ((↑u⁻¹ : A) * s) := by
            noncomm_ring
      _ = star (x (Fin.last n)) * M (Fin.last n) (Fin.last n) * x (Fin.last n) +
            star (x (Fin.last n)) * s + star s * x (Fin.last n) +
            star s * (↑u⁻¹ : A) * s := by
          rw [hR, hL, mul_one, mul_one, mul_assoc (star s)]
  rw [hQuadExpand, hReducedExpand, hCorrExpand]
  noncomm_ring

section Order

variable [PartialOrder A] [StarOrderedRing A]

/-- Inductive `StarOrderedRing` positivity equivalence for multi-constraint Schur elimination:
eliminating the `n`-th constraint preserves positivity across the remaining `n × n` matrix. -/
theorem quadFormN_nonneg_iff_reduceSchurLast {n : ℕ}
    (M : Matrix (Fin (n + 1)) (Fin (n + 1)) A) (u : Aˣ)
    (hu : (u : A) = M (Fin.last n) (Fin.last n))
    (hHerm : ∀ i j, star (M j i) = M i j) :
    (∀ x : Fin (n + 1) → A, 0 ≤ quadFormN M x) ↔
      0 ≤ M (Fin.last n) (Fin.last n) ∧
        (∀ y : Fin n → A, 0 ≤ quadFormN (reduceSchurLast M u) y) := by
  constructor
  · intro hAll
    have hLast : 0 ≤ M (Fin.last n) (Fin.last n) := by
      let eLast : Fin (n + 1) → A := fun i => if i = Fin.last n then 1 else 0
      have h0 := hAll eLast
      have hEq : quadFormN M eLast = M (Fin.last n) (Fin.last n) := by
        unfold quadFormN
        rw [Finset.sum_eq_single (Fin.last n)]
        · rw [Finset.sum_eq_single (Fin.last n)]
          · simp [eLast]
          · intro j _ hj
            simp [eLast, hj]
          · intro hMem
            exact (hMem (Finset.mem_univ _)).elim
        · intro i _ hi
          simp [eLast, hi]
        · intro hMem
          exact (hMem (Finset.mem_univ _)).elim
      simpa [hEq] using h0
    refine ⟨hLast, fun y => ?_⟩
    let s : A := ∑ j : Fin n, M (Fin.last n) j.castSucc * y j
    let x : Fin (n + 1) → A := Fin.snoc y (-((↑u⁻¹ : A) * s))
    have h0 := hAll x
    rw [quadFormN_reduceSchurLast M u hu hHerm x] at h0
    have hTail : (fun i : Fin n => x i.castSucc) = y := by
      ext i
      simp [x, Fin.snoc_castSucc]
    have hCorr : x (Fin.last n) +
        (↑u⁻¹ : A) * ∑ j : Fin n, M (Fin.last n) j.castSucc * x j.castSucc = 0 := by
      have hxLast : x (Fin.last n) = -((↑u⁻¹ : A) * s) := Fin.snoc_last _ _
      rw [hxLast]
      have hSum : (∑ j : Fin n, M (Fin.last n) j.castSucc * x j.castSucc) = s := by
        refine Finset.sum_congr rfl fun j _ => ?_
        dsimp only [x]
        rw [Fin.snoc_castSucc]
      rw [hSum, neg_add_cancel]
    rw [hTail, hCorr, star_zero, zero_mul, mul_zero, add_zero] at h0
    exact h0
  · rintro ⟨hLast, hRed⟩ x
    rw [quadFormN_reduceSchurLast M u hu hHerm x]
    exact add_nonneg (hRed (fun i => x i.castSucc))
      (star_left_conjugate_nonneg hLast _)

/-- Three-constraint iterated `StarOrderedRing` positivity equivalence, connecting
`quadFormN` on `Fin 3` to the Crabtree–Haynsworth two-stage Schur chain. -/
theorem crabtree_haynsworth_nonneg_iff
    (T : Matrix (Fin 3) (Fin 3) A) (u₂₂ v₁₁ : Aˣ)
    (hu₂₂ : (u₂₂ : A) = T 2 2)
    (hv₁₁ : (v₁₁ : A) = reduceLast3 T u₂₂ 1 1)
    (hHerm : ∀ i j, star (T j i) = T i j) :
    (∀ x : Fin 3 → A, 0 ≤ quadFormN T x) ↔
      0 ≤ T 2 2 ∧ 0 ≤ reduceLast3 T u₂₂ 1 1 ∧
        0 ≤ schurComp00 (reduceLast3 T u₂₂) v₁₁ := by
  have hRedEq : reduceSchurLast T u₂₂ = reduceLast3 T u₂₂ := rfl
  have hStep1 := quadFormN_nonneg_iff_reduceSchurLast T u₂₂ hu₂₂ hHerm
  rw [hRedEq] at hStep1
  have hHerm2 : ∀ i j : Fin 2, star (reduceLast3 T u₂₂ j i) = reduceLast3 T u₂₂ i j :=
    isHermitian_reduceSchurLast T u₂₂ hu₂₂ hHerm
  have hQuad2Equiv : (∀ y : Fin 2 → A, 0 ≤ quadFormN (reduceLast3 T u₂₂) y) ↔
      (∀ a b : A, 0 ≤ star a * reduceLast3 T u₂₂ 0 0 * a +
        star a * reduceLast3 T u₂₂ 0 1 * b +
        star b * reduceLast3 T u₂₂ 1 0 * a +
        star b * reduceLast3 T u₂₂ 1 1 * b) := by
    constructor
    · intro h y0 y1
      simpa [quadFormN, Fin.sum_univ_two, add_assoc] using h ![y0, y1]
    · intro h y
      simpa [quadFormN, Fin.sum_univ_two, add_assoc] using h (y 0) (y 1)
  have hStep2 := schur_nonneg_iff (reduceLast3 T u₂₂) v₁₁ hv₁₁ (hHerm2 0 1)
  change (∀ x : Fin 3 → A, 0 ≤ quadFormN T x) ↔
      0 ≤ T (Fin.last 2) (Fin.last 2) ∧ 0 ≤ reduceLast3 T u₂₂ 1 1 ∧
        0 ≤ schurComp00 (reduceLast3 T u₂₂) v₁₁
  rw [hStep1, hQuad2Equiv, hStep2]

end Order

end InductiveMultiConstraint

end MultiConstraintSchur

/-! ### 2. Bridges to `RedhefferFeedback`, `PeircePotapovGinzburgCayley`, and `HomogeneousPeirceMorrisonCayley` -/

section Bridges

section RedhefferBridge

variable {R : Type*} [Ring R]

/-- The `2 × 2` internal-wave feedback matrix eliminating `(p, q)` in `RedhefferFeedback`. -/
def redhefferFeedbackMat (A B : Matrix (Fin 2) (Fin 2) R) : Matrix (Fin 2) (Fin 2) R :=
  !![1, -A 0 1; -B 1 0, 1]

/-- Explicit inverse of `redhefferFeedbackMat A B` using the certified feedback unit `u = 1 - A₀₁ B₁₀`. -/
def redhefferFeedbackInv (A B : Matrix (Fin 2) (Fin 2) R) (u : Rˣ) :
    Matrix (Fin 2) (Fin 2) R :=
  !![(↑u⁻¹ : R), (↑u⁻¹ : R) * A 0 1;
     B 1 0 * (↑u⁻¹ : R), 1 + B 1 0 * (↑u⁻¹ : R) * A 0 1]

theorem redheffer_denom_eq_schurComp00 (A B : Matrix (Fin 2) (Fin 2) R) :
    schurComp00 (redhefferFeedbackMat A B) 1 = 1 - A 0 1 * B 1 0 := by
  simp [schurComp00, redhefferFeedbackMat]

theorem redhefferFeedbackMat_mul_inv (A B : Matrix (Fin 2) (Fin 2) R) (u : Rˣ)
    (hu : (u : R) = 1 - A 0 1 * B 1 0) :
    redhefferFeedbackMat A B * redhefferFeedbackInv A B u = 1 := by
  have hL : (1 - A 0 1 * B 1 0) * (↑u⁻¹ : R) = 1 := by rw [← hu, Units.mul_inv]
  have hL' : A 0 1 * (B 1 0 * (↑u⁻¹ : R)) = (↑u⁻¹ : R) - 1 := by
    calc
      A 0 1 * (B 1 0 * (↑u⁻¹ : R))
          = (↑u⁻¹ : R) - (1 - A 0 1 * B 1 0) * (↑u⁻¹ : R) := by noncomm_ring
      _ = (↑u⁻¹ : R) - 1 := by rw [hL]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [redhefferFeedbackMat, redhefferFeedbackInv, Matrix.mul_apply, Fin.sum_univ_two]
  · noncomm_ring [hL']
  · rw [← sub_eq_add_neg]
    calc
      (↑u⁻¹ : R) * A 0 1 - A 0 1 * (1 + B 1 0 * (↑u⁻¹ : R) * A 0 1)
          = (↑u⁻¹ : R) * A 0 1 - A 0 1 - A 0 1 * (B 1 0 * (↑u⁻¹ : R)) * A 0 1 := by noncomm_ring
      _ = (↑u⁻¹ : R) * A 0 1 - A 0 1 - ((↑u⁻¹ : R) - 1) * A 0 1 := by rw [hL']
      _ = 0 := by noncomm_ring
  · noncomm_ring [hL']

theorem redhefferFeedbackInv_mul_mat (A B : Matrix (Fin 2) (Fin 2) R) (u : Rˣ)
    (hu : (u : R) = 1 - A 0 1 * B 1 0) :
    redhefferFeedbackInv A B u * redhefferFeedbackMat A B = 1 := by
  have hR : (↑u⁻¹ : R) * (1 - A 0 1 * B 1 0) = 1 := by rw [← hu, Units.inv_mul]
  have hR' : (↑u⁻¹ : R) * A 0 1 * B 1 0 = (↑u⁻¹ : R) - 1 := by
    calc
      (↑u⁻¹ : R) * A 0 1 * B 1 0
          = (↑u⁻¹ : R) - (↑u⁻¹ : R) * (1 - A 0 1 * B 1 0) := by noncomm_ring
      _ = (↑u⁻¹ : R) - 1 := by rw [hR]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [redhefferFeedbackMat, redhefferFeedbackInv, Matrix.mul_apply, Fin.sum_univ_two]
  · noncomm_ring [hR']
  · rw [← sub_eq_add_neg]
    calc
      B 1 0 * (↑u⁻¹ : R) - (1 + B 1 0 * (↑u⁻¹ : R) * A 0 1) * B 1 0
          = B 1 0 * (↑u⁻¹ : R) - B 1 0 - B 1 0 * ((↑u⁻¹ : R) * A 0 1 * B 1 0) := by noncomm_ring
      _ = B 1 0 * (↑u⁻¹ : R) - B 1 0 - B 1 0 * ((↑u⁻¹ : R) - 1) := by rw [hR']
      _ = 0 := by noncomm_ring

/-- Exact identification of `RedhefferFeedback.redheffer` with the `2 × 2` block Schur
complement eliminating internal waves `(p, q)` from the feedback coupling block. -/
theorem redheffer_eq_schur_coupling (A B : Matrix (Fin 2) (Fin 2) R) (u : Rˣ) :
    RedhefferFeedback.redheffer A B u =
      !![0, B 0 1; A 1 0, 0] -
        !![-B 0 0, 0; 0, -A 1 1] * redhefferFeedbackInv A B u * !![A 0 0, 0; 0, B 1 1] := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [RedhefferFeedback.redheffer, redhefferFeedbackInv] <;>
    noncomm_ring

theorem redheffer_waves_eq_feedbackInv_mulVec (A B : Matrix (Fin 2) (Fin 2) R) (u : Rˣ)
    (x y : R) :
    ![RedhefferFeedback.forwardWave A B u x y, RedhefferFeedback.backwardWave A B u x y] =
      (redhefferFeedbackInv A B u).mulVec ![A 0 0 * x, B 1 1 * y] := by
  ext i
  fin_cases i <;>
    simp [RedhefferFeedback.forwardWave, RedhefferFeedback.backwardWave,
      redhefferFeedbackInv, Matrix.mulVec, dotProduct, Fin.sum_univ_two] <;>
    noncomm_ring

end RedhefferBridge

section PotapovGinzburgSchurBridge

open InfoGeometry.OperatorAlgebra.PeirceSpine
open InfoGeometry.OperatorAlgebra.PeircePotapovGinzburgCayley

section StarRing

variable {A : Type*} [Ring A] [StarRing A]

/-- The `2 × 2` Gram block matrix whose `0,0` Schur complement at `1` equals the
Potapov–Ginzburg transfer defect `invS P - star W * invS P * W`. -/
def pgGramBlock (P W : A) : Matrix (Fin 2) (Fin 2) A :=
  !![star (pgDenominator P W) * pgDenominator P W, star (pgNumerator P W);
     pgNumerator P W, 1]

theorem pg_transferDefect_eq_schurComp00 {P : A} (hP : IsStarProjection P) (W : A) :
    schurComp00 (pgGramBlock P W) 1 = transferDefect (invS P) W := by
  simp only [schurComp00, pgGramBlock, Matrix.of_apply, Matrix.cons_val_zero,
    Matrix.cons_val_one, Units.val_one, inv_one, mul_one, transferDefect]
  exact pg_polynomial_kernel hP W W

end StarRing

section Order

variable {A : Type*} [Ring A] [StarRing A] [PartialOrder A] [StarOrderedRing A]

/-- Expresses `PeircePotapovGinzburgCayley.pg_contractive_iff` and `transferDefect`
positivity as `2 × 2` block Schur positivity in `StarOrderedRing A`. -/
theorem pg_defect_schur_bridge {P : A} (hP : IsStarProjection P)
    (W : A) (u : Aˣ) (hu : (u : A) = pgDenominator P W) :
    (star (pgTransform P W u) * pgTransform P W u ≤ 1 ↔
        star W * invS P * W ≤ invS P) ∧
      (star W * invS P * W ≤ invS P ↔
        0 ≤ schurComp00 !![1, star (pgTransform P W u); pgTransform P W u, 1] 1) ∧
      (0 ≤ schurComp00 !![1, star (pgTransform P W u); pgTransform P W u, 1] 1 ↔
        (∀ x y : A, 0 ≤ matrix2QuadForm
          !![1, star (pgTransform P W u); pgTransform P W u, 1] x y)) ∧
      ((∀ x y : A, 0 ≤ matrix2QuadForm
          !![1, star (pgTransform P W u); pgTransform P W u, 1] x y) ↔
        ∀ x y : A, 0 ≤ matrix2QuadForm (pgGramBlock P W) x y) := by
  have h1 : star (pgTransform P W u) * pgTransform P W u ≤ 1 ↔
      star W * invS P * W ≤ invS P := pg_contractive_iff hP W u hu
  have hScatSchur :
      schurComp00 !![1, star (pgTransform P W u); pgTransform P W u, 1] 1 =
        1 - star (pgTransform P W u) * pgTransform P W u := by
    simp [schurComp00]
  have h2 : star W * invS P * W ≤ invS P ↔
      0 ≤ schurComp00 !![1, star (pgTransform P W u); pgTransform P W u, 1] 1 := by
    rw [hScatSchur, sub_nonneg, h1]
  have h3 : 0 ≤ schurComp00 !![1, star (pgTransform P W u); pgTransform P W u, 1] 1 ↔
      ∀ x y : A, 0 ≤ matrix2QuadForm
        !![1, star (pgTransform P W u); pgTransform P W u, 1] x y := by
    have h := schur_nonneg_iff
      !![1, star (pgTransform P W u); pgTransform P W u, 1] 1 rfl (by simp)
    simpa [matrix2QuadForm, zero_le_one] using h.symm
  have h4 : (∀ x y : A, 0 ≤ matrix2QuadForm
        !![1, star (pgTransform P W u); pgTransform P W u, 1] x y) ↔
      ∀ x y : A, 0 ≤ matrix2QuadForm (pgGramBlock P W) x y := by
    have hGram := schur_nonneg_iff (pgGramBlock P W) 1 (by simp [pgGramBlock]) (by simp [pgGramBlock])
    rw [pg_transferDefect_eq_schurComp00 hP W] at hGram
    have hGram' : (∀ x y : A, 0 ≤ matrix2QuadForm (pgGramBlock P W) x y) ↔
        0 ≤ transferDefect (invS P) W := by
      simpa [pgGramBlock, matrix2QuadForm, zero_le_one] using hGram
    rw [← h3, ← h2, hGram', transferDefect, sub_nonneg]
  exact ⟨h1, h2, h3, h4⟩

/-- Expresses `PotapovGinzburgCStar.BiContractive` as the pair of `2 × 2` Peirce block
Schur positivity conditions for `W` and `star W`. -/
theorem pg_bicontractive_schur_bridge {P : A} (hP : IsStarProjection P) (W : A) :
    PotapovGinzburgCStar.BiContractive P W ↔
      (∀ x y : A, 0 ≤ matrix2QuadForm (pgGramBlock P W) x y) ∧
        (∀ x y : A, 0 ≤ matrix2QuadForm (pgGramBlock P (star W)) x y) := by
  have hR := schur_nonneg_iff (pgGramBlock P W) 1 (by simp [pgGramBlock]) (by simp [pgGramBlock])
  have hL := schur_nonneg_iff (pgGramBlock P (star W)) 1
    (by simp [pgGramBlock]) (by simp [pgGramBlock])
  rw [pg_transferDefect_eq_schurComp00 hP W, transferDefect] at hR
  rw [pg_transferDefect_eq_schurComp00 hP (star W), transferDefect, star_star] at hL
  have hR' : star W * invS P * W ≤ invS P ↔
      ∀ x y : A, 0 ≤ matrix2QuadForm (pgGramBlock P W) x y := by
    simpa [pgGramBlock, matrix2QuadForm, zero_le_one, sub_nonneg] using hR.symm
  have hL' : W * invS P * star W ≤ invS P ↔
      ∀ x y : A, 0 ≤ matrix2QuadForm (pgGramBlock P (star W)) x y := by
    simpa [pgGramBlock, matrix2QuadForm, zero_le_one, sub_nonneg] using hL.symm
  unfold PotapovGinzburgCStar.BiContractive PotapovGinzburgCStar.fundamental
  rw [hR', hL']

end Order

section CStar

variable {A : Type*} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]

/-- In a unital `C*`-algebra, `PotapovGinzburgCStar.BiContractive` automatically certifies
invertibility of the PG denominator and nonnegativity of both Schur complements of the
scattering contraction matrix `[[1, T⋆], [T, 1]]`. -/
theorem pg_cstar_bicontractive_schur_positive {P : A} (hP : IsStarProjection P) (W : A)
    (hBi : PotapovGinzburgCStar.BiContractive P W) :
    let hD : IsUnit (InfoGeometry.Algebra.PotapovGinzburg.denominator P W) :=
      PotapovGinzburgCStar.isUnit_denominator_of_biContractive P W hP hBi
    let T : A := InfoGeometry.Algebra.PotapovGinzburg.transform P W hD
    0 ≤ schurComp00 !![1, star T; T, 1] 1 ∧
      0 ≤ schurComp11 !![1, star T; T, 1] 1 := by
  intro hD T
  have h1 : star T * T ≤ 1 :=
    PotapovGinzburgCStar.transform_star_mul_le_one P W hP hD hBi.1
  have h2 : T * star T ≤ 1 :=
    PotapovGinzburgCStar.transform_mul_star_le_one P W hP hD hBi.1
  exact ⟨by simpa [schurComp00, sub_nonneg] using h1,
    by simpa [schurComp11, sub_nonneg] using h2⟩

end CStar

end PotapovGinzburgSchurBridge

section HomogeneousCayleyBridge

section RingCayley

variable {A : Type*} [Ring A]

/-- `2 × 2` block matrix whose `0,0` Schur complement at `1 + (2Q - 1)(2P - 1)` is the
Cayley transform `(1 - (2Q - 1)(2P - 1))(1 + (2Q - 1)(2P - 1))⁻¹`. -/
def cayleySchurBlock (P Q : A) : Matrix (Fin 2) (Fin 2) A :=
  !![-1, -2; 1, 1 + (2 * Q - 1) * (2 * P - 1)]

/-- Connects `HomogeneousPeirceMorrisonCayley.relative_cayley_certified` to `2 × 2` idempotent
Schur elimination over an arbitrary associative ring. -/
theorem homogeneous_cayley_schur_bridge (P Q : A)
    (hP : P * P = P) (hQ : Q * Q = Q)
    (bUnit kUnit : Aˣ)
    (hb : (bUnit : A) = HomogeneousPeirceMorrisonCayley.compatibility P Q)
    (hk : (kUnit : A) = 1 + (2 * Q - 1) * (2 * P - 1)) :
    schurComp00 (cayleySchurBlock P Q) kUnit =
      (↑bUnit⁻¹ : A) * HomogeneousPeirceMorrisonCayley.relative P Q := by
  have hCay := HomogeneousPeirceMorrisonCayley.relative_cayley_certified P Q hP hQ bUnit kUnit hb hk
  have hId : -1 - (-2 : A) * (↑kUnit⁻¹ : A) * 1 =
      (1 - (2 * Q - 1) * (2 * P - 1)) * (↑kUnit⁻¹ : A) := by
    calc
      -1 - (-2 : A) * (↑kUnit⁻¹ : A) * 1
          = (-((↑kUnit : A)) + 2) * (↑kUnit⁻¹ : A) := by
            conv_rhs => rw [add_mul, neg_mul, Units.mul_inv]
            noncomm_ring
      _ = (1 - (2 * Q - 1) * (2 * P - 1)) * (↑kUnit⁻¹ : A) := by
            rw [hk, ← one_add_one_eq_two]
            congr 1
            noncomm_ring
  calc
    schurComp00 (cayleySchurBlock P Q) kUnit
        = -1 - (-2 : A) * (↑kUnit⁻¹ : A) * 1 := by simp [schurComp00, cayleySchurBlock]
    _ = (1 - (2 * Q - 1) * (2 * P - 1)) * (↑kUnit⁻¹ : A) := hId
    _ = (↑bUnit⁻¹ : A) * HomogeneousPeirceMorrisonCayley.relative P Q := hCay.symm

end RingCayley

section MorrisonSchur

variable {R : Type*} [CommRing R]
variable {V : Type*} [AddCommGroup V] [Module R V]

/-- Rank-1 Schur elimination projection `id - (h u)⁻¹ • (u ⊗ h)` annihilating `h`. -/
def morrisonSchurElim (u : V) (h : V →ₗ[R] R) (c : Rˣ) : V →ₗ[R] V :=
  LinearMap.id - (↑c⁻¹ : R) • HomogeneousPeirceMorrisonCayley.rankOne u h

theorem morrisonSchurElim_apply (u : V) (h : V →ₗ[R] R) (c : Rˣ) (v : V) :
    morrisonSchurElim u h c v = v - ((↑c⁻¹ : R) * h v) • u := by
  simp [morrisonSchurElim, HomogeneousPeirceMorrisonCayley.rankOne, smul_smul]

theorem morrisonSchurElim_annihilates (u : V) (h : V →ₗ[R] R) (c : Rˣ)
    (hc : (c : R) = h u) (v : V) :
    h (morrisonSchurElim u h c v) = 0 := by
  rw [morrisonSchurElim_apply, map_sub, map_smul, smul_eq_mul, ← hc]
  have h1 : (c : R) * ((↑c⁻¹ : R) * h v) = h v := by
    rw [← mul_assoc, Units.mul_inv, one_mul]
  rw [mul_comm _ (c : R), h1, sub_self]

theorem morrisonSchurElim_idem (u : V) (h : V →ₗ[R] R) (c : Rˣ)
    (hc : (c : R) = h u) (v : V) :
    morrisonSchurElim u h c (morrisonSchurElim u h c v) = morrisonSchurElim u h c v := by
  rw [morrisonSchurElim_apply, morrisonSchurElim_annihilates u h c hc v, mul_zero, zero_smul,
    sub_zero]

/-- Connects `HomogeneousPeirceMorrisonCayley.constrainedMobility` directly to rank-1
Schur elimination `morrisonSchurElim` and `2 × 2` scalar Schur complement. -/
theorem constrainedMobility_eq_schurElim
    (G : (V →ₗ[R] R) →ₗ[R] V) (h k : V →ₗ[R] R) (c : Rˣ) (hc : (c : R) = h (G h)) :
    HomogeneousPeirceMorrisonCayley.constrainedMobility G h k =
      (c : R) • morrisonSchurElim (G h) h c (G k) := by
  rw [morrisonSchurElim_apply, smul_sub, smul_smul]
  have h1 : (c : R) * ((↑c⁻¹ : R) * h (G k)) = h (G k) := by
    rw [← mul_assoc, Units.mul_inv, one_mul]
  rw [h1, hc]
  rfl

theorem constrainedMobility_functional_eq_schurComp00
    (G : (V →ₗ[R] R) →ₗ[R] V) (h k ℓ : V →ₗ[R] R) (c : Rˣ) (hc : (c : R) = h (G h)) :
    (↑c⁻¹ : R) * ℓ (HomogeneousPeirceMorrisonCayley.constrainedMobility G h k) =
      schurComp00 !![ℓ (G k), ℓ (G h); h (G k), h (G h)] c := by
  rw [constrainedMobility_eq_schurElim G h k c hc, map_smul, smul_eq_mul, ← mul_assoc,
    Units.inv_mul, one_mul, morrisonSchurElim_apply, map_sub, map_smul, smul_eq_mul]
  simp [schurComp00]
  ring

end MorrisonSchur

end HomogeneousCayleyBridge

end Bridges

/-! ### 3. Noncommutative Darboux Factorization & Cartan Curvature Transport -/

section DarbouxFactorization

section RingIntertwining

variable {A : Type*} [Ring A]

/-- Left Darboux intertwining `B₁ (A₁ B₁ + c) = (B₁ A₁ + c) B₁` for central `c`. -/
theorem darboux_intertwine_left (A₁ B₁ c : A) (hcB : B₁ * c = c * B₁) :
    B₁ * (A₁ * B₁ + c) = (B₁ * A₁ + c) * B₁ := by
  noncomm_ring [hcB]

/-- Right Darboux intertwining `A₁ (B₁ A₁ + c) = (A₁ B₁ + c) A₁` for central `c`. -/
theorem darboux_intertwine_right (A₁ B₁ c : A) (hcA : A₁ * c = c * A₁) :
    A₁ * (B₁ * A₁ + c) = (A₁ * B₁ + c) * A₁ := by
  noncomm_ring [hcA]

/-- Two-step Darboux / Crum factorization chain over an arbitrary `[Ring A]`. -/
theorem darboux_two_step_factorization
    (A₁ B₁ A₂ B₂ c₁ c₂ : A)
    (hc₁A : A₁ * c₁ = c₁ * A₁) (hc₁B : B₁ * c₁ = c₁ * B₁)
    (hc₂B : B₂ * c₂ = c₂ * B₂)
    (hc₂B₁ : B₁ * c₂ = c₂ * B₁)
    (hc₁A₂ : A₂ * c₁ = c₁ * A₂) (hc₂A₂ : A₂ * c₂ = c₂ * A₂)
    (hChain : B₁ * A₁ + c₁ = A₂ * B₂ + c₂) :
    let H₀ := A₁ * B₁ + c₁
    let H₂ := B₂ * A₂ + c₂
    (B₂ * B₁) * H₀ = H₂ * (B₂ * B₁) ∧
      (A₁ * A₂) * H₂ = H₀ * (A₁ * A₂) ∧
      (A₁ * A₂) * (B₂ * B₁) = (H₀ - c₁) * (H₀ - c₂) ∧
      (B₂ * B₁) * (A₁ * A₂) = (H₂ - c₂) * (H₂ - c₁) := by
  intro H₀ H₂
  have hB₁ : B₁ * H₀ = (A₂ * B₂ + c₂) * B₁ := by
    rw [← hChain]
    exact darboux_intertwine_left A₁ B₁ c₁ hc₁B
  have hB₂ : B₂ * (A₂ * B₂ + c₂) = H₂ * B₂ := darboux_intertwine_left A₂ B₂ c₂ hc₂B
  have hA₂ : A₂ * H₂ = (B₁ * A₁ + c₁) * A₂ := by
    rw [hChain]
    exact darboux_intertwine_right A₂ B₂ c₂ hc₂A₂
  have hA₁ : A₁ * (B₁ * A₁ + c₁) = H₀ * A₁ := darboux_intertwine_right A₁ B₁ c₁ hc₁A
  have hA₂B₂ : A₂ * B₂ = B₁ * A₁ + c₁ - c₂ := eq_sub_of_add_eq hChain.symm
  have hB₁A₁ : B₁ * A₁ = A₂ * B₂ + c₂ - c₁ := eq_sub_of_add_eq hChain
  refine ⟨?_, ?_, ?_, ?_⟩
  · calc
      (B₂ * B₁) * H₀ = B₂ * (B₁ * H₀) := by rw [mul_assoc]
      _ = B₂ * ((A₂ * B₂ + c₂) * B₁) := by rw [hB₁]
      _ = (B₂ * (A₂ * B₂ + c₂)) * B₁ := by rw [← mul_assoc]
      _ = H₂ * (B₂ * B₁) := by rw [hB₂, mul_assoc]
  · calc
      (A₁ * A₂) * H₂ = A₁ * (A₂ * H₂) := by rw [mul_assoc]
      _ = A₁ * ((B₁ * A₁ + c₁) * A₂) := by rw [hA₂]
      _ = (A₁ * (B₁ * A₁ + c₁)) * A₂ := by rw [← mul_assoc]
      _ = H₀ * (A₁ * A₂) := by rw [hA₁, mul_assoc]
  · calc
      (A₁ * A₂) * (B₂ * B₁) = A₁ * (A₂ * B₂) * B₁ := by simp only [mul_assoc]
      _ = A₁ * (B₁ * A₁ + c₁ - c₂) * B₁ := by rw [hA₂B₂]
      _ = A₁ * B₁ * A₁ * B₁ + A₁ * (c₁ * B₁) - A₁ * (c₂ * B₁) := by noncomm_ring
      _ = (A₁ * B₁) * (A₁ * B₁) + (A₁ * B₁) * c₁ - (A₁ * B₁) * c₂ := by
          rw [← hc₁B, ← hc₂B₁]; noncomm_ring
      _ = (H₀ - c₁) * (H₀ - c₂) := by simp only [H₀]; noncomm_ring
  · calc
      (B₂ * B₁) * (A₁ * A₂) = B₂ * (B₁ * A₁) * A₂ := by simp only [mul_assoc]
      _ = B₂ * (A₂ * B₂ + c₂ - c₁) * A₂ := by rw [hB₁A₁]
      _ = B₂ * A₂ * B₂ * A₂ + B₂ * (c₂ * A₂) - B₂ * (c₁ * A₂) := by noncomm_ring
      _ = (B₂ * A₂) * (B₂ * A₂) + (B₂ * A₂) * c₂ - (B₂ * A₂) * c₁ := by
          rw [← hc₂A₂, ← hc₁A₂]; noncomm_ring
      _ = (H₂ - c₂) * (H₂ - c₁) := by simp only [H₂]; noncomm_ring

end RingIntertwining

section ResolventCovariance

variable {R A : Type*} [CommRing R] [Ring A] [Algebra R A]

/-- Constructs the partner resolvent unit `(λ • 1 - B₁ * A₁)⁻¹` from `u = (λ • 1 - A₁ * B₁)`
via Jacobson's identity `λ⁻¹ (1 + B₁ u⁻¹ A₁)`. -/
def darbouxResolventUnit (A₁ B₁ : A) (lam : Rˣ) (u : Aˣ)
    (hu : (u : A) = (lam : R) • (1 : A) - A₁ * B₁) : Aˣ where
  val := (lam : R) • (1 : A) - B₁ * A₁
  inv := (↑lam⁻¹ : R) • ((1 : A) + B₁ * (↑u⁻¹ : A) * A₁)
  val_inv := by
    have hABu : A₁ * B₁ * (↑u⁻¹ : A) = (lam : R) • (↑u⁻¹ : A) - 1 := by
      have hMul : ((lam : R) • (1 : A) - A₁ * B₁) * (↑u⁻¹ : A) = 1 := by
        rw [← hu, Units.mul_inv]
      rw [sub_mul, smul_mul_assoc, one_mul] at hMul
      exact eq_sub_of_add_eq (by
        calc
          A₁ * B₁ * (↑u⁻¹ : A) + 1 = A₁ * B₁ * (↑u⁻¹ : A) + ((lam : R) • (↑u⁻¹ : A) - A₁ * B₁ * (↑u⁻¹ : A)) := by
            rw [hMul]
          _ = (lam : R) • (↑u⁻¹ : A) := by noncomm_ring)
    have hInner : ((lam : R) • (1 : A) - B₁ * A₁) * (1 + B₁ * (↑u⁻¹ : A) * A₁) =
        (lam : R) • (1 : A) := by
      calc
        ((lam : R) • (1 : A) - B₁ * A₁) * (1 + B₁ * (↑u⁻¹ : A) * A₁)
            = (lam : R) • (1 : A) + (lam : R) • (B₁ * (↑u⁻¹ : A) * A₁) - B₁ * A₁ -
                B₁ * (A₁ * B₁ * (↑u⁻¹ : A)) * A₁ := by
              simp only [sub_mul, mul_add, mul_one, smul_mul_assoc, one_mul, mul_assoc]
              abel
        _ = (lam : R) • (1 : A) + (lam : R) • (B₁ * (↑u⁻¹ : A) * A₁) - B₁ * A₁ -
              B₁ * ((lam : R) • (↑u⁻¹ : A) - 1) * A₁ := by
            rw [hABu]
        _ = (lam : R) • (1 : A) := by
            simp only [mul_sub, sub_mul, mul_smul_comm, smul_mul_assoc, mul_one]
            abel
    rw [mul_smul_comm, hInner, smul_smul, Units.inv_mul, one_smul]
  inv_val := by
    have huAB : (↑u⁻¹ : A) * A₁ * B₁ = (lam : R) • (↑u⁻¹ : A) - 1 := by
      have hMul : (↑u⁻¹ : A) * ((lam : R) • (1 : A) - A₁ * B₁) = 1 := by
        rw [← hu, Units.inv_mul]
      rw [mul_sub, mul_smul_comm, mul_one, ← mul_assoc] at hMul
      exact eq_sub_of_add_eq (by
        calc
          (↑u⁻¹ : A) * A₁ * B₁ + 1 = (↑u⁻¹ : A) * A₁ * B₁ + ((lam : R) • (↑u⁻¹ : A) - (↑u⁻¹ : A) * A₁ * B₁) := by
            rw [hMul]
          _ = (lam : R) • (↑u⁻¹ : A) := by noncomm_ring)
    have hInner : (1 + B₁ * (↑u⁻¹ : A) * A₁) * ((lam : R) • (1 : A) - B₁ * A₁) =
        (lam : R) • (1 : A) := by
      calc
        (1 + B₁ * (↑u⁻¹ : A) * A₁) * ((lam : R) • (1 : A) - B₁ * A₁)
            = (lam : R) • (1 : A) - B₁ * A₁ + (lam : R) • (B₁ * (↑u⁻¹ : A) * A₁) -
                B₁ * ((↑u⁻¹ : A) * A₁ * B₁) * A₁ := by
              simp only [add_mul, mul_sub, one_mul, mul_smul_comm, smul_add, mul_one, mul_assoc]
              abel
        _ = (lam : R) • (1 : A) - B₁ * A₁ + (lam : R) • (B₁ * (↑u⁻¹ : A) * A₁) -
              B₁ * ((lam : R) • (↑u⁻¹ : A) - 1) * A₁ := by
            rw [huAB]
        _ = (lam : R) • (1 : A) := by
            simp only [mul_sub, sub_mul, mul_smul_comm, smul_mul_assoc, mul_one]
            abel
    rw [smul_mul_assoc, hInner, smul_smul, Units.inv_mul, one_smul]

@[simp]
theorem darbouxResolventUnit_val (A₁ B₁ : A) (lam : Rˣ) (u : Aˣ)
    (hu : (u : A) = (lam : R) • (1 : A) - A₁ * B₁) :
    (darbouxResolventUnit A₁ B₁ lam u hu : A) = (lam : R) • (1 : A) - B₁ * A₁ :=
  rfl

/-- Resolvent intertwining under Darboux factorization: both `B₁` and `A₁` intertwine the
partner resolvents `(λ • 1 - A₁ B₁)⁻¹` and `(λ • 1 - B₁ A₁)⁻¹`. -/
theorem darboux_resolvent_covariance (A₁ B₁ : A) (lam : Rˣ) (u : Aˣ)
    (hu : (u : A) = (lam : R) • (1 : A) - A₁ * B₁) :
    let v := darbouxResolventUnit A₁ B₁ lam u hu
    B₁ * (↑u⁻¹ : A) = (↑v⁻¹ : A) * B₁ ∧
      A₁ * (↑v⁻¹ : A) = (↑u⁻¹ : A) * A₁ := by
  intro v
  have hInterL : B₁ * (u : A) = (v : A) * B₁ := by
    rw [hu, darbouxResolventUnit_val, mul_sub, sub_mul, mul_smul_comm, smul_mul_assoc,
      mul_one, one_mul, mul_assoc]
  have hInterR : A₁ * (v : A) = (u : A) * A₁ := by
    rw [hu, darbouxResolventUnit_val, mul_sub, sub_mul, mul_smul_comm, smul_mul_assoc,
      mul_one, one_mul, mul_assoc]
  constructor
  · calc
      B₁ * (↑u⁻¹ : A) = (↑v⁻¹ : A) * ((v : A) * B₁) * (↑u⁻¹ : A) := by
        rw [← mul_assoc, Units.inv_mul, one_mul]
      _ = (↑v⁻¹ : A) * (B₁ * (u : A)) * (↑u⁻¹ : A) := by rw [← hInterL]
      _ = (↑v⁻¹ : A) * B₁ := by rw [mul_assoc (↑v⁻¹ : A), mul_assoc B₁, Units.mul_inv, mul_one]
  · calc
      A₁ * (↑v⁻¹ : A) = (↑u⁻¹ : A) * ((u : A) * A₁) * (↑v⁻¹ : A) := by
        rw [← mul_assoc, Units.inv_mul, one_mul]
      _ = (↑u⁻¹ : A) * (A₁ * (v : A)) * (↑v⁻¹ : A) := by rw [← hInterR]
      _ = (↑u⁻¹ : A) * A₁ := by rw [mul_assoc (↑u⁻¹ : A), mul_assoc A₁, Units.mul_inv, mul_one]

end ResolventCovariance

section CartanCurvature

/-- Commuting pair of additive ring derivations `d₁, d₂ : A →+ A`. -/
structure AlgDerivationPair (A : Type*) [Ring A] where
  d₁ : A →+ A
  d₂ : A →+ A
  leibniz₁ : ∀ x y : A, d₁ (x * y) = d₁ x * y + x * d₁ y
  leibniz₂ : ∀ x y : A, d₂ (x * y) = d₂ x * y + x * d₂ y
  comm : ∀ x : A, d₁ (d₂ x) = d₂ (d₁ x)

namespace AlgDerivationPair

variable {A : Type*} [Ring A]

theorem d₁_one (D : AlgDerivationPair A) : D.d₁ 1 = 0 := by
  have h := D.leibniz₁ 1 1
  rw [one_mul, one_mul, mul_one] at h
  have h0 : D.d₁ 1 + 0 = D.d₁ 1 + D.d₁ 1 := by simpa using h
  exact (add_left_cancel h0).symm

theorem d₂_one (D : AlgDerivationPair A) : D.d₂ 1 = 0 := by
  have h := D.leibniz₂ 1 1
  rw [one_mul, one_mul, mul_one] at h
  have h0 : D.d₂ 1 + 0 = D.d₂ 1 + D.d₂ 1 := by simpa using h
  exact (add_left_cancel h0).symm

/-- Construct a commuting `AlgDerivationPair` from two commuting elements `X₁, X₂ : A` via
inner commutator derivations `x ↦ Xᵢ * x - x * Xᵢ`. -/
def ofCommuting (X₁ X₂ : A) (hComm : X₁ * X₂ = X₂ * X₁) : AlgDerivationPair A where
  d₁ :=
    { toFun := fun x => X₁ * x - x * X₁
      map_zero' := by simp
      map_add' := fun x y => by noncomm_ring }
  d₂ :=
    { toFun := fun x => X₂ * x - x * X₂
      map_zero' := by simp
      map_add' := fun x y => by noncomm_ring }
  leibniz₁ := fun x y => by
    dsimp
    noncomm_ring
  leibniz₂ := fun x y => by
    dsimp
    noncomm_ring
  comm := fun x => by
    dsimp
    have hComm' : X₁ * (X₂ * x) = X₂ * (X₁ * x) := by
      rw [← mul_assoc, hComm, mul_assoc]
    have hComm'' : x * (X₁ * X₂) = x * (X₂ * X₁) := by
      rw [hComm]
    noncomm_ring [hComm, hComm', hComm'']

end AlgDerivationPair

variable {A : Type*} [Ring A]

/-- Noncommutative derivation formula for unit inversion: `d (g⁻¹) = -g⁻¹ (d g) g⁻¹`. -/
theorem deriv_unit_inv (D : AlgDerivationPair A) (g : Aˣ) :
    D.d₁ (↑g⁻¹ : A) = -(↑g⁻¹ : A) * D.d₁ (g : A) * (↑g⁻¹ : A) ∧
      D.d₂ (↑g⁻¹ : A) = -(↑g⁻¹ : A) * D.d₂ (g : A) * (↑g⁻¹ : A) := by
  constructor
  · have h := D.leibniz₁ (↑g⁻¹ : A) (g : A)
    rw [Units.inv_mul, D.d₁_one] at h
    have h1 : D.d₁ (↑g⁻¹ : A) * (g : A) = -(↑g⁻¹ : A) * D.d₁ (g : A) := by
      have h' := eq_neg_of_add_eq_zero_left h.symm
      simpa only [neg_mul] using h'
    calc
      D.d₁ (↑g⁻¹ : A) = (D.d₁ (↑g⁻¹ : A) * (g : A)) * (↑g⁻¹ : A) := by
        rw [mul_assoc, Units.mul_inv, mul_one]
      _ = -(↑g⁻¹ : A) * D.d₁ (g : A) * (↑g⁻¹ : A) := by rw [h1]
  · have h := D.leibniz₂ (↑g⁻¹ : A) (g : A)
    rw [Units.inv_mul, D.d₂_one] at h
    have h2 : D.d₂ (↑g⁻¹ : A) * (g : A) = -(↑g⁻¹ : A) * D.d₂ (g : A) := by
      have h' := eq_neg_of_add_eq_zero_left h.symm
      simpa only [neg_mul] using h'
    calc
      D.d₂ (↑g⁻¹ : A) = (D.d₂ (↑g⁻¹ : A) * (g : A)) * (↑g⁻¹ : A) := by
        rw [mul_assoc, Units.mul_inv, mul_one]
      _ = -(↑g⁻¹ : A) * D.d₂ (g : A) * (↑g⁻¹ : A) := by rw [h2]

/-- Noncommutative Cartan curvature `d₁ Ω₂ - d₂ Ω₁ + [Ω₁, Ω₂]`. -/
def cartanCurvature (D : AlgDerivationPair A) (Ω₁ Ω₂ : A) : A :=
  D.d₁ Ω₂ - D.d₂ Ω₁ + (Ω₁ * Ω₂ - Ω₂ * Ω₁)

/-- Gauge-transformed connection component `g⁻¹ Ω g + g⁻¹ d g`. -/
def gaugeConn (d : A →+ A) (g : Aˣ) (Ω : A) : A :=
  (↑g⁻¹ : A) * Ω * (g : A) + (↑g⁻¹ : A) * d (g : A)

/-- Maurer–Cartan flatness: `cartanCurvature D (g⁻¹ d₁ g) (g⁻¹ d₂ g) = 0` for any unit `g : Aˣ`. -/
theorem maurerCartan_flat (D : AlgDerivationPair A) (g : Aˣ) :
    cartanCurvature D ((↑g⁻¹ : A) * D.d₁ (g : A)) ((↑g⁻¹ : A) * D.d₂ (g : A)) = 0 := by
  have hInv := deriv_unit_inv D g
  have hd12 : D.d₁ ((↑g⁻¹ : A) * D.d₂ (g : A)) =
      -((↑g⁻¹ : A) * D.d₁ (g : A)) * ((↑g⁻¹ : A) * D.d₂ (g : A)) +
        (↑g⁻¹ : A) * D.d₁ (D.d₂ (g : A)) := by
    rw [D.leibniz₁, hInv.1]
    noncomm_ring
  have hd21 : D.d₂ ((↑g⁻¹ : A) * D.d₁ (g : A)) =
      -((↑g⁻¹ : A) * D.d₂ (g : A)) * ((↑g⁻¹ : A) * D.d₁ (g : A)) +
        (↑g⁻¹ : A) * D.d₂ (D.d₁ (g : A)) := by
    rw [D.leibniz₂, hInv.2]
    noncomm_ring
  unfold cartanCurvature
  rw [hd12, hd21, D.comm (g : A)]
  noncomm_ring

/-- Exact noncommutative Cartan curvature gauge transport:
`F(g⁻¹ Ω g + g⁻¹ d g) = g⁻¹ F(Ω) g`. -/
theorem cartanCurvature_gauge_transport (D : AlgDerivationPair A) (g : Aˣ) (Ω₁ Ω₂ : A) :
    cartanCurvature D (gaugeConn D.d₁ g Ω₁) (gaugeConn D.d₂ g Ω₂) =
      (↑g⁻¹ : A) * cartanCurvature D Ω₁ Ω₂ * (g : A) := by
  have hInv := deriv_unit_inv D g
  have hgg : (g : A) * (↑g⁻¹ : A) = 1 := Units.mul_inv g
  have h12 : D.d₁ ((↑g⁻¹ : A) * Ω₂ * (g : A)) =
      -(↑g⁻¹ : A) * D.d₁ (g : A) * ((↑g⁻¹ : A) * Ω₂ * (g : A)) +
        (↑g⁻¹ : A) * D.d₁ Ω₂ * (g : A) +
        ((↑g⁻¹ : A) * Ω₂ * (g : A)) * ((↑g⁻¹ : A) * D.d₁ (g : A)) := by
    rw [D.leibniz₁, D.leibniz₁, hInv.1]
    calc
      (-(↑g⁻¹ : A) * D.d₁ (g : A) * (↑g⁻¹ : A) * Ω₂ + (↑g⁻¹ : A) * D.d₁ Ω₂) * (g : A) +
          (↑g⁻¹ : A) * Ω₂ * D.d₁ (g : A)
          = -(↑g⁻¹ : A) * D.d₁ (g : A) * ((↑g⁻¹ : A) * Ω₂ * (g : A)) +
              (↑g⁻¹ : A) * D.d₁ Ω₂ * (g : A) +
              (↑g⁻¹ : A) * Ω₂ * ((g : A) * (↑g⁻¹ : A)) * D.d₁ (g : A) := by
            rw [hgg, mul_one]; noncomm_ring
      _ = _ := by noncomm_ring
  have h21 : D.d₂ ((↑g⁻¹ : A) * Ω₁ * (g : A)) =
      -(↑g⁻¹ : A) * D.d₂ (g : A) * ((↑g⁻¹ : A) * Ω₁ * (g : A)) +
        (↑g⁻¹ : A) * D.d₂ Ω₁ * (g : A) +
        ((↑g⁻¹ : A) * Ω₁ * (g : A)) * ((↑g⁻¹ : A) * D.d₂ (g : A)) := by
    rw [D.leibniz₂, D.leibniz₂, hInv.2]
    calc
      (-(↑g⁻¹ : A) * D.d₂ (g : A) * (↑g⁻¹ : A) * Ω₁ + (↑g⁻¹ : A) * D.d₂ Ω₁) * (g : A) +
          (↑g⁻¹ : A) * Ω₁ * D.d₂ (g : A)
          = -(↑g⁻¹ : A) * D.d₂ (g : A) * ((↑g⁻¹ : A) * Ω₁ * (g : A)) +
              (↑g⁻¹ : A) * D.d₂ Ω₁ * (g : A) +
              (↑g⁻¹ : A) * Ω₁ * ((g : A) * (↑g⁻¹ : A)) * D.d₂ (g : A) := by
            rw [hgg, mul_one]; noncomm_ring
      _ = _ := by noncomm_ring
  have hMC := maurerCartan_flat D g
  unfold cartanCurvature at hMC
  have hConj12 : ((↑g⁻¹ : A) * Ω₁ * (g : A)) * ((↑g⁻¹ : A) * Ω₂ * (g : A)) =
      (↑g⁻¹ : A) * (Ω₁ * Ω₂) * (g : A) := by
    calc
      ((↑g⁻¹ : A) * Ω₁ * (g : A)) * ((↑g⁻¹ : A) * Ω₂ * (g : A))
          = (↑g⁻¹ : A) * Ω₁ * ((g : A) * (↑g⁻¹ : A)) * Ω₂ * (g : A) := by
            simp only [mul_assoc]
      _ = (↑g⁻¹ : A) * (Ω₁ * Ω₂) * (g : A) := by rw [hgg, mul_one]; simp only [mul_assoc]
  have hConj21 : ((↑g⁻¹ : A) * Ω₂ * (g : A)) * ((↑g⁻¹ : A) * Ω₁ * (g : A)) =
      (↑g⁻¹ : A) * (Ω₂ * Ω₁) * (g : A) := by
    calc
      ((↑g⁻¹ : A) * Ω₂ * (g : A)) * ((↑g⁻¹ : A) * Ω₁ * (g : A))
          = (↑g⁻¹ : A) * Ω₂ * ((g : A) * (↑g⁻¹ : A)) * Ω₁ * (g : A) := by
            simp only [mul_assoc]
      _ = (↑g⁻¹ : A) * (Ω₂ * Ω₁) * (g : A) := by rw [hgg, mul_one]; simp only [mul_assoc]
  unfold cartanCurvature gaugeConn
  rw [map_add, map_add, h12, h21]
  have hExpand :
      ((↑g⁻¹ : A) * Ω₁ * (g : A) + (↑g⁻¹ : A) * D.d₁ (g : A)) *
          ((↑g⁻¹ : A) * Ω₂ * (g : A) + (↑g⁻¹ : A) * D.d₂ (g : A)) -
        ((↑g⁻¹ : A) * Ω₂ * (g : A) + (↑g⁻¹ : A) * D.d₂ (g : A)) *
          ((↑g⁻¹ : A) * Ω₁ * (g : A) + (↑g⁻¹ : A) * D.d₁ (g : A)) =
      (↑g⁻¹ : A) * (Ω₁ * Ω₂) * (g : A) - (↑g⁻¹ : A) * (Ω₂ * Ω₁) * (g : A) +
        ((↑g⁻¹ : A) * Ω₁ * (g : A)) * ((↑g⁻¹ : A) * D.d₂ (g : A)) +
        ((↑g⁻¹ : A) * D.d₁ (g : A)) * ((↑g⁻¹ : A) * Ω₂ * (g : A)) -
        ((↑g⁻¹ : A) * Ω₂ * (g : A)) * ((↑g⁻¹ : A) * D.d₁ (g : A)) -
        ((↑g⁻¹ : A) * D.d₂ (g : A)) * ((↑g⁻¹ : A) * Ω₁ * (g : A)) +
        (((↑g⁻¹ : A) * D.d₁ (g : A)) * ((↑g⁻¹ : A) * D.d₂ (g : A)) -
          ((↑g⁻¹ : A) * D.d₂ (g : A)) * ((↑g⁻¹ : A) * D.d₁ (g : A))) := by
    rw [← hConj12, ← hConj21]
    noncomm_ring
  rw [hExpand]
  calc
    (-(↑g⁻¹ : A) * D.d₁ (g : A) * ((↑g⁻¹ : A) * Ω₂ * (g : A)) + (↑g⁻¹ : A) * D.d₁ Ω₂ * (g : A) +
          (↑g⁻¹ : A) * Ω₂ * (g : A) * ((↑g⁻¹ : A) * D.d₁ (g : A)) +
          D.d₁ ((↑g⁻¹ : A) * D.d₂ (g : A))) -
        (-(↑g⁻¹ : A) * D.d₂ (g : A) * ((↑g⁻¹ : A) * Ω₁ * (g : A)) + (↑g⁻¹ : A) * D.d₂ Ω₁ * (g : A) +
          (↑g⁻¹ : A) * Ω₁ * (g : A) * ((↑g⁻¹ : A) * D.d₂ (g : A)) +
          D.d₂ ((↑g⁻¹ : A) * D.d₁ (g : A))) +
        ((↑g⁻¹ : A) * (Ω₁ * Ω₂) * (g : A) - (↑g⁻¹ : A) * (Ω₂ * Ω₁) * (g : A) +
          (↑g⁻¹ : A) * Ω₁ * (g : A) * ((↑g⁻¹ : A) * D.d₂ (g : A)) +
          (↑g⁻¹ : A) * D.d₁ (g : A) * ((↑g⁻¹ : A) * Ω₂ * (g : A)) -
          (↑g⁻¹ : A) * Ω₂ * (g : A) * ((↑g⁻¹ : A) * D.d₁ (g : A)) -
          (↑g⁻¹ : A) * D.d₂ (g : A) * ((↑g⁻¹ : A) * Ω₁ * (g : A)) +
          ((↑g⁻¹ : A) * D.d₁ (g : A) * ((↑g⁻¹ : A) * D.d₂ (g : A)) -
            (↑g⁻¹ : A) * D.d₂ (g : A) * ((↑g⁻¹ : A) * D.d₁ (g : A))))
        = (↑g⁻¹ : A) * (D.d₁ Ω₂ - D.d₂ Ω₁ + (Ω₁ * Ω₂ - Ω₂ * Ω₁)) * (g : A) +
            (D.d₁ ((↑g⁻¹ : A) * D.d₂ (g : A)) - D.d₂ ((↑g⁻¹ : A) * D.d₁ (g : A)) +
              ((↑g⁻¹ : A) * D.d₁ (g : A) * ((↑g⁻¹ : A) * D.d₂ (g : A)) -
                (↑g⁻¹ : A) * D.d₂ (g : A) * ((↑g⁻¹ : A) * D.d₁ (g : A)))) := by
          noncomm_ring
    _ = (↑g⁻¹ : A) * (D.d₁ Ω₂ - D.d₂ Ω₁ + (Ω₁ * Ω₂ - Ω₂ * Ω₁)) * (g : A) := by
          rw [hMC, add_zero]

/-! #### Specializations to Potapov–Ginzburg & Cayley Unit Charts -/

open InfoGeometry.OperatorAlgebra.PeircePotapovGinzburgCayley

theorem cartanCurvature_gauge_transport_pgDenominator
    (D : AlgDerivationPair A) (P W : A) (u : Aˣ)
    (hu : (u : A) = pgDenominator P W) (Ω₁ Ω₂ : A) :
    cartanCurvature D (gaugeConn D.d₁ u Ω₁) (gaugeConn D.d₂ u Ω₂) =
      (↑u⁻¹ : A) * cartanCurvature D Ω₁ Ω₂ * pgDenominator P W := by
  rw [← hu]
  exact cartanCurvature_gauge_transport D u Ω₁ Ω₂

theorem maurerCartan_pgDenominator_flat
    (D : AlgDerivationPair A) (P W : A) (u : Aˣ)
    (hu : (u : A) = pgDenominator P W)
    (hP₁ : D.d₁ P = 0) (hP₂ : D.d₂ P = 0) :
    cartanCurvature D ((↑u⁻¹ : A) * ((1 - P) * D.d₁ W))
      ((↑u⁻¹ : A) * ((1 - P) * D.d₂ W)) = 0 := by
  have hd₁ : D.d₁ (u : A) = (1 - P) * D.d₁ W := by
    rw [hu, pgDenominator, map_add, D.leibniz₁, map_sub, D.d₁_one, hP₁, sub_self, zero_mul,
      zero_add, add_zero]
  have hd₂ : D.d₂ (u : A) = (1 - P) * D.d₂ W := by
    rw [hu, pgDenominator, map_add, D.leibniz₂, map_sub, D.d₂_one, hP₂, sub_self, zero_mul,
      zero_add, add_zero]
  simpa only [hd₁, hd₂] using maurerCartan_flat D u

section CayleyChart

variable [Algebra ℝ A]

open InfoGeometry.Algebraic.PeircePotapovGinzburg

theorem deriv_cayleyTransform_eq (D : AlgDerivationPair A) (K : A) (u : Aˣ)
    (hu : (u : A) = 1 + K) :
    D.d₁ (cayleyTransform K u) =
        -(cayleyDenomUnit K u hu : A) * D.d₁ K * (↑u⁻¹ : A) ∧
      D.d₂ (cayleyTransform K u) =
        -(cayleyDenomUnit K u hu : A) * D.d₂ K * (↑u⁻¹ : A) := by
  have hInv := deriv_unit_inv D u
  have hdU₁ : D.d₁ (u : A) = D.d₁ K := by rw [hu, map_add, D.d₁_one, zero_add]
  have hdU₂ : D.d₂ (u : A) = D.d₂ K := by rw [hu, map_add, D.d₂_one, zero_add]
  constructor
  · unfold cayleyTransform
    rw [D.leibniz₁, map_sub, D.d₁_one, zero_sub, hInv.1, hdU₁, cayleyDenomUnit_val]
    unfold cayleyTransform
    noncomm_ring
  · unfold cayleyTransform
    rw [D.leibniz₂, map_sub, D.d₂_one, zero_sub, hInv.2, hdU₂, cayleyDenomUnit_val]
    unfold cayleyTransform
    noncomm_ring

theorem cayleyDenomUnit_maurerCartan_form (D : AlgDerivationPair A) (K : A) (u : Aˣ)
    (hu : (u : A) = 1 + K) :
    (↑(cayleyDenomUnit K u hu)⁻¹ : A) * D.d₁ (cayleyDenomUnit K u hu : A) =
        -D.d₁ K * (↑u⁻¹ : A) ∧
      (↑(cayleyDenomUnit K u hu)⁻¹ : A) * D.d₂ (cayleyDenomUnit K u hu : A) =
        -D.d₂ K * (↑u⁻¹ : A) := by
  have hDC := deriv_cayleyTransform_eq D K u hu
  let g := cayleyDenomUnit K u hu
  have hg₁ : D.d₁ (g : A) = -(g : A) * D.d₁ K * (↑u⁻¹ : A) := by
    rw [cayleyDenomUnit_val, map_add, D.d₁_one, zero_add]
    exact hDC.1
  have hg₂ : D.d₂ (g : A) = -(g : A) * D.d₂ K * (↑u⁻¹ : A) := by
    rw [cayleyDenomUnit_val, map_add, D.d₂_one, zero_add]
    exact hDC.2
  constructor
  · calc
      (↑g⁻¹ : A) * D.d₁ (g : A) = (↑g⁻¹ : A) * (-(g : A) * D.d₁ K * (↑u⁻¹ : A)) := by rw [hg₁]
      _ = -((↑g⁻¹ : A) * (g : A)) * D.d₁ K * (↑u⁻¹ : A) := by noncomm_ring
      _ = -D.d₁ K * (↑u⁻¹ : A) := by rw [Units.inv_mul]; noncomm_ring
  · calc
      (↑g⁻¹ : A) * D.d₂ (g : A) = (↑g⁻¹ : A) * (-(g : A) * D.d₂ K * (↑u⁻¹ : A)) := by rw [hg₂]
      _ = -((↑g⁻¹ : A) * (g : A)) * D.d₂ K * (↑u⁻¹ : A) := by noncomm_ring
      _ = -D.d₂ K * (↑u⁻¹ : A) := by rw [Units.inv_mul]; noncomm_ring

theorem cartanCurvature_gauge_transport_cayleyDenomUnit
    (D : AlgDerivationPair A) (K : A) (u : Aˣ) (hu : (u : A) = 1 + K) (Ω₁ Ω₂ : A) :
    cartanCurvature D (gaugeConn D.d₁ (cayleyDenomUnit K u hu) Ω₁)
        (gaugeConn D.d₂ (cayleyDenomUnit K u hu) Ω₂) =
      (↑(cayleyDenomUnit K u hu)⁻¹ : A) * cartanCurvature D Ω₁ Ω₂ *
        (cayleyDenomUnit K u hu : A) :=
  cartanCurvature_gauge_transport D (cayleyDenomUnit K u hu) Ω₁ Ω₂

theorem maurerCartan_cayleyDenomUnit_flat
    (D : AlgDerivationPair A) (K : A) (u : Aˣ) (hu : (u : A) = 1 + K) :
    cartanCurvature D (-D.d₁ K * (↑u⁻¹ : A)) (-D.d₂ K * (↑u⁻¹ : A)) = 0 := by
  have hForm := cayleyDenomUnit_maurerCartan_form D K u hu
  rw [← hForm.1, ← hForm.2]
  exact maurerCartan_flat D (cayleyDenomUnit K u hu)

end CayleyChart

end CartanCurvature

end DarbouxFactorization

/-! ### 4. Constructive In-File Witnesses (`T17`) -/

section Witnesses

/-- Concrete noncommutative `AlgDerivationPair` on `Matrix (Fin 2) (Fin 2) ℝ` built from
the commuting diagonal generators `diag(1, 0)` and `diag(0, 1)`. -/
def witnessAlgDerivationPair : AlgDerivationPair (Matrix (Fin 2) (Fin 2) ℝ) :=
  AlgDerivationPair.ofCommuting !![1, 0; 0, 0] !![0, 0; 0, 1] (by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two])

theorem witnessAlgDerivationPair_nontrivial :
    witnessAlgDerivationPair.d₁ !![0, 1; 0, 0] ≠ 0 := by
  intro h
  have h01 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℝ => M 0 1) h
  norm_num [witnessAlgDerivationPair, AlgDerivationPair.ofCommuting,
    Matrix.mul_apply, Fin.sum_univ_two] at h01

/-- Explicit positive `2 × 2` Schur complement witness over `ℝ`. -/
def witnessSchurRealMatrix : Matrix (Fin 2) (Fin 2) ℝ := !![5, 2; 2, 2]

noncomputable def witnessRealTwoUnit : ℝˣ := Units.mk0 (2 : ℝ) (by norm_num)

theorem witnessSchurReal_nonneg :
    0 ≤ (2 : ℝ) ∧ 0 ≤ schurComp00 witnessSchurRealMatrix witnessRealTwoUnit ∧
      ∀ x y : ℝ, 0 ≤ 5 * x ^ 2 + 4 * x * y + 2 * y ^ 2 := by
  have hSchur : schurComp00 witnessSchurRealMatrix witnessRealTwoUnit = 3 := by
    norm_num [schurComp00, witnessSchurRealMatrix, witnessRealTwoUnit]
  have hPos : (0 : ℝ) ≤ 2 ∧ (0 : ℝ) ≤ schurComp00 witnessSchurRealMatrix witnessRealTwoUnit := by
    rw [hSchur]
    norm_num
  have hIff := (schur_nonneg_iff witnessSchurRealMatrix witnessRealTwoUnit
    (by simp [witnessRealTwoUnit, witnessSchurRealMatrix])
    (by simp [witnessSchurRealMatrix])).mpr hPos
  refine ⟨hPos.1, hPos.2, fun x y => ?_⟩
  have hxy := hIff x y
  norm_num [witnessSchurRealMatrix] at hxy
  linarith [hxy]

/-- Noncommutative `2 × 2` block matrix over `A = Matrix (Fin 2) (Fin 2) ℝ` with explicit
UDL factorization and Darboux intertwining witness. -/
def witnessNoncommBlock : Matrix (Fin 2) (Fin 2) (Matrix (Fin 2) (Fin 2) ℝ) :=
  !![!![2, 1; 0, 2], !![0, 1; 1, 0]; !![1, 1; 0, 1], (1 : Matrix (Fin 2) (Fin 2) ℝ)]

theorem witnessNoncommBlock_udl :
    witnessNoncommBlock =
      !![1, witnessNoncommBlock 0 1; 0, 1] *
        !![schurComp00 witnessNoncommBlock 1, 0; 0, 1] *
        !![1, 0; witnessNoncommBlock 1 0, 1] := by
  have h11 : witnessNoncommBlock 1 1 = 1 := rfl
  simpa [h11] using matrix2_udl_factor witnessNoncommBlock 1 rfl

theorem witnessNoncommDarboux_intertwine :
    let A₁ : Matrix (Fin 2) (Fin 2) ℝ := !![1, 1; 0, 1]
    let B₁ : Matrix (Fin 2) (Fin 2) ℝ := !![1, 0; 1, 1]
    B₁ * (A₁ * B₁ + 1) = (B₁ * A₁ + 1) * B₁ :=
  darboux_intertwine_left _ _ 1 (by simp)

/-- Explicit noncommutativity witness on `Matrix (Fin 2) (Fin 2) ℝ` (`T16`). -/
theorem witnessMatrix2_noncomm :
    ∃ A B : Matrix (Fin 2) (Fin 2) ℝ, A * B ≠ B * A := by
  refine ⟨!![1, 1; 0, 0], !![0, 0; 1, 0], ?_⟩
  intro h
  have h00 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℝ => M 0 0) h
  norm_num [Matrix.mul_apply, Fin.sum_univ_two] at h00

/-- Explicit noncommutativity witness for `Matrix (Fin 2) (Fin 2) A` over any nontrivial ring. -/
theorem witnessMatrix2_noncomm_A {A : Type*} [Ring A] [Nontrivial A] :
    ∃ X Y : Matrix (Fin 2) (Fin 2) A, X * Y ≠ Y * X := by
  refine ⟨!![1, 1; 0, 0], !![0, 0; 1, 0], ?_⟩
  intro h
  have h00 := congrArg (fun M : Matrix (Fin 2) (Fin 2) A => M 0 0) h
  simp [Matrix.mul_apply, Fin.sum_univ_two] at h00

/-- Explicit noncommutativity witness for `Matrix (Fin 2) (Fin 2) R` over any nontrivial ring. -/
theorem witnessMatrix2_noncomm_R {R : Type*} [Ring R] [Nontrivial R] :
    ∃ X Y : Matrix (Fin 2) (Fin 2) R, X * Y ≠ Y * X :=
  witnessMatrix2_noncomm_A

end Witnesses

end InfoGeometry.OperatorAlgebra.MultiConstraintSchurDarboux
