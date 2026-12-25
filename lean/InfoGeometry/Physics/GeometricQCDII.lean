/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Matrix.Normed
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Data.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.Hermitian
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NoncommRing
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

set_option autoImplicit false

noncomputable section

namespace GeometricQCDII

open Matrix

section HodgeDualMinimalSurfaceAndTHooftAlgebra

def eps3 : Fin 3 → Fin 3 → Fin 3 → ℝ
  | 0, 1, 2 => 1
  | 1, 2, 0 => 1
  | 2, 0, 1 => 1
  | 0, 2, 1 => -1
  | 2, 1, 0 => -1
  | 1, 0, 2 => -1
  | _, _, _ => 0

def eps3to4 (i : Fin 3) : Fin 4 → Fin 4 → ℝ
  | 0, 1 => eps3 i 0 1
  | 0, 2 => eps3 i 0 2
  | 1, 0 => eps3 i 1 0
  | 1, 2 => eps3 i 1 2
  | 2, 0 => eps3 i 2 0
  | 2, 1 => eps3 i 2 1
  | _, _ => 0

def thooftEta (χ : ℝ) (i : Fin 3) : Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.of fun μ ν =>
    (if (i : ℕ) = (μ : ℕ) ∧ ν = 3 then 1 else 0) -
      (if (i : ℕ) = (ν : ℕ) ∧ μ = 3 then 1 else 0) + χ * eps3to4 i μ ν

def hodgeStarEuc {E : Type*} [AddCommGroup E] (F : Fin 4 → Fin 4 → E) (μ ν : Fin 4) : E :=
  match μ, ν with
  | 0, 1 => F 2 3
  | 1, 0 => -(F 2 3)
  | 2, 3 => F 0 1
  | 3, 2 => -(F 0 1)
  | 0, 2 => F 3 1
  | 2, 0 => -(F 3 1)
  | 3, 1 => F 0 2
  | 1, 3 => -(F 0 2)
  | 0, 3 => F 1 2
  | 3, 0 => -(F 1 2)
  | 1, 2 => F 0 3
  | 2, 1 => -(F 0 3)
  | _, _ => 0

theorem thooftEta_antisymm (χ : ℝ) (i : Fin 3) (μ ν : Fin 4) :
    thooftEta χ i ν μ = -thooftEta χ i μ ν := by
  fin_cases i <;> fin_cases μ <;> fin_cases ν <;>
    simp [thooftEta, eps3to4, eps3]

theorem thooftEta_hodgeDual {χ : ℝ} (hχ : χ ^ 2 = 1) (i : Fin 3) :
    hodgeStarEuc (thooftEta χ i) = fun μ ν => χ * thooftEta χ i μ ν := by
  ext μ ν
  fin_cases i <;> fin_cases μ <;> fin_cases ν <;>
    simp [hodgeStarEuc, thooftEta, eps3to4, eps3] <;>
    linear_combination -hχ

private theorem eps3_cross_self_zero (τ : Fin 3 → ℝ) (k : Fin 3) :
    (∑ i : Fin 3, ∑ j : Fin 3, eps3 i j k * τ i * τ j) = 0 := by
  fin_cases k <;> simp [Fin.sum_univ_three, eps3] <;> ring

private theorem tau_bridge_entry_alg (χ : ℝ) (r0 r1 r2 l0 l1 l2 e0 e1 e2 d : ℝ) :
    1 / 2 * (1 / 2) *
      (l0 * (r0 * -d) + l1 * (r0 * -(χ * e2)) + l2 * (r0 * (χ * e1)) +
          (l0 * (r1 * (χ * e2)) + l1 * (r1 * -d) + l2 * (r1 * -(χ * e0))) +
        (l0 * (r2 * -(χ * e1)) + l1 * (r2 * (χ * e0)) + l2 * (r2 * -d))) =
    -(1 / 4 *
        ((r0 * l0 + r1 * l1 + r2 * l2) * d +
          χ *
            ((r1 * l2 + -(r2 * l1)) * e0 + (-(r0 * l2) + r2 * l0) * e1 +
              (r0 * l1 + -(r1 * l0)) * e2))) := by
  ring

private theorem thooftEta_mul_00 {χ : ℝ} (hχ2 : χ * χ = 1) (α ν : Fin 4) :
    (thooftEta χ 0 * thooftEta χ 0) α ν = (-(1 : ℝ) • (1 : Matrix (Fin 4) (Fin 4) ℝ)) α ν := by
  fin_cases α <;> fin_cases ν <;> simp [thooftEta, eps3to4, eps3, Matrix.mul_apply, Fin.sum_univ_four, hχ2]

private theorem thooftEta_mul_11 {χ : ℝ} (hχ2 : χ * χ = 1) (α ν : Fin 4) :
    (thooftEta χ 1 * thooftEta χ 1) α ν = (-(1 : ℝ) • (1 : Matrix (Fin 4) (Fin 4) ℝ)) α ν := by
  fin_cases α <;> fin_cases ν <;> simp [thooftEta, eps3to4, eps3, Matrix.mul_apply, Fin.sum_univ_four, hχ2]

private theorem thooftEta_mul_22 {χ : ℝ} (hχ2 : χ * χ = 1) (α ν : Fin 4) :
    (thooftEta χ 2 * thooftEta χ 2) α ν = (-(1 : ℝ) • (1 : Matrix (Fin 4) (Fin 4) ℝ)) α ν := by
  fin_cases α <;> fin_cases ν <;> simp [thooftEta, eps3to4, eps3, Matrix.mul_apply, Fin.sum_univ_four, hχ2]

private theorem thooftEta_mul_01 {χ : ℝ} (hχ2 : χ * χ = 1) (α ν : Fin 4) :
    (thooftEta χ 0 * thooftEta χ 1) α ν = (-(χ • thooftEta χ 2)) α ν := by
  fin_cases α <;> fin_cases ν <;> simp [thooftEta, eps3to4, eps3, Matrix.mul_apply, Fin.sum_univ_four, hχ2]

private theorem thooftEta_mul_02 {χ : ℝ} (hχ2 : χ * χ = 1) (α ν : Fin 4) :
    (thooftEta χ 0 * thooftEta χ 2) α ν = (χ • thooftEta χ 1) α ν := by
  fin_cases α <;> fin_cases ν <;> simp [thooftEta, eps3to4, eps3, Matrix.mul_apply, Fin.sum_univ_four, hχ2]

private theorem thooftEta_mul_10 {χ : ℝ} (hχ2 : χ * χ = 1) (α ν : Fin 4) :
    (thooftEta χ 1 * thooftEta χ 0) α ν = (χ • thooftEta χ 2) α ν := by
  fin_cases α <;> fin_cases ν <;> simp [thooftEta, eps3to4, eps3, Matrix.mul_apply, Fin.sum_univ_four, hχ2]

private theorem thooftEta_mul_12 {χ : ℝ} (hχ2 : χ * χ = 1) (α ν : Fin 4) :
    (thooftEta χ 1 * thooftEta χ 2) α ν = (-(χ • thooftEta χ 0)) α ν := by
  fin_cases α <;> fin_cases ν <;> simp [thooftEta, eps3to4, eps3, Matrix.mul_apply, Fin.sum_univ_four, hχ2]

private theorem thooftEta_mul_20 {χ : ℝ} (hχ2 : χ * χ = 1) (α ν : Fin 4) :
    (thooftEta χ 2 * thooftEta χ 0) α ν = (-(χ • thooftEta χ 1)) α ν := by
  fin_cases α <;> fin_cases ν <;> simp [thooftEta, eps3to4, eps3, Matrix.mul_apply, Fin.sum_univ_four, hχ2]

private theorem thooftEta_mul_21 {χ : ℝ} (hχ2 : χ * χ = 1) (α ν : Fin 4) :
    (thooftEta χ 2 * thooftEta χ 1) α ν = (χ • thooftEta χ 0) α ν := by
  fin_cases α <;> fin_cases ν <;> simp [thooftEta, eps3to4, eps3, Matrix.mul_apply, Fin.sum_univ_four, hχ2]

theorem thooftEta_mul_algebra {χ : ℝ} (hχ : χ ^ 2 = 1) (i j : Fin 3) :
    thooftEta χ i * thooftEta χ j =
      -(if i = j then (1 : ℝ) else 0) • (1 : Matrix (Fin 4) (Fin 4) ℝ) -
        χ • ∑ k : Fin 3, eps3 i j k • thooftEta χ k := by
  have hχ2 : χ * χ = 1 := by rw [← sq]; exact hχ
  ext α ν
  match i, j with
  | 0, 0 => simpa [Fin.sum_univ_three, eps3] using thooftEta_mul_00 hχ2 α ν
  | 1, 1 => simpa [Fin.sum_univ_three, eps3] using thooftEta_mul_11 hχ2 α ν
  | 2, 2 => simpa [Fin.sum_univ_three, eps3] using thooftEta_mul_22 hχ2 α ν
  | 0, 1 => simpa [Fin.sum_univ_three, eps3] using thooftEta_mul_01 hχ2 α ν
  | 0, 2 => simpa [Fin.sum_univ_three, eps3] using thooftEta_mul_02 hχ2 α ν
  | 1, 0 => simpa [Fin.sum_univ_three, eps3] using thooftEta_mul_10 hχ2 α ν
  | 1, 2 => simpa [Fin.sum_univ_three, eps3] using thooftEta_mul_12 hχ2 α ν
  | 2, 0 => simpa [Fin.sum_univ_three, eps3] using thooftEta_mul_20 hχ2 α ν
  | 2, 1 => simpa [Fin.sum_univ_three, eps3] using thooftEta_mul_21 hχ2 α ν

theorem thooftEta_noncomm :
    let eta0 : Matrix (Fin 4) (Fin 4) ℝ := thooftEta 1 0
    let eta1 : Matrix (Fin 4) (Fin 4) ℝ := thooftEta 1 1
    eta0 * eta1 ≠ eta1 * eta0 := by
  intro eta0 eta1 h
  have h23 := congrFun (congrFun h 2) 3
  simp [eta0, eta1, thooftEta, eps3to4, eps3, Matrix.mul_apply, Fin.sum_univ_four] at h23
  norm_num at h23

def tangentTensorT (χ : ℝ) (τ : Fin 3 → ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  (1 / 2 : ℝ) • ∑ i : Fin 3, τ i • thooftEta χ i

theorem tangentTensorT_white_bridge_product {χ : ℝ} (hχ : χ ^ 2 = 1)
    (τr τl : Fin 3 → ℝ) :
    tangentTensorT χ τr * tangentTensorT χ τl =
      (-(1 / 4 : ℝ)) • ((τr ⬝ᵥ τl) • (1 : Matrix (Fin 4) (Fin 4) ℝ) +
        χ • ∑ k : Fin 3, (∑ i : Fin 3, ∑ j : Fin 3, eps3 i j k * τr i * τl j) •
          thooftEta χ k) := by
  have hχ2 : χ * χ = 1 := by rw [← sq]; exact hχ
  have h00 := thooftEta_mul_00 hχ2
  have h11 := thooftEta_mul_11 hχ2
  have h22 := thooftEta_mul_22 hχ2
  have h01 := thooftEta_mul_01 hχ2
  have h02 := thooftEta_mul_02 hχ2
  have h10 := thooftEta_mul_10 hχ2
  have h12 := thooftEta_mul_12 hχ2
  have h20 := thooftEta_mul_20 hχ2
  have h21 := thooftEta_mul_21 hχ2
  unfold tangentTensorT
  rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, Fin.sum_univ_three, Fin.sum_univ_three]
  rw [Matrix.add_mul, Matrix.add_mul, Matrix.mul_add, Matrix.mul_add, Matrix.mul_add,
    Matrix.mul_add, Matrix.mul_add, Matrix.mul_add]
  simp only [Matrix.smul_mul, Matrix.mul_smul]
  ext α ν
  simp only [Matrix.smul_apply, Matrix.add_apply, Fin.sum_univ_three,
    smul_eq_mul, dotProduct, eps3,
    h00 α ν, h11 α ν, h22 α ν, h01 α ν, h02 α ν, h10 α ν, h12 α ν, h20 α ν, h21 α ν]
  simp only [Matrix.neg_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
  generalize thooftEta χ 0 α ν = e0
  generalize thooftEta χ 1 α ν = e1
  generalize thooftEta χ 2 α ν = e2
  generalize (if α = ν then (1 : ℝ) else 0) = d
  simp only [zero_mul, one_mul, neg_mul, zero_add, add_zero]
  exact tau_bridge_entry_alg χ (τr 0) (τr 1) (τr 2) (τl 0) (τl 1) (τl 2) e0 e1 e2 d

theorem tangentTensorT_self_sq {χ : ℝ} (hχ : χ ^ 2 = 1) {τ : Fin 3 → ℝ}
    (hunit : τ ⬝ᵥ τ = 1) :
    tangentTensorT χ τ * tangentTensorT χ τ = (-(1 / 4 : ℝ)) • 1 := by
  rw [tangentTensorT_white_bridge_product hχ τ τ, hunit, one_smul]
  simp [eps3_cross_self_zero τ]

def holomorphicAreaTensor (F : Fin 4 → Fin 4 → ℝ) (χ : ℝ) :
    Fin 4 → Fin 4 → ℝ :=
  fun μ ν => 2 * (F μ ν + χ * hodgeStarEuc F μ ν)

theorem holomorphicAreaTensor_hodgeDual {F : Fin 4 → Fin 4 → ℝ}
    (hF : ∀ μ ν, F ν μ = -F μ ν) {χ : ℝ} (hχ : χ ^ 2 = 1) :
    hodgeStarEuc (holomorphicAreaTensor F χ) =
      fun μ ν => χ * holomorphicAreaTensor F χ μ ν := by
  have hdiag : ∀ μ : Fin 4, F μ μ = 0 := fun μ => by
    have h := hF μ μ
    linarith
  ext μ ν
  fin_cases μ <;> fin_cases ν <;>
    simp [holomorphicAreaTensor, hodgeStarEuc, hdiag, hF 0 1, hF 0 2, hF 0 3, hF 1 2, hF 2 3,
      hF 3 1] <;>
    (ring_nf; simp only [hχ, mul_one])

end HodgeDualMinimalSurfaceAndTHooftAlgebra

section MomentumLoopMagnusAndFredholmObstruction

def kinematicT (α β γ ν : Fin 4) : ℝ :=
  (if α = β then 1 else 0) * (if γ = ν then 1 else 0) +
    (if γ = β then 1 else 0) * (if α = ν then 1 else 0) -
    2 * (if α = γ then 1 else 0) * (if β = ν then 1 else 0)

private theorem kinematicT_ofReal (α β γ ν : Fin 4) :
    (kinematicT α β γ ν : ℂ) =
      (if α = β then (1 : ℂ) else 0) * (if γ = ν then (1 : ℂ) else 0) +
      (if γ = β then (1 : ℂ) else 0) * (if α = ν then (1 : ℂ) else 0) -
      (2 : ℂ) * (if α = γ then (1 : ℂ) else 0) * (if β = ν then (1 : ℂ) else 0) := by
  unfold kinematicT
  by_cases hab : α = β <;> by_cases hgn : γ = ν <;> by_cases hgb : γ = β <;>
    by_cases han : α = ν <;> by_cases hag : α = γ <;> by_cases hbn : β = ν <;>
    simp [hab, hgn, hgb, han, hag, hbn] <;>
    split_ifs <;>
    norm_num

theorem kinematicT_dynkin_projector {m : ℕ} (X : Fin 4 → Matrix (Fin m) (Fin m) ℂ)
    (ν : Fin 4) :
    (∑ α : Fin 4, ∑ β : Fin 4, ∑ γ : Fin 4,
      (kinematicT α β γ ν : ℂ) • (X α * X β * X γ)) =
      ∑ α : Fin 4, (X α * (X α * X ν - X ν * X α) - (X α * X ν - X ν * X α) * X α) := by
  have ht1 : (∑ α : Fin 4, ∑ β : Fin 4, ∑ γ : Fin 4,
      ((if α = β then (1 : ℂ) else 0) * (if γ = ν then 1 else 0)) • (X α * X β * X γ)) =
      ∑ α : Fin 4, X α * X α * X ν := by
    refine Finset.sum_congr rfl fun α _ => ?_
    simp [Finset.sum_ite_eq']
  have ht2 : (∑ α : Fin 4, ∑ β : Fin 4, ∑ γ : Fin 4,
      ((if γ = β then (1 : ℂ) else 0) * (if α = ν then 1 else 0)) • (X α * X β * X γ)) =
      ∑ α : Fin 4, X ν * X α * X α := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun β _ => ?_
    simp [Finset.sum_ite_eq']
  have ht3 : (∑ α : Fin 4, ∑ β : Fin 4, ∑ γ : Fin 4,
      ((2 : ℂ) * (if α = γ then 1 else 0) * (if β = ν then 1 else 0)) •
        (X α * X β * X γ)) =
      ∑ α : Fin 4, (2 : ℂ) • (X α * X ν * X α) := by
    refine Finset.sum_congr rfl fun α _ => ?_
    simp [Finset.sum_ite_eq, Finset.sum_ite_eq', mul_assoc]
  have hsplit : ∀ α β γ : Fin 4,
      (kinematicT α β γ ν : ℂ) • (X α * X β * X γ) =
        ((if α = β then (1 : ℂ) else 0) * (if γ = ν then 1 else 0)) • (X α * X β * X γ) +
        ((if γ = β then (1 : ℂ) else 0) * (if α = ν then 1 else 0)) • (X α * X β * X γ) -
        ((2 : ℂ) * (if α = γ then 1 else 0) * (if β = ν then 1 else 0)) • (X α * X β * X γ) := by
    intro α β γ
    rw [← add_smul, ← sub_smul, kinematicT_ofReal]
  have hexp : (∑ α : Fin 4, ∑ β : Fin 4, ∑ γ : Fin 4,
      (kinematicT α β γ ν : ℂ) • (X α * X β * X γ)) =
      (∑ α : Fin 4, X α * X α * X ν) + (∑ α : Fin 4, X ν * X α * X α) -
        (∑ α : Fin 4, (2 : ℂ) • (X α * X ν * X α)) := by
    simp_rw [hsplit, Finset.sum_sub_distrib, Finset.sum_add_distrib]
    rw [ht1, ht2, ht3]
  rw [hexp, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun α _ => ?_
  rw [two_smul]
  noncomm_ring

theorem kinematicT_annihilates_totally_symmetric {S : Fin 4 → Fin 4 → Fin 4 → ℝ}
    (hsym12 : ∀ α β γ : Fin 4, S α β γ = S β α γ)
    (hsym23 : ∀ α β γ : Fin 4, S α β γ = S α γ β) (ν : Fin 4) :
    (∑ α : Fin 4, ∑ β : Fin 4, ∑ γ : Fin 4, kinematicT α β γ ν * S α β γ) = 0 := by
  have hS1 : ∀ α : Fin 4,
      (∑ β : Fin 4, ∑ γ : Fin 4,
        (if α = β then (1 : ℝ) else 0) * (if γ = ν then 1 else 0) * S α β γ) = S α α ν := by
    intro α; simp [Finset.sum_ite_eq']
  have hS2 : (∑ α : Fin 4, ∑ β : Fin 4, ∑ γ : Fin 4,
      (if γ = β then (1 : ℝ) else 0) * (if α = ν then 1 else 0) * S α β γ) =
      ∑ α : Fin 4, S ν α α := by
    simp [Finset.sum_ite_eq']
  have hS3 : ∀ α : Fin 4,
      (∑ β : Fin 4, ∑ γ : Fin 4,
        2 * (if α = γ then (1 : ℝ) else 0) * (if β = ν then 1 else 0) * S α β γ) =
        2 * S α ν α := by
    intro α; simp [Finset.sum_ite_eq, Finset.sum_ite_eq']
  have htot : (∑ α : Fin 4, ∑ β : Fin 4, ∑ γ : Fin 4, kinematicT α β γ ν * S α β γ) =
      (∑ α : Fin 4, S α α ν) + (∑ α : Fin 4, S ν α α) - (∑ α : Fin 4, 2 * S α ν α) := by
    have hsplit : ∀ α β γ : Fin 4, kinematicT α β γ ν * S α β γ =
        (if α = β then (1 : ℝ) else 0) * (if γ = ν then 1 else 0) * S α β γ +
        (if γ = β then (1 : ℝ) else 0) * (if α = ν then 1 else 0) * S α β γ -
        2 * (if α = γ then (1 : ℝ) else 0) * (if β = ν then 1 else 0) * S α β γ := by
      intro α β γ; unfold kinematicT; ring
    simp_rw [hsplit, Finset.sum_sub_distrib, Finset.sum_add_distrib, hS1, hS2, hS3]
  rw [htot, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  refine Finset.sum_eq_zero fun α _ => ?_
  have h1 : S ν α α = S α α ν := by
    calc S ν α α = S α ν α := hsym12 ν α α
      _ = S α α ν := hsym23 α ν α
  have h2 : S α ν α = S α α ν := hsym23 α ν α
  rw [h1, h2]
  ring

theorem kinematicT_annihilates_shuffle_symmetric {S : Fin 4 → Fin 4 → Fin 4 → ℝ}
    (hsym : ∀ α β γ : Fin 4, S α β γ = S γ β α ∧ S α β γ = S α γ β) (ν : Fin 4) :
    (∑ α : Fin 4, ∑ β : Fin 4, ∑ γ : Fin 4, kinematicT α β γ ν * S α β γ) = 0 := by
  have hsym12 : ∀ α β γ : Fin 4, S α β γ = S β α γ := fun α β γ => by
    calc S α β γ = S γ β α := (hsym α β γ).1
      _ = S γ α β := (hsym γ β α).2
      _ = S β α γ := (hsym γ α β).1
  exact kinematicT_annihilates_totally_symmetric hsym12 (fun α β γ => (hsym α β γ).2) ν

theorem fredholm_inconsistency_witness {m p : ℕ}
    (A : Matrix (Fin m) (Fin p) ℚ) (b u : Fin m → ℚ)
    (hnull : u ᵥ* A = 0) (hobstr : u ⬝ᵥ b ≠ 0) :
    ¬ ∃ x : Fin p → ℚ, A *ᵥ x = b := by
  rintro ⟨x, hx⟩
  apply hobstr
  calc u ⬝ᵥ b = u ⬝ᵥ (A *ᵥ x) := by rw [hx]
    _ = (u ᵥ* A) ⬝ᵥ x := Matrix.dotProduct_mulVec u A x
    _ = 0 := by rw [hnull, zero_dotProduct]

end MomentumLoopMagnusAndFredholmObstruction

section NullTwistorInducedMetricAndStaggeredHolonomy

def spinorOuter (lam mu : Fin 2 → ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.of fun i j => lam i * mu j

theorem spinorOuter_null_det (lam mu : Fin 2 → ℂ) :
    (spinorOuter lam mu).det = 0 := by
  rw [Matrix.det_fin_two]
  simp [spinorOuter]
  ring

def twistorMetricQ (lam mu : Fin 2 → ℂ) : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℂ :=
  let L2 := ((star lam ⬝ᵥ lam : ℂ))
  let M2 := ((star mu ⬝ᵥ mu : ℂ))
  Matrix.fromBlocks (M2 • 1) (spinorOuter lam (star mu))
    (spinorOuter mu (star lam)) (L2 • 1)

theorem twistorMetricQ_eigenmodes (lam mu : Fin 2 → ℂ) {Λ : ℂ}
    (hL : star lam ⬝ᵥ lam = Λ) (hM : star mu ⬝ᵥ mu = Λ) :
    twistorMetricQ lam mu *ᵥ Sum.elim lam (-mu) = 0 ∧
      twistorMetricQ lam mu *ᵥ Sum.elim lam mu = (2 * Λ) • Sum.elim lam mu ∧
      (∀ u w : Fin 2 → ℂ, star lam ⬝ᵥ u = 0 → star mu ⬝ᵥ w = 0 →
        twistorMetricQ lam mu *ᵥ Sum.elim u w = Λ • Sum.elim u w) := by
  have houter_mu : spinorOuter lam (star mu) *ᵥ mu = Λ • lam := by
    ext i
    simp only [spinorOuter, Matrix.mulVec, dotProduct, Matrix.of_apply, Pi.smul_apply,
      smul_eq_mul, Fin.sum_univ_two, Pi.star_apply]
    have hM' : star (mu 0) * mu 0 + star (mu 1) * mu 1 = Λ := by
      simpa [dotProduct, Fin.sum_univ_two, Pi.star_apply] using hM
    rw [← hM']
    ring
  have houter_lam : spinorOuter mu (star lam) *ᵥ lam = Λ • mu := by
    ext i
    simp only [spinorOuter, Matrix.mulVec, dotProduct, Matrix.of_apply, Pi.smul_apply,
      smul_eq_mul, Fin.sum_univ_two, Pi.star_apply]
    have hL' : star (lam 0) * lam 0 + star (lam 1) * lam 1 = Λ := by
      simpa [dotProduct, Fin.sum_univ_two, Pi.star_apply] using hL
    rw [← hL']
    ring
  refine ⟨?_, ?_, ?_⟩
  · unfold twistorMetricQ
    rw [hL, hM, Matrix.fromBlocks_mulVec]
    simp only [Matrix.smul_mulVec, Matrix.one_mulVec]
    ext x
    rcases x with i | i
    · change (Λ • lam + spinorOuter lam (star mu) *ᵥ (-mu)) i = 0
      rw [Matrix.mulVec_neg, houter_mu, add_neg_cancel, Pi.zero_apply]
    · change (spinorOuter mu (star lam) *ᵥ lam + Λ • (-mu)) i = 0
      rw [houter_lam, smul_neg, add_neg_cancel, Pi.zero_apply]
  · unfold twistorMetricQ
    rw [hL, hM, Matrix.fromBlocks_mulVec]
    simp only [Matrix.smul_mulVec, Matrix.one_mulVec]
    ext x
    rcases x with i | i
    · change (Λ • lam + spinorOuter lam (star mu) *ᵥ mu) i = ((2 * Λ) • lam) i
      rw [houter_mu]; simp; ring
    · change (spinorOuter mu (star lam) *ᵥ lam + Λ • mu) i = ((2 * Λ) • mu) i
      rw [houter_lam]; simp; ring
  · intro u w hu hw
    have hu0 : spinorOuter mu (star lam) *ᵥ u = 0 := by
      ext i
      simp only [spinorOuter, Matrix.mulVec, dotProduct, Matrix.of_apply, Fin.sum_univ_two,
        Pi.zero_apply, Pi.star_apply]
      have hu' : star (lam 0) * u 0 + star (lam 1) * u 1 = 0 := by
        simpa [dotProduct, Fin.sum_univ_two, Pi.star_apply] using hu
      calc mu i * star (lam 0) * u 0 + mu i * star (lam 1) * u 1
          = mu i * (star (lam 0) * u 0 + star (lam 1) * u 1) := by ring
        _ = 0 := by rw [hu', mul_zero]
    have hw0 : spinorOuter lam (star mu) *ᵥ w = 0 := by
      ext i
      simp only [spinorOuter, Matrix.mulVec, dotProduct, Matrix.of_apply, Fin.sum_univ_two,
        Pi.zero_apply, Pi.star_apply]
      have hw' : star (mu 0) * w 0 + star (mu 1) * w 1 = 0 := by
        simpa [dotProduct, Fin.sum_univ_two, Pi.star_apply] using hw
      calc lam i * star (mu 0) * w 0 + lam i * star (mu 1) * w 1
          = lam i * (star (mu 0) * w 0 + star (mu 1) * w 1) := by ring
        _ = 0 := by rw [hw', mul_zero]
    unfold twistorMetricQ
    rw [hL, hM, Matrix.fromBlocks_mulVec]
    simp only [Matrix.smul_mulVec, Matrix.one_mulVec]
    ext x
    rcases x with i | i
    · change (Λ • u + spinorOuter lam (star mu) *ᵥ w) i = (Λ • u) i
      rw [hw0, add_zero]
    · change (spinorOuter mu (star lam) *ᵥ u + Λ • w) i = (Λ • w) i
      rw [hu0, zero_add]

theorem twistorMeasure_liouville_jacobian {Λ : ℝ} (hΛ : 0 ≤ Λ) :
    (Real.sqrt 2 * Λ ^ (3 / 2 : ℝ)) * Real.sqrt (2 * Λ) = 2 * Λ ^ 2 := by
  have h1 : Λ ^ (3 / 2 : ℝ) * Real.sqrt Λ = Λ ^ 2 := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_add' hΛ (by norm_num)]
    norm_num
  rw [Real.sqrt_mul (by norm_num)]
  calc (Real.sqrt 2 * Λ ^ (3 / 2 : ℝ)) * (Real.sqrt 2 * Real.sqrt Λ)
      = (Real.sqrt 2 * Real.sqrt 2) * (Λ ^ (3 / 2 : ℝ) * Real.sqrt Λ) := by ring
    _ = 2 * Λ ^ 2 := by rw [Real.mul_self_sqrt (by norm_num), h1]

def diracLinkBlock (V Vbar : Matrix (Fin 2) (Fin 2) ℂ) :
    Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℂ :=
  Complex.I • Matrix.fromBlocks 0 Vbar V 0

def gamma0Flip : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℂ :=
  Matrix.fromBlocks 0 1 1 0

theorem staggered_even_odd_diagonalization (V Vbar : Matrix (Fin 2) (Fin 2) ℂ) :
    gamma0Flip * diracLinkBlock V Vbar = Complex.I • Matrix.fromBlocks V 0 0 Vbar ∧
      diracLinkBlock V Vbar * gamma0Flip = Complex.I • Matrix.fromBlocks Vbar 0 0 V := by
  unfold gamma0Flip diracLinkBlock
  rw [Matrix.mul_smul, Matrix.smul_mul, Matrix.fromBlocks_multiply, Matrix.fromBlocks_multiply]
  simp

theorem staggered_two_step_block_diag (V₁ Vbar₁ V₂ Vbar₂ : Matrix (Fin 2) (Fin 2) ℂ) :
    (diracLinkBlock V₂ Vbar₂ * gamma0Flip) * (gamma0Flip * diracLinkBlock V₁ Vbar₁) =
      (-1 : ℂ) • Matrix.fromBlocks (Vbar₂ * V₁) 0 0 (V₂ * Vbar₁) := by
  have h1 := (staggered_even_odd_diagonalization V₁ Vbar₁).1
  have h2 := (staggered_even_odd_diagonalization V₂ Vbar₂).2
  rw [h1, h2, Matrix.smul_mul, Matrix.mul_smul, smul_smul, Complex.I_mul_I,
    Matrix.fromBlocks_multiply]
  simp

def holonomyMat (S : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  !![-(((1 + S ^ 2) / (1 - S ^ 2) : ℝ) : ℂ), (((2 * S) / (1 - S ^ 2) : ℝ) : ℂ);
     -(((2 * S) / (1 - S ^ 2) : ℝ) : ℂ), (((1 + S ^ 2) / (1 - S ^ 2) : ℝ) : ℂ)]

theorem holonomyMat_invariants {S : ℝ} (hS : 1 - S ^ 2 ≠ 0) :
    (holonomyMat S).trace = 0 ∧
      (holonomyMat S).det = -1 ∧
      holonomyMat S * holonomyMat S = 1 := by
  have hS2 : (1 - (S : ℂ) ^ 2) ≠ 0 := by exact_mod_cast hS
  refine ⟨?_, ?_, ?_⟩
  · simp [holonomyMat, Matrix.trace, Matrix.diag]
  · rw [Matrix.det_fin_two]
    simp only [holonomyMat, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
    push_cast
    field_simp [hS2]
    ring
  · ext i j
    fin_cases i <;> fin_cases j <;>
      simp [holonomyMat, Matrix.mul_apply, Fin.sum_univ_two] <;>
      field_simp [hS2] <;>
      ring

def holonomyExp (S θ : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  (Real.cos θ : ℂ) • 1 + (Complex.I * Real.sin θ) • holonomyMat S

theorem holonomyExp_add {S : ℝ} (hS : 1 - S ^ 2 ≠ 0) (θ₁ θ₂ : ℝ) :
    holonomyExp S (θ₁ + θ₂) = holonomyExp S θ₁ * holonomyExp S θ₂ := by
  have hsq : holonomyMat S * holonomyMat S = 1 := (holonomyMat_invariants hS).2.2
  unfold holonomyExp
  rw [Real.cos_add, Real.sin_add, Matrix.add_mul, Matrix.mul_add, Matrix.mul_add,
    Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_smul,
    Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_smul,
    Matrix.one_mul, Matrix.mul_one, hsq, smul_smul, smul_smul, smul_smul, smul_smul]
  have hI : (Complex.I * Real.sin θ₁) * (Complex.I * Real.sin θ₂) =
      -((Real.sin θ₁ * Real.sin θ₂ : ℝ) : ℂ) := by
    calc (Complex.I * Real.sin θ₁) * (Complex.I * Real.sin θ₂)
        = (Complex.I * Complex.I) * (Real.sin θ₁ * Real.sin θ₂) := by ring
      _ = -((Real.sin θ₁ * Real.sin θ₂ : ℝ) : ℂ) := by
          rw [Complex.I_mul_I]; push_cast; ring
  rw [hI]
  ext i j
  simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Complex.ofReal_sub,
    Complex.ofReal_add, Complex.ofReal_mul, Matrix.one_mul]
  ring

private theorem exp_I_mul_ofReal (x : ℝ) :
    Complex.exp (Complex.I * (x : ℂ)) = (Real.cos x : ℂ) + (Real.sin x : ℂ) * Complex.I := by
  rw [mul_comm, Complex.exp_mul_I, Complex.ofReal_cos, Complex.ofReal_sin]

private theorem exp_neg_I_mul_ofReal (x : ℝ) :
    Complex.exp (-Complex.I * (x : ℂ)) = (Real.cos x : ℂ) - (Real.sin x : ℂ) * Complex.I := by
  have h : -Complex.I * (x : ℂ) = Complex.I * ((-x : ℝ) : ℂ) := by push_cast; ring
  rw [h, exp_I_mul_ofReal, Real.cos_neg, Real.sin_neg]
  push_cast; ring

theorem totalHolonomyTrace_exact (S β θ : ℝ) (hcos : Real.cos β ≠ 0) (hS : S = Real.sin β) :
    let U := Matrix.diagonal ![Complex.exp (Complex.I * θ), Complex.exp (-Complex.I * θ)]
    let trW := (U * holonomyExp S θ).trace
    2 * trW =
      4 * ((1 + 2 * Real.sin θ ^ 2 * Real.tan β ^ 2 : ℝ) : ℂ) ∧
      ((1 + 2 * Real.sin θ ^ 2 * Real.tan β ^ 2 : ℝ) : ℂ) =
        ((1 / Real.cos β ^ 2 : ℝ) : ℂ) -
          ((Real.tan β ^ 2 / 2 : ℝ) : ℂ) *
            (Complex.exp (2 * Complex.I * θ) + Complex.exp (-2 * Complex.I * θ)) := by
  intro U trW
  have hS1 : 1 - S ^ 2 = Real.cos β ^ 2 := by
    rw [hS]
    linarith [Real.sin_sq_add_cos_sq β]
  have hratio : (1 + S ^ 2) / (1 - S ^ 2) = 1 + 2 * Real.tan β ^ 2 := by
    rw [hS1, hS, Real.tan_eq_sin_div_cos]
    have hsc : Real.sin β ^ 2 + Real.cos β ^ 2 = 1 := Real.sin_sq_add_cos_sq β
    field_simp [hcos]
    linarith
  have hU_tr : trW =
      2 * (Real.cos θ : ℂ) ^ 2 + 2 * (Real.sin θ : ℂ) ^ 2 * (((1 + S ^ 2) / (1 - S ^ 2) : ℝ) : ℂ) := by
    have hexp : trW =
        Complex.exp (Complex.I * θ) * ((Real.cos θ : ℂ) +
            Complex.I * (Real.sin θ : ℂ) * (-(((1 + S ^ 2) / (1 - S ^ 2) : ℝ) : ℂ))) +
        Complex.exp (-Complex.I * θ) * ((Real.cos θ : ℂ) +
            Complex.I * (Real.sin θ : ℂ) * (((1 + S ^ 2) / (1 - S ^ 2) : ℝ) : ℂ)) := by
      dsimp [trW, U, holonomyExp, holonomyMat]
      simp [Matrix.trace, Matrix.diag, Matrix.mul_apply, Fin.sum_univ_two]
    rw [hexp, exp_I_mul_ofReal, exp_neg_I_mul_ofReal]
    linear_combination -(2 * (Real.sin θ : ℂ) ^ 2 * (((1 + S ^ 2) / (1 - S ^ 2) : ℝ) : ℂ)) *
      (Complex.I_sq)
  have h1 : 2 * trW = 4 * ((1 + 2 * Real.sin θ ^ 2 * Real.tan β ^ 2 : ℝ) : ℂ) := by
    rw [hU_tr, hratio]
    have hcs : (Real.cos θ : ℂ) ^ 2 + (Real.sin θ : ℂ) ^ 2 = 1 := by
      exact_mod_cast Real.cos_sq_add_sin_sq θ
    simp only [Complex.ofReal_add, Complex.ofReal_one, Complex.ofReal_mul, Complex.ofReal_ofNat,
      Complex.ofReal_pow]
    linear_combination 4 * hcs
  have h2 : ((1 + 2 * Real.sin θ ^ 2 * Real.tan β ^ 2 : ℝ) : ℂ) =
      ((1 / Real.cos β ^ 2 : ℝ) : ℂ) -
        ((Real.tan β ^ 2 / 2 : ℝ) : ℂ) *
          (Complex.exp (2 * Complex.I * θ) + Complex.exp (-2 * Complex.I * θ)) := by
    have he2p : Complex.exp (2 * Complex.I * θ) =
        (Real.cos (2 * θ) : ℂ) + (Real.sin (2 * θ) : ℂ) * Complex.I := by
      rw [show (2 : ℂ) * Complex.I * θ = Complex.I * ((2 * θ : ℝ) : ℂ) by push_cast; ring,
        exp_I_mul_ofReal]
    have he2m : Complex.exp (-2 * Complex.I * θ) =
        (Real.cos (2 * θ) : ℂ) - (Real.sin (2 * θ) : ℂ) * Complex.I := by
      rw [show -(2 : ℂ) * Complex.I * θ = -Complex.I * ((2 * θ : ℝ) : ℂ) by push_cast; ring,
        exp_neg_I_mul_ofReal]
    have hsin2 : 2 * Real.sin θ ^ 2 = 1 - Real.cos (2 * θ) := by
      rw [Real.cos_two_mul]
      linarith [Real.sin_sq_add_cos_sq θ]
    have hsec : 1 + Real.tan β ^ 2 = 1 / Real.cos β ^ 2 := by
      rw [Real.tan_eq_sin_div_cos]
      field_simp [hcos]
      exact Real.cos_sq_add_sin_sq β
    rw [he2p, he2m]
    have hreal : 1 + 2 * Real.sin θ ^ 2 * Real.tan β ^ 2 =
        1 / Real.cos β ^ 2 - Real.tan β ^ 2 * Real.cos (2 * θ) := by
      rw [← hsec, hsin2]; ring
    calc ((1 + 2 * Real.sin θ ^ 2 * Real.tan β ^ 2 : ℝ) : ℂ)
        = ((1 / Real.cos β ^ 2 - Real.tan β ^ 2 * Real.cos (2 * θ) : ℝ) : ℂ) := by rw [hreal]
      _ = ((1 / Real.cos β ^ 2 : ℝ) : ℂ) -
            ((Real.tan β ^ 2 / 2 : ℝ) : ℂ) *
              (((Real.cos (2 * θ) : ℂ) + (Real.sin (2 * θ) : ℂ) * Complex.I) +
               ((Real.cos (2 * θ) : ℂ) - (Real.sin (2 * θ) : ℂ) * Complex.I)) := by
            push_cast; ring
  exact ⟨h1, h2⟩

end NullTwistorInducedMetricAndStaggeredHolonomy

section MinkowskiMinimalSurfaceAndReggeSpectrum

def klPhi (R a ξ : ℝ) : Fin 2 → ℂ :=
  ![(Real.sqrt (R / 2) : ℂ) * Complex.exp (Complex.I * (a * ξ + Real.pi / 4)),
    (Real.sqrt (R / 2) : ℂ) * Complex.exp (-Complex.I * (a * ξ + Real.pi / 4))]

def klPsi (R a η : ℝ) : Fin 2 → ℂ :=
  ![(Real.sqrt (R / 2) : ℂ) * Complex.exp (Complex.I * (a * η - Real.pi / 4)),
    (Real.sqrt (R / 2) : ℂ) * Complex.exp (-Complex.I * (a * η - Real.pi / 4))]

def klRotMat (α : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.diagonal ![Complex.exp (Complex.I * α / 2), Complex.exp (-Complex.I * α / 2)]

theorem klPhi_monodromy (R a τ Δτ θ : ℝ) :
    klPhi R a (τ + Δτ + θ) = klRotMat (2 * a * Δτ) *ᵥ klPhi R a (τ + θ) := by
  ext i
  fin_cases i
  · simp only [klPhi, klRotMat, Matrix.mulVec_diagonal, Fin.zero_eta, Matrix.cons_val_zero]
    rw [mul_left_comm, ← Complex.exp_add]
    congr 2
    push_cast
    ring
  · simp only [klPhi, klRotMat, Matrix.mulVec_diagonal, Fin.mk_one, Matrix.cons_val_one,
      Matrix.cons_val_zero]
    rw [mul_left_comm, ← Complex.exp_add]
    congr 2
    push_cast
    ring

theorem klPsi_monodromy (R a τ Δτ θ : ℝ) :
    klPsi R a (τ + Δτ - θ) = klRotMat (2 * a * Δτ) *ᵥ klPsi R a (τ - θ) := by
  ext i
  fin_cases i
  · simp only [klPsi, klRotMat, Matrix.mulVec_diagonal, Fin.zero_eta, Matrix.cons_val_zero]
    rw [mul_left_comm, ← Complex.exp_add]
    congr 2
    push_cast
    ring
  · simp only [klPsi, klRotMat, Matrix.mulVec_diagonal, Fin.mk_one, Matrix.cons_val_one,
      Matrix.cons_val_zero]
    rw [mul_left_comm, ← Complex.exp_add]
    congr 2
    push_cast
    ring

private theorem kl_cross_algebra (s e1p e1m e2p e2m : ℂ) :
    (s * e1p) * (s * e2m) - (s * e1m) * (s * e2p) = (s * s) * (e1p * e2m - e1m * e2p) := by
  ring

private theorem kl_final_algebra (R c s : ℂ) :
    (R / 2) * (Complex.I * (c + s * Complex.I) - -Complex.I * (c - s * Complex.I)) =
      Complex.I * R * c := by
  ring

theorem kl_conformal_metric_factor {R : ℝ} (hR : 0 ≤ R) (a τ θ : ℝ) :
    let ϕ := klPhi R a (τ + θ)
    let ψ := klPsi R a (τ - θ)
    ϕ 0 * ψ 1 - ϕ 1 * ψ 0 = Complex.I * (R : ℂ) * (Real.cos (2 * a * θ) : ℂ) ∧
      Complex.normSq (ϕ 0 * ψ 1 - ϕ 1 * ψ 0) = R ^ 2 * Real.cos (2 * a * θ) ^ 2 := by
  intro ϕ ψ
  have hsq : (Real.sqrt (R / 2) : ℂ) * (Real.sqrt (R / 2) : ℂ) = (R : ℂ) / 2 := by
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt (div_nonneg hR (by norm_num))]
    exact Complex.ofReal_div R 2
  have hexp_p : Complex.exp (Complex.I * (a * (τ + θ) + Real.pi / 4)) *
      Complex.exp (-Complex.I * (a * (τ - θ) - Real.pi / 4)) =
      Complex.I * Complex.exp (Complex.I * ((2 * a * θ : ℝ) : ℂ)) := by
    have hadd : Complex.I * (↑a * (↑τ + ↑θ) + ↑Real.pi / 4) +
        -Complex.I * (↑a * (↑τ - ↑θ) - ↑Real.pi / 4) =
        Complex.I * ((Real.pi / 2 : ℝ) : ℂ) + Complex.I * ((2 * a * θ : ℝ) : ℂ) := by
      push_cast; ring
    rw [← Complex.exp_add, hadd, Complex.exp_add, exp_I_mul_ofReal, Real.cos_pi_div_two,
      Real.sin_pi_div_two]
    simp
  have hexp_m : Complex.exp (-Complex.I * (a * (τ + θ) + Real.pi / 4)) *
      Complex.exp (Complex.I * (a * (τ - θ) - Real.pi / 4)) =
      -Complex.I * Complex.exp (-Complex.I * ((2 * a * θ : ℝ) : ℂ)) := by
    have hadd : -Complex.I * (↑a * (↑τ + ↑θ) + ↑Real.pi / 4) +
        Complex.I * (↑a * (↑τ - ↑θ) - ↑Real.pi / 4) =
        -Complex.I * ((Real.pi / 2 : ℝ) : ℂ) + -Complex.I * ((2 * a * θ : ℝ) : ℂ) := by
      push_cast; ring
    rw [← Complex.exp_add, hadd, Complex.exp_add, exp_neg_I_mul_ofReal, Real.cos_pi_div_two,
      Real.sin_pi_div_two]
    simp
  have hcross : ϕ 0 * ψ 1 - ϕ 1 * ψ 0 = Complex.I * (R : ℂ) * (Real.cos (2 * a * θ) : ℂ) := by
    have h0 : ϕ 0 = (Real.sqrt (R / 2) : ℂ) *
        Complex.exp (Complex.I * (a * (τ + θ) + Real.pi / 4)) := by simp [ϕ, klPhi]
    have h1 : ϕ 1 = (Real.sqrt (R / 2) : ℂ) *
        Complex.exp (-Complex.I * (a * (τ + θ) + Real.pi / 4)) := by simp [ϕ, klPhi]
    have h2 : ψ 0 = (Real.sqrt (R / 2) : ℂ) *
        Complex.exp (Complex.I * (a * (τ - θ) - Real.pi / 4)) := by simp [ψ, klPsi]
    have h3 : ψ 1 = (Real.sqrt (R / 2) : ℂ) *
        Complex.exp (-Complex.I * (a * (τ - θ) - Real.pi / 4)) := by simp [ψ, klPsi]
    rw [h0, h1, h2, h3, kl_cross_algebra, hsq, hexp_p, hexp_m, exp_I_mul_ofReal,
      exp_neg_I_mul_ofReal]
    exact kl_final_algebra (R : ℂ) (Real.cos (2 * a * θ) : ℂ) (Real.sin (2 * a * θ) : ℂ)
  refine ⟨hcross, ?_⟩
  rw [hcross, Complex.normSq_mul, Complex.normSq_mul, Complex.normSq_I, one_mul,
    Complex.normSq_ofReal, Complex.normSq_ofReal, sq, sq]

def twistorPhase (E J σ m q K β : ℝ) : ℝ :=
  2 * Real.pi * E * K - 4 * Real.pi * (J + q / 2) -
    Real.pi * σ * K ^ 2 * (β + Real.sin (2 * β) / 2) -
    4 * Real.pi * m * K * Real.cos β - (2 / 3 : ℝ) * (Real.tan β - β)

def energyParam (σ m K β : ℝ) : ℝ :=
  σ * K * (β + Real.sin (2 * β) / 2) + 2 * m * Real.cos β

def reggeJParam (σ q K β : ℝ) : ℝ :=
  σ * K ^ 2 / 4 * (β + Real.sin (2 * β) / 2) - (1 / (6 * Real.pi)) * (Real.tan β - β) - q / 2

def reggeKDimless (x β : ℝ) : ℝ :=
  (Real.sin β / Real.cos β ^ 2) * (x + Real.sqrt (x ^ 2 - 1 / (3 * Real.pi)))

def dressedMass (x : ℝ) : ℝ :=
  x + Real.sqrt (x ^ 2 - 1 / (3 * Real.pi))

theorem twistorPhase_hasDerivAt_K (E J σ m q K β : ℝ) :
    HasDerivAt (fun k => twistorPhase E J σ m q k β)
      (2 * Real.pi * (E - energyParam σ m K β)) K := by
  have h1 : HasDerivAt (fun k => 2 * Real.pi * E * k) (2 * Real.pi * E) K := by
    simpa using (hasDerivAt_id K).const_mul (2 * Real.pi * E)
  have h2 : HasDerivAt (fun k => Real.pi * σ * k ^ 2 * (β + Real.sin (2 * β) / 2))
      (Real.pi * σ * (2 * K) * (β + Real.sin (2 * β) / 2)) K := by
    have hk2 : HasDerivAt (fun k : ℝ => k ^ 2) (2 * K) K := by
      simpa using hasDerivAt_pow 2 K
    simpa using (hk2.const_mul (Real.pi * σ)).mul_const (β + Real.sin (2 * β) / 2)
  have h3 : HasDerivAt (fun k => 4 * Real.pi * m * k * Real.cos β)
      (4 * Real.pi * m * Real.cos β) K := by
    simpa using ((hasDerivAt_id K).const_mul (4 * Real.pi * m)).mul_const (Real.cos β)
  have htot := (((h1.sub_const (4 * Real.pi * (J + q / 2))).sub h2).sub h3).sub_const
    ((2 / 3 : ℝ) * (Real.tan β - β))
  have hd : 2 * Real.pi * E - Real.pi * σ * (2 * K) * (β + Real.sin (2 * β) / 2) -
      4 * Real.pi * m * Real.cos β = 2 * Real.pi * (E - energyParam σ m K β) := by
    unfold energyParam; ring
  exact htot.congr_deriv hd

theorem twistorPhase_hasDerivAt_beta (E J σ m q K β : ℝ) (hcos : Real.cos β ≠ 0) :
    HasDerivAt (fun b => twistorPhase E J σ m q K b)
      (-(2 * Real.pi * (σ * Real.cos β ^ 2 * K ^ 2 - 2 * m * Real.sin β * K +
        (1 / (3 * Real.pi)) * Real.tan β ^ 2))) β := by
  have hsin2 : HasDerivAt (fun b => Real.sin (2 * b)) (Real.cos (2 * β) * 2) β := by
    have h2 : HasDerivAt (fun b : ℝ => 2 * b) 2 β := by
      simpa using (hasDerivAt_id β).const_mul 2
    exact (Real.hasDerivAt_sin (2 * β)).comp β h2
  have harea : HasDerivAt (fun b => b + Real.sin (2 * b) / 2) (2 * Real.cos β ^ 2) β := by
    have h := (hasDerivAt_id β).add (hsin2.div_const 2)
    have hd : (1 : ℝ) + Real.cos (2 * β) * 2 / 2 = 2 * Real.cos β ^ 2 := by
      rw [Real.cos_two_mul]; linarith [Real.sin_sq_add_cos_sq β]
    exact h.congr_deriv hd
  have hcos_d : HasDerivAt Real.cos (-Real.sin β) β := Real.hasDerivAt_cos β
  have htan_d : HasDerivAt (fun b => Real.tan b - b) (Real.tan β ^ 2) β := by
    have htan : HasDerivAt Real.tan (1 / Real.cos β ^ 2) β := by
      have hdiv := (Real.hasDerivAt_sin β).div (Real.hasDerivAt_cos β) hcos
      have hfn : Real.sin / Real.cos = Real.tan := by
        funext x; exact (Real.tan_eq_sin_div_cos x).symm
      rw [hfn] at hdiv
      refine hdiv.congr_deriv ?_
      have hsc : Real.sin β ^ 2 + Real.cos β ^ 2 = 1 := Real.sin_sq_add_cos_sq β
      field_simp [hcos]
      linarith
    have h := htan.sub (hasDerivAt_id β)
    refine h.congr_deriv ?_
    rw [Real.tan_eq_sin_div_cos]
    field_simp [hcos]
    linarith [Real.sin_sq_add_cos_sq β]
  have htot := ((((hasDerivAt_const β (2 * Real.pi * E * K - 4 * Real.pi * (J + q / 2))).sub
    (harea.const_mul (Real.pi * σ * K ^ 2))).sub
    (hcos_d.const_mul (4 * Real.pi * m * K))).sub
    (htan_d.const_mul (2 / 3 : ℝ)))
  have hfn : (fun b => twistorPhase E J σ m q K b) = fun y =>
      (2 * Real.pi * E * K - 4 * Real.pi * (J + q / 2)) -
        Real.pi * σ * K ^ 2 * (y + Real.sin (2 * y) / 2) -
        4 * Real.pi * m * K * Real.cos y - 2 / 3 * (Real.tan y - y) := rfl
  have hd : 0 - Real.pi * σ * K ^ 2 * (2 * Real.cos β ^ 2) -
      4 * Real.pi * m * K * -Real.sin β - 2 / 3 * Real.tan β ^ 2 =
      -(2 * Real.pi * (σ * Real.cos β ^ 2 * K ^ 2 - 2 * m * Real.sin β * K +
        (1 / (3 * Real.pi)) * Real.tan β ^ 2)) := by
    have hpi : Real.pi ≠ 0 := Real.pi_pos.ne'
    field_simp [hpi]
    ring
  rw [hfn]
  exact htot.congr_deriv hd

theorem chiralExistenceBound_iff {x β : ℝ} (hsin : Real.sin β ≠ 0) (hcos : Real.cos β ≠ 0) :
    (∃ K : ℝ, Real.cos β ^ 2 * K ^ 2 - 2 * x * Real.sin β * K +
        Real.tan β ^ 2 / (3 * Real.pi) = 0) ↔
      1 / (3 * Real.pi) ≤ x ^ 2 := by
  have htan_ne : Real.tan β ≠ 0 := by
    rw [Real.tan_eq_sin_div_cos]
    exact div_ne_zero hsin hcos
  have hquad_id : ∀ K : ℝ,
      Real.cos β ^ 2 * K ^ 2 - 2 * x * Real.sin β * K + Real.tan β ^ 2 / (3 * Real.pi) =
        (Real.cos β * K - x * Real.tan β) ^ 2 -
          Real.tan β ^ 2 * (x ^ 2 - 1 / (3 * Real.pi)) := by
    intro K
    rw [Real.tan_eq_sin_div_cos]
    field_simp [hcos]
    ring
  constructor
  · rintro ⟨K, hK⟩
    rw [hquad_id K] at hK
    have hsq : Real.tan β ^ 2 * (x ^ 2 - 1 / (3 * Real.pi)) =
        (Real.cos β * K - x * Real.tan β) ^ 2 := by linarith
    have hnonneg : 0 ≤ Real.tan β ^ 2 * (x ^ 2 - 1 / (3 * Real.pi)) := by
      rw [hsq]; exact sq_nonneg _
    have htan2 : 0 < Real.tan β ^ 2 := sq_pos_of_ne_zero htan_ne
    have hx : 0 ≤ x ^ 2 - 1 / (3 * Real.pi) :=
      (mul_nonneg_iff_of_pos_left htan2).mp hnonneg
    linarith
  · intro hx
    refine ⟨reggeKDimless x β, ?_⟩
    rw [hquad_id (reggeKDimless x β)]
    have hsq : (Real.sqrt (x ^ 2 - 1 / (3 * Real.pi))) ^ 2 = x ^ 2 - 1 / (3 * Real.pi) :=
      Real.sq_sqrt (sub_nonneg.mpr hx)
    have hlin : Real.cos β * reggeKDimless x β - x * Real.tan β =
        Real.tan β * Real.sqrt (x ^ 2 - 1 / (3 * Real.pi)) := by
      unfold reggeKDimless
      rw [Real.tan_eq_sin_div_cos]
      field_simp [hcos]
      ring
    rw [hlin, mul_pow, hsq, sub_self]

theorem reggeAngularMomentum_eliminates_mass {E σ m q K β : ℝ}
    (hE : E = energyParam σ m K β) :
    twistorPhase E (reggeJParam σ q K β) σ m q K β = 0 := by
  rw [hE]
  unfold twistorPhase energyParam reggeJParam
  have hpi : Real.pi ≠ 0 := Real.pi_pos.ne'
  field_simp [hpi]
  ring

theorem phaseMismatch_eq (M σ m q K β : ℝ) :
    twistorPhase M (reggeJParam σ q K β) σ m q K β =
      2 * Real.pi * K * (M - energyParam σ m K β) := by
  unfold twistorPhase energyParam reggeJParam
  have hpi : Real.pi ≠ 0 := Real.pi_pos.ne'
  field_simp [hpi]
  ring

theorem mesonMass_chiral_threshold {σ x β : ℝ} (hσ : 0 < σ)
    (hx : 1 / Real.sqrt (3 * Real.pi) ≤ x)
    (hβ0 : 0 ≤ β) (hβ1 : β < Real.pi / 2) :
    let m := x * Real.sqrt σ
    let K := reggeKDimless x β / Real.sqrt σ
    2 * m ≤ energyParam σ m K β ∧
      (0 < β → 2 * m < energyParam σ m K β) := by
  intro m K
  have hpi : 0 < Real.pi := Real.pi_pos
  have hx_pos : 0 < x := lt_of_lt_of_le (div_pos one_pos (Real.sqrt_pos.mpr (by positivity))) hx
  have hx2 : 1 / (3 * Real.pi) ≤ x ^ 2 := by
    have h1 : (1 / Real.sqrt (3 * Real.pi)) ^ 2 ≤ x ^ 2 := by
      have h0 : 0 ≤ 1 / Real.sqrt (3 * Real.pi) := by positivity
      nlinarith
    rw [div_pow, one_pow, Real.sq_sqrt (by positivity)] at h1
    exact h1
  have hxtilde : x ≤ dressedMass x := by
    unfold dressedMass
    linarith [Real.sqrt_nonneg (x ^ 2 - 1 / (3 * Real.pi))]
  have hcos_pos : 0 < Real.cos β := Real.cos_pos_of_mem_Ioo ⟨by linarith, hβ1⟩
  have hsin_nonneg : 0 ≤ Real.sin β := Real.sin_nonneg_of_nonneg_of_le_pi hβ0 (by linarith [Real.pi_pos])
  have hK_eq : σ * K = Real.sqrt σ * (Real.sin β / Real.cos β ^ 2) * dressedMass x := by
    dsimp [K, reggeKDimless, dressedMass]
    have hsq : σ / Real.sqrt σ = Real.sqrt σ := by
      rw [div_eq_iff (Real.sqrt_pos.mpr hσ).ne', Real.mul_self_sqrt hσ.le]
    calc σ * ((Real.sin β / Real.cos β ^ 2) * (x + Real.sqrt (x ^ 2 - 1 / (3 * Real.pi))) / Real.sqrt σ)
        = (σ / Real.sqrt σ) * (Real.sin β / Real.cos β ^ 2) *
            (x + Real.sqrt (x ^ 2 - 1 / (3 * Real.pi))) := by ring
      _ = Real.sqrt σ * (Real.sin β / Real.cos β ^ 2) *
            (x + Real.sqrt (x ^ 2 - 1 / (3 * Real.pi))) := by rw [hsq]
  have hE_eq : energyParam σ m K β =
      Real.sqrt σ * ((Real.sin β / Real.cos β ^ 2) * dressedMass x *
        (β + Real.sin (2 * β) / 2) + 2 * x * Real.cos β) := by
    unfold energyParam
    rw [hK_eq]
    dsimp [m]
    ring
  have hsin_ge_sin2 : β + Real.sin (2 * β) / 2 ≥ 2 * Real.sin β * Real.cos β := by
    have hsin2 : Real.sin (2 * β) = 2 * Real.sin β * Real.cos β := Real.sin_two_mul β
    have hle : Real.sin β ≤ β := by
      have hnon : MonotoneOn (fun t => t - Real.sin t) (Set.Ici 0) :=
        monotoneOn_of_deriv_nonneg (convex_Ici 0)
          ((continuous_id.sub Real.continuous_sin).continuousOn)
          ((differentiable_id.sub Real.differentiable_sin).differentiableOn)
          (fun t _ => by
            have hd : HasDerivAt (fun s => s - Real.sin s) (1 - Real.cos t) t :=
              (hasDerivAt_id t).sub (Real.hasDerivAt_sin t)
            rw [hd.deriv]; linarith [Real.cos_le_one t])
      have h0 : (0 : ℝ) - Real.sin 0 ≤ β - Real.sin β :=
        hnon (Set.mem_Ici.mpr le_rfl) hβ0 hβ0
      simp at h0; linarith
    have hcos_le : Real.cos β ≤ 1 := Real.cos_le_one β
    nlinarith
  have hkey : (Real.sin β / Real.cos β ^ 2) * dressedMass x * (β + Real.sin (2 * β) / 2) +
      2 * x * Real.cos β ≥
      2 * x * (Real.sin β ^ 2 / Real.cos β + Real.cos β) := by
    have h1 : (Real.sin β / Real.cos β ^ 2) * dressedMass x * (β + Real.sin (2 * β) / 2) ≥
        (Real.sin β / Real.cos β ^ 2) * x * (2 * Real.sin β * Real.cos β) := by
      have hf : 0 ≤ Real.sin β / Real.cos β ^ 2 := div_nonneg hsin_nonneg (sq_nonneg _)
      have hterm1 : (Real.sin β / Real.cos β ^ 2) * x ≤
          (Real.sin β / Real.cos β ^ 2) * dressedMass x :=
        mul_le_mul_of_nonneg_left hxtilde hf
      have hterm2 : 0 ≤ 2 * Real.sin β * Real.cos β := by positivity
      calc (Real.sin β / Real.cos β ^ 2) * x * (2 * Real.sin β * Real.cos β)
          ≤ (Real.sin β / Real.cos β ^ 2) * dressedMass x * (2 * Real.sin β * Real.cos β) :=
            mul_le_mul_of_nonneg_right hterm1 hterm2
        _ ≤ (Real.sin β / Real.cos β ^ 2) * dressedMass x * (β + Real.sin (2 * β) / 2) :=
            mul_le_mul_of_nonneg_left hsin_ge_sin2
              (mul_nonneg hf (le_trans hx_pos.le hxtilde))
    have h2 : (Real.sin β / Real.cos β ^ 2) * x * (2 * Real.sin β * Real.cos β) =
        2 * x * (Real.sin β ^ 2 / Real.cos β) := by
      field_simp [hcos_pos.ne']
    linarith
  have htrig : Real.sin β ^ 2 / Real.cos β + Real.cos β = 1 / Real.cos β := by
    field_simp [hcos_pos.ne']
    exact Real.sin_sq_add_cos_sq β
  have hcos_inv : 1 ≤ 1 / Real.cos β :=
    (one_le_div hcos_pos).mpr (Real.cos_le_one β)
  rw [hE_eq]
  refine ⟨?_, ?_⟩
  · have hbound : 2 * x ≤ 2 * x * (1 / Real.cos β) := by
      nlinarith
    have hcomp : 2 * m = Real.sqrt σ * (2 * x) := by dsimp [m]; ring
    rw [hcomp]
    apply mul_le_mul_of_nonneg_left _ (Real.sqrt_nonneg _)
    rw [htrig] at hkey
    linarith
  · intro hβ_pos
    have hcos_lt : Real.cos β < 1 := by
      have hanti := Real.strictAntiOn_cos
        (Set.mem_Icc.mpr ⟨le_rfl, Real.pi_pos.le⟩)
        (Set.mem_Icc.mpr ⟨hβ0, by linarith [Real.pi_pos]⟩) hβ_pos
      simpa using hanti
    have hinv_lt : 1 < 1 / Real.cos β := (one_lt_div hcos_pos).mpr hcos_lt
    have hbound : 2 * x < 2 * x * (1 / Real.cos β) := by nlinarith
    have hcomp : 2 * m = Real.sqrt σ * (2 * x) := by dsimp [m]; ring
    rw [hcomp]
    apply mul_lt_mul_of_pos_left _ (Real.sqrt_pos.mpr hσ)
    rw [htrig] at hkey
    linarith

theorem pinchSingularity_unitCircle_collision (z z₀ : ℂ) (hz : Complex.normSq z = 1) :
    star z = z⁻¹ ∧
      (z = z₀ ∧ z = (star z₀)⁻¹ → Complex.normSq z₀ = 1) := by
  have hz_ne : z ≠ 0 := by
    intro h0
    subst h0
    simp at hz
  have hstar : star z = z⁻¹ := by
    rw [inv_eq_one_div, eq_div_iff hz_ne, mul_comm, RCLike.star_def, Complex.mul_conj, hz,
      Complex.ofReal_one]
  refine ⟨hstar, ?_⟩
  rintro ⟨rfl, _⟩
  exact hz

end MinkowskiMinimalSurfaceAndReggeSpectrum

def qcdMat4E01 : Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.of fun i j => if i = 0 ∧ j = 1 then 1 else 0

def qcdMat4E10 : Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.of fun i j => if i = 1 ∧ j = 0 then 1 else 0

theorem qcdMat4E01_mul_qcdMat4E10_ne_comm :
    qcdMat4E01 * qcdMat4E10 ≠ qcdMat4E10 * qcdMat4E01 := by
  intro h
  have h00 := congrArg (fun M : Matrix (Fin 4) (Fin 4) ℝ => M 0 0) h
  simp [qcdMat4E01, qcdMat4E10, Matrix.mul_apply] at h00

def qcdMatE01 : Matrix (Fin 2) (Fin 2) ℂ := !![0, 1; 0, 0]

def qcdMatE10 : Matrix (Fin 2) (Fin 2) ℂ := !![0, 0; 1, 0]

theorem qcdMatE01_mul_qcdMatE10_ne_comm :
    qcdMatE01 * qcdMatE10 ≠ qcdMatE10 * qcdMatE01 := by
  intro h
  have h00 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℂ => M 0 0) h
  simp [qcdMatE01, qcdMatE10, Matrix.mul_apply, Fin.sum_univ_two] at h00

end GeometricQCDII
