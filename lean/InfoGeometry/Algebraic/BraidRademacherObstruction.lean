/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import Mathlib.Data.ZMod.Basic
import Mathlib.GroupTheory.PresentedGroup
import Mathlib.LinearAlgebra.Matrix.SpecialLinearGroup
import Mathlib.Tactic.Ring

/-!
# Braid Central Extension and Rademacher Quotient Obstruction

Formalizes Priority 6 of the quotient-preserving structure programme:
1. Standard generators `T = !![1, 1; 0, 1]` and `U = !![1, 0; -1, 1]` in `SL(2, ℤ)`
   satisfy the braid relation `T * U * T = U * T * U`, `(T * U)^3 = -I`, and `(T * U)^6 = I`.
2. The 3-strand braid group `Braid3` maps onto `SL(2, ℤ)` via `braidToSL2`, while the
   abelianization exponent-sum character `braidExpSum : Braid3 →* Multiplicative ℤ`
   separates all powers of `(σ₁ * σ₂)^6 ∈ ker braidToSL2`.
3. Integral Rademacher witness pair `A = !![3, 7; 2, 5]` and `B = !![3, 2; 7, 5]`
   in `SL(2, ℤ)` satisfies `A ≡ B (mod 5)` (`map (Int.castRingHom (ZMod 5))`),
   so no invariant taking distinct values `1 ≠ -1` on `A` and `B` can factor through
   reduction modulo `5`.
-/

namespace InfoGeometry.Algebraic.BraidRademacherObstruction

open Matrix

abbrev SL2Z := Matrix.SpecialLinearGroup (Fin 2) ℤ

/-- Upper shear generator `T = !![1, 1; 0, 1]` in `SL(2, ℤ)`. -/
def T : SL2Z :=
  Matrix.SpecialLinearGroup.mk !![1, 1; 0, 1] (by rw [Matrix.det_fin_two]; norm_num)

/-- Lower shear generator `U = !![1, 0; -1, 1]` in `SL(2, ℤ)`. -/
def U : SL2Z :=
  Matrix.SpecialLinearGroup.mk !![1, 0; -1, 1] (by rw [Matrix.det_fin_two]; norm_num)

private def UinvMatrix : SL2Z :=
  Matrix.SpecialLinearGroup.mk !![1, 0; 1, 1] (by rw [Matrix.det_fin_two]; norm_num)

theorem U_inv_eq : U⁻¹ = UinvMatrix := by
  symm
  apply eq_inv_of_mul_eq_one_left
  ext i j
  simp only [Matrix.SpecialLinearGroup.coe_mul, Matrix.SpecialLinearGroup.coe_one,
    Matrix.SpecialLinearGroup.coe_mk, U, UinvMatrix]
  fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]

theorem braid_relation_SL2Z : T * U * T = U * T * U := by
  ext i j
  simp only [Matrix.SpecialLinearGroup.coe_mul, Matrix.SpecialLinearGroup.coe_mk, T, U]
  fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]

/-- `-I` in `SL(2, ℤ)`. -/
def negOneSL2 : SL2Z :=
  Matrix.SpecialLinearGroup.mk !![-1, 0; 0, -1] (by rw [Matrix.det_fin_two]; norm_num)

theorem TU_cube : (T * U) ^ 3 = negOneSL2 := by
  ext i j
  simp only [Matrix.SpecialLinearGroup.coe_pow, Matrix.SpecialLinearGroup.coe_mul,
    Matrix.SpecialLinearGroup.coe_mk, T, U, negOneSL2]
  fin_cases i <;> fin_cases j <;>
    simp [pow_succ, pow_zero, Matrix.mul_apply, Fin.sum_univ_two]

theorem TU_pow_six : (T * U) ^ 6 = 1 := by
  have hsq : (T * U) ^ 6 = (T * U) ^ 3 * (T * U) ^ 3 := by
    rw [show (6 : ℕ) = 3 + 3 by rfl, pow_add]
  rw [hsq, TU_cube]
  ext i j
  simp only [Matrix.SpecialLinearGroup.coe_mul, Matrix.SpecialLinearGroup.coe_one,
    Matrix.SpecialLinearGroup.coe_mk, negOneSL2]
  fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]

/-- Defining relator `σ₀ σ₁ σ₀ (σ₁ σ₀ σ₁)⁻¹` of the 3-strand braid group `B₃`. -/
def braidRelator : FreeGroup (Fin 2) :=
  FreeGroup.of 0 * FreeGroup.of 1 * FreeGroup.of 0 *
    (FreeGroup.of 1 * FreeGroup.of 0 * FreeGroup.of 1)⁻¹

/-- The 3-strand braid group `B₃ = ⟨σ₁, σ₂ | σ₁ σ₂ σ₁ = σ₂ σ₁ σ₂⟩`. -/
abbrev Braid3 := PresentedGroup ({braidRelator} : Set (FreeGroup (Fin 2)))

/-- First Artin braid generator `σ₁`. -/
def σ₁ : Braid3 := PresentedGroup.of 0

/-- Second Artin braid generator `σ₂`. -/
def σ₂ : Braid3 := PresentedGroup.of 1

/-- Canonical surjection-target homomorphism `B₃ →* SL(2, ℤ)` sending `σ₁ ↦ T`, `σ₂ ↦ U`. -/
def braidToSL2 : Braid3 →* SL2Z :=
  PresentedGroup.toGroup (f := fun i => if i = 0 then T else U) fun r hr => by
    rw [Set.mem_singleton_iff] at hr
    subst hr
    simp only [braidRelator, map_mul, map_inv, FreeGroup.lift_apply_of]
    norm_num
    rw [braid_relation_SL2Z]
    have hinv : U⁻¹ * (T⁻¹ * U⁻¹) = (U * T * U)⁻¹ := by
      simp only [mul_inv_rev, mul_assoc]
    rw [hinv, mul_inv_cancel]

/-- Exponent-sum abelianization character `B₃ →* Multiplicative ℤ`, sending `σᵢ ↦ 1`. -/
def braidExpSum : Braid3 →* Multiplicative ℤ :=
  PresentedGroup.toGroup (f := fun _ => Multiplicative.ofAdd 1) fun r hr => by
    rw [Set.mem_singleton_iff] at hr
    subst hr
    simp only [braidRelator, map_mul, map_inv, FreeGroup.lift_apply_of, mul_inv_cancel]

theorem braidToSL2_central_cycle : braidToSL2 ((σ₁ * σ₂) ^ 6) = 1 := by
  simp only [σ₁, σ₂, map_pow, map_mul, braidToSL2, PresentedGroup.toGroup.of]
  norm_num
  exact TU_pow_six

theorem braidExpSum_central_cycle :
    braidExpSum ((σ₁ * σ₂) ^ 6) = Multiplicative.ofAdd 12 := by
  simp only [σ₁, σ₂, map_pow, map_mul, braidExpSum, PresentedGroup.toGroup.of]
  rfl

private theorem ofAdd_twelve_pow :
    ∀ k : ℕ, (Multiplicative.ofAdd (12 : ℤ)) ^ k = Multiplicative.ofAdd (12 * (k : ℤ))
  | 0 => rfl
  | k + 1 => by
    rw [pow_succ, ofAdd_twelve_pow k]
    dsimp only [← ofAdd_add]
    apply congrArg Multiplicative.ofAdd
    push_cast
    ring

/-- `(σ₁ * σ₂)^6` generates an infinite cyclic family inside `ker (B₃ → SL(2, ℤ))`. -/
theorem central_cycle_nontrivial_in_kernel :
    (σ₁ * σ₂) ^ 6 ∈ braidToSL2.ker ∧ (σ₁ * σ₂) ^ 6 ≠ 1 ∧
      Function.Injective (fun k : ℕ => ((σ₁ * σ₂) ^ 6) ^ k) := by
  refine ⟨braidToSL2_central_cycle, ?_, ?_⟩
  · intro h
    have he := congrArg braidExpSum h
    rw [braidExpSum_central_cycle, map_one] at he
    have h12 : (12 : ℤ) = 0 := Multiplicative.ofAdd.injective he
    omega
  · intro a b hab
    have hab' : ((σ₁ * σ₂) ^ 6) ^ a = ((σ₁ * σ₂) ^ 6) ^ b := hab
    have he := congrArg braidExpSum hab'
    have hpow : ∀ k : ℕ, braidExpSum (((σ₁ * σ₂) ^ 6) ^ k) = Multiplicative.ofAdd (12 * (k : ℤ)) :=
      fun k => by rw [map_pow, braidExpSum_central_cycle, ofAdd_twelve_pow]
    rw [hpow a, hpow b] at he
    have h12 := Multiplicative.ofAdd.injective he
    omega

section RademacherWitness

/-- First integral witness matrix `A = !![3, 7; 2, 5] = T * U⁻² * T²` in `SL(2, ℤ)`. -/
def witnessA : SL2Z :=
  Matrix.SpecialLinearGroup.mk !![3, 7; 2, 5] (by rw [Matrix.det_fin_two]; norm_num)

/-- Second integral witness matrix `B = !![3, 2; 7, 5] = U⁻² * T² * U⁻¹` in `SL(2, ℤ)`. -/
def witnessB : SL2Z :=
  Matrix.SpecialLinearGroup.mk !![3, 2; 7, 5] (by rw [Matrix.det_fin_two]; norm_num)

theorem witnessA_word : witnessA = T * U⁻¹ * U⁻¹ * T * T := by
  rw [U_inv_eq]
  ext i j
  simp only [Matrix.SpecialLinearGroup.coe_mul, Matrix.SpecialLinearGroup.coe_mk, witnessA, T,
    UinvMatrix]
  fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]

theorem witnessB_word : witnessB = U⁻¹ * U⁻¹ * T * T * U⁻¹ := by
  rw [U_inv_eq]
  ext i j
  simp only [Matrix.SpecialLinearGroup.coe_mul, Matrix.SpecialLinearGroup.coe_mk, witnessB, T,
    UinvMatrix]
  fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]

/-- Reduction modulo `5` sends `A` and `B` to the exact same matrix in `M₂(ℤ/5ℤ)`. -/
theorem witnessA_mod5_eq_witnessB_mod5 :
    witnessA.1.map (Int.castRingHom (ZMod 5)) =
      witnessB.1.map (Int.castRingHom (ZMod 5)) := by
  ext i j
  fin_cases i <;> fin_cases j <;> decide

/-- Any observable factoring through reduction mod `5` must agree on `A` and `B`,
so no Rademacher invariant with `ψ A = 1` and `ψ B = -1` can factor through `mod 5`. -/
theorem no_mod5_descent_for_rademacher (ψ : SL2Z → ℤ)
    (hA : ψ witnessA = 1) (hB : ψ witnessB = -1) :
    ¬ ∃ g : Matrix (Fin 2) (Fin 2) (ZMod 5) → ℤ,
      ∀ M : SL2Z, ψ M = g (M.1.map (Int.castRingHom (ZMod 5))) := by
  rintro ⟨g, hg⟩
  have h1 := hg witnessA
  have h2 := hg witnessB
  rw [witnessA_mod5_eq_witnessB_mod5] at h1
  rw [hA] at h1
  rw [hB] at h2
  omega

end RademacherWitness

end InfoGeometry.Algebraic.BraidRademacherObstruction
