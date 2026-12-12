/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/

import Mathlib.NumberTheory.ModularForms.LevelOne.GradedRing
import Mathlib.NumberTheory.ModularForms.JacobiTheta.Manifold
import InfoGeometry.GrandUnification.SiegelModularAndAddition
import InfoGeometry.Combinatorics.ExtendedBinaryGolayWeightEnumerator

/-!
# Level-1 Modular Forms and Leech Lattice Theta Series (`E₄`, `E₆`, `E₁₂`, `Δ`, `Θ_{E₈}`, `Θ_{Λ₂₄}`)

This module connects the Jacobi theta constants (`θ₃`, `θ₄`, `θ₂`) and Landen doubling identities
from `InfoGeometry.GrandUnification.SiegelModularAndAddition`, as well as the extended binary
Golay code weight enumerator `encoded_weight_data` from
`InfoGeometry.Combinatorics.ExtendedBinaryGolayWeightEnumerator`, directly to Mathlib's native
level-1 `ModularForm 𝒮ℒ k` API and Sturm bound (`ModularForm.sturm_bound_levelOne_nat`).

## Main definitions and theorems

* `ramanujan_E₄_cube_sub_E₆_sq`: `E₄³ - E₆² = 1728 • Δ` in `ModularForm 𝒮ℒ 12`.
* `leechModularForm`: `E₁₂ - (65520 / 691) • Δ : ModularForm 𝒮ℒ 12`.
* `leechModularForm_eq_E₄_cube_sub_720_discriminant`: `E₁₂ - (65520 / 691) • Δ = E₄³ - 720 • Δ`.
* `leechModularForm_eq_E₆_sq_add_1008_discriminant`: `E₁₂ - (65520 / 691) • Δ = E₆² + 1008 • Δ`.
* `leechModularForm_qExpansion_coeff_{zero,one,two}`: `[1, 0, 196560]` (no roots, 196,560 minimal
  vectors in `Λ₂₄`).
* `thetaE8Form` and `thetaE8Form_eq_E₄`: `(θ₃⁸ + θ₄⁸ + θ₂⁸) / 2 = E₄` as `ModularForm 𝒮ℒ 4`.
* `thetaDeltaForm` and `thetaDeltaForm_eq_discriminant`: `(θ₂ θ₃ θ₄)⁸ / 256 = Δ` as
  `ModularForm 𝒮ℒ 12`.
* `golayWeightTheta` and `thetaLeech`: Construction-B Golay weight-enumerator expression
  `((golayWeightTheta (θ₃(2τ)) (θ₂(2τ)) + θ₄(2τ)²⁴) / 2) + (θ₂(τ)¹² * (θ₃(τ)¹² - θ₄(τ)¹²)) / 2`
  and `thetaLeech_eq_thetaE8_cube_sub_720_thetaDelta`, `thetaLeechForm_eq_leechModularForm`.
-/

noncomputable section

open scoped UpperHalfPlane ModularForm MatrixGroups Manifold
open Complex Real UpperHalfPlane ModularGroup ModularForm EisensteinSeries
open InfoGeometry.GrandUnification.SiegelModularAndAddition
open InfoGeometry.Combinatorics.ExtendedBinaryGolay

namespace InfoGeometry.Canonical.LeechModularThetaForm

local notation "ΔMod" => (ModularFormClass.modularForm CuspForm.discriminant : ModularForm 𝒮ℒ 12)

section WeightTwelveIdentities

/-- Normalized level-1 weight-12 Eisenstein series `E₁₂`. -/
def E₁₂ : ModularForm 𝒮ℒ 12 := E (by norm_num : 3 ≤ 12)

/-- `E₄³` viewed in `ModularForm 𝒮ℒ 12`. -/
def E₄Cube : ModularForm 𝒮ℒ 12 := ModularForm.mcast (by decide) (E₄.pow 3)

/-- `E₆²` viewed in `ModularForm 𝒮ℒ 12`. -/
def E₆Sq : ModularForm 𝒮ℒ 12 := ModularForm.mcast (by decide) (E₆.pow 2)

@[simp]
theorem E₄Cube_apply (z : ℍ) : E₄Cube z = E₄ z ^ 3 := by
  simp only [E₄Cube, ModularForm.coe_mcast, ModularForm.coe_pow, Pi.pow_apply]

@[simp]
theorem E₆Sq_apply (z : ℍ) : E₆Sq z = E₆ z ^ 2 := by
  simp only [E₆Sq, ModularForm.coe_mcast, ModularForm.coe_pow, Pi.pow_apply]

/-- Ramanujan's level-1 discriminant identity in `ModularForm 𝒮ℒ 12`:
`E₄³ - E₆² = 1728 • Δ`. -/
theorem ramanujan_E₄_cube_sub_E₆_sq :
    E₄Cube - E₆Sq = (1728 : ℂ) • ΔMod := by
  ext z
  simp only [FunLike.coe_sub, Pi.sub_apply, FunLike.coe_smul, Pi.smul_apply,
    smul_eq_mul, E₄Cube_apply, E₆Sq_apply]
  have h := ModularForm.discriminant_eq_E₄_cube_sub_E₆_sq z
  change ModularForm.discriminant z = (E₄ z ^ 3 - E₆ z ^ 2) / 1728 at h
  have hΔ : ΔMod z = ModularForm.discriminant z := rfl
  rw [hΔ, h]
  ring

private theorem E₄_qExpansion_coeff_two : (qExpansion 1 E₄).coeff 2 = 2160 := by
  norm_num [E_qExpansion_coeff _ ⟨2, rfl⟩, show bernoulli 4 = -1 / 30 by decide +kernel,
    ArithmeticFunction.sigma_apply, show Nat.divisors 2 = {1, 2} by decide]

private theorem E₆_qExpansion_coeff_two : (qExpansion 1 E₆).coeff 2 = -16632 := by
  norm_num [E_qExpansion_coeff _ ⟨3, rfl⟩, show bernoulli 6 = 1 / 42 by decide +kernel,
    ArithmeticFunction.sigma_apply, show Nat.divisors 2 = {1, 2} by decide]

private theorem E₁₂_qExpansion_coeff_zero : (qExpansion 1 E₁₂).coeff 0 = 1 :=
  E_qExpansion_coeff_zero (by norm_num) ⟨6, rfl⟩

private theorem E₁₂_qExpansion_coeff_one : (qExpansion 1 E₁₂).coeff 1 = 65520 / 691 := by
  norm_num [E₁₂, E_qExpansion_coeff _ ⟨6, rfl⟩,
    show bernoulli 12 = -691 / 2730 by decide +kernel]

private theorem ΔMod_qExpansion_coeff_zero : (qExpansion 1 ΔMod).coeff 0 = 0 :=
  CuspFormClass.qExpansion_coeff_zero CuspForm.discriminant one_pos one_mem_strictPeriods_SL

private theorem ΔMod_qExpansion_coeff_one : (qExpansion 1 ΔMod).coeff 1 = 1 :=
  discriminant_qExpansion_coeff_one

/-- `Δ` has `q²` coefficient `-24`, derived directly from `E₄³ - E₆² = 1728 • Δ`. -/
  private theorem coeff_zero_mul (p q : PowerSeries ℂ) :
      (p * q).coeff 0 = p.coeff 0 * q.coeff 0 := by
    simp [PowerSeries.coeff_mul]

  private theorem coeff_one_mul (p q : PowerSeries ℂ) :
      (p * q).coeff 1 = p.coeff 0 * q.coeff 1 + p.coeff 1 * q.coeff 0 := by
    rw [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_succ]
    simp

  private theorem coeff_two_mul (p q : PowerSeries ℂ) :
      (p * q).coeff 2 = p.coeff 0 * q.coeff 2 + p.coeff 1 * q.coeff 1 + p.coeff 2 * q.coeff 0 := by
    rw [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_succ, Finset.Nat.sum_antidiagonal_succ]
    simp [add_assoc]

  private theorem qExpansion_sub_smul (f g : ModularForm 𝒮ℒ 12) (c : ℂ) :
      qExpansion 1 (⇑f - c • ⇑g) = qExpansion 1 f - c • qExpansion 1 g := by
    rw [show (⇑f - c • ⇑g : ℍ → ℂ) = ⇑f - ⇑(c • g) from rfl,
      ModularForm.qExpansion_sub one_pos one_mem_strictPeriods_SL f (c • g)]
    change qExpansion 1 f - qExpansion 1 (c • ⇑g) = _
    rw [ModularForm.qExpansion_smul one_pos one_mem_strictPeriods_SL c g]

theorem ΔMod_qExpansion_coeff_two : (qExpansion 1 ΔMod).coeff 2 = -24 := by
  have hfn : (⇑E₄Cube - ⇑E₆Sq : ℍ → ℂ) = ⇑((1728 : ℂ) • ΔMod) := by
    have hram := congrArg DFunLike.coe ramanujan_E₄_cube_sub_E₆_sq
    simpa [FunLike.coe_sub] using hram
  have hq : qExpansion 1 (⇑E₄Cube - ⇑E₆Sq) = qExpansion 1 ⇑((1728 : ℂ) • ΔMod) :=
    congrArg (qExpansion 1) hfn
  rw [ModularForm.qExpansion_sub one_pos one_mem_strictPeriods_SL E₄Cube E₆Sq] at hq
  change qExpansion 1 E₄Cube - qExpansion 1 E₆Sq = qExpansion 1 ((1728 : ℂ) • ⇑ΔMod) at hq
  rw [ModularForm.qExpansion_smul one_pos one_mem_strictPeriods_SL (1728 : ℂ) ΔMod] at hq
  have hq4 : qExpansion 1 E₄Cube = (qExpansion 1 E₄) ^ 3 := by
    change qExpansion 1 (E₄.pow 3 : ModularForm 𝒮ℒ (4 + 4 + 4)) = _
    rw [ModularForm.qExpansion_pow one_pos one_mem_strictPeriods_SL]
  have hq6 : qExpansion 1 E₆Sq = (qExpansion 1 E₆) ^ 2 := by
    change qExpansion 1 (E₆.pow 2 : ModularForm 𝒮ℒ (6 + 6)) = _
    rw [ModularForm.qExpansion_pow one_pos one_mem_strictPeriods_SL]
  have hc2 := congrArg (·.coeff 2) hq
  rw [map_sub, hq4, hq6, pow_succ, pow_two, pow_two] at hc2
  simp only [coeff_two_mul, coeff_one_mul, coeff_zero_mul, PowerSeries.coeff_smul, smul_eq_mul,
    E_qExpansion_coeff_zero (by norm_num : 3 ≤ 4) ⟨2, rfl⟩,
    E_qExpansion_coeff_zero (by norm_num : 3 ≤ 6) ⟨3, rfl⟩,
    E₄_qExpansion_coeff_one, E₆_qExpansion_coeff_one,
    E₄_qExpansion_coeff_two, E₆_qExpansion_coeff_two] at hc2
  linear_combination -hc2 / 1728

/-- Canonical weight-12 Leech lattice modular form `Θ_{Λ₂₄} = E₁₂ - (65520 / 691) • Δ`. -/
def leechModularForm : ModularForm 𝒮ℒ 12 :=
  E₁₂ - (65520 / 691 : ℂ) • ΔMod

/-- Weight-12 Sturm-bound identity `E₁₂ - (65520 / 691) Δ = E₄³ - 720 Δ`. -/
theorem leechModularForm_eq_E₄_cube_sub_720_discriminant :
    leechModularForm = E₄Cube - (720 : ℂ) • ΔMod := by
  let diff : ModularForm 𝒮ℒ 12 := leechModularForm - (E₄Cube - (720 : ℂ) • ΔMod)
  have hq :
      qExpansion 1 diff =
        (qExpansion 1 E₁₂ - (65520 / 691 : ℂ) • qExpansion 1 ΔMod) -
          ((qExpansion 1 E₄) ^ 3 - (720 : ℂ) • qExpansion 1 ΔMod) := by
    have hq4 : qExpansion 1 E₄Cube = (qExpansion 1 E₄) ^ 3 := by
      change qExpansion 1 (E₄.pow 3 : ModularForm 𝒮ℒ (4 + 4 + 4)) = _
      rw [ModularForm.qExpansion_pow one_pos one_mem_strictPeriods_SL]
    change qExpansion 1 (⇑leechModularForm - ⇑(E₄Cube - (720 : ℂ) • ΔMod)) = _
    rw [ModularForm.qExpansion_sub one_pos one_mem_strictPeriods_SL]
    have hqL : qExpansion 1 leechModularForm =
        qExpansion 1 E₁₂ - (65520 / 691 : ℂ) • qExpansion 1 ΔMod := by
      change qExpansion 1 (⇑E₁₂ - (65520 / 691 : ℂ) • ⇑ΔMod) = _
      exact qExpansion_sub_smul E₁₂ ΔMod (65520 / 691 : ℂ)
    have hqR : qExpansion 1 (E₄Cube - (720 : ℂ) • ΔMod) =
        qExpansion 1 E₄Cube - (720 : ℂ) • qExpansion 1 ΔMod :=
      qExpansion_sub_smul E₄Cube ΔMod (720 : ℂ)
    change qExpansion 1 leechModularForm - qExpansion 1 (E₄Cube - (720 : ℂ) • ΔMod) = _
    rw [hqL, hqR, hq4]
  have h0 : (qExpansion 1 diff).coeff 0 = 0 := by
    rw [hq, pow_succ, pow_two]
    simp only [map_sub, PowerSeries.coeff_smul, smul_eq_mul, coeff_zero_mul,
      E₁₂_qExpansion_coeff_zero, ΔMod_qExpansion_coeff_zero,
      E_qExpansion_coeff_zero (by norm_num : 3 ≤ 4) ⟨2, rfl⟩]
    norm_num
  have h1 : (qExpansion 1 diff).coeff 1 = 0 := by
    rw [hq, pow_succ, pow_two]
    simp only [map_sub, PowerSeries.coeff_smul, smul_eq_mul, coeff_one_mul, coeff_zero_mul,
      E₁₂_qExpansion_coeff_one, ΔMod_qExpansion_coeff_one,
      E₄_qExpansion_coeff_one, E_qExpansion_coeff_zero (by norm_num : 3 ≤ 4) ⟨2, rfl⟩]
    norm_num
  have hord : (↑(12 / 12 : ℕ) : ℕ∞) < (qExpansion 1 diff).order := by
    refine (Nat.cast_lt.mpr (by decide : 12 / 12 < 2)).trans_le
      (PowerSeries.nat_le_order _ 2 fun n hn => ?_)
    have hn' : n = 0 ∨ n = 1 := by omega
    rcases hn' with rfl | rfl <;> assumption
  have hzero : diff = 0 := ModularForm.sturm_bound_levelOne_nat (k := 12) (f := diff) hord
  exact sub_eq_zero.mp hzero

/-- Equivalent Ramanujan representation `E₁₂ - (65520 / 691) Δ = E₆² + 1008 Δ`. -/
theorem leechModularForm_eq_E₆_sq_add_1008_discriminant :
    leechModularForm = E₆Sq + (1008 : ℂ) • ΔMod := by
  rw [leechModularForm_eq_E₄_cube_sub_720_discriminant]
  have hram := congrArg DFunLike.coe ramanujan_E₄_cube_sub_E₆_sq
  ext z
  have hz := congrFun hram z
  simp only [FunLike.coe_sub, Pi.sub_apply, FunLike.coe_add, Pi.add_apply,
    FunLike.coe_smul, Pi.smul_apply, smul_eq_mul] at hz ⊢
  linear_combination hz

theorem leechModularForm_qExpansion_coeff_zero : (qExpansion 1 leechModularForm).coeff 0 = 1 := by
  have hqL : qExpansion 1 leechModularForm =
      qExpansion 1 E₁₂ - (65520 / 691 : ℂ) • qExpansion 1 ΔMod := by
    change qExpansion 1 (⇑E₁₂ - (65520 / 691 : ℂ) • ⇑ΔMod) = _
    exact qExpansion_sub_smul E₁₂ ΔMod (65520 / 691 : ℂ)
  rw [hqL, map_sub, PowerSeries.coeff_smul, smul_eq_mul, E₁₂_qExpansion_coeff_zero,
    ΔMod_qExpansion_coeff_zero]
  norm_num

theorem leechModularForm_qExpansion_coeff_one : (qExpansion 1 leechModularForm).coeff 1 = 0 := by
  have hqL : qExpansion 1 leechModularForm =
      qExpansion 1 E₁₂ - (65520 / 691 : ℂ) • qExpansion 1 ΔMod := by
    change qExpansion 1 (⇑E₁₂ - (65520 / 691 : ℂ) • ⇑ΔMod) = _
    exact qExpansion_sub_smul E₁₂ ΔMod (65520 / 691 : ℂ)
  rw [hqL]
  simp only [map_sub, PowerSeries.coeff_smul, smul_eq_mul, E₁₂_qExpansion_coeff_one,
    ΔMod_qExpansion_coeff_one]
  norm_num

/-- Kissing number of the Leech lattice (`196,560`) as the `q²` coefficient of
`E₁₂ - (65520 / 691) Δ`. -/
theorem leechModularForm_qExpansion_coeff_two :
    (qExpansion 1 leechModularForm).coeff 2 = 196560 := by
  rw [leechModularForm_eq_E₄_cube_sub_720_discriminant]
  have hqR : qExpansion 1 (E₄Cube - (720 : ℂ) • ΔMod) =
      (qExpansion 1 E₄) ^ 3 - (720 : ℂ) • qExpansion 1 ΔMod := by
    have hq4 : qExpansion 1 E₄Cube = (qExpansion 1 E₄) ^ 3 := by
      change qExpansion 1 (E₄.pow 3 : ModularForm 𝒮ℒ (4 + 4 + 4)) = _
      rw [ModularForm.qExpansion_pow one_pos one_mem_strictPeriods_SL]
    change qExpansion 1 (⇑E₄Cube - (720 : ℂ) • ⇑ΔMod) = _
    rw [qExpansion_sub_smul E₄Cube ΔMod (720 : ℂ), hq4]
  change (qExpansion 1 (E₄Cube - (720 : ℂ) • ΔMod)).coeff 2 = 196560
  rw [hqR, pow_succ, pow_two]
  simp only [map_sub, coeff_two_mul, coeff_one_mul, coeff_zero_mul,
    PowerSeries.coeff_smul, smul_eq_mul,
    E_qExpansion_coeff_zero (by norm_num : 3 ≤ 4) ⟨2, rfl⟩,
    E₄_qExpansion_coeff_one, E₄_qExpansion_coeff_two, ΔMod_qExpansion_coeff_two]
  norm_num

end WeightTwelveIdentities

section JacobiThetaModularForms

/-- Standard Jacobi theta weight-4 series realizing the `E₈` root lattice theta series:
`Θ_{E₈}(τ) = (θ₃(τ)⁸ + θ₄(τ)⁸ + θ₂(τ)⁸) / 2`. -/
def thetaE8 (τ : ℂ) : ℂ :=
  (theta3 τ ^ 8 + theta4 τ ^ 8 + theta2 τ ^ 8) / 2

/-- Standard Jacobi theta weight-12 cusp series `((θ₂ θ₃ θ₄)⁸) / 256` realizing `Δ`. -/
def thetaDelta (τ : ℂ) : ℂ :=
  (theta2 τ * theta3 τ * theta4 τ) ^ 8 / 256

private theorem jacobiTheta_S_smul_half (τ : ℍ) :
    jacobiTheta ↑(ModularGroup.S • τ) = (-Complex.I * (τ : ℂ)) ^ (1 / 2 : ℂ) * jacobiTheta (τ : ℂ) := by
  have h := jacobiTheta_S_smul τ
  simpa using h

private theorem cpow_half_pow_eight (τ : ℍ) :
    ((-Complex.I * (τ : ℂ)) ^ (1 / 2 : ℂ)) ^ 8 = (τ : ℂ) ^ 4 := by
  have hre : 0 < (-Complex.I * (τ : ℂ)).re := by
    simpa [Complex.mul_re] using τ.2
  have hne : (-Complex.I * (τ : ℂ)) ≠ 0 := by
    intro h0
    rw [h0, Complex.zero_re] at hre
    exact lt_irrefl _ hre
  have hsq : ((-Complex.I * (τ : ℂ)) ^ (1 / 2 : ℂ)) * ((-Complex.I * (τ : ℂ)) ^ (1 / 2 : ℂ)) =
      (-Complex.I * (τ : ℂ)) := by
    rw [← Complex.cpow_add _ _ hne]
    norm_num
  calc
    ((-Complex.I * (τ : ℂ)) ^ (1 / 2 : ℂ)) ^ 8 =
        (((-Complex.I * (τ : ℂ)) ^ (1 / 2 : ℂ)) *
          ((-Complex.I * (τ : ℂ)) ^ (1 / 2 : ℂ))) ^ 4 := by ring
    _ = (-Complex.I * (τ : ℂ)) ^ 4 := by rw [hsq]
    _ = (-Complex.I) ^ 4 * (τ : ℂ) ^ 4 := mul_pow _ _ _
    _ = (τ : ℂ) ^ 4 := by
        rw [show (-Complex.I) ^ 4 = ((Complex.I ^ 2) ^ 2 : ℂ) by ring, Complex.I_sq]
        norm_num

theorem thetaE8_T_invariance (τ : ℂ) : thetaE8 (τ + 1) = thetaE8 τ := by
  unfold thetaE8
  rw [theta3_one_add, theta4_one_add, theta2_one_add_pow_eight]
  ring

theorem thetaE8_S_transform (τ : ℍ) :
    thetaE8 ↑(ModularGroup.S • τ) = (τ : ℂ) ^ 4 * thetaE8 (τ : ℂ) := by
  unfold thetaE8
  have h3 : theta3 ↑(ModularGroup.S • τ) = (-Complex.I * (τ : ℂ)) ^ (1 / 2 : ℂ) * theta3 τ :=
    jacobiTheta_S_smul_half τ
  have h4 := theta4_S_smul τ
  have h2 := theta2_S_smul τ
  rw [h3, h4, h2, mul_pow, mul_pow, mul_pow, cpow_half_pow_eight]
  ring

theorem thetaDelta_T_invariance (τ : ℂ) : thetaDelta (τ + 1) = thetaDelta τ := by
  unfold thetaDelta
  rw [mul_pow, mul_pow, theta3_one_add, theta4_one_add, theta2_one_add_pow_eight]
  ring

theorem thetaDelta_S_transform (τ : ℍ) :
    thetaDelta ↑(ModularGroup.S • τ) = (τ : ℂ) ^ 12 * thetaDelta (τ : ℂ) := by
  unfold thetaDelta
  have h3 : theta3 ↑(ModularGroup.S • τ) = (-Complex.I * (τ : ℂ)) ^ (1 / 2 : ℂ) * theta3 τ :=
    jacobiTheta_S_smul_half τ
  have h4 := theta4_S_smul τ
  have h2 := theta2_S_smul τ
  rw [h3, h4, h2]
  have hpow24 :
      ((-Complex.I * (τ : ℂ)) ^ (1 / 2 : ℂ)) ^ 24 = (τ : ℂ) ^ 12 := by
    calc
      ((-Complex.I * (τ : ℂ)) ^ (1 / 2 : ℂ)) ^ 24 =
          (((-Complex.I * (τ : ℂ)) ^ (1 / 2 : ℂ)) ^ 8) ^ 3 := by ring
      _ = ((τ : ℂ) ^ 4) ^ 3 := by rw [cpow_half_pow_eight]
      _ = (τ : ℂ) ^ 12 := by ring
  calc
    (((-Complex.I * (τ : ℂ)) ^ (1 / 2 : ℂ) * theta4 τ) *
        ((-Complex.I * (τ : ℂ)) ^ (1 / 2 : ℂ) * theta3 τ) *
        ((-Complex.I * (τ : ℂ)) ^ (1 / 2 : ℂ) * theta2 τ)) ^ 8 / 256 =
        ((-Complex.I * (τ : ℂ)) ^ (1 / 2 : ℂ)) ^ 24 *
          (theta2 τ * theta3 τ * theta4 τ) ^ 8 / 256 := by ring
    _ = (τ : ℂ) ^ 12 * thetaDelta (τ : ℂ) := by
        unfold thetaDelta
        rw [hpow24]
        ring

private theorem diff_theta3 (τ : ℍ) : DifferentiableAt ℂ theta3 (τ : ℂ) :=
  differentiableAt_jacobiTheta τ.2

private theorem diff_theta4 (τ : ℍ) : DifferentiableAt ℂ theta4 (τ : ℂ) :=
  differentiableAt_jacobiTheta₂_snd (1 / 2) τ.2

private theorem diff_theta2 (τ : ℍ) : DifferentiableAt ℂ theta2 (τ : ℂ) := by
  have hhalf : DifferentiableAt ℂ (fun w : ℂ => w / 2) (τ : ℂ) :=
    (differentiableAt_id (𝕜 := ℂ)).div_const 2
  have hpair : DifferentiableAt ℂ (fun w : ℂ => (w / 2, w)) (τ : ℂ) :=
    hhalf.prodMk (differentiableAt_id (𝕜 := ℂ))
  have hJ : DifferentiableAt ℂ (fun w : ℂ => jacobiTheta₂ (w / 2) w) (τ : ℂ) := by
    have hcomp := HasFDerivAt.comp (f := fun w : ℂ => (w / 2, w)) (τ : ℂ)
      (hasFDerivAt_jacobiTheta₂ ((τ : ℂ) / 2) τ.2) hpair.hasFDerivAt
    exact hcomp.differentiableAt
  have hExp : DifferentiableAt ℂ (fun w : ℂ => Complex.exp (Real.pi * Complex.I * w / 4)) (τ : ℂ) :=
    ((differentiableAt_const _).mul (differentiableAt_id (𝕜 := ℂ)) |>.div_const 4).cexp
  exact hExp.mul hJ

private theorem mdifferentiable_thetaE8 : MDiff (fun τ : ℍ => thetaE8 (τ : ℂ)) := fun τ =>
  (((((diff_theta3 τ).pow 8).add ((diff_theta4 τ).pow 8)).add
    ((diff_theta2 τ).pow 8)).div_const 2).mdifferentiableAt.comp τ τ.mdifferentiable_coe

private theorem mdifferentiable_thetaDelta : MDiff (fun τ : ℍ => thetaDelta (τ : ℂ)) := fun τ =>
  (((((diff_theta2 τ).mul (diff_theta3 τ)).mul (diff_theta4 τ)).pow 8).div_const
    256).mdifferentiableAt.comp τ τ.mdifferentiable_coe

private theorem theta3_tendsto_atImInfty :
    Filter.Tendsto (fun τ : ℍ => theta3 (τ : ℂ)) UpperHalfPlane.atImInfty (nhds 1) := by
  have hb := isBigO_at_im_infty_jacobiTheta_sub_one
  have h0 : Filter.Tendsto (fun τ : ℍ => Real.exp (-Real.pi * τ.im)) UpperHalfPlane.atImInfty (nhds 0) := by
    have hmul : Filter.Tendsto (fun τ : ℍ => -Real.pi * τ.im) UpperHalfPlane.atImInfty Filter.atBot :=
      (tendsto_const_nhds (x := -Real.pi)).neg_mul_atTop (by linarith [Real.pi_pos]) Filter.tendsto_comap
    exact Real.tendsto_exp_atBot.comp hmul
  have hsub : Filter.Tendsto (fun τ : ℍ => jacobiTheta (τ : ℂ) - 1) UpperHalfPlane.atImInfty (nhds 0) :=
    (hb.comp_tendsto UpperHalfPlane.tendsto_coe_atImInfty).trans_tendsto h0
  simpa [theta3] using hsub.add_const 1

private theorem theta4_tendsto_atImInfty :
    Filter.Tendsto (fun τ : ℍ => theta4 (τ : ℂ)) UpperHalfPlane.atImInfty (nhds 1) := by
  have h1 : Filter.Tendsto (fun τ : ℍ => (τ : ℂ) + 1) UpperHalfPlane.atImInfty
      (Filter.comap Complex.im Filter.atTop) := by
    rw [Filter.tendsto_comap_iff]
    exact Filter.tendsto_comap.congr fun τ => by simp
  have h0 : Filter.Tendsto (fun τ : ℍ => Real.exp (-Real.pi * ((τ : ℂ) + 1).im))
      UpperHalfPlane.atImInfty (nhds 0) := by
    have hmul : Filter.Tendsto (fun τ : ℍ => -Real.pi * ((τ : ℂ) + 1).im)
        UpperHalfPlane.atImInfty Filter.atBot :=
      (tendsto_const_nhds (x := -Real.pi)).neg_mul_atTop (by linarith [Real.pi_pos])
        (Filter.tendsto_comap.congr fun τ => by simp)
    exact Real.tendsto_exp_atBot.comp hmul
  have hsub : Filter.Tendsto (fun τ : ℍ => theta4 (τ : ℂ) - 1) UpperHalfPlane.atImInfty (nhds 0) := by
    have hcomp := (isBigO_at_im_infty_jacobiTheta_sub_one.comp_tendsto h1).trans_tendsto h0
    refine hcomp.congr fun τ => ?_
    change jacobiTheta ((τ : ℂ) + 1) - 1 = theta4 (τ : ℂ) - 1
    rw [add_comm (τ : ℂ) 1]
    change theta3 (1 + (τ : ℂ)) - 1 = theta4 (τ : ℂ) - 1
    rw [add_comm (1 : ℂ) (τ : ℂ), theta3_one_add]
  simpa using hsub.add_const 1

private theorem norm_jacobiTheta₂_half_sub_two_le (τ : ℍ) :
    ‖jacobiTheta₂ ((τ : ℂ) / 2) (τ : ℂ) - 2‖ ≤
      2 * (Real.exp (-Real.pi * τ.im) / (1 - Real.exp (-Real.pi * τ.im))) := by
  have hsum : HasSum (fun n : ℤ => jacobiTheta₂_term n ((τ : ℂ) / 2) (τ : ℂ))
      (jacobiTheta₂ ((τ : ℂ) / 2) (τ : ℂ)) :=
    hasSum_jacobiTheta₂_term ((τ : ℂ) / 2) τ.2
  have hterm_val : ∀ n : ℤ,
      jacobiTheta₂_term n ((τ : ℂ) / 2) (τ : ℂ) =
        Complex.exp (Real.pi * Complex.I * (((n : ℂ) ^ 2 + n) * (τ : ℂ))) := by
    intro n
    dsimp [jacobiTheta₂_term]
    congr 1
    ring
  have hnorm_term : ∀ n : ℤ,
      ‖jacobiTheta₂_term n ((τ : ℂ) / 2) (τ : ℂ)‖ =
        Real.exp (-Real.pi * (((n : ℝ) ^ 2 + n) * τ.im)) := by
    intro n
    rw [hterm_val n, Complex.norm_exp]
    congr 1
    have hpow : ((n : ℂ) ^ 2 + (n : ℂ)) = ((((n : ℝ) ^ 2 + (n : ℝ)) : ℝ) : ℂ) := by
      push_cast; ring
    rw [hpow]
    simp only [Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
      Complex.I_re, Complex.I_im, UpperHalfPlane.coe_im]
    ring
  have hnat := hsum.nat_add_neg
  have h0 : jacobiTheta₂_term 0 ((τ : ℂ) / 2) (τ : ℂ) = 1 := by
    rw [hterm_val 0]; simp
  have hm1 : jacobiTheta₂_term (-1) ((τ : ℂ) / 2) (τ : ℂ) = 1 := by
    rw [hterm_val (-1)]; norm_num
  rw [← hasSum_nat_add_iff' 1] at hnat
  simp only [Finset.sum_range_one, Nat.cast_zero, neg_zero] at hnat
  rw [h0, add_sub_assoc] at hnat
  have hneg_sum :
      Summable (fun n : ℕ => jacobiTheta₂_term (-((n + 1 : ℕ) : ℤ)) ((τ : ℂ) / 2) (τ : ℂ)) :=
    hsum.summable.comp_injective fun a b h => by omega
  have hpos_sum :
      Summable (fun n : ℕ => jacobiTheta₂_term ((n + 1 : ℕ) : ℤ) ((τ : ℂ) / 2) (τ : ℂ)) :=
    hsum.summable.comp_injective fun a b h => by omega
  have hneg_tail_sum :
      Summable (fun n : ℕ => jacobiTheta₂_term (-((n + 2 : ℕ) : ℤ)) ((τ : ℂ) / 2) (τ : ℂ)) :=
    hsum.summable.comp_injective fun a b h => by omega
  have hsplit_neg :
      HasSum (fun n : ℕ => jacobiTheta₂_term (-((n + 1 : ℕ) : ℤ)) ((τ : ℂ) / 2) (τ : ℂ) +
          jacobiTheta₂_term ((n + 1 : ℕ) : ℤ) ((τ : ℂ) / 2) (τ : ℂ))
        (jacobiTheta₂ ((τ : ℂ) / 2) (τ : ℂ) - 1) := by
    have hnat' :
        HasSum (fun n : ℕ => jacobiTheta₂_term (-((n + 1 : ℕ) : ℤ)) ((τ : ℂ) / 2) (τ : ℂ) +
            jacobiTheta₂_term ((n + 1 : ℕ) : ℤ) ((τ : ℂ) / 2) (τ : ℂ))
          (jacobiTheta₂ ((τ : ℂ) / 2) (τ : ℂ) + (1 - (1 + 1))) := by
      refine hnat.congr_fun fun n => ?_
      rw [add_comm]
    convert hnat' using 1
    ring
  have hneg0 : (∑' n : ℕ, jacobiTheta₂_term (-((n + 1 : ℕ) : ℤ)) ((τ : ℂ) / 2) (τ : ℂ)) =
      1 + ∑' n : ℕ, jacobiTheta₂_term (-((n + 2 : ℕ) : ℤ)) ((τ : ℂ) / 2) (τ : ℂ) := by
    rw [hneg_sum.tsum_eq_zero_add, show (-((0 + 1 : ℕ) : ℤ)) = -1 by ring, hm1]
  have hval : jacobiTheta₂ ((τ : ℂ) / 2) (τ : ℂ) - 2 =
      ∑' n : ℕ, (jacobiTheta₂_term ((n + 1 : ℕ) : ℤ) ((τ : ℂ) / 2) (τ : ℂ) +
        jacobiTheta₂_term (-((n + 2 : ℕ) : ℤ)) ((τ : ℂ) / 2) (τ : ℂ)) := by
    have htot := hsplit_neg.tsum_eq
    rw [hneg_sum.tsum_add hpos_sum, hneg0] at htot
    rw [hpos_sum.tsum_add hneg_tail_sum]
    linear_combination -htot
  have hsum_tail :
      HasSum (fun n : ℕ => jacobiTheta₂_term ((n + 1 : ℕ) : ℤ) ((τ : ℂ) / 2) (τ : ℂ) +
          jacobiTheta₂_term (-((n + 2 : ℕ) : ℤ)) ((τ : ℂ) / 2) (τ : ℂ))
        (jacobiTheta₂ ((τ : ℂ) / 2) (τ : ℂ) - 2) := by
    rw [hval]
    exact (hpos_sum.add hneg_tail_sum).hasSum
  have hr_lt : Real.exp (-Real.pi * τ.im) < 1 :=
    Real.exp_lt_one_iff.mpr <| mul_neg_of_neg_of_pos (neg_lt_zero.mpr Real.pi_pos) τ.2
  have hr_pos : 0 ≤ Real.exp (-Real.pi * τ.im) := (Real.exp_pos _).le
  have hgeom :
      HasSum (fun n : ℕ => (2 : ℝ) * Real.exp (-Real.pi * τ.im) ^ (n + 1))
        (2 * (Real.exp (-Real.pi * τ.im) / (1 - Real.exp (-Real.pi * τ.im)))) := by
    refine HasSum.mul_left 2 ?_
    simp_rw [pow_succ', div_eq_mul_inv, hasSum_mul_left_iff (Real.exp_ne_zero _)]
    exact hasSum_geometric_of_lt_one hr_pos hr_lt
  have hbound : ∀ n : ℕ,
      ‖jacobiTheta₂_term ((n + 1 : ℕ) : ℤ) ((τ : ℂ) / 2) (τ : ℂ) +
          jacobiTheta₂_term (-((n + 2 : ℕ) : ℤ)) ((τ : ℂ) / 2) (τ : ℂ)‖ ≤
        2 * Real.exp (-Real.pi * τ.im) ^ (n + 1) := by
    intro n
    refine (norm_add_le _ _).trans ?_
    rw [hnorm_term, hnorm_term]
    rw [Int.cast_neg]
    have hpos_le :
        Real.exp (-Real.pi * (((((n + 1 : ℕ) : ℤ) : ℝ) ^ 2 + (((n + 1 : ℕ) : ℤ) : ℝ)) * τ.im)) ≤
          Real.exp (-Real.pi * τ.im) ^ (n + 1) := by
      rw [← Real.exp_nat_mul]
      apply Real.exp_le_exp.mpr
      push_cast
      rw [← sub_nonneg, show ((n : ℝ) + 1) * (-Real.pi * τ.im) -
          (-Real.pi * ((((n : ℝ) + 1) ^ 2 + ((n : ℝ) + 1)) * τ.im)) =
            Real.pi * τ.im * ((((n : ℝ) + 1) ^ 2 + ((n : ℝ) + 1)) - ((n : ℝ) + 1)) by ring]
      exact mul_nonneg (mul_nonneg Real.pi_pos.le τ.2.le) (by nlinarith)
    have hneg_le :
        Real.exp (-Real.pi * ((((-((n + 2 : ℕ) : ℤ)) : ℝ) ^ 2 + ((-((n + 2 : ℕ) : ℤ)) : ℝ)) * τ.im)) ≤
          Real.exp (-Real.pi * τ.im) ^ (n + 1) := by
      rw [← Real.exp_nat_mul]
      apply Real.exp_le_exp.mpr
      push_cast
      rw [← sub_nonneg, show ((n : ℝ) + 1) * (-Real.pi * τ.im) -
          (-Real.pi * (((-((n : ℝ) + 2)) ^ 2 + (-((n : ℝ) + 2))) * τ.im)) =
            Real.pi * τ.im * (((-((n : ℝ) + 2)) ^ 2 + (-((n : ℝ) + 2))) - ((n : ℝ) + 1)) by ring]
      exact mul_nonneg (mul_nonneg Real.pi_pos.le τ.2.le) (by nlinarith)
    exact (add_le_add hpos_le hneg_le).trans_eq (two_mul _).symm
  have haux : Summable fun n : ℕ =>
      ‖jacobiTheta₂_term ((n + 1 : ℕ) : ℤ) ((τ : ℂ) / 2) (τ : ℂ) +
          jacobiTheta₂_term (-((n + 2 : ℕ) : ℤ)) ((τ : ℂ) / 2) (τ : ℂ)‖ :=
    .of_nonneg_of_le (fun _ => norm_nonneg _) hbound hgeom.summable
  rw [← hsum_tail.tsum_eq]
  exact (norm_tsum_le_tsum_norm haux).trans ((haux.tsum_mono hgeom.summable hbound).trans_eq hgeom.tsum_eq)

private theorem jacobiTheta₂_half_tendsto_atImInfty :
    Filter.Tendsto (fun τ : ℍ => jacobiTheta₂ ((τ : ℂ) / 2) (τ : ℂ))
      UpperHalfPlane.atImInfty (nhds 2) := by
  have hbigO : (fun τ : ℍ => jacobiTheta₂ ((τ : ℂ) / 2) (τ : ℂ) - 2) =O[UpperHalfPlane.atImInfty]
      fun τ : ℍ => Real.exp (-Real.pi * τ.im) := by
    rw [Asymptotics.isBigO_iff]
    refine ⟨2 / (1 - Real.exp (-Real.pi * 1)), ?_⟩
    change {τ : ℍ | ‖jacobiTheta₂ ((τ : ℂ) / 2) (τ : ℂ) - 2‖ ≤
      2 / (1 - Real.exp (-Real.pi * 1)) * ‖Real.exp (-Real.pi * τ.im)‖} ∈ UpperHalfPlane.atImInfty
    rw [UpperHalfPlane.atImInfty_mem]
    refine ⟨1, fun τ hτ => ?_⟩
    have hle := norm_jacobiTheta₂_half_sub_two_le τ
    simp only [Set.mem_ofPred_eq, Real.norm_eq_abs, Real.abs_exp]
    have hden : 1 - Real.exp (-Real.pi * 1) ≤ 1 - Real.exp (-Real.pi * τ.im) := by
      have hle_exp : Real.exp (-Real.pi * τ.im) ≤ Real.exp (-Real.pi * 1) := by
        apply Real.exp_le_exp.mpr
        nlinarith [Real.pi_pos]
      linarith
    have hpos_den : 0 < 1 - Real.exp (-Real.pi * 1) := by
      have : Real.exp (-Real.pi * 1) < 1 := Real.exp_lt_one_iff.mpr (by nlinarith [Real.pi_pos])
      linarith
    calc
      ‖jacobiTheta₂ ((τ : ℂ) / 2) (τ : ℂ) - 2‖
          ≤ 2 * (Real.exp (-Real.pi * τ.im) / (1 - Real.exp (-Real.pi * τ.im))) := hle
      _ ≤ 2 * (Real.exp (-Real.pi * τ.im) / (1 - Real.exp (-Real.pi * 1))) := by
          gcongr
      _ = 2 / (1 - Real.exp (-Real.pi * 1)) * Real.exp (-Real.pi * τ.im) := by ring
  have h0 : Filter.Tendsto (fun τ : ℍ => Real.exp (-Real.pi * τ.im))
      UpperHalfPlane.atImInfty (nhds 0) := by
    have hmul : Filter.Tendsto (fun τ : ℍ => -Real.pi * τ.im)
        UpperHalfPlane.atImInfty Filter.atBot :=
      (tendsto_const_nhds (x := -Real.pi)).neg_mul_atTop (by linarith [Real.pi_pos]) Filter.tendsto_comap
    exact Real.tendsto_exp_atBot.comp hmul
  have hsub := hbigO.trans_tendsto h0
  simpa using hsub.add_const 2

private theorem theta2_tendsto_atImInfty :
    Filter.Tendsto (fun τ : ℍ => theta2 (τ : ℂ)) UpperHalfPlane.atImInfty (nhds 0) := by
  have hexp0 :
      Filter.Tendsto (fun τ : ℍ => Complex.exp (Real.pi * Complex.I * (τ : ℂ) / 4))
        UpperHalfPlane.atImInfty (nhds 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    have hnorm : ∀ τ : ℍ,
        ‖Complex.exp (Real.pi * Complex.I * (τ : ℂ) / 4)‖ = Real.exp (-Real.pi / 4 * τ.im) := by
      intro τ
      rw [Complex.norm_exp]
      congr 1
      simp [Complex.mul_re]
      ring
    simp_rw [hnorm]
    have hmul : Filter.Tendsto (fun τ : ℍ => -Real.pi / 4 * τ.im)
        UpperHalfPlane.atImInfty Filter.atBot :=
      (tendsto_const_nhds (x := -Real.pi / 4)).neg_mul_atTop (by linarith [Real.pi_pos])
        Filter.tendsto_comap
    exact Real.tendsto_exp_atBot.comp hmul
  simpa [theta2, zero_mul] using hexp0.mul jacobiTheta₂_half_tendsto_atImInfty

theorem thetaE8_tendsto_atImInfty :
    Filter.Tendsto (fun τ : ℍ => thetaE8 (τ : ℂ)) UpperHalfPlane.atImInfty (nhds 1) := by
  have hsum :
      Filter.Tendsto (fun τ : ℍ => (theta3 (τ : ℂ) ^ 8 + theta4 (τ : ℂ) ^ 8 + theta2 (τ : ℂ) ^ 8) / 2)
        UpperHalfPlane.atImInfty (nhds ((1 ^ 8 + 1 ^ 8 + 0 ^ 8) / 2)) :=
    (((theta3_tendsto_atImInfty.pow 8).add (theta4_tendsto_atImInfty.pow 8)).add
      (theta2_tendsto_atImInfty.pow 8)).div_const 2
  simpa [thetaE8] using hsum

private theorem slash_invariant_of_S_T {f : ℍ → ℂ} {k : ℤ}
    (hS : ∀ τ : ℍ, f (ModularGroup.S • τ) = ((τ : ℂ) ^ k) * f τ)
    (hT : ∀ τ : ℍ, f ((1 : ℝ) +ᵥ τ) = f τ) :
    ∀ γ : SL(2, ℤ), f ∣[k] γ = f := by
  refine SlashInvariantForm.slash_action_generators_SL2Z ?_ ?_
  · ext τ
    rw [SlashInvariantForm.slash_S_apply]
    have hSτ :
        (UpperHalfPlane.mk (-(τ : ℂ))⁻¹ τ.im_inv_neg_coe_pos) = ModularGroup.S • τ := by
      ext
      rw [UpperHalfPlane.modular_S_smul]
    rw [hSτ, hS τ]
    have hτ0 : (τ : ℂ) ≠ 0 := UpperHalfPlane.ne_zero τ
    rw [mul_comm ((τ : ℂ) ^ k) (f τ), mul_assoc, ← zpow_add₀ hτ0, add_neg_cancel, zpow_zero,
      mul_one]
  · ext τ
    rw [ModularForm.SL_slash_apply, UpperHalfPlane.modular_T_smul]
    have hden : UpperHalfPlane.denom (ModularGroup.T : GL (Fin 2) ℝ) τ = 1 := by
      simp [UpperHalfPlane.denom, ModularGroup.coe_T]
    simp [hden, hT τ]

/-- `Θ_{E₈}` as a level-1 weight-4 modular form `ModularForm 𝒮ℒ 4`. -/
def thetaE8Form : ModularForm 𝒮ℒ 4 where
  toFun τ := thetaE8 (τ : ℂ)
  slash_action_eq' g hg := by
    obtain ⟨γ, rfl⟩ := MonoidHom.mem_range.mp hg
    exact slash_invariant_of_S_T (k := 4)
      (fun τ => by simpa using thetaE8_S_transform τ)
      (fun τ => by simpa [UpperHalfPlane.coe_vadd, add_comm] using thetaE8_T_invariance (τ : ℂ)) γ
  holo' := mdifferentiable_thetaE8
  bdd_at_cusps' {c} hc := by
    rw [Subgroup.IsArithmetic.isCusp_iff_isCusp_SL2Z] at hc
    rw [OnePoint.isBoundedAt_iff_forall_SL2Z hc]
    intro γ _
    have hslash : (fun τ : ℍ => thetaE8 (τ : ℂ)) ∣[(4 : ℤ)] γ = fun τ : ℍ => thetaE8 (τ : ℂ) :=
      slash_invariant_of_S_T (k := 4)
        (fun τ => by simpa using thetaE8_S_transform τ)
        (fun τ => by simpa [UpperHalfPlane.coe_vadd, add_comm] using thetaE8_T_invariance (τ : ℂ)) γ
    rw [hslash]
    exact thetaE8_tendsto_atImInfty.isBigO_one ℝ

@[simp]
theorem thetaE8Form_apply (τ : ℍ) : thetaE8Form τ = thetaE8 (τ : ℂ) :=
  rfl

private theorem qExpansion_coeff_zero_eq_limit {f : ModularForm 𝒮ℒ k} {L : ℂ}
    (hlim : Filter.Tendsto f UpperHalfPlane.atImInfty (nhds L)) :
    (qExpansion 1 f).coeff 0 = L := by
  have h0 : Filter.Tendsto f UpperHalfPlane.atImInfty (nhds (cuspFunction 1 f 0)) := by
    have hanal := ModularFormClass.analyticAt_cuspFunction_zero f one_pos one_mem_strictPeriods_SL
    have hc := hanal.continuousAt.tendsto.comp (UpperHalfPlane.qParam_tendsto_atImInfty one_pos)
    refine hc.congr fun τ => ?_
    exact SlashInvariantFormClass.eq_cuspFunction f τ one_mem_strictPeriods_SL one_ne_zero
  have hEq : cuspFunction 1 f 0 = L := tendsto_nhds_unique h0 hlim
  rw [UpperHalfPlane.qExpansion_coeff, Nat.factorial_zero, Nat.cast_one, inv_one, one_mul,
    iteratedDeriv_zero]
  exact hEq

/-- **Identity `Θ_{E₈} = E₄` (`ModularForm 𝒮ℒ 4`):** since the weight-4 Sturm bound is `4 / 12 = 0`,
matching the constant term `1` at `i∞` forces `thetaE8Form = E₄` everywhere on `ℍ`. -/
theorem thetaE8Form_eq_E₄ : thetaE8Form = E₄ := by
  let diff : ModularForm 𝒮ℒ 4 := thetaE8Form - E₄
  have hlim : Filter.Tendsto diff UpperHalfPlane.atImInfty (nhds 0) := by
    have hE := EisensteinSeries.tendsto_E_atImInfty (k := 4) (by norm_num)
    have hdiff : Filter.Tendsto (fun τ : ℍ => thetaE8 (τ : ℂ) - E₄ τ)
        UpperHalfPlane.atImInfty (nhds (1 - 1)) :=
      thetaE8_tendsto_atImInfty.sub hE
    rw [sub_self] at hdiff
    exact hdiff.congr fun τ => rfl
  have h0 : (qExpansion 1 diff).coeff 0 = 0 := qExpansion_coeff_zero_eq_limit hlim
  have hord : (↑(4 / 12 : ℕ) : ℕ∞) < (qExpansion 1 diff).order := by
    refine (Nat.cast_lt.mpr (by decide : 4 / 12 < 1)).trans_le
      (PowerSeries.nat_le_order _ 1 fun n hn => ?_)
    have hn0 : n = 0 := by omega
    subst hn0
    exact h0
  exact sub_eq_zero.mp (ModularForm.sturm_bound_levelOne_nat (k := 4) (f := diff) hord)

theorem thetaE8_eq_E₄ (τ : ℍ) : thetaE8 (τ : ℂ) = E₄ τ :=
  congrArg (fun f : ModularForm 𝒮ℒ 4 => f τ) thetaE8Form_eq_E₄

private theorem thetaDelta_div_qParam_tendsto_atImInfty :
    Filter.Tendsto (fun τ : ℍ => thetaDelta (τ : ℂ) / Function.Periodic.qParam 1 (τ : ℂ))
      UpperHalfPlane.atImInfty (nhds 1) := by
  have hexp_pow : ∀ τ : ℍ,
      (Complex.exp (Real.pi * Complex.I * (τ : ℂ) / 4)) ^ 8 = Function.Periodic.qParam 1 (τ : ℂ) := by
    intro τ
    rw [Function.Periodic.qParam, ← Complex.exp_nat_mul]
    congr 1
    push_cast
    ring
  have hrew : ∀ τ : ℍ,
      thetaDelta (τ : ℂ) / Function.Periodic.qParam 1 (τ : ℂ) =
        (jacobiTheta₂ ((τ : ℂ) / 2) (τ : ℂ)) ^ 8 * theta3 (τ : ℂ) ^ 8 * theta4 (τ : ℂ) ^ 8 / 256 := by
    intro τ
    have hq_ne : Function.Periodic.qParam 1 (τ : ℂ) ≠ 0 := by
      rw [Function.Periodic.qParam]
      exact Complex.exp_ne_zero _
    unfold thetaDelta theta2
    rw [mul_pow, mul_pow, mul_pow, hexp_pow τ]
    field_simp [hq_ne]
  simp_rw [hrew]
  have hlim :
      Filter.Tendsto (fun τ : ℍ =>
          (jacobiTheta₂ ((τ : ℂ) / 2) (τ : ℂ)) ^ 8 * theta3 (τ : ℂ) ^ 8 * theta4 (τ : ℂ) ^ 8 / 256)
        UpperHalfPlane.atImInfty (nhds ((2 ^ 8 * 1 ^ 8 * 1 ^ 8) / 256)) :=
    ((((jacobiTheta₂_half_tendsto_atImInfty.pow 8).mul (theta3_tendsto_atImInfty.pow 8)).mul
      (theta4_tendsto_atImInfty.pow 8)).div_const 256)
  rw [show ((2 ^ 8 * 1 ^ 8 * 1 ^ 8 : ℂ) / 256) = 1 by norm_num] at hlim
  exact hlim

theorem thetaDelta_tendsto_atImInfty :
    Filter.Tendsto (fun τ : ℍ => thetaDelta (τ : ℂ)) UpperHalfPlane.atImInfty (nhds 0) := by
  have hmul :
      Filter.Tendsto (fun τ : ℍ =>
          (thetaDelta (τ : ℂ) / Function.Periodic.qParam 1 (τ : ℂ)) * Function.Periodic.qParam 1 (τ : ℂ))
        UpperHalfPlane.atImInfty (nhds (1 * 0)) :=
    thetaDelta_div_qParam_tendsto_atImInfty.mul (UpperHalfPlane.qParam_tendsto_atImInfty one_pos)
  refine hmul.congr' ?_ |>.trans (by norm_num)
  refine Filter.Eventually.of_forall fun τ => ?_
  have hq_ne : Function.Periodic.qParam 1 (τ : ℂ) ≠ 0 := by
    rw [Function.Periodic.qParam]; exact Complex.exp_ne_zero _
  exact div_mul_cancel₀ _ hq_ne

/-- `thetaDelta` bundled as a level-1 weight-12 modular form `ModularForm 𝒮ℒ 12`. -/
def thetaDeltaForm : ModularForm 𝒮ℒ 12 where
  toFun τ := thetaDelta (τ : ℂ)
  slash_action_eq' g hg := by
    obtain ⟨γ, rfl⟩ := MonoidHom.mem_range.mp hg
    exact slash_invariant_of_S_T (k := 12)
      (fun τ => by simpa using thetaDelta_S_transform τ)
      (fun τ => by simpa [UpperHalfPlane.coe_vadd, add_comm] using thetaDelta_T_invariance (τ : ℂ)) γ
  holo' := mdifferentiable_thetaDelta
  bdd_at_cusps' {c} hc := by
    rw [Subgroup.IsArithmetic.isCusp_iff_isCusp_SL2Z] at hc
    rw [OnePoint.isBoundedAt_iff_forall_SL2Z hc]
    intro γ _
    have hslash : (fun τ : ℍ => thetaDelta (τ : ℂ)) ∣[(12 : ℤ)] γ = fun τ : ℍ => thetaDelta (τ : ℂ) :=
      slash_invariant_of_S_T (k := 12)
        (fun τ => by simpa using thetaDelta_S_transform τ)
        (fun τ => by simpa [UpperHalfPlane.coe_vadd, add_comm] using thetaDelta_T_invariance (τ : ℂ)) γ
    rw [hslash]
    exact thetaDelta_tendsto_atImInfty.isBigO_one ℝ

@[simp]
theorem thetaDeltaForm_apply (τ : ℍ) : thetaDeltaForm τ = thetaDelta (τ : ℂ) :=
  rfl

/-- **Exact Identity `(θ₂ θ₃ θ₄)⁸ / 256 = Δ` (`ModularForm 𝒮ℒ 12`):**
`thetaDeltaForm` is a weight-12 cusp form with unit `q¹`-slope at `i∞`, hence equals `Δ`. -/
theorem thetaDeltaForm_eq_discriminant : thetaDeltaForm = ΔMod := by
  have h0 : (qExpansion 1 thetaDeltaForm).coeff 0 = 0 :=
    qExpansion_coeff_zero_eq_limit thetaDelta_tendsto_atImInfty
  have hcusp : IsCuspForm thetaDeltaForm :=
    (ModularForm.isCuspForm_iff_coeffZero_eq_zero thetaDeltaForm).mpr h0
  obtain ⟨g, hg⟩ := hcusp
  obtain ⟨c, hc⟩ := CuspForm.exists_smul_discriminant_of_weight_eq_twelve g
  have hcΔ : (c • ΔMod : ℍ → ℂ) = thetaDeltaForm := by
    have h1 := congrArg DFunLike.coe hc
    have h2 := congrArg DFunLike.coe hg
    exact h1.trans h2
  have hΔ_slope :
      Filter.Tendsto (fun τ : ℍ => ΔMod τ / Function.Periodic.qParam 1 (τ : ℂ))
        UpperHalfPlane.atImInfty (nhds 1) := by
    have hanal := ModularFormClass.analyticAt_cuspFunction_zero ΔMod one_pos one_mem_strictPeriods_SL
    have hdiff : DifferentiableAt ℂ (cuspFunction 1 ΔMod) 0 := hanal.differentiableAt
    have hderiv : deriv (cuspFunction 1 ΔMod) 0 = 1 := by
      have hq1 := ΔMod_qExpansion_coeff_one
      rw [UpperHalfPlane.qExpansion_coeff, Nat.factorial_one, Nat.cast_one, inv_one, one_mul,
        iteratedDeriv_one] at hq1
      exact hq1
    have hhas : HasDerivAt (cuspFunction 1 ΔMod) 1 0 := hderiv ▸ hdiff.hasDerivAt
    have hslope := hasDerivAt_iff_tendsto_slope_zero.mp hhas
    have hc0 : cuspFunction 1 ΔMod 0 = 0 := by
      have hq0 := ΔMod_qExpansion_coeff_zero
      rw [UpperHalfPlane.qExpansion_coeff, Nat.factorial_zero, Nat.cast_one, inv_one, one_mul,
        iteratedDeriv_zero] at hq0
      exact hq0
    have hq_nhds :
        Filter.Tendsto (fun τ : ℍ => Function.Periodic.qParam 1 (τ : ℂ))
          UpperHalfPlane.atImInfty (nhdsWithin 0 ({0}ᶜ)) := by
      rw [tendsto_nhdsWithin_iff]
      refine ⟨UpperHalfPlane.qParam_tendsto_atImInfty one_pos, Filter.Eventually.of_forall fun τ => ?_⟩
      simp [Function.Periodic.qParam, Complex.exp_ne_zero]
    have hcomp := hslope.comp hq_nhds
    refine hcomp.congr fun τ => ?_
    change (Function.Periodic.qParam 1 (τ : ℂ))⁻¹ •
        (cuspFunction 1 (⇑ΔMod) (0 + Function.Periodic.qParam 1 (τ : ℂ)) -
          cuspFunction 1 (⇑ΔMod) 0) = ΔMod τ / Function.Periodic.qParam 1 (τ : ℂ)
    rw [zero_add, hc0, sub_zero, smul_eq_mul,
      SlashInvariantFormClass.eq_cuspFunction ΔMod τ one_mem_strictPeriods_SL one_ne_zero]
    ring
  have hlim_c :
      Filter.Tendsto (fun τ : ℍ => thetaDelta (τ : ℂ) / Function.Periodic.qParam 1 (τ : ℂ))
        UpperHalfPlane.atImInfty (nhds c) := by
    have hmul : Filter.Tendsto (fun τ : ℍ => c * (ΔMod τ / Function.Periodic.qParam 1 (τ : ℂ)))
        UpperHalfPlane.atImInfty (nhds (c * 1)) :=
      hΔ_slope.const_mul c
    rw [mul_one] at hmul
    refine hmul.congr fun τ => ?_
    have := congrFun hcΔ τ
    simp only [Pi.smul_apply, smul_eq_mul] at this
    change c * (ΔMod τ / Function.Periodic.qParam 1 (τ : ℂ)) =
      thetaDeltaForm τ / Function.Periodic.qParam 1 (τ : ℂ)
    rw [← this]
    ring
  have hc_eq : c = 1 := tendsto_nhds_unique hlim_c thetaDelta_div_qParam_tendsto_atImInfty
  ext τ
  have hfn := congrFun hcΔ τ
  rw [hc_eq, one_smul] at hfn
  exact hfn.symm

theorem thetaDelta_eq_discriminant (τ : ℍ) : thetaDelta (τ : ℂ) = ΔMod τ :=
  congrArg (fun f : ModularForm 𝒮ℒ 12 => f τ) thetaDeltaForm_eq_discriminant

end JacobiThetaModularForms

section ConstructionBGolayLeechTheta

/-- Homogeneous Golay code weight-enumerator polynomial over all 4,096 extended binary Golay
codewords, reusing `encodedWeightCount` from
`InfoGeometry.Combinatorics.ExtendedBinaryGolayWeightEnumerator`. -/
def golayWeightTheta (x y : ℂ) : ℂ :=
  ∑ w ∈ Finset.range 25, (encodedWeightCount w : ℂ) * x ^ (24 - w) * y ^ w

private theorem encodedWeightCount_eq_zero_of_ne (w : ℕ)
    (hne0 : w ≠ 0) (hne8 : w ≠ 8) (hne12 : w ≠ 12) (hne16 : w ≠ 16) (hne24 : w ≠ 24) :
    encodedWeightCount w = 0 := by
  unfold encodedWeightCount
  rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro m _
  rw [← hammingWeight_eq_computableWeight]
  rcases encoded_weight_data.2.2.2.2.2 m with h | h | h | h | h
  · rw [h]; exact hne0.symm
  · rw [h]; exact hne8.symm
  · rw [h]; exact hne12.symm
  · rw [h]; exact hne16.symm
  · rw [h]; exact hne24.symm

/-- Closed polynomial form `x²⁴ + 759 x¹⁶ y⁸ + 2576 x¹² y¹² + 759 x⁸ y¹⁶ + y²⁴` derived from
`encoded_weight_data`. -/
theorem golayWeightTheta_eq (x y : ℂ) :
    golayWeightTheta x y =
      x ^ 24 + 759 * x ^ 16 * y ^ 8 + 2576 * x ^ 12 * y ^ 12 + 759 * x ^ 8 * y ^ 16 + y ^ 24 := by
  unfold golayWeightTheta
  have hzero : ∀ w ∈ Finset.range 25, w ∉ ({0, 8, 12, 16, 24} : Finset ℕ) →
      (encodedWeightCount w : ℂ) * x ^ (24 - w) * y ^ w = 0 := by
    intro w hw hnot
    simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_singleton, not_or] at hw hnot
    rw [encodedWeightCount_eq_zero_of_ne w hnot.1 hnot.2.1 hnot.2.2.1 hnot.2.2.2.1 hnot.2.2.2.2]
    simp
  rw [← Finset.sum_subset (show ({0, 8, 12, 16, 24} : Finset ℕ) ⊆ Finset.range 25 by decide) hzero]
  simp only [Finset.sum_insert (by decide : 0 ∉ ({8, 12, 16, 24} : Finset ℕ)),
    Finset.sum_insert (by decide : 8 ∉ ({12, 16, 24} : Finset ℕ)),
    Finset.sum_insert (by decide : 12 ∉ ({16, 24} : Finset ℕ)),
    Finset.sum_insert (by decide : 16 ∉ ({24} : Finset ℕ)),
    Finset.sum_singleton, encoded_weight_data.1, encoded_weight_data.2.1,
    encoded_weight_data.2.2.1, encoded_weight_data.2.2.2.1, encoded_weight_data.2.2.2.2.1]
  norm_num
  ring

/-- Exact equivalence with the sum over all 4,096 messages `m : Message` of the Golay encoder. -/
theorem golayWeightTheta_eq_sum_codewords (x y : ℂ) :
    golayWeightTheta x y =
      ∑ m : Message,
        x ^ (24 - hammingWeight (encode m)) * y ^ (hammingWeight (encode m)) := by
  unfold golayWeightTheta
  have hfiber :
      (∑ m : Message,
          x ^ (24 - hammingWeight (encode m)) * y ^ (hammingWeight (encode m))) =
        ∑ w ∈ Finset.range 25, ∑ m ∈ Finset.univ.filter (fun m : Message => hammingWeight (encode m) = w),
          x ^ (24 - hammingWeight (encode m)) * y ^ (hammingWeight (encode m)) := by
    rw [← Finset.sum_fiberwise_of_maps_to (t := Finset.range 25)
      (g := fun m : Message => hammingWeight (encode m))]
    intro m _
    rw [Finset.mem_range]
    rcases encoded_weight_data.2.2.2.2.2 m with h | h | h | h | h <;> omega
  rw [hfiber]
  refine Finset.sum_congr rfl fun w _ => ?_
  have hconst :
      (∑ m ∈ Finset.univ.filter (fun m : Message => hammingWeight (encode m) = w),
          x ^ (24 - hammingWeight (encode m)) * y ^ (hammingWeight (encode m))) =
        ∑ _m ∈ Finset.univ.filter (fun m : Message => hammingWeight (encode m) = w),
          x ^ (24 - w) * y ^ w := by
    refine Finset.sum_congr rfl fun m hm => ?_
    rw [Finset.mem_filter] at hm
    rw [hm.2]
  have hfilt :
      Finset.univ.filter (fun m : Message => hammingWeight (encode m) = w) =
        Finset.univ.filter (fun m : Message => computableWeight (encode m) = w) := by
    ext m
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, hammingWeight_eq_computableWeight]
  rw [hconst, hfilt, Finset.sum_const, nsmul_eq_mul, mul_assoc]
  rfl

/-- Even-sublattice Construction-B contribution to `Θ_{Λ₂₄}(τ)`:
`(W_{\mathcal G_{24}}(θ₃(2τ), θ₂(2τ)) + θ₄(2τ)²⁴) / 2`. -/
def thetaLeechEven (τ : ℂ) : ℂ :=
  (golayWeightTheta (theta3 (2 * τ)) (theta2 (2 * τ)) + theta4 (2 * τ) ^ 24) / 2

/-- Half-integer-shifted odd coset Construction-B contribution to `Θ_{Λ₂₄}(τ)`:
`θ₂(τ)¹² * (θ₃(τ)¹² - θ₄(τ)¹²) / 2`. -/
def thetaLeechOdd (τ : ℂ) : ℂ :=
  theta2 τ ^ 12 * (theta3 τ ^ 12 - theta4 τ ^ 12) / 2

/-- Full Construction-B Leech lattice theta series `Θ_{Λ₂₄}(τ)` assembled from the Golay
codeword enumerator and the Landen/Jacobi theta constants. -/
def thetaLeech (τ : ℂ) : ℂ :=
  thetaLeechEven τ + thetaLeechOdd τ

/-- **Construction-B to Modular Form Bridge Theorem:**
By the Landen doubling identities and Jacobi's quartic identity (`θ₄(2τ)⁴ = θ₃(2τ)⁴ - θ₂(2τ)⁴`),
`thetaLeech τ = thetaE8 τ ^ 3 - 720 * thetaDelta τ` identically for all `τ : ℍ`. -/
theorem thetaLeech_eq_thetaE8_cube_sub_720_thetaDelta (τ : ℍ) :
    thetaLeech (τ : ℂ) = thetaE8 (τ : ℂ) ^ 3 - 720 * thetaDelta (τ : ℂ) := by
  let τS := toSiegel1 τ
  have hτ2 : (twoMulSiegel τS).val 0 0 = 2 * (τ : ℂ) := by
    simp [τS, twoMulSiegel_val, toSiegel1_val]
  have h1 := theta3_sq_eq_theta3_two_sq_add_theta2_two_sq τS
  have h2 := theta4_sq_eq_theta3_two_sq_sub_theta2_two_sq τS
  have h3 := theta3_mul_theta4_eq_theta4_two_sq τS
  have h4 := theta2_sq_eq_two_mul_theta2_two_mul_theta3_two τS
  have hj := jacobi_quartic_identity (twoMulSiegel τS)
  simp only [τS, toSiegel1_val, hτ2] at h1 h2 h3 h4 hj
  set u := theta3 (2 * (τ : ℂ))
  set v := theta2 (2 * (τ : ℂ))
  set w := theta4 (2 * (τ : ℂ))
  have hw4 : w ^ 4 = u ^ 4 - v ^ 4 := by linear_combination -hj
  have hw24 : w ^ 24 = (u ^ 4 - v ^ 4) ^ 6 := by
    calc
      w ^ 24 = (w ^ 4) ^ 6 := by ring
      _ = (u ^ 4 - v ^ 4) ^ 6 := by rw [hw4]
  have he8 : thetaE8 (τ : ℂ) = u ^ 8 + 14 * u ^ 4 * v ^ 4 + v ^ 8 := by
    unfold thetaE8
    rw [show theta3 (τ : ℂ) ^ 8 = (theta3 (τ : ℂ) ^ 2) ^ 4 by ring,
      show theta4 (τ : ℂ) ^ 8 = (theta4 (τ : ℂ) ^ 2) ^ 4 by ring,
      show theta2 (τ : ℂ) ^ 8 = (theta2 (τ : ℂ) ^ 2) ^ 4 by ring, h1, h2, h4]
    ring
  have hdel : thetaDelta (τ : ℂ) = (u ^ 4 - v ^ 4) ^ 4 * u ^ 4 * v ^ 4 / 16 := by
    unfold thetaDelta
    rw [show (theta2 (τ : ℂ) * theta3 (τ : ℂ) * theta4 (τ : ℂ)) ^ 8 =
        (theta2 (τ : ℂ) ^ 2) ^ 4 * (theta3 (τ : ℂ) ^ 2 * theta4 (τ : ℂ) ^ 2) ^ 4 by ring,
      h1, h2, h4]
    ring
  have hodd : thetaLeechOdd (τ : ℂ) =
      (2 * u * v) ^ 6 * ((u ^ 2 + v ^ 2) ^ 6 - (u ^ 2 - v ^ 2) ^ 6) / 2 := by
    unfold thetaLeechOdd
    rw [show theta2 (τ : ℂ) ^ 12 = (theta2 (τ : ℂ) ^ 2) ^ 6 by ring,
      show theta3 (τ : ℂ) ^ 12 = (theta3 (τ : ℂ) ^ 2) ^ 6 by ring,
      show theta4 (τ : ℂ) ^ 12 = (theta4 (τ : ℂ) ^ 2) ^ 6 by ring, h1, h2, h4]
    ring
  unfold thetaLeech thetaLeechEven
  rw [golayWeightTheta_eq u v, hw24, hodd, he8, hdel]
  ring

/-- `Θ_{Λ₂₄}` bundled as a genuine level-1 weight-12 modular form `ModularForm 𝒮ℒ 12`. -/
def thetaLeechForm : ModularForm 𝒮ℒ 12 :=
  ModularForm.mcast (by decide) (thetaE8Form.pow 3) - (720 : ℂ) • thetaDeltaForm

@[simp]
theorem thetaLeechForm_apply (τ : ℍ) : thetaLeechForm τ = thetaLeech (τ : ℂ) := by
  simp only [thetaLeechForm, FunLike.coe_sub, Pi.sub_apply, ModularForm.coe_mcast,
    ModularForm.coe_pow, Pi.pow_apply, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul,
    thetaE8Form_apply, thetaDeltaForm_apply]
  exact (thetaLeech_eq_thetaE8_cube_sub_720_thetaDelta τ).symm

/-- **Unification Theorem (`Θ_{Λ₂₄} = E₁₂ - (65520 / 691) Δ = E₄³ - 720 Δ = E₆² + 1008 Δ`):**
the Construction-B Golay theta series of `Λ₂₄` equals `leechModularForm` as a `ModularForm 𝒮ℒ 12`. -/
theorem thetaLeechForm_eq_leechModularForm : thetaLeechForm = leechModularForm := by
  rw [leechModularForm_eq_E₄_cube_sub_720_discriminant]
  ext τ
  simp only [thetaLeechForm, FunLike.coe_sub, Pi.sub_apply, ModularForm.coe_mcast,
    ModularForm.coe_pow, Pi.pow_apply, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul,
    thetaE8Form_apply, thetaDeltaForm_apply, E₄Cube_apply]
  rw [thetaE8_eq_E₄ τ, thetaDelta_eq_discriminant τ]

theorem thetaLeech_eq_E12_sub (τ : ℍ) :
    thetaLeech (τ : ℂ) = E₁₂ τ - (65520 / 691 : ℂ) * ΔMod τ := by
  have h := congrArg (fun f : ModularForm 𝒮ℒ 12 => f τ) thetaLeechForm_eq_leechModularForm
  simpa [thetaLeechForm_apply, leechModularForm] using h

end ConstructionBGolayLeechTheta

end InfoGeometry.Canonical.LeechModularThetaForm

