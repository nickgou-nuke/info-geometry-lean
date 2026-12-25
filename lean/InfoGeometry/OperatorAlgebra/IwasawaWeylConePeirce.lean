/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import InfoGeometry.OperatorAlgebra.RecursivePeirceTowerFiveGrading
import Mathlib.Algebra.Algebra.Basic
import Mathlib.Algebra.Star.Basic
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Abel
import Mathlib.Tactic.NoncommRing
import Mathlib.Tactic.NormNum

/-!
# Global Iwasawa `KAN` Factorization, Unipotent 5-Graded Radical & Weyl Gauge on `𝒫₊`

Purely noncommutative, representation-free formalization over arbitrary real algebras
`[Ring A] [Algebra ℝ A]` and `*`-algebras:

1. **Exact Finite-Polynomial Unipotent Iwasawa Radical `N = exp(n₊)` (`n₊³ = 0`)**:
   On any 3-part Peirce partition `T`, `n₊ = g_{+1} ⊕ g_{+2}` satisfies `n₊³ = 0`,
   so the unipotent Iwasawa exponential `expNPlus X = 1 + n₊ X + (1/2) • (n₊ X)²`
   terminates identically at degree 2 with:
   - Global horizon-free inverse `expNPlus X * expNPlus (-X) = 1` (zero Bruhat poles),
   - Exact 2-step Heisenberg Baker–Campbell–Hausdorff multiplication law.
2. **Global Iwasawa Cone Factorization `ρ̃ = (kan)^*(kan) = n^* (a^* a) n`**:
   Left multiplication by the maximal compact factor `k` (`k^* k = 1`) drops out identically
   on the unnormalized positive cone `𝒫₊`, yielding a self-adjoint horizon-free `AN` cone.
3. **Exact Weyl Gauge Invariance of the Unnormalized Cone Metric**:
   Scaling `ρ̃ ↦ λ • ρ̃`, `v ↦ λ • v`, `ρ̃⁻¹ ↦ λ⁻¹ • ρ̃⁻¹` leaves `(ρ̃⁻¹ v₁)(ρ̃⁻¹ v₂)`
   and every additive trace `τ((ρ̃⁻¹ v₁)(ρ̃⁻¹ v₂))` strictly invariant.
-/

namespace InfoGeometry.OperatorAlgebra.IwasawaWeylConePeirce

open RecursivePeirceTowerFiveGrading
open RecursivePeirceTowerFiveGrading.ThreePeircePartition

/-! ## Part 1: Finite-Polynomial Unipotent Iwasawa Radical `N = exp(n₊)` -/

section UnipotentIwasawa

variable {A : Type*} [Ring A] [Algebra ℝ A] (T : ThreePeircePartition A)

theorem nPlus_add (X Y : A) : T.nPlus (X + Y) = T.nPlus X + T.nPlus Y := by
  dsimp only [nPlus, gradePos1, gradePos2]
  noncomm_ring

theorem nPlus_neg (X : A) : T.nPlus (-X) = -T.nPlus X := by
  dsimp only [nPlus, gradePos1, gradePos2]
  noncomm_ring

theorem nPlus_sub (X Y : A) : T.nPlus (X - Y) = T.nPlus X - T.nPlus Y := by
  dsimp only [nPlus, gradePos1, gradePos2]
  noncomm_ring

theorem nPlus_smul (c : ℝ) (X : A) : T.nPlus (c • X) = c • T.nPlus X := by
  dsimp only [nPlus, gradePos1, gradePos2]
  simp only [smul_mul_assoc, mul_smul_comm, smul_add]

theorem nPlus_mul_in_nPlus (X Y : A) :
    T.nPlus (T.nPlus X * T.nPlus Y) = T.nPlus X * T.nPlus Y := by
  have h1 : T.gradePos1 X * T.gradePos1 Y = T.P₃ * (X * T.P₂ * Y) * T.P₁ :=
    T.gradePos1_mul_eq X Y
  have hmul : T.nPlus X * T.nPlus Y = T.P₃ * (X * T.P₂ * Y) * T.P₁ := by
    dsimp only [nPlus]
    calc
      (T.gradePos1 X + T.gradePos2 X) * (T.gradePos1 Y + T.gradePos2 Y)
          = T.gradePos1 X * T.gradePos1 Y + T.gradePos1 X * T.gradePos2 Y +
              T.gradePos2 X * T.gradePos1 Y + T.gradePos2 X * T.gradePos2 Y := by noncomm_ring
      _ = T.P₃ * (X * T.P₂ * Y) * T.P₁ := by
            rw [h1, T.gradePos1_mul_gradePos2, T.gradePos2_mul_gradePos1, T.gradePos2_mul_gradePos2]
            simp
  rw [hmul]
  dsimp only [nPlus, gradePos1, gradePos2]
  have hp1 : T.P₂ * (T.P₃ * (X * T.P₂ * Y) * T.P₁) * T.P₁ = 0 := by
    calc
      T.P₂ * (T.P₃ * (X * T.P₂ * Y) * T.P₁) * T.P₁
          = (T.P₂ * T.P₃) * (X * T.P₂ * Y) * (T.P₁ * T.P₁) := by noncomm_ring
      _ = 0 := by rw [T.orth₂₃, zero_mul, zero_mul]
  have hp2 : T.P₃ * (T.P₃ * (X * T.P₂ * Y) * T.P₁) * T.P₂ = 0 := by
    calc
      T.P₃ * (T.P₃ * (X * T.P₂ * Y) * T.P₁) * T.P₂
          = (T.P₃ * T.P₃) * (X * T.P₂ * Y) * (T.P₁ * T.P₂) := by noncomm_ring
      _ = 0 := by rw [T.orth₁₂, mul_zero]
  have hp3 : T.P₃ * (T.P₃ * (X * T.P₂ * Y) * T.P₁) * T.P₁ = T.P₃ * (X * T.P₂ * Y) * T.P₁ := by
    calc
      T.P₃ * (T.P₃ * (X * T.P₂ * Y) * T.P₁) * T.P₁
          = (T.P₃ * T.P₃) * (X * T.P₂ * Y) * (T.P₁ * T.P₁) := by noncomm_ring
      _ = T.P₃ * (X * T.P₂ * Y) * T.P₁ := by rw [T.idem₃, T.idem₁]
  rw [hp1, hp2, hp3, zero_add, zero_add]

/-- Exact quadratic truncation of the Iwasawa unipotent exponential `N = exp(n₊ X)`
(since `(n₊ X)³ = 0`). -/
noncomputable def expNPlus (X : A) : A :=
  1 + T.nPlus X + (1 / 2 : ℝ) • (T.nPlus X * T.nPlus X)

theorem expNPlus_mul_expNPlus_neg (X : A) :
    expNPlus T X * expNPlus T (-X) = 1 := by
  let x := T.nPlus X
  have hx3 : x * x * x = 0 := T.nPlus_cube_eq_zero X X X
  dsimp only [expNPlus]
  rw [nPlus_neg T]
  change (1 + x + (1 / 2 : ℝ) • (x * x)) * (1 + (-x) + (1 / 2 : ℝ) • ((-x) * (-x))) = 1
  simp only [neg_mul_neg, Algebra.smul_def]
  have hr : algebraMap ℝ A (1 / 2 : ℝ) + algebraMap ℝ A (1 / 2 : ℝ) = 1 := by
    have hhalf : (1 / 2 : ℝ) + (1 / 2 : ℝ) = 1 := by norm_num
    rw [← map_add, hhalf, map_one]
  have hcx : x * algebraMap ℝ A (1 / 2) = algebraMap ℝ A (1 / 2) * x :=
    (Algebra.commutes (1 / 2 : ℝ) x).symm
  have hcxx : (x * x) * algebraMap ℝ A (1 / 2) = algebraMap ℝ A (1 / 2) * (x * x) :=
    (Algebra.commutes (1 / 2 : ℝ) (x * x)).symm
  calc
    (1 + x + algebraMap ℝ A (1 / 2) * (x * x)) * (1 + -x + algebraMap ℝ A (1 / 2) * (x * x))
        = 1 + (algebraMap ℝ A (1 / 2) + algebraMap ℝ A (1 / 2) - 1) * (x * x) +
            ((x * algebraMap ℝ A (1 / 2)) * (x * x) - algebraMap ℝ A (1 / 2) * (x * x * x)) +
            algebraMap ℝ A (1 / 2) * ((x * x) * algebraMap ℝ A (1 / 2)) * (x * x) := by
          noncomm_ring
    _ = 1 + 0 * (x * x) + ((algebraMap ℝ A (1 / 2) * x) * (x * x) -
            algebraMap ℝ A (1 / 2) * (x * x * x)) +
          algebraMap ℝ A (1 / 2) * (algebraMap ℝ A (1 / 2) * (x * x)) * (x * x) := by
          rw [hr, sub_self, hcx, hcxx]
    _ = 1 + 0 * (x * x) + (algebraMap ℝ A (1 / 2) * (x * (x * x)) -
            algebraMap ℝ A (1 / 2) * (x * x * x)) +
          (algebraMap ℝ A (1 / 2) * algebraMap ℝ A (1 / 2)) * (x * x * x * x) := by
          noncomm_ring
    _ = 1 := by
          rw [← mul_assoc x x x, hx3]
          simp only [zero_mul, mul_zero, sub_self, add_zero]

theorem expNPlus_neg_mul_expNPlus (X : A) :
    expNPlus T (-X) * expNPlus T X = 1 := by
  have h := expNPlus_mul_expNPlus_neg T (-X)
  rwa [neg_neg] at h

/-- **Exact 2-Step Heisenberg–BCH Group Law for the Iwasawa `N`-Factor**:
`exp(n₊ X) * exp(n₊ Y) = exp(n₊ (X + Y + (1/2) • [n₊ X, n₊ Y]))`. -/
theorem expNPlus_bch (X Y : A) :
    expNPlus T X * expNPlus T Y =
      expNPlus T (X + Y + (1 / 2 : ℝ) • (T.nPlus X * T.nPlus Y - T.nPlus Y * T.nPlus X)) := by
  let x := T.nPlus X
  let y := T.nPlus Y
  let c := x * y - y * x
  have hc_in : T.nPlus c = c := by
    dsimp only [c, x, y]
    rw [nPlus_sub T, nPlus_mul_in_nPlus T, nPlus_mul_in_nPlus T]
  have hx2y : x * x * y = 0 := T.nPlus_cube_eq_zero X X Y
  have hxy2 : x * y * y = 0 := T.nPlus_cube_eq_zero X Y Y
  have hy2x : y * y * x = 0 := T.nPlus_cube_eq_zero Y Y X
  have hyx2 : y * x * x = 0 := T.nPlus_cube_eq_zero Y X X
  have hxyx : x * y * x = 0 := T.nPlus_cube_eq_zero X Y X
  have hyxy : y * x * y = 0 := T.nPlus_cube_eq_zero Y X Y
  have hxc : x * c = 0 := by
    dsimp only [c]
    rw [mul_sub, ← mul_assoc, hx2y, ← mul_assoc, hxyx, sub_zero]
  have hcx : c * x = 0 := by
    dsimp only [c]
    rw [sub_mul, hxyx, hyx2, sub_zero]
  have hyc : y * c = 0 := by
    dsimp only [c]
    rw [mul_sub, ← mul_assoc, hyxy, ← mul_assoc, hy2x, sub_zero]
  have hcy : c * y = 0 := by
    dsimp only [c]
    rw [sub_mul, hxy2, hyxy, sub_zero]
  have hcc : c * c = 0 := by
    calc
      c * c = (x * y - y * x) * c := rfl
      _ = x * (y * c) - y * (x * c) := by noncomm_ring
      _ = 0 := by rw [hyc, hxc, mul_zero, mul_zero, sub_self]
  have hz :
      T.nPlus (X + Y + (1 / 2 : ℝ) • c) = x + y + (1 / 2 : ℝ) • c := by
    rw [nPlus_add T, nPlus_add T, nPlus_smul T, hc_in]
  have hz2 :
      (x + y + (1 / 2 : ℝ) • c) * (x + y + (1 / 2 : ℝ) • c) =
        x * x + x * y + y * x + y * y := by
    simp only [Algebra.smul_def]
    have hcom_xy : (x + y) * algebraMap ℝ A (1 / 2) = algebraMap ℝ A (1 / 2) * (x + y) :=
      (Algebra.commutes (1 / 2 : ℝ) (x + y)).symm
    have hcom_c : c * algebraMap ℝ A (1 / 2) = algebraMap ℝ A (1 / 2) * c :=
      (Algebra.commutes (1 / 2 : ℝ) c).symm
    calc
      (x + y + algebraMap ℝ A (1 / 2) * c) * (x + y + algebraMap ℝ A (1 / 2) * c)
          = (x + y) * (x + y) + ((x + y) * algebraMap ℝ A (1 / 2)) * c +
              algebraMap ℝ A (1 / 2) * (c * (x + y)) +
              algebraMap ℝ A (1 / 2) * (c * algebraMap ℝ A (1 / 2)) * c := by
            noncomm_ring
      _ = (x + y) * (x + y) + (algebraMap ℝ A (1 / 2) * (x + y)) * c +
            algebraMap ℝ A (1 / 2) * (c * (x + y)) +
            algebraMap ℝ A (1 / 2) * (algebraMap ℝ A (1 / 2) * c) * c := by
            rw [hcom_xy, hcom_c]
      _ = x * x + x * y + y * x + y * y +
            algebraMap ℝ A (1 / 2) * (x * c + y * c + c * x + c * y) +
            (algebraMap ℝ A (1 / 2) * algebraMap ℝ A (1 / 2)) * (c * c) := by
            noncomm_ring
      _ = x * x + x * y + y * x + y * y := by
            rw [hxc, hyc, hcx, hcy, hcc]
            simp only [add_zero, mul_zero]
  have hlhs :
      expNPlus T X * expNPlus T Y =
        1 + x + y + algebraMap ℝ A (1 / 2) * (x * x + x * y + y * x + y * y) +
          algebraMap ℝ A (1 / 2) * (x * y - y * x) := by
    dsimp only [expNPlus]
    change (1 + x + (1 / 2 : ℝ) • (x * x)) * (1 + y + (1 / 2 : ℝ) • (y * y)) = _
    simp only [Algebra.smul_def]
    have hcom_x : x * algebraMap ℝ A (1 / 2) = algebraMap ℝ A (1 / 2) * x :=
      (Algebra.commutes (1 / 2 : ℝ) x).symm
    have hcom_xx : (x * x) * algebraMap ℝ A (1 / 2) = algebraMap ℝ A (1 / 2) * (x * x) :=
      (Algebra.commutes (1 / 2 : ℝ) (x * x)).symm
    calc
      (1 + x + algebraMap ℝ A (1 / 2) * (x * x)) * (1 + y + algebraMap ℝ A (1 / 2) * (y * y))
          = 1 + x + y + algebraMap ℝ A (1 / 2) * (x * x) + x * y +
              (x * algebraMap ℝ A (1 / 2)) * (y * y) +
              algebraMap ℝ A (1 / 2) * ((x * x) * y) +
              algebraMap ℝ A (1 / 2) * ((x * x) * algebraMap ℝ A (1 / 2)) * (y * y) +
              algebraMap ℝ A (1 / 2) * (y * y) := by
            noncomm_ring
      _ = 1 + x + y + algebraMap ℝ A (1 / 2) * (x * x) + x * y +
            (algebraMap ℝ A (1 / 2) * x) * (y * y) +
            algebraMap ℝ A (1 / 2) * ((x * x) * y) +
            algebraMap ℝ A (1 / 2) * (algebraMap ℝ A (1 / 2) * (x * x)) * (y * y) +
            algebraMap ℝ A (1 / 2) * (y * y) := by
            rw [hcom_x, hcom_xx]
      _ = 1 + x + y + algebraMap ℝ A (1 / 2) * (x * x + y * y) + x * y +
            algebraMap ℝ A (1 / 2) * (x * (y * y) + x * x * y) +
            (algebraMap ℝ A (1 / 2) * algebraMap ℝ A (1 / 2)) * (x * x * (y * y)) := by
            noncomm_ring
      _ = 1 + x + y + algebraMap ℝ A (1 / 2) * (x * x + y * y) + x * y := by
            rw [← mul_assoc x y y, hxy2, hx2y, ← mul_assoc (x * x) y y, hx2y, zero_mul]
            simp only [add_zero, mul_zero]
      _ = 1 + x + y + algebraMap ℝ A (1 / 2) * (x * x + x * y + y * x + y * y) +
            algebraMap ℝ A (1 / 2) * (x * y - y * x) := by
            have hhalf :
                algebraMap ℝ A (1 / 2) * (x * y + y * x) +
                  algebraMap ℝ A (1 / 2) * (x * y - y * x) = x * y := by
              calc
                algebraMap ℝ A (1 / 2) * (x * y + y * x) +
                    algebraMap ℝ A (1 / 2) * (x * y - y * x)
                    = (algebraMap ℝ A (1 / 2) + algebraMap ℝ A (1 / 2)) * (x * y) := by
                      noncomm_ring
                _ = 1 * (x * y) := by
                      have hhalf1 : (1 / 2 : ℝ) + (1 / 2 : ℝ) = 1 := by norm_num
                      rw [← map_add, hhalf1, map_one]
                _ = x * y := one_mul _
            calc
              1 + x + y + algebraMap ℝ A (1 / 2) * (x * x + y * y) + x * y
                  = 1 + x + y + algebraMap ℝ A (1 / 2) * (x * x + y * y) +
                      (algebraMap ℝ A (1 / 2) * (x * y + y * x) +
                        algebraMap ℝ A (1 / 2) * (x * y - y * x)) := by rw [hhalf]
              _ = 1 + x + y + algebraMap ℝ A (1 / 2) * (x * x + x * y + y * x + y * y) +
                    algebraMap ℝ A (1 / 2) * (x * y - y * x) := by noncomm_ring
  rw [hlhs]
  dsimp only [expNPlus]
  rw [hz, hz2]
  simp only [Algebra.smul_def]
  dsimp only [c]
  noncomm_ring

end UnipotentIwasawa

/-! ## Part 2: Global Iwasawa Cone Factorization and Weyl Gauge Invariance -/

section IwasawaConeAndWeylGauge

/-- On the unnormalized positive cone `ρ̃ = g^* g`, the maximal compact Iwasawa frame `k`
(`k^* k = 1`) drops out identically: `(k a n)^* (k a n) = n^* (a^* a) n`. -/
theorem iwasawa_cone_K_invariant {A : Type*} [Ring A] [StarRing A] (k a n : A)
    (hk : star k * k = 1) :
    star (k * a * n) * (k * a * n) = star n * (star a * a) * n := by
  simp only [star_mul]
  calc
    (star n * (star a * star k)) * (k * a * n)
        = star n * (star a * (star k * k) * a) * n := by noncomm_ring
    _ = star n * (star a * a) * n := by rw [hk, mul_one]

/-- The Iwasawa-Cholesky cone element `n^* (a^* a) n` is automatically self-adjoint. -/
theorem iwasawa_cone_selfAdjoint {A : Type*} [Ring A] [StarRing A] (a n : A) :
    star (star n * (star a * a) * n) = star n * (star a * a) * n := by
  simp only [star_mul, star_star, mul_assoc]

variable {A : Type*} [Ring A] [Algebra ℝ A]

/-- Weyl gauge scaling pairs `(λ • ρ, λ⁻¹ • ρ⁻¹)` preserve invertibility for all `λ ≠ 0`. -/
theorem weyl_scale_inv_left {ρ_inv ρ : A} (hρ : ρ_inv * ρ = 1) {lam : ℝ} (hlam : lam ≠ 0) :
    (lam⁻¹ • ρ_inv) * (lam • ρ) = 1 := by
  rw [smul_mul_smul_comm, inv_mul_cancel₀ hlam, hρ, one_smul]

theorem weyl_scale_inv_right {ρ_inv ρ : A} (hρ : ρ * ρ_inv = 1) {lam : ℝ} (hlam : lam ≠ 0) :
    (lam • ρ) * (lam⁻¹ • ρ_inv) = 1 := by
  rw [smul_mul_smul_comm, mul_inv_cancel₀ hlam, hρ, one_smul]

/-- **Exact Operator-Level Weyl Gauge Invariance**:
Scaling `ρ̃ ↦ λ • ρ̃`, `v ↦ λ • v`, `ρ̃⁻¹ ↦ λ⁻¹ • ρ̃⁻¹` leaves the affine-invariant
metric carrier `(ρ̃⁻¹ v₁)(ρ̃⁻¹ v₂)` identically unchanged. -/
theorem affine_metric_weyl_invariant (ρ_inv v₁ v₂ : A) {lam : ℝ} (hlam : lam ≠ 0) :
    ((lam⁻¹ • ρ_inv) * (lam • v₁)) * ((lam⁻¹ • ρ_inv) * (lam • v₂)) =
      (ρ_inv * v₁) * (ρ_inv * v₂) := by
  rw [smul_mul_smul_comm, smul_mul_smul_comm, inv_mul_cancel₀ hlam]
  simp only [one_smul]

/-- Trace-level Weyl invariance of the affine-invariant metric on `𝒫₊`. -/
theorem trace_affine_metric_weyl_invariant {R : Type*} [AddCommGroup R] (τ : A →+ R)
    (ρ_inv v₁ v₂ : A) {lam : ℝ} (hlam : lam ≠ 0) :
    τ (((lam⁻¹ • ρ_inv) * (lam • v₁)) * ((lam⁻¹ • ρ_inv) * (lam • v₂))) =
      τ ((ρ_inv * v₁) * (ρ_inv * v₂)) := by
  rw [affine_metric_weyl_invariant ρ_inv v₁ v₂ hlam]

end IwasawaConeAndWeylGauge

end InfoGeometry.OperatorAlgebra.IwasawaWeylConePeirce
