/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Contributors
-/
import Mathlib.Algebra.Algebra.Basic
import Mathlib.Algebra.Star.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NoncommRing
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Dually-Flat Amari–Chentsov Midpoint Curvature, Petz BKM Function, & Uhlmann Gauge

Epistemic formalization of the analytic quantum information geometry bridge:

## Epistemic Separation
* **Bucket 1 (Universal Noncommutative `[Ring A]` / `[Algebra ℝ A]` / `[StarRing A]`):**
  1. `midpoint_curvature_identity` & `duallyFlat_midpoint_curvature_eq_neg_comm`:
     Proves that if primal and dual affine connections are individually flat (`R(∇) = R(∇*) = 0`),
     their Levi-Civita midpoint connection `∇⁰ = ½ (∇ + ∇*)` has exact curvature
     `R⁰(X, Y) = -[K_X, K_Y]` generated solely by the Amari–Chentsov tensor `K = ½ (∇ - ∇*)`.
  2. `purification_gauge_invariant`, `uhlmann_curvature_gauge_covariant`,
     `uhlmann_curvature_skewAdjoint`: Uhlmann purification invariance `W U⋆ (W U⋆)⋆ = W W⋆`
     and gauge/skew-adjoint covariance of non-abelian frame-dragging curvature `F = dA + [A, A]`.
* **Bucket 2 (Real Analytic Scalar Function `petzBKM` on `ℝ`):**
  Proves normalization `petzBKM 1 = 1`, strict positivity `0 < x → 0 < petzBKM x`, and modular
  self-duality `petzBKM x⁻¹ = x⁻¹ * petzBKM x`.
* **Bucket 3 (Open Physical Frontier — NOT Formalized as Theorem):**
  Identifying this information/Uhlmann modular curvature with dynamical 4D Einstein gravity
  curvature remains an open physical conjecture outside the formalized theorem scope.
-/

set_option autoImplicit false

namespace InfoGeometry.OperatorAlgebra.DuallyFlatMidpointCurvatureAndUhlmannGauge

section DuallyFlatMidpointCurvature

variable {A : Type*} [Ring A] [Algebra ℝ A]

/-- Local connection curvature commutator `R(X, Y) = dΓ + [Γ_X, Γ_Y]` where `dΓ` denotes the
linear exterior-derivative difference `∂_X Γ_Y - ∂_Y Γ_X`. -/
def curvForm (dΓ ΓX ΓY : A) : A :=
  dΓ + (ΓX * ΓY - ΓY * ΓX)

/-- **Amari–Nagaoka Midpoint Polarization Identity**:
For any two connections `(dΓ, ΓX, ΓY)` and `(dΓs, ΓsX, ΓsY)` with midpoint
`∇⁰ = ½ (∇ + ∇*)` and Amari–Chentsov difference `K = ½ (∇ - ∇*)`,
`R(∇⁰) = ½ (R(∇) + R(∇*)) - [K_X, K_Y]`. -/
theorem midpoint_curvature_identity (dΓ ΓX ΓY dΓs ΓsX ΓsY : A) :
    let dΓ0 := (1 / 2 : ℝ) • (dΓ + dΓs)
    let Γ0X := (1 / 2 : ℝ) • (ΓX + ΓsX)
    let Γ0Y := (1 / 2 : ℝ) • (ΓY + ΓsY)
    let KX  := (1 / 2 : ℝ) • (ΓX - ΓsX)
    let KY  := (1 / 2 : ℝ) • (ΓY - ΓsY)
    curvForm dΓ0 Γ0X Γ0Y =
      (1 / 2 : ℝ) • (curvForm dΓ ΓX ΓY + curvForm dΓs ΓsX ΓsY) - (KX * KY - KY * KX) := by
  intro dΓ0 Γ0X Γ0Y KX KY
  have hpol (a b c d : A) :
      ((1 / 2 : ℝ) • (a + b)) * ((1 / 2 : ℝ) • (c + d)) +
        ((1 / 2 : ℝ) • (a - b)) * ((1 / 2 : ℝ) • (c - d)) =
      (1 / 2 : ℝ) • (a * c + b * d) := by
    rw [Algebra.mul_smul_comm, Algebra.smul_mul_assoc, smul_smul,
        Algebra.mul_smul_comm, Algebra.smul_mul_assoc, smul_smul, ← smul_add]
    have halg : (a + b) * (c + d) + (a - b) * (c - d) = (2 : ℝ) • (a * c + b * d) := by
      rw [two_smul]
      noncomm_ring
    rw [halg, smul_smul]
    congr 1
    norm_num
  have hXY := hpol ΓX ΓsX ΓY ΓsY
  have hYX := hpol ΓY ΓsY ΓX ΓsX
  have hcomm : (Γ0X * Γ0Y - Γ0Y * Γ0X) + (KX * KY - KY * KX) =
      (1 / 2 : ℝ) • ((ΓX * ΓY - ΓY * ΓX) + (ΓsX * ΓsY - ΓsY * ΓsX)) := by
    have h1 : (Γ0X * Γ0Y - Γ0Y * Γ0X) + (KX * KY - KY * KX) =
        (Γ0X * Γ0Y + KX * KY) - (Γ0Y * Γ0X + KY * KX) := by noncomm_ring
    rw [h1]
    change (((1 / 2 : ℝ) • (ΓX + ΓsX)) * ((1 / 2 : ℝ) • (ΓY + ΓsY)) +
          ((1 / 2 : ℝ) • (ΓX - ΓsX)) * ((1 / 2 : ℝ) • (ΓY - ΓsY))) -
        (((1 / 2 : ℝ) • (ΓY + ΓsY)) * ((1 / 2 : ℝ) • (ΓX + ΓsX)) +
          ((1 / 2 : ℝ) • (ΓY - ΓsY)) * ((1 / 2 : ℝ) • (ΓX - ΓsX))) = _
    rw [hXY, hYX, ← smul_sub]
    congr 1
    noncomm_ring
  dsimp only [curvForm]
  have hsum : dΓ0 + (Γ0X * Γ0Y - Γ0Y * Γ0X) + (KX * KY - KY * KX) =
      (1 / 2 : ℝ) • ((dΓ + (ΓX * ΓY - ΓY * ΓX)) + (dΓs + (ΓsX * ΓsY - ΓsY * ΓsX))) := by
    calc
      dΓ0 + (Γ0X * Γ0Y - Γ0Y * Γ0X) + (KX * KY - KY * KX)
          = dΓ0 + ((Γ0X * Γ0Y - Γ0Y * Γ0X) + (KX * KY - KY * KX)) := by noncomm_ring
      _ = (1 / 2 : ℝ) • (dΓ + dΓs) +
            (1 / 2 : ℝ) • ((ΓX * ΓY - ΓY * ΓX) + (ΓsX * ΓsY - ΓsY * ΓsX)) := by
              rw [hcomm]
      _ = (1 / 2 : ℝ) • ((dΓ + dΓs) + ((ΓX * ΓY - ΓY * ΓX) + (ΓsX * ΓsY - ΓsY * ΓsX))) := by
              rw [← smul_add]
      _ = (1 / 2 : ℝ) • ((dΓ + (ΓX * ΓY - ΓY * ΓX)) + (dΓs + (ΓsX * ΓsY - ΓsY * ΓsX))) := by
              congr 1; noncomm_ring
  exact eq_sub_of_add_eq hsum

/-- **Dually-Flat Riemannian Curvature Theorem**:
If both primal (`∇`) and dual (`∇*`) connections are flat (`curvForm = 0`), their Levi-Civita
midpoint curvature equals `-[K_X, K_Y]`. -/
theorem duallyFlat_midpoint_curvature_eq_neg_comm {dΓ ΓX ΓY dΓs ΓsX ΓsY : A}
    (hflat : curvForm dΓ ΓX ΓY = 0) (hdual : curvForm dΓs ΓsX ΓsY = 0) :
    let dΓ0 := (1 / 2 : ℝ) • (dΓ + dΓs)
    let Γ0X := (1 / 2 : ℝ) • (ΓX + ΓsX)
    let Γ0Y := (1 / 2 : ℝ) • (ΓY + ΓsY)
    let KX  := (1 / 2 : ℝ) • (ΓX - ΓsX)
    let KY  := (1 / 2 : ℝ) • (ΓY - ΓsY)
    curvForm dΓ0 Γ0X Γ0Y = -(KX * KY - KY * KX) := by
  intro dΓ0 Γ0X Γ0Y KX KY
  rw [midpoint_curvature_identity dΓ ΓX ΓY dΓs ΓsX ΓsY, hflat, hdual, add_zero, smul_zero, zero_sub]

end DuallyFlatMidpointCurvature

section PetzBKMFunction

/-- Petz operator-monotone function `f_BKM(x) = (x - 1) / log x` (`f_BKM(1) = 1`) representing
the Tomita–Takesaki modular operator `Δ` inside the BKM quantum Fisher metric. -/
noncomputable def petzBKM (x : ℝ) : ℝ :=
  if x = 1 then 1 else (x - 1) / Real.log x

@[simp] theorem petzBKM_one : petzBKM 1 = 1 := by
  simp [petzBKM]

/-- Strict positivity of the BKM modular kernel for `x > 0`. -/
theorem petzBKM_pos {x : ℝ} (hx : 0 < x) : 0 < petzBKM x := by
  unfold petzBKM
  rcases lt_trichotomy x 1 with hlt | rfl | hgt
  · have hne : x ≠ 1 := ne_of_lt hlt
    rw [if_neg hne]
    exact div_pos_of_neg_of_neg (sub_neg.mpr hlt) (Real.log_neg hx hlt)
  · simp
  · have hne : x ≠ 1 := ne_of_gt hgt
    rw [if_neg hne]
    exact div_pos (sub_pos.mpr hgt) (Real.log_pos hgt)

/-- Modular self-duality (`f(x⁻¹) = x⁻¹ f(x)`), expressing KMS symmetry of the BKM metric. -/
theorem petzBKM_selfDual_inv {x : ℝ} (hx : 0 < x) :
    petzBKM x⁻¹ = x⁻¹ * petzBKM x := by
  unfold petzBKM
  by_cases hx1 : x = 1
  · subst hx1; simp
  · have hxinv1 : x⁻¹ ≠ 1 := inv_ne_one.mpr hx1
    have hx0 : x ≠ 0 := ne_of_gt hx
    have hlog : Real.log x ≠ 0 := Real.log_ne_zero_of_pos_of_ne_one hx hx1
    rw [if_neg hxinv1, if_neg hx1, Real.log_inv]
    field_simp
    ring

end PetzBKMFunction

section UhlmannPurificationGauge

variable {A : Type*} [Ring A] [StarRing A]

/-- **Purification Gauge Invariance**: rotating the twin purification amplitude `W ↦ W * star U`
by any unitary gauge `U` (`star U * U = 1`) leaves the reduced state `ρ = W * star W` invariant. -/
theorem purification_gauge_invariant {W U : A} (hUL : star U * U = 1) :
    (W * star U) * star (W * star U) = W * star W := by
  calc
    (W * star U) * star (W * star U)
        = (W * star U) * (U * star W) := by simp [star_mul, star_star]
    _ = W * (star U * U) * star W := by noncomm_ring
    _ = W * star W := by rw [hUL, mul_one]

/-- **Gauge Covariance of Uhlmann Frame-Dragging Curvature**. -/
theorem uhlmann_curvature_gauge_covariant {U dA AX AY : A}
    (hUL : star U * U = 1) :
    (U * dA * star U) + ((U * AX * star U) * (U * AY * star U) -
        (U * AY * star U) * (U * AX * star U)) =
      U * (dA + (AX * AY - AY * AX)) * star U := by
  have h1 : (U * AX * star U) * (U * AY * star U) = U * (AX * AY) * star U := by
    calc
      (U * AX * star U) * (U * AY * star U)
          = U * AX * (star U * U) * AY * star U := by noncomm_ring
      _ = U * (AX * AY) * star U := by rw [hUL]; noncomm_ring
  have h2 : (U * AY * star U) * (U * AX * star U) = U * (AY * AX) * star U := by
    calc
      (U * AY * star U) * (U * AX * star U)
          = U * AY * (star U * U) * AX * star U := by noncomm_ring
      _ = U * (AY * AX) * star U := by rw [hUL]; noncomm_ring
  rw [h1, h2]
  noncomm_ring

/-- Anti-Hermitian connection 1-forms yield anti-Hermitian Uhlmann curvature `star F = -F`. -/
theorem uhlmann_curvature_skewAdjoint {dA AX AY : A}
    (hdA : star dA = -dA) (hAX : star AX = -AX) (hAY : star AY = -AY) :
    star (dA + (AX * AY - AY * AX)) = -(dA + (AX * AY - AY * AX)) := by
  rw [star_add, star_sub, star_mul, star_mul, hdA, hAX, hAY]
  noncomm_ring

end UhlmannPurificationGauge

end InfoGeometry.OperatorAlgebra.DuallyFlatMidpointCurvatureAndUhlmannGauge
