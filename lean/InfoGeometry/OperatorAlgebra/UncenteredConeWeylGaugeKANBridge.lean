/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
module

public import Mathlib.Algebra.Algebra.Basic
public import Mathlib.Algebra.Module.Basic
public import Mathlib.Algebra.Star.Basic
public import Mathlib.Algebra.Star.Module
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Basic.Real.Basic
public import Mathlib.Basic.Real.Star
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Tactic.Abel
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.NoncommRing
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Uncentered Positive Cone, Weyl Gauge Scaling, Global KAN Parametrization, and 5-Graded Nilpotent

Standalone operator-algebraic formalization covering:

1. **Uncentered Positive Cone `P_+` & Weyl Gauge Scaling**:
   - Affine-invariant metric `affineInvariantMetric` and exact Weyl weight-`0` invariance
     under `ρ ↦ c • ρ` (`ρ_inv ↦ c⁻¹ • ρ_inv`, `X ↦ c • X`, `Y ↦ c • Y`).
   - Uncentered Duhamel BKM bilinear form `uncenteredBKM` and spectral logarithmic mean
     `logMean` with exact Weyl weight-`+1` homogeneity under `ρ ↦ c • ρ` (`0 < c`).
   - Horizontal centering projection `centered` transverse to the Weyl ray `1`, with
     orthogonality `τ (ρ * centered τ ρ X) = 0`, kernel on `1`, Weyl weight-`0` invariance,
     and idempotence.
2. **Global `KAN` / `AN`-Cholesky Cone Parametrization**:
   - Left-`K`-invariance `star (K * A * N) * (K * A * N) = star N * (star A * A) * N` for
     `star K * K = 1`.
   - Quadratic Weyl scaling `(lam * lam) • ...` under `A ↦ lam • A`.
3. **Exact 5-Graded Nilpotent Radical & Unipotent Exponential**:
   - 3-step nilpotency `X * X * X = 0` for `X = g₁ + g₂` in the positive Peirce sector `n_+`.
   - Exact unipotent exponential `unipotentExp X = 1 + X + (1 / 2 : ℝ) • (X * X)` and
     exact two-sided inverse laws `unipotentExp X * unipotentExp (-X) = 1` and
     `unipotentExp (-X) * unipotentExp X = 1`.
-/

set_option autoImplicit false

noncomputable section

namespace InfoGeometry.OperatorAlgebra.UncenteredConeWeylGaugeKANBridge

/-! ## Section 1: Uncentered Positive Cone and Weyl Gauge Scaling -/

section WeylGauge

variable {M : Type*} [Ring M] [Algebra ℝ M]

/-- Affine-invariant Riemannian metric on the uncentered positive cone evaluated via a
linear trace functional `τ` and inverse `ρ_inv` of `ρ`. -/
def affineInvariantMetric (τ : M →ₗ[ℝ] ℝ) (ρ_inv X Y : M) : ℝ :=
  τ (ρ_inv * X * ρ_inv * Y)

/-- Right inverse compatibility under Weyl gauge scaling `ρ ↦ c • ρ`, `ρ_inv ↦ c⁻¹ • ρ_inv`. -/
theorem smul_inv_mul_eq_one {ρ ρ_inv : M} {c : ℝ} (hc : c ≠ 0) (hρ : ρ * ρ_inv = 1) :
    (c • ρ) * (c⁻¹ • ρ_inv) = 1 := by
  rw [smul_mul_smul_comm, mul_inv_cancel₀ hc, one_smul, hρ]

/-- Left inverse compatibility under Weyl gauge scaling `ρ ↦ c • ρ`, `ρ_inv ↦ c⁻¹ • ρ_inv`. -/
theorem inv_mul_smul_eq_one {ρ ρ_inv : M} {c : ℝ} (hc : c ≠ 0) (hρ : ρ_inv * ρ = 1) :
    (c⁻¹ • ρ_inv) * (c • ρ) = 1 := by
  rw [smul_mul_smul_comm, inv_mul_cancel₀ hc, one_smul, hρ]

/-- Exact Weyl weight-`0` invariance of the affine-invariant metric under `ρ ↦ c • ρ`,
`ρ_inv ↦ c⁻¹ • ρ_inv`, `X ↦ c • X`, `Y ↦ c • Y`. -/
theorem affineInvariantMetric_weyl_invariant
    (τ : M →ₗ[ℝ] ℝ) (_ρ ρ_inv X Y : M) (c : ℝ) (hc : c ≠ 0)
    (_hρ_r : _ρ * ρ_inv = 1) (_hρ_l : ρ_inv * _ρ = 1)
    (_hτ_cyc : ∀ a b : M, τ (a * b) = τ (b * a)) :
    affineInvariantMetric τ (c⁻¹ • ρ_inv) (c • X) (c • Y) =
      affineInvariantMetric τ ρ_inv X Y := by
  have h1 : (c⁻¹ • ρ_inv) * (c • X) = ρ_inv * X := by
    rw [smul_mul_smul_comm, inv_mul_cancel₀ hc, one_smul]
  have h2 : (c⁻¹ • ρ_inv) * (c • Y) = ρ_inv * Y := by
    rw [smul_mul_smul_comm, inv_mul_cancel₀ hc, one_smul]
  dsimp only [affineInvariantMetric]
  rw [mul_assoc (c⁻¹ • ρ_inv * (c • X)) (c⁻¹ • ρ_inv) (c • Y), h1, h2, ← mul_assoc]

/-- Uncentered Duhamel BKM bilinear form over an `ℝ`-algebra with linear functional `τ`
and real-power family `rpow : ℝ → M` (representing `s ↦ ρ ^ s`). -/
def uncenteredBKM (τ : M →ₗ[ℝ] ℝ) (rpow : ℝ → M) (X Y : M) : ℝ :=
  ∫ s in (0 : ℝ)..1, τ (rpow s * X * rpow (1 - s) * Y)

/-- Exact Weyl weight-`+1` homogeneity of the uncentered Duhamel BKM bilinear form under
`ρ ↦ c • ρ` (`rpow s ↦ (c ^ s) • rpow s` for `0 < c`). -/
theorem uncenteredBKM_weyl_weight_one
    (τ : M →ₗ[ℝ] ℝ) (rpow : ℝ → M) (X Y : M) {c : ℝ} (hc : 0 < c) :
    uncenteredBKM τ (fun s => (c ^ s) • rpow s) X Y = c * uncenteredBKM τ rpow X Y := by
  unfold uncenteredBKM
  have hfun :
      (fun s : ℝ => τ ((c ^ s • rpow s) * X * (c ^ (1 - s) • rpow (1 - s)) * Y)) =
        fun s : ℝ => c * τ (rpow s * X * rpow (1 - s) * Y) := by
    funext s
    have hpow : c ^ s * c ^ (1 - s) = c := by
      rw [← Real.rpow_add hc, add_sub_cancel, Real.rpow_one]
    have hmul :
        (c ^ s • rpow s) * X * (c ^ (1 - s) • rpow (1 - s)) * Y =
          c • (rpow s * X * rpow (1 - s) * Y) := by
      rw [smul_mul_assoc, smul_mul_smul_comm, hpow, smul_mul_assoc]
    rw [hmul, τ.map_smul, smul_eq_mul]
  rw [hfun, intervalIntegral.integral_const_mul]

/-- Spectral logarithmic mean `Λ(p, q)` appearing in the spectral BKM kernel. -/
def logMean (p q : ℝ) : ℝ :=
  if p = q then p else (p - q) / (Real.log p - Real.log q)

/-- Exact Weyl weight-`+1` homogeneity of the spectral logarithmic mean `logMean` for
positive eigenvalues `p, q` and scale `c > 0`. -/
theorem logMean_weyl_weight_one {c p q : ℝ} (hc : 0 < c) (hp : 0 < p) (hq : 0 < q) :
    logMean (c * p) (c * q) = c * logMean p q := by
  by_cases hpq : p = q
  · subst q
    simp [logMean]
  · have hcpq : c * p ≠ c * q := fun h => hpq (mul_left_cancel₀ hc.ne' h)
    simp only [logMean, ite_eq_right hpq, ite_eq_right hcpq]
    rw [Real.log_mul hc.ne' hp.ne', Real.log_mul hc.ne' hq.ne']
    have hlog : Real.log c + Real.log p - (Real.log c + Real.log q) =
        Real.log p - Real.log q := by ring
    rw [hlog]
    ring

/-- Horizontal centering projection transverse to the Weyl ray `1`:
`centered τ ρ X = X - (τ (ρ * X) / τ ρ) • 1`. -/
def centered (τ : M →ₗ[ℝ] ℝ) (ρ X : M) : M :=
  X - (τ (ρ * X) / τ ρ) • (1 : M)

/-- The centered representative is `ρ`-trace-orthogonal: `τ (ρ * centered τ ρ X) = 0`. -/
theorem trace_mul_centered_eq_zero (τ : M →ₗ[ℝ] ℝ) {ρ : M} (hρ : τ ρ ≠ 0) (X : M) :
    τ (ρ * centered τ ρ X) = 0 := by
  dsimp only [centered]
  rw [mul_sub, mul_smul_comm, mul_one, map_sub, τ.map_smul, smul_eq_mul,
    div_mul_cancel₀ _ hρ, sub_self]

/-- The Weyl ray `1` lies in the kernel of `centered`. -/
theorem centered_one (τ : M →ₗ[ℝ] ℝ) {ρ : M} (hρ : τ ρ ≠ 0) :
    centered τ ρ 1 = 0 := by
  dsimp only [centered]
  rw [mul_one, div_self hρ, one_smul, sub_self]

/-- Exact Weyl weight-`0` invariance of horizontal centering:
`centered τ (c • ρ) X = centered τ ρ X`. -/
theorem centered_weyl_invariant (τ : M →ₗ[ℝ] ℝ) {ρ : M} (hρ : τ ρ ≠ 0)
    (X : M) {c : ℝ} (hc : c ≠ 0) :
    centered τ (c • ρ) X = centered τ ρ X := by
  dsimp only [centered]
  rw [smul_mul_assoc, τ.map_smul, τ.map_smul, smul_eq_mul, smul_eq_mul]
  have hdiv : c * τ (ρ * X) / (c * τ ρ) = τ (ρ * X) / τ ρ := by
    field_simp [hc, hρ]
  rw [hdiv]

/-- Idempotence of horizontal centering: `centered τ ρ (centered τ ρ X) = centered τ ρ X`. -/
theorem centered_idem (τ : M →ₗ[ℝ] ℝ) {ρ : M} (hρ : τ ρ ≠ 0) (X : M) :
    centered τ ρ (centered τ ρ X) = centered τ ρ X := by
  calc
    centered τ ρ (centered τ ρ X)
        = centered τ ρ X - (τ (ρ * centered τ ρ X) / τ ρ) • (1 : M) := rfl
    _ = centered τ ρ X - (0 / τ ρ) • (1 : M) := by rw [trace_mul_centered_eq_zero τ hρ X]
    _ = centered τ ρ X := by simp

end WeylGauge

/-! ## Section 2: Global `KAN` / `AN`-Cholesky Cone Parametrization -/

section KANParametrization

/-- Left-`K`-invariance of the `KAN` Cholesky cone map `(K * A * N)^* * (K * A * N)` when
`star K * K = 1`. -/
theorem kan_cone_left_K_invariant {M : Type*} [Ring M] [StarRing M]
    {K A N : M} (hK : star K * K = 1) :
    star (K * A * N) * (K * A * N) = star N * (star A * A) * N := by
  rw [star_mul, star_mul]
  calc
    star N * (star A * star K) * (K * A * N)
        = star N * (star A * (star K * K) * A) * N := by simp only [mul_assoc]
    _ = star N * (star A * 1 * A) * N := by rw [hK]
    _ = star N * (star A * A) * N := by simp only [mul_one, mul_assoc]

/-- Quadratic Weyl scaling of the `KAN` cone map under `A ↦ lam • A`. -/
theorem kan_cone_weyl_scale {M : Type*} [Ring M] [StarRing M] [Algebra ℝ M] [StarModule ℝ M]
    {K A N : M} (hK : star K * K = 1) (lam : ℝ) :
    star (K * (lam • A) * N) * (K * (lam • A) * N) =
      (lam * lam) • (star N * (star A * A) * N) := by
  rw [kan_cone_left_K_invariant hK, star_smul, star_trivial lam, smul_mul_smul_comm,
    mul_smul_comm, smul_mul_assoc]

end KANParametrization

/-! ## Section 3: Exact 5-Graded Nilpotent Radical and Unipotent Exponential -/

section NilpotentUnipotent

variable {M : Type*} [Ring M]

/-- Three-step nilpotency `X * X * X = 0` for any `X = g₁ + g₂` in the positive Peirce
nilpotent radical `n_+ = g_{+1} ⊕ g_{+2}` induced by a 3-projector Peirce partition. -/
theorem peirce_nilpotent_cube_zero {P₁ P₂ P₃ g₁ g₂ X : M}
    (_hP₁ : P₁ * P₁ = P₁) (_hP₂ : P₂ * P₂ = P₂) (_hP₃ : P₃ * P₃ = P₃)
    (h₁₂ : P₁ * P₂ = 0) (_h₂₁ : P₂ * P₁ = 0) (h₁₃ : P₁ * P₃ = 0)
    (_h₃₁ : P₃ * P₁ = 0) (h₂₃ : P₂ * P₃ = 0) (_h₃₂ : P₃ * P₂ = 0)
    (hg₁ : g₁ = P₂ * g₁ * P₁ + P₃ * g₁ * P₂) (hg₂ : g₂ = P₃ * g₂ * P₁)
    (hX : X = g₁ + g₂) :
    X * X * X = 0 := by
  have ha_right : ∀ y : M, (P₂ * y * P₁) * X = 0 := by
    intro y
    calc (P₂ * y * P₁) * X
        = (P₂ * y * P₁) * ((P₂ * g₁ * P₁ + P₃ * g₁ * P₂) + P₃ * g₂ * P₁) := by
          conv_lhs => arg 2; rw [hX, hg₁, hg₂]
      _ = P₂ * y * ((P₁ * P₂) * g₁ * P₁) + P₂ * y * ((P₁ * P₃) * g₁ * P₂) +
            P₂ * y * ((P₁ * P₃) * g₂ * P₁) := by noncomm_ring
      _ = 0 := by rw [h₁₂, h₁₃]; simp only [zero_mul, mul_zero, add_zero]
  have hc_right : ∀ y : M, (P₃ * y * P₁) * X = 0 := by
    intro y
    calc (P₃ * y * P₁) * X
        = (P₃ * y * P₁) * ((P₂ * g₁ * P₁ + P₃ * g₁ * P₂) + P₃ * g₂ * P₁) := by
          conv_lhs => arg 2; rw [hX, hg₁, hg₂]
      _ = P₃ * y * ((P₁ * P₂) * g₁ * P₁) + P₃ * y * ((P₁ * P₃) * g₁ * P₂) +
            P₃ * y * ((P₁ * P₃) * g₂ * P₁) := by noncomm_ring
      _ = 0 := by rw [h₁₂, h₁₃]; simp only [zero_mul, mul_zero, add_zero]
  have hbX : (P₃ * g₁ * P₂) * X = (P₃ * g₁ * P₂) * (P₂ * g₁ * P₁) := by
    calc (P₃ * g₁ * P₂) * X
        = (P₃ * g₁ * P₂) * ((P₂ * g₁ * P₁ + P₃ * g₁ * P₂) + P₃ * g₂ * P₁) := by
          conv_lhs => arg 2; rw [hX, hg₁, hg₂]
      _ = (P₃ * g₁ * P₂) * (P₂ * g₁ * P₁) + P₃ * g₁ * ((P₂ * P₃) * g₁ * P₂) +
            P₃ * g₁ * ((P₂ * P₃) * g₂ * P₁) := by noncomm_ring
      _ = (P₃ * g₁ * P₂) * (P₂ * g₁ * P₁) := by
          rw [h₂₃]
          simp only [zero_mul, mul_zero, add_zero]
  have hXX : X * X = (P₃ * g₁ * P₂) * (P₂ * g₁ * P₁) := by
    calc X * X
        = (g₁ + g₂) * X := by conv_lhs => arg 1; rw [hX]
      _ = (P₂ * g₁ * P₁ + P₃ * g₁ * P₂ + P₃ * g₂ * P₁) * X := by
          conv_lhs => arg 1; rw [hg₁, hg₂]
      _ = (P₂ * g₁ * P₁) * X + (P₃ * g₁ * P₂) * X + (P₃ * g₂ * P₁) * X := by
          rw [add_mul, add_mul]
      _ = (P₃ * g₁ * P₂) * (P₂ * g₁ * P₁) := by
          rw [ha_right g₁, hbX, hc_right g₂, zero_add, add_zero]
  calc X * X * X
      = ((P₃ * g₁ * P₂) * (P₂ * g₁ * P₁)) * X := by rw [hXX]
    _ = (P₃ * g₁ * P₂) * ((P₂ * g₁ * P₁) * X) := by rw [mul_assoc]
    _ = 0 := by rw [ha_right g₁, mul_zero]

section UnipotentExp

variable [Algebra ℝ M]

/-- Truncated unipotent exponential `1 + X + (1 / 2) • (X * X)`, which is exact whenever
`X * X * X = 0`. -/
def unipotentExp (X : M) : M :=
  1 + X + (1 / 2 : ℝ) • (X * X)

/-- Exact right-inverse law `unipotentExp X * unipotentExp (-X) = 1` for 3-step nilpotent
elements `X * X * X = 0`. -/
theorem unipotentExp_mul_neg {X : M} (hX3 : X * X * X = 0) :
    unipotentExp X * unipotentExp (-X) = 1 := by
  have hX4 : X * X * X * X = 0 := by rw [hX3, zero_mul]
  dsimp only [unipotentExp]
  rw [neg_mul_neg]
  have hexpand :
      (1 + X + (1 / 2 : ℝ) • (X * X)) * (1 + -X + (1 / 2 : ℝ) • (X * X)) =
        1 + (X + -X) + ((1 / 2 : ℝ) • (X * X) + (1 / 2 : ℝ) • (X * X) + -(X * X)) +
          ((1 / 2 : ℝ) • (X * X * X) + -((1 / 2 : ℝ) • (X * X * X))) +
          ((1 / 2 : ℝ) * (1 / 2 : ℝ)) • (X * X * X * X) := by
    simp only [add_mul, mul_add, one_mul, mul_one, mul_neg,
      smul_mul_assoc, mul_smul_comm, smul_add, smul_smul, ← mul_assoc]
    abel
  have hhalf : (1 / 2 : ℝ) • (X * X) + (1 / 2 : ℝ) • (X * X) = X * X := by
    rw [← add_smul]
    norm_num
  rw [hexpand, hX4, hX3, hhalf]
  simp only [smul_zero, neg_zero, add_neg_cancel, add_zero]

/-- Exact left-inverse law `unipotentExp (-X) * unipotentExp X = 1` for 3-step nilpotent
elements `X * X * X = 0`. -/
theorem unipotentExp_neg_mul {X : M} (hX3 : X * X * X = 0) :
    unipotentExp (-X) * unipotentExp X = 1 := by
  have hneg3 : (-X) * (-X) * (-X) = 0 := by simp [hX3]
  have h := unipotentExp_mul_neg (X := -X) hneg3
  simpa only [neg_neg] using h

/-- Right-inverse law for `unipotentExp` on elements of the Peirce 5-graded nilpotent radical
`n_+ = g_{+1} ⊕ g_{+2}`. -/
theorem unipotentExp_peirce_mul_neg {P₁ P₂ P₃ g₁ g₂ X : M}
    (hP₁ : P₁ * P₁ = P₁) (hP₂ : P₂ * P₂ = P₂) (hP₃ : P₃ * P₃ = P₃)
    (h₁₂ : P₁ * P₂ = 0) (h₂₁ : P₂ * P₁ = 0) (h₁₃ : P₁ * P₃ = 0)
    (h₃₁ : P₃ * P₁ = 0) (h₂₃ : P₂ * P₃ = 0) (h₃₂ : P₃ * P₂ = 0)
    (hg₁ : g₁ = P₂ * g₁ * P₁ + P₃ * g₁ * P₂) (hg₂ : g₂ = P₃ * g₂ * P₁)
    (hX : X = g₁ + g₂) :
    unipotentExp X * unipotentExp (-X) = 1 :=
  unipotentExp_mul_neg (peirce_nilpotent_cube_zero hP₁ hP₂ hP₃ h₁₂ h₂₁ h₁₃ h₃₁ h₂₃ h₃₂ hg₁ hg₂ hX)

/-- Left-inverse law for `unipotentExp` on elements of the Peirce 5-graded nilpotent radical
`n_+ = g_{+1} ⊕ g_{+2}`. -/
theorem unipotentExp_peirce_neg_mul {P₁ P₂ P₃ g₁ g₂ X : M}
    (hP₁ : P₁ * P₁ = P₁) (hP₂ : P₂ * P₂ = P₂) (hP₃ : P₃ * P₃ = P₃)
    (h₁₂ : P₁ * P₂ = 0) (h₂₁ : P₂ * P₁ = 0) (h₁₃ : P₁ * P₃ = 0)
    (h₃₁ : P₃ * P₁ = 0) (h₂₃ : P₂ * P₃ = 0) (h₃₂ : P₃ * P₂ = 0)
    (hg₁ : g₁ = P₂ * g₁ * P₁ + P₃ * g₁ * P₂) (hg₂ : g₂ = P₃ * g₂ * P₁)
    (hX : X = g₁ + g₂) :
    unipotentExp (-X) * unipotentExp X = 1 :=
  unipotentExp_neg_mul (peirce_nilpotent_cube_zero hP₁ hP₂ hP₃ h₁₂ h₂₁ h₁₃ h₃₁ h₂₃ h₃₂ hg₁ hg₂ hX)

end UnipotentExp

end NilpotentUnipotent

/-! ## Section 4: Non-Vacuity Witnesses -/

section NonVacuity

example :
    affineInvariantMetric (LinearMap.id : ℝ →ₗ[ℝ] ℝ)
        ((3 : ℝ)⁻¹ • (1 / 2 : ℝ)) ((3 : ℝ) • 5) ((3 : ℝ) • 7) =
      affineInvariantMetric (LinearMap.id : ℝ →ₗ[ℝ] ℝ) (1 / 2 : ℝ) 5 7 :=
  affineInvariantMetric_weyl_invariant LinearMap.id (2 : ℝ) (1 / 2 : ℝ) 5 7 3
    (by norm_num) (by norm_num) (by norm_num) (fun a b => mul_comm a b)

example :
    uncenteredBKM (LinearMap.id : ℝ →ₗ[ℝ] ℝ)
        (fun s : ℝ => ((3 : ℝ) ^ s) • ((2 : ℝ) ^ s)) 5 7 =
      3 * uncenteredBKM (LinearMap.id : ℝ →ₗ[ℝ] ℝ) (fun s : ℝ => (2 : ℝ) ^ s) 5 7 :=
  uncenteredBKM_weyl_weight_one LinearMap.id (fun s : ℝ => (2 : ℝ) ^ s) 5 7 (by norm_num)

example : logMean (3 * 2) (3 * 5) = 3 * logMean 2 5 :=
  logMean_weyl_weight_one (by norm_num) (by norm_num) (by norm_num)

example :
    (LinearMap.id : ℝ →ₗ[ℝ] ℝ)
        (2 * centered (LinearMap.id : ℝ →ₗ[ℝ] ℝ) 2 5) = 0 :=
  trace_mul_centered_eq_zero LinearMap.id (by norm_num) 5

example :
    centered (LinearMap.id : ℝ →ₗ[ℝ] ℝ) ((3 : ℝ) • (2 : ℝ)) 5 =
      centered (LinearMap.id : ℝ →ₗ[ℝ] ℝ) 2 5 :=
  centered_weyl_invariant LinearMap.id (by norm_num) 5 (by norm_num)

example :
    star ((-1 : ℝ) * 2 * 3) * ((-1 : ℝ) * 2 * 3) = star (3 : ℝ) * (star (2 : ℝ) * 2) * 3 :=
  kan_cone_left_K_invariant (K := (-1 : ℝ)) (A := (2 : ℝ)) (N := (3 : ℝ)) (by norm_num)

example :
    star ((-1 : ℝ) * ((5 : ℝ) • (2 : ℝ)) * 3) * ((-1 : ℝ) * ((5 : ℝ) • (2 : ℝ)) * 3) =
      ((5 : ℝ) * 5) • (star (3 : ℝ) * (star (2 : ℝ) * 2) * 3) :=
  kan_cone_weyl_scale (K := (-1 : ℝ)) (A := (2 : ℝ)) (N := (3 : ℝ)) (by norm_num) 5

private def coordProj (k : Fin 3) : Module.End ℝ (Fin 3 → ℝ) where
  toFun v i := if i = k then v i else 0
  map_add' u v := by ext i; dsimp; by_cases h : i = k <;> simp [h]
  map_smul' c v := by ext i; dsimp; by_cases h : i = k <;> simp [h]

private def shift1 : Module.End ℝ (Fin 3 → ℝ) where
  toFun v i :=
    if i = 1 then v 0
    else if i = 2 then v 1
    else 0
  map_add' u v := by ext i; fin_cases i <;> simp
  map_smul' c v := by ext i; fin_cases i <;> simp

private def shift2 : Module.End ℝ (Fin 3 → ℝ) where
  toFun v i := if i = 2 then v 0 else 0
  map_add' u v := by ext i; fin_cases i <;> simp
  map_smul' c v := by ext i; fin_cases i <;> simp

private theorem coordProj_idem (k : Fin 3) :
    coordProj k * coordProj k = coordProj k := by
  ext v i
  dsimp [coordProj, mul_apply_eq_comp]
  by_cases h : i = k <;> simp [h]

private theorem coordProj_orth {j k : Fin 3} (hjk : j ≠ k) :
    coordProj j * coordProj k = 0 := by
  ext v i
  dsimp [coordProj, mul_apply_eq_comp]
  by_cases hj : i = j
  · subst i
    simp [hjk]
  · simp [hj]

example :
    unipotentExp (shift1 + shift2) * unipotentExp (-(shift1 + shift2)) = 1 := by
  refine unipotentExp_peirce_mul_neg
    (P₁ := coordProj 0) (P₂ := coordProj 1) (P₃ := coordProj 2)
    (coordProj_idem 0) (coordProj_idem 1) (coordProj_idem 2)
    (coordProj_orth (by decide)) (coordProj_orth (by decide))
    (coordProj_orth (by decide)) (coordProj_orth (by decide))
    (coordProj_orth (by decide)) (coordProj_orth (by decide))
    ?_ ?_ rfl
  · ext v i
    fin_cases i <;> simp [shift1, coordProj]
  · ext v i
    fin_cases i <;> simp [shift2, coordProj]

end NonVacuity

end InfoGeometry.OperatorAlgebra.UncenteredConeWeylGaugeKANBridge
