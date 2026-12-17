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
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Basic.Real.Basic
public import Mathlib.Basic.Real.Star
public import Mathlib.Data.Matrix.Basic
public import Mathlib.LinearAlgebra.Matrix.ConjTranspose
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.Matrix.Notation
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.Tactic.Abel
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.NoncommRing
public import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Operator-by-Operator Derivation from Global Iwasawa Decomposition (`g = K A N`)

Formalizes the complementary operator-algebraic derivations induced by the global Iwasawa
decomposition `g = K A N` (extending `UncenteredConeWeylGaugeKANBridge` without duplication):

1. **State & Inverse (`kanState`, `kanStateInv`)**:
   - `ρ = (K A N)^* (K A N) = N^* (A^* A) N`,
   - `ρ⁻¹ = N⁻¹ (A⁻¹ (A⁻¹)^*) (N⁻¹)^*`, with exact two-sided inverse laws and self-adjointness.
2. **Right-Logarithmic Velocity (`X = ρ⁻¹ δρ`) & DeWitt Supermetric Split**:
   - `X = N⁻¹ (A⁻² ν^* A² + 2 α + ν) N`, trace collapse `τ X = 2 τ α`,
   - quadratic trace collapse `τ (X^2) = 4 τ (α^2) + 2 τ (A⁻² ν^* A² ν)`,
   - relative volume acceleration `relVolAccel τ X = τ X ^ 2 - τ (X^2) = -dewittForm τ X`,
   - Weyl/Cartan/nilpotent-shear signature split
     `4 n (n - 1) δφ^2 - 4 τ (α₀^2) - 2 τ (A⁻² ν^* A² ν)`.
3. **Explicit `n = 2` Horospherical `ℝ_Weyl × ℍ³` Metric**:
   - Universal `2 × 2` identity `trace (X^2) - trace X ^ 2 = -2 det X`,
   - explicit `kanVel2x2 δφ δχ δζ χ` realization giving `2 δφ^2 - 2 δχ^2 - 2 exp (2 χ) δζ^2`.
4. **Determinant Line Bundle Volume Factor**:
   - `Matrix.det ((K A N)ᵀ (K A N)) = Matrix.det A ^ 2` for `Kᵀ K = 1`, `det N = 1`.
5. **Tomita–Takesaki Modular Operator Weyl Invariance**:
   - `modularOp (c • ρ) (c⁻¹ • ρ_inv) Y = modularOp ρ ρ_inv Y`, and under `A ↦ lam • A`.
6. **Canonical Purification `W = (K A N)^*` & Pure-State Boundary `R = K P₀ K^*`**:
   - Right-unitary purification gauge acts purely on `K`: `W U^* = kanPurification (U * K) A N`.
   - Boundary projector idempotency/self-adjointness and exact Kato self-overlap `(2R - 1)^2 = 1`.
-/

set_option autoImplicit false

noncomputable section

namespace InfoGeometry.OperatorAlgebra.KANOperatorDerivation

/-! ## Section 1: State & Inverse from `g = K A N` -/

section StateAndInverse

variable {M : Type*} [Ring M] [StarRing M]

/-- Positive cone state `ρ = g^* g` induced by an Iwasawa element `g = K * A * N`. -/
def kanState (K A N : M) : M :=
  star (K * A * N) * (K * A * N)

/-- Algebraic inverse `ρ⁻¹ = N⁻¹ (A⁻¹ (A⁻¹)^*) (N⁻¹)^*` of `kanState K A N`. -/
def kanStateInv (Ainv Ninv : M) : M :=
  Ninv * (Ainv * star Ainv) * star Ninv

/-- Left-`K`-cancellation reducing `kanState K A N` to `N^* (A^* A) N`. -/
theorem kanState_eq_an {K A N : M} (hK : star K * K = 1) :
    kanState K A N = star N * (star A * A) * N := by
  dsimp only [kanState]
  rw [star_mul, star_mul]
  calc
    star N * (star A * star K) * (K * A * N)
        = star N * (star A * (star K * K) * A) * N := by simp only [mul_assoc]
    _ = star N * (star A * 1 * A) * N := by rw [hK]
    _ = star N * (star A * A) * N := by simp only [mul_one, mul_assoc]

/-- Right-inverse identity `kanState K A N * kanStateInv Ainv Ninv = 1`. -/
theorem kanState_mul_inv {K A N Ainv Ninv : M}
    (hK : star K * K = 1)
    (hA : A * Ainv = 1) (hAinv : Ainv * A = 1)
    (hN : N * Ninv = 1) (hNinv : Ninv * N = 1) :
    kanState K A N * kanStateInv Ainv Ninv = 1 := by
  have hstarA : star A * star Ainv = 1 := by
    calc
      star A * star Ainv = star (Ainv * A) := (star_mul Ainv A).symm
      _ = star (1 : M) := by rw [hAinv]
      _ = 1 := star_one M
  have hstarN : star N * star Ninv = 1 := by
    calc
      star N * star Ninv = star (Ninv * N) := (star_mul Ninv N).symm
      _ = star (1 : M) := by rw [hNinv]
      _ = 1 := star_one M
  rw [kanState_eq_an hK]
  dsimp only [kanStateInv]
  calc
    (star N * (star A * A) * N) * (Ninv * (Ainv * star Ainv) * star Ninv)
        = star N * (star A * (A * Ainv) * star Ainv) * star Ninv := by
            calc
              (star N * (star A * A) * N) * (Ninv * (Ainv * star Ainv) * star Ninv)
                  = star N * (star A * A * (N * Ninv) * Ainv * star Ainv) * star Ninv := by
                      simp only [mul_assoc]
              _ = star N * (star A * A * 1 * Ainv * star Ainv) * star Ninv := by rw [hN]
              _ = star N * (star A * (A * Ainv) * star Ainv) * star Ninv := by
                    simp only [mul_one, mul_assoc]
    _ = star N * (star A * 1 * star Ainv) * star Ninv := by rw [hA]
    _ = star N * (star A * star Ainv) * star Ninv := by simp only [mul_one]
    _ = star N * 1 * star Ninv := by rw [hstarA]
    _ = star N * star Ninv := by rw [mul_one]
    _ = 1 := hstarN

/-- Left-inverse identity `kanStateInv Ainv Ninv * kanState K A N = 1`. -/
theorem kanStateInv_mul {K A N Ainv Ninv : M}
    (hK : star K * K = 1)
    (hA : A * Ainv = 1) (hAinv : Ainv * A = 1)
    (hN : N * Ninv = 1) (hNinv : Ninv * N = 1) :
    kanStateInv Ainv Ninv * kanState K A N = 1 := by
  have hstarA : star Ainv * star A = 1 := by
    calc
      star Ainv * star A = star (A * Ainv) := (star_mul A Ainv).symm
      _ = star (1 : M) := by rw [hA]
      _ = 1 := star_one M
  have hstarN : star Ninv * star N = 1 := by
    calc
      star Ninv * star N = star (N * Ninv) := (star_mul N Ninv).symm
      _ = star (1 : M) := by rw [hN]
      _ = 1 := star_one M
  rw [kanState_eq_an hK]
  dsimp only [kanStateInv]
  calc
    (Ninv * (Ainv * star Ainv) * star Ninv) * (star N * (star A * A) * N)
        = Ninv * (Ainv * star Ainv * (star Ninv * star N) * star A * A) * N := by
            simp only [mul_assoc]
    _ = Ninv * (Ainv * star Ainv * 1 * star A * A) * N := by rw [hstarN]
    _ = Ninv * (Ainv * (star Ainv * star A) * A) * N := by
          simp only [mul_one, mul_assoc]
    _ = Ninv * (Ainv * 1 * A) * N := by rw [hstarA]
    _ = Ninv * (Ainv * A) * N := by simp only [mul_one]
    _ = Ninv * 1 * N := by rw [hAinv]
    _ = Ninv * N := by rw [mul_one]
    _ = 1 := hNinv

/-- Self-adjointness of the `KAN` cone state `star (kanState K A N) = kanState K A N`. -/
theorem kanState_selfAdjoint (K A N : M) :
    star (kanState K A N) = kanState K A N := by
  dsimp only [kanState]
  rw [star_mul, star_star]

end StateAndInverse

/-! ## Section 2: Right-Logarithmic Velocity, Trace Collapses, & DeWitt Split -/

section VelocityAndDeWitt

variable {M : Type*} [Ring M] [Algebra ℝ M]

/-- Symmetric quadratic DeWitt form `τ (X^2) - (τ X)^2`. -/
def dewittForm (τ : M →ₗ[ℝ] ℝ) (X : M) : ℝ :=
  τ (X * X) - τ X ^ 2

/-- Relative second variation of volume `(τ X)^2 - τ (X^2) = -dewittForm τ X`. -/
def relVolAccel (τ : M →ₗ[ℝ] ℝ) (X : M) : ℝ :=
  τ X ^ 2 - τ (X * X)

/-- Relative volume acceleration equals minus the DeWitt supermetric form. -/
theorem relVolAccel_eq_neg_dewitt (τ : M →ₗ[ℝ] ℝ) (X : M) :
    relVolAccel τ X = -dewittForm τ X := by
  dsimp only [relVolAccel, dewittForm]
  ring

private lemma trace_conj_N (τ : M →ₗ[ℝ] ℝ) (hcyc : ∀ X Y : M, τ (X * Y) = τ (Y * X))
    {N Ninv : M} (hN : N * Ninv = 1) (C : M) :
    τ (Ninv * C * N) = τ C := by
  calc
    τ (Ninv * C * N) = τ (N * (Ninv * C)) := hcyc (Ninv * C) N
    _ = τ ((N * Ninv) * C) := by rw [mul_assoc]
    _ = τ (1 * C) := by rw [hN]
    _ = τ C := by rw [one_mul]

variable [StarRing M]

/-- Core right-logarithmic velocity in the `AN` gauge: `A⁻² ν^* A² + 2 α + ν`. -/
def kanCoreVelocity (Ainv A2 α ν : M) : M :=
  Ainv * Ainv * star ν * A2 + (2 : ℝ) • α + ν

/-- Full right-logarithmic velocity `X = ρ⁻¹ δρ = N⁻¹ (A⁻² ν^* A² + 2 α + ν) N`. -/
def kanVelocity (Ainv A2 N Ninv α ν : M) : M :=
  Ninv * kanCoreVelocity Ainv A2 α ν * N

private lemma trace_A_sν_A2 (τ : M →ₗ[ℝ] ℝ) (hcyc : ∀ X Y : M, τ (X * Y) = τ (Y * X))
    {A Ainv A2 ν : M} (hA : A * Ainv = 1) (hA2 : A2 = A * A)
    (hτ_sν : τ (star ν) = 0) :
    τ (Ainv * Ainv * star ν * A2) = 0 := by
  calc
    τ (Ainv * Ainv * star ν * A2)
        = τ (A2 * (Ainv * Ainv * star ν)) := hcyc _ A2
    _ = τ ((A * (A * Ainv) * Ainv) * star ν) := by
          rw [hA2]
          simp only [mul_assoc]
    _ = τ ((A * 1 * Ainv) * star ν) := by rw [hA]
    _ = τ ((A * Ainv) * star ν) := by simp only [mul_one]
    _ = τ (1 * star ν) := by rw [hA]
    _ = τ (star ν) := by rw [one_mul]
    _ = 0 := hτ_sν

private lemma trace_A_sν_A2_sq (τ : M →ₗ[ℝ] ℝ) (hcyc : ∀ X Y : M, τ (X * Y) = τ (Y * X))
    {A Ainv A2 ν : M} (hA : A * Ainv = 1) (hA2 : A2 = A * A)
    (hτ_sν2 : τ (star ν * star ν) = 0) :
    τ ((Ainv * Ainv * star ν * A2) * (Ainv * Ainv * star ν * A2)) = 0 := by
  have hAAinv : A2 * (Ainv * Ainv) = 1 := by
    calc
      A2 * (Ainv * Ainv) = A * (A * Ainv) * Ainv := by
        rw [hA2]; simp only [mul_assoc]
      _ = A * 1 * Ainv := by rw [hA]
      _ = A * Ainv := by rw [mul_one]
      _ = 1 := hA
  have hsq :
      (Ainv * Ainv * star ν * A2) * (Ainv * Ainv * star ν * A2) =
        (Ainv * Ainv) * ((star ν * star ν) * A2) := by
    calc
      (Ainv * Ainv * star ν * A2) * (Ainv * Ainv * star ν * A2)
          = (Ainv * Ainv) * star ν * (A2 * (Ainv * Ainv)) * star ν * A2 := by
              simp only [mul_assoc]
      _ = (Ainv * Ainv) * star ν * 1 * star ν * A2 := by rw [hAAinv]
      _ = (Ainv * Ainv) * ((star ν * star ν) * A2) := by
            simp only [mul_one, mul_assoc]
  rw [hsq]
  calc
    τ ((Ainv * Ainv) * ((star ν * star ν) * A2))
        = τ (((star ν * star ν) * A2) * (Ainv * Ainv)) := hcyc _ _
    _ = τ ((star ν * star ν) * (A2 * (Ainv * Ainv))) := by rw [mul_assoc]
    _ = τ ((star ν * star ν) * 1) := by rw [hAAinv]
    _ = τ (star ν * star ν) := by rw [mul_one]
    _ = 0 := hτ_sν2

private lemma trace_α_A_sν_A2 (τ : M →ₗ[ℝ] ℝ) (hcyc : ∀ X Y : M, τ (X * Y) = τ (Y * X))
    {A Ainv A2 α ν : M} (hA : A * Ainv = 1) (hA2 : A2 = A * A)
    (hαA : α * A = A * α) (hαAinv : α * Ainv = Ainv * α)
    (hτ_αsν : τ (α * star ν) = 0) :
    τ (α * (Ainv * Ainv * star ν * A2)) = 0 := by
  have hα_Ainv2 : α * (Ainv * Ainv) = (Ainv * Ainv) * α := by
    calc
      α * (Ainv * Ainv) = (α * Ainv) * Ainv := by rw [mul_assoc]
      _ = (Ainv * α) * Ainv := by rw [hαAinv]
      _ = Ainv * (α * Ainv) := by rw [mul_assoc]
      _ = Ainv * (Ainv * α) := by rw [hαAinv]
      _ = (Ainv * Ainv) * α := by rw [mul_assoc]
  have hAAinv : A2 * (Ainv * Ainv) = 1 := by
    calc
      A2 * (Ainv * Ainv) = A * (A * Ainv) * Ainv := by
        rw [hA2]; simp only [mul_assoc]
      _ = A * 1 * Ainv := by rw [hA]
      _ = A * Ainv := by rw [mul_one]
      _ = 1 := hA
  have _unused := hαA
  calc
    τ (α * (Ainv * Ainv * star ν * A2))
        = τ (((α * (Ainv * Ainv)) * star ν) * A2) := by simp only [mul_assoc]
    _ = τ ((((Ainv * Ainv) * α) * star ν) * A2) := by rw [hα_Ainv2]
    _ = τ ((Ainv * Ainv) * ((α * star ν) * A2)) := by simp only [mul_assoc]
    _ = τ (((α * star ν) * A2) * (Ainv * Ainv)) := hcyc _ _
    _ = τ ((α * star ν) * (A2 * (Ainv * Ainv))) := by rw [mul_assoc]
    _ = τ ((α * star ν) * 1) := by rw [hAAinv]
    _ = τ (α * star ν) := by rw [mul_one]
    _ = 0 := hτ_αsν

/-- First-order trace collapse: `τ (kanVelocity Ainv A2 N Ninv α ν) = 2 * τ α`. -/
theorem trace_kanVelocity (τ : M →ₗ[ℝ] ℝ)
    (hcyc : ∀ X Y : M, τ (X * Y) = τ (Y * X))
    {A Ainv A2 N Ninv α ν : M}
    (hN : N * Ninv = 1) (hA : A * Ainv = 1) (hA2 : A2 = A * A)
    (hτ_ν : τ ν = 0) (hτ_sν : τ (star ν) = 0) :
    τ (kanVelocity Ainv A2 N Ninv α ν) = 2 * τ α := by
  dsimp only [kanVelocity]
  rw [trace_conj_N τ hcyc hN]
  dsimp only [kanCoreVelocity]
  rw [map_add, map_add, trace_A_sν_A2 τ hcyc hA hA2 hτ_sν, τ.map_smul, smul_eq_mul, hτ_ν]
  ring

/-- Quadratic trace collapse:
`τ (X^2) = 4 τ (α^2) + 2 τ (Ainv * Ainv * star ν * A2 * ν)`. -/
theorem trace_kanVelocity_sq (τ : M →ₗ[ℝ] ℝ)
    (hcyc : ∀ X Y : M, τ (X * Y) = τ (Y * X))
    {A Ainv A2 N Ninv α ν : M}
    (hN : N * Ninv = 1) (hA : A * Ainv = 1) (hA2 : A2 = A * A)
    (hαA : α * A = A * α) (hαAinv : α * Ainv = Ainv * α)
    (hτ_ν2 : τ (ν * ν) = 0) (hτ_sν2 : τ (star ν * star ν) = 0)
    (hτ_αν : τ (α * ν) = 0) (hτ_αsν : τ (α * star ν) = 0) :
    τ (kanVelocity Ainv A2 N Ninv α ν * kanVelocity Ainv A2 N Ninv α ν) =
      4 * τ (α * α) + 2 * τ (Ainv * Ainv * star ν * A2 * ν) := by
  let C : M := kanCoreVelocity Ainv A2 α ν
  have hmulN : kanVelocity Ainv A2 N Ninv α ν * kanVelocity Ainv A2 N Ninv α ν =
      Ninv * (C * C) * N := by
    dsimp only [kanVelocity, C]
    calc
      (Ninv * kanCoreVelocity Ainv A2 α ν * N) * (Ninv * kanCoreVelocity Ainv A2 α ν * N)
          = Ninv * kanCoreVelocity Ainv A2 α ν * (N * Ninv) *
              kanCoreVelocity Ainv A2 α ν * N := by simp only [mul_assoc]
      _ = Ninv * kanCoreVelocity Ainv A2 α ν * 1 *
            kanCoreVelocity Ainv A2 α ν * N := by rw [hN]
      _ = Ninv * (kanCoreVelocity Ainv A2 α ν * kanCoreVelocity Ainv A2 α ν) * N := by
            simp only [mul_one, mul_assoc]
  rw [hmulN, trace_conj_N τ hcyc hN]
  let Xm : M := Ainv * Ainv * star ν * A2
  have hXm2 : τ (Xm * Xm) = 0 := trace_A_sν_A2_sq τ hcyc hA hA2 hτ_sν2
  have hαXm : τ (α * Xm) = 0 := trace_α_A_sν_A2 τ hcyc hA hA2 hαA hαAinv hτ_αsν
  have hXmα : τ (Xm * α) = 0 := by rw [hcyc Xm α, hαXm]
  have hνα : τ (ν * α) = 0 := by rw [hcyc ν α, hτ_αν]
  have hνXm : τ (ν * Xm) = τ (Xm * ν) := hcyc ν Xm
  change τ ((Xm + (2 : ℝ) • α + ν) * (Xm + (2 : ℝ) • α + ν)) = _
  simp only [add_mul, mul_add, smul_mul_assoc, mul_smul_comm, map_add, τ.map_smul,
    smul_eq_mul, hXm2, hXmα, hαXm, hτ_αν, hνα, hτ_ν2, hνXm]
  dsimp only [Xm]
  ring

/-- **DeWitt / Relative Volume Acceleration KAN Split**:
splitting the Cartan velocity `α = δφ • 1 + α₀` (`τ α₀ = 0`, `τ 1 = n`) separates the
positive-sign Weyl conformal mode `+4 n (n - 1) δφ^2` from the negative-sign traceless Cartan
`-4 τ (α₀^2)` and nilpotent shear `-2 τ (A⁻² ν^* A² ν)` modes. -/
theorem relVolAccel_kan_split (τ : M →ₗ[ℝ] ℝ)
    (hcyc : ∀ X Y : M, τ (X * Y) = τ (Y * X))
    {A Ainv A2 N Ninv α₀ ν : M} {δφ n : ℝ}
    (hN : N * Ninv = 1) (hA : A * Ainv = 1) (hA2 : A2 = A * A)
    (hα₀A : α₀ * A = A * α₀) (hα₀Ainv : α₀ * Ainv = Ainv * α₀)
    (hτ_one : τ (1 : M) = n) (hτ_α₀ : τ α₀ = 0)
    (hτ_ν : τ ν = 0) (hτ_sν : τ (star ν) = 0)
    (hτ_ν2 : τ (ν * ν) = 0) (hτ_sν2 : τ (star ν * star ν) = 0)
    (hτ_α₀ν : τ (α₀ * ν) = 0) (hτ_α₀sν : τ (α₀ * star ν) = 0) :
    relVolAccel τ (kanVelocity Ainv A2 N Ninv (δφ • (1 : M) + α₀) ν) =
      4 * n * (n - 1) * δφ ^ 2 - 4 * τ (α₀ * α₀) -
        2 * τ (Ainv * Ainv * star ν * A2 * ν) := by
  let α : M := δφ • (1 : M) + α₀
  have hαA : α * A = A * α := by
    dsimp only [α]
    rw [add_mul, mul_add, smul_mul_assoc, one_mul, mul_smul_comm, mul_one, hα₀A]
  have hαAinv : α * Ainv = Ainv * α := by
    dsimp only [α]
    rw [add_mul, mul_add, smul_mul_assoc, one_mul, mul_smul_comm, mul_one, hα₀Ainv]
  have hτ_αν : τ (α * ν) = 0 := by
    dsimp only [α]
    rw [add_mul, map_add, smul_mul_assoc, one_mul, τ.map_smul, smul_eq_mul, hτ_ν, hτ_α₀ν]
    ring
  have hτ_αsν : τ (α * star ν) = 0 := by
    dsimp only [α]
    rw [add_mul, map_add, smul_mul_assoc, one_mul, τ.map_smul, smul_eq_mul, hτ_sν, hτ_α₀sν]
    ring
  have hτα : τ α = δφ * n := by
    dsimp only [α]
    rw [map_add, τ.map_smul, smul_eq_mul, hτ_one, hτ_α₀]
    ring
  have hτα2 : τ (α * α) = n * δφ ^ 2 + τ (α₀ * α₀) := by
    dsimp only [α]
    simp only [add_mul, mul_add, smul_mul_assoc, mul_smul_comm, one_mul, mul_one,
      map_add, τ.map_smul, smul_eq_mul, hτ_one, hτ_α₀]
    ring
  dsimp only [relVolAccel]
  rw [trace_kanVelocity τ hcyc hN hA hA2 hτ_ν hτ_sν,
    trace_kanVelocity_sq τ hcyc hN hA hA2 hαA hαAinv hτ_ν2 hτ_sν2 hτ_αν hτ_αsν,
    hτα, hτα2]
  ring

end VelocityAndDeWitt

/-! ## Section 3: Explicit `n = 2` Horospherical `ℝ_Weyl × ℍ³` Metric -/

section Horospherical2x2

open Matrix

/-- Universal `2 × 2` identity linking the DeWitt form to `-2 * det X`. -/
theorem dewitt_2x2_eq_neg_two_det (X : Matrix (Fin 2) (Fin 2) ℝ) :
    Matrix.trace (X * X) - Matrix.trace X ^ 2 = -2 * Matrix.det X := by
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.det_fin_two, Fin.sum_univ_two]
  ring

/-- Explicit `2 × 2` horospherical `ℝ_Weyl × ℍ³` velocity matrix
`X_core = !![δφ + δχ, δζ; exp (2 * χ) * δζ, δφ - δχ]`. -/
def kanVel2x2 (δφ δχ δζ χ : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![δφ + δχ, δζ; Real.exp (2 * χ) * δζ, δφ - δχ]

/-- Determinant of `kanVel2x2`: `δφ^2 - δχ^2 - exp (2 * χ) * δζ^2`. -/
theorem det_kanVel2x2 (δφ δχ δζ χ : ℝ) :
    Matrix.det (kanVel2x2 δφ δχ δζ χ) =
      δφ ^ 2 - δχ ^ 2 - Real.exp (2 * χ) * δζ ^ 2 := by
  simp [kanVel2x2, Matrix.det_fin_two]
  ring

/-- Explicit `n = 2` horospherical metric evaluation:
`(trace X)^2 - trace (X^2) = 2 δφ^2 - 2 δχ^2 - 2 exp (2 χ) δζ^2`. -/
theorem relVolAccel_kanVel2x2 (δφ δχ δζ χ : ℝ) :
    Matrix.trace (kanVel2x2 δφ δχ δζ χ) ^ 2 -
        Matrix.trace (kanVel2x2 δφ δχ δζ χ * kanVel2x2 δφ δχ δζ χ) =
      2 * δφ ^ 2 - 2 * δχ ^ 2 - 2 * Real.exp (2 * χ) * δζ ^ 2 := by
  have h := dewitt_2x2_eq_neg_two_det (kanVel2x2 δφ δχ δζ χ)
  have hdet := det_kanVel2x2 δφ δχ δζ χ
  linarith

end Horospherical2x2

/-! ## Section 4: Determinant Line Bundle Volume Factor -/

section DeterminantVolume

open Matrix

/-- Determinant of `ρ = (K * A * N)ᵀ * (K * A * N)` equals `(det A)^2` when `Kᵀ * K = 1`
and `det N = 1`. -/
theorem det_kanState_matrix {n : Type*} [Fintype n] [DecidableEq n]
    (K A N : Matrix n n ℝ) (hK : Kᵀ * K = 1) (hN : Matrix.det N = 1) :
    Matrix.det ((K * A * N)ᵀ * (K * A * N)) = Matrix.det A ^ 2 := by
  have hdetK : Matrix.det K * Matrix.det K = 1 := by
    have h := congrArg Matrix.det hK
    rw [Matrix.det_mul, Matrix.det_transpose, Matrix.det_one] at h
    exact h
  rw [Matrix.det_mul, Matrix.det_transpose, Matrix.det_mul, Matrix.det_mul, hN, mul_one]
  calc
    (Matrix.det K * Matrix.det A) * (Matrix.det K * Matrix.det A)
        = (Matrix.det K * Matrix.det K) * Matrix.det A ^ 2 := by ring
    _ = 1 * Matrix.det A ^ 2 := by rw [hdetK]
    _ = Matrix.det A ^ 2 := one_mul _

end DeterminantVolume

/-! ## Section 5: Tomita–Takesaki Modular Operator Weyl Invariance -/

section ModularWeylInvariance

/-- Algebraic Tomita–Takesaki modular conjugation action `Δ(Y) = ρ * Y * ρ⁻¹`. -/
def modularOp {M : Type*} [Ring M] (ρ ρ_inv Y : M) : M :=
  ρ * Y * ρ_inv

/-- Exact Weyl scale invariance of `modularOp` under `ρ ↦ c • ρ`, `ρ_inv ↦ c⁻¹ • ρ_inv`. -/
theorem modularOp_weyl_invariant {M : Type*} [Ring M] [Algebra ℝ M]
    (ρ ρ_inv Y : M) {c : ℝ} (hc : c ≠ 0) :
    modularOp (c • ρ) (c⁻¹ • ρ_inv) Y = modularOp ρ ρ_inv Y := by
  dsimp only [modularOp]
  rw [smul_mul_assoc, smul_mul_smul_comm, mul_inv_cancel₀ hc, one_smul]

/-- Weyl invariance of `modularOp` directly in the `KAN` parametrization under `A ↦ lam • A`,
`Ainv ↦ lam⁻¹ • Ainv`. -/
theorem modularOp_kan_weyl_invariant {M : Type*} [Ring M] [StarRing M] [Algebra ℝ M]
    [StarModule ℝ M] {K A N Ainv Ninv : M} (Y : M)
    (hK : star K * K = 1) {lam : ℝ} (hlam : lam ≠ 0) :
    modularOp (kanState K (lam • A) N) (kanStateInv (lam⁻¹ • Ainv) Ninv) Y =
      modularOp (kanState K A N) (kanStateInv Ainv Ninv) Y := by
  have hstate : kanState K (lam • A) N = (lam * lam) • kanState K A N := by
    rw [kanState_eq_an hK, kanState_eq_an hK, star_smul, star_trivial lam,
      smul_mul_smul_comm, mul_smul_comm, smul_mul_assoc]
  have hinv : kanStateInv (lam⁻¹ • Ainv) Ninv =
      (lam * lam)⁻¹ • kanStateInv Ainv Ninv := by
    dsimp only [kanStateInv]
    rw [star_smul, star_trivial lam⁻¹, smul_mul_smul_comm, mul_smul_comm, smul_mul_assoc,
      mul_inv]
  rw [hstate, hinv]
  exact modularOp_weyl_invariant (kanState K A N) (kanStateInv Ainv Ninv) Y
    (mul_ne_zero hlam hlam)

end ModularWeylInvariance

/-! ## Section 6: Canonical Purification `W = g^*` & Pure-State Boundary `R = K P₀ K^*` -/

section PurificationAndBoundary

variable {M : Type*} [Ring M] [StarRing M]

/-- Canonical purification amplitude `W = g^* = (K * A * N)^*` from an Iwasawa element. -/
def kanPurification (K A N : M) : M :=
  star (K * A * N)

/-- Reconstructing `ρ = W * W^* = N^* (A^* A) N` from `kanPurification`, independent of `K`. -/
theorem kanPurification_mul_star {K A N : M} (hK : star K * K = 1) :
    kanPurification K A N * star (kanPurification K A N) = star N * (star A * A) * N := by
  dsimp only [kanPurification]
  rw [star_star]
  exact kanState_eq_an hK

/-- Right-unitary purification gauge `W ↦ W * U^*` acts purely on the left of `K`, leaving `A`
and `N` fixed: `kanPurification K A N * star U = kanPurification (U * K) A N`. -/
theorem kanPurification_right_gauge (K A N U : M) :
    kanPurification K A N * star U = kanPurification (U * K) A N := by
  dsimp only [kanPurification]
  rw [← star_mul U (K * A * N)]
  simp only [mul_assoc]

/-- Pure-state boundary Bogoliubov projector `R = K * P₀ * K^*` swept by the compact `K`-factor. -/
def boundaryProj (K P₀ : M) : M :=
  K * P₀ * star K

/-- Exact idempotency of `boundaryProj K P₀` when `star K * K = 1` and `P₀^2 = P₀`. -/
theorem boundaryProj_idempotent {K P₀ : M} (hK : star K * K = 1) (hP : P₀ * P₀ = P₀) :
    boundaryProj K P₀ * boundaryProj K P₀ = boundaryProj K P₀ := by
  dsimp only [boundaryProj]
  calc
    (K * P₀ * star K) * (K * P₀ * star K)
        = K * P₀ * (star K * K) * P₀ * star K := by simp only [mul_assoc]
    _ = K * P₀ * 1 * P₀ * star K := by rw [hK]
    _ = K * (P₀ * P₀) * star K := by simp only [mul_one, mul_assoc]
    _ = K * P₀ * star K := by rw [hP]

/-- Self-adjointness of `boundaryProj K P₀` when `star P₀ = P₀`. -/
theorem boundaryProj_selfAdjoint (K : M) {P₀ : M} (hP : star P₀ = P₀) :
    star (boundaryProj K P₀) = boundaryProj K P₀ := by
  dsimp only [boundaryProj]
  rw [star_mul, star_mul, star_star, hP, mul_assoc]

/-- Kato overlap operator `Υ(R₀, R) = (R₀ + R - 1)^2` evaluated directly on `K₀, K`. -/
def katoOverlapFromK (K₀ K P₀ : M) : M :=
  (boundaryProj K₀ P₀ + boundaryProj K P₀ - 1) *
    (boundaryProj K₀ P₀ + boundaryProj K P₀ - 1)

/-- Exact self-overlap identity `Υ(R, R) = (2 R - 1)^2 = 1` for a boundary projector. -/
theorem katoOverlapFromK_self {K P₀ : M} (_hK : K * star K = 1)
    (hK' : star K * K = 1) (hP : P₀ * P₀ = P₀) :
    katoOverlapFromK K K P₀ = 1 := by
  let R : M := boundaryProj K P₀
  have hR2 : R * R = R := boundaryProj_idempotent hK' hP
  dsimp only [katoOverlapFromK]
  show (R + R - 1) * (R + R - 1) = 1
  calc
    (R + R - 1) * (R + R - 1)
        = R * R + R * R + R * R + R * R - (R + R + R + R) + 1 := by noncomm_ring
    _ = R + R + R + R - (R + R + R + R) + 1 := by rw [hR2]
    _ = 1 := by abel

end PurificationAndBoundary

/-! ## Section 7: Non-Vacuity Witnesses -/

section NonVacuity

example :
    Matrix.trace (kanVel2x2 3 1 2 0) ^ 2 -
        Matrix.trace (kanVel2x2 3 1 2 0 * kanVel2x2 3 1 2 0) =
      2 * (3 : ℝ) ^ 2 - 2 * 1 ^ 2 - 2 * Real.exp (2 * 0) * 2 ^ 2 :=
  relVolAccel_kanVel2x2 3 1 2 0

example :
    Matrix.det (kanVel2x2 3 1 2 0) = 3 ^ 2 - 1 ^ 2 - Real.exp (2 * 0) * 2 ^ 2 :=
  det_kanVel2x2 3 1 2 0

example :
    modularOp ((2 : ℝ) • (5 : ℝ)) ((2 : ℝ)⁻¹ • (1 / 5 : ℝ)) 7 =
      modularOp (5 : ℝ) (1 / 5 : ℝ) 7 :=
  modularOp_weyl_invariant 5 (1 / 5) 7 (by norm_num)

example :
    katoOverlapFromK (-1 : ℝ) (-1 : ℝ) (1 : ℝ) = 1 :=
  katoOverlapFromK_self (by norm_num) (by norm_num) (by norm_num)

end NonVacuity

end InfoGeometry.OperatorAlgebra.KANOperatorDerivation
