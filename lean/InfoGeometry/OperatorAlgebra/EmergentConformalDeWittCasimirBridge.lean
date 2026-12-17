/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import Mathlib.Data.Matrix.Basic
import Mathlib.Basic.Real.Basic
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NoncommRing
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Emergent `(1, d, 1)` Nilpotent Chart, DeWitt Volume-Acceleration Split, and Casimir Laws

This module closes three cross-lane algebraic bridges in native Mathlib `v4.36.0`:

1. **`(1, d, 1)` Nilpotent Exponential Chart & Emergent Conformal Lightcone**:
   On an ambient Peirce split `ℝ × V × ℝ` equipped with any symmetric bilinear form `η` on `V`,
   the grade-`(-1)` shift operator `P_op η x (a, v, b) = (0, a • x, -η x v)` satisfies exact
   cubic nilpotency `P_op_cube_eq_zero`, commutativity `[P_x, P_y] = 0`, exact polynomial
   addition law `expNilp η x (expNilp η y u) = expNilp η (x + y) u`, and maps the origin ray
   `(1, 0, 0)` onto the isotropic Klein-quadric hypersurface `ambientQuad η (emergentPoint η x) (emergentPoint η x) = 0`,
   with two emergent points `x, y : V` orthogonal iff `x - y` lies on the causal lightcone
   `η (x - y) (x - y) = 0`.
2. **Arbitrary-Dimension (`n ≥ 2`) DeWitt Volume-Acceleration Lorentzian Signature Split**:
   On `Matrix (Fin n) (Fin n) ℝ`, the relative volume second variation
   `dewittVolAccel X := (Matrix.trace X) ^ 2 - Matrix.trace (X * X)` decomposes orthogonally along
   `X = δφ • 1 + X₀` (`Matrix.trace X₀ = 0`) into a timelike (`+`) Weyl volume ray of weight
   `n (n - 1) δφ² > 0` (`2 ≤ n`, `δφ ≠ 0`) minus the symmetric traceless shear form
   `Matrix.trace (X₀ * X₀) ≥ 0` (which vanishes iff `X₀ = 0`).
3. **Metriplectic Casimir Conservation**:
   For any cyclic trace `τ : A →+ ℝ` and observable `C : A` commuting with the density operator
   `R` (`R * C = C * R`), `τ (C * [R, Y]) = 0` for all `Y : A`, simultaneously establishing
   Casimir conservation under Euler–Arnold flow (`Y = H`), double-bracket dissipation (`Y = [R, S]`),
   and combined metriplectic evolution.
-/

namespace InfoGeometry.OperatorAlgebra.EmergentConformalDeWittCasimirBridge

section EmergentConformalChart

variable {V : Type*} [AddCommGroup V] [Module ℝ V]

/-- Ambient bilinear form on the `(1, d, 1)` Peirce split `ℝ × V × ℝ`:
    `(a₁, v₁, b₁) ⟪·⟫ (a₂, v₂, b₂) = a₁ b₂ + b₁ a₂ + η v₁ v₂`. -/
def ambientQuad (η : V →ₗ[ℝ] V →ₗ[ℝ] ℝ) (u w : ℝ × V × ℝ) : ℝ :=
  u.1 * w.2.2 + u.2.2 * w.1 + η u.2.1 w.2.1

/-- Grade-`(-1)` shift operator on `ℝ × V × ℝ` sending `(a, v, b)` to `(0, a • x, -η x v)`. -/
def P_op (η : V →ₗ[ℝ] V →ₗ[ℝ] ℝ) (x : V) (u : ℝ × V × ℝ) : ℝ × V × ℝ :=
  (0, u.1 • x, -η x u.2.1)

/-- Second iterate `P_op x (P_op y u) = (0, 0, -u.1 * η x y)`. -/
theorem P_op_comp (η : V →ₗ[ℝ] V →ₗ[ℝ] ℝ) (x y : V) (u : ℝ × V × ℝ) :
    P_op η x (P_op η y u) = (0, (0 : V), -(u.1 * η x y)) := by
  simp only [P_op, map_smul, smul_eq_mul, zero_smul]

/-- Exact cubic nilpotency `P_op³ = 0` (`n_+³ = 0` on `(1, d, 1)`). -/
theorem P_op_cube_eq_zero (η : V →ₗ[ℝ] V →ₗ[ℝ] ℝ) (x : V) (u : ℝ × V × ℝ) :
    P_op η x (P_op η x (P_op η x u)) = 0 := by
  simp only [P_op, map_smul, map_zero, zero_smul, neg_zero]
  rfl

/-- Commutativity of shift generators `[P_x, P_y] = 0` when `η` is symmetric. -/
theorem P_op_comm (η : V →ₗ[ℝ] V →ₗ[ℝ] ℝ) (hsym : ∀ v w : V, η v w = η w v)
    (x y : V) (u : ℝ × V × ℝ) :
    P_op η x (P_op η y u) = P_op η y (P_op η x u) := by
  rw [P_op_comp, P_op_comp, hsym x y]

/-- Exact finite-polynomial exponential `exp(P_x) u = u + P_x u + (1/2) P_x² u`. -/
noncomputable def expNilp (η : V →ₗ[ℝ] V →ₗ[ℝ] ℝ) (x : V) (u : ℝ × V × ℝ) : ℝ × V × ℝ :=
  u + P_op η x u + (1 / 2 : ℝ) • P_op η x (P_op η x u)

/-- Exact exponential homomorphism law `exp(P_x) (exp(P_y) u) = exp(P_{x+y}) u`. -/
theorem expNilp_add (η : V →ₗ[ℝ] V →ₗ[ℝ] ℝ) (hsym : ∀ v w : V, η v w = η w v)
    (x y : V) (u : ℝ × V × ℝ) :
    expNilp η x (expNilp η y u) = expNilp η (x + y) u := by
  ext
  · simp [expNilp, P_op]
  · simp only [expNilp, P_op, Prod.fst_add, Prod.snd_add, Prod.smul_mk, zero_smul,
      smul_zero, add_zero]
    rw [smul_add]
    abel
  · simp only [expNilp, P_op, Prod.fst_add, Prod.snd_add, Prod.smul_mk, smul_eq_mul,
      map_add, LinearMap.add_apply, map_smul, zero_smul, smul_zero, mul_zero, add_zero]
    rw [hsym x y]
    ring

/-- Emergent homogeneous Klein-quadric point `X(x) = exp(P_x)(1, 0, 0)`. -/
noncomputable def emergentPoint (η : V →ₗ[ℝ] V →ₗ[ℝ] ℝ) (x : V) : ℝ × V × ℝ :=
  expNilp η x (1, 0, 0)

theorem emergentPoint_eq (η : V →ₗ[ℝ] V →ₗ[ℝ] ℝ) (x : V) :
    emergentPoint η x = (1, x, -(1 / 2 : ℝ) * η x x) := by
  ext <;> simp [emergentPoint, expNilp, P_op]

/-- Every emergent chart point sits on the isotropic Klein quadric (`ambientQuad X X = 0`). -/
theorem emergentPoint_isotropic (η : V →ₗ[ℝ] V →ₗ[ℝ] ℝ) (x : V) :
    ambientQuad η (emergentPoint η x) (emergentPoint η x) = 0 := by
  rw [emergentPoint_eq]
  simp only [ambientQuad]
  ring

/-- Ambient pairing between two emergent points equals `-1/2` times the causal interval `η(x - y, x - y)`. -/
theorem emergentPoint_pairing_eq_neg_half_diff (η : V →ₗ[ℝ] V →ₗ[ℝ] ℝ)
    (hsym : ∀ v w : V, η v w = η w v) (x y : V) :
    ambientQuad η (emergentPoint η x) (emergentPoint η y) =
      -(1 / 2 : ℝ) * η (x - y) (x - y) := by
  rw [emergentPoint_eq, emergentPoint_eq]
  simp only [ambientQuad, map_sub, LinearMap.sub_apply]
  have hxy : η x y = η y x := hsym x y
  linarith

/-- **Causal Lightcone = Null Orthogonality Horizon**:
    `ambientQuad X(x) X(y) = 0` holds if and only if `η(x - y, x - y) = 0`. -/
theorem emergentPoint_orth_iff_lightcone (η : V →ₗ[ℝ] V →ₗ[ℝ] ℝ)
    (hsym : ∀ v w : V, η v w = η w v) (x y : V) :
    ambientQuad η (emergentPoint η x) (emergentPoint η y) = 0 ↔
      η (x - y) (x - y) = 0 := by
  rw [emergentPoint_pairing_eq_neg_half_diff η hsym x y]
  constructor
  · intro h; linarith
  · intro h; rw [h, mul_zero]

end EmergentConformalChart

section DeWittVolumeSignature

open Matrix

/-- Relative second variation of determinant volume `(Tr X)² - Tr(X²)` (negative DeWitt metric). -/
def dewittVolAccel {n : ℕ} (X : Matrix (Fin n) (Fin n) ℝ) : ℝ :=
  (Matrix.trace X) ^ 2 - Matrix.trace (X * X)

/-- **Orthogonal Weyl–Unimodular Signature Split**:
    For any `n : ℕ`, `δφ : ℝ`, and traceless `X₀` (`trace X₀ = 0`),
    `dewittVolAccel (δφ • 1 + X₀) = n (n - 1) δφ² - Tr(X₀²)`. -/
theorem dewittVolAccel_weyl_unimodular_split {n : ℕ} (δφ : ℝ)
    {X₀ : Matrix (Fin n) (Fin n) ℝ} (htr : Matrix.trace X₀ = 0) :
    dewittVolAccel (δφ • (1 : Matrix (Fin n) (Fin n) ℝ) + X₀) =
      (n : ℝ) * ((n : ℝ) - 1) * δφ ^ 2 - Matrix.trace (X₀ * X₀) := by
  have htr1 : Matrix.trace (1 : Matrix (Fin n) (Fin n) ℝ) = (n : ℝ) := by
    simp [Matrix.trace_one, Fintype.card_fin]
  have htrX : Matrix.trace (δφ • (1 : Matrix (Fin n) (Fin n) ℝ) + X₀) = (n : ℝ) * δφ := by
    rw [Matrix.trace_add, Matrix.trace_smul, smul_eq_mul, htr1, htr, add_zero, mul_comm]
  have hsq :
      (δφ • (1 : Matrix (Fin n) (Fin n) ℝ) + X₀) * (δφ • (1 : Matrix (Fin n) (Fin n) ℝ) + X₀) =
        (δφ ^ 2) • (1 : Matrix (Fin n) (Fin n) ℝ) + (2 * δφ) • X₀ + X₀ * X₀ := by
    have h11 :
        (δφ • (1 : Matrix (Fin n) (Fin n) ℝ)) * (δφ • (1 : Matrix (Fin n) (Fin n) ℝ)) =
          (δφ ^ 2) • (1 : Matrix (Fin n) (Fin n) ℝ) := by
      rw [smul_mul_assoc, mul_smul_comm, smul_smul, one_mul, ← pow_two]
    have h1X : (δφ • (1 : Matrix (Fin n) (Fin n) ℝ)) * X₀ = δφ • X₀ := by
      rw [smul_mul_assoc, one_mul]
    have hX1 : X₀ * (δφ • (1 : Matrix (Fin n) (Fin n) ℝ)) = δφ • X₀ := by
      rw [mul_smul_comm, mul_one]
    have h2 : δφ • X₀ + δφ • X₀ = (2 * δφ) • X₀ := by
      rw [← add_smul, ← two_mul]
    calc
      (δφ • (1 : Matrix (Fin n) (Fin n) ℝ) + X₀) *
          (δφ • (1 : Matrix (Fin n) (Fin n) ℝ) + X₀)
        = (δφ • (1 : Matrix (Fin n) (Fin n) ℝ)) * (δφ • (1 : Matrix (Fin n) (Fin n) ℝ)) +
            ((δφ • (1 : Matrix (Fin n) (Fin n) ℝ)) * X₀ +
              X₀ * (δφ • (1 : Matrix (Fin n) (Fin n) ℝ))) + X₀ * X₀ := by
            rw [add_mul, mul_add, mul_add]
            abel
      _ = (δφ ^ 2) • (1 : Matrix (Fin n) (Fin n) ℝ) + (2 * δφ) • X₀ + X₀ * X₀ := by
            rw [h11, h1X, hX1, h2]
  have htrSq :
      Matrix.trace
          ((δφ • (1 : Matrix (Fin n) (Fin n) ℝ) + X₀) *
            (δφ • (1 : Matrix (Fin n) (Fin n) ℝ) + X₀)) =
        (n : ℝ) * δφ ^ 2 + Matrix.trace (X₀ * X₀) := by
    rw [hsq, Matrix.trace_add, Matrix.trace_add, Matrix.trace_smul, Matrix.trace_smul,
      smul_eq_mul, smul_eq_mul, htr1, htr, mul_zero, add_zero, mul_comm (δφ ^ 2) (n : ℝ)]
  unfold dewittVolAccel
  rw [htrX, htrSq]
  ring

/-- Along the 1D Weyl volume ray `δφ • 1`, `dewittVolAccel` is strictly positive (`timelike`)
    whenever `2 ≤ n` and `δφ ≠ 0`. -/
theorem dewittVolAccel_weyl_ray_pos {n : ℕ} (hn : 2 ≤ n) {δφ : ℝ} (hφ : δφ ≠ 0) :
    0 < dewittVolAccel (δφ • (1 : Matrix (Fin n) (Fin n) ℝ)) := by
  have h0 : Matrix.trace (0 : Matrix (Fin n) (Fin n) ℝ) = 0 := Matrix.trace_zero (Fin n) ℝ
  have hs := dewittVolAccel_weyl_unimodular_split (n := n) δφ h0
  have h0mul : Matrix.trace ((0 : Matrix (Fin n) (Fin n) ℝ) * 0) = 0 := by
    rw [zero_mul]
    exact Matrix.trace_zero (Fin n) ℝ
  rw [add_zero, h0mul, sub_zero] at hs
  rw [hs]
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast lt_of_lt_of_le (by omega : 0 < 2) hn
  have hn1_pos : (0 : ℝ) < (n : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    linarith
  have hφ_pos : 0 < δφ ^ 2 := sq_pos_of_ne_zero hφ
  positivity

/-- For any symmetric matrix `X₀ᵀ = X₀`, `Tr(X₀²) = ∑ i, ∑ j, (X₀ i j)² ≥ 0`. -/
theorem trace_mul_self_eq_sum_sq_of_symm {n : ℕ} {X₀ : Matrix (Fin n) (Fin n) ℝ}
    (hsym : X₀ᵀ = X₀) :
    Matrix.trace (X₀ * X₀) = ∑ i : Fin n, ∑ j : Fin n, X₀ i j ^ 2 := by
  simp only [Matrix.trace, Matrix.diag_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Matrix.mul_apply]
  refine Finset.sum_congr rfl fun j _ => ?_
  have hij : X₀ j i = X₀ i j := by
    have := congrArg (fun M : Matrix (Fin n) (Fin n) ℝ => M i j) hsym
    simpa [Matrix.transpose_apply] using this
  rw [hij, sq]

/-- On traceless symmetric shears `X₀` (`X₀ᵀ = X₀`, `trace X₀ = 0`), `dewittVolAccel` is
    strictly non-positive (`spacelike`) and vanishes iff `X₀ = 0`. -/
theorem dewittVolAccel_traceless_symm_nonpos {n : ℕ} {X₀ : Matrix (Fin n) (Fin n) ℝ}
    (hsym : X₀ᵀ = X₀) (htr : Matrix.trace X₀ = 0) :
    dewittVolAccel X₀ ≤ 0 ∧ (dewittVolAccel X₀ = 0 ↔ X₀ = 0) := by
  unfold dewittVolAccel
  rw [htr, zero_pow (by decide : 2 ≠ 0), zero_sub, trace_mul_self_eq_sum_sq_of_symm hsym]
  have hsum : 0 ≤ ∑ i : Fin n, ∑ j : Fin n, X₀ i j ^ 2 :=
    Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
  refine ⟨neg_nonpos.mpr hsum, ?_⟩
  rw [neg_eq_zero]
  constructor
  · intro h
    have h1 :=
      (Finset.sum_eq_zero_iff_of_nonneg (s := Finset.univ)
        (f := fun i => ∑ j : Fin n, X₀ i j ^ 2)
        (fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _)).mp h
    ext i j
    have h2 :=
      (Finset.sum_eq_zero_iff_of_nonneg (s := Finset.univ)
        (f := fun j => X₀ i j ^ 2)
        (fun _ _ => sq_nonneg _)).mp (h1 i (Finset.mem_univ i))
    exact sq_eq_zero_iff.mp (h2 j (Finset.mem_univ j))
  · intro h
    subst h
    simp

end DeWittVolumeSignature

section MetriplecticCasimir

variable {A : Type*} [Ring A]

/-- Master cyclic-trace commutator annihilator: whenever `[R, C] = 0`,
    `τ (C * [R, Y]) = 0` for every `Y : A`. -/
theorem trace_casimir_mul_comm_eq_zero (τ : A →+ ℝ)
    (hcyc : ∀ x y : A, τ (x * y) = τ (y * x))
    {R C : A} (hcomm : R * C = C * R) (Y : A) :
    τ (C * (R * Y - Y * R)) = 0 := by
  rw [mul_sub, map_sub]
  have h1 : τ (C * (R * Y)) = τ (R * (C * Y)) := by
    rw [← mul_assoc, ← hcomm, mul_assoc]
  have h2 : τ (C * (Y * R)) = τ (R * (C * Y)) := by
    rw [← mul_assoc, hcyc (C * Y) R]
  rw [h1, h2, sub_self]

/-- Casimir conservation under Euler–Arnold unitary cranking `[R, H]`. -/
theorem casimir_eulerArnold_zero (τ : A →+ ℝ)
    (hcyc : ∀ x y : A, τ (x * y) = τ (y * x))
    {R C : A} (hcomm : R * C = C * R) (H : A) :
    τ (C * (R * H - H * R)) = 0 :=
  trace_casimir_mul_comm_eq_zero τ hcyc hcomm H

/-- Casimir conservation under double-bracket Quantum Navier–Stokes dissipation `[R, [R, S]]`. -/
theorem casimir_doubleBracket_zero (τ : A →+ ℝ)
    (hcyc : ∀ x y : A, τ (x * y) = τ (y * x))
    {R C : A} (hcomm : R * C = C * R) (S : A) :
    τ (C * (R * (R * S - S * R) - (R * S - S * R) * R)) = 0 :=
  trace_casimir_mul_comm_eq_zero τ hcyc hcomm (R * S - S * R)

/-- Joint Casimir conservation under full metriplectic relaxation `[R, H] + [R, [R, S]]`. -/
theorem casimir_metriplectic_conserved (τ : A →+ ℝ)
    (hcyc : ∀ x y : A, τ (x * y) = τ (y * x))
    {R C : A} (hcomm : R * C = C * R) (H S : A) :
    τ (C * ((R * H - H * R) + (R * (R * S - S * R) - (R * S - S * R) * R))) = 0 := by
  rw [mul_add, map_add, casimir_eulerArnold_zero τ hcyc hcomm H,
    casimir_doubleBracket_zero τ hcyc hcomm S, add_zero]

end MetriplecticCasimir

end InfoGeometry.OperatorAlgebra.EmergentConformalDeWittCasimirBridge
