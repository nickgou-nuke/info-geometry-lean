/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import InfoGeometry.Canonical.LoxodromicHorizonThreeProjectorFlow
set_option autoImplicit false

/-!
# Null-cone dilation laws on the 4D Minkowski carrier

Finite-dimensional, kernel-checked core of the null-cone carrier used by
"gravity from the null cone" (cf. arXiv:2611.34924): the pure loxodromic
boost `B(s) = loxodromicFlow s 1 0 = e^s P₁ + e^{-s} P₂ + P₀` preserves the
Minkowski quadratic form `Q` and scales the two null coordinates
`u = x₀ + x₃`, `v = x₀ - x₃` reciprocally. All statements are exact finite
real matrix/vector identities.
-/

open Matrix
open InfoGeometry.Canonical.LoxodromicHorizonThreeProjectorFlow

namespace InfoGeometry.Canonical.NullConeLoxodromicDilation

/-- Minkowski quadratic form `Q(x) = x₀² - x₁² - x₂² - x₃²` via `eta4`. -/
def Q (x : Fin 4 → ℝ) : ℝ := x ⬝ᵥ (eta4 *ᵥ x)

private theorem adj (M : Matrix (Fin 4) (Fin 4) ℝ) (x y : Fin 4 → ℝ) :
    (M *ᵥ x) ⬝ᵥ y = x ⬝ᵥ (Mᵀ *ᵥ y) := by
  rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, Matrix.transpose_transpose]

/-- The loxodromic boost preserves `Q` (equivalently, preserves `eta4`). -/
theorem Q_boost (s : ℝ) (x : Fin 4 → ℝ) :
    Q ((loxodromicFlow s 1 0) *ᵥ x) = Q x := by
  have h := loxodromicFlow_preserves_eta s 1 0
  simp only [Q]
  rw [adj, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, h]

/-- Componentwise action of the null projectors on a vector (components 0 and 3). -/
theorem P1_mulVec_0 (x : Fin 4 → ℝ) : (P1 *ᵥ x) 0 = (x 0 + x 3) / 2 := by
  simp [Matrix.mulVec_apply_eq_sum, Fin.sum_univ_four, P1, Matrix.of_apply]; ring
theorem P1_mulVec_3 (x : Fin 4 → ℝ) : (P1 *ᵥ x) 3 = (x 0 + x 3) / 2 := by
  simp [Matrix.mulVec_apply_eq_sum, Fin.sum_univ_four, P1, Matrix.of_apply]; ring
theorem P2_mulVec_0 (x : Fin 4 → ℝ) : (P2 *ᵥ x) 0 = (x 0 - x 3) / 2 := by
  simp [Matrix.mulVec_apply_eq_sum, Fin.sum_univ_four, P2, Matrix.of_apply]; ring
theorem P2_mulVec_3 (x : Fin 4 → ℝ) : (P2 *ᵥ x) 3 = -((x 0 - x 3) / 2) := by
  simp [Matrix.mulVec_apply_eq_sum, Fin.sum_univ_four, P2, Matrix.of_apply]; ring
theorem P0_mulVec_0 (x : Fin 4 → ℝ) : (P0 *ᵥ x) 0 = 0 := by
  simp [Matrix.mulVec_apply_eq_sum, Fin.sum_univ_four, P0, Matrix.of_apply]
theorem P0_mulVec_3 (x : Fin 4 → ℝ) : (P0 *ᵥ x) 3 = 0 := by
  simp [Matrix.mulVec_apply_eq_sum, Fin.sum_univ_four, P0, Matrix.of_apply]

/-- Pure-boost decomposition `B(s) = e^s P₁ + e^{-s} P₂ + P₀`. -/
theorem boost_eq (s : ℝ) :
    loxodromicFlow s 1 0 = Real.exp s • P1 + Real.exp (-s) • P2 + P0 := by
  simp [loxodromicFlow, one_mul, Real.cos_zero, Real.sin_zero]

/-- Outgoing null coordinate scales by `e^s`: `u(B(s)x) = e^s u(x)`. -/
theorem u_boost (s : ℝ) (x : Fin 4 → ℝ) :
    ((loxodromicFlow s 1 0) *ᵥ x) 0 + ((loxodromicFlow s 1 0) *ᵥ x) 3
      = Real.exp s * (x 0 + x 3) := by
  rw [boost_eq, Matrix.add_mulVec, Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.smul_mulVec]
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul,
    P1_mulVec_0, P1_mulVec_3, P2_mulVec_0, P2_mulVec_3, P0_mulVec_0, P0_mulVec_3]
  ring

/-- Ingoing null coordinate scales by `e^{-s}`: `v(B(s)x) = e^{-s} v(x)`. -/
theorem v_boost (s : ℝ) (x : Fin 4 → ℝ) :
    ((loxodromicFlow s 1 0) *ᵥ x) 0 - ((loxodromicFlow s 1 0) *ᵥ x) 3
      = Real.exp (-s) * (x 0 - x 3) := by
  rw [boost_eq, Matrix.add_mulVec, Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.smul_mulVec]
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul,
    P1_mulVec_0, P1_mulVec_3, P2_mulVec_0, P2_mulVec_3, P0_mulVec_0, P0_mulVec_3]
  ring

/-- Explicit form of `Q`. -/
@[simp] theorem Q_apply (x : Fin 4 → ℝ) :
    Q x = x 0 ^ 2 - x 1 ^ 2 - x 2 ^ 2 - x 3 ^ 2 := by
  simp [Q, eta4, Matrix.mulVec_apply_eq_sum, Fin.sum_univ_four, Matrix.of_apply, dotProduct]
  ring

/-- The null cone `{x | Q x = 0}` is invariant under the boost. -/
theorem nullCone_boost_invariant (s : ℝ) (x : Fin 4 → ℝ) (hQ : Q x = 0) :
    Q ((loxodromicFlow s 1 0) *ᵥ x) = 0 := by rw [Q_boost s x, hQ]

/-- The future null cone `{x | Q x = 0 ∧ x 0 > 0}` is invariant under the boost. -/
theorem futureNullCone_boost_invariant (s : ℝ) (x : Fin 4 → ℝ)
    (hQ : Q x = 0) (hx : 0 < x 0) :
    Q ((loxodromicFlow s 1 0) *ᵥ x) = 0 ∧ 0 < ((loxodromicFlow s 1 0) *ᵥ x) 0 := by
  refine ⟨nullCone_boost_invariant s x hQ, ?_⟩
  have hqq : x 0 ^ 2 - x 3 ^ 2 = x 1 ^ 2 + x 2 ^ 2 := by
    have h0 := hQ; simp only [Q_apply] at h0; linarith
  have hx3 : |x 3| ≤ x 0 := by
    rw [abs_le]
    have h2 : x 3 ^ 2 ≤ x 0 ^ 2 := by nlinarith
    constructor <;> nlinarith
  have hu : 0 ≤ x 0 + x 3 := by linarith [abs_le.mp hx3]
  have hv : 0 ≤ x 0 - x 3 := by linarith [abs_le.mp hx3]
  have hu' := u_boost s x
  have hv' := v_boost s x
  have hx0 : ((loxodromicFlow s 1 0) *ᵥ x) 0
      = (Real.exp s * (x 0 + x 3) + Real.exp (-s) * (x 0 - x 3)) / 2 := by
    have hsum : (((loxodromicFlow s 1 0) *ᵥ x) 0 + ((loxodromicFlow s 1 0) *ᵥ x) 3)
        + (((loxodromicFlow s 1 0) *ᵥ x) 0 - ((loxodromicFlow s 1 0) *ᵥ x) 3)
        = 2 * ((loxodromicFlow s 1 0) *ᵥ x) 0 := by ring
    rw [hu', hv'] at hsum
    linarith
  rw [hx0]
  have hes : 0 < Real.exp s := Real.exp_pos s
  have hes' : 0 < Real.exp (-s) := Real.exp_pos (-s)
  have hnum : 0 < Real.exp s * (x 0 + x 3) + Real.exp (-s) * (x 0 - x 3) := by
    rcases lt_or_eq_of_le hu with hu2 | hzero
    · have h1 := mul_pos hes hu2
      have h2 := mul_nonneg (le_of_lt hes') hv
      linarith
    · have hv2 : 0 < x 0 - x 3 := by linarith [hx, hzero]
      have h1 := mul_nonneg (le_of_lt hes) hu
      have h2 := mul_pos hes' hv2
      linarith
  linarith

end InfoGeometry.Canonical.NullConeLoxodromicDilation
