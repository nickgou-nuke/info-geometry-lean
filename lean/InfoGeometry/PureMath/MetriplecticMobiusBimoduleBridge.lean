/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/

/-
  InfoGeometry/PureMath/MetriplecticMobiusBimoduleBridge.lean

  Pure-mathematics formalization combining:
  1. Non-trivial metriplectic First Law, Casimir orthogonality, gradient
     orthogonality, and Second Law / Lyapunov production on the 4×4 real
     bicomplex block (`eta4`, `jPara`, `iOsc`, `aLox`) imported from
     `InfoGeometry.PureMath.BicomplexLoxodromicKreinBlock`.
  2. Exact `SL(2, ℂ)` trace-squared loxodromic criterion witnessed by
     `goldenLoxMat = !![i, 1; -1, 0]`: `det = 1`, `tr = i`, `tr² = -1 < 0`
     (refuting `‖tr‖ < 2` as an ellipticity test), with an explicit
     non-unit-modulus characteristic root `((1 + √5) / 2) * i`.
  3. Non-commutative `Sp₂(A)` holomorphic bimodule difference identity over
     any `StarRing A` (zero `sorry`, no `Z = star Z` assumption required):
       `(a W + b) R_W - (a Z + b) R_Z = L (W - Z) R_W`
     and `(Z c* + d*) a - (Z a* + b*) c = 1`.

  Zero sorry, zero custom axioms.
-/

import Mathlib.Data.Matrix.Basic
import Mathlib.Data.Matrix.Mul
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Data.Complex.Basic
import Mathlib.Data.Real.Sqrt
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NoncommRing
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import InfoGeometry.PureMath.BicomplexLoxodromicKreinBlock

set_option autoImplicit false

namespace InfoGeometry.PureMath.MetriplecticMobiusBimoduleBridge

open scoped Matrix
open InfoGeometry.PureMath.BicomplexLoxodromicKreinBlock

-- ============================================================================
-- Section 1: Non-Trivial Metriplectic First & Second Laws
-- ============================================================================

section MetriplecticLaws

/-- First Law: `H(z) = ½ ⟨z, η₄ z⟩` (`∇H = η₄ z`) is strictly conserved by `aLox γ ω`. -/
theorem metriplectic_energy_conserved (γ ω : ℝ) (z : Fin 4 → ℝ) :
    dotProduct (eta4 *ᵥ z) (aLox γ ω *ᵥ z) = 0 := by
  simp [dotProduct, Matrix.mulVec, Fin.sum_univ_four, eta4, jPara, iOsc, aLox]
  ring

/-- Casimir orthogonality: `S(z) = ½ ⟨z, jPara z⟩` (`∇S = jPara z`) is annihilated
    by the oscillatory generator `ω • iOsc` (`{S, H} = 0`). -/
theorem metriplectic_casimir_orthogonal (ω : ℝ) (z : Fin 4 → ℝ) :
    dotProduct (jPara *ᵥ z) ((ω • iOsc) *ᵥ z) = 0 := by
  simp [dotProduct, Matrix.mulVec, Fin.sum_univ_four, jPara, iOsc]
  ring

/-- The Euclidean gradients `∇H = η₄ z` and `∇S = jPara z` are everywhere orthogonal. -/
theorem metriplectic_gradient_orthogonal (z : Fin 4 → ℝ) :
    dotProduct (eta4 *ᵥ z) (jPara *ᵥ z) = 0 := by
  simp [dotProduct, Matrix.mulVec, Fin.sum_univ_four, eta4, jPara]
  ring

/-- Second Law / Lyapunov production identity:
    `⟨∇S(z), aLox γ ω z⟩ = γ ∑ i, z_i²`. -/
theorem metriplectic_lyapunov_production (γ ω : ℝ) (z : Fin 4 → ℝ) :
    dotProduct (jPara *ᵥ z) (aLox γ ω *ᵥ z) = γ * ∑ i : Fin 4, (z i) ^ 2 := by
  simp [dotProduct, Matrix.mulVec, Fin.sum_univ_four, jPara, iOsc, aLox]
  ring

/-- Monotonicity corollary: for `0 ≤ γ`, `⟨∇S(z), aLox γ ω z⟩ ≥ 0` everywhere on `ℝ⁴`. -/
theorem metriplectic_lyapunov_nonneg {γ : ℝ} (hγ : 0 ≤ γ) (ω : ℝ) (z : Fin 4 → ℝ) :
    0 ≤ dotProduct (jPara *ᵥ z) (aLox γ ω *ᵥ z) := by
  rw [metriplectic_lyapunov_production]
  exact mul_nonneg hγ (Finset.sum_nonneg fun i _ => sq_nonneg (z i))

end MetriplecticLaws

-- ============================================================================
-- Section 2: SL(2, ℂ) Trace-Squared Loxodromic Criterion
-- ============================================================================

section MobiusTraceSquared

/-- Concrete `SL(2, ℂ)` matrix with `tr = i` (`‖tr‖ = 1 < 2`) yet `tr² = -1 < 0`. -/
def goldenLoxMat : Matrix (Fin 2) (Fin 2) ℂ := !![Complex.I, 1; -1, 0]

theorem golden_lox_det_one : Matrix.det goldenLoxMat = 1 := by
  norm_num [goldenLoxMat, Matrix.det_fin_two]

theorem golden_lox_trace_eq_i : Matrix.trace goldenLoxMat = Complex.I := by
  simp [goldenLoxMat, Matrix.trace, Matrix.diag, Fin.sum_univ_two]

/-- The trace squared is strictly negative real (`-1`), placing `goldenLoxMat` in the
    loxodromic class despite `‖tr‖ = 1 < 2`. -/
theorem golden_lox_trace_sq_neg_one : (Matrix.trace goldenLoxMat) ^ 2 = -1 := by
  rw [golden_lox_trace_eq_i]
  simp [pow_two]

/-- The characteristic root `λ = ((1 + √5) / 2) * i` satisfies `λ² - tr·λ + det = 0`
    and has strictly super-unit modulus `(1 + √5) / 2 > 1`. -/
theorem golden_lox_eigenvalue_not_unit :
    let phi : ℝ := (1 + Real.sqrt 5) / 2
    let lam : ℂ := (phi : ℂ) * Complex.I
    lam ^ 2 - Matrix.trace goldenLoxMat * lam + Matrix.det goldenLoxMat = 0 ∧
    1 < phi := by
  intro phi lam
  rw [golden_lox_trace_eq_i, golden_lox_det_one]
  constructor
  · have hsq : Real.sqrt 5 ^ 2 = (5 : ℝ) := Real.sq_sqrt (by norm_num)
    have hphi : phi ^ 2 - phi - 1 = 0 := by
      dsimp [phi]
      nlinarith [hsq]
    have hphi_c : (phi : ℂ) ^ 2 - (phi : ℂ) - 1 = 0 := by
      exact_mod_cast hphi
    calc lam ^ 2 - Complex.I * lam + 1
        = -((phi : ℂ) ^ 2 - (phi : ℂ) - 1) := by
            dsimp [lam]
            ring_nf
            rw [Complex.I_sq]
            ring
      _ = 0 := by rw [hphi_c, neg_zero]
  · have hsqrt : (1 : ℝ) < Real.sqrt 5 := by
      have : (1 : ℝ) ^ 2 < 5 := by norm_num
      exact (Real.lt_sqrt (by norm_num)).mpr this
    dsimp [phi]
    linarith

/-- Closed T16 non-commutativity witness on `Matrix (Fin 2) (Fin 2) ℂ`. -/
theorem mat2_complex_noncomm :
    ∃ A B : Matrix (Fin 2) (Fin 2) ℂ, A * B ≠ B * A := by
  refine ⟨goldenLoxMat, !![1, 0; 0, -1], ?_⟩
  intro h
  have h01 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℂ => M 0 1) h
  norm_num [goldenLoxMat, Matrix.mul_apply, Fin.sum_univ_two] at h01

end MobiusTraceSquared

-- ============================================================================
-- Section 3: Non-Commutative Sp₂(A) Holomorphic Bimodule Identity
-- ============================================================================

section NoncommSymplecticBimodule

variable {A : Type*} [Ring A] [StarRing A]

/-- Applying `star` to `a* d - c* b = 1` yields `d* a - b* c = 1`. -/
theorem symplectic_star_ad_cb {a b c d : A}
    (h_ad_cb : star a * d - star c * b = 1) :
    star d * a - star b * c = 1 := by
  have h := congrArg star h_ad_cb
  simpa [star_sub, star_mul, star_star, star_one] using h

/-- Holomorphic left-cocycle identity: `(Z c* + d*) a - (Z a* + b*) c = 1`. -/
theorem holomorphic_bimodule_factor_identity {a b c d : A}
    (h_ca : star c * a = star a * c)
    (h_ad_cb : star a * d - star c * b = 1)
    (Z : A) :
    (Z * star c + star d) * a - (Z * star a + star b) * c = 1 := by
  have h_da_bc : star d * a - star b * c = 1 := symplectic_star_ad_cb h_ad_cb
  calc (Z * star c + star d) * a - (Z * star a + star b) * c
      = Z * (star c * a - star a * c) + (star d * a - star b * c) := by noncomm_ring
    _ = Z * 0 + 1 := by rw [sub_eq_zero.mpr h_ca, h_da_bc]
    _ = 1 := by noncomm_ring

/-- Fundamental two-point non-commutative `Sp₂(A)` Möbius numerator identity:
    `(Z c* + d*)(a W + b) - (Z a* + b*)(c W + d) = W - Z`. -/
theorem noncomm_mobius_difference_identity {a b c d : A}
    (h_ca : star c * a = star a * c)
    (h_db : star d * b = star b * d)
    (h_ad_cb : star a * d - star c * b = 1)
    (Z W : A) :
    (Z * star c + star d) * (a * W + b) - (Z * star a + star b) * (c * W + d) = W - Z := by
  have h_da_bc : star d * a - star b * c = 1 := symplectic_star_ad_cb h_ad_cb
  have h_cb_ad : star c * b - star a * d = -1 := by
    calc star c * b - star a * d = -(star a * d - star c * b) := by noncomm_ring
      _ = -1 := by rw [h_ad_cb]
  calc (Z * star c + star d) * (a * W + b) - (Z * star a + star b) * (c * W + d)
      = Z * (star c * a - star a * c) * W + (star d * a - star b * c) * W +
        Z * (star c * b - star a * d) + (star d * b - star b * d) := by noncomm_ring
    _ = Z * 0 * W + 1 * W + Z * (-1) + 0 := by
          rw [sub_eq_zero.mpr h_ca, h_da_bc, h_cb_ad, sub_eq_zero.mpr h_db]
    _ = W - Z := by noncomm_ring

/-- Exact holomorphic bimodule cocycle difference formula over any `StarRing A`
    (without assuming `Z = star Z`):
      `w' - z' = L * (W - Z) * R_W`. -/
theorem noncomm_mobius_cocycle_quotient {a b c d Z W R_Z R_W L : A}
    (h_ca : star c * a = star a * c)
    (h_db : star d * b = star b * d)
    (h_ad_cb : star a * d - star c * b = 1)
    (hRZ : (c * Z + d) * R_Z = 1)
    (hRW : (c * W + d) * R_W = 1)
    (hL : L * (Z * star c + star d) = 1) :
    (a * W + b) * R_W - (a * Z + b) * R_Z = L * (W - Z) * R_W := by
  let z' : A := (a * Z + b) * R_Z
  have h_self : (Z * star c + star d) * (a * Z + b) = (Z * star a + star b) * (c * Z + d) := by
    have h0 := noncomm_mobius_difference_identity h_ca h_db h_ad_cb Z Z
    rw [sub_self] at h0
    exact sub_eq_zero.mp h0
  have h_left_z : (Z * star c + star d) * z' = Z * star a + star b := by
    calc (Z * star c + star d) * ((a * Z + b) * R_Z)
        = ((Z * star c + star d) * (a * Z + b)) * R_Z := by rw [mul_assoc]
      _ = ((Z * star a + star b) * (c * Z + d)) * R_Z := by rw [h_self]
      _ = (Z * star a + star b) * ((c * Z + d) * R_Z) := by rw [mul_assoc]
      _ = (Z * star a + star b) * 1 := by rw [hRZ]
      _ = Z * star a + star b := mul_one _
  have h_diff := noncomm_mobius_difference_identity h_ca h_db h_ad_cb Z W
  rw [← h_left_z] at h_diff
  have h_mul := congrArg (fun X : A => L * X * R_W) h_diff
  calc (a * W + b) * R_W - z'
      = (L * (Z * star c + star d)) * ((a * W + b) * R_W) -
        (L * (Z * star c + star d)) * (z' * ((c * W + d) * R_W)) := by
          rw [hL, one_mul, one_mul, hRW, mul_one]
    _ = L * ((Z * star c + star d) * (a * W + b) - (Z * star c + star d) * z' * (c * W + d)) * R_W := by
          noncomm_ring
    _ = L * (W - Z) * R_W := h_mul

end NoncommSymplecticBimodule

#print axioms metriplectic_energy_conserved
#print axioms metriplectic_casimir_orthogonal
#print axioms metriplectic_gradient_orthogonal
#print axioms metriplectic_lyapunov_production
#print axioms metriplectic_lyapunov_nonneg
#print axioms golden_lox_det_one
#print axioms golden_lox_trace_eq_i
#print axioms golden_lox_trace_sq_neg_one
#print axioms golden_lox_eigenvalue_not_unit
#print axioms mat2_complex_noncomm
#print axioms symplectic_star_ad_cb
#print axioms holomorphic_bimodule_factor_identity
#print axioms noncomm_mobius_difference_identity
#print axioms noncomm_mobius_cocycle_quotient

end InfoGeometry.PureMath.MetriplecticMobiusBimoduleBridge
