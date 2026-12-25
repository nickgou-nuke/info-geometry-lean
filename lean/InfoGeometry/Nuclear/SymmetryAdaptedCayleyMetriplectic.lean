/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import InfoGeometry.OperatorAlgebra.MatrixCayleyGeometry
import InfoGeometry.Physics.FiniteMetriplecticDynamics
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Basic.Real.Basic
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Tactic.NoncommRing
import Mathlib.Tactic.Ring

/-!
# Symmetry-Adapted Cayley-Retracted Metriplectic Dynamics on O(2N)/U(N)

Formalizes the real Krein–Majorana Grassmannian Cayley retraction update used in
Stage 1 HFB/RHB metriplectic geodesic cooling:
- Skew-symmetric generator `Ω := ηH • (J_R * H) + ηS • [R, gradS]`.
- Cayley retraction `U := (1 - Ω) * (1 + Ω)⁻¹` and update `R' := U * R * U⁻¹`.
- Exact symmetry preservation (`[P, R'] = 0`, `R'ᵀ = R'`, `(R')² = R'`).
- Exact noncommutative double-commutator dissipation identity
  `Tr(gradS * [R, [R, gradS]]) = Tr([R, gradS]ᵀ * [R, gradS]) ≥ 0`
  and the exact resolvent-dressed first-order tangent identity.

Reuses `InfoGeometry.OperatorAlgebra.MatrixCayleyGeometry` and
`InfoGeometry.Physics.FiniteMetriplecticDynamics`.
-/

noncomputable section

namespace InfoGeometry.Nuclear.SymmetryAdaptedCayleyMetriplectic

open Matrix
open InfoGeometry.Physics

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- Skew-symmetric metriplectic Cayley generator
`Ω := ηH • (J_R * H) + ηS • (R * gradS - gradS * R)`. -/
def cayleyGenerator (ηH ηS : ℝ) (J_R R H gradS : Matrix n n ℝ) : Matrix n n ℝ :=
  ηH • (J_R * H) + ηS • (R * gradS - gradS * R)

/-- Real matrix Cayley transform `(1 - Ω) * (1 + Ω)⁻¹`. -/
def cayleyReal (Ω : Matrix n n ℝ) : Matrix n n ℝ :=
  (1 - Ω) * (1 + Ω)⁻¹

/-- Cayley-retracted Grassmannian update `U * R * U⁻¹` where `U = cayleyReal Ω`
and `U⁻¹ = cayleyReal (-Ω)`. -/
def cayleyUpdate (R Ω : Matrix n n ℝ) : Matrix n n ℝ :=
  cayleyReal Ω * R * cayleyReal (-Ω)

theorem cayleyReal_eq_invOf (Ω : Matrix n n ℝ) [Invertible (1 + Ω)] :
    cayleyReal Ω = (1 - Ω) * ⅟(1 + Ω) := by
  rw [Matrix.invOf_eq_nonsing_inv]
  rfl

theorem cayleyReal_neg_eq_invOf (Ω : Matrix n n ℝ) [Invertible (1 - Ω)] :
    cayleyReal (-Ω) = (1 + Ω) * ⅟(1 - Ω) := by
  simp only [cayleyReal, sub_neg_eq_add, ← sub_eq_add_neg, ← Matrix.invOf_eq_nonsing_inv]

theorem commute_one_sub_one_add_real (Ω : Matrix n n ℝ) :
    Commute (1 - Ω) (1 + Ω) := by
  change (1 - Ω) * (1 + Ω) = (1 + Ω) * (1 - Ω)
  noncomm_ring

theorem commute_one_add_invOf_one_sub (Ω : Matrix n n ℝ) [Invertible (1 - Ω)] :
    Commute (1 + Ω) (⅟(1 - Ω)) :=
  (commute_one_sub_one_add_real Ω).symm.invOf_right

/-- Any real skew-symmetric matrix `Ωᵀ = -Ω` has invertible `1 - Ω` and `1 + Ω`. -/
theorem isUnit_one_sub_and_one_add_of_skew {Ω : Matrix n n ℝ} (hΩ : Ωᵀ = -Ω) :
    IsUnit (1 - Ω) ∧ IsUnit (1 + Ω) := by
  have hpsd : (Ωᵀ * Ω).PosSemidef := by
    simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using
      Matrix.posSemidef_conjTranspose_mul_self Ω
  have hg : (1 + Ωᵀ * Ω).PosDef := Matrix.PosDef.one.add_posSemidef hpsd
  have he : (1 - Ω) * (1 + Ω) = 1 + Ωᵀ * Ω := by
    rw [hΩ]
    noncomm_ring
  apply (commute_one_sub_one_add_real Ω).isUnit_mul_iff.mp
  rw [he]
  exact hg.isUnit

omit [DecidableEq n] in
/-- The metriplectic Cayley generator `ηH • (J_R * H) + ηS • [R, gradS]` is skew-symmetric
when `R, H, gradS` are symmetric and `J_R` is skew-symmetric commuting with `H`. -/
theorem cayleyGenerator_skew (ηH ηS : ℝ) {J_R R H gradS : Matrix n n ℝ}
    (hJ : J_Rᵀ = -J_R) (hR : Rᵀ = R) (hH : Hᵀ = H) (hS : gradSᵀ = gradS)
    (hJH : J_R * H = H * J_R) :
    (cayleyGenerator ηH ηS J_R R H gradS)ᵀ = -(cayleyGenerator ηH ηS J_R R H gradS) := by
  unfold cayleyGenerator
  simp only [Matrix.transpose_add, Matrix.transpose_smul, Matrix.transpose_sub,
    Matrix.transpose_mul, hJ, hR, hH, hS, Matrix.neg_mul, hJH]
  ext i j
  simp [sub_eq_add_neg]
  ring

/-- The Cayley transform of a real skew-symmetric matrix is orthogonal (`Uᵀ = U⁻¹`). -/
theorem cayleyReal_transpose_of_skew {Ω : Matrix n n ℝ}
    [Invertible (1 + Ω)] [Invertible (1 - Ω)] (hΩ : Ωᵀ = -Ω) :
    (cayleyReal Ω)ᵀ = cayleyReal (-Ω) := by
  have hinv : (⅟(1 + Ω))ᵀ = ⅟(1 - Ω) := by
    have hmul : (⅟(1 + Ω))ᵀ * (1 - Ω) = 1 := by
      have h1 := congrArg Matrix.transpose (mul_invOf_self (1 + Ω))
      rw [Matrix.transpose_mul, Matrix.transpose_one, Matrix.transpose_add,
        Matrix.transpose_one, hΩ, ← sub_eq_add_neg] at h1
      exact h1
    calc
      (⅟(1 + Ω))ᵀ = ((⅟(1 + Ω))ᵀ * (1 - Ω)) * ⅟(1 - Ω) := by
        rw [mul_assoc, mul_invOf_self, mul_one]
      _ = ⅟(1 - Ω) := by rw [hmul, one_mul]
  rw [cayleyReal_eq_invOf, cayleyReal_neg_eq_invOf, Matrix.transpose_mul, hinv,
    Matrix.transpose_sub, Matrix.transpose_one, hΩ, sub_neg_eq_add]
  exact (commute_one_add_invOf_one_sub Ω).eq.symm

theorem cayleyReal_neg_transpose_of_skew {Ω : Matrix n n ℝ}
    [Invertible (1 + Ω)] [Invertible (1 - Ω)] (hΩ : Ωᵀ = -Ω) :
    (cayleyReal (-Ω))ᵀ = cayleyReal Ω := by
  have h := congrArg Matrix.transpose (cayleyReal_transpose_of_skew hΩ)
  simpa [Matrix.transpose_transpose] using h.symm

theorem cayleyReal_mul_cayleyReal_neg (Ω : Matrix n n ℝ)
    [Invertible (1 + Ω)] [Invertible (1 - Ω)] :
    cayleyReal Ω * cayleyReal (-Ω) = 1 := by
  rw [cayleyReal_eq_invOf, cayleyReal_neg_eq_invOf]
  calc
    (1 - Ω) * ⅟(1 + Ω) * ((1 + Ω) * ⅟(1 - Ω))
        = (1 - Ω) * (⅟(1 + Ω) * (1 + Ω)) * ⅟(1 - Ω) := by simp only [mul_assoc]
    _ = 1 := by rw [invOf_mul_self, mul_one, mul_invOf_self]

theorem cayleyReal_neg_mul_cayleyReal (Ω : Matrix n n ℝ)
    [Invertible (1 + Ω)] [Invertible (1 - Ω)] :
    cayleyReal (-Ω) * cayleyReal Ω = 1 := by
  rw [cayleyReal_eq_invOf Ω, cayleyReal_neg_eq_invOf Ω]
  calc
    (1 + Ω) * ⅟(1 - Ω) * ((1 - Ω) * ⅟(1 + Ω))
        = (1 + Ω) * (⅟(1 - Ω) * (1 - Ω)) * ⅟(1 + Ω) := by simp only [mul_assoc]
    _ = 1 := by rw [invOf_mul_self, mul_one, mul_invOf_self]

theorem commute_cayleyReal_of_commute {P Ω : Matrix n n ℝ} [Invertible (1 + Ω)]
    (hPΩ : P * Ω = Ω * P) :
    P * cayleyReal Ω = cayleyReal Ω * P := by
  rw [cayleyReal_eq_invOf]
  have hSub : Commute P (1 - Ω) := by
    change P * (1 - Ω) = (1 - Ω) * P
    simp only [mul_sub, sub_mul, mul_one, one_mul, hPΩ]
  have hAdd : Commute P (1 + Ω) := by
    change P * (1 + Ω) = (1 + Ω) * P
    simp only [mul_add, add_mul, mul_one, one_mul, hPΩ]
  exact (hSub.mul_right hAdd.invOf_right).eq

theorem commute_cayleyReal_neg_of_commute {P Ω : Matrix n n ℝ} [Invertible (1 - Ω)]
    (hPΩ : P * Ω = Ω * P) :
    P * cayleyReal (-Ω) = cayleyReal (-Ω) * P := by
  rw [cayleyReal_neg_eq_invOf]
  have hAdd : Commute P (1 + Ω) := by
    change P * (1 + Ω) = (1 + Ω) * P
    simp only [mul_add, add_mul, mul_one, one_mul, hPΩ]
  have hSub : Commute P (1 - Ω) := by
    change P * (1 - Ω) = (1 - Ω) * P
    simp only [mul_sub, sub_mul, mul_one, one_mul, hPΩ]
  exact (hAdd.mul_right hSub.invOf_right).eq

omit [DecidableEq n] in
theorem cayleyGenerator_commute (ηH ηS : ℝ) {P J_R R H gradS : Matrix n n ℝ}
    (hPJ : P * J_R = J_R * P) (hPR : P * R = R * P)
    (hPH : P * H = H * P) (hPS : P * gradS = gradS * P) :
    P * cayleyGenerator ηH ηS J_R R H gradS =
      cayleyGenerator ηH ηS J_R R H gradS * P := by
  unfold cayleyGenerator
  simp only [mul_add, add_mul, mul_smul_comm, smul_mul_assoc, mul_sub, sub_mul]
  have hJH : P * (J_R * H) = (J_R * H) * P := by
    calc
      P * (J_R * H) = (P * J_R) * H := by rw [mul_assoc]
      _ = (J_R * P) * H := by rw [hPJ]
      _ = J_R * (P * H) := by rw [mul_assoc]
      _ = J_R * (H * P) := by rw [hPH]
      _ = (J_R * H) * P := by rw [mul_assoc]
  have hRS : P * (R * gradS) = (R * gradS) * P := by
    calc
      P * (R * gradS) = (P * R) * gradS := by rw [mul_assoc]
      _ = (R * P) * gradS := by rw [hPR]
      _ = R * (P * gradS) := by rw [mul_assoc]
      _ = R * (gradS * P) := by rw [hPS]
      _ = (R * gradS) * P := by rw [mul_assoc]
  have hSR : P * (gradS * R) = (gradS * R) * P := by
    calc
      P * (gradS * R) = (P * gradS) * R := by rw [mul_assoc]
      _ = (gradS * P) * R := by rw [hPS]
      _ = gradS * (P * R) := by rw [mul_assoc]
      _ = gradS * (R * P) := by rw [hPR]
      _ = (gradS * R) * P := by rw [mul_assoc]
  rw [hJH, hRS, hSR]

/-- Any symmetry `P` commuting with `R` and `Ω` commutes with `cayleyUpdate R Ω`. -/
theorem cayley_update_commute_of_commute {P R Ω : Matrix n n ℝ}
    [Invertible (1 + Ω)] [Invertible (1 - Ω)]
    (hPR : P * R = R * P) (hPΩ : P * Ω = Ω * P) :
    P * cayleyUpdate R Ω = cayleyUpdate R Ω * P := by
  have hU := commute_cayleyReal_of_commute hPΩ
  have hV := commute_cayleyReal_neg_of_commute hPΩ
  unfold cayleyUpdate
  calc
    P * (cayleyReal Ω * R * cayleyReal (-Ω))
        = (P * cayleyReal Ω) * R * cayleyReal (-Ω) := by simp only [mul_assoc]
    _ = (cayleyReal Ω * P) * R * cayleyReal (-Ω) := by rw [hU]
    _ = cayleyReal Ω * (P * R) * cayleyReal (-Ω) := by simp only [mul_assoc]
    _ = cayleyReal Ω * (R * P) * cayleyReal (-Ω) := by rw [hPR]
    _ = cayleyReal Ω * R * (P * cayleyReal (-Ω)) := by simp only [mul_assoc]
    _ = cayleyReal Ω * R * (cayleyReal (-Ω) * P) := by rw [hV]
    _ = (cayleyReal Ω * R * cayleyReal (-Ω)) * P := by simp only [mul_assoc]

/-- The Cayley update preserves transpose symmetry when `Rᵀ = R` and `Ωᵀ = -Ω`. -/
theorem cayley_update_transpose {R Ω : Matrix n n ℝ}
    [Invertible (1 + Ω)] [Invertible (1 - Ω)]
    (hR : Rᵀ = R) (hΩ : Ωᵀ = -Ω) :
    (cayleyUpdate R Ω)ᵀ = cayleyUpdate R Ω := by
  have hUt : (cayleyReal Ω)ᵀ = cayleyReal (-Ω) := cayleyReal_transpose_of_skew hΩ
  have hVt : (cayleyReal (-Ω))ᵀ = cayleyReal Ω := cayleyReal_neg_transpose_of_skew hΩ
  unfold cayleyUpdate
  rw [Matrix.transpose_mul, Matrix.transpose_mul, hVt, hR, hUt, mul_assoc]

/-- The Cayley update preserves idempotency (`R^2 = R`). -/
theorem cayley_update_idempotent {R Ω : Matrix n n ℝ}
    [Invertible (1 + Ω)] [Invertible (1 - Ω)]
    (hR2 : R ^ 2 = R) :
    (cayleyUpdate R Ω) ^ 2 = cayleyUpdate R Ω := by
  have hRR : R * R = R := by simpa [pow_two] using hR2
  rw [pow_two]
  unfold cayleyUpdate
  calc
    (cayleyReal Ω * R * cayleyReal (-Ω)) * (cayleyReal Ω * R * cayleyReal (-Ω))
        = cayleyReal Ω * R * (cayleyReal (-Ω) * cayleyReal Ω) * R * cayleyReal (-Ω) := by
          simp only [mul_assoc]
    _ = cayleyReal Ω * (R * R) * cayleyReal (-Ω) := by
          rw [cayleyReal_neg_mul_cayleyReal, mul_one, mul_assoc (cayleyReal Ω) R R]
    _ = cayleyReal Ω * R * cayleyReal (-Ω) := by rw [hRR]

/-- **Main Symmetry-Preservation Law (L1)**:
For the metriplectic Cayley generator `Ω := cayleyGenerator ηH ηS J_R R H gradS`,
the Cayley-retracted update preserves:
1. Commutation with every symmetry `P` (parity / $D_2$ signature) commuting with `J_R, R, H, gradS`;
2. Transpose symmetry `(cayleyUpdate R Ω)ᵀ = cayleyUpdate R Ω`;
3. Grassmannian idempotency `(cayleyUpdate R Ω)^2 = cayleyUpdate R Ω`. -/
theorem cayley_update_preserves_symmetry (ηH ηS : ℝ)
    {P J_R R H gradS : Matrix n n ℝ}
    [Invertible (1 + cayleyGenerator ηH ηS J_R R H gradS)]
    [Invertible (1 - cayleyGenerator ηH ηS J_R R H gradS)]
    (hPR : P * R = R * P) (hPH : P * H = H * P)
    (hPS : P * gradS = gradS * P) (hPJ : P * J_R = J_R * P)
    (hR : Rᵀ = R) (hH : Hᵀ = H) (hS : gradSᵀ = gradS)
    (hJ : J_Rᵀ = -J_R) (hJH : J_R * H = H * J_R)
    (hR2 : R ^ 2 = R) :
    P * cayleyUpdate R (cayleyGenerator ηH ηS J_R R H gradS) =
        cayleyUpdate R (cayleyGenerator ηH ηS J_R R H gradS) * P ∧
      (cayleyUpdate R (cayleyGenerator ηH ηS J_R R H gradS))ᵀ =
        cayleyUpdate R (cayleyGenerator ηH ηS J_R R H gradS) ∧
      (cayleyUpdate R (cayleyGenerator ηH ηS J_R R H gradS)) ^ 2 =
        cayleyUpdate R (cayleyGenerator ηH ηS J_R R H gradS) := by
  refine ⟨?_, ?_, ?_⟩
  · exact cayley_update_commute_of_commute hPR
      (cayleyGenerator_commute ηH ηS hPJ hPR hPH hPS)
  · exact cayley_update_transpose hR
      (cayleyGenerator_skew ηH ηS hJ hR hH hS hJH)
  · exact cayley_update_idempotent hR2

omit [DecidableEq n] in
/-- Exact noncommutative double-commutator entropy production identity:
`Tr(gradS * [R, [R, gradS]]) = Tr([R, gradS]ᵀ * [R, gradS])`. -/
theorem double_commutator_entropy_eq_trace_sq {R gradS : Matrix n n ℝ}
    (hR : Rᵀ = R) (hS : gradSᵀ = gradS) :
    Matrix.trace (gradS * (R * (R * gradS - gradS * R) - (R * gradS - gradS * R) * R)) =
      Matrix.trace ((R * gradS - gradS * R)ᵀ * (R * gradS - gradS * R)) := by
  set C : Matrix n n ℝ := R * gradS - gradS * R
  have hCt : Cᵀ = -C := by
    simp only [C, Matrix.transpose_sub, Matrix.transpose_mul, hR, hS]
    noncomm_ring
  have hcyc : Matrix.trace (gradS * (C * R)) = Matrix.trace (R * gradS * C) := by
    simpa [mul_assoc] using Matrix.trace_mul_cycle gradS C R
  calc
    Matrix.trace (gradS * (R * C - C * R))
        = Matrix.trace (gradS * R * C - gradS * (C * R)) := by
          congr 1
          noncomm_ring
    _ = Matrix.trace (gradS * R * C) - Matrix.trace (gradS * (C * R)) := by
          rw [Matrix.trace_sub]
    _ = Matrix.trace (gradS * R * C) - Matrix.trace (R * gradS * C) := by rw [hcyc]
    _ = Matrix.trace (gradS * R * C - R * gradS * C) := by rw [← Matrix.trace_sub]
    _ = Matrix.trace ((-C) * C) := by
          congr 1
          simp only [C]
          noncomm_ring
    _ = Matrix.trace (Cᵀ * C) := by rw [hCt]

omit [DecidableEq n] in
/-- Non-negativity of the double-commutator entropy production:
`Tr(gradS * [R, [R, gradS]]) ≥ 0` for symmetric `R, gradS`. -/
theorem double_commutator_entropy_nonneg {R gradS : Matrix n n ℝ}
    (hR : Rᵀ = R) (hS : gradSᵀ = gradS) :
    0 ≤ Matrix.trace (gradS * (R * (R * gradS - gradS * R) - (R * gradS - gradS * R) * R)) := by
  rw [double_commutator_entropy_eq_trace_sq hR hS]
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.transpose_apply]
  exact Finset.sum_nonneg fun i _ =>
    Finset.sum_nonneg fun j _ => mul_self_nonneg _

omit [DecidableEq n] in
/-- Pure algebraic double-commutator tangent sign identity:
`-([R, gradS] * R - R * [R, gradS]) = [R, [R, gradS]]`. -/
theorem double_commutator_tangent_identity (R gradS : Matrix n n ℝ) :
    -((R * gradS - gradS * R) * R - R * (R * gradS - gradS * R)) =
      R * (R * gradS - gradS * R) - (R * gradS - gradS * R) * R := by
  noncomm_ring

/-- Exact resolvent-dressed first-order tangent identity for the Cayley update:
`(1 + Ω) * (cayleyUpdate R Ω - R) * (1 - Ω) = -(2 : ℝ) • (Ω * R - R * Ω)`. -/
theorem cayley_update_resolvent_tangent (R Ω : Matrix n n ℝ)
    [Invertible (1 + Ω)] [Invertible (1 - Ω)] :
    (1 + Ω) * (cayleyUpdate R Ω - R) * (1 - Ω) = -(2 : ℝ) • (Ω * R - R * Ω) := by
  unfold cayleyUpdate
  rw [cayleyReal_eq_invOf, cayleyReal_neg_eq_invOf]
  have hL : (1 + Ω) * ((1 - Ω) * ⅟(1 + Ω)) = 1 - Ω := by
    calc
      (1 + Ω) * ((1 - Ω) * ⅟(1 + Ω))
          = ((1 + Ω) * (1 - Ω)) * ⅟(1 + Ω) := by rw [mul_assoc]
      _ = ((1 - Ω) * (1 + Ω)) * ⅟(1 + Ω) := by
            rw [(commute_one_sub_one_add_real Ω).eq]
      _ = (1 - Ω) * ((1 + Ω) * ⅟(1 + Ω)) := by rw [mul_assoc]
      _ = 1 - Ω := by rw [mul_invOf_self, mul_one]
  have hR : ((1 + Ω) * ⅟(1 - Ω)) * (1 - Ω) = 1 + Ω := by
    rw [mul_assoc, invOf_mul_self, mul_one]
  calc
    (1 + Ω) * ((1 - Ω) * ⅟(1 + Ω) * R * ((1 + Ω) * ⅟(1 - Ω)) - R) * (1 - Ω)
        = (1 + Ω) * ((1 - Ω) * ⅟(1 + Ω)) * R * (((1 + Ω) * ⅟(1 - Ω)) * (1 - Ω)) -
            (1 + Ω) * R * (1 - Ω) := by noncomm_ring
    _ = (1 - Ω) * R * (1 + Ω) - (1 + Ω) * R * (1 - Ω) := by rw [hL, hR]
    _ = -(2 : ℝ) • (Ω * R - R * Ω) := by
          rw [neg_smul, two_smul]
          noncomm_ring

/-- Exact first-order tangent expansion of the metriplectic Cayley update with
`Ω := cayleyGenerator ηH ηS J_R R H gradS`:
`cayleyUpdate R Ω - R = ⅟(1 + Ω) * (-(2 * ηH) • [J_R * H, R] + (2 * ηS) • [R, [R, gradS]]) * ⅟(1 - Ω)`. -/
theorem cayley_update_first_order_tangent_identity (ηH ηS : ℝ)
    (J_R R H gradS : Matrix n n ℝ)
    [Invertible (1 + cayleyGenerator ηH ηS J_R R H gradS)]
    [Invertible (1 - cayleyGenerator ηH ηS J_R R H gradS)] :
    cayleyUpdate R (cayleyGenerator ηH ηS J_R R H gradS) - R =
      ⅟(1 + cayleyGenerator ηH ηS J_R R H gradS) *
        (-(2 * ηH) • ((J_R * H) * R - R * (J_R * H)) +
          (2 * ηS) • (R * (R * gradS - gradS * R) - (R * gradS - gradS * R) * R)) *
        ⅟(1 - cayleyGenerator ηH ηS J_R R H gradS) := by
  have hres := cayley_update_resolvent_tangent R (cayleyGenerator ηH ηS J_R R H gradS)
  have hbracket :
      -(2 : ℝ) • (cayleyGenerator ηH ηS J_R R H gradS * R -
          R * cayleyGenerator ηH ηS J_R R H gradS) =
        -(2 * ηH) • ((J_R * H) * R - R * (J_R * H)) +
          (2 * ηS) • (R * (R * gradS - gradS * R) - (R * gradS - gradS * R) * R) := by
    simp only [cayleyGenerator, add_mul, mul_add, smul_mul_assoc, mul_smul_comm]
    ext i j
    simp [sub_eq_add_neg]
    ring
  calc
    cayleyUpdate R (cayleyGenerator ηH ηS J_R R H gradS) - R
        = ⅟(1 + cayleyGenerator ηH ηS J_R R H gradS) *
            ((1 + cayleyGenerator ηH ηS J_R R H gradS) *
              (cayleyUpdate R (cayleyGenerator ηH ηS J_R R H gradS) - R) *
              (1 - cayleyGenerator ηH ηS J_R R H gradS)) *
            ⅟(1 - cayleyGenerator ηH ηS J_R R H gradS) := by
          simp only [mul_assoc, mul_invOf_self, mul_one]
          rw [← mul_assoc, invOf_mul_self, one_mul]
    _ = ⅟(1 + cayleyGenerator ηH ηS J_R R H gradS) *
          (-(2 : ℝ) • (cayleyGenerator ηH ηS J_R R H gradS * R -
            R * cayleyGenerator ηH ηS J_R R H gradS)) *
          ⅟(1 - cayleyGenerator ηH ηS J_R R H gradS) := by rw [hres]
    _ = ⅟(1 + cayleyGenerator ηH ηS J_R R H gradS) *
          (-(2 * ηH) • ((J_R * H) * R - R * (J_R * H)) +
            (2 * ηS) • (R * (R * gradS - gradS * R) - (R * gradS - gradS * R) * R)) *
          ⅟(1 - cayleyGenerator ηH ηS J_R R H gradS) := by rw [hbracket]

omit [DecidableEq n] in
/-- Connection to `InfoGeometry.Physics.entropy_nondecreasing`: the double-commutator
dissipation operator `X ↦ [R, [R, X]]` on `Matrix n n ℝ` satisfies Onsager nonnegativity
with respect to the Frobenius inner product `⟨X, Y⟩ = Tr(Xᵀ * Y)` when `Rᵀ = R`. -/
theorem matrix_double_commutator_onsager_nonneg (R : Matrix n n ℝ) (hR : Rᵀ = R)
    (X : Matrix n n ℝ) :
    0 ≤ Matrix.trace (Xᵀ * (R * (R * X - X * R) - (R * X - X * R) * R)) := by
  set C : Matrix n n ℝ := R * X - X * R
  have hcyc : Matrix.trace (Xᵀ * (C * R)) = Matrix.trace (R * Xᵀ * C) := by
    simpa [mul_assoc] using Matrix.trace_mul_cycle Xᵀ C R
  have hCt : Cᵀ = Xᵀ * R - R * Xᵀ := by
    simp only [C, Matrix.transpose_sub, Matrix.transpose_mul, hR]
  have heq : Matrix.trace (Xᵀ * (R * C - C * R)) = Matrix.trace (Cᵀ * C) := by
    calc
      Matrix.trace (Xᵀ * (R * C - C * R))
          = Matrix.trace (Xᵀ * R * C - Xᵀ * (C * R)) := by congr 1; noncomm_ring
      _ = Matrix.trace (Xᵀ * R * C) - Matrix.trace (Xᵀ * (C * R)) := Matrix.trace_sub _ _
      _ = Matrix.trace (Xᵀ * R * C) - Matrix.trace (R * Xᵀ * C) := by rw [hcyc]
      _ = Matrix.trace (Xᵀ * R * C - R * Xᵀ * C) := (Matrix.trace_sub _ _).symm
      _ = Matrix.trace ((Xᵀ * R - R * Xᵀ) * C) := by congr 1; noncomm_ring
      _ = Matrix.trace (Cᵀ * C) := by rw [hCt]
  rw [heq]
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.transpose_apply]
  exact Finset.sum_nonneg fun i _ =>
    Finset.sum_nonneg fun j _ => mul_self_nonneg _

end InfoGeometry.Nuclear.SymmetryAdaptedCayleyMetriplectic
