/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import InfoGeometry.Core.IdempotentGraphGrassmannian
import InfoGeometry.OperatorAlgebra.NoncommutativeCayleyPair
import Mathlib.Algebra.Algebra.Basic
import Mathlib.Algebra.Ring.Commute
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.InnerProductSpace.Projection.Submodule
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NoncommRing
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

set_option autoImplicit false

/-!
# Admissible Krein Involutions, Accretive Lax–Milgram, and Uniform Angular Contraction

This module formalizes the Hilbert-space analytic layer for pairs of admissible
Krein-space involutions `(S₁, S₂)` relative to a fundamental symmetry `S₀` (`S₀* = S₀`,
`Sᵢ² = 1`, `Sᵢ* S₀ Sᵢ = S₀`, and uniform coercivity `αᵢ ‖v‖² ≤ Re ⟪v, S₀ Sᵢ v⟫`):

1. **Algebraic involution/rotor bridge (`PairOfInvolutions`):** defines `projPlus`,
   `projMinus`, `upsilon`, `relRotor`, `cayleyRotor`, `angC`, and `angD`, bridging
   `upsilon` to `InfoGeometry.Core.IdempotentGraphGrassmannian.transitionOperator` and
   `cayleyRotor` to `InfoGeometry.OperatorAlgebra.NoncommutativeCayleyPair.cayley`.
2. **Analytic Lax–Milgram & Contraction (`KreinHilbert`):** proves non-self-adjoint
   accretive invertibility `coercive_isUnit` over `[CompleteSpace W]`, defines
   `AdmissibleInvolution`, proves `metricOp_selfAdjoint`, `metricOp_isUnit`,
   `isUnit_one_add_relRotor`, `isUnit_upsilon`, `cayley_strict_contraction_energy`,
   `angC_uniform_strict_contraction` (with `0 < δ < 1`), and `angC_adjoint_eq_angD`.
3. **Concrete non-vacuity witness (`Witness`):** exhibits an explicit non-commuting
   admissible pair on `EuclideanSpace ℂ (Fin 2)` with `S₀ = diag(1, -1)`.
-/

namespace InfoGeometry.OperatorAlgebra.KreinAdmissibleContraction

open InfoGeometry.Core.IdempotentGraphGrassmannian (transitionOperator)
open InfoGeometry.OperatorAlgebra.NoncommutativeCayleyPair (cayley)

/-! ### Part 1. Involution Presentation, Relative Rotor & Algebraic Bridges -/

section PairOfInvolutions

variable {𝕜 : Type*} [Field 𝕜]
variable {A : Type*} [Ring A] [Algebra 𝕜 A]

/-- Spectral projection onto the `+1` eigenspace of an involution `S`. -/
def projPlus (𝕜 : Type*) [Field 𝕜] {A : Type*} [Ring A] [Algebra 𝕜 A] (S : A) : A :=
  (2 : 𝕜)⁻¹ • (1 + S)

/-- Spectral projection onto the `-1` eigenspace of an involution `S`. -/
def projMinus (𝕜 : Type*) [Field 𝕜] {A : Type*} [Ring A] [Algebra 𝕜 A] (S : A) : A :=
  (2 : 𝕜)⁻¹ • (1 - S)

/-- Transition operator `Υ = (1/4)(S₁ + S₂)²` for a pair of involutions. -/
def upsilon (𝕜 : Type*) [Field 𝕜] {A : Type*} [Ring A] [Algebra 𝕜 A] (S₁ S₂ : A) : A :=
  (4 : 𝕜)⁻¹ • ((S₁ + S₂) * (S₁ + S₂))

/-- Relative rotor `K = S₂ S₁`. -/
def relRotor (S₁ S₂ : A) : A := S₂ * S₁

/-- Cayley transform `(1 - K)(1 + K)⁻¹` of the relative rotor `K = S₂ S₁`. -/
def cayleyRotor (S₁ S₂ inv1pK : A) : A := (1 - relRotor S₁ S₂) * inv1pK

/-- Upper off-diagonal Peirce block `P₁⁺ cayleyRotor P₁⁻` (Dereziński–Gaß `c`). -/
def angC (𝕜 : Type*) [Field 𝕜] {A : Type*} [Ring A] [Algebra 𝕜 A] (S₁ S₂ inv1pK : A) : A :=
  projPlus 𝕜 S₁ * cayleyRotor S₁ S₂ inv1pK * projMinus 𝕜 S₁

/-- Lower off-diagonal Peirce block `P₁⁻ cayleyRotor P₁⁺` (Dereziński–Gaß `d`). -/
def angD (𝕜 : Type*) [Field 𝕜] {A : Type*} [Ring A] [Algebra 𝕜 A] (S₁ S₂ inv1pK : A) : A :=
  projMinus 𝕜 S₁ * cayleyRotor S₁ S₂ inv1pK * projPlus 𝕜 S₁

lemma inv_two_mul_two_smul [CharZero 𝕜] (X : A) : ((2 : 𝕜)⁻¹ * (2 : 𝕜)) • X = X := by
  have h : (2 : 𝕜)⁻¹ * (2 : 𝕜) = 1 := by norm_num
  rw [h, one_smul]

lemma projPlus_add_projMinus [CharZero 𝕜] (S : A) : projPlus 𝕜 S + projMinus 𝕜 S = 1 := by
  unfold projPlus projMinus
  rw [← smul_add]
  have h : (1 + S) + (1 - S) = (2 : 𝕜) • (1 : A) := by rw [two_smul]; abel
  rw [h, smul_smul, inv_two_mul_two_smul]

lemma projMinus_eq_one_sub_projPlus [CharZero 𝕜] (S : A) : projMinus 𝕜 S = 1 - projPlus 𝕜 S := by
  calc projMinus 𝕜 S = (projPlus 𝕜 S + projMinus 𝕜 S) - projPlus 𝕜 S := by abel
    _ = 1 - projPlus 𝕜 S := by rw [projPlus_add_projMinus]

lemma projPlus_sub_projMinus [CharZero 𝕜] (S : A) : projPlus 𝕜 S - projMinus 𝕜 S = S := by
  unfold projPlus projMinus
  rw [← smul_sub]
  have h : (1 + S) - (1 - S) = (2 : 𝕜) • S := by rw [two_smul]; abel
  rw [h, smul_smul, inv_two_mul_two_smul]

lemma projPlus_idem [CharZero 𝕜] {S : A} (hS : S * S = 1) :
    projPlus 𝕜 S * projPlus 𝕜 S = projPlus 𝕜 S := by
  unfold projPlus
  rw [smul_mul_assoc, mul_smul_comm, smul_smul]
  have h : (1 + S) * (1 + S) = (2 : 𝕜) • (1 + S) := by
    rw [two_smul]
    calc (1 + S) * (1 + S) = 1 + 2 * S + S * S := by noncomm_ring
      _ = 1 + 2 * S + 1 := by rw [hS]
      _ = (1 + S) + (1 + S) := by noncomm_ring
  rw [h, smul_smul]
  have h2 : ((2 : 𝕜)⁻¹ * (2 : 𝕜)⁻¹) * (2 : 𝕜) = (2 : 𝕜)⁻¹ := by norm_num
  rw [h2]

lemma projMinus_idem [CharZero 𝕜] {S : A} (hS : S * S = 1) :
    projMinus 𝕜 S * projMinus 𝕜 S = projMinus 𝕜 S := by
  rw [projMinus_eq_one_sub_projPlus]
  calc (1 - projPlus 𝕜 S) * (1 - projPlus 𝕜 S)
      = 1 - projPlus 𝕜 S - projPlus 𝕜 S + projPlus 𝕜 S * projPlus 𝕜 S := by noncomm_ring
    _ = 1 - projPlus 𝕜 S := by rw [projPlus_idem hS]; noncomm_ring

lemma projPlus_mul_projMinus [CharZero 𝕜] {S : A} (hS : S * S = 1) :
    projPlus 𝕜 S * projMinus 𝕜 S = 0 := by
  rw [projMinus_eq_one_sub_projPlus]
  calc projPlus 𝕜 S * (1 - projPlus 𝕜 S)
      = projPlus 𝕜 S - projPlus 𝕜 S * projPlus 𝕜 S := by noncomm_ring
    _ = 0 := by rw [projPlus_idem hS, sub_self]

lemma projMinus_mul_projPlus [CharZero 𝕜] {S : A} (hS : S * S = 1) :
    projMinus 𝕜 S * projPlus 𝕜 S = 0 := by
  rw [projMinus_eq_one_sub_projPlus]
  calc (1 - projPlus 𝕜 S) * projPlus 𝕜 S
      = projPlus 𝕜 S - projPlus 𝕜 S * projPlus 𝕜 S := by noncomm_ring
    _ = 0 := by rw [projPlus_idem hS, sub_self]

lemma involution_mul_projPlus {S : A} (hS : S * S = 1) :
    S * projPlus 𝕜 S = projPlus 𝕜 S := by
  unfold projPlus; rw [mul_smul_comm]; congr 1
  calc S * (1 + S) = S + S * S := by noncomm_ring
    _ = 1 + S := by rw [hS]; abel

lemma projPlus_mul_involution {S : A} (hS : S * S = 1) :
    projPlus 𝕜 S * S = projPlus 𝕜 S := by
  unfold projPlus; rw [smul_mul_assoc]; congr 1
  calc (1 + S) * S = S + S * S := by noncomm_ring
    _ = 1 + S := by rw [hS]; abel

lemma involution_mul_projMinus {S : A} (hS : S * S = 1) :
    S * projMinus 𝕜 S = -projMinus 𝕜 S := by
  unfold projMinus; rw [mul_smul_comm, ← smul_neg]; congr 1
  calc S * (1 - S) = S - S * S := by noncomm_ring
    _ = -(1 - S) := by rw [hS]; abel

lemma projMinus_mul_involution {S : A} (hS : S * S = 1) :
    projMinus 𝕜 S * S = -projMinus 𝕜 S := by
  unfold projMinus; rw [smul_mul_assoc, ← smul_neg]; congr 1
  calc (1 - S) * S = S - S * S := by noncomm_ring
    _ = -(1 - S) := by rw [hS]; abel

/-- Bridge identifying `upsilon 𝕜 S₁ S₂` with `IdempotentGraphGrassmannian.transitionOperator`. -/
theorem upsilon_eq_transitionOperator [CharZero 𝕜] {S₁ S₂ : A}
    (hS1 : S₁ * S₁ = 1) (hS2 : S₂ * S₂ = 1) :
    upsilon 𝕜 S₁ S₂ = transitionOperator (projPlus 𝕜 S₁) (projPlus 𝕜 S₂) := by
  have hP1 : projPlus 𝕜 S₁ * projPlus 𝕜 S₁ = projPlus 𝕜 S₁ := projPlus_idem hS1
  have hP2 : projPlus 𝕜 S₂ * projPlus 𝕜 S₂ = projPlus 𝕜 S₂ := projPlus_idem hS2
  have hsum : projPlus 𝕜 S₁ + projPlus 𝕜 S₂ - 1 = (2 : 𝕜)⁻¹ • (S₁ + S₂) := by
    have h1 : (1 : A) = (2 : 𝕜)⁻¹ • ((1 : A) + 1) := by
      rw [← two_smul 𝕜 (1 : A), smul_smul, inv_two_mul_two_smul]
    unfold projPlus
    nth_rw 3 [h1]
    rw [← smul_add, ← smul_sub]
    congr 1; abel
  have hu : upsilon 𝕜 S₁ S₂ =
      (projPlus 𝕜 S₁ + projPlus 𝕜 S₂ - 1) * (projPlus 𝕜 S₁ + projPlus 𝕜 S₂ - 1) := by
    rw [hsum, smul_mul_assoc, mul_smul_comm, smul_smul]
    have h4 : (2 : 𝕜)⁻¹ * (2 : 𝕜)⁻¹ = (4 : 𝕜)⁻¹ := by norm_num
    rw [h4]
    rfl
  rw [hu]
  unfold transitionOperator
  calc (projPlus 𝕜 S₁ + projPlus 𝕜 S₂ - 1) * (projPlus 𝕜 S₁ + projPlus 𝕜 S₂ - 1)
      = projPlus 𝕜 S₁ * projPlus 𝕜 S₁ + projPlus 𝕜 S₂ * projPlus 𝕜 S₂ -
          2 * projPlus 𝕜 S₁ - 2 * projPlus 𝕜 S₂ +
          projPlus 𝕜 S₁ * projPlus 𝕜 S₂ + projPlus 𝕜 S₂ * projPlus 𝕜 S₁ + 1 := by noncomm_ring
    _ = 1 - projPlus 𝕜 S₁ * projPlus 𝕜 S₁ - projPlus 𝕜 S₂ * projPlus 𝕜 S₂ +
          projPlus 𝕜 S₁ * projPlus 𝕜 S₂ + projPlus 𝕜 S₂ * projPlus 𝕜 S₁ := by
        rw [hP1, hP2]; noncomm_ring
    _ = 1 - (projPlus 𝕜 S₁ - projPlus 𝕜 S₂) * (projPlus 𝕜 S₁ - projPlus 𝕜 S₂) := by noncomm_ring

/-- Bridge identifying `cayleyRotor` with `NoncommutativeCayleyPair.cayley`. -/
theorem cayleyRotor_eq_cayley (S₁ S₂ inv1pK : A) :
    cayleyRotor S₁ S₂ inv1pK = cayley (relRotor S₁ S₂) inv1pK := rfl

lemma relRotor_mul_inv {S₁ S₂ : A} (hS1 : S₁ * S₁ = 1) (hS2 : S₂ * S₂ = 1) :
    relRotor S₁ S₂ * relRotor S₂ S₁ = 1 := by
  unfold relRotor
  calc (S₂ * S₁) * (S₁ * S₂) = S₂ * (S₁ * S₁) * S₂ := by noncomm_ring
    _ = 1 := by rw [hS1, mul_one, hS2]

theorem conj_S1_relRotor {S₁ S₂ : A} (hS1 : S₁ * S₁ = 1) :
    S₁ * relRotor S₁ S₂ * S₁ = relRotor S₂ S₁ := by
  unfold relRotor
  calc S₁ * (S₂ * S₁) * S₁ = S₁ * S₂ * (S₁ * S₁) := by noncomm_ring
    _ = S₁ * S₂ := by rw [hS1, mul_one]

theorem upsilon_eq_relRotor {S₁ S₂ : A} (hS1 : S₁ * S₁ = 1) (hS2 : S₂ * S₂ = 1) :
    upsilon 𝕜 S₁ S₂ = (4 : 𝕜)⁻¹ • ((1 + relRotor S₁ S₂) * (1 + relRotor S₂ S₁)) := by
  unfold upsilon relRotor
  congr 1
  calc (S₁ + S₂) * (S₁ + S₂)
      = S₁ * S₁ + S₁ * S₂ + S₂ * S₁ + S₂ * S₂ := by noncomm_ring
    _ = 1 + S₁ * S₂ + S₂ * S₁ + S₂ * (S₁ * S₁) * S₂ := by rw [hS1, mul_one, hS2]
    _ = (1 + S₂ * S₁) * (1 + S₁ * S₂) := by noncomm_ring

theorem isUnit_upsilon_iff_isUnit_one_add_relRotor [CharZero 𝕜] {S₁ S₂ : A}
    (hS1 : S₁ * S₁ = 1) (hS2 : S₂ * S₂ = 1) :
    IsUnit (upsilon 𝕜 S₁ S₂) ↔ IsUnit (1 + relRotor S₁ S₂) := by
  have hKinv : 1 + relRotor S₂ S₁ = relRotor S₂ S₁ * (1 + relRotor S₁ S₂) := by
    calc 1 + relRotor S₂ S₁ = relRotor S₂ S₁ * relRotor S₁ S₂ + relRotor S₂ S₁ := by
            rw [relRotor_mul_inv hS2 hS1]
      _ = relRotor S₂ S₁ * (1 + relRotor S₁ S₂) := by noncomm_ring
  have hKunit : IsUnit (relRotor S₂ S₁) :=
    ⟨⟨relRotor S₂ S₁, relRotor S₁ S₂, relRotor_mul_inv hS2 hS1, relRotor_mul_inv hS1 hS2⟩, rfl⟩
  have hcomm : Commute (1 + relRotor S₁ S₂) (1 + relRotor S₂ S₁) := by
    change (1 + relRotor S₁ S₂) * (1 + relRotor S₂ S₁) =
      (1 + relRotor S₂ S₁) * (1 + relRotor S₁ S₂)
    calc (1 + relRotor S₁ S₂) * (1 + relRotor S₂ S₁)
        = 1 + relRotor S₁ S₂ + relRotor S₂ S₁ + relRotor S₁ S₂ * relRotor S₂ S₁ := by noncomm_ring
      _ = 1 + relRotor S₁ S₂ + relRotor S₂ S₁ + 1 := by rw [relRotor_mul_inv hS1 hS2]
      _ = 1 + relRotor S₁ S₂ + relRotor S₂ S₁ + relRotor S₂ S₁ * relRotor S₁ S₂ := by
            rw [relRotor_mul_inv hS2 hS1]
      _ = (1 + relRotor S₂ S₁) * (1 + relRotor S₁ S₂) := by noncomm_ring
  have hsmul : IsUnit (upsilon 𝕜 S₁ S₂) ↔
      IsUnit ((1 + relRotor S₁ S₂) * (1 + relRotor S₂ S₁)) := by
    rw [upsilon_eq_relRotor hS1 hS2]
    set M := (1 + relRotor S₁ S₂) * (1 + relRotor S₂ S₁)
    constructor
    · rintro ⟨u, hu⟩
      refine ⟨⟨M, (4 : 𝕜)⁻¹ • (↑u⁻¹ : A), ?_, ?_⟩, rfl⟩
      · rw [mul_smul_comm, ← smul_mul_assoc, ← hu, Units.mul_inv]
      · rw [smul_mul_assoc, ← mul_smul_comm, ← hu, Units.inv_mul]
    · rintro ⟨v, hv⟩
      refine ⟨⟨(4 : 𝕜)⁻¹ • M, (4 : 𝕜) • (↑v⁻¹ : A), ?_, ?_⟩, rfl⟩
      · rw [smul_mul_assoc, mul_smul_comm, smul_smul, ← hv, Units.mul_inv]
        have h4 : (4 : 𝕜)⁻¹ * (4 : 𝕜) = 1 := by norm_num
        rw [h4, one_smul]
      · rw [smul_mul_assoc, mul_smul_comm, smul_smul, ← hv, Units.inv_mul]
        have h4 : (4 : 𝕜) * (4 : 𝕜)⁻¹ = 1 := by norm_num
        rw [h4, one_smul]
  rw [hsmul]
  constructor
  · intro h; exact (hcomm.isUnit_mul_iff.mp h).1
  · intro h; rw [hcomm.isUnit_mul_iff]; exact ⟨h, hKinv ▸ hKunit.mul h⟩

section AngularRotorFormulas

variable {S₁ S₂ inv1pK : A}
variable (hS1 : S₁ * S₁ = 1) (hS2 : S₂ * S₂ = 1)
variable (hKL : inv1pK * (1 + relRotor S₁ S₂) = 1)
variable (hKR : (1 + relRotor S₁ S₂) * inv1pK = 1)

include hS1 hS2 hKL hKR in
lemma conj_S1_inv1pK : S₁ * inv1pK * S₁ = relRotor S₁ S₂ * inv1pK := by
  have h2 : (relRotor S₁ S₂ * inv1pK) * (1 + relRotor S₂ S₁) = 1 := by
    calc (relRotor S₁ S₂ * inv1pK) * (1 + relRotor S₂ S₁)
        = relRotor S₁ S₂ * (inv1pK * (1 + relRotor S₁ S₂)) * relRotor S₂ S₁ := by
            have h12 : (1 + relRotor S₁ S₂) * relRotor S₂ S₁ = 1 + relRotor S₂ S₁ := by
              calc (1 + relRotor S₁ S₂) * relRotor S₂ S₁
                  = relRotor S₂ S₁ + relRotor S₁ S₂ * relRotor S₂ S₁ := by noncomm_ring
                _ = 1 + relRotor S₂ S₁ := by rw [relRotor_mul_inv hS1 hS2]; abel
            rw [mul_assoc, ← h12]; noncomm_ring
      _ = 1 := by rw [hKL, mul_one, relRotor_mul_inv hS1 hS2]
  have h3 : (1 + relRotor S₂ S₁) * (S₁ * inv1pK * S₁) = 1 := by
    have hS : S₁ * (1 + relRotor S₁ S₂) * S₁ = 1 + relRotor S₂ S₁ := by
      calc S₁ * (1 + relRotor S₁ S₂) * S₁ = S₁ * S₁ + S₁ * relRotor S₁ S₂ * S₁ := by noncomm_ring
        _ = 1 + relRotor S₂ S₁ := by rw [hS1, conj_S1_relRotor hS1]
    calc (1 + relRotor S₂ S₁) * (S₁ * inv1pK * S₁)
        = (S₁ * (1 + relRotor S₁ S₂) * S₁) * (S₁ * inv1pK * S₁) := by rw [hS]
      _ = S₁ * (1 + relRotor S₁ S₂) * (S₁ * S₁) * inv1pK * S₁ := by noncomm_ring
      _ = S₁ * ((1 + relRotor S₁ S₂) * inv1pK) * S₁ := by rw [hS1, mul_one]; noncomm_ring
      _ = 1 := by rw [hKR, mul_one, hS1]
  calc S₁ * inv1pK * S₁
      = ((relRotor S₁ S₂ * inv1pK) * (1 + relRotor S₂ S₁)) * (S₁ * inv1pK * S₁) := by
          rw [h2, one_mul]
    _ = (relRotor S₁ S₂ * inv1pK) * ((1 + relRotor S₂ S₁) * (S₁ * inv1pK * S₁)) := by
          rw [mul_assoc]
    _ = relRotor S₁ S₂ * inv1pK := by rw [h3, mul_one]

include hS1 hS2 hKL hKR in
theorem conj_S1_cayleyRotor :
    S₁ * cayleyRotor S₁ S₂ inv1pK * S₁ = -cayleyRotor S₁ S₂ inv1pK := by
  unfold cayleyRotor
  have hS1mK : S₁ * (1 - relRotor S₁ S₂) * S₁ = 1 - relRotor S₂ S₁ := by
    calc S₁ * (1 - relRotor S₁ S₂) * S₁ = S₁ * S₁ - S₁ * relRotor S₁ S₂ * S₁ := by noncomm_ring
      _ = 1 - relRotor S₂ S₁ := by rw [hS1, conj_S1_relRotor hS1]
  calc S₁ * ((1 - relRotor S₁ S₂) * inv1pK) * S₁
      = S₁ * (1 - relRotor S₁ S₂) * (S₁ * S₁) * inv1pK * S₁ := by rw [hS1, mul_one]; noncomm_ring
    _ = (S₁ * (1 - relRotor S₁ S₂) * S₁) * (S₁ * inv1pK * S₁) := by noncomm_ring
    _ = (1 - relRotor S₂ S₁) * (relRotor S₁ S₂ * inv1pK) := by
          rw [hS1mK, conj_S1_inv1pK hS1 hS2 hKL hKR]
    _ = (relRotor S₁ S₂ - relRotor S₂ S₁ * relRotor S₁ S₂) * inv1pK := by noncomm_ring
    _ = -((1 - relRotor S₁ S₂) * inv1pK) := by rw [relRotor_mul_inv hS2 hS1]; noncomm_ring

include hS1 hS2 hKL hKR in
theorem cayleyRotor_eq_angC_add_angD [CharZero 𝕜] :
    cayleyRotor S₁ S₂ inv1pK = angC 𝕜 S₁ S₂ inv1pK + angD 𝕜 S₁ S₂ inv1pK := by
  have hodd := conj_S1_cayleyRotor hS1 hS2 hKL hKR
  have hpp : projPlus 𝕜 S₁ * cayleyRotor S₁ S₂ inv1pK * projPlus 𝕜 S₁ = 0 := by
    have heq : projPlus 𝕜 S₁ * cayleyRotor S₁ S₂ inv1pK * projPlus 𝕜 S₁ =
        -(projPlus 𝕜 S₁ * cayleyRotor S₁ S₂ inv1pK * projPlus 𝕜 S₁) := by
      calc projPlus 𝕜 S₁ * cayleyRotor S₁ S₂ inv1pK * projPlus 𝕜 S₁
          = (projPlus 𝕜 S₁ * S₁) * cayleyRotor S₁ S₂ inv1pK * (S₁ * projPlus 𝕜 S₁) := by
              rw [projPlus_mul_involution hS1, involution_mul_projPlus hS1]
        _ = projPlus 𝕜 S₁ * (S₁ * cayleyRotor S₁ S₂ inv1pK * S₁) * projPlus 𝕜 S₁ := by
              noncomm_ring
        _ = -(projPlus 𝕜 S₁ * cayleyRotor S₁ S₂ inv1pK * projPlus 𝕜 S₁) := by
              rw [hodd]; noncomm_ring
    have h2 : (2 : 𝕜) • (projPlus 𝕜 S₁ * cayleyRotor S₁ S₂ inv1pK * projPlus 𝕜 S₁) = 0 := by
      rw [two_smul]
      calc projPlus 𝕜 S₁ * cayleyRotor S₁ S₂ inv1pK * projPlus 𝕜 S₁ +
            projPlus 𝕜 S₁ * cayleyRotor S₁ S₂ inv1pK * projPlus 𝕜 S₁
          = projPlus 𝕜 S₁ * cayleyRotor S₁ S₂ inv1pK * projPlus 𝕜 S₁ +
            -(projPlus 𝕜 S₁ * cayleyRotor S₁ S₂ inv1pK * projPlus 𝕜 S₁) := by rw [← heq]
        _ = 0 := add_neg_cancel _
    calc projPlus 𝕜 S₁ * cayleyRotor S₁ S₂ inv1pK * projPlus 𝕜 S₁
        = (2 : 𝕜)⁻¹ • ((2 : 𝕜) • (projPlus 𝕜 S₁ * cayleyRotor S₁ S₂ inv1pK * projPlus 𝕜 S₁)) := by
            rw [smul_smul, inv_two_mul_two_smul]
      _ = 0 := by rw [h2, smul_zero]
  have hmm : projMinus 𝕜 S₁ * cayleyRotor S₁ S₂ inv1pK * projMinus 𝕜 S₁ = 0 := by
    have heq : projMinus 𝕜 S₁ * cayleyRotor S₁ S₂ inv1pK * projMinus 𝕜 S₁ =
        -(projMinus 𝕜 S₁ * cayleyRotor S₁ S₂ inv1pK * projMinus 𝕜 S₁) := by
      calc projMinus 𝕜 S₁ * cayleyRotor S₁ S₂ inv1pK * projMinus 𝕜 S₁
          = (-projMinus 𝕜 S₁) * cayleyRotor S₁ S₂ inv1pK * (-projMinus 𝕜 S₁) := by noncomm_ring
        _ = (projMinus 𝕜 S₁ * S₁) * cayleyRotor S₁ S₂ inv1pK * (S₁ * projMinus 𝕜 S₁) := by
              rw [projMinus_mul_involution hS1, involution_mul_projMinus hS1]
        _ = projMinus 𝕜 S₁ * (S₁ * cayleyRotor S₁ S₂ inv1pK * S₁) * projMinus 𝕜 S₁ := by
              noncomm_ring
        _ = -(projMinus 𝕜 S₁ * cayleyRotor S₁ S₂ inv1pK * projMinus 𝕜 S₁) := by
              rw [hodd]; noncomm_ring
    have h2 : (2 : 𝕜) • (projMinus 𝕜 S₁ * cayleyRotor S₁ S₂ inv1pK * projMinus 𝕜 S₁) = 0 := by
      rw [two_smul]
      calc projMinus 𝕜 S₁ * cayleyRotor S₁ S₂ inv1pK * projMinus 𝕜 S₁ +
            projMinus 𝕜 S₁ * cayleyRotor S₁ S₂ inv1pK * projMinus 𝕜 S₁
          = projMinus 𝕜 S₁ * cayleyRotor S₁ S₂ inv1pK * projMinus 𝕜 S₁ +
            -(projMinus 𝕜 S₁ * cayleyRotor S₁ S₂ inv1pK * projMinus 𝕜 S₁) := by rw [← heq]
        _ = 0 := add_neg_cancel _
    calc projMinus 𝕜 S₁ * cayleyRotor S₁ S₂ inv1pK * projMinus 𝕜 S₁
        = (2 : 𝕜)⁻¹ • ((2 : 𝕜) • (projMinus 𝕜 S₁ * cayleyRotor S₁ S₂ inv1pK * projMinus 𝕜 S₁)) := by
            rw [smul_smul, inv_two_mul_two_smul]
      _ = 0 := by rw [h2, smul_zero]
  have h1 := projPlus_add_projMinus (𝕜 := 𝕜) S₁
  unfold angC angD
  calc cayleyRotor S₁ S₂ inv1pK
      = (projPlus 𝕜 S₁ + projMinus 𝕜 S₁) * cayleyRotor S₁ S₂ inv1pK *
          (projPlus 𝕜 S₁ + projMinus 𝕜 S₁) := by rw [h1, one_mul, mul_one]
    _ = projPlus 𝕜 S₁ * cayleyRotor S₁ S₂ inv1pK * projPlus 𝕜 S₁ +
          projPlus 𝕜 S₁ * cayleyRotor S₁ S₂ inv1pK * projMinus 𝕜 S₁ +
          projMinus 𝕜 S₁ * cayleyRotor S₁ S₂ inv1pK * projPlus 𝕜 S₁ +
          projMinus 𝕜 S₁ * cayleyRotor S₁ S₂ inv1pK * projMinus 𝕜 S₁ := by noncomm_ring
    _ = projPlus 𝕜 S₁ * cayleyRotor S₁ S₂ inv1pK * projMinus 𝕜 S₁ +
          projMinus 𝕜 S₁ * cayleyRotor S₁ S₂ inv1pK * projPlus 𝕜 S₁ := by rw [hpp, hmm]; abel

end AngularRotorFormulas

end PairOfInvolutions

/-! ### Part 2. Accretive Lax–Milgram, Admissible Involutions & Uniform `angC` Contraction -/

section KreinHilbert

open scoped InnerProductSpace
open Filter

variable {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℂ W] [CompleteSpace W]

/-- Full non-self-adjoint Lax–Milgram invertibility theorem (no `star M = M` needed). -/
theorem coercive_isUnit {M : W →L[ℂ] W} {α : ℝ} (hα : 0 < α)
    (hcoerc : ∀ v : W, α * ‖v‖ ^ 2 ≤ (⟪v, M v⟫_ℂ).re) :
    IsUnit M := by
  have hbound : ∀ v : W, α * ‖v‖ ≤ ‖M v‖ := by
    intro v
    by_cases hv : v = 0
    · simp [hv]
    · have hvpos : 0 < ‖v‖ := norm_pos_iff.mpr hv
      have h1 : α * ‖v‖ ^ 2 ≤ ‖⟪v, M v⟫_ℂ‖ := (hcoerc v).trans (Complex.re_le_norm _)
      have h2 : ‖⟪v, M v⟫_ℂ‖ ≤ ‖v‖ * ‖M v‖ := norm_inner_le_norm v (M v)
      nlinarith [h1, h2, hvpos]
  have hinj : Function.Injective M := by
    intro x y hxy
    have h0 : M (x - y) = 0 := by rw [map_sub, hxy, sub_self]
    have hle : α * ‖x - y‖ ≤ 0 := by
      have := hbound (x - y); rw [h0, norm_zero] at this; exact this
    have hsq : (‖x - y‖) ^ 2 ≤ 0 := by nlinarith [hα, norm_nonneg (x - y)]
    have hnorm : ‖x - y‖ = 0 := sq_eq_zero_iff.mp (le_antisymm hsq (sq_nonneg _))
    exact sub_eq_zero.mp (norm_eq_zero.mp hnorm)
  have hclosed : IsClosed (Set.range M) := by
    refine IsSeqClosed.isClosed ?_
    intro u y hu hy
    choose x hx using hu
    have hcauchy_u : CauchySeq u := hy.cauchySeq
    have hcauchy_x : CauchySeq x := by
      rw [Metric.cauchySeq_iff] at hcauchy_u ⊢
      intro ε hε
      rcases hcauchy_u (α * ε) (mul_pos hα hε) with ⟨N, hN⟩
      refine ⟨N, fun m hm n hn => ?_⟩
      have hdist := hN m hm n hn
      rw [dist_eq_norm] at hdist ⊢
      have hb := hbound (x m - x n)
      rw [map_sub, hx m, hx n] at hb
      nlinarith
    rcases CompleteSpace.complete hcauchy_x with ⟨x₀, hx₀⟩
    have hMx : Tendsto (fun n => M (x n)) atTop (nhds (M x₀)) :=
      (M.continuous.tendsto x₀).comp hx₀
    have huMx : Tendsto u atTop (nhds (M x₀)) := by simpa only [hx] using hMx
    exact ⟨x₀, (tendsto_nhds_unique hy huMx).symm⟩
  have hsurj : Function.Surjective M := by
    let K : Submodule ℂ W := LinearMap.range M.toLinearMap
    have hKclosed : IsClosed (K : Set W) := hclosed
    have : CompleteSpace K := hKclosed.completeSpace_coe
    have horth : Kᗮ = ⊥ := by
      rw [Submodule.eq_bot_iff]
      intro z hz
      have hMz0 : ⟪M z, z⟫_ℂ = 0 :=
        (Submodule.mem_orthogonal K z).mp hz (M z) ⟨z, rfl⟩
      have hzM0 : (⟪z, M z⟫_ℂ).re = 0 := by
        have hconj : ⟪z, M z⟫_ℂ = (starRingEnd ℂ) ⟪M z, z⟫_ℂ :=
          (inner_conj_symm z (M z)).symm
        rw [hconj, hMz0, map_zero, Complex.zero_re]
      have hle : α * ‖z‖ ^ 2 ≤ 0 := by linarith [hcoerc z]
      have hsq : ‖z‖ ^ 2 ≤ 0 := by nlinarith [hα, sq_nonneg ‖z‖]
      have hnorm : ‖z‖ = 0 := sq_eq_zero_iff.mp (le_antisymm hsq (sq_nonneg ‖z‖))
      exact norm_eq_zero.mp hnorm
    have hKtop : K = ⊤ := by
      rw [← K.orthogonal_orthogonal, horth, Submodule.bot_orthogonal_eq_top]
    intro y
    have hy : y ∈ K := by
      rw [hKtop]
      exact Submodule.mem_top
    exact hy
  let e := LinearEquiv.ofBijective M.toLinearMap ⟨hinj, hsurj⟩
  let Minv : W →L[ℂ] W := e.symm.mkContinuous α⁻¹ fun y => by
    have hb := hbound (e.symm y)
    have he : M (e.symm y) = y := e.apply_symm_apply y
    rw [he] at hb
    have hαinv : 0 < α⁻¹ := inv_pos.mpr hα
    have hmul := mul_le_mul_of_nonneg_left hb hαinv.le
    rw [← mul_assoc, inv_mul_cancel₀ hα.ne', one_mul] at hmul
    exact hmul
  refine ⟨⟨M, Minv, ?_, ?_⟩, rfl⟩
  · ext y; change M (e.symm y) = y; exact e.apply_symm_apply y
  · ext x; change e.symm (M x) = x; exact e.symm_apply_apply x

/-- An admissible Krein-space involution relative to a fundamental symmetry `S₀`. -/
structure AdmissibleInvolution (S₀ : W →L[ℂ] W) where
  op : W →L[ℂ] W
  sq : op * op = 1
  preservesQ : star op * S₀ * op = S₀
  coercConst : ℝ
  coercPos : 0 < coercConst
  uniformlyPos : ∀ v : W, coercConst * ‖v‖ ^ 2 ≤ (⟪v, (S₀ * op) v⟫_ℂ).re

namespace AdmissibleInvolution

variable {S₀ : W →L[ℂ] W}

/-- Induced positive-definite metric operator `G := S₀ * S`. -/
def metricOp (S : AdmissibleInvolution S₀) : W →L[ℂ] W := S₀ * S.op

lemma metricOp_selfAdjoint (hS0star : star S₀ = S₀) (S : AdmissibleInvolution S₀) :
    star S.metricOp = S.metricOp := by
  unfold metricOp; rw [star_mul, hS0star]
  calc star S.op * S₀ = (star S.op * S₀ * S.op) * S.op := by rw [mul_assoc, S.sq, mul_one]
    _ = S₀ * S.op := by rw [S.preservesQ]

lemma metricOp_isUnit (S : AdmissibleInvolution S₀) : IsUnit S.metricOp :=
  coercive_isUnit S.coercPos S.uniformlyPos

lemma metricOp1_mul_relRotor (hS0star : star S₀ = S₀) (S₁ S₂ : AdmissibleInvolution S₀) :
    S₁.metricOp * relRotor S₁.op S₂.op = star S₁.op * S₂.metricOp * S₁.op := by
  unfold metricOp relRotor
  have h1 : S₀ * S₁.op = star S₁.op * S₀ := by
    have := S₁.metricOp_selfAdjoint hS0star
    unfold metricOp at this; rw [star_mul, hS0star] at this; exact this.symm
  calc (S₀ * S₁.op) * (S₂.op * S₁.op) = (star S₁.op * S₀) * (S₂.op * S₁.op) := by rw [h1]
    _ = star S₁.op * (S₀ * S₂.op) * S₁.op := by noncomm_ring

lemma metricOp1_mul_relRotor_selfAdjoint (hS0star : star S₀ = S₀)
    (S₁ S₂ : AdmissibleInvolution S₀) :
    star (S₁.metricOp * relRotor S₁.op S₂.op) = S₁.metricOp * relRotor S₁.op S₂.op := by
  rw [metricOp1_mul_relRotor hS0star S₁ S₂, star_mul, star_mul, star_star,
      S₂.metricOp_selfAdjoint hS0star, mul_assoc]

/-- Invertibility of `1 + K` for any admissible pair `(S₁, S₂)` via accretive Lax–Milgram. -/
theorem isUnit_one_add_relRotor (hS0star : star S₀ = S₀) (S₁ S₂ : AdmissibleInvolution S₀) :
    IsUnit (1 + relRotor S₁.op S₂.op) := by
  let M : W →L[ℂ] W := S₁.metricOp * (1 + relRotor S₁.op S₂.op)
  have hMcoerc : ∀ v : W, S₁.coercConst * ‖v‖ ^ 2 ≤ (⟪v, M v⟫_ℂ).re := by
    intro v
    have hsplit : M v = S₁.metricOp v + (star S₁.op * S₂.metricOp * S₁.op) v := by
      change (S₁.metricOp * (1 + relRotor S₁.op S₂.op)) v = _
      rw [mul_add, mul_one, metricOp1_mul_relRotor hS0star S₁ S₂]; rfl
    rw [hsplit, inner_add_right, Complex.add_re]
    have h1 := S₁.uniformlyPos v
    change S₁.coercConst * ‖v‖ ^ 2 ≤ (⟪v, S₁.metricOp v⟫_ℂ).re at h1
    have h2 : 0 ≤ (⟪v, (star S₁.op * S₂.metricOp * S₁.op) v⟫_ℂ).re := by
      have hinner : ⟪v, (star S₁.op * S₂.metricOp * S₁.op) v⟫_ℂ =
          ⟪S₁.op v, S₂.metricOp (S₁.op v)⟫_ℂ := by
        change ⟪v, (star S₁.op) (S₂.metricOp (S₁.op v))⟫_ℂ = _
        rw [ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_inner_right]
      rw [hinner]
      exact (mul_nonneg S₂.coercPos.le (sq_nonneg _)).trans (S₂.uniformlyPos (S₁.op v))
    linarith
  rcases S₁.metricOp_isUnit with ⟨uG, huG⟩
  rcases coercive_isUnit S₁.coercPos hMcoerc with ⟨uM, huM⟩
  have heq : 1 + relRotor S₁.op S₂.op = (↑uG⁻¹ : W →L[ℂ] W) * (↑uM : W →L[ℂ] W) := by
    rw [huM]
    change 1 + relRotor S₁.op S₂.op = (↑uG⁻¹ : W →L[ℂ] W) * (S₁.metricOp * (1 + relRotor S₁.op S₂.op))
    rw [← huG, ← mul_assoc, Units.inv_mul, one_mul]
  rw [heq]
  exact (uG⁻¹.isUnit).mul uM.isUnit

/-- Invertibility of the transition operator `Υ` for any admissible pair `(S₁, S₂)`. -/
theorem isUnit_upsilon (hS0star : star S₀ = S₀) (S₁ S₂ : AdmissibleInvolution S₀) :
    IsUnit (upsilon ℂ S₁.op S₂.op) :=
  (isUnit_upsilon_iff_isUnit_one_add_relRotor (𝕜 := ℂ) S₁.sq S₂.sq).mpr
    (isUnit_one_add_relRotor hS0star S₁ S₂)

/-- Energy-dissipation identity for the Cayley rotor in the `S₁.metricOp` inner product. -/
theorem cayley_strict_contraction_energy (hS0star : star S₀ = S₀)
    (S₁ S₂ : AdmissibleInvolution S₀) {inv1pK : W →L[ℂ] W}
    (hKL : inv1pK * (1 + relRotor S₁.op S₂.op) = 1) (u : W) :
    let w := (1 + relRotor S₁.op S₂.op) u
    (⟪w, S₁.metricOp w⟫_ℂ).re -
      (⟪cayleyRotor S₁.op S₂.op inv1pK w,
        S₁.metricOp (cayleyRotor S₁.op S₂.op inv1pK w)⟫_ℂ).re =
      4 * (⟪S₁.op u, S₂.metricOp (S₁.op u)⟫_ℂ).re := by
  intro w
  have hcay : cayleyRotor S₁.op S₂.op inv1pK w = (1 - relRotor S₁.op S₂.op) u := by
    change ((1 - relRotor S₁.op S₂.op) * inv1pK * (1 + relRotor S₁.op S₂.op)) u = _
    rw [mul_assoc, hKL, mul_one]
  rw [hcay]
  have hself := metricOp1_mul_relRotor_selfAdjoint hS0star S₁ S₂
  have hsym : ⟪relRotor S₁.op S₂.op u, S₁.metricOp u⟫_ℂ =
      ⟪u, (S₁.metricOp * relRotor S₁.op S₂.op) u⟫_ℂ := by
    have h1 : ⟪relRotor S₁.op S₂.op u, S₁.metricOp u⟫_ℂ =
        ⟪u, (star (relRotor S₁.op S₂.op) * S₁.metricOp) u⟫_ℂ := by
      change ⟪relRotor S₁.op S₂.op u, S₁.metricOp u⟫_ℂ =
        ⟪u, (star (relRotor S₁.op S₂.op)) (S₁.metricOp u)⟫_ℂ
      rw [ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_inner_right]
    have h2 : star (relRotor S₁.op S₂.op) * S₁.metricOp = S₁.metricOp * relRotor S₁.op S₂.op := by
      calc star (relRotor S₁.op S₂.op) * S₁.metricOp
          = star (relRotor S₁.op S₂.op) * star S₁.metricOp := by
              rw [S₁.metricOp_selfAdjoint hS0star]
        _ = star (S₁.metricOp * relRotor S₁.op S₂.op) := (star_mul _ _).symm
        _ = S₁.metricOp * relRotor S₁.op S₂.op := hself
    rw [h1, h2]
  have hcross : ⟪u, (S₁.metricOp * relRotor S₁.op S₂.op) u⟫_ℂ =
      ⟪S₁.op u, S₂.metricOp (S₁.op u)⟫_ℂ := by
    rw [metricOp1_mul_relRotor hS0star S₁ S₂]
    change ⟪u, (star S₁.op) (S₂.metricOp (S₁.op u))⟫_ℂ = _
    rw [ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_inner_right]
  have hw : w = u + relRotor S₁.op S₂.op u := rfl
  have hm : (1 - relRotor S₁.op S₂.op) u = u - relRotor S₁.op S₂.op u := rfl
  rw [hw, hm, map_add, map_sub, inner_add_left, inner_add_right, inner_add_right,
      inner_sub_left, inner_sub_right, inner_sub_right]
  simp only [Complex.add_re, Complex.sub_re]
  have hKu : ⟪u, S₁.metricOp (relRotor S₁.op S₂.op u)⟫_ℂ =
      ⟪u, (S₁.metricOp * relRotor S₁.op S₂.op) u⟫_ℂ := rfl
  rw [hKu, hsym, hcross]
  ring

/-- **Proposition A.26 (Uniform Strict Contraction of `angC` with `0 < δ < 1`):**
for any admissible pair `(S₁, S₂)` over `[CompleteSpace W]`, `angC` is a uniform
strict contraction in the `S₁.metricOp` energy norm. -/
theorem angC_uniform_strict_contraction (hS0star : star S₀ = S₀)
    (S₁ S₂ : AdmissibleInvolution S₀) {inv1pK : W →L[ℂ] W}
    (hKL : inv1pK * (1 + relRotor S₁.op S₂.op) = 1)
    (hKR : (1 + relRotor S₁.op S₂.op) * inv1pK = 1) :
    ∃ δ : ℝ, 0 < δ ∧ δ < 1 ∧ ∀ w : W,
      (⟪angC ℂ S₁.op S₂.op inv1pK w,
        S₁.metricOp (angC ℂ S₁.op S₂.op inv1pK w)⟫_ℂ).re ≤
        (1 - δ) * (⟪w, S₁.metricOp w⟫_ℂ).re := by
  let C_norm : ℝ := (‖S₁.metricOp‖ + 1) * (‖1 + relRotor S₁.op S₂.op‖ + 1) ^ 2 * (‖S₁.op‖ + 1) ^ 2
  have hC_pos : 0 < C_norm := by positivity
  let δ : ℝ := min (1 / 2) (4 * S₂.coercConst / C_norm)
  have hδ_pos : 0 < δ := lt_min (by norm_num) (div_pos (by linarith [S₂.coercPos]) hC_pos)
  have hδ_lt : δ < 1 := (min_le_left _ _).trans_lt (by norm_num)
  refine ⟨δ, hδ_pos, hδ_lt, fun w => ?_⟩
  let u := inv1pK w
  have hwu : (1 + relRotor S₁.op S₂.op) u = w := by
    change ((1 + relRotor S₁.op S₂.op) * inv1pK) w = w; rw [hKR]; rfl
  have hen := cayley_strict_contraction_energy hS0star S₁ S₂ hKL u
  dsimp only at hen; rw [hwu] at hen
  have hu_eq : u = S₁.op (S₁.op u) := by change u = (S₁.op * S₁.op) u; rw [S₁.sq]; rfl
  have hnorm_u : ‖u‖ ≤ (‖S₁.op‖ + 1) * ‖S₁.op u‖ := by
    calc ‖u‖ = ‖S₁.op (S₁.op u)‖ := by rw [← hu_eq]
      _ ≤ ‖S₁.op‖ * ‖S₁.op u‖ := S₁.op.le_opNorm (S₁.op u)
      _ ≤ (‖S₁.op‖ + 1) * ‖S₁.op u‖ := by nlinarith [norm_nonneg (S₁.op u)]
  have hnorm_w : ‖w‖ ≤ ((‖1 + relRotor S₁.op S₂.op‖ + 1) * (‖S₁.op‖ + 1)) * ‖S₁.op u‖ := by
    calc ‖w‖ = ‖(1 + relRotor S₁.op S₂.op) u‖ := by rw [← hwu]
      _ ≤ ‖1 + relRotor S₁.op S₂.op‖ * ‖u‖ := (1 + relRotor S₁.op S₂.op).le_opNorm u
      _ ≤ (‖1 + relRotor S₁.op S₂.op‖ + 1) * ‖u‖ := by nlinarith [norm_nonneg u]
      _ ≤ (‖1 + relRotor S₁.op S₂.op‖ + 1) * ((‖S₁.op‖ + 1) * ‖S₁.op u‖) :=
            mul_le_mul_of_nonneg_left hnorm_u (by positivity)
      _ = ((‖1 + relRotor S₁.op S₂.op‖ + 1) * (‖S₁.op‖ + 1)) * ‖S₁.op u‖ := by ring
  have hw1_upper : (⟪w, S₁.metricOp w⟫_ℂ).re ≤ C_norm * ‖S₁.op u‖ ^ 2 := by
    have h1 : (⟪w, S₁.metricOp w⟫_ℂ).re ≤ ‖w‖ * ‖S₁.metricOp w‖ :=
      (Complex.re_le_norm _).trans (norm_inner_le_norm w _)
    have h2 : ‖w‖ * ‖S₁.metricOp w‖ ≤ (‖S₁.metricOp‖ + 1) * ‖w‖ ^ 2 := by
      have := S₁.metricOp.le_opNorm w; nlinarith [norm_nonneg w]
    have h3 : ‖w‖ ^ 2 ≤ (((‖1 + relRotor S₁.op S₂.op‖ + 1) * (‖S₁.op‖ + 1)) * ‖S₁.op u‖) ^ 2 := by
      rw [pow_two, pow_two]
      exact mul_le_mul hnorm_w hnorm_w (norm_nonneg w) (by positivity)
    calc (⟪w, S₁.metricOp w⟫_ℂ).re ≤ (‖S₁.metricOp‖ + 1) * ‖w‖ ^ 2 := h1.trans h2
      _ ≤ (‖S₁.metricOp‖ + 1) *
            (((‖1 + relRotor S₁.op S₂.op‖ + 1) * (‖S₁.op‖ + 1)) * ‖S₁.op u‖) ^ 2 :=
            mul_le_mul_of_nonneg_left h3 (by positivity)
      _ = C_norm * ‖S₁.op u‖ ^ 2 := by dsimp [C_norm]; ring
  have hpyth : (⟪angC ℂ S₁.op S₂.op inv1pK w,
      S₁.metricOp (angC ℂ S₁.op S₂.op inv1pK w)⟫_ℂ).re ≤
      (⟪cayleyRotor S₁.op S₂.op inv1pK w,
        S₁.metricOp (cayleyRotor S₁.op S₂.op inv1pK w)⟫_ℂ).re := by
    let cw := angC ℂ S₁.op S₂.op inv1pK w
    let dw := angD ℂ S₁.op S₂.op inv1pK w
    have hS1G1 : star S₁.op * S₁.metricOp = S₁.metricOp * S₁.op := by
      unfold metricOp; rw [← mul_assoc, S₁.preservesQ, mul_assoc, S₁.sq, mul_one]
    have hP1pG1 : star (projPlus ℂ S₁.op) * S₁.metricOp = S₁.metricOp * projPlus ℂ S₁.op := by
      unfold projPlus
      rw [star_smul, star_add, star_one, smul_mul_assoc, mul_smul_comm]
      have h2 : star ((2 : ℂ)⁻¹) = (2 : ℂ)⁻¹ := by simp
      rw [h2]; congr 1
      calc (1 + star S₁.op) * S₁.metricOp = S₁.metricOp + star S₁.op * S₁.metricOp := by noncomm_ring
        _ = S₁.metricOp * (1 + S₁.op) := by rw [hS1G1]; noncomm_ring
    have hPc : projPlus ℂ S₁.op cw = cw := by
      change (projPlus ℂ S₁.op * angC ℂ S₁.op S₂.op inv1pK) w = cw
      unfold angC; rw [← mul_assoc, ← mul_assoc, projPlus_idem S₁.sq]; rfl
    have hPd : projPlus ℂ S₁.op dw = 0 := by
      change (projPlus ℂ S₁.op * angD ℂ S₁.op S₂.op inv1pK) w = 0
      unfold angD; rw [← mul_assoc, ← mul_assoc, projPlus_mul_projMinus S₁.sq]; simp
    have horth1 : ⟪cw, S₁.metricOp dw⟫_ℂ = 0 := by
      rw [← hPc]
      have hadj : ⟪projPlus ℂ S₁.op cw, S₁.metricOp dw⟫_ℂ =
          ⟪cw, (star (projPlus ℂ S₁.op) * S₁.metricOp) dw⟫_ℂ := by
        change ⟪projPlus ℂ S₁.op cw, S₁.metricOp dw⟫_ℂ =
          ⟪cw, (star (projPlus ℂ S₁.op)) (S₁.metricOp dw)⟫_ℂ
        rw [ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_inner_right]
      rw [hadj, hP1pG1]
      change ⟪cw, S₁.metricOp (projPlus ℂ S₁.op dw)⟫_ℂ = 0
      rw [hPd, map_zero, inner_zero_right]
    have horth2 : ⟪dw, S₁.metricOp cw⟫_ℂ = 0 := by
      have hsym : ⟪dw, S₁.metricOp cw⟫_ℂ = (starRingEnd ℂ) ⟪cw, S₁.metricOp dw⟫_ℂ := by
        have hadj : ⟪S₁.metricOp dw, cw⟫_ℂ = ⟪dw, S₁.metricOp cw⟫_ℂ := by
          nth_rw 2 [← S₁.metricOp_selfAdjoint hS0star]
          rw [ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_inner_right]
        rw [← hadj, inner_conj_symm]
      rw [hsym, horth1, map_zero]
    have hd_nn : 0 ≤ (⟪dw, S₁.metricOp dw⟫_ℂ).re :=
      (mul_nonneg S₁.coercPos.le (sq_nonneg _)).trans (S₁.uniformlyPos dw)
    have hsplit : cayleyRotor S₁.op S₂.op inv1pK w = cw + dw := by
      rw [cayleyRotor_eq_angC_add_angD (𝕜 := ℂ) S₁.sq S₂.sq hKL hKR]; rfl
    rw [hsplit, map_add, inner_add_left, inner_add_right, inner_add_right, horth1, horth2]
    simp only [Complex.add_re, Complex.zero_re]
    linarith
  have hw_nn : 0 ≤ (⟪w, S₁.metricOp w⟫_ℂ).re :=
    (mul_nonneg S₁.coercPos.le (sq_nonneg _)).trans (S₁.uniformlyPos w)
  have hδ_le : δ ≤ 4 * S₂.coercConst / C_norm := min_le_right _ _
  have hkey1 : δ * (⟪w, S₁.metricOp w⟫_ℂ).re ≤
      (4 * S₂.coercConst / C_norm) * (⟪w, S₁.metricOp w⟫_ℂ).re :=
    mul_le_mul_of_nonneg_right hδ_le hw_nn
  have hkey2 : (4 * S₂.coercConst / C_norm) * (⟪w, S₁.metricOp w⟫_ℂ).re ≤
      4 * S₂.coercConst * ‖S₁.op u‖ ^ 2 := by
    have hcoeff_pos : 0 < 4 * S₂.coercConst / C_norm :=
      div_pos (by linarith [S₂.coercPos]) hC_pos
    have hmul := mul_le_mul_of_nonneg_left hw1_upper hcoeff_pos.le
    have hsimp : (4 * S₂.coercConst / C_norm) * (C_norm * ‖S₁.op u‖ ^ 2) =
        4 * S₂.coercConst * ‖S₁.op u‖ ^ 2 := by field_simp [hC_pos.ne']
    linarith
  have hpos2 : 4 * S₂.coercConst * ‖S₁.op u‖ ^ 2 ≤
      4 * (⟪S₁.op u, S₂.metricOp (S₁.op u)⟫_ℂ).re := by
    have h2 := S₂.uniformlyPos (S₁.op u)
    change S₂.coercConst * ‖S₁.op u‖ ^ 2 ≤ (⟪S₁.op u, S₂.metricOp (S₁.op u)⟫_ℂ).re at h2
    linarith
  linarith [hpyth, hen, hkey1, hkey2, hpos2]

/-- **Proposition A.26 (Adjoint Identity):** `c^{*₁} = d` with respect to `(·|·)₁`. -/
theorem angC_adjoint_eq_angD (hS0star : star S₀ = S₀) (S₁ S₂ : AdmissibleInvolution S₀)
    {inv1pK : W →L[ℂ] W}
    (hKL : inv1pK * (1 + relRotor S₁.op S₂.op) = 1)
    (hKR : (1 + relRotor S₁.op S₂.op) * inv1pK = 1) (v w : W) :
    ⟪v, S₁.metricOp (angC ℂ S₁.op S₂.op inv1pK w)⟫_ℂ =
      ⟪angD ℂ S₁.op S₂.op inv1pK v, S₁.metricOp w⟫_ℂ := by
  have hG1star := S₁.metricOp_selfAdjoint hS0star
  have hS1G1 : star S₁.op * S₁.metricOp = S₁.metricOp * S₁.op := by
    unfold metricOp; rw [← mul_assoc, S₁.preservesQ, mul_assoc, S₁.sq, mul_one]
  have hP1pG1 : star (projPlus ℂ S₁.op) * S₁.metricOp = S₁.metricOp * projPlus ℂ S₁.op := by
    unfold projPlus
    rw [star_smul, star_add, star_one, smul_mul_assoc, mul_smul_comm]
    have h2 : star ((2 : ℂ)⁻¹) = (2 : ℂ)⁻¹ := by simp
    rw [h2]; congr 1
    calc (1 + star S₁.op) * S₁.metricOp = S₁.metricOp + star S₁.op * S₁.metricOp := by noncomm_ring
      _ = S₁.metricOp * (1 + S₁.op) := by rw [hS1G1]; noncomm_ring
  have hP1mG1 : star (projMinus ℂ S₁.op) * S₁.metricOp = S₁.metricOp * projMinus ℂ S₁.op := by
    unfold projMinus
    rw [star_smul, star_sub, star_one, smul_mul_assoc, mul_smul_comm]
    have h2 : star ((2 : ℂ)⁻¹) = (2 : ℂ)⁻¹ := by simp
    rw [h2]; congr 1
    calc (1 - star S₁.op) * S₁.metricOp = S₁.metricOp - star S₁.op * S₁.metricOp := by noncomm_ring
      _ = S₁.metricOp * (1 - S₁.op) := by rw [hS1G1]; noncomm_ring
  have hKG1 : star (relRotor S₁.op S₂.op) * S₁.metricOp = S₁.metricOp * relRotor S₁.op S₂.op := by
    calc star (relRotor S₁.op S₂.op) * S₁.metricOp
        = star (relRotor S₁.op S₂.op) * star S₁.metricOp := by rw [hG1star]
      _ = star (S₁.metricOp * relRotor S₁.op S₂.op) := (star_mul _ _).symm
      _ = S₁.metricOp * relRotor S₁.op S₂.op := metricOp1_mul_relRotor_selfAdjoint hS0star S₁ S₂
  have hinvG1 : star inv1pK * S₁.metricOp = S₁.metricOp * inv1pK := by
    have hstarKR : star inv1pK * (1 + star (relRotor S₁.op S₂.op)) = 1 := by
      have := congrArg star hKR; simpa [star_mul, star_add, star_one] using this
    calc star inv1pK * S₁.metricOp
        = star inv1pK * S₁.metricOp * ((1 + relRotor S₁.op S₂.op) * inv1pK) := by rw [hKR, mul_one]
      _ = star inv1pK * (S₁.metricOp * (1 + relRotor S₁.op S₂.op)) * inv1pK := by noncomm_ring
      _ = star inv1pK * ((1 + star (relRotor S₁.op S₂.op)) * S₁.metricOp) * inv1pK := by
            rw [mul_add, mul_one, ← hKG1, add_mul, one_mul]
      _ = (star inv1pK * (1 + star (relRotor S₁.op S₂.op))) * S₁.metricOp * inv1pK := by noncomm_ring
      _ = S₁.metricOp * inv1pK := by rw [hstarKR, one_mul]
  have hcomm_inv : inv1pK * (1 - relRotor S₁.op S₂.op) = (1 - relRotor S₁.op S₂.op) * inv1pK := by
    have h1m1p : (1 - relRotor S₁.op S₂.op) * (1 + relRotor S₁.op S₂.op) =
        (1 + relRotor S₁.op S₂.op) * (1 - relRotor S₁.op S₂.op) := by noncomm_ring
    calc inv1pK * (1 - relRotor S₁.op S₂.op)
        = inv1pK * (1 - relRotor S₁.op S₂.op) * ((1 + relRotor S₁.op S₂.op) * inv1pK) := by
            rw [hKR, mul_one]
      _ = inv1pK * ((1 + relRotor S₁.op S₂.op) * (1 - relRotor S₁.op S₂.op)) * inv1pK := by
            rw [← mul_assoc, mul_assoc (inv1pK) (1 - relRotor S₁.op S₂.op) _, h1m1p]
      _ = (inv1pK * (1 + relRotor S₁.op S₂.op)) * (1 - relRotor S₁.op S₂.op) * inv1pK := by
            noncomm_ring
      _ = (1 - relRotor S₁.op S₂.op) * inv1pK := by rw [hKL, one_mul]
  have hCG1 : star (cayleyRotor S₁.op S₂.op inv1pK) * S₁.metricOp =
      S₁.metricOp * cayleyRotor S₁.op S₂.op inv1pK := by
    unfold cayleyRotor
    rw [star_mul, star_sub, star_one]
    calc star inv1pK * (1 - star (relRotor S₁.op S₂.op)) * S₁.metricOp
        = star inv1pK * (S₁.metricOp - star (relRotor S₁.op S₂.op) * S₁.metricOp) := by noncomm_ring
      _ = star inv1pK * (S₁.metricOp - S₁.metricOp * relRotor S₁.op S₂.op) := by rw [hKG1]
      _ = (star inv1pK * S₁.metricOp) * (1 - relRotor S₁.op S₂.op) := by noncomm_ring
      _ = S₁.metricOp * (inv1pK * (1 - relRotor S₁.op S₂.op)) := by rw [hinvG1, mul_assoc]
      _ = S₁.metricOp * ((1 - relRotor S₁.op S₂.op) * inv1pK) := by rw [hcomm_inv]
  have hDG1 : star (angD ℂ S₁.op S₂.op inv1pK) * S₁.metricOp =
      S₁.metricOp * angC ℂ S₁.op S₂.op inv1pK := by
    unfold angD angC
    rw [star_mul, star_mul]
    calc star (projPlus ℂ S₁.op) * star (cayleyRotor S₁.op S₂.op inv1pK) *
            star (projMinus ℂ S₁.op) * S₁.metricOp
        = star (projPlus ℂ S₁.op) * star (cayleyRotor S₁.op S₂.op inv1pK) *
            (star (projMinus ℂ S₁.op) * S₁.metricOp) := by noncomm_ring
      _ = star (projPlus ℂ S₁.op) * (star (cayleyRotor S₁.op S₂.op inv1pK) * S₁.metricOp) *
            projMinus ℂ S₁.op := by rw [hP1mG1]; noncomm_ring
      _ = (star (projPlus ℂ S₁.op) * S₁.metricOp) * cayleyRotor S₁.op S₂.op inv1pK *
            projMinus ℂ S₁.op := by rw [hCG1]; noncomm_ring
      _ = S₁.metricOp * (projPlus ℂ S₁.op * cayleyRotor S₁.op S₂.op inv1pK * projMinus ℂ S₁.op) := by
            rw [hP1pG1]; noncomm_ring
  symm
  calc ⟪angD ℂ S₁.op S₂.op inv1pK v, S₁.metricOp w⟫_ℂ
      = ⟪v, (star (angD ℂ S₁.op S₂.op inv1pK)) (S₁.metricOp w)⟫_ℂ := by
          rw [ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_inner_right]
    _ = ⟪v, (star (angD ℂ S₁.op S₂.op inv1pK) * S₁.metricOp) w⟫_ℂ := rfl
    _ = ⟪v, (S₁.metricOp * angC ℂ S₁.op S₂.op inv1pK) w⟫_ℂ := by rw [hDG1]
    _ = ⟪v, S₁.metricOp (angC ℂ S₁.op S₂.op inv1pK w)⟫_ℂ := rfl

end AdmissibleInvolution

end KreinHilbert

/-! ### Part 3. Concrete Non-Vacuity Witness on `EuclideanSpace ℂ (Fin 2)` -/

section Witness

open scoped InnerProductSpace

/-- Two-qubit / two-mode complex Hilbert space carrier `W₂ = ℂ²`. -/
abbrev W₂ := EuclideanSpace ℂ (Fin 2)

/-- Explicit 2×2 complex linear operator on `W₂` given by matrix entries `![![a, b], ![c, d]]`. -/
noncomputable def mkOp2 (a b c d : ℂ) : W₂ →L[ℂ] W₂ :=
  LinearMap.mkContinuous
    { toFun := fun v => (WithLp.equiv 2 (Fin 2 → ℂ)).symm ![a * v 0 + b * v 1, c * v 0 + d * v 1]
      map_add' := fun u v => by
        ext i
        fin_cases i <;> simp <;> ring
      map_smul' := fun r v => by
        ext i
        fin_cases i <;> simp <;> ring }
    (‖a‖ + ‖b‖ + ‖c‖ + ‖d‖)
    (fun v => by
      have hv0 : ‖v 0‖ ≤ ‖v‖ := PiLp.norm_apply_le v 0
      have hv1 : ‖v 1‖ ≤ ‖v‖ := PiLp.norm_apply_le v 1
      have h0 : ‖a * v 0 + b * v 1‖ ≤ (‖a‖ + ‖b‖) * ‖v‖ := by
        calc ‖a * v 0 + b * v 1‖
            ≤ ‖a * v 0‖ + ‖b * v 1‖ := norm_add_le _ _
          _ = ‖a‖ * ‖v 0‖ + ‖b‖ * ‖v 1‖ := by simp
          _ ≤ ‖a‖ * ‖v‖ + ‖b‖ * ‖v‖ := by gcongr
          _ = (‖a‖ + ‖b‖) * ‖v‖ := by ring
      have h1 : ‖c * v 0 + d * v 1‖ ≤ (‖c‖ + ‖d‖) * ‖v‖ := by
        calc ‖c * v 0 + d * v 1‖
            ≤ ‖c * v 0‖ + ‖d * v 1‖ := norm_add_le _ _
          _ = ‖c‖ * ‖v 0‖ + ‖d‖ * ‖v 1‖ := by simp
          _ ≤ ‖c‖ * ‖v‖ + ‖d‖ * ‖v‖ := by gcongr
          _ = (‖c‖ + ‖d‖) * ‖v‖ := by ring
      have hsq : ‖(WithLp.equiv 2 (Fin 2 → ℂ)).symm ![a * v 0 + b * v 1, c * v 0 + d * v 1]‖ ^ 2 ≤
          ((‖a‖ + ‖b‖ + ‖c‖ + ‖d‖) * ‖v‖) ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
        change ‖a * v 0 + b * v 1‖ ^ 2 + ‖c * v 0 + d * v 1‖ ^ 2 ≤ _
        have hn0 : 0 ≤ ‖a * v 0 + b * v 1‖ := norm_nonneg _
        have hn1 : 0 ≤ ‖c * v 0 + d * v 1‖ := norm_nonneg _
        nlinarith [mul_nonneg hn0 hn1]
      exact (abs_le_of_sq_le_sq' hsq (by positivity)).2)

@[simp]
lemma mkOp2_apply_zero (a b c d : ℂ) (v : W₂) :
    (mkOp2 a b c d v) 0 = a * v 0 + b * v 1 := rfl

@[simp]
lemma mkOp2_apply_one (a b c d : ℂ) (v : W₂) :
    (mkOp2 a b c d v) 1 = c * v 0 + d * v 1 := rfl

lemma mkOp2_mul (a₁ b₁ c₁ d₁ a₂ b₂ c₂ d₂ : ℂ) :
    mkOp2 a₁ b₁ c₁ d₁ * mkOp2 a₂ b₂ c₂ d₂ =
      mkOp2 (a₁ * a₂ + b₁ * c₂) (a₁ * b₂ + b₁ * d₂)
            (c₁ * a₂ + d₁ * c₂) (c₁ * b₂ + d₁ * d₂) := by
  ext v i
  change (mkOp2 a₁ b₁ c₁ d₁ (mkOp2 a₂ b₂ c₂ d₂ v)) i = _
  fin_cases i <;> simp <;> ring

lemma mkOp2_one : mkOp2 1 0 0 1 = (1 : W₂ →L[ℂ] W₂) := by
  ext v i
  fin_cases i <;> simp

lemma mkOp2_add (a₁ b₁ c₁ d₁ a₂ b₂ c₂ d₂ : ℂ) :
    mkOp2 a₁ b₁ c₁ d₁ + mkOp2 a₂ b₂ c₂ d₂ =
      mkOp2 (a₁ + a₂) (b₁ + b₂) (c₁ + c₂) (d₁ + d₂) := by
  ext v i
  fin_cases i <;> simp <;> ring

lemma inner_w2 (x y : W₂) :
    ⟪x, y⟫_ℂ = star (x 0) * y 0 + star (x 1) * y 1 := by
  rw [EuclideanSpace.inner_eq_star_dotProduct]
  simp only [dotProduct, Fin.sum_univ_two, Pi.star_apply]
  ring

lemma mkOp2_star (a b c d : ℂ) :
    star (mkOp2 a b c d) = mkOp2 (star a) (star c) (star b) (star d) := by
  apply ContinuousLinearMap.ext
  intro v
  apply ext_inner_left ℂ
  intro u
  have hadj : ⟪u, (star (mkOp2 a b c d)) v⟫_ℂ = ⟪mkOp2 a b c d u, v⟫_ℂ := by
    rw [ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_inner_right]
  rw [hadj, inner_w2, inner_w2]
  simp only [mkOp2_apply_zero, mkOp2_apply_one, star_add, star_mul]
  ring

/-- Fundamental Krein symmetry `S₀ = diag(1, -1)` on `W₂`. -/
noncomputable def witnessS₀ : W₂ →L[ℂ] W₂ := mkOp2 1 0 0 (-1)

theorem witnessS₀_selfAdjoint : star witnessS₀ = witnessS₀ := by
  unfold witnessS₀
  rw [mkOp2_star]
  simp

/-- First admissible involution `S₁ = diag(1, -1) = S₀`, with `S₀ S₁ = 1`. -/
noncomputable def witnessS₁ : AdmissibleInvolution witnessS₀ where
  op := mkOp2 1 0 0 (-1)
  sq := by rw [mkOp2_mul]; norm_num; exact mkOp2_one
  preservesQ := by
    unfold witnessS₀
    rw [mkOp2_star, mkOp2_mul, mkOp2_mul]
    norm_num
  coercConst := 1
  coercPos := by norm_num
  uniformlyPos := fun v => by
    unfold witnessS₀
    rw [mkOp2_mul]
    have hid : mkOp2 (1 * 1 + 0 * 0) (1 * 0 + 0 * -1) (0 * 1 + -1 * 0) (0 * 0 + -1 * -1) =
        (1 : W₂ →L[ℂ] W₂) := by
      norm_num; exact mkOp2_one
    have h1v : (1 : W₂ →L[ℂ] W₂) v = v := rfl
    rw [hid, h1v, ← RCLike.re_eq_complex_re, inner_self_eq_norm_sq, one_mul]

/-- Second admissible involution `S₂ = [[5/4, 3/4], [-3/4, -5/4]]` (hyperbolic boost),
strictly distinct from `witnessS₁`, with `S₀ S₂ = [[5/4, 3/4], [3/4, 5/4]] ≥ (1/2) I`. -/
noncomputable def witnessS₂ : AdmissibleInvolution witnessS₀ where
  op := mkOp2 (5 / 4) (3 / 4) (-3 / 4) (-5 / 4)
  sq := by rw [mkOp2_mul]; norm_num; exact mkOp2_one
  preservesQ := by
    unfold witnessS₀
    rw [mkOp2_star, mkOp2_mul, mkOp2_mul]
    norm_num
  coercConst := 1 / 2
  coercPos := by norm_num
  uniformlyPos := fun v => by
    unfold witnessS₀
    rw [mkOp2_mul, inner_w2]
    have hnorm : ‖v‖ ^ 2 = ‖v 0‖ ^ 2 + ‖v 1‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
    have hre_sq : ∀ z : ℂ, (star z * z).re = ‖z‖ ^ 2 := fun z => by
      have hz := Complex.mul_conj z
      rw [Complex.star_def, mul_comm]
      have hre := congrArg Complex.re hz
      rw [Complex.normSq_eq_norm_sq, Complex.ofReal_re] at hre
      exact hre
    have hre0 := hre_sq (v 0)
    have hre1 := hre_sq (v 1)
    have hre_sum := hre_sq (v 0 + v 1)
    have hcalc : star (v 0) * (mkOp2 (1 * (5 / 4) + 0 * (-3 / 4)) (1 * (3 / 4) + 0 * (-5 / 4))
          (0 * (5 / 4) + -1 * (-3 / 4)) (0 * (3 / 4) + -1 * (-5 / 4)) v 0) +
        star (v 1) * (mkOp2 (1 * (5 / 4) + 0 * (-3 / 4)) (1 * (3 / 4) + 0 * (-5 / 4))
          (0 * (5 / 4) + -1 * (-3 / 4)) (0 * (3 / 4) + -1 * (-5 / 4)) v 1) =
        (1 / 2 : ℂ) * (star (v 0) * v 0 + star (v 1) * v 1) +
        (3 / 4 : ℂ) * (star (v 0 + v 1) * (v 0 + v 1)) := by
      simp only [mkOp2_apply_zero, mkOp2_apply_one, star_add]
      ring
    rw [hcalc, Complex.add_re]
    have hre_a : ((1 / 2 : ℂ) * (star (v 0) * v 0 + star (v 1) * v 1)).re =
        (1 / 2 : ℝ) * ‖v‖ ^ 2 := by
      have hhalf : (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) := by norm_num
      rw [hhalf, Complex.re_ofReal_mul, Complex.add_re, hre0, hre1, hnorm]
    have hre_b : ((3 / 4 : ℂ) * (star (v 0 + v 1) * (v 0 + v 1))).re =
        (3 / 4 : ℝ) * ‖v 0 + v 1‖ ^ 2 := by
      have h34 : (3 / 4 : ℂ) = ((3 / 4 : ℝ) : ℂ) := by norm_num
      rw [h34, Complex.re_ofReal_mul, hre_sum]
    rw [hre_a, hre_b]
    have hnn : 0 ≤ (3 / 4 : ℝ) * ‖v 0 + v 1‖ ^ 2 := by positivity
    linarith

theorem witness_distinct : witnessS₁.op ≠ witnessS₂.op := by
  intro h
  have h01 := congrArg (fun T : W₂ →L[ℂ] W₂ => T ((WithLp.equiv 2 (Fin 2 → ℂ)).symm ![0, 1]) 0) h
  change (witnessS₁.op ((WithLp.equiv 2 (Fin 2 → ℂ)).symm ![0, 1])) 0 =
    (witnessS₂.op ((WithLp.equiv 2 (Fin 2 → ℂ)).symm ![0, 1])) 0 at h01
  simp only [witnessS₁, witnessS₂, mkOp2_apply_zero] at h01
  norm_num at h01

/-- Explicit inverse `(1 + K)⁻¹ = [[1/2, 1/6], [1/6, 1/2]]` for the concrete witness pair. -/
noncomputable def witnessInv1pK : W₂ →L[ℂ] W₂ := mkOp2 (1 / 2) (1 / 6) (1 / 6) (1 / 2)

lemma witnessInv1pK_left :
    witnessInv1pK * (1 + relRotor witnessS₁.op witnessS₂.op) = 1 := by
  have hS1op : witnessS₁.op = mkOp2 1 0 0 (-1) := rfl
  have hS2op : witnessS₂.op = mkOp2 (5 / 4) (3 / 4) (-3 / 4) (-5 / 4) := rfl
  unfold witnessInv1pK relRotor
  rw [hS1op, hS2op, mkOp2_mul, ← mkOp2_one, mkOp2_add, mkOp2_mul]
  congr 1 <;> norm_num

lemma witnessInv1pK_right :
    (1 + relRotor witnessS₁.op witnessS₂.op) * witnessInv1pK = 1 := by
  have hS1op : witnessS₁.op = mkOp2 1 0 0 (-1) := rfl
  have hS2op : witnessS₂.op = mkOp2 (5 / 4) (3 / 4) (-3 / 4) (-5 / 4) := rfl
  unfold witnessInv1pK relRotor
  rw [hS1op, hS2op, mkOp2_mul, ← mkOp2_one, mkOp2_add, mkOp2_mul]
  congr 1 <;> norm_num

section
attribute [local irreducible] mkOp2 witnessS₀ witnessS₁ witnessS₂ witnessInv1pK

/-- Non-vacuity witness for `AdmissibleInvolution.isUnit_one_add_relRotor` on `W₂`. -/
theorem witness_isUnit_one_add_relRotor :
    IsUnit (1 + relRotor witnessS₁.op witnessS₂.op) :=
  AdmissibleInvolution.isUnit_one_add_relRotor witnessS₀_selfAdjoint witnessS₁ witnessS₂

/-- Non-vacuity witness for `AdmissibleInvolution.isUnit_upsilon` on `W₂`. -/
theorem witness_isUnit_upsilon :
    IsUnit (upsilon ℂ witnessS₁.op witnessS₂.op) :=
  AdmissibleInvolution.isUnit_upsilon witnessS₀_selfAdjoint witnessS₁ witnessS₂

/-- Non-vacuity witness for `AdmissibleInvolution.angC_uniform_strict_contraction` on `W₂`. -/
theorem witness_angC_uniform_strict_contraction :
    ∃ δ : ℝ, 0 < δ ∧ δ < 1 ∧ ∀ w : W₂,
      (⟪angC ℂ witnessS₁.op witnessS₂.op witnessInv1pK w,
        witnessS₁.metricOp (angC ℂ witnessS₁.op witnessS₂.op witnessInv1pK w)⟫_ℂ).re ≤
        (1 - δ) * (⟪w, witnessS₁.metricOp w⟫_ℂ).re := by
  exact @AdmissibleInvolution.angC_uniform_strict_contraction W₂ _ _ _ witnessS₀
    witnessS₀_selfAdjoint witnessS₁ witnessS₂ witnessInv1pK
    witnessInv1pK_left witnessInv1pK_right

/-- Non-vacuity witness for `AdmissibleInvolution.angC_adjoint_eq_angD` on `W₂`. -/
theorem witness_angC_adjoint_eq_angD (v w : W₂) :
    ⟪v, witnessS₁.metricOp (angC ℂ witnessS₁.op witnessS₂.op witnessInv1pK w)⟫_ℂ =
      ⟪angD ℂ witnessS₁.op witnessS₂.op witnessInv1pK v, witnessS₁.metricOp w⟫_ℂ := by
  exact @AdmissibleInvolution.angC_adjoint_eq_angD W₂ _ _ _ witnessS₀
    witnessS₀_selfAdjoint witnessS₁ witnessS₂ witnessInv1pK
    witnessInv1pK_left witnessInv1pK_right v w

end

end Witness

end InfoGeometry.OperatorAlgebra.KreinAdmissibleContraction
