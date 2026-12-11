/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/

import InfoGeometry.Geometry.RealGrassmannTangent
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Tactic

/-!
# Normal Bundle, Cartan Symmetric-Space Brackets, and Geodesic Curve on Real Grassmannians

Extends `InfoGeometry.Geometry.RealGrassmannTangent` with:

1. **Normal subspace & 3-way orthogonal Frobenius Pythagoras:**
   `normalSubspace P := {N | N.IsSymm ∧ P * N = N * P}`, `normalProjection P X := evenPart P (symmetrize X)`,
   `symmetrize X = tangentProjection P X + normalProjection P X`,
   `skewSymmetrize X + symmetrize X = X`, and
   `‖X‖_F² = ‖skewSymmetrize X‖_F² + ‖tangentProjection P X‖_F² + ‖normalProjection P X‖_F²`.
2. **Cartan symmetric-space bracket relations:**
   for any `H₁, H₂ ∈ tangentSubspace P`,
   `H₁ * H₂ + H₂ * H₁ ∈ normalSubspace P`, while the commutator `H₁ * H₂ - H₂ * H₁`
   is skew-symmetric and commutes with `P` (`[𝔪, 𝔪] ⊆ 𝔨`).
3. **Grassmann chordal metric & secant rigidity:**
   `chordalDistSq P Q = Tr Q + Tr P - 2 Tr(P * Q)` and
   `‖tangentProjection P (Q - P)‖_F² ≤ chordalDistSq P Q` with equality iff `Q = P`.
4. **Rank-1 projector curve on `Matrix (Fin 2) (Fin 2) ℝ`:**
   `projAngle θ` satisfies symmetry, idempotence, exact entrywise `HasDerivAt`
   tangency, exact acceleration `2 • (1 - 2 • projAngle θ)` normal to the
   Grassmannian, constant squared Frobenius speed `2`, and chordal distance
   `2 * sin²(θ - φ)`.
-/

set_option autoImplicit false

noncomputable section

namespace InfoGeometry.Geometry.RealGrassmannNormalAndGeodesic

open InfoGeometry.Core.IdempotentCartan
open InfoGeometry.Core.PeirceDecomposition
open InfoGeometry.Core.PeirceTangent
open InfoGeometry.Geometry.RealGrassmannTangent
open scoped Matrix

/-! ## 1. Pure scalar helpers (strictly isolated from matrix carriers) -/

private lemma scalar_eq_zero_of_eq_neg {x : ℝ} (h : x = -x) : x = 0 :=
  eq_zero_of_neg_eq h.symm

private lemma scalar_half_sq_cos_add_sin (θ : ℝ) :
    (Real.cos θ ^ 2) * (Real.cos θ ^ 2) + (Real.cos θ * Real.sin θ) * (Real.cos θ * Real.sin θ) =
      Real.cos θ ^ 2 := by
  have h := Real.cos_sq_add_sin_sq θ
  calc
    (Real.cos θ ^ 2) * (Real.cos θ ^ 2) + (Real.cos θ * Real.sin θ) * (Real.cos θ * Real.sin θ) =
        Real.cos θ ^ 2 * (Real.cos θ ^ 2 + Real.sin θ ^ 2) := by ring
    _ = Real.cos θ ^ 2 := by rw [h, mul_one]

private lemma scalar_cos_sin_idemp (θ : ℝ) :
    (Real.cos θ ^ 2) * (Real.cos θ * Real.sin θ) +
        (Real.cos θ * Real.sin θ) * (Real.sin θ ^ 2) =
      Real.cos θ * Real.sin θ := by
  have h := Real.cos_sq_add_sin_sq θ
  calc
    (Real.cos θ ^ 2) * (Real.cos θ * Real.sin θ) +
        (Real.cos θ * Real.sin θ) * (Real.sin θ ^ 2) =
        (Real.cos θ * Real.sin θ) * (Real.cos θ ^ 2 + Real.sin θ ^ 2) := by ring
    _ = Real.cos θ * Real.sin θ := by rw [h, mul_one]

private lemma scalar_sin_sq_idemp (θ : ℝ) :
    (Real.cos θ * Real.sin θ) * (Real.cos θ * Real.sin θ) + (Real.sin θ ^ 2) * (Real.sin θ ^ 2) =
      Real.sin θ ^ 2 := by
  have h := Real.cos_sq_add_sin_sq θ
  calc
    (Real.cos θ * Real.sin θ) * (Real.cos θ * Real.sin θ) + (Real.sin θ ^ 2) * (Real.sin θ ^ 2) =
        Real.sin θ ^ 2 * (Real.cos θ ^ 2 + Real.sin θ ^ 2) := by ring
    _ = Real.sin θ ^ 2 := by rw [h, mul_one]

private lemma scalar_deriv_cos_sq (θ : ℝ) :
    2 * Real.cos θ * (-Real.sin θ) = -Real.sin (2 * θ) := by
  rw [Real.sin_two_mul]
  ring

private lemma scalar_deriv_cos_sin (θ : ℝ) :
    -Real.sin θ * Real.sin θ + Real.cos θ * Real.cos θ = Real.cos (2 * θ) := by
  rw [Real.cos_two_mul']
  ring

private lemma scalar_deriv_sin_sq (θ : ℝ) :
    2 * Real.sin θ * Real.cos θ = Real.sin (2 * θ) := by
  rw [Real.sin_two_mul]

private lemma scalar_tangent_projAngle_00 (θ : ℝ) :
    (Real.cos θ ^ 2 * -Real.sin (2 * θ) + Real.cos θ * Real.sin θ * Real.cos (2 * θ)) +
        (-Real.sin (2 * θ) * Real.cos θ ^ 2 + Real.cos (2 * θ) * (Real.cos θ * Real.sin θ)) =
      -Real.sin (2 * θ) := by
  rw [Real.sin_two_mul, Real.cos_two_mul]
  ring

private lemma scalar_tangent_projAngle_01 (θ : ℝ) :
    (Real.cos θ ^ 2 * Real.cos (2 * θ) + Real.cos θ * Real.sin θ * Real.sin (2 * θ)) +
        (-Real.sin (2 * θ) * (Real.cos θ * Real.sin θ) + Real.cos (2 * θ) * Real.sin θ ^ 2) =
      Real.cos (2 * θ) := by
  rw [Real.sin_two_mul, Real.cos_two_mul]
  calc
    (Real.cos θ ^ 2 * (2 * Real.cos θ ^ 2 - 1) +
        Real.cos θ * Real.sin θ * (2 * Real.sin θ * Real.cos θ)) +
      (-(2 * Real.sin θ * Real.cos θ) * (Real.cos θ * Real.sin θ) +
        (2 * Real.cos θ ^ 2 - 1) * Real.sin θ ^ 2)
      = (Real.cos θ ^ 2 + Real.sin θ ^ 2) * (2 * Real.cos θ ^ 2 - 1) := by ring
    _ = 2 * Real.cos θ ^ 2 - 1 := by rw [Real.cos_sq_add_sin_sq, one_mul]

private lemma scalar_tangent_projAngle_11 (θ : ℝ) :
    (Real.cos θ * Real.sin θ * Real.cos (2 * θ) + Real.sin θ ^ 2 * Real.sin (2 * θ)) +
        (Real.cos (2 * θ) * (Real.cos θ * Real.sin θ) + Real.sin (2 * θ) * Real.sin θ ^ 2) =
      Real.sin (2 * θ) := by
  rw [Real.sin_two_mul, Real.cos_two_mul]
  have hcos : Real.cos θ ^ 2 = 1 - Real.sin θ ^ 2 := by
    linarith [Real.cos_sq_add_sin_sq θ]
  rw [hcos]
  ring

private lemma scalar_chordal_angle (θ φ : ℝ) :
    1 + 1 - 2 * ((Real.cos θ ^ 2 * Real.cos φ ^ 2 +
        Real.cos θ * Real.sin θ * (Real.cos φ * Real.sin φ)) +
        (Real.cos θ * Real.sin θ * (Real.cos φ * Real.sin φ) +
        Real.sin θ ^ 2 * Real.sin φ ^ 2)) =
      2 * Real.sin (θ - φ) ^ 2 := by
  have hsub := Real.cos_sub θ φ
  have h2 : Real.cos (θ - φ) ^ 2 + Real.sin (θ - φ) ^ 2 = 1 :=
    Real.cos_sq_add_sin_sq (θ - φ)
  calc
    1 + 1 - 2 * ((Real.cos θ ^ 2 * Real.cos φ ^ 2 +
        Real.cos θ * Real.sin θ * (Real.cos φ * Real.sin φ)) +
        (Real.cos θ * Real.sin θ * (Real.cos φ * Real.sin φ) +
        Real.sin θ ^ 2 * Real.sin φ ^ 2)) =
        2 - 2 * (Real.cos θ * Real.cos φ + Real.sin θ * Real.sin φ) ^ 2 := by ring
    _ = 2 - 2 * Real.cos (θ - φ) ^ 2 := by rw [← hsub]
    _ = 2 * (Real.cos (θ - φ) ^ 2 + Real.sin (θ - φ) ^ 2) - 2 * Real.cos (θ - φ) ^ 2 := by
          rw [h2, mul_one]
    _ = 2 * Real.sin (θ - φ) ^ 2 := by ring

/-! ## 2. Normal subspace, skew split, and 3-way Frobenius Pythagoras -/

section GeneralDimension

variable {n : Type*} [Fintype n] [DecidableEq n]

local notation "Mat" => Matrix n n ℝ

/-- Skew-symmetrization linear map `(1/2) • (X - Xᵀ)`. -/
def skewSymmetrize : Mat →ₗ[ℝ] Mat :=
  (1 / 2 : ℝ) • (LinearMap.id - (Matrix.transposeLinearEquiv n n ℝ ℝ).toLinearMap)

omit [Fintype n] [DecidableEq n] in
@[simp] theorem skewSymmetrize_apply (X : Mat) :
    skewSymmetrize X = (1 / 2 : ℝ) • (X - Xᵀ) := rfl

omit [Fintype n] [DecidableEq n] in
theorem skewSymmetrize_isSkew (X : Mat) : (skewSymmetrize X)ᵀ = -skewSymmetrize X := by
  rw [skewSymmetrize_apply, Matrix.transpose_smul, Matrix.transpose_sub,
    Matrix.transpose_transpose, ← smul_neg, neg_sub]

omit [Fintype n] [DecidableEq n] in
theorem symmetrize_add_skewSymmetrize (X : Mat) :
    symmetrize X + skewSymmetrize X = X := by
  rw [symmetrize_apply, skewSymmetrize_apply]
  module

/-- The native real submodule of symmetric matrices commuting with `P`
(the normal bundle inside the space of symmetric matrices). -/
def normalSubspace (P : Mat) : Submodule ℝ Mat where
  carrier := {N | N.IsSymm ∧ P * N = N * P}
  zero_mem' := ⟨Matrix.isSymm_zero, by simp⟩
  add_mem' := by
    intro A B hA hB
    refine ⟨hA.1.add hB.1, ?_⟩
    calc
      P * (A + B) = P * A + P * B := mul_add P A B
      _ = A * P + B * P := by rw [hA.2, hB.2]
      _ = (A + B) * P := (add_mul A B P).symm
  smul_mem' := by
    intro c A hA
    refine ⟨hA.1.smul c, ?_⟩
    rw [Matrix.mul_smul, Matrix.smul_mul, hA.2]

@[simp] theorem mem_normalSubspace (P N : Mat) :
    N ∈ normalSubspace P ↔ N.IsSymm ∧ P * N = N * P := Iff.rfl

/-- Orthogonal normal projector `symmetrize` followed by `evenPart P`. -/
def normalProjection (P : Mat) : Mat →ₗ[ℝ] Mat where
  toFun X := evenPart P (symmetrize X)
  map_add' X Y := by rw [map_add, evenPart_add]
  map_smul' c X := by
    change evenPart P (symmetrize (c • X)) = c • evenPart P (symmetrize X)
    rw [map_smul]
    simp only [evenPart, component11, component00, complementIdempotent,
      Matrix.mul_smul, Matrix.smul_mul, smul_add]

@[simp] theorem normalProjection_apply (P X : Mat) :
    normalProjection P X = evenPart P (symmetrize X) := rfl

theorem tangent_add_normal_eq_symmetrize (P X : Mat) :
    tangentProjection P X + normalProjection P X = symmetrize X := by
  rw [tangentProjection_apply, normalProjection_apply, add_comm]
  exact even_add_odd P (symmetrize X)

private theorem evenPart_isSymm {P H : Mat} (hP : P.IsSymm) (hH : H.IsSymm) :
    (evenPart P H).IsSymm := by
  change (evenPart P H)ᵀ = evenPart P H
  simp only [evenPart, component11, component00, complementIdempotent,
    Matrix.transpose_add, Matrix.transpose_mul, Matrix.transpose_sub,
    Matrix.transpose_one, hP.eq, hH.eq]
  noncomm_ring

theorem normalProjection_mem {P : Mat} (hP : P * P = P) (hPs : P.IsSymm) (X : Mat) :
    normalProjection P X ∈ normalSubspace P := by
  refine ⟨evenPart_isSymm hPs (symmetrize_isSymm X), ?_⟩
  have hadd := even_add_odd P (evenPart P (symmetrize X))
  rw [(projection_laws hP (symmetrize X)).1, (projection_laws hP (symmetrize X)).2.2.1,
    add_zero] at hadd
  exact (odd_zero_iff_commute hP _).mp (projection_laws hP (symmetrize X)).2.2.1

theorem normalProjection_idempotent {P : Mat} (hP : P * P = P) (hPs : P.IsSymm) (X : Mat) :
    normalProjection P (normalProjection P X) = normalProjection P X := by
  rw [normalProjection_apply,
    symmetrize_of_isSymm (normalProjection_mem hP hPs X).1, normalProjection_apply]
  exact (projection_laws hP (symmetrize X)).1

/-- Every normal direction `N ∈ normalSubspace P` lies in the kernel of `tangentProjection P`. -/
theorem tangentProjection_of_mem_normal {P N : Mat} (hP : P * P = P)
    (hN : N ∈ normalSubspace P) :
    tangentProjection P N = 0 := by
  rw [tangentProjection_apply, symmetrize_of_isSymm hN.1]
  exact (odd_zero_iff_commute hP N).mpr hN.2

/-- **Mutual Tangent–Normal Orthogonality:** every `H ∈ tangentSubspace P` is
Frobenius-orthogonal to every `N ∈ normalSubspace P`. -/
theorem tangent_normal_trace_zero {P H N : Mat} (hP : P * P = P) (hPs : P.IsSymm)
    (hH : H ∈ tangentSubspace P) (hN : N ∈ normalSubspace P) :
    Matrix.trace (Hᵀ * N) = 0 := by
  have horth := tangentProjection_residual_orthogonal hP hPs hH N
  rw [tangentProjection_of_mem_normal hP hN, sub_zero] at horth
  calc
    Matrix.trace (Hᵀ * N) = Matrix.trace ((Hᵀ * N)ᵀ) := (Matrix.trace_transpose _).symm
    _ = Matrix.trace (Nᵀ * H) := by rw [Matrix.transpose_mul, Matrix.transpose_transpose]
    _ = 0 := horth

/-- Every skew-symmetric matrix is Frobenius-orthogonal to every symmetric matrix. -/
theorem skew_symm_trace_zero {S H : Mat} (hS : Sᵀ = -S) (hH : H.IsSymm) :
    Matrix.trace (Sᵀ * H) = 0 := by
  have heq : Matrix.trace (Sᵀ * H) = -Matrix.trace (Sᵀ * H) := by
    calc
      Matrix.trace (Sᵀ * H) = Matrix.trace ((Sᵀ * H)ᵀ) := (Matrix.trace_transpose _).symm
      _ = Matrix.trace (Hᵀ * S) := by rw [Matrix.transpose_mul, Matrix.transpose_transpose]
      _ = Matrix.trace (H * S) := by rw [hH.eq]
      _ = Matrix.trace (S * H) := Matrix.trace_mul_comm H S
      _ = Matrix.trace (-Sᵀ * H) := by rw [hS, neg_neg]
      _ = -Matrix.trace (Sᵀ * H) := by rw [neg_mul, Matrix.trace_neg]
  exact scalar_eq_zero_of_eq_neg heq

/-- **Three-Way Orthogonal Frobenius Pythagoras:**
`‖X‖_F² = ‖skewSymmetrize X‖_F² + ‖tangentProjection P X‖_F² + ‖normalProjection P X‖_F²`. -/
theorem threeWay_frobNormSq_pythagoras {P : Mat} (hP : P * P = P) (hPs : P.IsSymm) (X : Mat) :
    Matrix.trace (Xᵀ * X) =
      Matrix.trace ((skewSymmetrize X)ᵀ * skewSymmetrize X) +
        Matrix.trace ((tangentProjection P X)ᵀ * tangentProjection P X) +
        Matrix.trace ((normalProjection P X)ᵀ * normalProjection P X) := by
  let S := skewSymmetrize X
  let Q := tangentProjection P X
  let N := normalProjection P X
  have hQ : Q ∈ tangentSubspace P := tangentProjection_mem hP hPs X
  have hN : N ∈ normalSubspace P := normalProjection_mem hP hPs X
  have hS : Sᵀ = -S := skewSymmetrize_isSkew X
  have hQN : Matrix.trace (Qᵀ * N) = 0 := tangent_normal_trace_zero hP hPs hQ hN
  have hNQ : Matrix.trace (Nᵀ * Q) = 0 := by
    calc
      Matrix.trace (Nᵀ * Q) = Matrix.trace ((Nᵀ * Q)ᵀ) := (Matrix.trace_transpose _).symm
      _ = Matrix.trace (Qᵀ * N) := by rw [Matrix.transpose_mul, Matrix.transpose_transpose]
      _ = 0 := hQN
  have hSQ : Matrix.trace (Sᵀ * Q) = 0 := skew_symm_trace_zero hS hQ.1
  have hQS : Matrix.trace (Qᵀ * S) = 0 := by
    calc
      Matrix.trace (Qᵀ * S) = Matrix.trace ((Qᵀ * S)ᵀ) := (Matrix.trace_transpose _).symm
      _ = Matrix.trace (Sᵀ * Q) := by rw [Matrix.transpose_mul, Matrix.transpose_transpose]
      _ = 0 := hSQ
  have hSN : Matrix.trace (Sᵀ * N) = 0 := skew_symm_trace_zero hS hN.1
  have hNS : Matrix.trace (Nᵀ * S) = 0 := by
    calc
      Matrix.trace (Nᵀ * S) = Matrix.trace ((Nᵀ * S)ᵀ) := (Matrix.trace_transpose _).symm
      _ = Matrix.trace (Sᵀ * N) := by rw [Matrix.transpose_mul, Matrix.transpose_transpose]
      _ = 0 := hSN
  have hsum : X = S + Q + N := by
    calc
      X = symmetrize X + skewSymmetrize X := (symmetrize_add_skewSymmetrize X).symm
      _ = skewSymmetrize X + symmetrize X := add_comm _ _
      _ = skewSymmetrize X + (tangentProjection P X + normalProjection P X) := by
            rw [tangent_add_normal_eq_symmetrize]
      _ = S + Q + N := by rw [add_assoc]
  change Matrix.trace (Xᵀ * X) =
    Matrix.trace (Sᵀ * S) + Matrix.trace (Qᵀ * Q) + Matrix.trace (Nᵀ * N)
  calc
    Matrix.trace (Xᵀ * X) = Matrix.trace ((S + Q + N)ᵀ * (S + Q + N)) := by rw [← hsum]
    _ = Matrix.trace (Sᵀ * S) + Matrix.trace (Qᵀ * Q) + Matrix.trace (Nᵀ * N) := by
      simp only [Matrix.transpose_add, add_mul, mul_add, Matrix.trace_add,
        hSQ, hQS, hSN, hNS, hQN, hNQ, add_zero, zero_add]

/-! ## 3. Cartan symmetric-space bracket `[𝔪, 𝔪] ⊆ 𝔨` and Jordan product closure -/

/-- **Symmetric Jordan Closure `{𝔪, 𝔪} ⊆ 𝔫`:**
the anticommutator `H₁ * H₂ + H₂ * H₁` of any two Grassmann tangent vectors
is symmetric and commutes with `P`, lying cleanly in `normalSubspace P`. -/
theorem jordanProduct_tangent_mem_normalSubspace
    {P H₁ H₂ : Mat} (hH₁ : H₁ ∈ tangentSubspace P) (hH₂ : H₂ ∈ tangentSubspace P) :
    H₁ * H₂ + H₂ * H₁ ∈ normalSubspace P := by
  refine ⟨?_, ?_⟩
  · change (H₁ * H₂ + H₂ * H₁)ᵀ = H₁ * H₂ + H₂ * H₁
    rw [Matrix.transpose_add, Matrix.transpose_mul, Matrix.transpose_mul,
      hH₁.1.eq, hH₂.1.eq, add_comm]
  · have hP1 : P * H₁ = H₁ - H₁ * P := eq_sub_of_add_eq hH₁.2
    have hP2 : P * H₂ = H₂ - H₂ * P := eq_sub_of_add_eq hH₂.2
    have hR1 : H₁ * P = H₁ - P * H₁ := eq_sub_of_add_eq' hH₁.2
    have hR2 : H₂ * P = H₂ - P * H₂ := eq_sub_of_add_eq' hH₂.2
    calc
      P * (H₁ * H₂ + H₂ * H₁) = (P * H₁) * H₂ + (P * H₂) * H₁ := by
        rw [mul_add, ← mul_assoc, ← mul_assoc]
      _ = (H₁ - H₁ * P) * H₂ + (H₂ - H₂ * P) * H₁ := by rw [hP1, hP2]
      _ = H₁ * H₂ - H₁ * (P * H₂) + (H₂ * H₁ - H₂ * (P * H₁)) := by
        simp only [sub_mul, mul_assoc]
      _ = H₁ * H₂ - H₁ * (H₂ - H₂ * P) + (H₂ * H₁ - H₂ * (H₁ - H₁ * P)) := by
        rw [hP2, hP1]
      _ = (H₁ * H₂ + H₂ * H₁) * P := by
        simp only [mul_sub, add_mul, mul_assoc]
        abel

/-- **Cartan Isotropy Closure `[𝔪, 𝔪] ⊆ 𝔨`:**
the Lie commutator `H₁ * H₂ - H₂ * H₁` of any two Grassmann tangent vectors
is skew-symmetric and commutes with `P`. -/
theorem lieBracket_tangent_skew_and_commutes_P
    {P H₁ H₂ : Mat} (hH₁ : H₁ ∈ tangentSubspace P) (hH₂ : H₂ ∈ tangentSubspace P) :
    (H₁ * H₂ - H₂ * H₁)ᵀ = -(H₁ * H₂ - H₂ * H₁) ∧
      P * (H₁ * H₂ - H₂ * H₁) = (H₁ * H₂ - H₂ * H₁) * P := by
  refine ⟨?_, ?_⟩
  · rw [Matrix.transpose_sub, Matrix.transpose_mul, Matrix.transpose_mul,
      hH₁.1.eq, hH₂.1.eq, neg_sub]
  · have hP1 : P * H₁ = H₁ - H₁ * P := eq_sub_of_add_eq hH₁.2
    have hP2 : P * H₂ = H₂ - H₂ * P := eq_sub_of_add_eq hH₂.2
    calc
      P * (H₁ * H₂ - H₂ * H₁) = (P * H₁) * H₂ - (P * H₂) * H₁ := by
        rw [mul_sub, ← mul_assoc, ← mul_assoc]
      _ = (H₁ - H₁ * P) * H₂ - (H₂ - H₂ * P) * H₁ := by rw [hP1, hP2]
      _ = H₁ * H₂ - H₁ * (P * H₂) - (H₂ * H₁ - H₂ * (P * H₁)) := by
        simp only [sub_mul, mul_assoc]
      _ = H₁ * H₂ - H₁ * (H₂ - H₂ * P) - (H₂ * H₁ - H₂ * (H₁ - H₁ * P)) := by
        rw [hP2, hP1]
      _ = (H₁ * H₂ - H₂ * H₁) * P := by
        simp only [mul_sub, sub_mul, mul_assoc]
        abel

/-! ## 4. Grassmann chordal metric & secant projection rigidity -/

/-- Squared Frobenius chordal distance `‖Q - P‖_F² = Tr((Q - P)ᵀ (Q - P))`. -/
def chordalDistSq (P Q : Mat) : ℝ :=
  Matrix.trace ((Q - P)ᵀ * (Q - P))

private lemma frob_trace_nonneg (A : Mat) : 0 ≤ Matrix.trace (Aᵀ * A) := by
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.transpose_apply]
  apply Finset.sum_nonneg
  intro i _
  apply Finset.sum_nonneg
  intro j _
  exact mul_self_nonneg (A j i)

private lemma frob_trace_eq_zero_iff (A : Mat) :
    Matrix.trace (Aᵀ * A) = 0 ↔ A = 0 := by
  constructor
  · intro h
    have hnonneg : ∀ a j : n, 0 ≤ A j a * A j a := fun _ _ => mul_self_nonneg _
    have hsum : (∑ a : n, ∑ j : n, A j a * A j a) = 0 := by
      simpa [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.transpose_apply] using h
    have hall : ∀ a : n, (∑ j : n, A j a * A j a) = 0 := fun a =>
      (Finset.sum_eq_zero_iff_of_nonneg (fun k _ =>
        Finset.sum_nonneg (fun j _ => hnonneg k j))).mp hsum a (Finset.mem_univ a)
    ext j a
    have hj : A j a * A j a = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg (fun k _ => hnonneg a k)).mp (hall a) j (Finset.mem_univ j)
    exact mul_self_eq_zero.mp hj
  · rintro rfl
    simp

/-- **Grassmann Chordal Distance Trace Formula:**
for any symmetric projections `P, Q`, `‖Q - P‖_F² = Tr(Q) + Tr(P) - 2 Tr(P Q)`. -/
theorem chordalDistSq_eq_trace {P Q : Mat}
    (hP : P * P = P) (hQ : Q * Q = Q) (hPs : P.IsSymm) (hQs : Q.IsSymm) :
    chordalDistSq P Q =
      Matrix.trace Q + Matrix.trace P - 2 * Matrix.trace (P * Q) := by
  unfold chordalDistSq
  rw [(hQs.sub hPs).eq]
  have hQP : Matrix.trace (Q * P) = Matrix.trace (P * Q) := Matrix.trace_mul_comm Q P
  calc
    Matrix.trace ((Q - P) * (Q - P))
        = Matrix.trace (Q * Q - Q * P - P * Q + P * P) := by
          congr 1; noncomm_ring
    _ = Matrix.trace Q - Matrix.trace (Q * P) - Matrix.trace (P * Q) + Matrix.trace P := by
          simp only [Matrix.trace_add, Matrix.trace_sub, hQ, hP]
    _ = Matrix.trace Q + Matrix.trace P - 2 * Matrix.trace (P * Q) := by
          rw [hQP, two_mul]
          abel

/-- **Secant Projection Bound and Rigidity:**
`‖tangentProjection P (Q - P)‖_F² ≤ chordalDistSq P Q`, with equality iff `Q = P`. -/
theorem tangent_secant_le_chordalDistSq {P Q : Mat}
    (hP : P * P = P) (hQ : Q * Q = Q) (hPs : P.IsSymm) :
    Matrix.trace ((tangentProjection P (Q - P))ᵀ * tangentProjection P (Q - P)) ≤
      chordalDistSq P Q ∧
    (Matrix.trace ((tangentProjection P (Q - P))ᵀ * tangentProjection P (Q - P)) =
      chordalDistSq P Q ↔ Q = P) := by
  have hpyth := tangentProjection_pythagoras hP hPs (Q - P)
  have hres := frob_trace_nonneg ((Q - P) - tangentProjection P (Q - P))
  have hle : Matrix.trace ((tangentProjection P (Q - P))ᵀ * tangentProjection P (Q - P)) ≤
      chordalDistSq P Q := by
    unfold chordalDistSq
    rw [hpyth]
    exact le_add_of_nonneg_right hres
  refine ⟨hle, ?_⟩
  constructor
  · intro heq
    unfold chordalDistSq at heq
    rw [hpyth] at heq
    have hres0 :
        Matrix.trace (((Q - P) - tangentProjection P (Q - P))ᵀ *
          ((Q - P) - tangentProjection P (Q - P))) = 0 := by
      exact add_eq_left.mp heq.symm
    have hR0 : (Q - P) - tangentProjection P (Q - P) = 0 :=
      (frob_trace_eq_zero_iff _).mp hres0
    have hmem : Q - P ∈ tangentSubspace P := by
      rw [sub_eq_zero.mp hR0]
      exact tangentProjection_mem hP hPs (Q - P)
    exact (sub_mem_tangentSubspace_iff_eq hP hQ).mp hmem
  · rintro rfl
    simp [chordalDistSq, tangentProjection, oddPart, component10, component01]

end GeneralDimension

/-! ## 5. Rank-1 projector curve and its extrinsic geodesic equation -/

/-- Smooth rank-1 symmetric projector along angle `θ` in `ℝ²`. -/
def projAngle (θ : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![Real.cos θ ^ 2, Real.cos θ * Real.sin θ;
     Real.cos θ * Real.sin θ, Real.sin θ ^ 2]

/-- Exact derivative tangent matrix `d/dθ (projAngle θ)`. -/
def projAngleDeriv (θ : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![-Real.sin (2 * θ), Real.cos (2 * θ);
     Real.cos (2 * θ), Real.sin (2 * θ)]

/-- The ambient acceleration of the rank-one projector curve. -/
def projAngleAccel (θ : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![-2 * Real.cos (2 * θ), -2 * Real.sin (2 * θ);
     -2 * Real.sin (2 * θ), 2 * Real.cos (2 * θ)]

theorem projAngle_isSymm (θ : ℝ) : (projAngle θ).IsSymm := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [projAngle]

theorem projAngle_idempotent (θ : ℝ) : projAngle θ * projAngle θ = projAngle θ := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [projAngle, Matrix.mul_apply, Fin.sum_univ_two]
  · linear_combination Real.cos θ ^ 2 * Real.cos_sq_add_sin_sq θ
  · linear_combination (Real.cos θ * Real.sin θ) * Real.cos_sq_add_sin_sq θ
  · linear_combination (Real.cos θ * Real.sin θ) * Real.cos_sq_add_sin_sq θ
  · linear_combination Real.sin θ ^ 2 * Real.cos_sq_add_sin_sq θ

theorem projAngle_trace (θ : ℝ) : Matrix.trace (projAngle θ) = 1 := by
  simp [Matrix.trace, Fin.sum_univ_two, projAngle, Real.cos_sq_add_sin_sq]

/-- Closed non-commutativity witness for the `Matrix (Fin 2) (Fin 2) ℝ` carrier. -/
theorem projAngle_noncomm_witness :
    projAngle 0 * projAngle (Real.pi / 4) ≠ projAngle (Real.pi / 4) * projAngle 0 := by
  intro hEq
  have h01 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℝ => M 0 1) hEq
  simp [projAngle, Matrix.mul_apply, Fin.sum_univ_two,
    Real.cos_pi_div_four, Real.sin_pi_div_four] at h01

theorem mat2_noncomm_witness :
    ∃ A B : Matrix (Fin 2) (Fin 2) ℝ, A * B ≠ B * A :=
  ⟨projAngle 0, projAngle (Real.pi / 4), projAngle_noncomm_witness⟩

theorem hasDerivAt_projAngle (θ : ℝ) (i j : Fin 2) :
    HasDerivAt (fun s => projAngle s i j) (projAngleDeriv θ i j) θ := by
  have hcos := Real.hasDerivAt_cos θ
  have hsin := Real.hasDerivAt_sin θ
  fin_cases i <;> fin_cases j
  · exact (hcos.pow 2).congr_deriv (by
      simp [projAngleDeriv, Real.sin_two_mul]
      ring)
  · exact (hcos.mul hsin).congr_deriv (by
      simp [projAngleDeriv, Real.cos_two_mul']
      ring)
  · exact (hcos.mul hsin).congr_deriv (by
      simp [projAngleDeriv, Real.cos_two_mul']
      ring)
  · exact (hsin.pow 2).congr_deriv (by
      simp [projAngleDeriv, Real.sin_two_mul])

/-- Entrywise derivative of the projector velocity is the stated ambient acceleration. -/
theorem hasDerivAt_projAngleDeriv (θ : ℝ) (i j : Fin 2) :
    HasDerivAt (fun s => projAngleDeriv s i j) (projAngleAccel θ i j) θ := by
  have hlin : HasDerivAt (fun s : ℝ => 2 * s) 2 θ := by
    simpa using (hasDerivAt_id θ).const_mul 2
  have hsin := (Real.hasDerivAt_sin (2 * θ)).comp θ hlin
  have hcos := (Real.hasDerivAt_cos (2 * θ)).comp θ hlin
  fin_cases i <;> fin_cases j
  · exact hsin.neg.congr_deriv (by
      simp [projAngleAccel]
      ring)
  · exact hcos.congr_deriv (by
      simp [projAngleAccel]
      ring)
  · exact hcos.congr_deriv (by
      simp [projAngleAccel]
      ring)
  · exact hsin.congr_deriv (by
      simp [projAngleAccel]
      ring)

/-- The curve velocity `projAngleDeriv θ` lies inside
`tangentSubspace (projAngle θ)`. -/
theorem projAngleDeriv_mem_tangentSubspace (θ : ℝ) :
    projAngleDeriv θ ∈ tangentSubspace (projAngle θ) := by
  refine ⟨?_, ?_⟩
  · ext i j
    fin_cases i <;> fin_cases j <;> simp [projAngleDeriv]
  · ext i j
    fin_cases i <;> fin_cases j <;>
      simp [projAngle, projAngleDeriv,
        Real.sin_two_mul, Real.cos_two_mul]
    · ring
    · linear_combination (2 * Real.cos θ ^ 2 - 1) * Real.cos_sq_add_sin_sq θ
    · linear_combination (2 * Real.cos θ ^ 2 - 1) * Real.cos_sq_add_sin_sq θ
    · linear_combination 4 * Real.cos θ * Real.sin θ * Real.cos_sq_add_sin_sq θ

/-- In the rank-one `Fin 2` model, the acceleration is `2 • (1 - 2P)`, hence
normal to the projector locus. Its tangential acceleration vanishes, the
extrinsic geodesic equation for the induced Frobenius metric. -/
theorem projAngleAccel_eq_reflection (θ : ℝ) :
    projAngleAccel θ = (2 : ℝ) • (1 - (2 : ℝ) • projAngle θ) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [projAngleAccel, projAngle, Matrix.smul_apply,
      Real.cos_two_mul, Real.sin_two_mul] <;>
    linarith [Real.cos_sq_add_sin_sq θ]

theorem projAngleAccel_mem_normalSubspace (θ : ℝ) :
    projAngleAccel θ ∈ normalSubspace (projAngle θ) := by
  rw [projAngleAccel_eq_reflection]
  refine ⟨?_, ?_⟩
  · exact (Matrix.isSymm_one.sub ((projAngle_isSymm θ).smul (2 : ℝ))).smul (2 : ℝ)
  · have hP := projAngle_idempotent θ
    rw [Matrix.smul_mul, Matrix.mul_smul, sub_mul, mul_sub, one_mul, mul_one,
      Matrix.smul_mul, Matrix.mul_smul, hP]

theorem tangentProjection_projAngleAccel_eq_zero (θ : ℝ) :
    tangentProjection (projAngle θ) (projAngleAccel θ) = 0 := by
  exact tangentProjection_of_mem_normal (projAngle_idempotent θ)
    (projAngleAccel_mem_normalSubspace θ)

/-- The rank-one projector curve has constant squared Frobenius speed `2`. -/
theorem projAngleDeriv_frob_energy (θ : ℝ) :
    Matrix.trace ((projAngleDeriv θ)ᵀ * projAngleDeriv θ) = 2 := by
  simp [projAngleDeriv, Matrix.trace, Matrix.diag_apply, Matrix.mul_apply,
    Matrix.transpose_apply, Fin.sum_univ_two]
  nlinarith [Real.cos_sq_add_sin_sq (2 * θ)]

/-- Exact Grassmann chordal distance squared between rank-1 projectors along `θ` and `φ`. -/
theorem projAngle_chordalDistSq (θ φ : ℝ) :
    chordalDistSq (projAngle θ) (projAngle φ) = 2 * Real.sin (θ - φ) ^ 2 := by
  rw [chordalDistSq_eq_trace (projAngle_idempotent θ) (projAngle_idempotent φ)
    (projAngle_isSymm θ) (projAngle_isSymm φ), projAngle_trace, projAngle_trace]
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Fin.sum_univ_two, projAngle]
  exact scalar_chordal_angle θ φ

end InfoGeometry.Geometry.RealGrassmannNormalAndGeodesic
