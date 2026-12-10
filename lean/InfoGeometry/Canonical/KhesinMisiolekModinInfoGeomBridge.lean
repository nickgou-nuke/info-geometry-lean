/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/

import InfoGeometry.Canonical.NoncommutativeOperatorErlangenGrothendieckBridge
import InfoGeometry.Canonical.NoncommutativeOperatorErlangenWeylJaynesInstantiations
import InfoGeometry.Canonical.SouriauHellingerSquareRootBridge
import InfoGeometry.Architecture.MatrixSymmetricConeFisherRao
import InfoGeometry.Physics.FiniteFisherRaoBhattacharyya
import InfoGeometry.Algebra.MadelungLogDensityCalculus
import InfoGeometry.Modular.AmariChentsovDualConnections
import InfoGeometry.QuantumContext.QuantumGeometricTensorEREPRBerry
import InfoGeometry.QuantumGeometry.Projective.QGT
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-!
# Khesin–Misiołek–Modin (`arXiv:2411.03265v1`) Information Geometry Bridges

Constructive and finite-dimensional Lean 4 bridges formalizing the provable finite/algebraic
core of Boris Khesin, Gerard Misiołek, and Klas Modin, *Information geometry of diffeomorphism
groups* (`arXiv:2411.03265v1`, Nov 2024), explicitly reusing and connecting existing repo owners:

1. **Section 1 (100% Constructive, zero `Classical.choice`, zero `noncomputable`)**:
   - **Prop. 4.8 & Prop. 6.16** (`mat2_skew_innerDeriv_isOperatorialKilling`) + **Bures–Wasserstein
     Frobenius Submersion** (`mat2FrobeniusInner_right_killing_of_skew`,
     `mat2FrobeniusInner_horiz_vert_two_mul_eq_zero`, `mat2FrobeniusInner_horiz_eq_bures_lyapunov`):
     Choice-free `[CommRing R]` formulations on `ConstructiveMat2 R`.
   - **Ch. 7, Thm. 7.7 & Eq. (2.10)/(7.9)** (`holderP_inv_add_holderQ_inv`,
     `amari_alpha_dual_connection`): choice-free `[Field K]` (`char ≠ 2`) Hölder conjugacy
     `1 / p(α) + 1 / q(α) = 1` and Amari `α`-connection metric duality.
2. **Section 2 (Two Descending Submersions on `GL⁺(n, ℝ) → SPD_n` & Existing Owner Bridges)**:
   - **KMM Prop. 6.16 (`QR` / Fisher–Rao descent)** (`kmm_prop616_matrix_descent` via
     `InfoGeometry.Architecture.MatrixSymmetricCone.fisherRaoMetric`).
   - **Bures–Wasserstein / Otto Frobenius descent** (`frobeniusInner`,
     `frobeniusInner_right_killing_of_skew`, `frobeniusInner_horiz_vert_eq_zero`,
     `frobeniusInner_horiz_eq_bures_metric`) bridged at `n = Fin 2` to
     `InfoGeometry.QuantumContext.FiniteMatrixSymmetricSkew.frobeniusPairing`
     (`frobeniusInner_fin2_symm_skew_bridge`).
   - **Amari Owner Bridge** (`amari_alpha_dual_connection_recovers_owner`) connecting
     `amari_alpha_dual_connection` directly to
     `InfoGeometry.Modular.AmariChentsovDualConnections.alphaConnection`.
3. **Section 3 (Ch. 6, Thm. 6.8 & Cor. 6.11–6.12 — Spherical Hellinger Distance)**:
   - Directly uses `SouriauHellinger.hellingerDistanceSq` (from
     `InfoGeometry.Canonical.SouriauHellingerSquareRootBridge`) and bridges
     `InfoGeometry.Physics.AmariSurprisalIwasawa.PositiveDist`, `bhattacharyyaOverlap`, and
     `fisherRaoDistance`: `d_H²(P, Q) = 2(1 - BC(P, Q)) = 4 sin²(dist_FR(P, Q) / 4)`.
4. **Section 4 (Ch. 6.6, Thm. 6.29 — QGT / `MadelungLogDensityCalculus` Owner Bridges & `ψ̈` Calculus)**:
   - Connects `InfoGeometry.QuantumGeometry.Projective.fubiniStudyMetric` directly to the
     weighted Madelung lift `ψ_i = √ρ_i exp(i c θ_i)` (`qgt_fubiniStudyMetric_madelung_eq_weighted`),
     locking `c = 1/2` (KMM eq. 6.25) vs. `c = 1` (KMM eq. 6.22).
   - Connects `InfoGeometry.Algebra.MadelungLogDensityCalculus.sqrt_density_curvature` directly to
     KMM eq. (6.7) (`kmm_eq67_from_madelungLogDensityCalculus`), alongside second-order `HasDerivAt`
     theorems for `hopf_horizontality_deriv_eq_zero`, `flat_cone_energy_deriv_eq_zero`, and
     `unit_sphere_lagrange_multiplier_eq_energy`.

Infinite-dimensional tame Fréchet / Sobolev manifold claims (`Diff(M)`, Hunter–Saxton PDE
solutions, Moser theorem) are explicitly NOT claimed here and are cataloged in
`docs/KHESIN_MISIOLEK_MODIN_INFO_GEOM_BRIDGE_EPISTEMIC_COMPILATION.md`.
-/

set_option autoImplicit false

namespace InfoGeometry.Canonical.KhesinMisiolekModinBridge

open InfoGeometry.Canonical.NoncommutativeOperatorBridge
open InfoGeometry.Canonical.NoncommutativeOperatorInstantiations
open InfoGeometry.Canonical.NoncommutativeOperatorInstantiations.ConstructiveMat2

-- ============================================================================
-- SECTION 1: Constructive KMM Prop. 4.8/6.16 & Ch. 7 Hölder/Amari Duality
-- ============================================================================

section ConstructiveCore

section Matrix2Descent

variable {R : Type*}

/-- Explicit matrix transpose on `ConstructiveMat2 R`. -/
def mat2Transpose (M : ConstructiveMat2 R) : ConstructiveMat2 R :=
  ⟨M.a00, M.a10, M.a01, M.a11⟩

@[simp] theorem mat2Transpose_apply (a b c d : R) :
    mat2Transpose (⟨a, b, c, d⟩ : ConstructiveMat2 R) = ⟨a, c, b, d⟩ :=
  rfl

/-- Skew-symmetry predicate `ξᵀ = -ξ` (finite `𝔰𝔬(2)` subalgebra of `ConstructiveMat2 R`). -/
def IsMat2Skew [CommRing R] (ξ : ConstructiveMat2 R) : Prop :=
  mat2Transpose ξ = -ξ

/-- Symmetry predicate `Sᵀ = S` on `ConstructiveMat2 R`. -/
def IsMat2Symm (S : ConstructiveMat2 R) : Prop :=
  mat2Transpose S = S

private theorem mat2_tr_a00 (X : ConstructiveMat2 R) : (mat2Transpose X).a00 = X.a00 := rfl
private theorem mat2_tr_a01 (X : ConstructiveMat2 R) : (mat2Transpose X).a01 = X.a10 := rfl
private theorem mat2_tr_a10 (X : ConstructiveMat2 R) : (mat2Transpose X).a10 = X.a01 := rfl
private theorem mat2_tr_a11 (X : ConstructiveMat2 R) : (mat2Transpose X).a11 = X.a11 := rfl

section Matrix2Algebra

variable [CommRing R]

private theorem mat2_add_a00 (X Y : ConstructiveMat2 R) : (X + Y).a00 = X.a00 + Y.a00 := rfl
private theorem mat2_add_a01 (X Y : ConstructiveMat2 R) : (X + Y).a01 = X.a01 + Y.a01 := rfl
private theorem mat2_add_a10 (X Y : ConstructiveMat2 R) : (X + Y).a10 = X.a10 + Y.a10 := rfl
private theorem mat2_add_a11 (X Y : ConstructiveMat2 R) : (X + Y).a11 = X.a11 + Y.a11 := rfl
private theorem mat2_sub_a00 (X Y : ConstructiveMat2 R) : (X - Y).a00 = X.a00 - Y.a00 := rfl
private theorem mat2_sub_a01 (X Y : ConstructiveMat2 R) : (X - Y).a01 = X.a01 - Y.a01 := rfl
private theorem mat2_sub_a10 (X Y : ConstructiveMat2 R) : (X - Y).a10 = X.a10 - Y.a10 := rfl
private theorem mat2_sub_a11 (X Y : ConstructiveMat2 R) : (X - Y).a11 = X.a11 - Y.a11 := rfl
private theorem mat2_mul_a00 (X Y : ConstructiveMat2 R) :
    (X * Y).a00 = X.a00 * Y.a00 + X.a01 * Y.a10 := rfl
private theorem mat2_mul_a01 (X Y : ConstructiveMat2 R) :
    (X * Y).a01 = X.a00 * Y.a01 + X.a01 * Y.a11 := rfl
private theorem mat2_mul_a10 (X Y : ConstructiveMat2 R) :
    (X * Y).a10 = X.a10 * Y.a00 + X.a11 * Y.a10 := rfl
private theorem mat2_mul_a11 (X Y : ConstructiveMat2 R) :
    (X * Y).a11 = X.a10 * Y.a01 + X.a11 * Y.a11 := rfl
private theorem mat2_smul_a00 (r : R) (X : ConstructiveMat2 R) : (r • X).a00 = r * X.a00 := rfl
private theorem mat2_smul_a01 (r : R) (X : ConstructiveMat2 R) : (r • X).a01 = r * X.a01 := rfl
private theorem mat2_smul_a10 (r : R) (X : ConstructiveMat2 R) : (r • X).a10 = r * X.a10 := rfl
private theorem mat2_smul_a11 (r : R) (X : ConstructiveMat2 R) : (r • X).a11 = r * X.a11 := rfl

/-- Symmetrized KMM descending Fisher–Rao metric at identity: `(u, v) ↦ tr((u + uᵀ)(v + vᵀ))`. -/
def kmmMat2Metric (R : Type*) [CommRing R] :
    ConstructiveMat2 R →ₗ[R] ConstructiveMat2 R →ₗ[R] R :=
  LinearMap.mk₂ R
    (fun u v => mat2TraceLinearMap R ((u + mat2Transpose u) * (v + mat2Transpose v)))
    (fun u₁ u₂ v => by
      have hadd : (u₁ + u₂ + mat2Transpose (u₁ + u₂)) * (v + mat2Transpose v) =
          (u₁ + mat2Transpose u₁) * (v + mat2Transpose v) +
            (u₂ + mat2Transpose u₂) * (v + mat2Transpose v) := by
        ext <;> simp only [mat2_add_a00, mat2_add_a01, mat2_add_a10, mat2_add_a11,
          mat2_mul_a00, mat2_mul_a01, mat2_mul_a10, mat2_mul_a11,
          mat2_tr_a00, mat2_tr_a01, mat2_tr_a10, mat2_tr_a11] <;> ring
      change mat2TraceLinearMap R ((u₁ + u₂ + mat2Transpose (u₁ + u₂)) * (v + mat2Transpose v)) =
        mat2TraceLinearMap R ((u₁ + mat2Transpose u₁) * (v + mat2Transpose v)) +
          mat2TraceLinearMap R ((u₂ + mat2Transpose u₂) * (v + mat2Transpose v))
      rw [hadd, (mat2TraceLinearMap R).map_add])
    (fun r u v => by
      have hsmul : (r • u + mat2Transpose (r • u)) * (v + mat2Transpose v) =
          r • ((u + mat2Transpose u) * (v + mat2Transpose v)) := by
        ext <;> simp only [mat2_add_a00, mat2_add_a01, mat2_add_a10, mat2_add_a11,
          mat2_mul_a00, mat2_mul_a01, mat2_mul_a10, mat2_mul_a11,
          mat2_smul_a00, mat2_smul_a01, mat2_smul_a10, mat2_smul_a11,
          mat2_tr_a00, mat2_tr_a01, mat2_tr_a10, mat2_tr_a11] <;> ring
      change mat2TraceLinearMap R ((r • u + mat2Transpose (r • u)) * (v + mat2Transpose v)) =
        r * mat2TraceLinearMap R ((u + mat2Transpose u) * (v + mat2Transpose v))
      rw [hsmul, (mat2TraceLinearMap R).map_smul, smul_eq_mul])
    (fun u v₁ v₂ => by
      have hadd : (u + mat2Transpose u) * (v₁ + v₂ + mat2Transpose (v₁ + v₂)) =
          (u + mat2Transpose u) * (v₁ + mat2Transpose v₁) +
            (u + mat2Transpose u) * (v₂ + mat2Transpose v₂) := by
        ext <;> simp only [mat2_add_a00, mat2_add_a01, mat2_add_a10, mat2_add_a11,
          mat2_mul_a00, mat2_mul_a01, mat2_mul_a10, mat2_mul_a11,
          mat2_tr_a00, mat2_tr_a01, mat2_tr_a10, mat2_tr_a11] <;> ring
      change mat2TraceLinearMap R ((u + mat2Transpose u) * (v₁ + v₂ + mat2Transpose (v₁ + v₂))) =
        mat2TraceLinearMap R ((u + mat2Transpose u) * (v₁ + mat2Transpose v₁)) +
          mat2TraceLinearMap R ((u + mat2Transpose u) * (v₂ + mat2Transpose v₂))
      rw [hadd, (mat2TraceLinearMap R).map_add])
    (fun r u v => by
      have hsmul : (u + mat2Transpose u) * (r • v + mat2Transpose (r • v)) =
          r • ((u + mat2Transpose u) * (v + mat2Transpose v)) := by
        ext <;> simp only [mat2_add_a00, mat2_add_a01, mat2_add_a10, mat2_add_a11,
          mat2_mul_a00, mat2_mul_a01, mat2_mul_a10, mat2_mul_a11,
          mat2_smul_a00, mat2_smul_a01, mat2_smul_a10, mat2_smul_a11,
          mat2_tr_a00, mat2_tr_a01, mat2_tr_a10, mat2_tr_a11] <;> ring
      change mat2TraceLinearMap R ((u + mat2Transpose u) * (r • v + mat2Transpose (r • v))) =
        r * mat2TraceLinearMap R ((u + mat2Transpose u) * (v + mat2Transpose v))
      rw [hsmul, (mat2TraceLinearMap R).map_smul, smul_eq_mul])

/-- Symmetry of the KMM `ConstructiveMat2 R` descending metric. -/
theorem kmmMat2Metric_symm (u v : ConstructiveMat2 R) :
    kmmMat2Metric R u v = kmmMat2Metric R v u := by
  change mat2TraceLinearMap R ((u + mat2Transpose u) * (v + mat2Transpose v)) =
    mat2TraceLinearMap R ((v + mat2Transpose v) * (u + mat2Transpose u))
  exact mem_stateCentralizer_mat2Trace R (u + mat2Transpose u) (v + mat2Transpose v)

/-- **KMM Prop. 4.8 & Prop. 6.16 (Constructive Skew-Adjointness on `ConstructiveMat2 R`)**:
    For every skew element `ξᵀ = -ξ`, the inner derivation `ad_ξ` is skew-symmetric for
    `kmmMat2Metric`, holding constructively over any commutative ring `R`. -/
theorem kmmMat2Metric_killing_of_skew
    {ξ : ConstructiveMat2 R} (hξ : IsMat2Skew ξ) (u v : ConstructiveMat2 R) :
    kmmMat2Metric R (ξ * u - u * ξ) v + kmmMat2Metric R u (ξ * v - v * ξ) = 0 := by
  have h00 : ξ.a00 = -ξ.a00 := congrArg ConstructiveMat2.a00 hξ
  have h10 : ξ.a10 = -ξ.a01 := congrArg ConstructiveMat2.a01 hξ
  have h11 : ξ.a11 = -ξ.a11 := congrArg ConstructiveMat2.a11 hξ
  have h2_00 : (2 : R) * ξ.a00 = 0 := by
    calc (2 : R) * ξ.a00 = ξ.a00 + ξ.a00 := two_mul _
      _ = ξ.a00 + -ξ.a00 := by nth_rw 2 [h00]
      _ = 0 := add_neg_cancel _
  have h2_11 : (2 : R) * ξ.a11 = 0 := by
    calc (2 : R) * ξ.a11 = ξ.a11 + ξ.a11 := two_mul _
      _ = ξ.a11 + -ξ.a11 := by nth_rw 2 [h11]
      _ = 0 := add_neg_cancel _
  change mat2TraceLinearMap R
      (((ξ * u - u * ξ) + mat2Transpose (ξ * u - u * ξ)) * (v + mat2Transpose v)) +
    mat2TraceLinearMap R
      ((u + mat2Transpose u) * ((ξ * v - v * ξ) + mat2Transpose (ξ * v - v * ξ))) = 0
  have htr : ∀ M : ConstructiveMat2 R, mat2TraceLinearMap R M = M.a00 + M.a11 := fun _ => rfl
  simp only [htr, mat2_mul_a00, mat2_mul_a01, mat2_mul_a10, mat2_mul_a11,
    mat2_add_a00, mat2_add_a01, mat2_add_a10, mat2_add_a11,
    mat2_sub_a00, mat2_sub_a01, mat2_sub_a10, mat2_sub_a11,
    mat2_tr_a00, mat2_tr_a01, mat2_tr_a10, mat2_tr_a11]
  rw [h10]
  linear_combination ((u.a01 * v.a01 - u.a10 * v.a10) * 2) * h2_00 -
    ((u.a01 * v.a01 - u.a10 * v.a10) * 2) * h2_11

/-- **Operatorial Killing Bridge for KMM Prop. 4.8 / Prop. 6.16**:
    Every skew element `ξ` generates a constructive `IsOperatorialKillingField` simultaneously
    for the trace functional `mat2TraceLinearMap R` and the descending KMM metric `kmmMat2Metric R`. -/
theorem mat2_skew_innerDeriv_isOperatorialKilling
    {ξ : ConstructiveMat2 R} (hξ : IsMat2Skew ξ) :
    IsOperatorialKillingField R (ConstructiveMat2 R)
      (mat2TraceLinearMap R) (kmmMat2Metric R) (NoncommDerivation.innerDeriv (R := R) ξ) := by
  refine ⟨fun a => ?_, fun u v => ?_⟩
  · rw [NoncommDerivation.innerDeriv_apply, sub_eq_add_neg,
      (mat2TraceLinearMap R).map_add, (mat2TraceLinearMap R).map_neg,
      mem_stateCentralizer_mat2Trace R ξ a, add_neg_cancel]
  · change kmmMat2Metric R (ξ * u - u * ξ) v + kmmMat2Metric R u (ξ * v - v * ξ) = 0
    exact kmmMat2Metric_killing_of_skew hξ u v

/-- Flat Frobenius inner product `tr(Xᵀ Y)` on `ConstructiveMat2 R` (for the Otto /
    Bures–Wasserstein right `O(n)` submersion). -/
def mat2FrobeniusInner (X Y : ConstructiveMat2 R) : R :=
  mat2TraceLinearMap R (mat2Transpose X * Y)

/-- Right `𝔰𝔬(2)` Killing invariance for `mat2FrobeniusInner`:
    `⟨X Ω, Y⟩_F + ⟨X, Y Ω⟩_F = 0` for every skew `Ωᵀ = -Ω` over any commutative ring `R`. -/
theorem mat2FrobeniusInner_right_killing_of_skew
    {Ω : ConstructiveMat2 R} (hΩ : IsMat2Skew Ω) (X Y : ConstructiveMat2 R) :
    mat2FrobeniusInner (X * Ω) Y + mat2FrobeniusInner X (Y * Ω) = 0 := by
  have h00 : Ω.a00 = -Ω.a00 := congrArg ConstructiveMat2.a00 hΩ
  have h10 : Ω.a10 = -Ω.a01 := congrArg ConstructiveMat2.a01 hΩ
  have h11 : Ω.a11 = -Ω.a11 := congrArg ConstructiveMat2.a11 hΩ
  have h2_00 : (2 : R) * Ω.a00 = 0 := by
    calc (2 : R) * Ω.a00 = Ω.a00 + Ω.a00 := two_mul _
      _ = Ω.a00 + -Ω.a00 := by nth_rw 2 [h00]
      _ = 0 := add_neg_cancel _
  have h2_11 : (2 : R) * Ω.a11 = 0 := by
    calc (2 : R) * Ω.a11 = Ω.a11 + Ω.a11 := two_mul _
      _ = Ω.a11 + -Ω.a11 := by nth_rw 2 [h11]
      _ = 0 := add_neg_cancel _
  have htr : ∀ M : ConstructiveMat2 R, mat2TraceLinearMap R M = M.a00 + M.a11 := fun _ => rfl
  simp only [mat2FrobeniusInner, htr, mat2_mul_a00, mat2_mul_a01, mat2_mul_a10, mat2_mul_a11,
    mat2_tr_a00, mat2_tr_a01, mat2_tr_a10, mat2_tr_a11]
  rw [h10]
  linear_combination (X.a00 * Y.a00 + X.a10 * Y.a10) * h2_00 +
    (X.a01 * Y.a01 + X.a11 * Y.a11) * h2_11

/-- Constructive Bures–Wasserstein horizontality (`Sym(2)·A ⟂ A·𝔰𝔬(2)`) up to the characteristic-2
    factor `2`: `2 * ⟨S A, A Ω⟩_F = 0` for `Sᵀ = S` and `Ωᵀ = -Ω`. -/
theorem mat2FrobeniusInner_horiz_vert_two_mul_eq_zero
    {S Ω : ConstructiveMat2 R} (hS : IsMat2Symm S) (hΩ : IsMat2Skew Ω)
    (A : ConstructiveMat2 R) :
    (2 : R) * mat2FrobeniusInner (S * A) (A * Ω) = 0 := by
  have hS10 : S.a10 = S.a01 := congrArg ConstructiveMat2.a01 hS
  have h00 : Ω.a00 = -Ω.a00 := congrArg ConstructiveMat2.a00 hΩ
  have h10 : Ω.a10 = -Ω.a01 := congrArg ConstructiveMat2.a01 hΩ
  have h11 : Ω.a11 = -Ω.a11 := congrArg ConstructiveMat2.a11 hΩ
  have h2_00 : (2 : R) * Ω.a00 = 0 := by
    calc (2 : R) * Ω.a00 = Ω.a00 + Ω.a00 := two_mul _
      _ = Ω.a00 + -Ω.a00 := by nth_rw 2 [h00]
      _ = 0 := add_neg_cancel _
  have h2_11 : (2 : R) * Ω.a11 = 0 := by
    calc (2 : R) * Ω.a11 = Ω.a11 + Ω.a11 := two_mul _
      _ = Ω.a11 + -Ω.a11 := by nth_rw 2 [h11]
      _ = 0 := add_neg_cancel _
  have htr : ∀ M : ConstructiveMat2 R, mat2TraceLinearMap R M = M.a00 + M.a11 := fun _ => rfl
  simp only [mat2FrobeniusInner, htr, mat2_mul_a00, mat2_mul_a01, mat2_mul_a10, mat2_mul_a11,
    mat2_tr_a00, mat2_tr_a01, mat2_tr_a10, mat2_tr_a11]
  rw [hS10, h10]
  linear_combination
    ((A.a00 * S.a00 + A.a10 * S.a01) * A.a00 +
      (A.a00 * S.a01 + A.a10 * S.a11) * A.a10) * h2_00 +
    ((A.a01 * S.a00 + A.a11 * S.a01) * A.a01 +
      (A.a01 * S.a01 + A.a11 * S.a11) * A.a11) * h2_11

/-- Horizontal Bures–Wasserstein Lyapunov descent on `ConstructiveMat2 R`:
    `⟨S_U A, S_V A⟩_F = tr(S_U S_V (A Aᵀ))` when `S_Uᵀ = S_U`. -/
theorem mat2FrobeniusInner_horiz_eq_bures_lyapunov
    {S_U : ConstructiveMat2 R} (hSU : IsMat2Symm S_U) (S_V A : ConstructiveMat2 R) :
    mat2FrobeniusInner (S_U * A) (S_V * A) =
      mat2TraceLinearMap R (S_U * S_V * (A * mat2Transpose A)) := by
  have hSU10 : S_U.a10 = S_U.a01 := congrArg ConstructiveMat2.a01 hSU
  have htr : ∀ M : ConstructiveMat2 R, mat2TraceLinearMap R M = M.a00 + M.a11 := fun _ => rfl
  simp only [mat2FrobeniusInner, htr, mat2_mul_a00, mat2_mul_a01, mat2_mul_a10, mat2_mul_a11,
    mat2_tr_a00, mat2_tr_a01, mat2_tr_a10, mat2_tr_a11]
  rw [hSU10]
  ring

end Matrix2Algebra

end Matrix2Descent

section HolderAmariDuality

/-- KMM Theorem 7.7 exponent `p(α) = 2 / (1 - α)` mapping Amari `α ∈ (-1, 1)` to `L^p`. -/
def holderP {K : Type*} [Field K] (α : K) : K :=
  2 / (1 - α)

/-- Dual KMM Theorem 7.7 exponent `q(α) = 2 / (1 + α)` (which equals `p(-α)`). -/
def holderQ {K : Type*} [Field K] (α : K) : K :=
  2 / (1 + α)

theorem holderP_neg {K : Type*} [Field K] (α : K) :
    holderP (-α) = holderQ α := by
  rw [holderP, holderQ, sub_neg_eq_add]

theorem holderQ_neg {K : Type*} [Field K] (α : K) :
    holderQ (-α) = holderP α := by
  rw [holderQ, holderP, sub_eq_add_neg]

theorem holderP_zero {K : Type*} [Field K] (h1 : (1 : K) ≠ 0) :
    holderP (0 : K) = 2 := by
  have h11 : (1 : K) / 1 = 1 := by rw [div_eq_mul_inv, mul_inv_cancel₀ h1]
  rw [holderP, sub_zero]
  calc (2 : K) / 1 = (2 * 1) / 1 := by rw [mul_one]
    _ = 2 * (1 / 1) := mul_div_assoc 2 1 1
    _ = 2 * 1 := by rw [h11]
    _ = 2 := mul_one 2

theorem holderQ_zero {K : Type*} [Field K] (h1 : (1 : K) ≠ 0) :
    holderQ (0 : K) = 2 := by
  have h11 : (1 : K) / 1 = 1 := by rw [div_eq_mul_inv, mul_inv_cancel₀ h1]
  rw [holderQ, add_zero]
  calc (2 : K) / 1 = (2 * 1) / 1 := by rw [mul_one]
    _ = 2 * (1 / 1) := mul_div_assoc 2 1 1
    _ = 2 * 1 := by rw [h11]
    _ = 2 := mul_one 2

/-- **KMM Theorem 7.7 (Constructive `L^p / L^q` Hölder Conjugacy of `α ↔ -α`)**:
    Over any field of characteristic `≠ 2`, `1 / p(α) + 1 / q(α) = 1` constructively whenever
    `1 - α ≠ 0` and `1 + α ≠ 0`. -/
theorem holderP_inv_add_holderQ_inv
    {K : Type*} [Field K] (h2 : (2 : K) ≠ 0) (α : K)
    (h1m : 1 - α ≠ 0) (h1p : 1 + α ≠ 0) :
    1 / holderP α + 1 / holderQ α = 1 := by
  have h1 : (1 : K) ≠ 0 := fun h0 => h2 (by rw [← one_add_one_eq_two, h0, add_zero])
  have helper : ∀ {a b : K}, a ≠ 0 → b ≠ 0 → 1 / (a / b) = b / a := by
    intro a b ha hb
    have ha1 : a / a = 1 := by rw [div_eq_mul_inv, mul_inv_cancel₀ ha]
    have hb1 : b / b = 1 := by rw [div_eq_mul_inv, mul_inv_cancel₀ hb]
    have hba : (b / a) * a = b := by
      calc (b / a) * a = a * (b / a) := mul_comm _ _
        _ = (a * b) / a := (mul_div_assoc a b a).symm
        _ = (b * a) / a := by rw [mul_comm a b]
        _ = b * (a / a) := mul_div_assoc b a a
        _ = b * 1 := by rw [ha1]
        _ = b := mul_one b
    have hprod : (b / a) * (a / b) = 1 := by
      calc (b / a) * (a / b) = ((b / a) * a) / b := (mul_div_assoc (b / a) a b).symm
        _ = b / b := by rw [hba]
        _ = 1 := hb1
    have hne : a / b ≠ 0 := fun hz => by
      have h0 : (b / a) * (a / b) = 0 := by rw [hz, mul_zero]
      exact h1 (hprod.symm.trans h0)
    have hdiv : (a / b) / (a / b) = 1 := by rw [div_eq_mul_inv, mul_inv_cancel₀ hne]
    calc 1 / (a / b) = ((b / a) * (a / b)) / (a / b) := by rw [hprod]
      _ = (b / a) * ((a / b) / (a / b)) := mul_div_assoc _ _ _
      _ = (b / a) * 1 := by rw [hdiv]
      _ = b / a := mul_one _
  rw [holderP, holderQ, helper h2 h1m, helper h2 h1p, ← add_div]
  have hsum : (1 - α) + (1 + α) = (2 : K) := by
    calc (1 - α) + (1 + α) = (1 + -α) + (1 + α) := by rw [sub_eq_add_neg]
      _ = (1 + 1) + (-α + α) := by abel
      _ = 2 + 0 := by rw [one_add_one_eq_two, neg_add_cancel]
      _ = 2 := add_zero 2
  rw [hsum, div_eq_mul_inv, mul_inv_cancel₀ h2]

/-- **KMM Eq. (2.10)/(7.9) (Constructive Amari `α`-Connection Metric Duality)**:
    If `(∇⁺, ∇⁻)` are conjugate connections relative to bilinear pairing `g` with directional
    derivative `dG`, then the `α`-interpolated connections `∇^(α)` and `∇^(-α)` are conjugate. -/
theorem amari_alpha_dual_connection
    {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    (h2 : (2 : K) ≠ 0)
    (g : V →ₗ[K] V →ₗ[K] K)
    (nablaPlus nablaMinus : V → V → V)
    (dG : V → V → V → K)
    (hPlusMinus : ∀ X Y Z, g (nablaPlus X Y) Z + g Y (nablaMinus X Z) = dG X Y Z)
    (hMinusPlus : ∀ X Y Z, g (nablaMinus X Y) Z + g Y (nablaPlus X Z) = dG X Y Z)
    (α : K) (X Y Z : V) :
    let nablaAlpha (a : K) (u v : V) : V :=
      ((1 + a) / 2) • nablaPlus u v + ((1 - a) / 2) • nablaMinus u v
    g (nablaAlpha α X Y) Z + g Y (nablaAlpha (-α) X Z) = dG X Y Z := by
  intro nablaAlpha
  dsimp only [nablaAlpha]
  rw [g.map_add, g.map_smul, g.map_smul, LinearMap.add_apply,
    LinearMap.smul_apply, LinearMap.smul_apply,
    (g Y).map_add, (g Y).map_smul, (g Y).map_smul, smul_eq_mul, smul_eq_mul,
    smul_eq_mul, smul_eq_mul, ← sub_eq_add_neg 1 α, sub_neg_eq_add]
  have h1 : ((1 + α) / 2) * (g (nablaPlus X Y) Z + g Y (nablaMinus X Z)) +
      ((1 - α) / 2) * (g (nablaMinus X Y) Z + g Y (nablaPlus X Z)) =
      (((1 + α) / 2) + ((1 - α) / 2)) * dG X Y Z := by
    rw [hPlusMinus X Y Z, hMinusPlus X Y Z, add_mul]
  have hweight : (1 + α) / 2 + (1 - α) / 2 = (1 : K) := by
    rw [← add_div]
    have hnum : (1 + α) + (1 - α) = (2 : K) := by
      calc (1 + α) + (1 - α) = (1 + α) + (1 + -α) := by rw [sub_eq_add_neg]
        _ = (1 + 1) + (α + -α) := by abel
        _ = 2 + 0 := by rw [one_add_one_eq_two, add_neg_cancel]
        _ = 2 := add_zero 2
    rw [hnum, div_eq_mul_inv, mul_inv_cancel₀ h2]
  rw [hweight, one_mul] at h1
  calc ((1 + α) / 2 * g (nablaPlus X Y) Z + (1 - α) / 2 * g (nablaMinus X Y) Z) +
        ((1 - α) / 2 * g Y (nablaPlus X Z) + (1 + α) / 2 * g Y (nablaMinus X Z))
      = (1 + α) / 2 * (g (nablaPlus X Y) Z + g Y (nablaMinus X Z)) +
          (1 - α) / 2 * (g (nablaMinus X Y) Z + g Y (nablaPlus X Z)) := by
            rw [mul_add, mul_add]; abel
    _ = dG X Y Z := h1

end HolderAmariDuality

end ConstructiveCore

-- ============================================================================
-- SECTION 2: General n × n Matrix KMM Prop. 6.16 Descent
-- ============================================================================

section GeneralMatrixDescent

noncomputable section

open Matrix InfoGeometry.Architecture.MatrixSymmetricCone

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- KMM Prop. 6.16 symmetrized descending metric on `Matrix n n ℝ` built from
    `MatrixSymmetricCone.fisherRaoMetric` at the identity matrix `1`. -/
def kmmMatrixDescendingMetric (u v : Matrix n n ℝ) : ℝ :=
  fisherRaoMetric 1 (u + uᵀ) (v + vᵀ)

theorem kmmMatrixDescendingMetric_symm (u v : Matrix n n ℝ) :
    kmmMatrixDescendingMetric u v = kmmMatrixDescendingMetric v u :=
  fisherRaoMetric_symm 1 (u + uᵀ) (v + vᵀ)

/-- Commutator with a skew-symmetric matrix `ξᵀ = -ξ` commutes with symmetrization `u ↦ u + uᵀ`. -/
theorem commutator_skew_add_transpose
    {ξ : Matrix n n ℝ} (hξ : ξᵀ = -ξ) (u : Matrix n n ℝ) :
    (ξ * u - u * ξ) + (ξ * u - u * ξ)ᵀ = ξ * (u + uᵀ) - (u + uᵀ) * ξ := by
  rw [transpose_sub, transpose_mul, transpose_mul, hξ, neg_mul, mul_neg, sub_neg_eq_add,
    mul_add, add_mul]
  abel

/-- **KMM Proposition 6.16 (General `GL(n, ℝ) → SPD_n` Riemannian Submersion Descent)**:
    For every `ξ ∈ 𝔰𝔬(n)` (`ξᵀ = -ξ`) and tangent vectors `u, v`, `ad_ξ` is skew-symmetric for
    `kmmMatrixDescendingMetric`. -/
theorem kmm_prop616_matrix_descent
    {ξ : Matrix n n ℝ} (hξ : ξᵀ = -ξ) (u v : Matrix n n ℝ) :
    kmmMatrixDescendingMetric (ξ * u - u * ξ) v +
      kmmMatrixDescendingMetric u (ξ * v - v * ξ) = 0 := by
  dsimp only [kmmMatrixDescendingMetric, fisherRaoMetric]
  rw [commutator_skew_add_transpose hξ u, commutator_skew_add_transpose hξ v]
  simp only [one_mul, mul_one]
  rw [← mul_add, ← Matrix.trace_add]
  have hcomm :
      (ξ * (u + uᵀ) - (u + uᵀ) * ξ) * (v + vᵀ) +
        (u + uᵀ) * (ξ * (v + vᵀ) - (v + vᵀ) * ξ) =
      ξ * ((u + uᵀ) * (v + vᵀ)) - ((u + uᵀ) * (v + vᵀ)) * ξ := by
    rw [sub_mul, mul_sub]
    simp only [mul_assoc]
    abel
  rw [hcomm, Matrix.trace_sub, Matrix.trace_mul_comm ξ ((u + uᵀ) * (v + vᵀ)), sub_self, mul_zero]

/-- Flat Frobenius inner product `⟨X, Y⟩_F = tr(Xᵀ Y)` on `Matrix n n ℝ` for the
    Otto / Bures–Wasserstein submersion `Π(A) = A Aᵀ`. -/
def frobeniusInner (X Y : Matrix n n ℝ) : ℝ :=
  Matrix.trace (Xᵀ * Y)

omit [DecidableEq n] in
/-- Right `O(n)` Killing condition for Frobenius metric (`X ↦ X Ω`, `Ωᵀ = -Ω`):
    `⟨X Ω, Y⟩_F + ⟨X, Y Ω⟩_F = 0`. -/
theorem frobeniusInner_right_killing_of_skew
    {Ω : Matrix n n ℝ} (hΩ : Ωᵀ = -Ω) (X Y : Matrix n n ℝ) :
    frobeniusInner (X * Ω) Y + frobeniusInner X (Y * Ω) = 0 := by
  dsimp only [frobeniusInner]
  rw [Matrix.transpose_mul, hΩ, neg_mul, neg_mul, Matrix.trace_neg,
    Matrix.mul_assoc Ω Xᵀ Y, Matrix.trace_mul_comm Ω (Xᵀ * Y),
    ← Matrix.mul_assoc Xᵀ Y Ω, neg_add_cancel]

omit [DecidableEq n] in
/-- Horizontality `H_A ⟂ V_A` (`Sym(n)·A ⟂ A·𝔰𝔬(n)`) for the Bures–Wasserstein submersion:
    `⟨S A, A Ω⟩_F = 0` whenever `Sᵀ = S` and `Ωᵀ = -Ω`. -/
theorem frobeniusInner_horiz_vert_eq_zero
    {S Ω : Matrix n n ℝ} (hS : Sᵀ = S) (hΩ : Ωᵀ = -Ω) (A : Matrix n n ℝ) :
    frobeniusInner (S * A) (A * Ω) = 0 := by
  let M : Matrix n n ℝ := Aᵀ * S * A
  have hM : Mᵀ = M := by
    dsimp only [M]
    rw [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose, hS,
      Matrix.mul_assoc]
  have hstep : frobeniusInner (S * A) (A * Ω) = Matrix.trace (M * Ω) := by
    dsimp only [frobeniusInner, M]
    rw [Matrix.transpose_mul, hS]
    simp only [Matrix.mul_assoc]
  have hneg : Matrix.trace (M * Ω) = -Matrix.trace (M * Ω) := by
    calc Matrix.trace (M * Ω)
        = Matrix.trace ((M * Ω)ᵀ) := (Matrix.trace_transpose (M * Ω)).symm
      _ = Matrix.trace (Ωᵀ * Mᵀ) := by rw [Matrix.transpose_mul]
      _ = Matrix.trace ((-Ω) * M) := by rw [hΩ, hM]
      _ = -Matrix.trace (Ω * M) := by rw [neg_mul, Matrix.trace_neg]
      _ = -Matrix.trace (M * Ω) := by rw [Matrix.trace_mul_comm]
  rw [hstep]
  exact self_eq_neg.mp hneg

omit [DecidableEq n] in
/-- Descended Bures–Wasserstein Lyapunov metric on `H_A = Sym(n) · A`:
    `⟨S_U A, S_V A⟩_F = tr(S_U S_V (A Aᵀ))` where `M = A Aᵀ` and `S_U M + M S_U = U`. -/
theorem frobeniusInner_horiz_eq_bures_metric
    {S_U : Matrix n n ℝ} (hSU : S_Uᵀ = S_U) (S_V A : Matrix n n ℝ) :
    frobeniusInner (S_U * A) (S_V * A) = Matrix.trace (S_U * S_V * (A * Aᵀ)) := by
  dsimp only [frobeniusInner]
  rw [Matrix.transpose_mul, hSU, Matrix.mul_assoc Aᵀ S_U (S_V * A),
    ← Matrix.mul_assoc S_U S_V A, Matrix.trace_mul_comm Aᵀ (S_U * S_V * A),
    Matrix.mul_assoc (S_U * S_V) A Aᵀ]

/-- At `n = Fin 2`, `frobeniusInner` coincides definitionally with the existing repo owner
    `FiniteMatrixSymmetricSkew.frobeniusPairing`. -/
theorem frobeniusInner_fin2_eq_owner (X Y : Matrix (Fin 2) (Fin 2) ℝ) :
    frobeniusInner X Y =
      InfoGeometry.QuantumContext.FiniteMatrixSymmetricSkew.frobeniusPairing X Y :=
  rfl

/-- Connects general `n × n` `frobeniusInner_horiz_vert_eq_zero` at `n = Fin 2` to the
    existing owner `FiniteMatrixSymmetricSkew.symmetric_skew_frobenius_pairing_zero`. -/
theorem frobeniusInner_fin2_symm_skew_bridge (A : Matrix (Fin 2) (Fin 2) ℝ) :
    frobeniusInner
        (InfoGeometry.QuantumContext.FiniteMatrixSymmetricSkew.symmetricPartTwice A)
        (InfoGeometry.QuantumContext.FiniteMatrixSymmetricSkew.skewPartTwice A) = 0 := by
  rw [frobeniusInner_fin2_eq_owner]
  exact InfoGeometry.QuantumContext.FiniteMatrixSymmetricSkew.symmetric_skew_frobenius_pairing_zero A

/-- Connects the constructive `[Field K]` theorem `amari_alpha_dual_connection` directly to the
    existing repo owner `InfoGeometry.Modular.AmariChentsovDualConnections.DualConnectionManifold`. -/
theorem amari_alpha_dual_connection_recovers_owner
    {V : Type*} [AddCommGroup V] [Module ℝ V]
    (M : InfoGeometry.Modular.AmariChentsovDualConnections.DualConnectionManifold V)
    (α : ℝ) (X Y Z : V) :
    M.g (InfoGeometry.Modular.AmariChentsovDualConnections.alphaConnection M α X Y) Z +
      M.g Y (InfoGeometry.Modular.AmariChentsovDualConnections.alphaConnection M (-α) X Z) =
      M.diff_g X Y Z := by
  let gLM : V →ₗ[ℝ] V →ₗ[ℝ] ℝ :=
    LinearMap.mk₂ ℝ M.g M.g_add_left M.g_smul_left M.g_add_right M.g_smul_right
  have hPM : ∀ a b c, gLM (M.nabla_e a b) c + gLM b (M.nabla_m a c) = M.diff_g a b c :=
    fun a b c => (M.amari_duality a b c).symm
  have hMP : ∀ a b c, gLM (M.nabla_m a b) c + gLM b (M.nabla_e a c) = M.diff_g a b c := by
    intro a b c
    calc gLM (M.nabla_m a b) c + gLM b (M.nabla_e a c)
        = M.g c (M.nabla_m a b) + M.g (M.nabla_e a c) b := by
            change M.g (M.nabla_m a b) c + M.g b (M.nabla_e a c) =
              M.g c (M.nabla_m a b) + M.g (M.nabla_e a c) b
            rw [M.g_symm (M.nabla_m a b) c, M.g_symm b (M.nabla_e a c)]
      _ = M.diff_g a c b := by rw [add_comm, ← M.amari_duality a c b]
      _ = M.diff_g a b c := M.diff_g_symm a c b
  exact InfoGeometry.Canonical.KhesinMisiolekModinBridge.amari_alpha_dual_connection
    (by norm_num) gLM M.nabla_e M.nabla_m M.diff_g hPM hMP α X Y Z

end

end GeneralMatrixDescent

-- ============================================================================
-- SECTION 3: KMM Thm. 6.8 & Cor. 6.11–6.12 Spherical Hellinger Distance
-- ============================================================================

section SphericalHellinger

noncomputable section

open scoped BigOperators
open InfoGeometry.Physics.AmariSurprisalIwasawa

theorem hellingerDistanceSq_comm {D : ℕ} (P Q : PositiveDist D) :
    SouriauHellinger.hellingerDistanceSq P.p Q.p =
      SouriauHellinger.hellingerDistanceSq Q.p P.p := by
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [sub_sq, sub_sq]
  ring

/-- **KMM Theorem 6.8 (Euclidean–Hellinger–Bhattacharyya Identity)**:
    Directly on the repo owner `SouriauHellinger.hellingerDistanceSq`,
    `dist_H²(P, Q) = 2 * (1 - BC(P, Q))`. -/
theorem hellingerDistanceSq_eq_two_one_sub_bhattacharyya
    {D : ℕ} (P Q : PositiveDist D) :
    SouriauHellinger.hellingerDistanceSq P.p Q.p = 2 * (1 - bhattacharyyaOverlap P Q) := by
  unfold SouriauHellinger.hellingerDistanceSq bhattacharyyaOverlap
  have hpoint : ∀ i : Fin D,
      (Real.sqrt (P.p i) - Real.sqrt (Q.p i)) ^ 2 =
        P.p i + Q.p i - 2 * Real.sqrt (P.p i * Q.p i) := by
    intro i
    have hp := (P.h_pos i).le
    have hq := (Q.h_pos i).le
    rw [sub_sq, Real.sq_sqrt hp, Real.sq_sqrt hq, Real.sqrt_mul hp (Q.p i)]
    ring
  calc ∑ i, (Real.sqrt (P.p i) - Real.sqrt (Q.p i)) ^ 2
      = ∑ i, (P.p i + Q.p i - 2 * Real.sqrt (P.p i * Q.p i)) :=
          Finset.sum_congr rfl fun i _ => hpoint i
    _ = (∑ i, P.p i + ∑ i, Q.p i) - 2 * ∑ i, Real.sqrt (P.p i * Q.p i) := by
          rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum]
    _ = (1 + 1) - 2 * ∑ i, Real.sqrt (P.p i * Q.p i) := by
          rw [P.h_sum, Q.h_sum]
    _ = 2 * (1 - ∑ i, Real.sqrt (P.p i * Q.p i)) := by ring

/-- **KMM Cor. 6.11–6.12 (Spherical Chord–Arc Identity)**:
    `SouriauHellinger.hellingerDistanceSq P.p Q.p = 4 sin²(dist_FR(P, Q) / 4)`. -/
theorem hellingerDistanceSq_eq_four_sin_sq_quarter_fisherRao
    {D : ℕ} (hD : 0 < D) (P Q : PositiveDist D) :
    SouriauHellinger.hellingerDistanceSq P.p Q.p =
      4 * (Real.sin (fisherRaoDistance P Q / 4)) ^ 2 := by
  rw [hellingerDistanceSq_eq_two_one_sub_bhattacharyya]
  have hbc_ge : (-1 : ℝ) ≤ bhattacharyyaOverlap P Q := by
    linarith [bhattacharyyaOverlap_pos P Q hD]
  have hbc_le : bhattacharyyaOverlap P Q ≤ 1 :=
    bhattacharyyaOverlap_le_one P Q
  have hcos : Real.cos (Real.arccos (bhattacharyyaOverlap P Q)) =
      bhattacharyyaOverlap P Q :=
    Real.cos_arccos hbc_ge hbc_le
  have hdouble : Real.cos (Real.arccos (bhattacharyyaOverlap P Q)) =
      1 - 2 * (Real.sin (Real.arccos (bhattacharyyaOverlap P Q) / 2)) ^ 2 := by
    have h2 := Real.cos_two_mul (Real.arccos (bhattacharyyaOverlap P Q) / 2)
    have hsq := Real.sin_sq_add_cos_sq (Real.arccos (bhattacharyyaOverlap P Q) / 2)
    have hhalf : 2 * (Real.arccos (bhattacharyyaOverlap P Q) / 2) =
        Real.arccos (bhattacharyyaOverlap P Q) := by ring
    rw [hhalf] at h2
    linarith
  have hsin : 2 * (1 - bhattacharyyaOverlap P Q) =
      4 * (Real.sin (Real.arccos (bhattacharyyaOverlap P Q) / 2)) ^ 2 := by
    linarith
  have hfr : fisherRaoDistance P Q / 4 = Real.arccos (bhattacharyyaOverlap P Q) / 2 := by
    unfold fisherRaoDistance
    ring
  rw [hfr, hsin]

end

end SphericalHellinger

-- ============================================================================
-- SECTION 4: KMM Thm. 6.29 Finite Madelung Kähler Isometry (Sasaki-FR ↔ FS)
-- ============================================================================

section MadelungKahlerIsometry

noncomputable section

open scoped BigOperators

/-- Phase-weighted Madelung lift `ψ_i = √ρ_i exp(i c θ_i)` unifying both paper conventions:
    `c = 1/2` (KMM Fig. 6.3 / Prop. 6.36, matching eq. 6.25 verbatim) and `c = 1` (KMM eq. 6.22). -/
def madelungPsiWeighted (c : ℝ) {ι : Type*} (ρ θ : ι → ℝ) (i : ι) : ℂ :=
  ((Real.sqrt (ρ i) : ℝ) : ℂ) * Complex.exp (Complex.I * ((c * θ i : ℝ) : ℂ))

/-- Tangent vector `ψ̇_i = (ρ̇_i / (2 ρ_i) + i c θ̇_i) ψ_i` for phase weight `c`. -/
def madelungPsiDotWeighted (c : ℝ) {ι : Type*} (ρ θ ρdot θdot : ι → ℝ) (i : ι) : ℂ :=
  (((ρdot i / (2 * ρ i) : ℝ) : ℂ) + Complex.I * ((c * θdot i : ℝ) : ℂ)) *
    madelungPsiWeighted c ρ θ i

private theorem conj_mul_exp_I_ofReal (x : ℝ) :
    starRingEnd ℂ (Complex.exp (Complex.I * (x : ℂ))) *
      Complex.exp (Complex.I * (x : ℂ)) = 1 := by
  rw [← Complex.exp_conj, map_mul, Complex.conj_I, Complex.conj_ofReal,
    ← Complex.exp_add, neg_mul, neg_add_cancel, Complex.exp_zero]

private theorem conj_madelungPsiWeighted_mul_self
    (c : ℝ) {ι : Type*} (ρ θ : ι → ℝ) (hρ_pos : ∀ i, 0 < ρ i) (i : ι) :
    starRingEnd ℂ (madelungPsiWeighted c ρ θ i) * madelungPsiWeighted c ρ θ i = (ρ i : ℂ) := by
  rw [madelungPsiWeighted, map_mul, Complex.conj_ofReal]
  calc ((Real.sqrt (ρ i) : ℂ) * starRingEnd ℂ (Complex.exp (Complex.I * ((c * θ i : ℝ) : ℂ)))) *
        ((Real.sqrt (ρ i) : ℂ) * Complex.exp (Complex.I * ((c * θ i : ℝ) : ℂ)))
      = ((Real.sqrt (ρ i) : ℂ) * (Real.sqrt (ρ i) : ℂ)) *
          (starRingEnd ℂ (Complex.exp (Complex.I * ((c * θ i : ℝ) : ℂ))) *
            Complex.exp (Complex.I * ((c * θ i : ℝ) : ℂ))) := by ring
    _ = ((Real.sqrt (ρ i) * Real.sqrt (ρ i) : ℝ) : ℂ) * 1 := by
          rw [conj_mul_exp_I_ofReal, Complex.ofReal_mul]
    _ = (ρ i : ℂ) := by
          rw [Real.mul_self_sqrt (hρ_pos i).le, mul_one]

private theorem madelungPsiWeighted_normSq
    (c : ℝ) {ι : Type*} (ρ θ : ι → ℝ) (hρ_pos : ∀ i, 0 < ρ i) (i : ι) :
    Complex.normSq (madelungPsiWeighted c ρ θ i) = ρ i := by
  have h := Complex.normSq_eq_conj_mul_self (z := madelungPsiWeighted c ρ θ i)
  rw [conj_madelungPsiWeighted_mul_self c ρ θ hρ_pos i] at h
  exact Complex.ofReal_injective h

/-- Normalized `EuclideanSpace ℂ ι` representative in the existing projective QGT owner
    `InfoGeometry.QuantumGeometry.Projective.NormalizedState`. -/
def madelungNormalizedState
    (c : ℝ) {ι : Type*} [Fintype ι]
    (ρ θ : ι → ℝ) (hρ_pos : ∀ i, 0 < ρ i) (hρ_sum : ∑ i, ρ i = 1) :
    InfoGeometry.QuantumGeometry.Projective.NormalizedState (EuclideanSpace ℂ ι) where
  vec := WithLp.toLp 2 (madelungPsiWeighted c ρ θ)
  norm_sq := by
    rw [EuclideanSpace.inner_toLp_toLp]
    calc (madelungPsiWeighted c ρ θ) ⬝ᵥ star (madelungPsiWeighted c ρ θ)
        = ∑ i, madelungPsiWeighted c ρ θ i * starRingEnd ℂ (madelungPsiWeighted c ρ θ i) := rfl
      _ = ∑ i, starRingEnd ℂ (madelungPsiWeighted c ρ θ i) * madelungPsiWeighted c ρ θ i := by
            refine Finset.sum_congr rfl fun i _ => mul_comm _ _
      _ = ∑ i, (ρ i : ℂ) := Finset.sum_congr rfl fun i _ =>
            conj_madelungPsiWeighted_mul_self c ρ θ hρ_pos i
      _ = ((∑ i, ρ i : ℝ) : ℂ) := by push_cast; rfl
      _ = 1 := by rw [hρ_sum, Complex.ofReal_one]

/-- Diagonal Madelung tangent operator on `EuclideanSpace ℂ ι` mapping
    `ψ ↦ ψ̇` (`madelungPsiDotWeighted c ρ θ ρdot θdot`). -/
def madelungTangentOp
    (c : ℝ) {ι : Type*} [Fintype ι] (ρ ρdot θdot : ι → ℝ) :
    EuclideanSpace ℂ ι →L[ℂ] EuclideanSpace ℂ ι :=
  ⟨{ toFun := fun v => WithLp.toLp 2 fun i =>
        (((ρdot i / (2 * ρ i) : ℝ) : ℂ) + Complex.I * ((c * θdot i : ℝ) : ℂ)) * v.ofLp i
     map_add' := fun u v => by ext i; simp [mul_add]
     map_smul' := fun r u => by ext i; simp; ring },
   LinearMap.continuous_of_finiteDimensional _⟩

private theorem madelung_inner_weighted_eq_zero
    (c : ℝ) {ι : Type*} [Fintype ι]
    (ρ θ ρdot θdot : ι → ℝ)
    (hρ_pos : ∀ i, 0 < ρ i)
    (hρdot_sum : ∑ i, ρdot i = 0)
    (hgauge : ∑ i, θdot i * ρ i = 0) :
    ∑ i, starRingEnd ℂ (madelungPsiWeighted c ρ θ i) *
      madelungPsiDotWeighted c ρ θ ρdot θdot i = 0 := by
  have hpoint : ∀ i : ι,
      starRingEnd ℂ (madelungPsiWeighted c ρ θ i) *
        madelungPsiDotWeighted c ρ θ ρdot θdot i =
        ((ρdot i / 2 : ℝ) : ℂ) + ((c : ℝ) : ℂ) * Complex.I * ((θdot i * ρ i : ℝ) : ℂ) := by
    intro i
    have hne : ρ i ≠ 0 := (hρ_pos i).ne'
    calc starRingEnd ℂ (madelungPsiWeighted c ρ θ i) *
          madelungPsiDotWeighted c ρ θ ρdot θdot i
        = (((ρdot i / (2 * ρ i) : ℝ) : ℂ) + Complex.I * ((c * θdot i : ℝ) : ℂ)) *
            (starRingEnd ℂ (madelungPsiWeighted c ρ θ i) * madelungPsiWeighted c ρ θ i) := by
              dsimp only [madelungPsiDotWeighted]; ring
      _ = (((ρdot i / (2 * ρ i) : ℝ) : ℂ) + Complex.I * ((c * θdot i : ℝ) : ℂ)) *
            (ρ i : ℂ) := by
            rw [conj_madelungPsiWeighted_mul_self c ρ θ hρ_pos i]
      _ = ((ρdot i / (2 * ρ i) * ρ i : ℝ) : ℂ) +
            ((c : ℝ) : ℂ) * Complex.I * ((θdot i * ρ i : ℝ) : ℂ) := by
            push_cast; ring
      _ = ((ρdot i / 2 : ℝ) : ℂ) +
            ((c : ℝ) : ℂ) * Complex.I * ((θdot i * ρ i : ℝ) : ℂ) := by
            congr 1; congr 1; field_simp [hne]
  calc ∑ i, starRingEnd ℂ (madelungPsiWeighted c ρ θ i) *
        madelungPsiDotWeighted c ρ θ ρdot θdot i
      = ∑ i, (((ρdot i / 2 : ℝ) : ℂ) +
          ((c : ℝ) : ℂ) * Complex.I * ((θdot i * ρ i : ℝ) : ℂ)) :=
          Finset.sum_congr rfl fun i _ => hpoint i
    _ = ∑ i, ((ρdot i / 2 : ℝ) : ℂ) +
          ((c : ℝ) : ℂ) * Complex.I * ∑ i, ((θdot i * ρ i : ℝ) : ℂ) := by
          rw [Finset.sum_add_distrib, Finset.mul_sum]
    _ = ((∑ i, ρdot i / 2 : ℝ) : ℂ) +
          ((c : ℝ) : ℂ) * Complex.I * ((∑ i, θdot i * ρ i : ℝ) : ℂ) := by
          push_cast; rfl
    _ = 0 := by
          simp [← Finset.sum_div, hρdot_sum, hgauge]

/-- **QGT Owner Bridge & Phase Convention Lock (`KMM Thm. 6.29`)**:
    Evaluates the repository owner `InfoGeometry.QuantumGeometry.Projective.fubiniStudyMetric`
    on `madelungNormalizedState c ρ θ` and `madelungTangentOp c ρ ρdot θdot`, proving exact
    equality with `∑_i ((1/4) (ρ̇_i / ρ_i)² + c² θ̇_i²) ρ_i` under `∑ ρ̇_i = 0` and
    Hopf gauge `∑ θ̇_i ρ_i = 0`. -/
theorem qgt_fubiniStudyMetric_madelung_eq_weighted
    (c : ℝ) {ι : Type*} [Fintype ι]
    (ρ θ ρdot θdot : ι → ℝ)
    (hρ_pos : ∀ i, 0 < ρ i)
    (hρ_sum : ∑ i, ρ i = 1)
    (hρdot_sum : ∑ i, ρdot i = 0)
    (hgauge : ∑ i, θdot i * ρ i = 0) :
    InfoGeometry.QuantumGeometry.Projective.fubiniStudyMetric
        (madelungNormalizedState c ρ θ hρ_pos hρ_sum)
        (madelungTangentOp c ρ ρdot θdot)
        (madelungTangentOp c ρ ρdot θdot) =
      ∑ i, ((1 / 4 : ℝ) * (ρdot i / ρ i) ^ 2 + c ^ 2 * (θdot i) ^ 2) * ρ i := by
  let ψ := madelungNormalizedState c ρ θ hρ_pos hρ_sum
  let T := madelungTangentOp c ρ ρdot θdot
  have hTvec : T ψ.vec = WithLp.toLp 2 (madelungPsiDotWeighted c ρ θ ρdot θdot) := by
    ext i
    rfl
  have hψvec : ψ.vec = WithLp.toLp 2 (madelungPsiWeighted c ρ θ) := rfl
  have hinner0 : inner ℂ ψ.vec (T ψ.vec) = 0 := by
    rw [hTvec, hψvec, EuclideanSpace.inner_toLp_toLp]
    calc (madelungPsiDotWeighted c ρ θ ρdot θdot) ⬝ᵥ star (madelungPsiWeighted c ρ θ)
        = ∑ i, madelungPsiDotWeighted c ρ θ ρdot θdot i *
            starRingEnd ℂ (madelungPsiWeighted c ρ θ i) := rfl
      _ = ∑ i, starRingEnd ℂ (madelungPsiWeighted c ρ θ i) *
            madelungPsiDotWeighted c ρ θ ρdot θdot i := by
            refine Finset.sum_congr rfl fun i _ => mul_comm _ _
      _ = 0 := madelung_inner_weighted_eq_zero c ρ θ ρdot θdot hρ_pos hρdot_sum hgauge
  have hqgt : InfoGeometry.QuantumGeometry.Projective.fubiniStudyMetric ψ T T =
      ∑ i, Complex.normSq (madelungPsiDotWeighted c ρ θ ρdot θdot i) := by
    dsimp only [InfoGeometry.QuantumGeometry.Projective.fubiniStudyMetric,
      InfoGeometry.QuantumGeometry.Projective.QGT]
    change (inner ℂ (T ψ.vec) (T ψ.vec) -
        inner ℂ (T ψ.vec) ψ.vec * inner ℂ ψ.vec (T ψ.vec)).re =
      ∑ i, Complex.normSq (madelungPsiDotWeighted c ρ θ ρdot θdot i)
    rw [hinner0, mul_zero, sub_zero, hTvec, EuclideanSpace.inner_toLp_toLp]
    have hdiag : (madelungPsiDotWeighted c ρ θ ρdot θdot) ⬝ᵥ
        star (madelungPsiDotWeighted c ρ θ ρdot θdot) =
        ((∑ i, Complex.normSq (madelungPsiDotWeighted c ρ θ ρdot θdot i) : ℝ) : ℂ) := by
      calc (madelungPsiDotWeighted c ρ θ ρdot θdot) ⬝ᵥ
            star (madelungPsiDotWeighted c ρ θ ρdot θdot)
          = ∑ i, madelungPsiDotWeighted c ρ θ ρdot θdot i *
              starRingEnd ℂ (madelungPsiDotWeighted c ρ θ ρdot θdot i) := rfl
        _ = ∑ i, ((Complex.normSq (madelungPsiDotWeighted c ρ θ ρdot θdot i) : ℝ) : ℂ) := by
              refine Finset.sum_congr rfl fun i _ => Complex.mul_conj _
        _ = ((∑ i, Complex.normSq (madelungPsiDotWeighted c ρ θ ρdot θdot i) : ℝ) : ℂ) := by
              push_cast; rfl
    rw [hdiag, Complex.ofReal_re]
  rw [hqgt]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hne : ρ i ≠ 0 := (hρ_pos i).ne'
  have hre : (((ρdot i / (2 * ρ i) : ℝ) : ℂ) + Complex.I * ((c * θdot i : ℝ) : ℂ)).re =
      ρdot i / (2 * ρ i) := by
    rw [Complex.add_re, Complex.mul_re]
    simp only [Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im]
    ring
  have him : (((ρdot i / (2 * ρ i) : ℝ) : ℂ) + Complex.I * ((c * θdot i : ℝ) : ℂ)).im =
      c * θdot i := by
    rw [Complex.add_im, Complex.mul_im]
    simp only [Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im]
    ring
  have hlin : Complex.normSq (((ρdot i / (2 * ρ i) : ℝ) : ℂ) +
      Complex.I * ((c * θdot i : ℝ) : ℂ)) =
      (ρdot i / (2 * ρ i)) ^ 2 + (c * θdot i) ^ 2 := by
    rw [Complex.normSq_apply, hre, him, sq, sq]
  rw [madelungPsiDotWeighted, map_mul, hlin, madelungPsiWeighted_normSq c ρ θ hρ_pos i]
  field_simp [hne]
  ring

/-- `c = 1/2` QGT specialization (KMM Fig. 6.3 / Prop. 6.36): recovers KMM eq. `(6.25)`
    `(1/4) ∑ ((ρ̇_i/ρ_i)² + θ̇_i²) ρ_i` verbatim. -/
theorem qgt_fubiniStudyMetric_madelung_half_eq_sasaki
    {ι : Type*} [Fintype ι]
    (ρ θ ρdot θdot : ι → ℝ)
    (hρ_pos : ∀ i, 0 < ρ i)
    (hρ_sum : ∑ i, ρ i = 1)
    (hρdot_sum : ∑ i, ρdot i = 0)
    (hgauge : ∑ i, θdot i * ρ i = 0) :
    InfoGeometry.QuantumGeometry.Projective.fubiniStudyMetric
        (madelungNormalizedState (1 / 2) ρ θ hρ_pos hρ_sum)
        (madelungTangentOp (1 / 2) ρ ρdot θdot)
        (madelungTangentOp (1 / 2) ρ ρdot θdot) =
      (1 / 4 : ℝ) * ∑ i, ((ρdot i / ρ i) ^ 2 + (θdot i) ^ 2) * ρ i := by
  rw [qgt_fubiniStudyMetric_madelung_eq_weighted (1 / 2) ρ θ ρdot θdot
      hρ_pos hρ_sum hρdot_sum hgauge, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  ring

/-- `c = 1` QGT specialization (KMM eq. `6.22` literal phase): coefficient `1` on `θ̇_i² ρ_i`. -/
theorem qgt_fubiniStudyMetric_madelung_one_eq
    {ι : Type*} [Fintype ι]
    (ρ θ ρdot θdot : ι → ℝ)
    (hρ_pos : ∀ i, 0 < ρ i)
    (hρ_sum : ∑ i, ρ i = 1)
    (hρdot_sum : ∑ i, ρdot i = 0)
    (hgauge : ∑ i, θdot i * ρ i = 0) :
    InfoGeometry.QuantumGeometry.Projective.fubiniStudyMetric
        (madelungNormalizedState 1 ρ θ hρ_pos hρ_sum)
        (madelungTangentOp 1 ρ ρdot θdot)
        (madelungTangentOp 1 ρ ρdot θdot) =
      ∑ i, ((1 / 4 : ℝ) * (ρdot i / ρ i) ^ 2 + (θdot i) ^ 2) * ρ i := by
  rw [qgt_fubiniStudyMetric_madelung_eq_weighted 1 ρ θ ρdot θdot
      hρ_pos hρ_sum hρdot_sum hgauge]
  refine Finset.sum_congr rfl fun i _ => ?_
  ring

-- ----------------------------------------------------------------------------
-- Second-Order Madelung Geodesic Calculus (Cone vs. Unit Sphere vs. CP^{n-1})
-- ----------------------------------------------------------------------------

/-- Time-dependent polar wavefunction `ψ(t) = r(t) exp(i φ(t))`. -/
def polarWave (r φ : ℝ → ℝ) (t : ℝ) : ℂ :=
  (r t : ℂ) * Complex.exp (Complex.I * (φ t : ℂ))

/-- Formal first-derivative velocity expression `ψ̇(t) = (r'(t) + i r(t) φ'(t)) exp(i φ(t))`. -/
def polarWaveDeriv (r r' φ φ' : ℝ → ℝ) (t : ℝ) : ℂ :=
  ((r' t : ℂ) + Complex.I * ((r t * φ' t : ℝ) : ℂ)) * Complex.exp (Complex.I * (φ t : ℂ))

/-- First derivative of `polarWave r φ` at `t`. -/
theorem hasDerivAt_polarWave
    {r φ : ℝ → ℝ} {t rd φd : ℝ}
    (hr : HasDerivAt r rd t) (hφ : HasDerivAt φ φd t) :
    HasDerivAt (polarWave r φ)
      (((rd : ℂ) + Complex.I * ((r t * φd : ℝ) : ℂ)) *
        Complex.exp (Complex.I * (φ t : ℂ))) t := by
  have hrC : HasDerivAt (fun s => (r s : ℂ)) (rd : ℂ) t := hr.ofReal_comp
  have hφC : HasDerivAt (fun s => (φ s : ℂ)) (φd : ℂ) t := hφ.ofReal_comp
  have hexpArg : HasDerivAt (fun s => Complex.I * (φ s : ℂ)) (Complex.I * (φd : ℂ)) t := by
    simpa only [mul_one] using hφC.const_mul Complex.I
  have hexp : HasDerivAt (fun s => Complex.exp (Complex.I * (φ s : ℂ)))
      ((Complex.I * (φd : ℂ)) * Complex.exp (Complex.I * (φ t : ℂ))) t := by
    simpa only [Function.comp_def, smul_eq_mul] using
      (Complex.hasDerivAt_exp (Complex.I * (φ t : ℂ))).scomp t hexpArg
  have hprod := hrC.mul hexp
  have heq : (rd : ℂ) * Complex.exp (Complex.I * (φ t : ℂ)) +
      (r t : ℂ) * ((Complex.I * (φd : ℂ)) * Complex.exp (Complex.I * (φ t : ℂ))) =
      ((rd : ℂ) + Complex.I * ((r t * φd : ℝ) : ℂ)) *
        Complex.exp (Complex.I * (φ t : ℂ)) := by
    push_cast; ring
  rw [heq] at hprod
  exact hprod

/-- Second derivative of `polarWave r φ`:
    `ψ̈ = [(r'' - r φ'²) + i (2 r' φ' + r φ'')] exp(i φ)`. -/
theorem hasDerivAt_polarWave_second
    {r r' φ φ' : ℝ → ℝ} {t rd rdd φd φdd : ℝ}
    (hr : HasDerivAt r rd t) (hr' : HasDerivAt r' rdd t)
    (hφ : HasDerivAt φ φd t) (hφ' : HasDerivAt φ' φdd t)
    (hr_eq : r' t = rd) (hφ_eq : φ' t = φd) :
    HasDerivAt (polarWaveDeriv r r' φ φ')
      ((((rdd - r t * φd ^ 2 : ℝ) : ℂ) +
        Complex.I * ((2 * rd * φd + r t * φdd : ℝ) : ℂ)) *
        Complex.exp (Complex.I * (φ t : ℂ))) t := by
  have hrC : HasDerivAt (fun s => (r s : ℂ)) (rd : ℂ) t := hr.ofReal_comp
  have hr'C : HasDerivAt (fun s => (r' s : ℂ)) (rdd : ℂ) t := hr'.ofReal_comp
  have hφC : HasDerivAt (fun s => (φ s : ℂ)) (φd : ℂ) t := hφ.ofReal_comp
  have hφ'C : HasDerivAt (fun s => (φ' s : ℂ)) (φdd : ℂ) t := hφ'.ofReal_comp
  have hrφ' : HasDerivAt (fun s => (r s * φ' s : ℝ)) (rd * φd + r t * φdd) t := by
    have hp := hr.fun_mul hφ'
    rw [hφ_eq] at hp
    exact hp
  have hcoeff : HasDerivAt
      (fun s => (r' s : ℂ) + Complex.I * ((r s * φ' s : ℝ) : ℂ))
      ((rdd : ℂ) + Complex.I * ((rd * φd + r t * φdd : ℝ) : ℂ)) t := by
    simpa only [mul_one] using hr'C.fun_add (hrφ'.ofReal_comp.const_mul Complex.I)
  have hexpArg : HasDerivAt (fun s => Complex.I * (φ s : ℂ)) (Complex.I * (φd : ℂ)) t := by
    simpa only [mul_one] using hφC.const_mul Complex.I
  have hexp : HasDerivAt (fun s => Complex.exp (Complex.I * (φ s : ℂ)))
      ((Complex.I * (φd : ℂ)) * Complex.exp (Complex.I * (φ t : ℂ))) t := by
    simpa only [Function.comp_def, smul_eq_mul] using
      (Complex.hasDerivAt_exp (Complex.I * (φ t : ℂ))).scomp t hexpArg
  have hprod := hcoeff.fun_mul hexp
  have heq :
      ((rdd : ℂ) + Complex.I * ((rd * φd + r t * φdd : ℝ) : ℂ)) *
          Complex.exp (Complex.I * (φ t : ℂ)) +
        ((r' t : ℂ) + Complex.I * ((r t * φ' t : ℝ) : ℂ)) *
          ((Complex.I * (φd : ℂ)) * Complex.exp (Complex.I * (φ t : ℂ))) =
      ((((rdd - r t * φd ^ 2 : ℝ) : ℂ) +
          Complex.I * ((2 * rd * φd + r t * φdd : ℝ) : ℂ)) *
        Complex.exp (Complex.I * (φ t : ℂ))) := by
    rw [hr_eq, hφ_eq]
    push_cast
    calc ((rdd : ℂ) + Complex.I * ((rd : ℂ) * (φd : ℂ) + (r t : ℂ) * (φdd : ℂ))) *
            Complex.exp (Complex.I * (φ t : ℂ)) +
          ((rd : ℂ) + Complex.I * ((r t : ℂ) * (φd : ℂ))) *
            (Complex.I * (φd : ℂ) * Complex.exp (Complex.I * (φ t : ℂ)))
        = ((rdd : ℂ) + (r t : ℂ) * (φd : ℂ) ^ 2 * Complex.I ^ 2 +
            Complex.I * (2 * (rd : ℂ) * (φd : ℂ) + (r t : ℂ) * (φdd : ℂ))) *
            Complex.exp (Complex.I * (φ t : ℂ)) := by ring
      _ = (((rdd : ℂ) - (r t : ℂ) * (φd : ℂ) ^ 2) +
            Complex.I * (2 * (rd : ℂ) * (φd : ℂ) + (r t : ℂ) * (φdd : ℂ))) *
            Complex.exp (Complex.I * (φ t : ℂ)) := by
            rw [Complex.I_sq]; ring
  rw [heq] at hprod
  exact hprod

/-- Exact polar bracket identity for `ψ̈ + E ψ`: shifts the real bracket by `+ E r`. -/
theorem polarWave_second_add_E_eq (E rt rd rdd φt φd φdd : ℝ) :
    ((((rdd - rt * φd ^ 2 : ℝ) : ℂ) +
        Complex.I * ((2 * rd * φd + rt * φdd : ℝ) : ℂ)) *
        Complex.exp (Complex.I * (φt : ℂ))) +
      (E : ℂ) * ((rt : ℂ) * Complex.exp (Complex.I * (φt : ℂ))) =
    ((((rdd - rt * φd ^ 2 + E * rt : ℝ) : ℂ) +
        Complex.I * ((2 * rd * φd + rt * φdd : ℝ) : ℂ)) *
      Complex.exp (Complex.I * (φt : ℂ))) := by
  push_cast; ring

/-- Derivative of componentwise angular momentum `ρ(s) φ'(s) = r(s)^2 φ'(s)`:
    `d/dt (r² φ') = r (2 r' φ' + r φ'')`. -/
theorem hasDerivAt_rho_mul_phaseDeriv
    {r φ' : ℝ → ℝ} {t rd φd φdd : ℝ}
    (hr : HasDerivAt r rd t) (hφ' : HasDerivAt φ' φdd t) (hφ_eq : φ' t = φd) :
    HasDerivAt (fun s => (r s) ^ 2 * φ' s) (r t * (2 * rd * φd + r t * φdd)) t := by
  have hr2 : HasDerivAt (fun s => (r s) ^ 2) (2 * r t * rd) t := by
    have hp := hr.fun_mul hr
    have heq : rd * r t + r t * rd = 2 * r t * rd := by
      rw [mul_comm rd (r t), ← two_mul (r t * rd), mul_assoc]
    simpa only [sq, heq] using hp
  have hprod := hr2.fun_mul hφ'
  rw [hφ_eq] at hprod
  have heq : 2 * r t * rd * φd + (r t) ^ 2 * φdd = r t * (2 * rd * φd + r t * φdd) := by ring
  rw [heq] at hprod
  exact hprod

/-- Automatic conservation of Hopf horizontality `∑_k ρ_k φ'_k` whenever the imaginary
    bracket `2 r'_k φ'_k + r_k φ''_k = 0` vanishes componentwise along the geodesic. -/
theorem hopf_horizontality_deriv_eq_zero
    {ι : Type*} [Fintype ι]
    (r φ' : ι → ℝ → ℝ) (t : ℝ) (rd φd φdd : ι → ℝ)
    (hr : ∀ k, HasDerivAt (r k) (rd k) t)
    (hφ' : ∀ k, HasDerivAt (φ' k) (φdd k) t)
    (hφ_eq : ∀ k, φ' k t = φd k)
    (himag : ∀ k, 2 * rd k * φd k + r k t * φdd k = 0) :
    HasDerivAt (fun s => ∑ k, (r k s) ^ 2 * φ' k s) 0 t := by
  have hsum := HasDerivAt.fun_sum (u := Finset.univ) fun k _ =>
    hasDerivAt_rho_mul_phaseDeriv (hr k) (hφ' k) (hφ_eq k)
  have hz : (∑ k, r k t * (2 * rd k * φd k + r k t * φdd k)) = 0 := by
    refine Finset.sum_eq_zero fun k _ => ?_
    rw [himag k, mul_zero]
  rw [hz] at hsum
  exact hsum

/-- **KMM eq. (6.7) via Existing Repo Owner `MadelungLogDensityCalculus`**:
    Using `InfoGeometry.Algebra.MadelungLogDensityCalculus.sqrt_density_curvature`,
    from `(√ρ)'' / √ρ - φ̇² + E = 0` directly derives `(log ρ)'' + (1/2) ((log ρ)')² - 2 φ̇² = -2 E`. -/
theorem kmm_eq67_from_madelungLogDensityCalculus
    (ρ : ℝ → ℝ) (t φd E : ℝ)
    (hpos : ∀ s, 0 < ρ s)
    (hdiff : Differentiable ℝ ρ)
    (hlog2 : DifferentiableAt ℝ (deriv (fun s => Real.log (ρ s))) t)
    (hreal : deriv (deriv (fun s => Real.sqrt (ρ s))) t / Real.sqrt (ρ t) - φd ^ 2 + E = 0) :
    deriv (deriv (fun s => Real.log (ρ s))) t +
        (1 / 2 : ℝ) * (deriv (fun s => Real.log (ρ s)) t) ^ 2 - 2 * φd ^ 2 = -2 * E := by
  have hcurv := InfoGeometry.Algebra.MadelungLogDensityCalculus.sqrt_density_curvature
    ρ t hpos hdiff hlog2
  linarith only [hcurv, hreal]

/-- **KMM eq. (6.7) Log-Density Acceleration Identity**:
    From the real bracket `r'' - r φ'² + E r = 0` (`r ≠ 0`) with `u = 2 r'/r` and
    `u̇ = 2 (r''/r - (r'/r)²)`, obtains `u̇ + (1/2) u² - 2 φ'² = -2 E`. -/
theorem kmm_eq67_logDensity_accel
    {r rd rdd φd E : ℝ} (hr0 : r ≠ 0) (hreal : rdd - r * φd ^ 2 + E * r = 0) :
    2 * (rdd / r - (rd / r) ^ 2) + (1 / 2 : ℝ) * (2 * rd / r) ^ 2 - 2 * φd ^ 2 = -2 * E := by
  have h1 : rdd = r * φd ^ 2 - E * r := by linarith only [hreal]
  rw [h1]
  field_simp [hr0]
  ring

/-- Zero-phase specialization (`φ' = 0`): `u̇ + (1/2) u² = -2 E` (KMM eq. `6.7`). -/
theorem kmm_eq67_zero_phase
    {r rd rdd E : ℝ} (hr0 : r ≠ 0) (hreal : rdd + E * r = 0) :
    2 * (rdd / r - (rd / r) ^ 2) + (1 / 2 : ℝ) * (2 * rd / r) ^ 2 = -2 * E := by
  have h := kmm_eq67_logDensity_accel (rd := rd) (φd := 0) hr0 (by simpa using hreal)
  simpa using h

/-- **Flat Cone (`E = 0`, unnormalized `Vol`) Energy Conservation**:
    Along a straight-line geodesic `ψ̈ = 0` (`r''_k - r_k φ'_k² = 0` and
    `2 r'_k φ'_k + r_k φ''_k = 0`), kinetic energy `∑_k (r'_k² + r_k² φ'_k²)` has derivative `0`
    with no Lagrange multiplier. -/
theorem flat_cone_energy_deriv_eq_zero
    {ι : Type*} [Fintype ι]
    (r r' φ' : ι → ℝ → ℝ) (t : ℝ) (rd rdd φd φdd : ι → ℝ)
    (hr : ∀ k, HasDerivAt (r k) (rd k) t)
    (hr' : ∀ k, HasDerivAt (r' k) (rdd k) t)
    (hφ' : ∀ k, HasDerivAt (φ' k) (φdd k) t)
    (hr_eq : ∀ k, r' k t = rd k)
    (hφ_eq : ∀ k, φ' k t = φd k)
    (hreal : ∀ k, rdd k - r k t * (φd k) ^ 2 = 0)
    (himag : ∀ k, 2 * rd k * φd k + r k t * φdd k = 0) :
    HasDerivAt (fun s => ∑ k, ((r' k s) ^ 2 + (r k s) ^ 2 * (φ' k s) ^ 2)) 0 t := by
  have hcomp : ∀ k : ι,
      HasDerivAt (fun s => (r' k s) ^ 2 + (r k s) ^ 2 * (φ' k s) ^ 2)
        (2 * rd k * (rdd k - r k t * (φd k) ^ 2) +
          2 * r k t * φd k * (2 * rd k * φd k + r k t * φdd k)) t := by
    intro k
    have h1 : HasDerivAt (fun s => (r' k s) ^ 2) (2 * rd k * rdd k) t := by
      have hsq := (hr' k).fun_mul (hr' k)
      rw [hr_eq k] at hsq
      have heq : rdd k * rd k + rd k * rdd k = 2 * rd k * rdd k := by ring
      simpa only [sq, heq] using hsq
    have hr2 : HasDerivAt (fun s => (r k s) ^ 2) (2 * r k t * rd k) t := by
      have hp := (hr k).fun_mul (hr k)
      have heq : rd k * r k t + r k t * rd k = 2 * r k t * rd k := by ring
      simpa only [sq, heq] using hp
    have hφ2 : HasDerivAt (fun s => (φ' k s) ^ 2) (2 * φd k * φdd k) t := by
      have hsq := (hφ' k).fun_mul (hφ' k)
      rw [hφ_eq k] at hsq
      have heq : φdd k * φd k + φd k * φdd k = 2 * φd k * φdd k := by ring
      simpa only [sq, heq] using hsq
    have h2 : HasDerivAt (fun s => (r k s) ^ 2 * (φ' k s) ^ 2)
        (2 * r k t * rd k * (φd k) ^ 2 + (r k t) ^ 2 * (2 * φd k * φdd k)) t := by
      have hp := hr2.fun_mul hφ2
      rw [hφ_eq k] at hp
      exact hp
    have hsum1 := h1.fun_add h2
    have heq : 2 * rd k * rdd k +
        (2 * r k t * rd k * (φd k) ^ 2 + (r k t) ^ 2 * (2 * φd k * φdd k)) =
        2 * rd k * (rdd k - r k t * (φd k) ^ 2) +
          2 * r k t * φd k * (2 * rd k * φd k + r k t * φdd k) := by ring
    rw [heq] at hsum1
    exact hsum1
  have hsum := HasDerivAt.fun_sum (u := Finset.univ) fun k _ => hcomp k
  have hz : (∑ k, (2 * rd k * (rdd k - r k t * (φd k) ^ 2) +
      2 * r k t * φd k * (2 * rd k * φd k + r k t * φdd k))) = 0 := by
    refine Finset.sum_eq_zero fun k _ => ?_
    rw [hreal k, himag k, mul_zero, mul_zero, add_zero]
  rw [hz] at hsum
  exact hsum

/-- Second derivative of total mass `∑_k ρ_k(s) = ∑_k r_k(s)²`:
    the first derivative is `∑_k 2 r_k r'_k`, whose derivative is `2 ∑_k (r'_k² + r_k r''_k)`. -/
theorem unit_sphere_second_deriv_mass
    {ι : Type*} [Fintype ι]
    (r r' : ι → ℝ → ℝ) (t : ℝ) (rd rdd : ι → ℝ)
    (hr : ∀ k, HasDerivAt (r k) (rd k) t)
    (hr' : ∀ k, HasDerivAt (r' k) (rdd k) t)
    (hr_eq : ∀ k, r' k t = rd k) :
    HasDerivAt (fun s => ∑ k, 2 * r k s * r' k s)
      (2 * ∑ k, ((rd k) ^ 2 + r k t * rdd k)) t := by
  have hcomp : ∀ k : ι,
      HasDerivAt (fun s => 2 * r k s * r' k s) (2 * ((rd k) ^ 2 + r k t * rdd k)) t := by
    intro k
    have h2r : HasDerivAt (fun s => 2 * r k s) (2 * rd k) t := (hr k).const_mul 2
    have hp := h2r.fun_mul (hr' k)
    rw [hr_eq k] at hp
    have heq : 2 * rd k * rd k + 2 * r k t * rdd k = 2 * ((rd k) ^ 2 + r k t * rdd k) := by ring
    rw [heq] at hp
    exact hp
  have hsum := HasDerivAt.fun_sum (u := Finset.univ) fun k _ => hcomp k
  rw [← Finset.mul_sum] at hsum
  exact hsum

/-- **Unit Sphere (`∑ ρ_k = 1`) Lagrange Multiplier Identity**:
    From normalization `∑ r_k² = 1`, geodesic real bracket `r''_k - r_k φ'_k² + E r_k = 0`,
    and vanishing second mass variation `2 ∑ (r'_k² + r_k r''_k) = 0`, deduces
    `E = ∑_k (r'_k² + r_k² φ'_k²) = ∑_k |ψ̇_k|²`. -/
theorem unit_sphere_lagrange_multiplier_eq_energy
    {ι : Type*} [Fintype ι]
    (r rd rdd φd : ι → ℝ) (E : ℝ)
    (hsphere : ∑ k, (r k) ^ 2 = 1)
    (hreal : ∀ k, rdd k - r k * (φd k) ^ 2 + E * r k = 0)
    (hmass2 : 2 * ∑ k, ((rd k) ^ 2 + r k * rdd k) = 0) :
    E = ∑ k, ((rd k) ^ 2 + (r k) ^ 2 * (φd k) ^ 2) := by
  have hrdd : ∀ k, rdd k = r k * (φd k) ^ 2 - E * r k := fun k => by linarith [hreal k]
  have hsum_zero : ∑ k, ((rd k) ^ 2 + r k * rdd k) = 0 := by linarith only [hmass2]
  have hexpand : ∑ k, ((rd k) ^ 2 + r k * rdd k) =
      ∑ k, ((rd k) ^ 2 + (r k) ^ 2 * (φd k) ^ 2) - E * ∑ k, (r k) ^ 2 := by
    have hpt : ∀ k, (rd k) ^ 2 + r k * rdd k =
        ((rd k) ^ 2 + (r k) ^ 2 * (φd k) ^ 2) - E * (r k) ^ 2 := by
      intro k
      rw [hrdd k]
      ring
    calc ∑ k, ((rd k) ^ 2 + r k * rdd k)
        = ∑ k, (((rd k) ^ 2 + (r k) ^ 2 * (φd k) ^ 2) - E * (r k) ^ 2) :=
            Finset.sum_congr rfl fun k _ => hpt k
      _ = ∑ k, ((rd k) ^ 2 + (r k) ^ 2 * (φd k) ^ 2) - ∑ k, (E * (r k) ^ 2) := by
            rw [Finset.sum_sub_distrib]
      _ = ∑ k, ((rd k) ^ 2 + (r k) ^ 2 * (φd k) ^ 2) - E * ∑ k, (r k) ^ 2 := by
            rw [← Finset.mul_sum]
  rw [hexpand, hsphere, mul_one] at hsum_zero
  linarith

end

end MadelungKahlerIsometry

end InfoGeometry.Canonical.KhesinMisiolekModinBridge
