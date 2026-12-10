/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/

import InfoGeometry.Canonical.KhesinMisiolekModinInfoGeomBridge
import InfoGeometry.Canonical.NoncommutativeOperatorErlangenWeylJaynesInstantiations
import InfoGeometry.Canonical.SouriauHellingerSquareRootBridge
import InfoGeometry.Architecture.MatrixSymmetricConeFisherRao
import InfoGeometry.Physics.FiniteFisherRaoBhattacharyya
import InfoGeometry.Spectral.Numerical.QR
import InfoGeometry.Algebra.MatrixNoncommutativity
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Khesin–Misiołek–Modin Missing Geodesic, Factorization, & De Bruijn Bridges

Implements four theorem families complementing `KhesinMisiolekModinInfoGeomBridge.lean` and
existing repository owners (`SouriauHellingerSquareRootBridge`, `MatrixSymmetricConeFisherRao`,
`FiniteFisherRaoBhattacharyya`, `Spectral.Numerical.QR`):

1. **Section 1 (`ConstructiveCore` — zero `Classical.choice`, zero `noncomputable`)**:
   - Matrix transpose anti-homomorphism on `ConstructiveMat2 R` (`mat2Transpose_mul`), left
     orthogonal invariance `Qᵀ Q = 1 ⟹ (Q A)ᵀ (Q A) = Aᵀ A` (KMM Prop. 6.16 `QR` fiber),
     right orthogonal invariance `Q Qᵀ = 1 ⟹ (A Q)(A Q)ᵀ = A Aᵀ` (Otto / Bures fiber),
     and constructive `ConstructiveMat2 R` McCann–Bures displacement speed identity.
2. **Section 2 (Finite Fisher–Rao Great-Circle Geodesics — KMM Thm. 6.1, Cor. 6.5, Cor. 6.12)**:
   - Explicit spherical great-circle parameterization `√p_i(t) = cos(ω t) √p_i(0) + (sin(ω t)/ω) v_i`,
     constant speed `∑ v_i(t)² = ω²`, tangent orthogonality, KMM eq. `(6.7)` log-density ODE
     connection, exact Bhattacharyya overlap `cos(ω t)`, exact Fisher–Rao distance `2 ω t`,
     exact Hellinger identity `4 sin²(ω t / 2)`, and **finite-time boundary hitting**
     (`∃ k t*, 0 < t* < π / (2 ω) ∧ ρ_k(t*) = 0`, KMM Cor. 6.5 geodesic incompleteness).
3. **Section 3 (Real 2×2 QR Factorization & General `n × n` McCann / Bures–Wasserstein Geodesics)**:
   - Non-trivial explicit real `2 × 2` QR factorization (`qr2Q`, `qr2R`, `qr2_factorization`,
     `qr2_gram_eq_cholesky`) discharging `Spectral.Numerical.isOrthogonal` and
     `isUpperTriangular` whenever the first column norm is nonzero (KMM Prop. 6.17).
   - General `n × n` McCann displacement curve `M(t) = ((1-t)I + t S) M₀ ((1-t)I + t S)ᵀ`,
     vertical/horizontal lift velocity `((S - 1) A₀)`, exact Lyapunov tangent `(S - 1) M₀ + M₀ (S - 1)`,
     and Bures–Wasserstein displacement speed identity.
4. **Section 4 (Discrete Markov De Bruijn KL-Entropy Dissipation Identity — KMM Ch. 6.5)**:
   - Under detailed balance `π_i Q_{ij} = π_j Q_{ji}` and forward Kolmogorov equation
     `ρ̇_j = ∑_i ρ_i Q_{ij}`, proves `d/dt D_KL(ρ(t) ‖ π) = -D_F(ρ(t) ‖ π)`,
     nonnegativity `0 ≤ D_F`, and zero-dissipation characterization `D_F = 0 ↔ ∀ i j, Q_{ij} > 0 → ρ_i/π_i = ρ_j/π_j`.
-/

set_option autoImplicit false

namespace InfoGeometry.Canonical.KhesinMisiolekModinGeodesics

open InfoGeometry.Canonical.KhesinMisiolekModinBridge
open InfoGeometry.Canonical.NoncommutativeOperatorInstantiations
open InfoGeometry.Canonical.NoncommutativeOperatorInstantiations.ConstructiveMat2

-- ============================================================================
-- SECTION 1: Constructive 2×2 Fiber Invariance & McCann Displacement Identity
-- ============================================================================

section ConstructiveCore

variable {R : Type*}

private theorem mat2_tr_a00 (X : ConstructiveMat2 R) : (mat2Transpose X).a00 = X.a00 := rfl
private theorem mat2_tr_a01 (X : ConstructiveMat2 R) : (mat2Transpose X).a01 = X.a10 := rfl
private theorem mat2_tr_a10 (X : ConstructiveMat2 R) : (mat2Transpose X).a10 = X.a01 := rfl
private theorem mat2_tr_a11 (X : ConstructiveMat2 R) : (mat2Transpose X).a11 = X.a11 := rfl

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

/-- Constructive anti-homomorphism `(X * Y)ᵀ = Yᵀ * Xᵀ` on `ConstructiveMat2 R`. -/
theorem mat2Transpose_mul (X Y : ConstructiveMat2 R) :
    mat2Transpose (X * Y) = mat2Transpose Y * mat2Transpose X := by
  ext <;> simp only [mat2_tr_a00, mat2_tr_a01, mat2_tr_a10, mat2_tr_a11,
    mat2_mul_a00, mat2_mul_a01, mat2_mul_a10, mat2_mul_a11] <;> ring

/-- **KMM Prop. 6.16 Left-Fiber `O(2)` Invariance (`π(Q A) = π(A)` for `π(A) = Aᵀ A`)**:
    Holds constructively over any commutative ring `R`. -/
theorem mat2_left_orth_invariance
    {Q : ConstructiveMat2 R} (hQ : mat2Transpose Q * Q = 1) (A : ConstructiveMat2 R) :
    mat2Transpose (Q * A) * (Q * A) = mat2Transpose A * A := by
  calc mat2Transpose (Q * A) * (Q * A)
      = (mat2Transpose A * mat2Transpose Q) * (Q * A) := by rw [mat2Transpose_mul]
    _ = mat2Transpose A * ((mat2Transpose Q * Q) * A) := by
          rw [mul_assoc, ← mul_assoc (mat2Transpose Q) Q A]
    _ = mat2Transpose A * (1 * A) := by rw [hQ]
    _ = mat2Transpose A * A := by rw [one_mul]

/-- **Bures / Otto Right-Fiber `O(2)` Invariance (`Π(A Q) = Π(A)` for `Π(A) = A Aᵀ`)**:
    Holds constructively over any commutative ring `R`. -/
theorem mat2_right_orth_invariance
    {Q : ConstructiveMat2 R} (hQ : Q * mat2Transpose Q = 1) (A : ConstructiveMat2 R) :
    (A * Q) * mat2Transpose (A * Q) = A * mat2Transpose A := by
  calc (A * Q) * mat2Transpose (A * Q)
      = (A * Q) * (mat2Transpose Q * mat2Transpose A) := by rw [mat2Transpose_mul]
    _ = A * ((Q * mat2Transpose Q) * mat2Transpose A) := by
          rw [mul_assoc, ← mul_assoc Q (mat2Transpose Q) (mat2Transpose A)]
    _ = A * (1 * mat2Transpose A) := by rw [hQ]
    _ = A * mat2Transpose A := by rw [one_mul]

/-- Constructive `ConstructiveMat2 R` McCann–Bures displacement speed identity:
    `‖(S - 1) A‖_F² = tr(M + S M S - 2 • (S M))` for symmetric `S` and `M = A Aᵀ`. -/
theorem mat2_mccann_bures_speed_eq_displacement
    {S : ConstructiveMat2 R} (hS : IsMat2Symm S) (A : ConstructiveMat2 R) :
    mat2FrobeniusInner ((S - 1) * A) ((S - 1) * A) =
      mat2TraceLinearMap R
        (A * mat2Transpose A + S * (A * mat2Transpose A) * S -
          (2 : R) • (S * (A * mat2Transpose A))) := by
  have hS10 : S.a10 = S.a01 := congrArg ConstructiveMat2.a01 hS
  have htr : ∀ M : ConstructiveMat2 R, mat2TraceLinearMap R M = M.a00 + M.a11 := fun _ => rfl
  have h1a00 : (1 : ConstructiveMat2 R).a00 = 1 := rfl
  have h1a01 : (1 : ConstructiveMat2 R).a01 = 0 := rfl
  have h1a10 : (1 : ConstructiveMat2 R).a10 = 0 := rfl
  have h1a11 : (1 : ConstructiveMat2 R).a11 = 1 := rfl
  simp only [mat2FrobeniusInner, htr, mat2_add_a00, mat2_add_a11,
    mat2_sub_a00, mat2_sub_a01, mat2_sub_a10, mat2_sub_a11,
    mat2_mul_a00, mat2_mul_a01, mat2_mul_a10, mat2_mul_a11,
    mat2_smul_a00, mat2_smul_a11, mat2_tr_a00, mat2_tr_a01, mat2_tr_a10, mat2_tr_a11,
    h1a00, h1a01, h1a10, h1a11]
  rw [hS10]
  ring

end ConstructiveCore

-- ============================================================================
-- SECTION 2: Fisher–Rao Great-Circle Geodesics & Finite-Time Incompleteness
-- ============================================================================

section FisherRaoGreatCircleGeodesics

noncomputable section

open scoped BigOperators
open InfoGeometry.Physics.AmariSurprisalIwasawa

/-- Spherical amplitude curve `r_i(t) = cos(ω t) √(P_i) + (sin(ω t) / ω) v_i`
    representing the KMM Theorem 6.1 great-circle geodesic on the positive orthant sphere. -/
def fisherRaoGreatCircleAmp {D : ℕ}
    (P : PositiveDist D) (v : Fin D → ℝ) (ω t : ℝ) (i : Fin D) : ℝ :=
  Real.cos (ω * t) * Real.sqrt (P.p i) + (Real.sin (ω * t) / ω) * v i

/-- Amplitude velocity `r'_i(t) = -ω sin(ω t) √(P_i) + cos(ω t) v_i`. -/
def fisherRaoGreatCircleVel {D : ℕ}
    (P : PositiveDist D) (v : Fin D → ℝ) (ω t : ℝ) (i : Fin D) : ℝ :=
  -ω * Real.sin (ω * t) * Real.sqrt (P.p i) + Real.cos (ω * t) * v i

/-- Associated Fisher–Rao geodesic density `ρ_i(t) = r_i(t)²`. -/
def fisherRaoGreatCircleDensity {D : ℕ}
    (P : PositiveDist D) (v : Fin D → ℝ) (ω t : ℝ) (i : Fin D) : ℝ :=
  (fisherRaoGreatCircleAmp P v ω t i) ^ 2

theorem fisherRaoGreatCircleAmp_zero {D : ℕ}
    (P : PositiveDist D) (v : Fin D → ℝ) (ω : ℝ) (i : Fin D) :
    fisherRaoGreatCircleAmp P v ω 0 i = Real.sqrt (P.p i) := by
  simp [fisherRaoGreatCircleAmp]

theorem fisherRaoGreatCircleDensity_zero {D : ℕ}
    (P : PositiveDist D) (v : Fin D → ℝ) (ω : ℝ) (i : Fin D) :
    fisherRaoGreatCircleDensity P v ω 0 i = P.p i := by
  rw [fisherRaoGreatCircleDensity, fisherRaoGreatCircleAmp_zero,
    Real.sq_sqrt (P.h_pos i).le]

/-- Normalization preservation `∑_i ρ_i(t) = 1` for all `t : ℝ` along the great circle. -/
theorem fisherRaoGreatCircleAmp_normSq_eq_one {D : ℕ}
    (P : PositiveDist D) (v : Fin D → ℝ) (ω : ℝ) (hω : ω ≠ 0)
    (horth : ∑ i, Real.sqrt (P.p i) * v i = 0)
    (hspeed : ∑ i, (v i) ^ 2 = ω ^ 2) (t : ℝ) :
    ∑ i, fisherRaoGreatCircleDensity P v ω t i = 1 := by
  have hsq : ∑ i, (Real.sqrt (P.p i)) ^ 2 = 1 := by
    calc ∑ i, (Real.sqrt (P.p i)) ^ 2 = ∑ i, P.p i :=
          Finset.sum_congr rfl fun i _ => Real.sq_sqrt (P.h_pos i).le
      _ = 1 := P.h_sum
  have hpoint : ∀ i : Fin D,
      fisherRaoGreatCircleDensity P v ω t i =
        (Real.cos (ω * t)) ^ 2 * (Real.sqrt (P.p i)) ^ 2 +
          2 * Real.cos (ω * t) * (Real.sin (ω * t) / ω) * (Real.sqrt (P.p i) * v i) +
          (Real.sin (ω * t) / ω) ^ 2 * (v i) ^ 2 := by
    intro i
    dsimp only [fisherRaoGreatCircleDensity, fisherRaoGreatCircleAmp]
    ring
  calc ∑ i, fisherRaoGreatCircleDensity P v ω t i
      = ∑ i, ((Real.cos (ω * t)) ^ 2 * (Real.sqrt (P.p i)) ^ 2 +
          2 * Real.cos (ω * t) * (Real.sin (ω * t) / ω) * (Real.sqrt (P.p i) * v i) +
          (Real.sin (ω * t) / ω) ^ 2 * (v i) ^ 2) :=
          Finset.sum_congr rfl fun i _ => hpoint i
    _ = (Real.cos (ω * t)) ^ 2 * ∑ i, (Real.sqrt (P.p i)) ^ 2 +
          2 * Real.cos (ω * t) * (Real.sin (ω * t) / ω) * ∑ i, (Real.sqrt (P.p i) * v i) +
          (Real.sin (ω * t) / ω) ^ 2 * ∑ i, (v i) ^ 2 := by
          simp only [Finset.sum_add_distrib, ← Finset.mul_sum]
    _ = (Real.cos (ω * t)) ^ 2 * 1 + 0 + (Real.sin (ω * t) / ω) ^ 2 * ω ^ 2 := by
          rw [hsq, horth, hspeed, mul_zero, add_zero]
    _ = (Real.sin (ω * t)) ^ 2 + (Real.cos (ω * t)) ^ 2 := by
          field_simp [hω]
          ring
    _ = 1 := Real.sin_sq_add_cos_sq (ω * t)

/-- First derivative `d/dt r_i(t) = v_i(t)`. -/
theorem hasDerivAt_fisherRaoGreatCircleAmp {D : ℕ}
    (P : PositiveDist D) (v : Fin D → ℝ) (ω : ℝ) (hω : ω ≠ 0) (t : ℝ) (i : Fin D) :
    HasDerivAt (fun s => fisherRaoGreatCircleAmp P v ω s i)
      (fisherRaoGreatCircleVel P v ω t i) t := by
  have hlin : HasDerivAt (fun s => ω * s) ω t := by
    simpa using (hasDerivAt_id t).const_mul ω
  have hcos : HasDerivAt (fun s => Real.cos (ω * s)) (-Real.sin (ω * t) * ω) t := by
    simpa only [Function.comp_def] using (Real.hasDerivAt_cos (ω * t)).comp t hlin
  have hsin : HasDerivAt (fun s => Real.sin (ω * s)) (Real.cos (ω * t) * ω) t := by
    simpa only [Function.comp_def] using (Real.hasDerivAt_sin (ω * t)).comp t hlin
  have h1 := hcos.mul_const (Real.sqrt (P.p i))
  have h2 := (hsin.div_const ω).mul_const (v i)
  have hsum := h1.fun_add h2
  have heq : (-Real.sin (ω * t) * ω) * Real.sqrt (P.p i) +
      (Real.cos (ω * t) * ω / ω) * v i = fisherRaoGreatCircleVel P v ω t i := by
    dsimp only [fisherRaoGreatCircleVel]
    field_simp [hω]
  rw [heq] at hsum
  exact hsum

/-- Second derivative `r''_i(t) = -ω² r_i(t)` (sphere harmonic oscillator ODE). -/
theorem hasDerivAt_fisherRaoGreatCircleAmp_second {D : ℕ}
    (P : PositiveDist D) (v : Fin D → ℝ) (ω : ℝ) (hω : ω ≠ 0) (t : ℝ) (i : Fin D) :
    HasDerivAt (fun s => fisherRaoGreatCircleVel P v ω s i)
      (-(ω ^ 2) * fisherRaoGreatCircleAmp P v ω t i) t := by
  have hlin : HasDerivAt (fun s => ω * s) ω t := by
    simpa using (hasDerivAt_id t).const_mul ω

  have hsin : HasDerivAt (fun s => Real.sin (ω * s)) (Real.cos (ω * t) * ω) t := by
    simpa only [Function.comp_def] using (Real.hasDerivAt_sin (ω * t)).comp t hlin
  have hcos : HasDerivAt (fun s => Real.cos (ω * s)) (-Real.sin (ω * t) * ω) t := by
    simpa only [Function.comp_def] using (Real.hasDerivAt_cos (ω * t)).comp t hlin
  have h1 := ((hsin.const_mul (-ω)).mul_const (Real.sqrt (P.p i)))
  have h2 := hcos.mul_const (v i)
  have hsum := h1.fun_add h2
  have heq : (-ω * (Real.cos (ω * t) * ω)) * Real.sqrt (P.p i) +
      (-Real.sin (ω * t) * ω) * v i =
      -(ω ^ 2) * fisherRaoGreatCircleAmp P v ω t i := by
    dsimp only [fisherRaoGreatCircleAmp]
    field_simp [hω]
    ring
  rw [heq] at hsum
  exact hsum

/-- **KMM eq. (6.7) Connection**: The great-circle geodesic `r_i(t)` satisfies the zero-phase
    Madelung/log-density acceleration equation `u̇ + (1/2) u² = -2 ω²`. -/
theorem fisherRaoGreatCircle_satisfies_kmm_eq67 {D : ℕ}
    (P : PositiveDist D) (v : Fin D → ℝ) (ω t : ℝ) (i : Fin D)
    (hr0 : fisherRaoGreatCircleAmp P v ω t i ≠ 0) :
    2 * ((-(ω ^ 2) * fisherRaoGreatCircleAmp P v ω t i) / fisherRaoGreatCircleAmp P v ω t i -
        (fisherRaoGreatCircleVel P v ω t i / fisherRaoGreatCircleAmp P v ω t i) ^ 2) +
      (1 / 2 : ℝ) * (2 * fisherRaoGreatCircleVel P v ω t i / fisherRaoGreatCircleAmp P v ω t i) ^ 2 =
      -2 * (ω ^ 2) := by
  refine kmm_eq67_zero_phase hr0 ?_
  ring

/-- Constant speed `∑_i (r'_i(t))² = ω²` along the entire great circle. -/
theorem fisherRaoGreatCircle_speed_const {D : ℕ}
    (P : PositiveDist D) (v : Fin D → ℝ) (ω : ℝ)
    (horth : ∑ i, Real.sqrt (P.p i) * v i = 0)
    (hspeed : ∑ i, (v i) ^ 2 = ω ^ 2) (t : ℝ) :
    ∑ i, (fisherRaoGreatCircleVel P v ω t i) ^ 2 = ω ^ 2 := by
  have hsq : ∑ i, (Real.sqrt (P.p i)) ^ 2 = 1 := by
    calc ∑ i, (Real.sqrt (P.p i)) ^ 2 = ∑ i, P.p i :=
          Finset.sum_congr rfl fun i _ => Real.sq_sqrt (P.h_pos i).le
      _ = 1 := P.h_sum
  have hpoint : ∀ i : Fin D,
      (fisherRaoGreatCircleVel P v ω t i) ^ 2 =
        ω ^ 2 * (Real.sin (ω * t)) ^ 2 * (Real.sqrt (P.p i)) ^ 2 -
          2 * ω * Real.sin (ω * t) * Real.cos (ω * t) * (Real.sqrt (P.p i) * v i) +
          (Real.cos (ω * t)) ^ 2 * (v i) ^ 2 := by
    intro i
    dsimp only [fisherRaoGreatCircleVel]
    ring
  calc ∑ i, (fisherRaoGreatCircleVel P v ω t i) ^ 2
      = ∑ i, (ω ^ 2 * (Real.sin (ω * t)) ^ 2 * (Real.sqrt (P.p i)) ^ 2 -
          2 * ω * Real.sin (ω * t) * Real.cos (ω * t) * (Real.sqrt (P.p i) * v i) +
          (Real.cos (ω * t)) ^ 2 * (v i) ^ 2) :=
          Finset.sum_congr rfl fun i _ => hpoint i
    _ = ω ^ 2 * (Real.sin (ω * t)) ^ 2 * ∑ i, (Real.sqrt (P.p i)) ^ 2 -
          2 * ω * Real.sin (ω * t) * Real.cos (ω * t) * ∑ i, (Real.sqrt (P.p i) * v i) +
          (Real.cos (ω * t)) ^ 2 * ∑ i, (v i) ^ 2 := by
          simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
    _ = ω ^ 2 * ((Real.sin (ω * t)) ^ 2 + (Real.cos (ω * t)) ^ 2) := by
          rw [hsq, horth, hspeed]
          ring
    _ = ω ^ 2 := by rw [Real.sin_sq_add_cos_sq, mul_one]

/-- Orthogonality `∑_i r_i(t) r'_i(t) = 0` to the unit sphere tangent space for all `t`. -/
theorem fisherRaoGreatCircle_tangent_orth {D : ℕ}
    (P : PositiveDist D) (v : Fin D → ℝ) (ω : ℝ) (hω : ω ≠ 0)
    (horth : ∑ i, Real.sqrt (P.p i) * v i = 0)
    (hspeed : ∑ i, (v i) ^ 2 = ω ^ 2) (t : ℝ) :
    ∑ i, fisherRaoGreatCircleAmp P v ω t i * fisherRaoGreatCircleVel P v ω t i = 0 := by
  have hsq : ∑ i, (Real.sqrt (P.p i)) ^ 2 = 1 := by
    calc ∑ i, (Real.sqrt (P.p i)) ^ 2 = ∑ i, P.p i :=
          Finset.sum_congr rfl fun i _ => Real.sq_sqrt (P.h_pos i).le
      _ = 1 := P.h_sum
  have hpoint : ∀ i : Fin D,
      fisherRaoGreatCircleAmp P v ω t i * fisherRaoGreatCircleVel P v ω t i =
        (-ω * Real.cos (ω * t) * Real.sin (ω * t)) * (Real.sqrt (P.p i)) ^ 2 +
          ((Real.cos (ω * t)) ^ 2 - (Real.sin (ω * t)) ^ 2) * (Real.sqrt (P.p i) * v i) +
          (Real.cos (ω * t) * Real.sin (ω * t) / ω) * (v i) ^ 2 := by
    intro i
    dsimp only [fisherRaoGreatCircleAmp, fisherRaoGreatCircleVel]
    field_simp [hω]
    ring
  calc ∑ i, fisherRaoGreatCircleAmp P v ω t i * fisherRaoGreatCircleVel P v ω t i
      = ∑ i, ((-ω * Real.cos (ω * t) * Real.sin (ω * t)) * (Real.sqrt (P.p i)) ^ 2 +
          ((Real.cos (ω * t)) ^ 2 - (Real.sin (ω * t)) ^ 2) * (Real.sqrt (P.p i) * v i) +
          (Real.cos (ω * t) * Real.sin (ω * t) / ω) * (v i) ^ 2) :=
          Finset.sum_congr rfl fun i _ => hpoint i
    _ = (-ω * Real.cos (ω * t) * Real.sin (ω * t)) * ∑ i, (Real.sqrt (P.p i)) ^ 2 +
          ((Real.cos (ω * t)) ^ 2 - (Real.sin (ω * t)) ^ 2) * ∑ i, (Real.sqrt (P.p i) * v i) +
          (Real.cos (ω * t) * Real.sin (ω * t) / ω) * ∑ i, (v i) ^ 2 := by
          simp only [Finset.sum_add_distrib, ← Finset.mul_sum]
    _ = (-ω * Real.cos (ω * t) * Real.sin (ω * t)) * 1 + 0 +
          (Real.cos (ω * t) * Real.sin (ω * t) / ω) * ω ^ 2 := by
          rw [hsq, horth, hspeed, mul_zero]
    _ = 0 := by field_simp [hω]; ring

/-- Promotes the geodesic density at time `t` to `PositiveDist D` while `r_i(t) > 0`. -/
def fisherRaoGreatCircleDist {D : ℕ}
    (P : PositiveDist D) (v : Fin D → ℝ) (ω t : ℝ) (hω : ω ≠ 0)
    (horth : ∑ i, Real.sqrt (P.p i) * v i = 0)
    (hspeed : ∑ i, (v i) ^ 2 = ω ^ 2)
    (hamp_pos : ∀ i, 0 < fisherRaoGreatCircleAmp P v ω t i) :
    PositiveDist D where
  p := fisherRaoGreatCircleDensity P v ω t
  h_pos := fun i => sq_pos_of_pos (hamp_pos i)
  h_sum := fisherRaoGreatCircleAmp_normSq_eq_one P v ω hω horth hspeed t

/-- Exact Bhattacharyya overlap `BC(P, P(t)) = cos(ω t)` along the interior segment. -/
theorem fisherRaoGreatCircle_bhattacharyya_eq_cos {D : ℕ}
    (P : PositiveDist D) (v : Fin D → ℝ) (ω t : ℝ) (hω : ω ≠ 0)
    (horth : ∑ i, Real.sqrt (P.p i) * v i = 0)
    (hspeed : ∑ i, (v i) ^ 2 = ω ^ 2)
    (hamp_pos : ∀ i, 0 < fisherRaoGreatCircleAmp P v ω t i) :
    bhattacharyyaOverlap P (fisherRaoGreatCircleDist P v ω t hω horth hspeed hamp_pos) =
      Real.cos (ω * t) := by
  have hsq : ∑ i, (Real.sqrt (P.p i)) ^ 2 = 1 := by
    calc ∑ i, (Real.sqrt (P.p i)) ^ 2 = ∑ i, P.p i :=
          Finset.sum_congr rfl fun i _ => Real.sq_sqrt (P.h_pos i).le
      _ = 1 := P.h_sum
  unfold bhattacharyyaOverlap fisherRaoGreatCircleDist fisherRaoGreatCircleDensity
  simp only
  have hterm : ∀ i : Fin D,
      Real.sqrt (P.p i * (fisherRaoGreatCircleAmp P v ω t i) ^ 2) =
        Real.cos (ω * t) * (Real.sqrt (P.p i)) ^ 2 +
          (Real.sin (ω * t) / ω) * (Real.sqrt (P.p i) * v i) := by
    intro i
    rw [Real.sqrt_mul (P.h_pos i).le, Real.sqrt_sq (hamp_pos i).le]
    dsimp only [fisherRaoGreatCircleAmp]
    ring
  calc ∑ i, Real.sqrt (P.p i * (fisherRaoGreatCircleAmp P v ω t i) ^ 2)
      = ∑ i, (Real.cos (ω * t) * (Real.sqrt (P.p i)) ^ 2 +
          (Real.sin (ω * t) / ω) * (Real.sqrt (P.p i) * v i)) :=
          Finset.sum_congr rfl fun i _ => hterm i
    _ = Real.cos (ω * t) * ∑ i, (Real.sqrt (P.p i)) ^ 2 +
          (Real.sin (ω * t) / ω) * ∑ i, (Real.sqrt (P.p i) * v i) := by
          simp only [Finset.sum_add_distrib, ← Finset.mul_sum]
    _ = Real.cos (ω * t) * 1 + (Real.sin (ω * t) / ω) * 0 := by
          rw [hsq, horth]
    _ = Real.cos (ω * t) := by ring

/-- Exact arc-length parameterization: `dist_FR(P, P(t)) = 2 ω t` for `0 ≤ ω t ≤ π`. -/
theorem fisherRaoGreatCircle_distance_eq_two_mul {D : ℕ}
    (P : PositiveDist D) (v : Fin D → ℝ) (ω t : ℝ) (hω : ω ≠ 0)
    (horth : ∑ i, Real.sqrt (P.p i) * v i = 0)
    (hspeed : ∑ i, (v i) ^ 2 = ω ^ 2)
    (hamp_pos : ∀ i, 0 < fisherRaoGreatCircleAmp P v ω t i)
    (ht0 : 0 ≤ ω * t) (htpi : ω * t ≤ Real.pi) :
    fisherRaoDistance P (fisherRaoGreatCircleDist P v ω t hω horth hspeed hamp_pos) =
      2 * (ω * t) := by
  unfold fisherRaoDistance
  rw [fisherRaoGreatCircle_bhattacharyya_eq_cos, Real.arccos_cos ht0 htpi]

/-- Exact Hellinger identity along the great circle: `d_H²(P, P(t)) = 4 sin²(ω t / 2)`. -/
theorem fisherRaoGreatCircle_hellinger_eq_four_sin_sq {D : ℕ}
    (hD : 0 < D) (P : PositiveDist D) (v : Fin D → ℝ) (ω t : ℝ) (hω : ω ≠ 0)
    (horth : ∑ i, Real.sqrt (P.p i) * v i = 0)
    (hspeed : ∑ i, (v i) ^ 2 = ω ^ 2)
    (hamp_pos : ∀ i, 0 < fisherRaoGreatCircleAmp P v ω t i)
    (ht0 : 0 ≤ ω * t) (htpi : ω * t ≤ Real.pi) :
    SouriauHellinger.hellingerDistanceSq P.p
        (fisherRaoGreatCircleDist P v ω t hω horth hspeed hamp_pos).p =
      4 * (Real.sin (ω * t / 2)) ^ 2 := by
  rw [hellingerDistanceSq_eq_four_sin_sq_quarter_fisherRao hD,
    fisherRaoGreatCircle_distance_eq_two_mul P v ω t hω horth hspeed hamp_pos ht0 htpi]
  have heq : 2 * (ω * t) / 4 = ω * t / 2 := by ring
  rw [heq]

/-- **KMM Corollary 6.5 (Finite-Time Fisher–Rao Geodesic Incompleteness)**:
    Every unit/nonzero-speed great-circle geodesic (`ω > 0`) starting in the positive simplex
    `PositiveDist D` hits a boundary face `ρ_k(t*) = 0` in finite time `0 < t* < π / (2 ω)`. -/
theorem fisherRaoGreatCircle_hits_boundary_in_finite_time {D : ℕ}
    (P : PositiveDist D) (v : Fin D → ℝ) (ω : ℝ) (hω : 0 < ω)
    (horth : ∑ i, Real.sqrt (P.p i) * v i = 0)
    (hspeed : ∑ i, (v i) ^ 2 = ω ^ 2) :
    ∃ k : Fin D, ∃ t_star : ℝ,
      0 < t_star ∧ t_star < Real.pi / (2 * ω) ∧
        fisherRaoGreatCircleDensity P v ω t_star k = 0 := by
  have hk_neg : ∃ k : Fin D, v k < 0 := by
    by_contra hno
    push Not at hno
    have hnonneg : ∀ i ∈ (Finset.univ : Finset (Fin D)), 0 ≤ Real.sqrt (P.p i) * v i :=
      fun i _ => mul_nonneg (Real.sqrt_nonneg _) (hno i)
    have hzero_term := (Finset.sum_eq_zero_iff_of_nonneg hnonneg).mp horth
    have hv_zero : ∀ i : Fin D, v i = 0 := by
      intro i
      have hterm := hzero_term i (Finset.mem_univ i)
      have hsq_pos : 0 < Real.sqrt (P.p i) := Real.sqrt_pos.mpr (P.h_pos i)
      exact (mul_eq_zero.mp hterm).resolve_left hsq_pos.ne'
    have hsum_zero : ∑ i : Fin D, (v i) ^ 2 = 0 := by
      refine Finset.sum_eq_zero fun i _ => ?_
      rw [hv_zero i, zero_pow two_ne_zero]
    rw [hsum_zero] at hspeed
    nlinarith [sq_pos_of_pos hω]
  rcases hk_neg with ⟨k, hvk⟩
  let f : ℝ → ℝ := fun s => fisherRaoGreatCircleAmp P v ω s k
  let T : ℝ := Real.pi / (2 * ω)
  have hT_pos : 0 < T := div_pos Real.pi_pos (by linarith)
  have hf_cont : Continuous f := by
    dsimp only [f, fisherRaoGreatCircleAmp]
    fun_prop
  have hf0 : 0 < f 0 := by
    dsimp only [f]
    rw [fisherRaoGreatCircleAmp_zero]
    exact Real.sqrt_pos.mpr (P.h_pos k)
  have hfT : f T < 0 := by
    dsimp only [f, T, fisherRaoGreatCircleAmp]
    have harg : ω * (Real.pi / (2 * ω)) = Real.pi / 2 := by
      field_simp [hω.ne']
    rw [harg, Real.cos_pi_div_two, Real.sin_pi_div_two, zero_mul, zero_add]
    have hdiv_pos : 0 < (1 / ω) := one_div_pos.mpr hω
    exact mul_neg_of_pos_of_neg hdiv_pos hvk
  have hmem0 : (0 : ℝ) ∈ Set.Icc (f T) (f 0) := ⟨hfT.le, hf0.le⟩
  rcases intermediate_value_Icc' hT_pos.le hf_cont.continuousOn hmem0 with
    ⟨t_star, ⟨ht0, htT⟩, hft⟩
  have hne0 : t_star ≠ 0 := fun h0 => by rw [h0] at hft; exact hf0.ne' hft
  have hneT : t_star ≠ T := fun hT => by rw [hT] at hft; exact hfT.ne hft
  refine ⟨k, t_star, lt_of_le_of_ne ht0 hne0.symm, lt_of_le_of_ne htT hneT, ?_⟩
  dsimp only [fisherRaoGreatCircleDensity]
  change (f t_star) ^ 2 = 0
  rw [hft, zero_pow two_ne_zero]

end

end FisherRaoGreatCircleGeodesics

-- ============================================================================
-- SECTION 3: Real 2×2 QR Factorization (Prop. 6.17) & McCann SPD Geodesics
-- ============================================================================

section RealQRAndMcCannGeodesics

noncomputable section

open Matrix

/-- First diagonal QR entry `R₀₀ = √(A₀₀² + A₁₀²)` for real `2 × 2` matrices. -/
def qr2R00 (A : Matrix (Fin 2) (Fin 2) ℝ) : ℝ :=
  Real.sqrt (A 0 0 ^ 2 + A 1 0 ^ 2)

/-- Givens orthogonal factor `Q ∈ SO(2)` for KMM Proposition 6.17. -/
def qr2Q (A : Matrix (Fin 2) (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![A 0 0 / qr2R00 A, -(A 1 0 / qr2R00 A);
     A 1 0 / qr2R00 A, A 0 0 / qr2R00 A]

/-- Upper-triangular factor `R = Qᵀ A` for KMM Proposition 6.17. -/
def qr2R (A : Matrix (Fin 2) (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![qr2R00 A, (A 0 0 / qr2R00 A) * A 0 1 + (A 1 0 / qr2R00 A) * A 1 1;
     0, -(A 1 0 / qr2R00 A) * A 0 1 + (A 0 0 / qr2R00 A) * A 1 1]

/-- **KMM Proposition 6.17 (Non-trivial Real `2 × 2` QR Factorization)**:
    Whenever the first column norm is nonzero (`A₀₀² + A₁₀² ≠ 0`), decomposes `A = Q * R`
    with `Q` orthogonal (for `Spectral.Numerical.isOrthogonal`), `det Q = 1`,
    `R` upper triangular (for `Spectral.Numerical.isUpperTriangular`), and `0 < R₀₀`. -/
theorem qr2_factorization (A : Matrix (Fin 2) (Fin 2) ℝ)
    (hcol : A 0 0 ^ 2 + A 1 0 ^ 2 ≠ 0) :
    A = qr2Q A * qr2R A ∧
      InfoGeometry.Spectral.Numerical.isOrthogonal (qr2Q A) ∧
      InfoGeometry.Spectral.Numerical.isUpperTriangular (qr2R A) ∧
      0 < qr2R A 0 0 ∧
      Matrix.det (qr2Q A) = 1 := by
  have hsum_pos : 0 < A 0 0 ^ 2 + A 1 0 ^ 2 :=
    lt_of_le_of_ne (add_nonneg (sq_nonneg _) (sq_nonneg _)) hcol.symm
  have hr_pos : 0 < qr2R00 A := Real.sqrt_pos.mpr hsum_pos
  have hr_ne : qr2R00 A ≠ 0 := hr_pos.ne'
  have hr_sq : (qr2R00 A) ^ 2 = A 0 0 ^ 2 + A 1 0 ^ 2 :=
    Real.sq_sqrt hsum_pos.le
  have hunit : (A 0 0 / qr2R00 A) ^ 2 + (A 1 0 / qr2R00 A) ^ 2 = 1 := by
    field_simp [hr_ne]
    exact hr_sq.symm
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · ext i j
    fin_cases i <;> fin_cases j <;>
      simp [qr2Q, qr2R, Matrix.mul_apply, Fin.sum_univ_two]
    · field_simp [hr_ne]
    · symm
      calc (A 0 0 / qr2R00 A) * ((A 0 0 / qr2R00 A) * A 0 1 + (A 1 0 / qr2R00 A) * A 1 1) +
            (-(A 1 0 / qr2R00 A * (-(A 1 0 / qr2R00 A * A 0 1) + (A 0 0 / qr2R00 A) * A 1 1)))
          = ((A 0 0 / qr2R00 A) ^ 2 + (A 1 0 / qr2R00 A) ^ 2) * A 0 1 := by ring
        _ = A 0 1 := by rw [hunit, one_mul]
    · field_simp [hr_ne]
    · symm
      calc (A 1 0 / qr2R00 A) * ((A 0 0 / qr2R00 A) * A 0 1 + (A 1 0 / qr2R00 A) * A 1 1) +
            (A 0 0 / qr2R00 A) * (-(A 1 0 / qr2R00 A * A 0 1) + (A 0 0 / qr2R00 A) * A 1 1)
          = ((A 0 0 / qr2R00 A) ^ 2 + (A 1 0 / qr2R00 A) ^ 2) * A 1 1 := by ring
        _ = A 1 1 := by rw [hunit, one_mul]
  · rw [InfoGeometry.Spectral.Numerical.isOrthogonal,
      InfoGeometry.Spectral.Numerical.identityMatrix_eq_one]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [qr2Q, Matrix.mul_apply, Fin.sum_univ_two] <;>
      linarith [hunit]
  · intro i j hij
    fin_cases i <;> fin_cases j <;> simp at hij
    simp [qr2R]
  · simpa [qr2R] using hr_pos
  · simp [qr2Q, Matrix.det_fin_two]
    linarith [hunit]

/-- Gram/Cholesky pullback `Aᵀ A = Rᵀ R` for the real `2 × 2` QR decomposition. -/
theorem qr2_gram_eq_cholesky (A : Matrix (Fin 2) (Fin 2) ℝ)
    (hcol : A 0 0 ^ 2 + A 1 0 ^ 2 ≠ 0) :
    Aᵀ * A = (qr2R A)ᵀ * qr2R A := by
  rcases qr2_factorization A hcol with ⟨hfac, hQ, _, _, _⟩
  rw [InfoGeometry.Spectral.Numerical.isOrthogonal,
    InfoGeometry.Spectral.Numerical.identityMatrix_eq_one] at hQ
  conv_lhs => rw [hfac]
  calc (qr2Q A * qr2R A)ᵀ * (qr2Q A * qr2R A)
      = ((qr2R A)ᵀ * (qr2Q A)ᵀ) * (qr2Q A * qr2R A) := by rw [Matrix.transpose_mul]
    _ = (qr2R A)ᵀ * (((qr2Q A)ᵀ * qr2Q A) * qr2R A) := by
          rw [Matrix.mul_assoc, ← Matrix.mul_assoc (qr2Q A)ᵀ]
    _ = (qr2R A)ᵀ * (1 * qr2R A) := by rw [hQ]
    _ = (qr2R A)ᵀ * qr2R A := by rw [one_mul]

section McCannSPDGeodesics

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- Horizontal linear lift `A(t) = ((1 - t) I + t S) A₀` of a McCann–Bures geodesic
    on `GL⁺(n, ℝ) → SPD_n` (`Π(A) = A Aᵀ`). -/
def mccannLift (A₀ S : Matrix n n ℝ) (t : ℝ) : Matrix n n ℝ :=
  ((1 - t) • (1 : Matrix n n ℝ) + t • S) * A₀

/-- Base McCann displacement geodesic on `SPD_n` via `MatrixSymmetricCone.congruenceAction`:
    `M(t) = ((1 - t) I + t S) M₀ ((1 - t) I + t S)ᵀ`. -/
def mccannCurve (M₀ S : Matrix n n ℝ) (t : ℝ) : Matrix n n ℝ :=
  InfoGeometry.Architecture.MatrixSymmetricCone.congruenceAction
    ((1 - t) • (1 : Matrix n n ℝ) + t • S) M₀

theorem mccannCurve_eq_lift_mul_transpose (A₀ S : Matrix n n ℝ) (t : ℝ) :
    mccannCurve (A₀ * A₀ᵀ) S t = mccannLift A₀ S t * (mccannLift A₀ S t)ᵀ := by
  dsimp only [mccannCurve, mccannLift,
    InfoGeometry.Architecture.MatrixSymmetricCone.congruenceAction]
  rw [Matrix.transpose_mul]
  simp only [Matrix.mul_assoc]

theorem mccannCurve_zero (M₀ S : Matrix n n ℝ) : mccannCurve M₀ S 0 = M₀ := by
  simp [mccannCurve, InfoGeometry.Architecture.MatrixSymmetricCone.congruenceAction]

theorem mccannCurve_one (M₀ S : Matrix n n ℝ) :
    mccannCurve M₀ S 1 = S * M₀ * Sᵀ := by
  simp [mccannCurve, InfoGeometry.Architecture.MatrixSymmetricCone.congruenceAction]

/-- Entrywise derivative of the upstairs McCann lift: `A'(t) = (S - 1) A₀`. -/
theorem hasDerivAt_mccannLift_entry (A₀ S : Matrix n n ℝ) (t : ℝ) (i j : n) :
    HasDerivAt (fun s => mccannLift A₀ S s i j) (((S - 1) * A₀) i j) t := by
  have heq : (fun s => mccannLift A₀ S s i j) =
      (fun s => (1 - s) * A₀ i j + s * (S * A₀) i j) := by
    ext s
    dsimp only [mccannLift]
    simp [Matrix.add_mul]
  rw [heq]
  have h1 : HasDerivAt (fun s => (1 - s) * A₀ i j) (-A₀ i j) t := by
    have hlin := ((hasDerivAt_const t (1 : ℝ)).fun_sub (hasDerivAt_id t)).mul_const (A₀ i j)
    simpa using hlin
  have h2 : HasDerivAt (fun s => s * (S * A₀) i j) ((S * A₀) i j) t := by
    simpa using (hasDerivAt_id t).mul_const ((S * A₀) i j)
  have hsum := h1.fun_add h2
  have hval : -A₀ i j + (S * A₀) i j = ((S - 1) * A₀) i j := by
    simp [Matrix.sub_mul]
    ring
  rw [hval] at hsum
  exact hsum

/-- Exact Lyapunov tangent equation at `t = 0` for the McCann base curve:
    `M'(0) = (S - 1) M₀ + M₀ (S - 1)` when `Sᵀ = S`. -/
theorem hasDerivAt_mccannCurve_zero_entry (M₀ S : Matrix n n ℝ) (hS : Sᵀ = S) (i j : n) :
    HasDerivAt (fun s => mccannCurve M₀ S s i j) (((S - 1) * M₀ + M₀ * (S - 1)) i j) 0 := by
  have heq : (fun s => mccannCurve M₀ S s i j) =
      (fun s => (1 - s) ^ 2 * M₀ i j + (1 - s) * s * ((S * M₀ + M₀ * S) i j) +
        s ^ 2 * (S * M₀ * S) i j) := by
    ext s
    dsimp only [mccannCurve,
      InfoGeometry.Architecture.MatrixSymmetricCone.congruenceAction]
    rw [Matrix.transpose_add, Matrix.transpose_smul, Matrix.transpose_smul,
      Matrix.transpose_one, hS]
    simp only [Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul,
      Matrix.one_mul, Matrix.mul_one, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
    ring
  rw [heq]
  have hsub : HasDerivAt (fun s : ℝ => (1 : ℝ) - s) (-1 : ℝ) (0 : ℝ) := by
    simpa using (hasDerivAt_const (0 : ℝ) (1 : ℝ)).fun_sub (hasDerivAt_id (0 : ℝ))
  have h1 : HasDerivAt (fun s : ℝ => (1 - s) ^ 2 * M₀ i j) (-2 * M₀ i j) (0 : ℝ) := by
    have hp := (hsub.fun_mul hsub).mul_const (M₀ i j)
    have hder : ((-1 : ℝ) + -1) * M₀ i j = -(2 * M₀ i j) := by ring
    simpa [sq, hder] using hp
  have h2 : HasDerivAt (fun s : ℝ => (1 - s) * s * ((S * M₀ + M₀ * S) i j))
      ((S * M₀ + M₀ * S) i j) (0 : ℝ) := by
    have hp := (hsub.fun_mul (hasDerivAt_id (0 : ℝ))).mul_const ((S * M₀ + M₀ * S) i j)
    simpa using hp
  have h3 : HasDerivAt (fun s : ℝ => s ^ 2 * (S * M₀ * S) i j) 0 (0 : ℝ) := by
    have hp :=
      ((hasDerivAt_id (0 : ℝ)).fun_mul (hasDerivAt_id (0 : ℝ))).mul_const ((S * M₀ * S) i j)
    simpa [sq] using hp
  have htot := (h1.fun_add h2).fun_add h3
  have hval : -2 * M₀ i j + (S * M₀ + M₀ * S) i j + 0 =
      ((S - 1) * M₀ + M₀ * (S - 1)) i j := by
    simp [Matrix.sub_mul, Matrix.mul_sub]
    ring
  rw [hval] at htot
  exact htot

/-- Horizontal lift velocity `((S - 1) A₀)` is Frobenius-orthogonal to every vertical
    generator `A₀ Ω` (`Ωᵀ = -Ω`) when `Sᵀ = S`. -/
theorem mccannLift_velocity_horizontal
    {S Ω : Matrix n n ℝ} (hS : Sᵀ = S) (hΩ : Ωᵀ = -Ω) (A₀ : Matrix n n ℝ) :
    frobeniusInner ((S - 1) * A₀) (A₀ * Ω) = 0 := by
  have hS1 : (S - 1)ᵀ = S - 1 := by rw [Matrix.transpose_sub, hS, Matrix.transpose_one]
  exact frobeniusInner_horiz_vert_eq_zero hS1 hΩ A₀

/-- Squared Bures–Wasserstein Frobenius speed of the McCann lift equals the displacement cost
    `tr(M₀ + S M₀ S - 2 • (S M₀))` (`M₀ = A₀ A₀ᵀ`). -/
theorem mccannLift_bures_speed_eq_displacement
    {S : Matrix n n ℝ} (hS : Sᵀ = S) (A₀ : Matrix n n ℝ) :
    frobeniusInner ((S - 1) * A₀) ((S - 1) * A₀) =
      Matrix.trace (A₀ * A₀ᵀ + S * (A₀ * A₀ᵀ) * S - (2 : ℝ) • (S * (A₀ * A₀ᵀ))) := by
  have hS1 : (S - 1)ᵀ = S - 1 := by rw [Matrix.transpose_sub, hS, Matrix.transpose_one]
  rw [frobeniusInner_horiz_eq_bures_metric hS1 (S - 1) A₀]
  have hexp : (S - 1) * (S - 1) = (1 : Matrix n n ℝ) + S * S - (2 : ℝ) • S := by
    simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one, two_smul]
    abel
  rw [hexp, Matrix.sub_mul, Matrix.add_mul, Matrix.one_mul, Matrix.smul_mul]
  rw [Matrix.trace_sub, Matrix.trace_add, Matrix.trace_sub, Matrix.trace_add]
  have htr_comm : Matrix.trace (S * S * (A₀ * A₀ᵀ)) = Matrix.trace (S * (A₀ * A₀ᵀ) * S) := by
    rw [Matrix.mul_assoc S S (A₀ * A₀ᵀ), Matrix.trace_mul_comm S (S * (A₀ * A₀ᵀ)),
      ← Matrix.mul_assoc]
  rw [htr_comm]

/-- Half-Lyapunov form of the Bures–Wasserstein McCann lift speed:
    `‖(S - 1) A₀‖_F² = (1/2) tr((S - 1) ((S - 1) M₀ + M₀ (S - 1)))` (`M₀ = A₀ A₀ᵀ`). -/
theorem mccannLift_bures_speed_eq_half_lyapunov_trace
    {S : Matrix n n ℝ} (hS : Sᵀ = S) (A₀ : Matrix n n ℝ) :
    frobeniusInner ((S - 1) * A₀) ((S - 1) * A₀) =
      (1 / 2 : ℝ) * Matrix.trace
        ((S - 1) * ((S - 1) * (A₀ * A₀ᵀ) + (A₀ * A₀ᵀ) * (S - 1))) := by
  have hS1 : (S - 1)ᵀ = S - 1 := by rw [Matrix.transpose_sub, hS, Matrix.transpose_one]
  rw [frobeniusInner_horiz_eq_bures_metric hS1 (S - 1) A₀]
  rw [Matrix.mul_add, Matrix.trace_add]
  have hswap : Matrix.trace ((S - 1) * (A₀ * A₀ᵀ * (S - 1))) =
      Matrix.trace ((S - 1) * (S - 1) * (A₀ * A₀ᵀ)) := by
    rw [← Matrix.mul_assoc (S - 1) (A₀ * A₀ᵀ) (S - 1),
      Matrix.trace_mul_comm ((S - 1) * (A₀ * A₀ᵀ)) (S - 1),
      Matrix.mul_assoc (S - 1) (S - 1) (A₀ * A₀ᵀ)]
  rw [← Matrix.mul_assoc (S - 1) (S - 1) (A₀ * A₀ᵀ), hswap]
  ring

end McCannSPDGeodesics

end

end RealQRAndMcCannGeodesics

-- ============================================================================
-- SECTION 4: Discrete Markov De Bruijn KL-Entropy Dissipation (KMM Ch. 6.5)
-- ============================================================================

section DiscreteDeBruijnMarkovDissipation

noncomputable section

open scoped BigOperators

/-- Discrete Kullback–Leibler relative entropy `D_KL(ρ ‖ π) = ∑_i ρ_i log(ρ_i / π_i)`. -/
def discreteKLEntropy {ι : Type*} [Fintype ι] (ρ π : ι → ℝ) : ℝ :=
  ∑ i, ρ i * Real.log (ρ i / π i)

/-- Discrete reversible Fisher / Dirichlet entropy-dissipation functional for generator `Q`:
    `D_F(ρ ‖ π) = (1/2) ∑_{i, j} π_i Q_{ij} (ρ_i/π_i - ρ_j/π_j) (log(ρ_i/π_i) - log(ρ_j/π_j))`. -/
def discreteFisherDissipation {ι : Type*} [Fintype ι]
    (Q : ι → ι → ℝ) (π ρ : ι → ℝ) : ℝ :=
  (1 / 2 : ℝ) * ∑ i, ∑ j,
    π i * Q i j * (ρ i / π i - ρ j / π j) *
      (Real.log (ρ i / π i) - Real.log (ρ j / π j))

/-- Conservation of total mass `∑_j ρ_j(s)` under row-sum-zero Kolmogorov dynamics `∑_j Q_{ij} = 0`. -/
theorem kolmogorov_mass_deriv_eq_zero {ι : Type*} [Fintype ι]
    (Q : ι → ι → ℝ) (ρ : ι → ℝ → ℝ) (t : ℝ)
    (hrow : ∀ i, ∑ j, Q i j = 0)
    (hode : ∀ j, HasDerivAt (ρ j) (∑ i, ρ i t * Q i j) t) :
    HasDerivAt (fun s => ∑ j, ρ j s) 0 t := by
  have hsum := HasDerivAt.fun_sum (u := Finset.univ) fun j _ => hode j
  have hz : (∑ j, ∑ i, ρ i t * Q i j) = 0 := by
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun i _ => ?_
    rw [← Finset.mul_sum, hrow i, mul_zero]
  rw [hz] at hsum
  exact hsum

/-- **Discrete De Bruijn Identity (KMM Ch. 6.5 finite Markov analogue)**:
    Along a forward Kolmogorov evolution `ρ̇_j = ∑_i ρ_i Q_{ij}` reversible wrt positive `π`
    (`π_i Q_{ij} = π_j Q_{ji}` and `∑_j Q_{ij} = 0`), relative entropy satisfies
    `d/dt D_KL(ρ(t) ‖ π) = -D_F(ρ(t) ‖ π)`. -/
theorem discrete_de_bruijn_kl_deriv {ι : Type*} [Fintype ι]
    (Q : ι → ι → ℝ) (π : ι → ℝ) (ρ : ι → ℝ → ℝ) (t : ℝ)
    (hπ_pos : ∀ i, 0 < π i)
    (hρ_pos : ∀ i, 0 < ρ i t)
    (hrow : ∀ i, ∑ j, Q i j = 0)
    (hdb : ∀ i j, π i * Q i j = π j * Q j i)
    (hode : ∀ j, HasDerivAt (ρ j) (∑ i, ρ i t * Q i j) t) :
    HasDerivAt (fun s => discreteKLEntropy (fun i => ρ i s) π)
      (-discreteFisherDissipation Q π (fun i => ρ i t)) t := by
  have hterm : ∀ i : ι,
      HasDerivAt (fun s => ρ i s * Real.log (ρ i s / π i))
        ((∑ j, ρ j t * Q j i) * Real.log (ρ i t / π i) + ∑ j, ρ j t * Q j i) t := by
    intro i
    have hratio_pos : 0 < ρ i t / π i := div_pos (hρ_pos i) (hπ_pos i)
    have hdiv : HasDerivAt (fun s => ρ i s / π i) ((∑ j, ρ j t * Q j i) / π i) t :=
      (hode i).div_const (π i)
    have hlog : HasDerivAt (fun s => Real.log (ρ i s / π i))
        ((∑ j, ρ j t * Q j i) / ρ i t) t := by
      have hc := (Real.hasDerivAt_log hratio_pos.ne').comp t hdiv
      have heq : (ρ i t / π i)⁻¹ * ((∑ j, ρ j t * Q j i) / π i) =
          (∑ j, ρ j t * Q j i) / ρ i t := by
        field_simp [(hπ_pos i).ne', (hρ_pos i).ne']
      simpa only [Function.comp_def, heq] using hc
    have hm := (hode i).fun_mul hlog
    have hmul_eq : (∑ j, ρ j t * Q j i) * Real.log (ρ i t / π i) +
        ρ i t * ((∑ j, ρ j t * Q j i) / ρ i t) =
        (∑ j, ρ j t * Q j i) * Real.log (ρ i t / π i) + ∑ j, ρ j t * Q j i := by
      rw [mul_div_cancel₀ _ (hρ_pos i).ne']
    rw [hmul_eq] at hm
    exact hm
  have hsum := HasDerivAt.fun_sum (u := Finset.univ) fun i _ => hterm i
  have hz_mass : ∑ i, ∑ j, ρ j t * Q j i = 0 := by
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun j _ => ?_
    rw [← Finset.mul_sum, hrow j, mul_zero]
  have hid : ∑ i, ((∑ j, ρ j t * Q j i) * Real.log (ρ i t / π i) + ∑ j, ρ j t * Q j i) =
      -discreteFisherDissipation Q π (fun i => ρ i t) := by
    rw [Finset.sum_add_distrib, hz_mass, add_zero]
    let r : ι → ℝ := fun i => ρ i t / π i
    let L : ι → ℝ := fun i => Real.log (r i)
    have hterm_rewrite : ∀ i j,
        ρ j t * Q j i * L i = (π i * Q i j) * (r j * L i) := by
      intro i j
      have hne : π j ≠ 0 := (hπ_pos j).ne'
      dsimp only [r]
      calc ρ j t * Q j i * L i
          = (π j * Q j i) * ((ρ j t / π j) * L i) := by field_simp [hne]
        _ = (π i * Q i j) * ((ρ j t / π j) * L i) := by rw [hdb j i]
    have hS_eq : ∑ i, (∑ j, ρ j t * Q j i) * L i =
        ∑ i, ∑ j, (π i * Q i j) * (r j * L i) := by
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun j _ => hterm_rewrite i j
    have hS_swap : ∑ i, ∑ j, (π i * Q i j) * (r j * L i) =
        ∑ i, ∑ j, (π i * Q i j) * (r i * L j) := by
      calc ∑ i, ∑ j, (π i * Q i j) * (r j * L i)
          = ∑ j, ∑ i, (π i * Q i j) * (r j * L i) := Finset.sum_comm
        _ = ∑ j, ∑ i, (π j * Q j i) * (r j * L i) :=
            Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => by rw [hdb i j]
    have hdiag1 : ∑ i, ∑ j, (π i * Q i j) * (r i * L i) = 0 := by
      refine Finset.sum_eq_zero fun i _ => ?_
      have heq : ∑ j, (π i * Q i j) * (r i * L i) =
          (π i * (r i * L i)) * ∑ j, Q i j := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => by ring
      rw [heq, hrow i, mul_zero]
    have hdiag2 : ∑ i, ∑ j, (π i * Q i j) * (r j * L j) = 0 := by
      calc ∑ i, ∑ j, (π i * Q i j) * (r j * L j)
          = ∑ i, ∑ j, (π j * Q j i) * (r j * L j) :=
              Finset.sum_congr rfl fun i _ =>
                Finset.sum_congr rfl fun j _ => by rw [hdb i j]
        _ = ∑ j, ∑ i, (π j * Q j i) * (r j * L j) := Finset.sum_comm
        _ = 0 := by
              refine Finset.sum_eq_zero fun j _ => ?_
              have heq : ∑ i, (π j * Q j i) * (r j * L j) =
                  (π j * (r j * L j)) * ∑ i, Q j i := by
                rw [Finset.mul_sum]
                refine Finset.sum_congr rfl fun i _ => by ring
              rw [heq, hrow j, mul_zero]
    have hcomb :
        (∑ i, ∑ j, (π i * Q i j) * (r j * L i) +
          ∑ i, ∑ j, (π i * Q i j) * (r i * L j)) -
          (∑ i, ∑ j, (π i * Q i j) * (r i * L i) +
            ∑ i, ∑ j, (π i * Q i j) * (r j * L j)) =
        -(2 * discreteFisherDissipation Q π (fun i => ρ i t)) := by
      dsimp only [discreteFisherDissipation, r, L]
      have h2 : 2 * ((1 / 2 : ℝ) * ∑ i, ∑ j,
          π i * Q i j * (ρ i t / π i - ρ j t / π j) *
            (Real.log (ρ i t / π i) - Real.log (ρ j t / π j))) =
          ∑ i, ∑ j, π i * Q i j * (ρ i t / π i - ρ j t / π j) *
            (Real.log (ρ i t / π i) - Real.log (ρ j t / π j)) := by ring
      rw [h2, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib,
        ← Finset.sum_sub_distrib, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib,
        ← Finset.sum_sub_distrib, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun j _ => by ring
    rw [hS_eq]
    have hL : ∑ i, (∑ j, ρ j t * Q j i) * Real.log (ρ i t / π i) =
        ∑ i, ∑ j, (π i * Q i j) * (r j * L i) := hS_eq
    linarith [hS_swap, hdiag1, hdiag2, hcomb]
  rw [hid] at hsum
  exact hsum

private theorem mul_log_sub_nonneg {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    0 ≤ (a - b) * (Real.log a - Real.log b) := by
  rcases lt_trichotomy a b with hlt | rfl | hgt
  · have hlog := Real.strictMonoOn_log (Set.mem_Ioi.mpr ha) (Set.mem_Ioi.mpr hb) hlt
    exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr hlt.le) (sub_nonpos.mpr hlog.le)
  · simp
  · have hlog := Real.strictMonoOn_log (Set.mem_Ioi.mpr hb) (Set.mem_Ioi.mpr ha) hgt
    exact mul_nonneg (sub_nonneg.mpr hgt.le) (sub_nonneg.mpr hlog.le)

private theorem mul_log_sub_eq_zero_iff {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    (a - b) * (Real.log a - Real.log b) = 0 ↔ a = b := by
  constructor
  · intro h
    rcases mul_eq_zero.mp h with hab | hlog
    · exact sub_eq_zero.mp hab
    · exact Real.log_injOn_pos ha hb (sub_eq_zero.mp hlog)
  · rintro rfl; simp

/-- Nonnegativity of discrete Fisher dissipation (`0 ≤ D_F(ρ ‖ π)`) for arbitrary Markov
    generators (`Q_{ij} ≥ 0` off-diagonal; `Q_{ii}` unconstrained). -/
theorem discrete_fisher_dissipation_nonneg {ι : Type*} [Fintype ι]
    (Q : ι → ι → ℝ) (π ρ : ι → ℝ)
    (hπ_pos : ∀ i, 0 < π i)
    (hρ_pos : ∀ i, 0 < ρ i)
    (hQ_off : ∀ i j, i ≠ j → 0 ≤ Q i j) :
    0 ≤ discreteFisherDissipation Q π ρ := by
  dsimp only [discreteFisherDissipation]
  refine mul_nonneg (by norm_num) (Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => ?_)
  by_cases hij : i = j
  · subst hij; simp
  · have hratio_i : 0 < ρ i / π i := div_pos (hρ_pos i) (hπ_pos i)
    have hratio_j : 0 < ρ j / π j := div_pos (hρ_pos j) (hπ_pos j)
    have h1 : 0 ≤ π i * Q i j := mul_nonneg (hπ_pos i).le (hQ_off i j hij)
    have h2 : 0 ≤ (ρ i / π i - ρ j / π j) * (Real.log (ρ i / π i) - Real.log (ρ j / π j)) :=
      mul_log_sub_nonneg hratio_i hratio_j
    simpa only [mul_assoc] using mul_nonneg h1 h2

/-- Equilibrium / detailed-balance constancy characterization: `D_F(ρ ‖ π) = 0` iff the
    density ratio `ρ_i / π_i` is constant across every positive transition rate `Q_{ij} > 0`. -/
theorem discrete_fisher_dissipation_eq_zero_iff {ι : Type*} [Fintype ι]
    (Q : ι → ι → ℝ) (π ρ : ι → ℝ)
    (hπ_pos : ∀ i, 0 < π i)
    (hρ_pos : ∀ i, 0 < ρ i)
    (hQ_off : ∀ i j, i ≠ j → 0 ≤ Q i j) :
    discreteFisherDissipation Q π ρ = 0 ↔
      ∀ i j, 0 < Q i j → ρ i / π i = ρ j / π j := by
  have hterm_nonneg : ∀ i j : ι,
      0 ≤ π i * Q i j * (ρ i / π i - ρ j / π j) *
        (Real.log (ρ i / π i) - Real.log (ρ j / π j)) := by
    intro i j
    by_cases hij : i = j
    · subst hij; simp
    · simpa only [mul_assoc] using
        mul_nonneg (mul_nonneg (hπ_pos i).le (hQ_off i j hij))
          (mul_log_sub_nonneg (div_pos (hρ_pos i) (hπ_pos i)) (div_pos (hρ_pos j) (hπ_pos j)))
  constructor
  · intro hz i j hQpos
    by_cases hij : i = j
    · subst hij; rfl
    · dsimp only [discreteFisherDissipation] at hz
      have hsum0 : ∑ a : ι, ∑ b : ι,
          π a * Q a b * (ρ a / π a - ρ b / π b) *
            (Real.log (ρ a / π a) - Real.log (ρ b / π b)) = 0 := by linarith
      have hi0 := (Finset.sum_eq_zero_iff_of_nonneg
        fun a _ => Finset.sum_nonneg fun b _ => hterm_nonneg a b).mp hsum0 i (Finset.mem_univ i)
      have hj0 := (Finset.sum_eq_zero_iff_of_nonneg
        fun b _ => hterm_nonneg i b).mp hi0 j (Finset.mem_univ j)
      have hpiQ : π i * Q i j ≠ 0 := (mul_pos (hπ_pos i) hQpos).ne'
      have hj0' : (π i * Q i j) *
          ((ρ i / π i - ρ j / π j) * (Real.log (ρ i / π i) - Real.log (ρ j / π j))) = 0 := by
        linarith
      have hdiff0 := (mul_eq_zero.mp hj0').resolve_left hpiQ
      exact (mul_log_sub_eq_zero_iff (div_pos (hρ_pos i) (hπ_pos i))
        (div_pos (hρ_pos j) (hπ_pos j))).mp hdiff0
  · intro hconst
    dsimp only [discreteFisherDissipation]
    have hsum0 : ∑ i : ι, ∑ j : ι,
        π i * Q i j * (ρ i / π i - ρ j / π j) *
          (Real.log (ρ i / π i) - Real.log (ρ j / π j)) = 0 := by
      refine Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun j _ => ?_
      by_cases hij : i = j
      · subst hij; simp
      · rcases eq_or_lt_of_le (hQ_off i j hij) with hq0 | hqpos
        · rw [← hq0, mul_zero, zero_mul, zero_mul]
        · simp [hconst i j hqpos]
    rw [hsum0, mul_zero]

end

end DiscreteDeBruijnMarkovDissipation

end InfoGeometry.Canonical.KhesinMisiolekModinGeodesics

