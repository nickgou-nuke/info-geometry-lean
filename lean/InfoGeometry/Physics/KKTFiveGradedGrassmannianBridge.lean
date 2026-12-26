/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic

/-!
# 5-Graded KKT Super-Grassmannian, Wigner Little Group & McWeeny–Cayley Bridge

Formalizes the CAS-verified 5-graded Kantor–Koecher–Tits (KKT) and Wigner little-group
invariants:
1. `adP_annihilates_little_group`: `ad_P(g_0) = 0` for the centralizer `g_0 = {X | P X = X P}`.
2. `adP_sq_eq_peirce_tangent` & `adP_cube_eq_adP`: for `P^2 = P`,
   `ad_P^2(X) = P X (1 - P) + (1 - P) X P` and `ad_P^3(X) = ad_P(X)`.
3. `adP_sq_id_on_tangent`: `ad_P^2` acts as the identity on off-diagonal Peirce tangents.
4. `mcweeny_equivariant_conj`, `mcweeny_preserves_commutant`, `mcweeny_preserves_g_hermitian`:
   polynomial equivariance and orthosymplectic/bilinear symmetry preservation under
   McWeeny purification `3P^2 - 2P^3`.
5. `cayley_preserves_bilinear_metric`: for any bilinear metric `G` and `G`-skew generator `Ω`
   (`Ωᵀ G + G Ω = 0`), the Cayley transform `U = (1 - α Ω)⁻¹ (1 + α Ω)` satisfies `Uᵀ G U = G`.
-/

set_option autoImplicit false

namespace InfoGeometry.Physics.KKTFiveGradedGrassmannianBridge

open Matrix BigOperators

noncomputable section

section KKTAdjointProjection

variable {R : Type*} [Ring R]

/-- Adjoint action `ad_P(X) = [P, X] = P * X - X * P`. -/
def adP (P X : R) : R := P * X - X * P

/-- **Theorem 1 (Wigner Little-Group Annihilation `ad_P(g_0) = 0`):**
Any generator `X` in the centralizer `g_0 = {X | P * X = X * P}` is annihilated by `ad_P`. -/
theorem adP_annihilates_little_group (P X : R) (hcomm : P * X = X * P) :
    adP P X = 0 := by
  unfold adP
  rw [hcomm, sub_self]

/-- **Theorem 2 (Peirce Tangent Projection `ad_P^2(X) = P X (1 - P) + (1 - P) X P`):**
For any idempotent `P` (`P * P = P`), `ad_P^2` projects onto the off-diagonal
para-Kähler tangent space `m = g_- ⊕ g_+`. -/
theorem adP_sq_eq_peirce_tangent (P X : R) (hP2 : P * P = P) :
    adP P (adP P X) = P * X * (1 - P) + (1 - P) * X * P := by
  unfold adP
  have h1 : P * (P * X - X * P) - (P * X - X * P) * P =
      P * P * X - 2 * (P * X * P) + X * (P * P) := by
    noncomm_ring
  rw [h1, hP2]
  noncomm_ring

/-- **Theorem 3 (Cubic Minimal Polynomial `ad_P^3 = ad_P`):** -/
theorem adP_cube_eq_adP (P X : R) (hP2 : P * P = P) :
    adP P (adP P (adP P X)) = adP P X := by
  have hP3 : P * P * P = P := by rw [hP2, hP2]
  have h1 : adP P (adP P (adP P X)) =
      (P * P * P) * X - 3 * ((P * P) * X * P) + 3 * (P * (X * (P * P))) -
      X * (P * P * P) := by
    unfold adP
    noncomm_ring
  rw [h1, hP3, hP2]
  unfold adP
  noncomm_ring

/-- **Theorem 4 (`ad_P^2|_m = id_m` on Off-Diagonal Peirce Tangents):** -/
theorem adP_sq_id_on_tangent (P X : R) (hP2 : P * P = P)
    (hdiagP : P * X * P = 0) (hdiagQ : (1 - P) * X * (1 - P) = 0) :
    adP P (adP P X) = X := by
  rw [adP_sq_eq_peirce_tangent P X hP2]
  have hsplit : X = P * X * P + (1 - P) * X * (1 - P) +
      (P * X * (1 - P) + (1 - P) * X * P) := by
    noncomm_ring
  conv_rhs => rw [hsplit]
  rw [hdiagP, hdiagQ, add_zero, zero_add]

end KKTAdjointProjection

section McWeenyEquivariance

variable {R : Type*} [Ring R]

/-- Division-free McWeeny cubic polynomial retraction `M(P) = 3P² - 2P³`. -/
def kktMcWeenyPurify (P : R) : R :=
  3 * P ^ 2 - 2 * P ^ 3

/-- **Theorem 5 (McWeeny Conjugation Equivariance `M(U P U⁻¹) = U M(P) U⁻¹`):** -/
theorem mcweeny_equivariant_conj (U Uinv P : R)
    (hU' : Uinv * U = 1) :
    kktMcWeenyPurify (U * P * Uinv) = U * kktMcWeenyPurify P * Uinv := by
  unfold kktMcWeenyPurify
  have hsq : (U * P * Uinv) ^ 2 = U * P ^ 2 * Uinv := by
    calc
      (U * P * Uinv) ^ 2 = (U * P * Uinv) * (U * P * Uinv) := sq _
      _ = U * P * (Uinv * U) * P * Uinv := by simp only [mul_assoc]
      _ = U * P ^ 2 * Uinv := by rw [hU', mul_one, sq]; simp only [mul_assoc]
  have hcube : (U * P * Uinv) ^ 3 = U * P ^ 3 * Uinv := by
    calc
      (U * P * Uinv) ^ 3 = (U * P * Uinv) ^ 2 * (U * P * Uinv) := pow_succ _ 2
      _ = (U * P ^ 2 * Uinv) * (U * P * Uinv) := by rw [hsq]
      _ = U * P ^ 2 * (Uinv * U) * P * Uinv := by simp only [mul_assoc]
      _ = U * P ^ 3 * Uinv := by
        rw [hU', mul_one, show P ^ 3 = P ^ 2 * P from pow_succ P 2]
        simp only [mul_assoc]
  rw [hsq, hcube]
  noncomm_ring

/-- **Theorem 6 (Little-Group Symmetry Preservation `A P = P A → A M(P) = M(P) A`):** -/
theorem mcweeny_preserves_commutant (A P : R) (hcomm : A * P = P * A) :
    A * kktMcWeenyPurify P = kktMcWeenyPurify P * A := by
  unfold kktMcWeenyPurify
  have h2 : A * P ^ 2 = P ^ 2 * A := by
    rw [sq, ← mul_assoc, hcomm, mul_assoc, hcomm, ← mul_assoc]
  have h3 : A * P ^ 3 = P ^ 3 * A := by
    rw [show P ^ 3 = P ^ 2 * P from pow_succ P 2, ← mul_assoc, h2, mul_assoc, hcomm, ← mul_assoc]
  calc
    A * (3 * P ^ 2 - 2 * P ^ 3) = 3 * (A * P ^ 2) - 2 * (A * P ^ 3) := by noncomm_ring
    _ = 3 * (P ^ 2 * A) - 2 * (P ^ 3 * A) := by rw [h2, h3]
    _ = (3 * P ^ 2 - 2 * P ^ 3) * A := by noncomm_ring

end McWeenyEquivariance

section BilinearMetricPreservation

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- **Theorem 7 (McWeeny Preserves `G`-Hermitian Symmetry `G P = Pᵀ G`):** -/
theorem mcweeny_preserves_g_hermitian (G P : Matrix n n ℝ) (hGP : G * P = Pᵀ * G) :
    G * kktMcWeenyPurify P = (kktMcWeenyPurify P)ᵀ * G := by
  unfold kktMcWeenyPurify
  have h2 : G * P ^ 2 = (P ^ 2)ᵀ * G := by
    rw [sq, ← mul_assoc, hGP, mul_assoc, hGP, ← mul_assoc, ← Matrix.transpose_mul, ← sq]
  have h3 : G * P ^ 3 = (P ^ 3)ᵀ * G := by
    calc
      G * P ^ 3 = G * (P ^ 2 * P) := by rw [pow_succ P 2]
      _ = (G * P ^ 2) * P := by rw [← mul_assoc]
      _ = (P ^ 2)ᵀ * (G * P) := by rw [h2, mul_assoc]
      _ = (P * P ^ 2)ᵀ * G := by rw [hGP, ← mul_assoc, Matrix.transpose_mul]
      _ = (P ^ 3)ᵀ * G := by rw [← pow_succ' P 2]
  have htr : (3 * P ^ 2 - 2 * P ^ 3)ᵀ = 3 * (P ^ 2)ᵀ - 2 * (P ^ 3)ᵀ := by
    rw [show (3 : Matrix n n ℝ) = ((3 : ℕ) : Matrix n n ℝ) from rfl,
      show (2 : Matrix n n ℝ) = ((2 : ℕ) : Matrix n n ℝ) from rfl,
      ← nsmul_eq_mul 3 (P ^ 2), ← nsmul_eq_mul 2 (P ^ 3), Matrix.transpose_sub,
      Matrix.transpose_smul, Matrix.transpose_smul, nsmul_eq_mul 3 (P ^ 2)ᵀ,
      nsmul_eq_mul 2 (P ^ 3)ᵀ]
  rw [htr]
  calc
    G * (3 * P ^ 2 - 2 * P ^ 3) = 3 * (G * P ^ 2) - 2 * (G * P ^ 3) := by noncomm_ring
    _ = 3 * ((P ^ 2)ᵀ * G) - 2 * ((P ^ 3)ᵀ * G) := by rw [h2, h3]
    _ = (3 * (P ^ 2)ᵀ - 2 * (P ^ 3)ᵀ) * G := by noncomm_ring

/-- **Theorem 8 (Cayley Transform Preserves Bilinear / Symplectic Metric `G`):**
If `Ωᵀ * G + G * Ω = 0` (`G`-skew generator) and `U = (1 - α • Ω)⁻¹ (1 + α • Ω)`
(expressed division-free via `U * (1 - α • Ω) = 1 + α • Ω` and `M_inv`), then `Uᵀ * G * U = G`. -/
theorem cayley_preserves_bilinear_metric
    (G Ω U M_inv : Matrix n n ℝ) (α : ℝ)
    (hskew : Ωᵀ * G + G * Ω = 0)
    (hinvR : (1 - α • Ω) * M_inv = 1)
    (hU : U * (1 - α • Ω) = 1 + α • Ω) :
    Uᵀ * G * U = G := by
  have hM_eq : (1 - α • Ω)ᵀ * G * (1 - α • Ω) = (1 + α • Ω)ᵀ * G * (1 + α • Ω) := by
    have h1 : (1 - α • Ω)ᵀ * G * (1 - α • Ω) =
        G - α • (Ωᵀ * G + G * Ω) + (α * α) • (Ωᵀ * G * Ω) := by
      rw [Matrix.transpose_sub, Matrix.transpose_one, Matrix.transpose_smul]
      simp only [sub_mul, mul_sub, one_mul, mul_one, Matrix.smul_mul, Matrix.mul_smul,
        smul_add, smul_smul]
      abel
    have h2 : (1 + α • Ω)ᵀ * G * (1 + α • Ω) =
        G + α • (Ωᵀ * G + G * Ω) + (α * α) • (Ωᵀ * G * Ω) := by
      rw [Matrix.transpose_add, Matrix.transpose_one, Matrix.transpose_smul]
      simp only [add_mul, mul_add, one_mul, mul_one, Matrix.smul_mul, Matrix.mul_smul,
        smul_add, smul_smul]
      abel
    rw [h1, h2, hskew, smul_zero, sub_zero, add_zero]
  have hconj : (1 - α • Ω)ᵀ * (Uᵀ * G * U) * (1 - α • Ω) = (1 - α • Ω)ᵀ * G * (1 - α • Ω) := by
    calc
      (1 - α • Ω)ᵀ * (Uᵀ * G * U) * (1 - α • Ω) =
          (U * (1 - α • Ω))ᵀ * G * (U * (1 - α • Ω)) := by
            rw [Matrix.transpose_mul]; simp only [mul_assoc]
      _ = (1 + α • Ω)ᵀ * G * (1 + α • Ω) := by rw [hU]
      _ = (1 - α • Ω)ᵀ * G * (1 - α • Ω) := hM_eq.symm
  have hinvT : M_invᵀ * (1 - α • Ω)ᵀ = 1 := by
    rw [← Matrix.transpose_mul, hinvR, Matrix.transpose_one]
  calc
    Uᵀ * G * U = (M_invᵀ * (1 - α • Ω)ᵀ) * (Uᵀ * G * U) * ((1 - α • Ω) * M_inv) := by
      rw [hinvT, hinvR, Matrix.one_mul, Matrix.mul_one]
    _ = M_invᵀ * ((1 - α • Ω)ᵀ * (Uᵀ * G * U) * (1 - α • Ω)) * M_inv := by
      simp only [Matrix.mul_assoc]
    _ = M_invᵀ * ((1 - α • Ω)ᵀ * G * (1 - α • Ω)) * M_inv := by rw [hconj]
    _ = (M_invᵀ * (1 - α • Ω)ᵀ) * G * ((1 - α • Ω) * M_inv) := by
      simp only [Matrix.mul_assoc]
    _ = G := by rw [hinvT, hinvR, Matrix.one_mul, Matrix.mul_one]

end BilinearMetricPreservation

section McWeenyKleinFactorization

variable {R : Type*} [Ring R]

/-- **Theorem 9 (Linear Operator Factorizations of `M(P)`, `1 - M(P)`, and `M(P) - P`):**
1. `M(P) = P^2 * (3 - 2 * P)` (double root at `0`, basin edge at `3/2`),
2. `1 - M(P) = (1 - P)^2 * (1 + 2 * P)` (double root at `1`, basin edge at `-1/2`),
3. `M(P) - P = P * (1 - P) * (2 * P - 1)` (fixed points at `0`, `1`, and the Fermi horizon `1/2`). -/
theorem mcweeny_linear_factorizations (P : R) :
    kktMcWeenyPurify P = P ^ 2 * (3 - 2 * P) ∧
    1 - kktMcWeenyPurify P = (1 - P) ^ 2 * (1 + 2 * P) ∧
    kktMcWeenyPurify P - P = P * (1 - P) * (2 * P - 1) := by
  unfold kktMcWeenyPurify
  refine ⟨?_, ?_, ?_⟩ <;> noncomm_ring

/-- **Theorem 10 (Particle–Hole `ℤ₂` Involution Equivariance `M(1 - P) = 1 - M(P)`):** -/
theorem mcweeny_particle_hole_equivariant (P : R) :
    kktMcWeenyPurify (1 - P) = 1 - kktMcWeenyPurify P := by
  unfold kktMcWeenyPurify
  noncomm_ring

/-- **Theorem 11 (Ising / Spin Variable `S = 2P - 1` Odd Cubic Form):**
Under `S = 2P - 1`, `2 * (2 * M(P) - 1) = 3 * S - S^3` and
`(3 * S - S^3)^2 - 4 = (S^2 - 1)^2 * (S^2 - 4)`. -/
theorem mcweeny_ising_odd_cubic (P : R) :
    let S := 2 * P - 1
    2 * (2 * kktMcWeenyPurify P - 1) = 3 * S - S ^ 3 ∧
    (3 * S - S ^ 3) ^ 2 - 4 = (S ^ 2 - 1) ^ 2 * (S ^ 2 - 4) := by
  intro S
  refine ⟨?_, ?_⟩
  · dsimp [S, kktMcWeenyPurify]
    noncomm_ring
  · noncomm_ring; norm_num

end McWeenyKleinFactorization

end

end InfoGeometry.Physics.KKTFiveGradedGrassmannianBridge
