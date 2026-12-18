/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import Mathlib.Algebra.Ring.Basic
import Mathlib.Algebra.Star.Basic
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NoncommRing

namespace InfoGeometry.Nuclear.SuperGrassmannianKreinCayleyBridge

/-!
# Doubled-Real Krein Super-Grassmannian Cayley Retraction & Block LDU Schur Bridge

Exact noncommutative star-ring and `2 × 2` block supermatrix theorems for the
doubled-real Krein `OSp(2N|2B)` metriplectic Cayley solver:

1. **Krein-Skew Orthosymplectic Lie Closure (`kreinSkew_comm`)**:
   If `Ω₁, Ω₂` satisfy `G * Ω + star Ω * G = 0`, so does `[Ω₁, Ω₂]`.
2. **Metriplectic Single- and Krein-Conjugated Commutator Parity**:
   For `G`-self-adjoint `R, H` (`G * R = star R * G`, `G * H = star H * G`), `[R, H]`
   is `G`-skew, and for symmetric involutive `G` (`star G = G`, `G * G = 1`), the
   Krein-conjugated descent generator `G * [R, H] * G` is also `G`-skew.
3. **Krein-Unitary Cayley Retraction & Super-Grassmannian Idempotency**:
   `C = (1 - Ω) * (1 + Ω)⁻¹` commutes with `(1 + Ω)⁻¹`, preserves the Krein /
   orthosymplectic metric `star C * G * C = G`, preserves complex structures `J`
   commuting with `Ω`, and preserves super-Grassmannian idempotency `R² = R`.
4. **Noncommutative Block-Supermatrix Schur LDU Factorization**:
   Exact `Matrix (Fin 2) (Fin 2) A` factorization with operator-valued Schur complement
   `A - B * Dinv * C`.
-/

section KreinMetriplecticCayley

variable {A : Type*} [Ring A] [StarRing A]

def comm (X Y : A) : A := X * Y - Y * X

def cayley (Ω inv1pΩ : A) : A := (1 - Ω) * inv1pΩ

/-- Lie bracket closure of `G`-skew operators (`G * Ω + star Ω * G = 0`). -/
theorem kreinSkew_comm {G Ω₁ Ω₂ : A}
    (h1 : G * Ω₁ + star Ω₁ * G = 0)
    (h2 : G * Ω₂ + star Ω₂ * G = 0) :
    G * comm Ω₁ Ω₂ + star (comm Ω₁ Ω₂) * G = 0 := by
  have hs1 : star Ω₁ * G = -(G * Ω₁) := eq_neg_of_add_eq_zero_right h1
  have hs2 : star Ω₂ * G = -(G * Ω₂) := eq_neg_of_add_eq_zero_right h2
  have hg1 : G * Ω₁ = -(star Ω₁ * G) := eq_neg_of_add_eq_zero_left h1
  have hg2 : G * Ω₂ = -(star Ω₂ * G) := eq_neg_of_add_eq_zero_left h2
  unfold comm
  rw [star_sub, star_mul, star_mul]
  calc G * (Ω₁ * Ω₂ - Ω₂ * Ω₁) + (star Ω₂ * star Ω₁ - star Ω₁ * star Ω₂) * G
      = (G * Ω₁) * Ω₂ - (G * Ω₂) * Ω₁ +
          star Ω₂ * (star Ω₁ * G) - star Ω₁ * (star Ω₂ * G) := by noncomm_ring
    _ = (-(star Ω₁ * G)) * Ω₂ - (-(star Ω₂ * G)) * Ω₁ +
          star Ω₂ * (star Ω₁ * G) - star Ω₁ * (star Ω₂ * G) := by rw [hg1, hg2]
    _ = (-(star Ω₁ * G)) * Ω₂ - (-(star Ω₂ * G)) * Ω₁ +
          star Ω₂ * (-(G * Ω₁)) - star Ω₁ * (-(G * Ω₂)) := by
            conv_lhs => arg 1; arg 2; rw [hs1]
            conv_lhs => arg 2; arg 2; rw [hs2]
    _ = -(star Ω₁ * (G * Ω₂)) + star Ω₂ * (G * Ω₁) -
          star Ω₂ * (G * Ω₁) + star Ω₁ * (G * Ω₂) := by noncomm_ring
    _ = 0 := by abel

/-- For `G`-self-adjoint `R, H` (`G * X = star X * G`), `[R, H]` is `G`-skew. -/
theorem kreinSelfAdjoint_comm_skew {G R H : A}
    (hR : G * R = star R * G) (hH : G * H = star H * G) :
    G * comm R H + star (comm R H) * G = 0 := by
  unfold comm
  rw [star_sub, star_mul, star_mul]
  calc G * (R * H - H * R) + (star H * star R - star R * star H) * G
      = (G * R) * H - (G * H) * R + star H * (star R * G) - star R * (star H * G) := by
          noncomm_ring
    _ = (star R * G) * H - (star H * G) * R + star H * (G * R) - star R * (G * H) := by
          rw [hR, hH]
    _ = star R * (G * H) - star H * (G * R) + star H * (G * R) - star R * (G * H) := by
          noncomm_ring
    _ = 0 := by abel

/--
For symmetric involutive Krein grading `G` (`star G = G`, `G * G = 1`) and `G`-self-adjoint
`R, H`, the Krein-conjugated metriplectic descent generator `G * [R, H] * G` is `G`-skew.
-/
theorem kreinConjugated_comm_skew {G R H : A}
    (hG_star : star G = G) (hG_sq : G * G = 1)
    (hR : G * R = star R * G) (hH : G * H = star H * G) :
    G * (G * comm R H * G) + star (G * comm R H * G) * G = 0 := by
  have h_skew := kreinSelfAdjoint_comm_skew hR hH
  have h_star_comm : star (comm R H) * G = -(G * comm R H) :=
    eq_neg_of_add_eq_zero_right h_skew
  calc G * (G * comm R H * G) + star (G * comm R H * G) * G
      = (G * G) * comm R H * G + G * (star (comm R H) * G) * G := by
          rw [star_mul, star_mul, hG_star]
          noncomm_ring
    _ = comm R H * G + G * (-(G * comm R H)) * G := by rw [hG_sq, one_mul, h_star_comm]
    _ = comm R H * G - (G * G) * comm R H * G := by noncomm_ring
    _ = comm R H * G - comm R H * G := by rw [hG_sq, one_mul]
    _ = 0 := sub_self _

/-- Commutation of the rational Cayley factors: `(1 - Ω) * (1 + Ω)⁻¹ = (1 + Ω)⁻¹ * (1 - Ω)`. -/
theorem krein_cayley_comm_inv {Ω inv1pΩ : A}
    (hL : inv1pΩ * (1 + Ω) = 1) (hR : (1 + Ω) * inv1pΩ = 1) :
    (1 - Ω) * inv1pΩ = inv1pΩ * (1 - Ω) := by
  have h_comm : (1 + Ω) * (1 - Ω) = (1 - Ω) * (1 + Ω) := by noncomm_ring
  calc (1 - Ω) * inv1pΩ
      = (inv1pΩ * (1 + Ω)) * ((1 - Ω) * inv1pΩ) := by rw [hL, one_mul]
    _ = inv1pΩ * ((1 + Ω) * (1 - Ω)) * inv1pΩ := by noncomm_ring
    _ = inv1pΩ * ((1 - Ω) * (1 + Ω)) * inv1pΩ := by rw [h_comm]
    _ = inv1pΩ * (1 - Ω) * ((1 + Ω) * inv1pΩ) := by noncomm_ring
    _ = inv1pΩ * (1 - Ω) := by rw [hR, mul_one]

/-- Exact Krein / orthosymplectic metric preservation under Cayley retraction `C = (1 - Ω) (1 + Ω)⁻¹`. -/
theorem krein_cayley_preserves_metric {G Ω inv1pΩ : A}
    (h_skew : G * Ω + star Ω * G = 0)
    (hR : (1 + Ω) * inv1pΩ = 1) :
    star (cayley Ω inv1pΩ) * G * cayley Ω inv1pΩ = G := by
  have hs : star Ω * G = -(G * Ω) := eq_neg_of_add_eq_zero_right h_skew
  have h1m : (1 - star Ω) * G = G * (1 + Ω) := by
    calc (1 - star Ω) * G = G - star Ω * G := by noncomm_ring
      _ = G - -(G * Ω) := by rw [hs]
      _ = G * (1 + Ω) := by noncomm_ring
  have h1p : (1 + star Ω) * G = G * (1 - Ω) := by
    calc (1 + star Ω) * G = G + star Ω * G := by noncomm_ring
      _ = G + -(G * Ω) := by rw [hs]
      _ = G * (1 - Ω) := by noncomm_ring
  have hL_star : star inv1pΩ * (1 + star Ω) = 1 := by
    have h := congrArg star hR
    simpa [star_mul, star_add, star_one] using h
  have h_comm : (1 + Ω) * (1 - Ω) = (1 - Ω) * (1 + Ω) := by noncomm_ring
  unfold cayley
  calc star ((1 - Ω) * inv1pΩ) * G * ((1 - Ω) * inv1pΩ)
      = (star inv1pΩ * (1 - star Ω)) * G * ((1 - Ω) * inv1pΩ) := by
          rw [star_mul, star_sub, star_one]
    _ = star inv1pΩ * ((1 - star Ω) * G) * ((1 - Ω) * inv1pΩ) := by noncomm_ring
    _ = star inv1pΩ * (G * (1 + Ω)) * ((1 - Ω) * inv1pΩ) := by rw [h1m]
    _ = star inv1pΩ * G * ((1 + Ω) * (1 - Ω)) * inv1pΩ := by noncomm_ring
    _ = star inv1pΩ * G * ((1 - Ω) * (1 + Ω)) * inv1pΩ := by rw [h_comm]
    _ = star inv1pΩ * (G * (1 - Ω)) * ((1 + Ω) * inv1pΩ) := by noncomm_ring
    _ = star inv1pΩ * ((1 + star Ω) * G) * 1 := by rw [h1p, hR]
    _ = (star inv1pΩ * (1 + star Ω)) * G := by noncomm_ring
    _ = G := by rw [hL_star, one_mul]

/-- Complex structure preservation: if `[J, Ω] = 0`, then `[J, cayley Ω inv1pΩ] = 0`. -/
theorem krein_cayley_comm_complex_structure {J Ω inv1pΩ : A}
    (hJΩ : J * Ω = Ω * J)
    (hL : inv1pΩ * (1 + Ω) = 1) (hR : (1 + Ω) * inv1pΩ = 1) :
    J * cayley Ω inv1pΩ = cayley Ω inv1pΩ * J := by
  have hJ_inv : inv1pΩ * J = J * inv1pΩ := by
    calc inv1pΩ * J = inv1pΩ * J * ((1 + Ω) * inv1pΩ) := by rw [hR, mul_one]
      _ = inv1pΩ * (J * (1 + Ω)) * inv1pΩ := by noncomm_ring
      _ = inv1pΩ * ((1 + Ω) * J) * inv1pΩ := by
            have h1 : J * (1 + Ω) = (1 + Ω) * J := by
              calc J * (1 + Ω) = J + J * Ω := by noncomm_ring
                _ = J + Ω * J := by rw [hJΩ]
                _ = (1 + Ω) * J := by noncomm_ring
            rw [h1]
      _ = (inv1pΩ * (1 + Ω)) * J * inv1pΩ := by noncomm_ring
      _ = J * inv1pΩ := by rw [hL, one_mul]
  unfold cayley
  calc J * ((1 - Ω) * inv1pΩ) = (J - J * Ω) * inv1pΩ := by noncomm_ring
    _ = (J - Ω * J) * inv1pΩ := by rw [hJΩ]
    _ = (1 - Ω) * (J * inv1pΩ) := by noncomm_ring
    _ = (1 - Ω) * (inv1pΩ * J) := by rw [← hJ_inv]
    _ = ((1 - Ω) * inv1pΩ) * J := by noncomm_ring

/-- Exact Super-Grassmannian idempotency preservation under invertible conjugation `C * R * C⁻¹`. -/
theorem krein_cayley_preserves_super_idempotency {C Cinv R : A}
    (hC_L : Cinv * C = 1) (hR_idem : R * R = R) :
    (C * R * Cinv) * (C * R * Cinv) = C * R * Cinv := by
  calc (C * R * Cinv) * (C * R * Cinv)
      = C * R * (Cinv * C) * R * Cinv := by noncomm_ring
    _ = C * (R * R) * Cinv := by rw [hC_L]; noncomm_ring
    _ = C * R * Cinv := by rw [hR_idem]

end KreinMetriplecticCayley

/-! ### Noncommutative `2 × 2` Block-Supermatrix Schur LDU Factorization -/

section BlockSupermatrixSchurLDU

variable {A : Type*} [Ring A]

theorem block_supermatrix_ldu_schur
    (a b c d dinv : A) (hd_R : d * dinv = 1) (hd_L : dinv * d = 1) :
    (!![1, b * dinv; 0, 1] : Matrix (Fin 2) (Fin 2) A) *
      !![a - b * dinv * c, 0; 0, d] *
      !![1, 0; dinv * c, 1] =
    !![a, b; c, d] := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
  · calc (a - b * dinv * c) + b * dinv * d * (dinv * c)
        = (a - b * dinv * c) + b * dinv * ((d * dinv) * c) := by noncomm_ring
      _ = (a - b * dinv * c) + b * dinv * c := by rw [hd_R, one_mul]
      _ = a := by noncomm_ring
  · calc b * dinv * d = b * (dinv * d) := by noncomm_ring
      _ = b * 1 := by rw [hd_L]
      _ = b := mul_one b
  · calc d * (dinv * c) = (d * dinv) * c := by noncomm_ring
      _ = 1 * c := by rw [hd_R]
      _ = c := one_mul c

/-- Explicit non-commutativity witness for `Matrix (Fin 2) (Fin 2) A` over any nontrivial ring. -/
theorem block_matrix_noncomm_witness [Nontrivial A] :
    ∃ X Y : Matrix (Fin 2) (Fin 2) A, X * Y ≠ Y * X := by
  refine ⟨!![0, 1; 0, 0], !![0, 0; 1, 0], ?_⟩
  intro h
  have h00 := congrArg (fun M : Matrix (Fin 2) (Fin 2) A => M 0 0) h
  simp [Matrix.mul_apply, Fin.sum_univ_two] at h00

end BlockSupermatrixSchurLDU

end InfoGeometry.Nuclear.SuperGrassmannianKreinCayleyBridge
