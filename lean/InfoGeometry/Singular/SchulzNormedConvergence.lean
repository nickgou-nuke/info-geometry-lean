/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import Mathlib.Analysis.Normed.Ring.Basic
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.NoncommRing
import Mathlib.Tactic.Positivity
import InfoGeometry.Singular.SchulzMoorePenroseDrazin

set_option autoImplicit false

namespace InfoGeometry.Singular.SchulzNormedConvergence

open InfoGeometry.Singular.MoorePenrose
open InfoGeometry.Singular.Drazin
open InfoGeometry.Singular.SchulzMoorePenroseDrazin

/-!
# Quantitative Normed-Ring Convergence of Rank-Deficient Schulz Iteration

Bridges the finite-step algebraic identities of `SchulzMoorePenroseDrazin` to
explicit norm decay and topological convergence in any `[NormedRing R]`:
1. `schulzIter A X₀ n` preserves the two-sided outer-inverse subspace `(B * A, A * B)`.
2. Quadratic residual squaring on the range projector:
   `A * B - A * schulzStep A X = (A * B - A * X)^2`.
3. Closed-form exponential decay:
   `‖B - schulzIter A X₀ n‖ ≤ ‖B‖ * ‖A * B - A * X₀‖ ^ (2 ^ n)`.
4. Convergence theorem `schulzIter_tendsto_outerInv` (`Tendsto ... atTop (nhds B)`)
   whenever `‖A * B - A * X₀‖ < 1`, specialized to both `IsMoorePenroseInverse`
   and `IsDrazinInverse`.
-/

section AlgebraicDecay

variable {R : Type*} [Ring R]

/-- Iterated Newton–Schulz sequence starting from `X₀`:
`schulzIter A X₀ 0 = X₀`, `schulzIter A X₀ (n + 1) = schulzStep A (schulzIter A X₀ n)`. -/
def schulzIter (A X₀ : R) : ℕ → R
  | 0 => X₀
  | n + 1 => schulzStep A (schulzIter A X₀ n)

/-- Iterated Schulz preserves membership in the two-sided `(B * A, A * B)` subspace
for any outer inverse `B * A * B = B`. -/
theorem schulzIter_preserves_subspace {A B X₀ : R}
    (hB : B * A * B = B) (h_left : B * A * X₀ = X₀) (h_right : X₀ * A * B = X₀) :
    ∀ n : ℕ, B * A * schulzIter A X₀ n = schulzIter A X₀ n ∧
      schulzIter A X₀ n * A * B = schulzIter A X₀ n
  | 0 => ⟨h_left, h_right⟩
  | n + 1 => by
      have ih := schulzIter_preserves_subspace hB h_left h_right n
      exact schulzStep_preserves_subspace ih.1 ih.2

/-- Exact range-projector residual squaring for any outer inverse `B * A * B = B`
when `X` lies in the `(B * A, A * B)` subspace:
`A * B - A * schulzStep A X = (A * B - A * X) * (A * B - A * X)`. -/
theorem schulzStep_range_residual_sq {A B X : R}
    (hB : B * A * B = B) (h_left : B * A * X = X) (h_right : X * A * B = X) :
    A * B - A * schulzStep A X = (A * B - A * X) * (A * B - A * X) := by
  unfold schulzStep
  calc
    A * B - A * (X * (2 - A * X))
        = A * B - A * X - A * X + A * X * A * X := by noncomm_ring
    _ = A * (B * A * B) - A * (B * A * X) - A * (X * A * B) + A * X * A * X := by
          rw [hB, h_left, h_right]
    _ = (A * B - A * X) * (A * B - A * X) := by noncomm_ring

/-- Doubly exponential range residual decay after `n` Schulz iterations:
`A * B - A * schulzIter A X₀ n = (A * B - A * X₀) ^ (2 ^ n)`. -/
theorem schulzIter_range_residual_pow {A B X₀ : R}
    (hB : B * A * B = B) (h_left : B * A * X₀ = X₀) (h_right : X₀ * A * B = X₀) :
    ∀ n : ℕ, A * B - A * schulzIter A X₀ n = (A * B - A * X₀) ^ (2 ^ n)
  | 0 => by simp [schulzIter]
  | n + 1 => by
      have hsub := schulzIter_preserves_subspace hB h_left h_right n
      have ih := schulzIter_range_residual_pow hB h_left h_right n
      have hsq := schulzStep_range_residual_sq hB hsub.1 hsub.2
      calc
        A * B - A * schulzIter A X₀ (n + 1)
            = A * B - A * schulzStep A (schulzIter A X₀ n) := rfl
        _ = (A * B - A * schulzIter A X₀ n) * (A * B - A * schulzIter A X₀ n) := hsq
        _ = (A * B - A * X₀) ^ (2 ^ n) * (A * B - A * X₀) ^ (2 ^ n) := by rw [ih]
        _ = (A * B - A * X₀) ^ (2 ^ n + 2 ^ n) := by rw [← pow_add]
        _ = (A * B - A * X₀) ^ (2 ^ (n + 1)) := by
              congr 1
              omega

/-- Exact error factorization at iteration `n` in terms of the initial residual:
`B - schulzIter A X₀ n = B * (A * B - A * X₀) ^ (2 ^ n)`. -/
theorem schulzIter_error_eq_mul_pow {A B X₀ : R}
    (hB : B * A * B = B) (h_left : B * A * X₀ = X₀) (h_right : X₀ * A * B = X₀)
    (n : ℕ) :
    B - schulzIter A X₀ n = B * (A * B - A * X₀) ^ (2 ^ n) := by
  have hsub := schulzIter_preserves_subspace hB h_left h_right n
  have hpow := schulzIter_range_residual_pow hB h_left h_right n
  calc
    B - schulzIter A X₀ n
        = B * A * B - B * A * schulzIter A X₀ n := by rw [hB, hsub.1]
    _ = B * (A * B - A * schulzIter A X₀ n) := by noncomm_ring
    _ = B * (A * B - A * X₀) ^ (2 ^ n) := by rw [hpow]

end AlgebraicDecay

section NormedConvergence

variable {R : Type*} [NormedRing R]

private lemma id_le_two_pow : ∀ n : ℕ, n ≤ 2 ^ n
  | 0 => by omega
  | n + 1 => by
      have ih := id_le_two_pow n
      have hpos : 1 ≤ 2 ^ n := Nat.one_le_two_pow
      rw [pow_succ]
      omega

private lemma tendsto_two_pow_atTop :
    Filter.Tendsto (fun n : ℕ => 2 ^ n) Filter.atTop Filter.atTop :=
  Filter.tendsto_atTop_atTop.mpr fun b => ⟨b, fun _ hn => le_trans hn (id_le_two_pow _)⟩

/-- Explicit doubly exponential error bound in any normed ring:
`‖B - schulzIter A X₀ n‖ ≤ ‖B‖ * ‖A * B - A * X₀‖ ^ (2 ^ n)`. -/
theorem schulzIter_norm_error_le {A B X₀ : R}
    (hB : B * A * B = B) (h_left : B * A * X₀ = X₀) (h_right : X₀ * A * B = X₀)
    (n : ℕ) :
    ‖B - schulzIter A X₀ n‖ ≤ ‖B‖ * ‖A * B - A * X₀‖ ^ (2 ^ n) := by
  rw [schulzIter_error_eq_mul_pow hB h_left h_right n]
  have hpow_pos : 0 < 2 ^ n := Nat.two_pow_pos n
  calc
    ‖B * (A * B - A * X₀) ^ (2 ^ n)‖
        ≤ ‖B‖ * ‖(A * B - A * X₀) ^ (2 ^ n)‖ := norm_mul_le _ _
    _ ≤ ‖B‖ * ‖A * B - A * X₀‖ ^ (2 ^ n) :=
          mul_le_mul_of_nonneg_left (norm_pow_le' _ hpow_pos) (norm_nonneg B)

/-- **Topological Convergence of Rank-Deficient Newton–Schulz Iteration:**
In any normed ring, for any outer inverse `B * A * B = B` and subspace-aligned seed `X₀`
satisfying `‖A * B - A * X₀‖ < 1`, the Schulz iterates converge to `B`. -/
theorem schulzIter_tendsto_outerInv {A B X₀ : R}
    (hB : B * A * B = B) (h_left : B * A * X₀ = X₀) (h_right : X₀ * A * B = X₀)
    (h_contr : ‖A * B - A * X₀‖ < 1) :
    Filter.Tendsto (schulzIter A X₀) Filter.atTop (nhds B) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have hpow_lim :
      Filter.Tendsto (fun n : ℕ => ‖A * B - A * X₀‖ ^ (2 ^ n)) Filter.atTop (nhds 0) :=
    (tendsto_pow_atTop_nhds_zero_of_lt_one (norm_nonneg _) h_contr).comp tendsto_two_pow_atTop
  have h_majorant :
      Filter.Tendsto (fun n : ℕ => ‖B‖ * ‖A * B - A * X₀‖ ^ (2 ^ n)) Filter.atTop (nhds 0) := by
    simpa using tendsto_const_nhds.mul hpow_lim
  refine squeeze_zero (fun _ => norm_nonneg _) ?_ h_majorant
  intro n
  rw [norm_sub_rev]
  exact schulzIter_norm_error_le hB h_left h_right n

/-- Specialization of `schulzIter_tendsto_outerInv` to a Moore–Penrose inverse `B = A⁺`. -/
theorem schulzIter_tendsto_moorePenrose [StarRing R] {A B X₀ : R}
    (hMP : IsMoorePenroseInverse A B)
    (h_left : B * A * X₀ = X₀) (h_right : X₀ * A * B = X₀)
    (h_contr : ‖A * B - A * X₀‖ < 1) :
    Filter.Tendsto (schulzIter A X₀) Filter.atTop (nhds B) :=
  schulzIter_tendsto_outerInv hMP.2.1 h_left h_right h_contr

/-- Specialization of `schulzIter_tendsto_outerInv` to a Drazin inverse `D = Aᴰ`
(justifying `ozaki_drazin_direct_schulz` on norm-aligned seeds `X₀ = α • A^l`). -/
theorem schulzIter_tendsto_drazin {A D X₀ : R} {k : ℕ}
    (hD : IsDrazinInverse A D k)
    (h_left : D * A * X₀ = X₀) (h_right : X₀ * A * D = X₀)
    (h_contr : ‖A * D - A * X₀‖ < 1) :
    Filter.Tendsto (schulzIter A X₀) Filter.atTop (nhds D) :=
  schulzIter_tendsto_outerInv hD.dad_eq_d h_left h_right h_contr

end NormedConvergence

end InfoGeometry.Singular.SchulzNormedConvergence
