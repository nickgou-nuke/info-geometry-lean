/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/

import InfoGeometry.OperatorAlgebra.SymmetryAdaptedCayleyMetriplectic

/-!
# Closed-Loop 4-Step Metriplectic Evolution Engine

Formalizes the 4-step self-consistent Krein–Cayley–Dikin metriplectic loop
atop `SymmetryAdaptedCayleyMetriplectic`:
1. Metric-to-rotor conversion: `Ω_rot = [R, Δ_metric]` flips Krein parity.
2. Dirac-sea & gauge-fiber protection: `Ω_safe = (1/2) • (Ω_rot + K * Ω_rot * K)`
   satisfies `[Ω_safe, K] = 0` and remains Krein-skew.
3. Dikin-damped step size: `τ = τ₀ / (1 + λ_dual)` satisfies `0 < τ ≤ τ₀`.
4. Rational Cayley update: `R_next = C * R * kreinAdjoint K C` preserves
   idempotency (`R_next² = R_next`), Krein self-adjointness, and Dirac-sea
   commutativity (`[R_next, K] = 0`).
-/

namespace InfoGeometry.OperatorAlgebra

open SymmetryAdaptedCayleyMetriplectic

section ClosedLoopMetriplectic

/-- Dikin-damped step size `τ = τ₀ / (1 + lam_dual)` eliminating line search. -/
noncomputable def dikinStepScale (τ₀ lam_dual : ℝ) : ℝ :=
  τ₀ / (1 + lam_dual)

theorem dikinStepScale_pos {τ₀ lam_dual : ℝ} (hτ : 0 < τ₀) (hlam : 0 ≤ lam_dual) :
    0 < dikinStepScale τ₀ lam_dual :=
  div_pos hτ (add_pos_of_pos_of_nonneg zero_lt_one hlam)

theorem dikinStepScale_le {τ₀ lam_dual : ℝ} (hτ : 0 < τ₀) (hlam : 0 ≤ lam_dual) :
    dikinStepScale τ₀ lam_dual ≤ τ₀ := by
  unfold dikinStepScale
  have hden : (1 : ℝ) ≤ 1 + lam_dual := le_add_of_nonneg_right hlam
  exact div_le_self hτ.le hden

/-- Step 2: Metric-to-rotor conversion `Ω_rot = [R, Δ_metric]`. -/
def omegaRot {A : Type*} [Ring A] (R Δ_metric : A) : A :=
  R * Δ_metric - Δ_metric * R

/-- Step 3: `K`-commutant symmetrized rotor `Ω_safe = (1/2) • (Ω_rot + K * Ω_rot * K)`. -/
noncomputable def omegaSafe {A : Type*} [Ring A] [Algebra ℝ A] (K Ω_rot : A) : A :=
  ((1 / 2 : ℝ)) • (Ω_rot + K * Ω_rot * K)

theorem omegaSafe_comm_K {A : Type*} [Ring A] [Algebra ℝ A]
    (K Ω_rot : A) (hK_sq : K * K = 1) :
    omegaSafe K Ω_rot * K = K * omegaSafe K Ω_rot := by
  unfold omegaSafe
  rw [Algebra.smul_mul_assoc, Algebra.mul_smul_comm]
  congr 1
  calc (Ω_rot + K * Ω_rot * K) * K
      = Ω_rot * K + K * Ω_rot * (K * K) := by noncomm_ring
    _ = 1 * Ω_rot * K + K * Ω_rot * 1 := by rw [hK_sq]; noncomm_ring
    _ = (K * K) * Ω_rot * K + K * Ω_rot := by rw [hK_sq]; noncomm_ring
    _ = K * (Ω_rot + K * Ω_rot * K) := by noncomm_ring

theorem omegaSafe_krein_skew {A : Type*} [Ring A] [StarRing A] [Algebra ℝ A] [StarModule ℝ A]
    (K R Δ_metric : A)
    (hK_sq : K * K = 1) (hK_star : star K = K)
    (hR_adj : kreinAdjoint K R = R) (hΔ_adj : kreinAdjoint K Δ_metric = Δ_metric) :
    kreinAdjoint K (omegaSafe K (omegaRot R Δ_metric)) =
      -(omegaSafe K (omegaRot R Δ_metric)) := by
  let Ω := omegaRot R Δ_metric
  have hΩ_skew : kreinAdjoint K Ω = -Ω := by
    change kreinAdjoint K (R * Δ_metric - Δ_metric * R) = -(R * Δ_metric - Δ_metric * R)
    exact krein_boost_comm_is_skew hK_sq hR_adj hΔ_adj
  have hKΩK_skew : kreinAdjoint K (K * Ω * K) = -(K * Ω * K) := by
    calc kreinAdjoint K (K * Ω * K)
        = K * (star K * (star Ω * star K)) * K := by
            unfold kreinAdjoint; rw [star_mul, star_mul]
      _ = K * (K * star Ω * K) * K := by rw [hK_star]; noncomm_ring
      _ = K * kreinAdjoint K Ω * K := rfl
      _ = K * (-Ω) * K := by rw [hΩ_skew]
      _ = -(K * Ω * K) := by noncomm_ring
  unfold omegaSafe
  have hsmul_star : ∀ (c : ℝ) (x : A), kreinAdjoint K (c • x) = c • kreinAdjoint K x := by
    intro c x
    unfold kreinAdjoint
    rw [star_smul, star_trivial, Algebra.mul_smul_comm, Algebra.smul_mul_assoc]
  rw [hsmul_star, kreinAdjoint_add, hΩ_skew, hKΩK_skew, ← neg_add, smul_neg]

/-- Step 4: Rational Cayley update `R_next = C * R * kreinAdjoint K C`. -/
def closedLoopCayleyUpdate {A : Type*} [Ring A] [StarRing A] (K C R : A) : A :=
  C * R * kreinAdjoint K C

theorem closedLoopCayleyUpdate_idempotent {A : Type*} [Ring A] [StarRing A]
    (K C R : A)
    (hR_idem : R * R = R)
    (hC_unit : kreinAdjoint K C * C = 1) :
    closedLoopCayleyUpdate K C R * closedLoopCayleyUpdate K C R =
      closedLoopCayleyUpdate K C R := by
  unfold closedLoopCayleyUpdate
  calc (C * R * kreinAdjoint K C) * (C * R * kreinAdjoint K C)
      = C * R * (kreinAdjoint K C * C) * R * kreinAdjoint K C := by noncomm_ring
    _ = C * (R * R) * kreinAdjoint K C := by rw [hC_unit]; noncomm_ring
    _ = C * R * kreinAdjoint K C := by rw [hR_idem]

theorem closedLoopCayleyUpdate_krein_selfAdjoint {A : Type*} [Ring A] [StarRing A]
    (K C R : A) (hK_star : star K = K) (hK_sq : K * K = 1)
    (hR_adj : kreinAdjoint K R = R) :
    kreinAdjoint K (closedLoopCayleyUpdate K C R) =
      closedLoopCayleyUpdate K C R := by
  unfold closedLoopCayleyUpdate kreinAdjoint
  have h1 : star (C * R * (K * star C * K)) =
      (K * C * K) * star R * star C := by
    rw [star_mul, star_mul, star_mul, star_mul, star_star, hK_star]
    simp only [mul_assoc]
  rw [h1]
  calc K * ((K * C * K) * star R * star C) * K
      = (K * K) * C * (K * star R * 1 * star C * K) := by
        simp only [mul_assoc, mul_one]
    _ = 1 * C * (K * star R * (K * K) * star C * K) := by rw [hK_sq]
    _ = C * kreinAdjoint K R * (K * star C * K) := by
        unfold kreinAdjoint; simp only [one_mul, mul_assoc]
    _ = C * R * (K * star C * K) := by rw [hR_adj]

theorem closedLoopCayleyUpdate_sea_safe {A : Type*} [Ring A] [StarRing A]
    (K C R : A) (hK_star : star K = K) (hK_sq : K * K = 1)
    (hR_comm : R * K = K * R) (hC_comm : C * K = K * C) :
    closedLoopCayleyUpdate K C R * K = K * closedLoopCayleyUpdate K C R := by
  have hKC_adj_comm : kreinAdjoint K C * K = K * kreinAdjoint K C := by
    unfold kreinAdjoint
    have hstarC_comm : K * star C = star C * K := by
      have h := congrArg star hC_comm
      simpa [star_mul, hK_star] using h
    calc (K * star C * K) * K
        = K * star C * (K * K) := by noncomm_ring
      _ = K * star C := by rw [hK_sq]; noncomm_ring
      _ = star C * K := hstarC_comm
      _ = (K * K) * star C * K := by rw [hK_sq]; noncomm_ring
      _ = K * (K * star C * K) := by noncomm_ring
  unfold closedLoopCayleyUpdate
  calc (C * R * kreinAdjoint K C) * K
      = C * R * (kreinAdjoint K C * K) := by noncomm_ring
    _ = C * R * (K * kreinAdjoint K C) := by rw [hKC_adj_comm]
    _ = C * (R * K) * kreinAdjoint K C := by noncomm_ring
    _ = C * (K * R) * kreinAdjoint K C := by rw [hR_comm]
    _ = (C * K) * R * kreinAdjoint K C := by noncomm_ring
    _ = (K * C) * R * kreinAdjoint K C := by rw [hC_comm]
    _ = K * (C * R * kreinAdjoint K C) := by noncomm_ring

end ClosedLoopMetriplectic

end InfoGeometry.OperatorAlgebra
