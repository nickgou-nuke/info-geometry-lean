/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Bregman Mirror-Descent Three-Point Identity & `O(1/√T)` Regret Bridge

Formalizes in native Mathlib `v4.36.0`:
1. **Exact Bregman Three-Point Identity (`bregman_three_point_identity`):**
   For any separable mirror potential `φ` with derivative `φ'`, proves the exact
   Chen–Teboulle triangle identity
   `⟨φ'(z) - φ'(y), x - z⟩ = D_φ(x, y) - D_φ(x, z) - D_φ(z, y)`.
2. **One-Step Mirror-Descent Inequality & Strong-Convexity Cancellation:**
   Combines the variational inequality `⟨η g + φ'(x_{t+1}) - φ'(x_t), u - x_{t+1}⟩ ≥ 0`
   with `μ`-strong convexity `D_φ(x_{t+1}, x_t) ≥ (μ/2) ‖x_{t+1} - x_t‖²` to prove
   `η ⟨g_t, x_t - u⟩ ≤ D_φ(u, x_t) - D_φ(u, x_{t+1}) + (η² / (2μ)) ‖g_t‖²`.
3. **Telescoping `O(1/T)` and Tuned `O(1/√T)` Mirror-Descent Convergence Rate:**
   Sums cleanly over `Finset.range T` and proves the exact optimal step-size balance
   `η = √(2 μ D₀ / (T G²))` yielding average regret `≤ G √(2 D₀ / (μ T))`.
-/

namespace InfoGeometry.Optimization.BregmanMirrorDescentRegretBridge

/-- Separable Bregman divergence `D_φ(x, y) = ∑ᵢ (φ(xᵢ) - φ(yᵢ) - φ'(yᵢ)(xᵢ - yᵢ))`. -/
noncomputable def bregmanDiv {n : ℕ} (φ φ' : ℝ → ℝ) (x y : Fin n → ℝ) : ℝ :=
  ∑ i : Fin n, (φ (x i) - φ (y i) - φ' (y i) * (x i - y i))

/-- Euclidean vector inner product `∑ᵢ uᵢ vᵢ`. -/
noncomputable def vecInner {n : ℕ} (u v : Fin n → ℝ) : ℝ :=
  ∑ i : Fin n, u i * v i

/-- Squared Euclidean norm `∑ᵢ uᵢ²`. -/
noncomputable def vecNormSq {n : ℕ} (u : Fin n → ℝ) : ℝ :=
  ∑ i : Fin n, (u i) ^ 2

/-- **Bregman Three-Point Identity:**
`∑ᵢ (φ'(zᵢ) - φ'(yᵢ)) (xᵢ - zᵢ) = D_φ(x, y) - D_φ(x, z) - D_φ(z, y)`. -/
theorem bregman_three_point_identity {n : ℕ} (φ φ' : ℝ → ℝ) (x y z : Fin n → ℝ) :
    ∑ i : Fin n, (φ' (z i) - φ' (y i)) * (x i - z i) =
      bregmanDiv φ φ' x y - bregmanDiv φ φ' x z - bregmanDiv φ φ' z y := by
  unfold bregmanDiv
  rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl ?_
  intro i _
  ring

/-- One-step mirror-descent bound from first-order optimality plus the three-point identity. -/
theorem mirror_descent_one_step {n : ℕ} (φ φ' : ℝ → ℝ) (η : ℝ)
    (g x x_next u : Fin n → ℝ)
    (hopt : 0 ≤ ∑ i : Fin n, (η * g i + φ' (x_next i) - φ' (x i)) * (u i - x_next i)) :
    η * vecInner g (fun i => x i - u i) ≤
      bregmanDiv φ φ' u x - bregmanDiv φ φ' u x_next +
        η * vecInner g (fun i => x i - x_next i) - bregmanDiv φ φ' x_next x := by
  have h3 := bregman_three_point_identity φ φ' u x x_next
  have hpair :
      (∑ i : Fin n, (η * g i + φ' (x_next i) - φ' (x i)) * (u i - x_next i)) =
        η * vecInner g (fun i => u i - x_next i) +
          ∑ i : Fin n, (φ' (x_next i) - φ' (x i)) * (u i - x_next i) := by
    unfold vecInner
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl ?_
    intro i _
    ring
  have hdiff :
      vecInner g (fun i => x i - u i) =
        vecInner g (fun i => x i - x_next i) - vecInner g (fun i => u i - x_next i) := by
    unfold vecInner
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl ?_
    intro i _
    ring
  rw [hpair, h3] at hopt
  have hmul :
      η * vecInner g (fun i => x i - u i) =
        η * vecInner g (fun i => x i - x_next i) - η * vecInner g (fun i => u i - x_next i) := by
    rw [hdiff]
    ring
  linarith [hopt, hmul]

/-- Strong-convexity quadratic step bound:
if `D_φ(x_next, x) ≥ (μ / 2) ‖x_next - x‖²` (`μ > 0`), then
`η ⟨g, x - x_next⟩ - D_φ(x_next, x) ≤ (η² / (2μ)) ‖g‖²`. -/
theorem mirror_descent_strong_convex_step {n : ℕ} (φ φ' : ℝ → ℝ)
    (η : ℝ) {μ : ℝ} (hμ : 0 < μ) (g x x_next : Fin n → ℝ)
    (hsc : (μ / 2) * vecNormSq (fun i => x_next i - x i) ≤ bregmanDiv φ φ' x_next x) :
    η * vecInner g (fun i => x i - x_next i) - bregmanDiv φ φ' x_next x ≤
      (η ^ 2 / (2 * μ)) * vecNormSq g := by
  have hsq :
      0 ≤ ∑ i : Fin n, (μ * (x i - x_next i) - η * g i) ^ 2 :=
    Finset.sum_nonneg (fun i _ => sq_nonneg _)
  have hexp :
      (∑ i : Fin n, (μ * (x i - x_next i) - η * g i) ^ 2) =
        μ ^ 2 * vecNormSq (fun i => x_next i - x i) -
          2 * μ * (η * vecInner g (fun i => x i - x_next i)) +
          η ^ 2 * vecNormSq g := by
    unfold vecNormSq vecInner
    simp only [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl ?_
    intro i _
    ring
  have hquad :
      2 * μ * (η * vecInner g (fun i => x i - x_next i) -
          (μ / 2) * vecNormSq (fun i => x_next i - x i)) ≤ η ^ 2 * vecNormSq g := by
    linarith [hsq, hexp]
  have hstep :
      η * vecInner g (fun i => x i - x_next i) - (μ / 2) * vecNormSq (fun i => x_next i - x i) ≤
        (η ^ 2 / (2 * μ)) * vecNormSq g := by
    have h2μ : 0 < 2 * μ := by linarith [hμ]
    rw [show (η ^ 2 / (2 * μ)) * vecNormSq g = (η ^ 2 * vecNormSq g) / (2 * μ) by ring]
    exact (le_div_iff₀ h2μ).mpr (by linarith [hquad])
  linarith [hsc, hstep]

/-- Combining one-step optimality with `μ`-strong convexity yields the telescoping
per-iteration bound `η ⟨g, x - u⟩ ≤ D_φ(u, x) - D_φ(u, x_next) + (η² / (2μ)) ‖g‖²`. -/
theorem mirror_descent_step_telescope_bound {n : ℕ} (φ φ' : ℝ → ℝ)
    {η μ : ℝ} (hμ : 0 < μ) (g x x_next u : Fin n → ℝ)
    (hopt : 0 ≤ ∑ i : Fin n, (η * g i + φ' (x_next i) - φ' (x i)) * (u i - x_next i))
    (hsc : (μ / 2) * vecNormSq (fun i => x_next i - x i) ≤ bregmanDiv φ φ' x_next x) :
    η * vecInner g (fun i => x i - u i) ≤
      bregmanDiv φ φ' u x - bregmanDiv φ φ' u x_next + (η ^ 2 / (2 * μ)) * vecNormSq g := by
  have h1 := mirror_descent_one_step φ φ' η g x x_next u hopt
  have h2 := mirror_descent_strong_convex_step φ φ' η hμ g x x_next hsc
  linarith [h1, h2]

/-- **Telescoping `O(1/T)` Regret Theorem:**
Summing `T` mirror-descent steps collapses the Bregman divergence difference cleanly to
`(D_φ(u, x₀) - D_φ(u, x_T))`, giving average regret `≤ D_φ(u, x₀) / (η T) + (η / (2 μ T)) ∑ ‖g_t‖²`. -/
theorem mirror_descent_telescoping_regret {n : ℕ} (φ φ' : ℝ → ℝ)
    (x g : ℕ → Fin n → ℝ) (u : Fin n → ℝ) {η μ : ℝ} (hη : 0 < η) (hμ : 0 < μ)
    {T : ℕ} (hT : 0 < T)
    (hopt : ∀ t < T,
      0 ≤ ∑ i : Fin n, (η * g t i + φ' (x (t + 1) i) - φ' (x t i)) * (u i - x (t + 1) i))
    (hsc : ∀ t < T,
      (μ / 2) * vecNormSq (fun i => x (t + 1) i - x t i) ≤ bregmanDiv φ φ' (x (t + 1)) (x t))
    (hfinal : 0 ≤ bregmanDiv φ φ' u (x T)) :
    (∑ t ∈ Finset.range T, vecInner (g t) (fun i => x t i - u i)) / (T : ℝ) ≤
      bregmanDiv φ φ' u (x 0) / (η * (T : ℝ)) +
        (η / (2 * μ * (T : ℝ))) * ∑ t ∈ Finset.range T, vecNormSq (g t) := by
  have hstep : ∀ t ∈ Finset.range T,
      η * vecInner (g t) (fun i => x t i - u i) ≤
        bregmanDiv φ φ' u (x t) - bregmanDiv φ φ' u (x (t + 1)) +
          (η ^ 2 / (2 * μ)) * vecNormSq (g t) := by
    intro t ht
    have ht_lt : t < T := Finset.mem_range.mp ht
    exact mirror_descent_step_telescope_bound φ φ' hμ (g t) (x t) (x (t + 1)) u
      (hopt t ht_lt) (hsc t ht_lt)
  have hsum := Finset.sum_le_sum hstep
  have htel :
      (∑ t ∈ Finset.range T, (bregmanDiv φ φ' u (x t) - bregmanDiv φ φ' u (x (t + 1)))) =
        bregmanDiv φ φ' u (x 0) - bregmanDiv φ φ' u (x T) :=
    Finset.sum_range_sub' (fun t => bregmanDiv φ φ' u (x t)) T
  rw [Finset.sum_add_distrib, htel, ← Finset.mul_sum, ← Finset.mul_sum] at hsum
  have hbound :
      η * ∑ t ∈ Finset.range T, vecInner (g t) (fun i => x t i - u i) ≤
        bregmanDiv φ φ' u (x 0) +
          (η ^ 2 / (2 * μ)) * ∑ t ∈ Finset.range T, vecNormSq (g t) := by
    linarith [hsum, hfinal]
  have hT_pos : (0 : ℝ) < T := Nat.cast_pos.mpr hT
  have hηT : 0 < η * (T : ℝ) := mul_pos hη hT_pos
  have hdiv :
      (η * ∑ t ∈ Finset.range T, vecInner (g t) (fun i => x t i - u i)) / (η * (T : ℝ)) ≤
        (bregmanDiv φ φ' u (x 0) +
          (η ^ 2 / (2 * μ)) * ∑ t ∈ Finset.range T, vecNormSq (g t)) / (η * (T : ℝ)) :=
    div_le_div_of_nonneg_right hbound hηT.le
  have hL :
      (η * ∑ t ∈ Finset.range T, vecInner (g t) (fun i => x t i - u i)) / (η * (T : ℝ)) =
        (∑ t ∈ Finset.range T, vecInner (g t) (fun i => x t i - u i)) / (T : ℝ) := by
    field_simp [hη.ne', hT_pos.ne']
  have hR :
      (bregmanDiv φ φ' u (x 0) +
          (η ^ 2 / (2 * μ)) * ∑ t ∈ Finset.range T, vecNormSq (g t)) / (η * (T : ℝ)) =
        bregmanDiv φ φ' u (x 0) / (η * (T : ℝ)) +
          (η / (2 * μ * (T : ℝ))) * ∑ t ∈ Finset.range T, vecNormSq (g t) := by
    field_simp [hη.ne', hμ.ne', hT_pos.ne']
  linarith [hdiv, hL, hR]

/-- **Optimal `O(1/√T)` Step-Size Balance:**
Setting `η* = √(2 μ D₀ / (T G²))` balances both regret terms identically to
`G * √(2 D₀ / (μ T))`. -/
theorem mirror_descent_optimal_eta_bound {D₀ G μ : ℝ}
    (hD0 : 0 < D₀) (hG : 0 < G) (hμ : 0 < μ) {T : ℝ} (hT : 0 < T) :
    let η := Real.sqrt (2 * μ * D₀ / (T * G ^ 2))
    D₀ / (η * T) + (η / (2 * μ * T)) * (T * G ^ 2) =
      G * Real.sqrt (2 * D₀ / (μ * T)) := by
  intro η
  have harg_pos : 0 < 2 * μ * D₀ / (T * G ^ 2) :=
    div_pos (mul_pos (mul_pos two_pos hμ) hD0) (mul_pos hT (pow_pos hG 2))
  have hη_pos : 0 < η := Real.sqrt_pos.mpr harg_pos
  have hη_sq : η ^ 2 = 2 * μ * D₀ / (T * G ^ 2) := Real.sq_sqrt harg_pos.le
  have hterm1 : D₀ / (η * T) = η * G ^ 2 / (2 * μ) := by
    rw [div_eq_div_iff (mul_ne_zero hη_pos.ne' hT.ne') (mul_ne_zero two_ne_zero hμ.ne')]
    calc
      D₀ * (2 * μ)
        = (2 * μ * D₀ / (T * G ^ 2)) * (T * G ^ 2) := by
          field_simp [hT.ne', hG.ne']
      _ = η ^ 2 * (T * G ^ 2) := by rw [← hη_sq]
      _ = η * G ^ 2 * (η * T) := by ring
  have hterm2 : (η / (2 * μ * T)) * (T * G ^ 2) = η * G ^ 2 / (2 * μ) := by
    field_simp [hμ.ne', hT.ne']
  rw [hterm1, hterm2]
  have hsum : η * G ^ 2 / (2 * μ) + η * G ^ 2 / (2 * μ) = G * (η * G / μ) := by ring
  rw [hsum]
  congr 1
  have hleft_nonneg : 0 ≤ η * G / μ := by positivity
  have hright_nonneg : 0 ≤ Real.sqrt (2 * D₀ / (μ * T)) := Real.sqrt_nonneg _
  apply (sq_eq_sq₀ hleft_nonneg hright_nonneg).mp
  rw [div_pow, mul_pow, hη_sq, Real.sq_sqrt (by positivity)]
  field_simp [hT.ne', hG.ne', hμ.ne']

end InfoGeometry.Optimization.BregmanMirrorDescentRegretBridge
