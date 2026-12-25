/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Dikin–Schur Dimensionless Preconditioning & Chambolle–Pock PDHG Stability Bridge

Formalizes in native Mathlib `v4.36.0`:
1. **Schur-Complement Dual Metric `Σ⁻¹ = K G⁻¹ Kᵀ`:**
   For positive-definite primal Dikin/BKM weights `g j > 0` (`j : Fin n`) and `m` linearized
   constraints `K : Fin m → Fin n → ℝ` (e.g. `(N, Q₂₀, Q₂₂, Q₃₀)`), defines the Schur Gram
   operator `schurGram K g a b = ∑ j, K a j * K b j / g j`, proves symmetry, and proves exact
   reduction `schurQuad K g y = ∑ j, (∑ a, y a * K a j)^2 / g j` together with positive
   semidefiniteness and strict positivity on non-kernel vectors.
2. **Exact Dimensionless Unit-Norm Bound (`‖Σ^{1/2} K G^{-1/2}‖_op = 1`):**
   Proves the Schur-weighted Cauchy–Schwarz inequality
   `(constraintPairing K y x)^2 ≤ schurQuad K g y * primalMetricQuad g x`
   and exhibits the dual-matched maximizer `x j = (∑ a, y a * K a j) / g j` proving that
   the dimensionless operator norm equals `1` identically.
3. **Physical-Unit Row-Scaling Invariance:**
   Scaling each constraint row `K' a j = α a * K a j` (converting between arbitrary physical
   units such as `fm⁰`, `fm²`, `fm³`) cancels identically in `schurQuad` and
   `constraintPairing` under `y' a = y a / α a`.
4. **Unit-Free Chambolle–Pock PDHG Stability Margin (`τ * σ < 1`):**
   Proves `2 * |⟨y, K x⟩| ≤ τ⁻¹ ‖x‖_G² + σ⁻¹ ‖y‖_Σ²` whenever `0 < τ`, `0 < σ`, `τ * σ ≤ 1`,
   with strict inequality when `τ * σ < 1` and both norms are positive.
-/

namespace InfoGeometry.Optimization.DikinSchurPreconditioningBridge

/-- Schur-complement Gram matrix `Σ⁻¹ = K G⁻¹ Kᵀ` for positive diagonal/spectral
primal metric weights `g : Fin n → ℝ`. -/
noncomputable def schurGram {m n : ℕ} (K : Fin m → Fin n → ℝ) (g : Fin n → ℝ)
    (a b : Fin m) : ℝ :=
  ∑ j : Fin n, K a j * K b j / g j

/-- Dual quadratic form `⟨y, K G⁻¹ Kᵀ y⟩` induced by the Schur metric. -/
noncomputable def schurQuad {m n : ℕ} (K : Fin m → Fin n → ℝ) (g : Fin n → ℝ)
    (y : Fin m → ℝ) : ℝ :=
  ∑ a : Fin m, ∑ b : Fin m, y a * schurGram K g a b * y b

/-- Primal quadratic form `‖x‖_G² = ∑ j, g j * (x j)²`. -/
noncomputable def primalMetricQuad {n : ℕ} (g : Fin n → ℝ) (x : Fin n → ℝ) : ℝ :=
  ∑ j : Fin n, g j * (x j) ^ 2

/-- Dual-primal constraint pairing `⟨y, K x⟩ = ∑ a, ∑ j, y a * K a j * x j`. -/
noncomputable def constraintPairing {m n : ℕ} (K : Fin m → Fin n → ℝ)
    (y : Fin m → ℝ) (x : Fin n → ℝ) : ℝ :=
  ∑ a : Fin m, ∑ j : Fin n, y a * K a j * x j

theorem schurGram_symm {m n : ℕ} (K : Fin m → Fin n → ℝ) (g : Fin n → ℝ)
    (a b : Fin m) :
    schurGram K g a b = schurGram K g b a := by
  unfold schurGram
  refine Finset.sum_congr rfl ?_
  intro j _
  ring

theorem schurQuad_eq_weighted_sum_sq {m n : ℕ} (K : Fin m → Fin n → ℝ)
    (g : Fin n → ℝ) (y : Fin m → ℝ) :
    schurQuad K g y = ∑ j : Fin n, (∑ a : Fin m, y a * K a j) ^ 2 / g j := by
  unfold schurQuad schurGram
  have hexp : ∀ a : Fin m,
      (∑ b : Fin m, y a * (∑ j : Fin n, K a j * K b j / g j) * y b) =
        ∑ j : Fin n, ∑ b : Fin m, y a * K a j * (y b * K b j) / g j := by
    intro a
    calc
      (∑ b : Fin m, y a * (∑ j : Fin n, K a j * K b j / g j) * y b)
        = ∑ b : Fin m, ∑ j : Fin n, y a * K a j * (y b * K b j) / g j := by
          refine Finset.sum_congr rfl ?_
          intro b _
          rw [Finset.mul_sum, Finset.sum_mul]
          refine Finset.sum_congr rfl ?_
          intro j _
          ring
      _ = ∑ j : Fin n, ∑ b : Fin m, y a * K a j * (y b * K b j) / g j :=
          Finset.sum_comm
  simp_rw [hexp]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl ?_
  intro j _
  rw [sq, Finset.sum_mul, div_eq_mul_inv, Finset.sum_mul]
  refine Finset.sum_congr rfl ?_
  intro a _
  rw [Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl ?_
  intro b _
  ring

theorem primalMetricQuad_nonneg {n : ℕ} {g : Fin n → ℝ} (hg : ∀ j, 0 < g j)
    (x : Fin n → ℝ) :
    0 ≤ primalMetricQuad g x := by
  unfold primalMetricQuad
  refine Finset.sum_nonneg ?_
  intro j _
  exact mul_nonneg (hg j).le (sq_nonneg (x j))

theorem schurQuad_nonneg {m n : ℕ} (K : Fin m → Fin n → ℝ) {g : Fin n → ℝ}
    (hg : ∀ j, 0 < g j) (y : Fin m → ℝ) :
    0 ≤ schurQuad K g y := by
  rw [schurQuad_eq_weighted_sum_sq]
  refine Finset.sum_nonneg ?_
  intro j _
  exact div_nonneg (sq_nonneg _) (hg j).le

theorem schurQuad_pos {m n : ℕ} (K : Fin m → Fin n → ℝ) {g : Fin n → ℝ}
    (hg : ∀ j, 0 < g j) (y : Fin m → ℝ)
    (hne : ∃ j : Fin n, ∑ a : Fin m, y a * K a j ≠ 0) :
    0 < schurQuad K g y := by
  rw [schurQuad_eq_weighted_sum_sq]
  obtain ⟨j₀, hj₀⟩ := hne
  refine Finset.sum_pos' ?_ ⟨j₀, Finset.mem_univ j₀, ?_⟩
  · intro j _
    exact div_nonneg (sq_nonneg _) (hg j).le
  · exact div_pos (sq_pos_of_ne_zero hj₀) (hg j₀)

private lemma constraintPairing_eq_sum_adjoint {m n : ℕ} (K : Fin m → Fin n → ℝ)
    (y : Fin m → ℝ) (x : Fin n → ℝ) :
    constraintPairing K y x = ∑ j : Fin n, (∑ a : Fin m, y a * K a j) * x j := by
  unfold constraintPairing
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl ?_
  intro j _
  rw [Finset.sum_mul]

/-- Exact dimensionless unit-norm bound `‖Σ^{1/2} K G^{-1/2}‖_op ≤ 1`:
`(⟨y, K x⟩)² ≤ ⟨y, K G⁻¹ Kᵀ y⟩ * ⟨x, G x⟩`. -/
theorem schurPreconditioned_cauchy_schwarz {m n : ℕ} (K : Fin m → Fin n → ℝ)
    {g : Fin n → ℝ} (hg : ∀ j, 0 < g j) (y : Fin m → ℝ) (x : Fin n → ℝ) :
    (constraintPairing K y x) ^ 2 ≤ schurQuad K g y * primalMetricQuad g x := by
  let u : Fin n → ℝ := fun j => (∑ a : Fin m, y a * K a j) / Real.sqrt (g j)
  let v : Fin n → ℝ := fun j => Real.sqrt (g j) * x j
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ u v
  have hpair : (∑ j : Fin n, u j * v j) = constraintPairing K y x := by
    rw [constraintPairing_eq_sum_adjoint]
    refine Finset.sum_congr rfl ?_
    intro j _
    have hs_ne : Real.sqrt (g j) ≠ 0 := (Real.sqrt_pos.mpr (hg j)).ne'
    dsimp only [u, v]
    field_simp [hs_ne]
  have hu : (∑ j : Fin n, u j ^ 2) = schurQuad K g y := by
    rw [schurQuad_eq_weighted_sum_sq]
    refine Finset.sum_congr rfl ?_
    intro j _
    have hsq : Real.sqrt (g j) ^ 2 = g j := Real.sq_sqrt (hg j).le
    dsimp only [u]
    rw [div_pow, hsq]
  have hv : (∑ j : Fin n, v j ^ 2) = primalMetricQuad g x := by
    unfold primalMetricQuad
    refine Finset.sum_congr rfl ?_
    intro j _
    have hsq : Real.sqrt (g j) ^ 2 = g j := Real.sq_sqrt (hg j).le
    dsimp only [v]
    rw [mul_pow, hsq]
  rw [hpair, hu, hv] at hcs
  exact hcs

/-- Sharpness witness (`‖Σ^{1/2} K G^{-1/2}‖_op = 1`): choosing
`x j = (Kᵀ y) j / g j` achieves exact equality in the Schur–Dikin Cauchy–Schwarz bound. -/
theorem schurPreconditioned_norm_sharp {m n : ℕ} (K : Fin m → Fin n → ℝ)
    {g : Fin n → ℝ} (hg : ∀ j, 0 < g j) (y : Fin m → ℝ) :
    let x : Fin n → ℝ := fun j => (∑ a : Fin m, y a * K a j) / g j
    constraintPairing K y x = schurQuad K g y ∧
      primalMetricQuad g x = schurQuad K g y ∧
      (constraintPairing K y x) ^ 2 = schurQuad K g y * primalMetricQuad g x := by
  intro x
  have h1 : constraintPairing K y x = schurQuad K g y := by
    rw [constraintPairing_eq_sum_adjoint, schurQuad_eq_weighted_sum_sq]
    refine Finset.sum_congr rfl ?_
    intro j _
    dsimp only [x]
    ring
  have h2 : primalMetricQuad g x = schurQuad K g y := by
    unfold primalMetricQuad
    rw [schurQuad_eq_weighted_sum_sq]
    refine Finset.sum_congr rfl ?_
    intro j _
    have hgj : g j ≠ 0 := (hg j).ne'
    dsimp only [x]
    field_simp [hgj]
  refine ⟨h1, h2, ?_⟩
  rw [h1, h2, sq]

/-- Constraint-row unit scaling transforms `schurGram` covariantly as `α a * α b`. -/
theorem schurGram_row_scale {m n : ℕ} (K : Fin m → Fin n → ℝ) (g : Fin n → ℝ)
    (α : Fin m → ℝ) (a b : Fin m) :
    schurGram (fun a' j => α a' * K a' j) g a b = α a * α b * schurGram K g a b := by
  unfold schurGram
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl ?_
  intro j _
  ring

/-- Physical-unit scaling invariance: rescaling constraints `K' a j = α a * K a j`
leaves both the Schur quadratic form and the dual pairing invariant under `y' a = y a / α a`. -/
theorem schurQuad_row_scale_invariance {m n : ℕ} (K : Fin m → Fin n → ℝ)
    (g : Fin n → ℝ) (α y : Fin m → ℝ) (hα : ∀ a, α a ≠ 0) (x : Fin n → ℝ) :
    schurQuad (fun a j => α a * K a j) g (fun a => y a / α a) = schurQuad K g y ∧
      constraintPairing (fun a j => α a * K a j) (fun a => y a / α a) x =
        constraintPairing K y x := by
  constructor
  · rw [schurQuad_eq_weighted_sum_sq, schurQuad_eq_weighted_sum_sq]
    refine Finset.sum_congr rfl ?_
    intro j _
    have hsum : (∑ a : Fin m, (y a / α a) * (α a * K a j)) = ∑ a : Fin m, y a * K a j := by
      refine Finset.sum_congr rfl ?_
      intro a _
      field_simp [hα a]
    rw [hsum]
  · unfold constraintPairing
    refine Finset.sum_congr rfl ?_
    intro a _
    refine Finset.sum_congr rfl ?_
    intro j _
    field_simp [hα a]

/-- Unit-free Chambolle–Pock PDHG stability margin (`τ * σ < 1`):
whenever `τ > 0`, `σ > 0`, `τ * σ ≤ 1`, and `g j > 0`,
`2 * |⟨y, K x⟩| ≤ (1 / τ) * ‖x‖_G² + (1 / σ) * ‖y‖_Σ²`,
with strict inequality whenever `τ * σ < 1` and both norms are positive. -/
theorem pdhg_preconditioned_step_margin {m n : ℕ} (K : Fin m → Fin n → ℝ)
    {g : Fin n → ℝ} (hg : ∀ j, 0 < g j) (y : Fin m → ℝ) (x : Fin n → ℝ)
    {τ σ : ℝ} (hτ : 0 < τ) (hσ : 0 < σ) (hstep : τ * σ ≤ 1) :
    2 * |constraintPairing K y x| ≤
      (1 / τ) * primalMetricQuad g x + (1 / σ) * schurQuad K g y := by
  set P := primalMetricQuad g x
  set D := schurQuad K g y
  have hP : 0 ≤ P := primalMetricQuad_nonneg hg x
  have hD : 0 ≤ D := schurQuad_nonneg K hg y
  have hcs : (constraintPairing K y x) ^ 2 ≤ D * P :=
    schurPreconditioned_cauchy_schwarz K hg y x
  have hPD_le : |constraintPairing K y x| ≤ Real.sqrt (D * P) := by
    rw [← Real.sqrt_sq_eq_abs]
    exact Real.sqrt_le_sqrt hcs
  have hamgm : 2 * Real.sqrt ((1 / σ) * D * ((1 / τ) * P)) ≤
      (1 / τ) * P + (1 / σ) * D := by
    have ha := sq_nonneg (Real.sqrt ((1 / τ) * P) - Real.sqrt ((1 / σ) * D))
    have hsq1 : Real.sqrt ((1 / τ) * P) ^ 2 = (1 / τ) * P :=
      Real.sq_sqrt (mul_nonneg (div_nonneg zero_le_one hτ.le) hP)
    have hsq2 : Real.sqrt ((1 / σ) * D) ^ 2 = (1 / σ) * D :=
      Real.sq_sqrt (mul_nonneg (div_nonneg zero_le_one hσ.le) hD)
    have hmul : Real.sqrt ((1 / σ) * D * ((1 / τ) * P)) =
        Real.sqrt ((1 / τ) * P) * Real.sqrt ((1 / σ) * D) := by
      rw [mul_comm ((1 / σ) * D) ((1 / τ) * P),
        Real.sqrt_mul (mul_nonneg (div_nonneg zero_le_one hτ.le) hP)]
    nlinarith [ha, hsq1, hsq2, hmul]
  have hinv_ge : 1 ≤ (1 / σ) * (1 / τ) := by
    have hτσ : 0 < τ * σ := mul_pos hτ hσ
    calc
      (1 : ℝ) = (τ * σ) / (τ * σ) := (div_self hτσ.ne').symm
      _ ≤ 1 / (τ * σ) := div_le_div_of_nonneg_right hstep hτσ.le
      _ = (1 / σ) * (1 / τ) := by
        field_simp [hτ.ne', hσ.ne']
  have hDP_le : D * P ≤ (1 / σ) * D * ((1 / τ) * P) := by
    calc
      D * P = 1 * (D * P) := (one_mul _).symm
      _ ≤ ((1 / σ) * (1 / τ)) * (D * P) :=
        mul_le_mul_of_nonneg_right hinv_ge (mul_nonneg hD hP)
      _ = (1 / σ) * D * ((1 / τ) * P) := by ring
  have hsqrt_le : Real.sqrt (D * P) ≤ Real.sqrt ((1 / σ) * D * ((1 / τ) * P)) :=
    Real.sqrt_le_sqrt hDP_le
  linarith

theorem pdhg_preconditioned_step_strict_margin {m n : ℕ} (K : Fin m → Fin n → ℝ)
    {g : Fin n → ℝ} (hg : ∀ j, 0 < g j) (y : Fin m → ℝ) (x : Fin n → ℝ)
    {τ σ : ℝ} (hτ : 0 < τ) (hσ : 0 < σ) (hstep : τ * σ < 1)
    (hP_pos : 0 < primalMetricQuad g x) (hD_pos : 0 < schurQuad K g y) :
    2 * |constraintPairing K y x| <
      (1 / τ) * primalMetricQuad g x + (1 / σ) * schurQuad K g y := by
  set P := primalMetricQuad g x
  set D := schurQuad K g y
  have hcs : (constraintPairing K y x) ^ 2 ≤ D * P :=
    schurPreconditioned_cauchy_schwarz K hg y x
  have hPD_le : |constraintPairing K y x| ≤ Real.sqrt (D * P) := by
    rw [← Real.sqrt_sq_eq_abs]
    exact Real.sqrt_le_sqrt hcs
  have hamgm : 2 * Real.sqrt ((1 / σ) * D * ((1 / τ) * P)) ≤
      (1 / τ) * P + (1 / σ) * D := by
    have ha := sq_nonneg (Real.sqrt ((1 / τ) * P) - Real.sqrt ((1 / σ) * D))
    have hsq1 : Real.sqrt ((1 / τ) * P) ^ 2 = (1 / τ) * P :=
      Real.sq_sqrt (mul_nonneg (div_nonneg zero_le_one hτ.le) hP_pos.le)
    have hsq2 : Real.sqrt ((1 / σ) * D) ^ 2 = (1 / σ) * D :=
      Real.sq_sqrt (mul_nonneg (div_nonneg zero_le_one hσ.le) hD_pos.le)
    have hmul : Real.sqrt ((1 / σ) * D * ((1 / τ) * P)) =
        Real.sqrt ((1 / τ) * P) * Real.sqrt ((1 / σ) * D) := by
      rw [mul_comm ((1 / σ) * D) ((1 / τ) * P),
        Real.sqrt_mul (mul_nonneg (div_nonneg zero_le_one hτ.le) hP_pos.le)]
    nlinarith [ha, hsq1, hsq2, hmul]
  have hinv_gt : 1 < (1 / σ) * (1 / τ) := by
    have hτσ : 0 < τ * σ := mul_pos hτ hσ
    calc
      (1 : ℝ) = (τ * σ) / (τ * σ) := (div_self hτσ.ne').symm
      _ < 1 / (τ * σ) := div_lt_div_of_pos_right hstep hτσ
      _ = (1 / σ) * (1 / τ) := by
        field_simp [hτ.ne', hσ.ne']
  have hDP_lt : D * P < (1 / σ) * D * ((1 / τ) * P) := by
    calc
      D * P = 1 * (D * P) := (one_mul _).symm
      _ < ((1 / σ) * (1 / τ)) * (D * P) :=
        mul_lt_mul_of_pos_right hinv_gt (mul_pos hD_pos hP_pos)
      _ = (1 / σ) * D * ((1 / τ) * P) := by ring
  have hsqrt_lt : Real.sqrt (D * P) < Real.sqrt ((1 / σ) * D * ((1 / τ) * P)) :=
    Real.sqrt_lt_sqrt (mul_nonneg hD_pos.le hP_pos.le) hDP_lt
  linarith

end InfoGeometry.Optimization.DikinSchurPreconditioningBridge
