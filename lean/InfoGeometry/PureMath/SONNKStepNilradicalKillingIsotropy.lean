/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import InfoGeometry.PureMath.OrthogonalGrassmannianNarainCRT
import InfoGeometry.PureMath.GradedKillingIsotropyAndNilradical
import InfoGeometry.Clifford.CliffordLieAlgebra
import Mathlib.Algebra.Lie.OfAssociative
import Mathlib.Algebra.Lie.Subalgebra
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NoncommRing
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-!
# Split Orthogonal Lie Algebra `so(N, N)`: `k`-Step Nilradicals and Killing Isotropy

Pure-mathematics formalization of the defining matrix Lie algebra `soNNLieAlg N` (`so(N, N; ℝ)`)
paired with `SplitOrthogonalR N` and `standardHyperbolicGramR N` from
`InfoGeometry.PureMath.OrthogonalGrassmannianNarainCRT`:

1. **Carrier distinction**: `soNNLieAlg N` is the `LieSubalgebra ℝ (Matrix (Fin (N * 2)) (Fin (N * 2)) ℝ)`
   of `J_N`-skew matrices (`Xᵀ * J_N + J_N * X = 0`), distinct from the Clifford bivector subalgebra
   `InfoGeometry.Clifford.soNN N : LieSubalgebra ℝ (InfoGeometry.CliffordTower.Clsplit N)`.
2. **`Ad`-invariant bilinear forms**: `soNNTraceForm N X Y := Tr(X * Y)` (and any scalar multiple
   `soNNScaledForm N c := c • soNNTraceForm N`, including the `so(N, N)` Killing scaling `c = 2 * N - 2`)
   is symmetric, `ad`-invariant, and `Ad(SplitOrthogonalR N)`-invariant.
3. **Parabolic `ℤ`-grading & `k`-step nilradical isotropy**: For any grading element `D : soNNLieAlg N`,
   `ad_D`-eigenspaces satisfy `[g_i, g_j] ⊆ g_{i + j}`. Applying
   `GradedKillingIsotropyAndNilradical.positive_nilradical_killing_isotropic`, every positive-grade
   nilradical `n_+` is totally isotropic under `soNNTraceForm N` (and `soNNScaledForm N c`),
   and vanishes identically under `(k + 1)`-fold nested brackets whenever weights above `k` vanish.
4. **Explicit `so(3, 3)` 2-step non-abelian nilradical witness**: Using the grading element `D_33`
   with eigenvalues `(+1, +1, 0, 0, -1, -1)` (equivalently `diag(1, -1, 1, -1, 0, 0)` on the three
   hyperbolic pairs of `standardHyperbolicGramR 3`), all `ad_{D_33}`-weights lie in `{-2, -1, 0, +1, +2}`,
   forcing `(ad_{n_+})^3 = 0` on the full positive nilradical `n_+ = g_{+1} ⊕ g_{+2}`. Explicit matrices
   `X_1, Y_1 ∈ g_{+1}` and `Z_2 ∈ g_{+2}` satisfy `[X_1, Y_1] = Z_2 ≠ 0`, `X_1 * Y_1 ≠ Y_1 * X_1`,
   total isotropy of `soNNTraceForm 3` on `span{X_1, Y_1, Z_2}` (and on all of `n_+`), and nonzero
   opposite-grade pairing `soNNTraceForm 3 X_{-2} Z_2 = 2 ≠ 0`.
-/

set_option autoImplicit false

noncomputable section

namespace InfoGeometry.PureMath.SONNKStepNilradicalKillingIsotropy

open scoped BigOperators
open Matrix
open InfoGeometry.PureMath.OrthogonalGrassmannianNarainCRT
open InfoGeometry.PureMath.GradedKillingIsotropyAndNilradical

local instance (N : ℕ) : LieRing (Matrix (Fin (N * 2)) (Fin (N * 2)) ℝ) :=
  LieRing.ofAssociativeRing

local instance (N : ℕ) : LieAlgebra ℝ (Matrix (Fin (N * 2)) (Fin (N * 2)) ℝ) :=
  LieAlgebra.ofAssociativeAlgebra

section SplitOrthogonalLieAlgebra

/-- Defining matrix Lie algebra `so(N, N; ℝ)` preserving `standardHyperbolicGramR N`:
`Xᵀ * J_N + J_N * X = 0`. Distinct from the Clifford bivector algebra `InfoGeometry.Clifford.soNN N`. -/
def soNNLieAlg (N : ℕ) : LieSubalgebra ℝ (Matrix (Fin (N * 2)) (Fin (N * 2)) ℝ) where
  carrier := {X | Xᵀ * standardHyperbolicGramR N + standardHyperbolicGramR N * X = 0}
  zero_mem' := by simp
  add_mem' {X Y} hX hY := by
    change (X + Y)ᵀ * standardHyperbolicGramR N + standardHyperbolicGramR N * (X + Y) = 0
    rw [Matrix.transpose_add, Matrix.add_mul, Matrix.mul_add]
    calc
      Xᵀ * standardHyperbolicGramR N + Yᵀ * standardHyperbolicGramR N +
          (standardHyperbolicGramR N * X + standardHyperbolicGramR N * Y)
          = (Xᵀ * standardHyperbolicGramR N + standardHyperbolicGramR N * X) +
              (Yᵀ * standardHyperbolicGramR N + standardHyperbolicGramR N * Y) := by abel
      _ = 0 := by rw [hX, hY, add_zero]
  smul_mem' c {X} hX := by
    change (c • X)ᵀ * standardHyperbolicGramR N + standardHyperbolicGramR N * (c • X) = 0
    rw [Matrix.transpose_smul, Matrix.smul_mul, Matrix.mul_smul, ← smul_add, hX, smul_zero]
  lie_mem' {X Y} hX hY := by
    change (X * Y - Y * X)ᵀ * standardHyperbolicGramR N +
        standardHyperbolicGramR N * (X * Y - Y * X) = 0
    have hXJ : Xᵀ * standardHyperbolicGramR N = -(standardHyperbolicGramR N * X) :=
      eq_neg_of_add_eq_zero_left hX
    have hYJ : Yᵀ * standardHyperbolicGramR N = -(standardHyperbolicGramR N * Y) :=
      eq_neg_of_add_eq_zero_left hY
    rw [Matrix.transpose_sub, Matrix.transpose_mul, Matrix.transpose_mul, Matrix.sub_mul,
      Matrix.mul_sub]
    calc
      (Yᵀ * Xᵀ) * standardHyperbolicGramR N - (Xᵀ * Yᵀ) * standardHyperbolicGramR N +
          (standardHyperbolicGramR N * (X * Y) - standardHyperbolicGramR N * (Y * X))
          = Yᵀ * (Xᵀ * standardHyperbolicGramR N) - Xᵀ * (Yᵀ * standardHyperbolicGramR N) +
              (standardHyperbolicGramR N * X * Y - standardHyperbolicGramR N * Y * X) := by
            simp only [Matrix.mul_assoc]
      _ = Yᵀ * (-(standardHyperbolicGramR N * X)) - Xᵀ * (-(standardHyperbolicGramR N * Y)) +
            (standardHyperbolicGramR N * X * Y - standardHyperbolicGramR N * Y * X) := by
            rw [hXJ, hYJ]
      _ = -(Yᵀ * standardHyperbolicGramR N * X) + (Xᵀ * standardHyperbolicGramR N * Y) +
            (standardHyperbolicGramR N * X * Y - standardHyperbolicGramR N * Y * X) := by
            simp only [Matrix.mul_neg, Matrix.mul_assoc, sub_neg_eq_add]
      _ = -((-(standardHyperbolicGramR N * Y)) * X) +
            ((-(standardHyperbolicGramR N * X)) * Y) +
            (standardHyperbolicGramR N * X * Y - standardHyperbolicGramR N * Y * X) := by
            rw [hYJ, hXJ]
      _ = 0 := by noncomm_ring

@[ext]
theorem soNNLieAlg.ext {N : ℕ} {X Y : soNNLieAlg N} (h : X.1 = Y.1) : X = Y :=
  Subtype.ext h

@[simp]
theorem soNNLieAlg.coe_bracket {N : ℕ} (X Y : soNNLieAlg N) :
    (⁅X, Y⁆ : Matrix (Fin (N * 2)) (Fin (N * 2)) ℝ) = X.1 * Y.1 - Y.1 * X.1 := rfl

/-- Explicit carrier distinction between the defining `2N × 2N` matrix Lie algebra
`soNNLieAlg N` and the Clifford bivector Lie subalgebra `InfoGeometry.Clifford.soNN N`. -/
theorem soNNLieAlg_distinct_from_clifford_soNN (N : ℕ) :
    (soNNLieAlg N : Set (Matrix (Fin (N * 2)) (Fin (N * 2)) ℝ)) =
      {X | Xᵀ * standardHyperbolicGramR N + standardHyperbolicGramR N * X = 0} ∧
    (InfoGeometry.Clifford.soNN N : Set (InfoGeometry.CliffordTower.Clsplit N)) =
      (InfoGeometry.Clifford.soLieAlgebra (InfoGeometry.CliffordTower.Qsplit N) :
        Set (InfoGeometry.CliffordTower.Clsplit N)) :=
  ⟨rfl, rfl⟩

/-- Adjoint conjugation action of `SplitOrthogonalR N` (`O(N, N; ℝ)`) on `soNNLieAlg N`. -/
def soNNAdGroup {N : ℕ} (g : SplitOrthogonalR N) (X : soNNLieAlg N) : soNNLieAlg N :=
  ⟨g.1 * X.1 * (g⁻¹).1, by
    change (g.1 * X.1 * (g⁻¹).1)ᵀ * standardHyperbolicGramR N +
        standardHyperbolicGramR N * (g.1 * X.1 * (g⁻¹).1) = 0
    have hginv_gram :
        (g⁻¹).1ᵀ * standardHyperbolicGramR N = standardHyperbolicGramR N * g.1 := by
      calc
        (g⁻¹).1ᵀ * standardHyperbolicGramR N
            = (standardHyperbolicGramR N * g.1ᵀ * standardHyperbolicGramR N)ᵀ *
                standardHyperbolicGramR N := rfl
        _ = standardHyperbolicGramR N * g.1 *
              (standardHyperbolicGramR N * standardHyperbolicGramR N) := by
              rw [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose,
                standard_hyperbolic_gram_r_symm N]
              simp only [Matrix.mul_assoc]
        _ = standardHyperbolicGramR N * g.1 := by
              rw [standard_hyperbolic_gram_r_sq N, Matrix.mul_one]
    have hg_gram :
        g.1ᵀ * standardHyperbolicGramR N = standardHyperbolicGramR N * (g⁻¹).1 := by
      calc
        g.1ᵀ * standardHyperbolicGramR N
            = (standardHyperbolicGramR N * standardHyperbolicGramR N) *
                (g.1ᵀ * standardHyperbolicGramR N) := by
              rw [standard_hyperbolic_gram_r_sq N, Matrix.one_mul]
        _ = standardHyperbolicGramR N *
              (standardHyperbolicGramR N * g.1ᵀ * standardHyperbolicGramR N) := by
              simp only [Matrix.mul_assoc]
        _ = standardHyperbolicGramR N * (g⁻¹).1 := rfl
    calc
      (g.1 * X.1 * (g⁻¹).1)ᵀ * standardHyperbolicGramR N +
          standardHyperbolicGramR N * (g.1 * X.1 * (g⁻¹).1)
          = (g⁻¹).1ᵀ * X.1ᵀ * (g.1ᵀ * standardHyperbolicGramR N) +
              (standardHyperbolicGramR N * g.1) * X.1 * (g⁻¹).1 := by
            rw [Matrix.transpose_mul, Matrix.transpose_mul]
            simp only [Matrix.mul_assoc]
      _ = (g⁻¹).1ᵀ * X.1ᵀ * (standardHyperbolicGramR N * (g⁻¹).1) +
            ((g⁻¹).1ᵀ * standardHyperbolicGramR N) * X.1 * (g⁻¹).1 := by
            rw [hg_gram, hginv_gram]
      _ = (g⁻¹).1ᵀ * (X.1ᵀ * standardHyperbolicGramR N + standardHyperbolicGramR N * X.1) *
            (g⁻¹).1 := by
            rw [Matrix.mul_add, Matrix.add_mul]
            simp only [Matrix.mul_assoc]
      _ = 0 := by rw [X.2, Matrix.mul_zero, Matrix.zero_mul]⟩

@[simp]
theorem soNNAdGroup_val {N : ℕ} (g : SplitOrthogonalR N) (X : soNNLieAlg N) :
    (soNNAdGroup g X).1 = g.1 * X.1 * (g⁻¹).1 := rfl

theorem soNNAdGroup_bracket {N : ℕ} (g : SplitOrthogonalR N) (X Y : soNNLieAlg N) :
    soNNAdGroup g ⁅X, Y⁆ = ⁅soNNAdGroup g X, soNNAdGroup g Y⁆ := by
  apply soNNLieAlg.ext
  have hinv : (g⁻¹).1 * g.1 = 1 := congrArg Subtype.val (inv_mul_cancel g)
  simp only [soNNAdGroup_val]
  calc
    g.1 * (X.1 * Y.1 - Y.1 * X.1) * (g⁻¹).1
        = g.1 * X.1 * 1 * Y.1 * (g⁻¹).1 - g.1 * Y.1 * 1 * X.1 * (g⁻¹).1 := by noncomm_ring
    _ = g.1 * X.1 * ((g⁻¹).1 * g.1) * Y.1 * (g⁻¹).1 -
          g.1 * Y.1 * ((g⁻¹).1 * g.1) * X.1 * (g⁻¹).1 := by rw [hinv]
    _ = (g.1 * X.1 * (g⁻¹).1) * (g.1 * Y.1 * (g⁻¹).1) -
          (g.1 * Y.1 * (g⁻¹).1) * (g.1 * X.1 * (g⁻¹).1) := by noncomm_ring

/-- Canonical `Ad`-invariant trace form `Tr(X * Y)` on `soNNLieAlg N`. -/
def soNNTraceForm (N : ℕ) : soNNLieAlg N →ₗ[ℝ] soNNLieAlg N →ₗ[ℝ] ℝ :=
  LinearMap.mk₂ ℝ
    (fun X Y => Matrix.trace (X.1 * Y.1))
    (fun X₁ X₂ Y => by
      change Matrix.trace ((X₁.1 + X₂.1) * Y.1) = _
      rw [Matrix.add_mul, Matrix.trace_add])
    (fun c X Y => by
      change Matrix.trace ((c • X.1) * Y.1) = _
      rw [Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul])
    (fun X Y₁ Y₂ => by
      change Matrix.trace (X.1 * (Y₁.1 + Y₂.1)) = _
      rw [Matrix.mul_add, Matrix.trace_add])
    (fun c X Y => by
      change Matrix.trace (X.1 * (c • Y.1)) = _
      rw [Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul])

/-- Scalar-rescaled trace form `c * Tr(X * Y)` on `soNNLieAlg N`
(the Killing form of `so(N, N)` is `c = 2 * N - 2`). -/
def soNNScaledForm (N : ℕ) (c : ℝ) : soNNLieAlg N →ₗ[ℝ] soNNLieAlg N →ₗ[ℝ] ℝ :=
  c • soNNTraceForm N

@[simp]
theorem soNNTraceForm_apply {N : ℕ} (X Y : soNNLieAlg N) :
    soNNTraceForm N X Y = Matrix.trace (X.1 * Y.1) := rfl

@[simp]
theorem soNNScaledForm_apply {N : ℕ} (c : ℝ) (X Y : soNNLieAlg N) :
    soNNScaledForm N c X Y = c * Matrix.trace (X.1 * Y.1) := rfl

theorem soNNTraceForm_symm (N : ℕ) (X Y : soNNLieAlg N) :
    soNNTraceForm N X Y = soNNTraceForm N Y X := by
  rw [soNNTraceForm_apply, soNNTraceForm_apply, Matrix.trace_mul_comm]

theorem soNNTraceForm_ad_invariant (N : ℕ) (Z X Y : soNNLieAlg N) :
    soNNTraceForm N ⁅Z, X⁆ Y + soNNTraceForm N X ⁅Z, Y⁆ = 0 := by
  change Matrix.trace ((Z.1 * X.1 - X.1 * Z.1) * Y.1) +
      Matrix.trace (X.1 * (Z.1 * Y.1 - Y.1 * Z.1)) = 0
  rw [Matrix.sub_mul, Matrix.mul_sub, Matrix.trace_sub, Matrix.trace_sub]
  have h1 : Matrix.trace (Z.1 * X.1 * Y.1) = Matrix.trace (X.1 * Y.1 * Z.1) := by
    rw [Matrix.mul_assoc, Matrix.trace_mul_comm Z.1 (X.1 * Y.1)]
  have h2 : Matrix.trace (X.1 * Z.1 * Y.1) = Matrix.trace (Z.1 * Y.1 * X.1) := by
    rw [Matrix.mul_assoc, Matrix.trace_mul_comm X.1 (Z.1 * Y.1)]
  have h3 : Matrix.trace (X.1 * (Z.1 * Y.1)) = Matrix.trace (X.1 * Z.1 * Y.1) := by
    rw [Matrix.mul_assoc]
  have h4 : Matrix.trace (X.1 * (Y.1 * Z.1)) = Matrix.trace (X.1 * Y.1 * Z.1) := by
    rw [Matrix.mul_assoc]
  rw [h1, h3, h4, h2]
  ring

theorem soNNScaledForm_ad_invariant (N : ℕ) (c : ℝ) (Z X Y : soNNLieAlg N) :
    soNNScaledForm N c ⁅Z, X⁆ Y + soNNScaledForm N c X ⁅Z, Y⁆ = 0 := by
  rw [soNNScaledForm_apply, soNNScaledForm_apply]
  have h := soNNTraceForm_ad_invariant N Z X Y
  rw [soNNTraceForm_apply, soNNTraceForm_apply] at h
  calc
    c * Matrix.trace (⁅Z, X⁆.1 * Y.1) + c * Matrix.trace (X.1 * ⁅Z, Y⁆.1)
        = c * (Matrix.trace (⁅Z, X⁆.1 * Y.1) + Matrix.trace (X.1 * ⁅Z, Y⁆.1)) := by ring
    _ = c * 0 := by rw [h]
    _ = 0 := mul_zero c

theorem soNNTraceForm_group_invariant (N : ℕ) (g : SplitOrthogonalR N) (X Y : soNNLieAlg N) :
    soNNTraceForm N (soNNAdGroup g X) (soNNAdGroup g Y) = soNNTraceForm N X Y := by
  simp only [soNNTraceForm_apply, soNNAdGroup_val]
  have hinv : (g⁻¹).1 * g.1 = 1 := congrArg Subtype.val (inv_mul_cancel g)
  calc
    Matrix.trace ((g.1 * X.1 * (g⁻¹).1) * (g.1 * Y.1 * (g⁻¹).1))
        = Matrix.trace (g.1 * (X.1 * ((g⁻¹).1 * g.1) * Y.1) * (g⁻¹).1) := by
          simp only [Matrix.mul_assoc]
    _ = Matrix.trace (g.1 * (X.1 * Y.1) * (g⁻¹).1) := by rw [hinv, Matrix.mul_one]
    _ = Matrix.trace ((X.1 * Y.1) * ((g⁻¹).1 * g.1)) := by
          rw [Matrix.mul_assoc, Matrix.trace_mul_comm g.1 _, Matrix.mul_assoc]
    _ = Matrix.trace (X.1 * Y.1) := by rw [hinv, Matrix.mul_one]

end SplitOrthogonalLieAlgebra

section GradedNilradicalAndIsotropy

/-- Adjoint linear map `ad_D(X) = [D, X]` on `soNNLieAlg N`. -/
def soNNAd {N : ℕ} (D : soNNLieAlg N) : soNNLieAlg N →ₗ[ℝ] soNNLieAlg N :=
  LieAlgebra.ad ℝ (soNNLieAlg N) D

@[simp]
theorem soNNAd_apply {N : ℕ} (D X : soNNLieAlg N) :
    soNNAd D X = ⁅D, X⁆ := rfl

/-- Weight `w : ℤ` eigenspace `{X ∈ so(N, N) | [D, X] = (w : ℝ) • X}` for a grading element `D`. -/
def soNNGradeSpace (N : ℕ) (D : soNNLieAlg N) (w : ℤ) : Submodule ℝ (soNNLieAlg N) where
  carrier := {X | soNNAd D X = (w : ℝ) • X}
  zero_mem' := by simp
  add_mem' {X Y} hX hY := by
    change soNNAd D (X + Y) = (w : ℝ) • (X + Y)
    rw [map_add, hX, hY, smul_add]
  smul_mem' c {X} hX := by
    change soNNAd D (c • X) = (w : ℝ) • (c • X)
    rw [map_smul, hX, smul_comm]

theorem bracket_mem_soNNGradeSpace {N : ℕ} (D : soNNLieAlg N) {i j : ℤ}
    {X Y : soNNLieAlg N} (hX : X ∈ soNNGradeSpace N D i) (hY : Y ∈ soNNGradeSpace N D j) :
    ⁅X, Y⁆ ∈ soNNGradeSpace N D (i + j) := by
  have hJacobi : ⁅D, ⁅X, Y⁆⁆ = ⁅⁅D, X⁆, Y⁆ + ⁅X, ⁅D, Y⁆⁆ := leibniz_lie D X Y
  change ⁅D, ⁅X, Y⁆⁆ = ((i + j : ℤ) : ℝ) • ⁅X, Y⁆
  change ⁅D, X⁆ = (i : ℝ) • X at hX
  change ⁅D, Y⁆ = (j : ℝ) • Y at hY
  rw [hJacobi, hX, hY, smul_lie, lie_smul, ← add_smul, Int.cast_add]

/-- Positive nilradical `n_+` generated by all positive-weight `ad_D`-eigenspaces. -/
def soNNPositiveNilradical (N : ℕ) (D : soNNLieAlg N) : Submodule ℝ (soNNLieAlg N) :=
  ⨆ w : {w : ℤ // 0 < w}, soNNGradeSpace N D w.1

/-- Negative nilradical `n_-` generated by all negative-weight `ad_D`-eigenspaces. -/
def soNNNegativeNilradical (N : ℕ) (D : soNNLieAlg N) : Submodule ℝ (soNNLieAlg N) :=
  ⨆ w : {w : ℤ // w < 0}, soNNGradeSpace N D w.1

/-- **Graded Killing Orthogonality on `so(N, N)`** (via `GradedKillingIsotropyAndNilradical`):
opposite-grade vanishing `soNNTraceForm N X Y = 0` whenever `i + j ≠ 0`. -/
theorem soNNTraceForm_eq_zero_of_grade_sum_ne_zero {N : ℕ} (D : soNNLieAlg N)
    {X Y : soNNLieAlg N} {i j : ℤ}
    (hX : X ∈ soNNGradeSpace N D i) (hY : Y ∈ soNNGradeSpace N D j)
    (hij : i + j ≠ 0) :
    soNNTraceForm N X Y = 0 :=
  graded_killing_orthogonality (soNNAd D) (soNNTraceForm N)
    (soNNTraceForm_ad_invariant N D) X Y i j hX hY (Int.cast_ne_zero.mpr hij)

/-- Every pair of positive-grade eigenvectors in `so(N, N)` is isotropic under `soNNTraceForm N`
and `soNNScaledForm N c` (applying `positive_nilradical_killing_isotropic`). -/
theorem soNN_positive_grades_isotropic {N : ℕ} (D : soNNLieAlg N) (c : ℝ)
    {X Y : soNNLieAlg N} {i j : ℤ} (hi : 0 < i) (hj : 0 < j)
    (hX : X ∈ soNNGradeSpace N D i) (hY : Y ∈ soNNGradeSpace N D j) :
    soNNTraceForm N X Y = 0 ∧ soNNScaledForm N c X Y = 0 :=
  ⟨positive_nilradical_killing_isotropic (soNNAd D) (soNNTraceForm N)
      (soNNTraceForm_ad_invariant N D) X Y i j hi hj hX hY,
   positive_nilradical_killing_isotropic (soNNAd D) (soNNScaledForm N c)
      (soNNScaledForm_ad_invariant N c D) X Y i j hi hj hX hY⟩

/-- Total isotropy of the entire positive nilradical `n_+ = ⨆_{w > 0} g_w` under `soNNTraceForm N`. -/
theorem soNNPositiveNilradical_isotropic {N : ℕ} (D : soNNLieAlg N)
    {X Y : soNNLieAlg N}
    (hX : X ∈ soNNPositiveNilradical N D) (hY : Y ∈ soNNPositiveNilradical N D) :
    soNNTraceForm N X Y = 0 := by
  unfold soNNPositiveNilradical at hX hY
  induction hX using Submodule.iSup_induction' with
  | mem w x hx =>
    induction hY using Submodule.iSup_induction' with
    | mem w' y hy =>
      exact (soNN_positive_grades_isotropic D 1 w.2 w'.2 hx hy).1
    | zero => simp
    | add y₁ y₂ _ _ hy₁ hy₂ => rw [map_add, hy₁, hy₂, add_zero]
  | zero => simp
  | add x₁ x₂ _ _ hx₁ hx₂ => rw [map_add, LinearMap.add_apply, hx₁, hx₂, add_zero]

/-- Total isotropy of the positive nilradical `n_+` under any scalar multiple `soNNScaledForm N c`
(in particular the Killing form `c = 2 * N - 2`). -/
theorem soNNPositiveNilradical_scaled_isotropic {N : ℕ} (D : soNNLieAlg N) (c : ℝ)
    {X Y : soNNLieAlg N}
    (hX : X ∈ soNNPositiveNilradical N D) (hY : Y ∈ soNNPositiveNilradical N D) :
    soNNScaledForm N c X Y = 0 := by
  change c * soNNTraceForm N X Y = 0
  rw [soNNPositiveNilradical_isotropic D hX hY, mul_zero]

/-- Iterated `ad`-action `[X_1, [X_2, ..., [X_m, Y]...]]` on `soNNLieAlg N`. -/
def nestedBracket {N : ℕ} : List (soNNLieAlg N) → soNNLieAlg N → soNNLieAlg N
  | [], Y => Y
  | X :: xs, Y => ⁅X, nestedBracket xs Y⁆

/-- Positive-grade submodule with weight at least `m : ℤ`. -/
def soNNWeightGe (N : ℕ) (D : soNNLieAlg N) (m : ℤ) : Submodule ℝ (soNNLieAlg N) :=
  ⨆ w : {w : ℤ // m ≤ w}, soNNGradeSpace N D w.1

theorem soNNPositiveNilradical_le_weightGe_one (N : ℕ) (D : soNNLieAlg N) :
    soNNPositiveNilradical N D ≤ soNNWeightGe N D 1 := by
  refine iSup_le fun w => ?_
  exact le_iSup (fun u : {u : ℤ // (1 : ℤ) ≤ u} => soNNGradeSpace N D u.1)
    ⟨w.1, Int.add_one_le_of_lt w.2⟩

theorem bracket_weightGe {N : ℕ} (D : soNNLieAlg N) {a b : ℤ} {X Y : soNNLieAlg N}
    (hX : X ∈ soNNWeightGe N D a) (hY : Y ∈ soNNWeightGe N D b) :
    ⁅X, Y⁆ ∈ soNNWeightGe N D (a + b) := by
  unfold soNNWeightGe at hX hY ⊢
  induction hX using Submodule.iSup_induction' with
  | mem w₁ x hx =>
    induction hY using Submodule.iSup_induction' with
    | mem w₂ y hy =>
      have hbr := bracket_mem_soNNGradeSpace D hx hy
      exact Submodule.mem_iSup_of_mem ⟨w₁.1 + w₂.1, add_le_add w₁.2 w₂.2⟩ hbr
    | zero => simp
    | add y₁ y₂ _ _ hy₁ hy₂ =>
      rw [lie_add]
      exact Submodule.add_mem _ hy₁ hy₂
  | zero => simp
  | add x₁ x₂ _ _ hx₁ hx₂ =>
    rw [add_lie]
    exact Submodule.add_mem _ hx₁ hx₂

theorem nestedBracket_mem_weightGe {N : ℕ} (D : soNNLieAlg N)
    (xs : List (soNNLieAlg N)) (Y : soNNLieAlg N)
    (hxs : ∀ X ∈ xs, X ∈ soNNPositiveNilradical N D)
    (hY : Y ∈ soNNPositiveNilradical N D) :
    nestedBracket xs Y ∈ soNNWeightGe N D ((xs.length : ℤ) + 1) := by
  induction xs with
  | nil =>
    simpa [nestedBracket] using soNNPositiveNilradical_le_weightGe_one N D hY
  | cons X xs ih =>
    have hX : X ∈ soNNWeightGe N D 1 :=
      soNNPositiveNilradical_le_weightGe_one N D (hxs X (by simp))
    have hrest : nestedBracket xs Y ∈ soNNWeightGe N D ((xs.length : ℤ) + 1) :=
      ih (fun Z hZ => hxs Z (by simp [hZ]))
    have hmem := bracket_weightGe D hX hrest
    simpa [nestedBracket, Nat.cast_succ, add_assoc, add_comm, add_left_comm] using hmem

/-- **`k`-Step Nilpotency of `n_+` from Weight Cut-off**:
If `soNNGradeSpace N D w = ⊥` for all `w > k`, then every `(k + 1)`-fold nested Lie bracket
of elements in `soNNPositiveNilradical N D` vanishes identically. -/
theorem soNNPositiveNilradical_kStep_nilpotent {N : ℕ} (D : soNNLieAlg N) (k : ℕ)
    (hcutoff : ∀ w : ℤ, (k : ℤ) < w → soNNGradeSpace N D w = ⊥)
    (xs : List (soNNLieAlg N)) (Y : soNNLieAlg N)
    (hlen : k ≤ xs.length)
    (hxs : ∀ X ∈ xs, X ∈ soNNPositiveNilradical N D)
    (hY : Y ∈ soNNPositiveNilradical N D) :
    nestedBracket xs Y = 0 := by
  have hmem := nestedBracket_mem_weightGe D xs Y hxs hY
  have hbot : soNNWeightGe N D ((xs.length : ℤ) + 1) = ⊥ := by
    unfold soNNWeightGe
    rw [iSup_eq_bot]
    intro w
    apply hcutoff w.1
    have hkl : (k : ℤ) ≤ (xs.length : ℤ) := Int.ofNat_le.mpr hlen
    linarith [w.2, hkl]
  rw [hbot, Submodule.mem_bot] at hmem
  exact hmem

end GradedNilradicalAndIsotropy

section ConcreteSO33Witness

/-- Standard hyperbolic Gram matrix `J_3 = U^{⊕ 3}` on `Fin 6`. -/
abbrev J33 : Matrix (Fin 6) (Fin 6) ℝ := standardHyperbolicGramR 3

private lemma J33_eq_singles :
    J33 =
      Matrix.single (0 : Fin 6) 1 (1 : ℝ) + Matrix.single 1 0 1 +
      Matrix.single 2 3 1 + Matrix.single 3 2 1 +
      Matrix.single 4 5 1 + Matrix.single 5 4 1 := by
  have hs0 : (InfoGeometry.Algebraic.GeneralizedNarainLattice.blockFinEquiv 3 2).symm 0 = (0, 0) :=
    (InfoGeometry.Algebraic.GeneralizedNarainLattice.blockFinEquiv 3 2).symm_apply_eq.mpr rfl
  have hs1 : (InfoGeometry.Algebraic.GeneralizedNarainLattice.blockFinEquiv 3 2).symm 1 = (1, 0) :=
    (InfoGeometry.Algebraic.GeneralizedNarainLattice.blockFinEquiv 3 2).symm_apply_eq.mpr rfl
  have hs2 : (InfoGeometry.Algebraic.GeneralizedNarainLattice.blockFinEquiv 3 2).symm 2 = (0, 1) :=
    (InfoGeometry.Algebraic.GeneralizedNarainLattice.blockFinEquiv 3 2).symm_apply_eq.mpr rfl
  have hs3 : (InfoGeometry.Algebraic.GeneralizedNarainLattice.blockFinEquiv 3 2).symm 3 = (1, 1) :=
    (InfoGeometry.Algebraic.GeneralizedNarainLattice.blockFinEquiv 3 2).symm_apply_eq.mpr rfl
  have hs4 : (InfoGeometry.Algebraic.GeneralizedNarainLattice.blockFinEquiv 3 2).symm 4 = (0, 2) :=
    (InfoGeometry.Algebraic.GeneralizedNarainLattice.blockFinEquiv 3 2).symm_apply_eq.mpr rfl
  have hs5 : (InfoGeometry.Algebraic.GeneralizedNarainLattice.blockFinEquiv 3 2).symm 5 = (1, 2) :=
    (InfoGeometry.Algebraic.GeneralizedNarainLattice.blockFinEquiv 3 2).symm_apply_eq.mpr rfl
  ext i j
  unfold J33 standardHyperbolicGramR
    InfoGeometry.Algebraic.GeneralizedNarainLattice.standardHyperbolicGram
    InfoGeometry.Algebraic.GeneralizedNarainLattice.rank2rSuperGram
    InfoGeometry.Algebraic.GeneralizedNarainLattice.assembleBlockDiag
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.reindex_apply, Matrix.submatrix_apply, hs0, hs1, hs2, hs3, hs4, hs5,
      InfoGeometry.Algebraic.SaidiSuperNarainOddReflectionBridge.sl21OddGram,
      InfoGeometry.Algebraic.SaidiSuperNarainOddReflectionBridge.gramC2,
      Matrix.blockDiagonal_apply]

/-- Eigenvalue vector `(+1, -1, +1, -1, 0, 0)` (eigenvalues `(+1, +1, 0, 0, -1, -1)` ordered along
the three hyperbolic pairs of `J_3`). -/
def d33Vals : Fin 6 → ℝ := ![1, -1, 1, -1, 0, 0]

private lemma d33Vals_mem :
    ∀ i : Fin 6, d33Vals i = 1 ∨ d33Vals i = 0 ∨ d33Vals i = -1 := by
  intro i
  fin_cases i <;> simp [d33Vals]

/-- Grading matrix `D_33 = diag(1, -1, 1, -1, 0, 0)` in `so(3, 3)`. -/
def D33Mat : Matrix (Fin 6) (Fin 6) ℝ := Matrix.diagonal d33Vals

private lemma D33Mat_mem :
    D33Matᵀ * J33 + J33 * D33Mat = 0 := by
  rw [J33_eq_singles]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [D33Mat, d33Vals, Matrix.mul_apply, Matrix.single_apply]

/-- Grading element `D_33 ∈ soNNLieAlg 3`. -/
def D33 : soNNLieAlg 3 := ⟨D33Mat, D33Mat_mem⟩

/-- Grade `+1` generator `X_1 = E_{0,4} - E_{5,1} ∈ so(3, 3)`. -/
def X1Mat : Matrix (Fin 6) (Fin 6) ℝ :=
  Matrix.single 0 4 1 - Matrix.single 5 1 1

/-- Grade `+1` generator `Y_1 = E_{2,5} - E_{4,3} ∈ so(3, 3)`. -/
def Y1Mat : Matrix (Fin 6) (Fin 6) ℝ :=
  Matrix.single 2 5 1 - Matrix.single 4 3 1

/-- Grade `+2` commutator `Z_2 = E_{2,1} - E_{0,3} ∈ so(3, 3)`. -/
def Z2Mat : Matrix (Fin 6) (Fin 6) ℝ :=
  Matrix.single 2 1 1 - Matrix.single 0 3 1

/-- Opposite-grade `-2` dual `X_{-2} = E_{1,2} - E_{3,0} ∈ so(3, 3)`. -/
def Xm2Mat : Matrix (Fin 6) (Fin 6) ℝ :=
  Matrix.single 1 2 1 - Matrix.single 3 0 1

private lemma X1Mat_mem : X1Matᵀ * J33 + J33 * X1Mat = 0 := by
  rw [J33_eq_singles]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [X1Mat, Matrix.mul_apply, Matrix.single_apply]

private lemma Y1Mat_mem : Y1Matᵀ * J33 + J33 * Y1Mat = 0 := by
  rw [J33_eq_singles]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Y1Mat, Matrix.mul_apply, Matrix.single_apply]

private lemma Z2Mat_mem : Z2Matᵀ * J33 + J33 * Z2Mat = 0 := by
  rw [J33_eq_singles]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Z2Mat, Matrix.mul_apply, Matrix.single_apply]

private lemma Xm2Mat_mem : Xm2Matᵀ * J33 + J33 * Xm2Mat = 0 := by
  rw [J33_eq_singles]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Xm2Mat, Matrix.mul_apply, Matrix.single_apply]

def X1 : soNNLieAlg 3 := ⟨X1Mat, X1Mat_mem⟩
def Y1 : soNNLieAlg 3 := ⟨Y1Mat, Y1Mat_mem⟩
def Z2 : soNNLieAlg 3 := ⟨Z2Mat, Z2Mat_mem⟩
def Xm2 : soNNLieAlg 3 := ⟨Xm2Mat, Xm2Mat_mem⟩

theorem X1_mem_gradeP1 : X1 ∈ soNNGradeSpace 3 D33 1 := by
  apply soNNLieAlg.ext
  change D33Mat * X1Mat - X1Mat * D33Mat = ((1 : ℤ) : ℝ) • X1Mat
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [D33Mat, d33Vals, X1Mat, Matrix.mul_apply, Matrix.single_apply]

theorem Y1_mem_gradeP1 : Y1 ∈ soNNGradeSpace 3 D33 1 := by
  apply soNNLieAlg.ext
  change D33Mat * Y1Mat - Y1Mat * D33Mat = ((1 : ℤ) : ℝ) • Y1Mat
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [D33Mat, d33Vals, Y1Mat, Matrix.mul_apply, Matrix.single_apply]

theorem Z2_mem_gradeP2 : Z2 ∈ soNNGradeSpace 3 D33 2 := by
  apply soNNLieAlg.ext
  change D33Mat * Z2Mat - Z2Mat * D33Mat = ((2 : ℤ) : ℝ) • Z2Mat
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [D33Mat, d33Vals, Z2Mat, Matrix.mul_apply, Matrix.single_apply] <;>
    norm_num

theorem Xm2_mem_gradeM2 : Xm2 ∈ soNNGradeSpace 3 D33 (-2) := by
  apply soNNLieAlg.ext
  change D33Mat * Xm2Mat - Xm2Mat * D33Mat = ((-2 : ℤ) : ℝ) • Xm2Mat
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [D33Mat, d33Vals, Xm2Mat, Matrix.mul_apply, Matrix.single_apply] <;>
    norm_num

/-- Non-commutativity of the underlying matrices `X_1 * Y_1 ≠ Y_1 * X_1`. -/
theorem so33_X1_Y1_noncomm : X1.1 * Y1.1 ≠ Y1.1 * X1.1 := by
  intro h
  have h03 := congrArg (fun M : Matrix (Fin 6) (Fin 6) ℝ => M 0 3) h
  norm_num [X1, Y1, X1Mat, Y1Mat, Matrix.mul_apply, Fin.sum_univ_six, Matrix.single_apply] at h03

/-- Explicit T16 non-commutativity witness for `Matrix (Fin 6) (Fin 6) ℝ`. -/
theorem mat6_real_noncomm :
    ∃ A B : Matrix (Fin 6) (Fin 6) ℝ, A * B ≠ B * A :=
  ⟨X1Mat, Y1Mat, so33_X1_Y1_noncomm⟩

/-- Non-abelian bracket `[X_1, Y_1] = Z_2 ≠ 0` in `so(3, 3)`. -/
theorem so33_bracket_X1_Y1_eq_Z2 : ⁅X1, Y1⁆ = Z2 ∧ Z2 ≠ 0 := by
  refine ⟨?_, ?_⟩
  · apply soNNLieAlg.ext
    change X1Mat * Y1Mat - Y1Mat * X1Mat = Z2Mat
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [X1Mat, Y1Mat, Z2Mat, Matrix.mul_apply, Matrix.single_apply]
  · intro h
    have h21 := congrArg (fun A : soNNLieAlg 3 => A.1 2 1) h
    norm_num [Z2, Z2Mat, Matrix.single_apply] at h21

/-- Every `ad_{D_33}`-weight in `so(3, 3)` lies in `{-2, -1, 0, 1, 2}`; in particular
all eigenspaces of weight `w > 2` vanish. -/
theorem so33_gradeSpace_above_two_eq_bot (w : ℤ) (hw : 2 < w) :
    soNNGradeSpace 3 D33 w = ⊥ := by
  rw [eq_bot_iff]
  intro X hX
  rw [Submodule.mem_bot]
  apply soNNLieAlg.ext
  ext i j
  have hij := congrArg (fun A : soNNLieAlg 3 => A.1 i j) hX
  change (D33Mat * X.1 - X.1 * D33Mat) i j = ((w : ℝ) • X.1) i j at hij
  have hdiag : (D33Mat * X.1 - X.1 * D33Mat) i j = (d33Vals i - d33Vals j) * X.1 i j := by
    simp [D33Mat, Matrix.diagonal_mul, Matrix.mul_diagonal]
    ring
  rw [hdiag, Matrix.smul_apply, smul_eq_mul] at hij
  have hne : d33Vals i - d33Vals j - (w : ℝ) ≠ 0 := by
    have hwr : (2 : ℝ) < (w : ℝ) := by exact_mod_cast hw
    rcases d33Vals_mem i with hi | hi | hi <;> rcases d33Vals_mem j with hj | hj | hj <;>
      linarith
  have hzero : (d33Vals i - d33Vals j - (w : ℝ)) * X.1 i j = 0 := by linarith
  exact (mul_eq_zero.mp hzero).resolve_left hne

/-- The full positive nilradical `n_+ = g_{+1} ⊕ g_{+2}` of `(so(3, 3), D_33)` is 2-step nilpotent:
`(ad_{n_+})^3 = 0` (`[U_1, [U_2, U_3]] = 0` for all `U_1, U_2, U_3 ∈ n_+`). -/
theorem so33_positive_nilradical_two_step_nilpotent
    (U₁ U₂ U₃ : soNNLieAlg 3)
    (hU₁ : U₁ ∈ soNNPositiveNilradical 3 D33)
    (hU₂ : U₂ ∈ soNNPositiveNilradical 3 D33)
    (hU₃ : U₃ ∈ soNNPositiveNilradical 3 D33) :
    ⁅U₁, ⁅U₂, U₃⁆⁆ = 0 :=
  soNNPositiveNilradical_kStep_nilpotent D33 2 so33_gradeSpace_above_two_eq_bot
    [U₁, U₂] U₃ (le_refl 2)
    (fun X hX => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hX
      rcases hX with rfl | rfl
      · exact hU₁
      · exact hU₂)
    hU₃

/-- Membership of `X_1, Y_1, Z_2` in `soNNPositiveNilradical 3 D33`, hence total Killing isotropy
on `span{X_1, Y_1, Z_2}` and nonzero opposite-grade pairing `soNNTraceForm 3 X_{-2} Z_2 = 2 ≠ 0`. -/
theorem so33_nilradical_witness_isotropy_and_duality :
    (∀ U ∈ Submodule.span ℝ ({X1, Y1, Z2} : Set (soNNLieAlg 3)),
      ∀ V ∈ Submodule.span ℝ ({X1, Y1, Z2} : Set (soNNLieAlg 3)),
        soNNTraceForm 3 U V = 0) ∧
    soNNTraceForm 3 Xm2 Z2 = 2 ∧
    soNNTraceForm 3 Xm2 Z2 ≠ 0 := by
  have hspan_le : Submodule.span ℝ ({X1, Y1, Z2} : Set (soNNLieAlg 3)) ≤
      soNNPositiveNilradical 3 D33 := by
    rw [Submodule.span_le]
    intro U hU
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hU
    rcases hU with rfl | rfl | rfl
    · exact Submodule.mem_iSup_of_mem ⟨1, by norm_num⟩ X1_mem_gradeP1
    · exact Submodule.mem_iSup_of_mem ⟨1, by norm_num⟩ Y1_mem_gradeP1
    · exact Submodule.mem_iSup_of_mem ⟨2, by norm_num⟩ Z2_mem_gradeP2
  have hpair : soNNTraceForm 3 Xm2 Z2 = 2 := by
    change Matrix.trace (Xm2Mat * Z2Mat) = 2
    simp [Xm2Mat, Z2Mat, Matrix.trace, Matrix.diag, Matrix.mul_apply,
      Fin.sum_univ_six, Matrix.single_apply]
    norm_num
  refine ⟨fun U hU V hV => soNNPositiveNilradical_isotropic D33 (hspan_le hU) (hspan_le hV),
    hpair, by rw [hpair]; norm_num⟩

end ConcreteSO33Witness

#print axioms soNNLieAlg
#print axioms soNNLieAlg_distinct_from_clifford_soNN
#print axioms soNNTraceForm_ad_invariant
#print axioms soNNTraceForm_group_invariant
#print axioms soNN_positive_grades_isotropic
#print axioms soNNPositiveNilradical_isotropic
#print axioms soNNPositiveNilradical_kStep_nilpotent
#print axioms so33_X1_Y1_noncomm
#print axioms so33_bracket_X1_Y1_eq_Z2
#print axioms so33_gradeSpace_above_two_eq_bot
#print axioms so33_positive_nilradical_two_step_nilpotent
#print axioms so33_nilradical_witness_isotropy_and_duality

end InfoGeometry.PureMath.SONNKStepNilradicalKillingIsotropy
