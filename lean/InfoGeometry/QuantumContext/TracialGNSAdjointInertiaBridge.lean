/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
module

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Data.Matrix.Basic
public import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Tracial GNS–Adjoint–Inertia Bridge, Cyclic Hull Obstruction, and Graded Event Order

This module formalizes four finite-dimensional mathematical bridges:

1. **Tracial GNS–Adjoint–Cartan identity**:
   For the compact 3D Lie bracket `[x, y] = -2 (x × y)` represented by `adMat x`
   on `M₃(ℝ)` with the uniform tracial state `ω(A) = (1/3) tr A`, we prove
   `x · y = (3/8) ⟨adMat x, adMat y⟩_ω` and
   `cartan3 x y z = -(3/16) ⟨adMat x, [adMat y, adMat z]⟩_ω = x · (y × z)`.
2. **Weighted GNS adjoint metric = 4 × moment-of-inertia tensor**:
   For any symmetric positive matrix `R`, `tr(R (adMat x)ᵀ adMat y)` equals
   `4 ((x · y) tr R - x · (R *ᵥ y))`, which specializes to
   `4 ‖x × r‖²` on rank-one weights `r ⊗ r`, to `4 ∑ (1 - pᵢ) xᵢ yᵢ` on
   diagonal probability weights, and to `(8/3) (x · y)` on the uniform state.
3. **Quantitative cyclic-hull obstruction**:
   The bistochastic strictly positive matrix `cyclicObstructionQ` satisfies
   `max |Q₀₀ - P₀₀| |Q₂₂ - P₂₂| ≥ 3/8` against every `P` with `P₀₀ = P₂₂`.
4. **Graded Löwner order for unnormalized vs. normalized event densities**:
   For `S ⊆ T` with `p ≥ 0`, `E_S ≤ E_T` in the quadratic form order and hence
   `(p(S) / p(T)) ρ_S ≤ ρ_T`.
-/

namespace InfoGeometry.QuantumContext.TracialGNSAdjointInertiaBridge

open Matrix

/-! ### 1. Tracial GNS–Adjoint–Cartan Identity -/

/-- Three-dimensional Euclidean cross product on `Fin 3 → ℝ`. -/
def cross3 (x y : Fin 3 → ℝ) : Fin 3 → ℝ :=
  ![x 1 * y 2 - x 2 * y 1, x 2 * y 0 - x 0 * y 2, x 0 * y 1 - x 1 * y 0]

/-- Compact 3D Lie bracket `[x, y] = -2 (x × y)`. -/
def bracket3 (x y : Fin 3 → ℝ) : Fin 3 → ℝ := (-2 : ℝ) • cross3 x y

/-- Adjoint representation matrix `adMat x` satisfying `adMat x *ᵥ y = bracket3 x y`. -/
def adMat (x : Fin 3 → ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  ![![0, 2 * x 2, -2 * x 1], ![-2 * x 2, 0, 2 * x 0], ![2 * x 1, -2 * x 0, 0]]

/-- Uniform tracial GNS inner product on `M₃(ℝ)`: `⟨A, B⟩_ω = (1/3) tr(Aᵀ B)`. -/
noncomputable def tracialGNS (A B : Matrix (Fin 3) (Fin 3) ℝ) : ℝ :=
  (1 / 3 : ℝ) * Matrix.trace (Aᵀ * B)

/-- Normalized Cartan 3-form `η̂(x, y, z) = (1/16) tr(adMat x * [adMat y, adMat z])`. -/
noncomputable def cartan3 (x y z : Fin 3 → ℝ) : ℝ :=
  (1 / 16 : ℝ) * Matrix.trace (adMat x * (adMat y * adMat z - adMat z * adMat y))

theorem adMat_mulVec (x y : Fin 3 → ℝ) : adMat x *ᵥ y = bracket3 x y := by
  ext i
  fin_cases i <;>
    simp [adMat, bracket3, cross3, Matrix.mulVec, dotProduct, Fin.sum_univ_three] <;>
    ring

private lemma mat3_mul_apply (M N : Matrix (Fin 3) (Fin 3) ℝ) (i j : Fin 3) :
    (M * N) i j = M i 0 * N 0 j + M i 1 * N 1 j + M i 2 * N 2 j := by
  erw [Matrix.mul_apply]
  rw [Fin.sum_univ_three]

theorem adMat_transpose (x : Fin 3 → ℝ) : (adMat x)ᵀ = -adMat x := by
  ext i j
  simp only [Matrix.transpose_apply, Matrix.neg_apply]
  fin_cases i <;> fin_cases j <;> simp [adMat]

theorem adMat_commutator (y z : Fin 3 → ℝ) :
    adMat y * adMat z - adMat z * adMat y = adMat (bracket3 y z) := by
  ext i j
  simp only [Matrix.sub_apply, mat3_mul_apply]
  fin_cases i <;> fin_cases j <;>
    simp [adMat, bracket3, cross3] <;>
    ring

theorem trace_adMat_mul (x y : Fin 3 → ℝ) :
    Matrix.trace (adMat x * adMat y) = -8 * dotProduct x y := by
  simp only [Matrix.trace, Matrix.diag, mat3_mul_apply]
  simp [adMat, dotProduct, Fin.sum_univ_three]
  ring

theorem dotProduct_eq_tracialGNS (x y : Fin 3 → ℝ) :
    dotProduct x y = (3 / 8 : ℝ) * tracialGNS (adMat x) (adMat y) := by
  dsimp [tracialGNS]
  rw [adMat_transpose, Matrix.neg_mul, Matrix.trace_neg, trace_adMat_mul]
  ring

theorem cartan3_eq_tracialGNS (x y z : Fin 3 → ℝ) :
    cartan3 x y z =
      -(3 / 16 : ℝ) * tracialGNS (adMat x) (adMat y * adMat z - adMat z * adMat y) := by
  dsimp [cartan3, tracialGNS]
  rw [adMat_transpose, Matrix.neg_mul, Matrix.trace_neg]
  rw [mul_neg, mul_neg, neg_mul, neg_neg, ← mul_assoc]
  norm_num

theorem cartan3_eq_triple (x y z : Fin 3 → ℝ) :
    cartan3 x y z = dotProduct x (cross3 y z) := by
  dsimp [cartan3]
  rw [adMat_commutator, trace_adMat_mul]
  simp [dotProduct, bracket3, cross3, Fin.sum_univ_three]
  ring

/-! ### 2. Weighted GNS Adjoint Metric = 4 × Moment-of-Inertia Tensor -/

/-- Weighted adjoint pairing `g_R(x, y) = tr(R (adMat x)ᵀ adMat y)`. -/
def weightedAdjointMetric (R : Matrix (Fin 3) (Fin 3) ℝ) (x y : Fin 3 → ℝ) : ℝ :=
  Matrix.trace (R * (adMat x)ᵀ * adMat y)

theorem weightedAdjointMetric_eq_inertia {R : Matrix (Fin 3) (Fin 3) ℝ}
    (x y : Fin 3 → ℝ) :
    weightedAdjointMetric R x y =
      4 * (dotProduct x y * Matrix.trace R - dotProduct x (R *ᵥ y)) := by
  dsimp [weightedAdjointMetric]
  simp only [Matrix.trace, Matrix.diag, mat3_mul_apply, Matrix.transpose_apply]
  simp [Matrix.mulVec, dotProduct, adMat, Fin.sum_univ_three]
  ring

theorem weightedAdjointMetric_rankOne (r x y : Fin 3 → ℝ) :
    weightedAdjointMetric (Matrix.vecMulVec r r) x y =
      4 * dotProduct (cross3 x r) (cross3 y r) := by
  have hsym : (Matrix.vecMulVec r r)ᵀ = Matrix.vecMulVec r r := by
    ext i j; simp [Matrix.vecMulVec, mul_comm]
  rw [weightedAdjointMetric_eq_inertia x y]
  simp [Matrix.trace, Matrix.diag, Matrix.mulVec, Matrix.vecMulVec, dotProduct,
    cross3, Fin.sum_univ_three]
  ring

/-- A finite collection of point masses has the summed classical inertia
pairing: decomposing its second-moment matrix into rank-one terms decomposes
the weighted adjoint metric into the corresponding cross-product energies. -/
theorem weightedAdjointMetric_finiteMasses {ι : Type*} [Fintype ι]
    (w : ι → ℝ) (r : ι → Fin 3 → ℝ) (x y : Fin 3 → ℝ) :
    weightedAdjointMetric
        (∑ a, w a • Matrix.vecMulVec (r a) (r a)) x y =
      4 * ∑ a, w a * dotProduct (cross3 x (r a)) (cross3 y (r a)) := by
  have hdecomp :
      weightedAdjointMetric
          (∑ a, w a • Matrix.vecMulVec (r a) (r a)) x y =
        ∑ a, w a * Matrix.trace
          (Matrix.vecMulVec (r a) (r a) * (adMat x)ᵀ * adMat y) := by
    simp only [weightedAdjointMetric, Matrix.sum_mul, Matrix.smul_mul,
      Matrix.trace_sum, Matrix.trace_smul, smul_eq_mul]
  rw [hdecomp]
  calc
    (∑ a, w a * Matrix.trace
        (Matrix.vecMulVec (r a) (r a) * (adMat x)ᵀ * adMat y)) =
      ∑ a, w a * (4 * dotProduct (cross3 x (r a)) (cross3 y (r a))) := by
        apply Finset.sum_congr rfl
        intro a ha
        change w a * weightedAdjointMetric (Matrix.vecMulVec (r a) (r a)) x y = _
        rw [weightedAdjointMetric_rankOne]
    _ = 4 * ∑ a, w a * dotProduct (cross3 x (r a)) (cross3 y (r a)) := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro a ha
        ring

theorem weightedAdjointMetric_rankOne_null (r : Fin 3 → ℝ) :
    weightedAdjointMetric (Matrix.vecMulVec r r) r r = 0 := by
  rw [weightedAdjointMetric_rankOne]
  simp [cross3, dotProduct, Fin.sum_univ_three]
  ring

theorem weightedAdjointMetric_diagonal {p : Fin 3 → ℝ} (hp : ∑ i : Fin 3, p i = 1)
    (x y : Fin 3 → ℝ) :
    weightedAdjointMetric (Matrix.diagonal p) x y =
      4 * ∑ i : Fin 3, (1 - p i) * x i * y i := by
  have hsym : (Matrix.diagonal p)ᵀ = Matrix.diagonal p := Matrix.diagonal_transpose p
  rw [weightedAdjointMetric_eq_inertia x y]
  have htr : Matrix.trace (Matrix.diagonal p) = 1 := by
    rw [Matrix.trace_diagonal]
    exact hp
  rw [htr, mul_one]
  simp [Matrix.mulVec_diagonal, dotProduct, Fin.sum_univ_three]
  ring

theorem weightedAdjointMetric_uniform (x y : Fin 3 → ℝ) :
    weightedAdjointMetric (Matrix.diagonal (fun _ => (1 / 3 : ℝ))) x y =
      (8 / 3 : ℝ) * dotProduct x y := by
  have hp : ∑ _i : Fin 3, (1 / 3 : ℝ) = 1 := by simp
  rw [weightedAdjointMetric_diagonal hp x y]
  simp [dotProduct, Fin.sum_univ_three]
  ring

/-! ### 3. Quantitative Cyclic-Hull Obstruction -/

/-- Positive bistochastic witness matrix outside the cyclic-permutation hull. -/
noncomputable def cyclicObstructionQ : Matrix (Fin 3) (Fin 3) ℝ :=
  ![![1 / 12, 10 / 12, 1 / 12], ![10 / 12, 1 / 12, 1 / 12], ![1 / 12, 1 / 12, 10 / 12]]

theorem cyclicObstructionQ_pos (i j : Fin 3) : 0 < cyclicObstructionQ i j := by
  fin_cases i <;> fin_cases j <;> simp [cyclicObstructionQ]

theorem cyclicObstructionQ_row_sum (i : Fin 3) :
    ∑ j : Fin 3, cyclicObstructionQ i j = 1 := by
  fin_cases i <;> simp [cyclicObstructionQ, Fin.sum_univ_three] <;> norm_num

theorem cyclicObstructionQ_col_sum (j : Fin 3) :
    ∑ i : Fin 3, cyclicObstructionQ i j = 1 := by
  fin_cases j <;> simp [cyclicObstructionQ, Fin.sum_univ_three] <;> norm_num

theorem cyclicObstructionQ_gap_ge {P : Matrix (Fin 3) (Fin 3) ℝ}
    (hdiag : P 0 0 = P 2 2) :
    (3 / 8 : ℝ) ≤ max |cyclicObstructionQ 0 0 - P 0 0| |cyclicObstructionQ 2 2 - P 2 2| := by
  have hq0 : cyclicObstructionQ 0 0 = 1 / 12 := by simp [cyclicObstructionQ]
  have hq2 : cyclicObstructionQ 2 2 = 10 / 12 := by simp [cyclicObstructionQ]
  rw [hq0, hq2, hdiag]
  have hsum : (3 / 4 : ℝ) ≤ |1 / 12 - P 2 2| + |10 / 12 - P 2 2| := by
    have h1 := le_abs_self (10 / 12 - P 2 2)
    have h2 := neg_le_abs (1 / 12 - P 2 2)
    linarith
  have hm1 : |1 / 12 - P 2 2| ≤ max |1 / 12 - P 2 2| |10 / 12 - P 2 2| := le_max_left _ _
  have hm2 : |10 / 12 - P 2 2| ≤ max |1 / 12 - P 2 2| |10 / 12 - P 2 2| := le_max_right _ _
  linarith

/-! ### 4. Graded Löwner Order for Event Densities -/

section EventDensity

variable {D : Type*} {m : ℕ}

/-- Event probability mass `p(S) = ∑ d ∈ S, p d`. -/
def eventMass (p : D → ℝ) (S : Finset D) : ℝ := ∑ d ∈ S, p d

/-- Unnormalized event covariance operator `ρ̃_S = ∑ d ∈ S, p d • (u d ⊗ u d)`. -/
def eventDensity (p : D → ℝ) (u : D → Fin m → ℝ) (S : Finset D) :
    Matrix (Fin m) (Fin m) ℝ :=
  ∑ d ∈ S, p d • Matrix.vecMulVec (u d) (u d)

/-- Normalized conditional event density `ρ_S = p(S)⁻¹ • ρ̃_S`. -/
noncomputable def normEventDensity (p : D → ℝ) (u : D → Fin m → ℝ) (S : Finset D) :
    Matrix (Fin m) (Fin m) ℝ :=
  (eventMass p S)⁻¹ • eventDensity p u S

private theorem dotProduct_vecMulVec_mulVec (u v : Fin m → ℝ) :
    dotProduct v (Matrix.vecMulVec u u *ᵥ v) = (dotProduct u v) ^ 2 := by
  simp only [dotProduct, Matrix.mulVec, Matrix.vecMulVec]
  calc
    ∑ i : Fin m, v i * ∑ j : Fin m, u i * u j * v j
        = ∑ i : Fin m, (u i * v i) * ∑ j : Fin m, u j * v j := by
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [Finset.mul_sum]
          conv_lhs =>
            arg 2
            ext j
            rw [show v i * (u i * u j * v j) = (u i * v i) * (u j * v j) by ring]
          rw [← Finset.mul_sum]
    _ = (∑ i : Fin m, u i * v i) * ∑ j : Fin m, u j * v j := by
          rw [← Finset.sum_mul]
    _ = (∑ i : Fin m, u i * v i) ^ 2 := (sq _).symm

private theorem dotProduct_sum_smul_vecMulVec (p : D → ℝ) (u : D → Fin m → ℝ)
    (S : Finset D) (v : Fin m → ℝ) :
    dotProduct v (eventDensity p u S *ᵥ v) =
      ∑ d ∈ S, p d * (dotProduct (u d) v) ^ 2 := by
  dsimp [eventDensity]
  simp only [dotProduct, Matrix.mulVec, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
  calc
    ∑ i : Fin m, v i * ∑ j : Fin m, (∑ d ∈ S, p d * Matrix.vecMulVec (u d) (u d) i j) * v j
        = ∑ i : Fin m, ∑ j : Fin m, ∑ d ∈ S,
            v i * (p d * Matrix.vecMulVec (u d) (u d) i j * v j) := by
          simp only [Finset.sum_mul, Finset.mul_sum]
    _ = ∑ d ∈ S, ∑ i : Fin m, ∑ j : Fin m,
            v i * (p d * Matrix.vecMulVec (u d) (u d) i j * v j) := by
          conv_lhs =>
            arg 2
            ext i
            rw [Finset.sum_comm]
          rw [Finset.sum_comm]
    _ = ∑ d ∈ S, p d * (dotProduct (u d) v) ^ 2 := by
          refine Finset.sum_congr rfl fun d _ => ?_
          rw [← dotProduct_vecMulVec_mulVec (u d) v]
          simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ =>
            Finset.sum_congr rfl fun j _ => by ring

/-- Unnormalized event-density monotonicity in the quadratic-form (Löwner) order. -/
theorem eventDensity_quad_mono {p : D → ℝ} (hp : ∀ d, 0 ≤ p d)
    (u : D → Fin m → ℝ) {S T : Finset D} (hST : S ⊆ T) (v : Fin m → ℝ) :
    dotProduct v (eventDensity p u S *ᵥ v) ≤
      dotProduct v (eventDensity p u T *ᵥ v) := by
  rw [dotProduct_sum_smul_vecMulVec, dotProduct_sum_smul_vecMulVec]
  exact Finset.sum_le_sum_of_subset_of_nonneg hST fun d _ _ =>
    mul_nonneg (hp d) (sq_nonneg _)

/-- Graded Löwner entailment for normalized event densities:
`(p(S) / p(T)) • ρ_S ≤ ρ_T` whenever `S ⊆ T` and `p(S), p(T) > 0`. -/
theorem graded_loewner_entailment {p : D → ℝ} (hp : ∀ d, 0 ≤ p d)
    (u : D → Fin m → ℝ) {S T : Finset D} (hST : S ⊆ T)
    (hS : 0 < eventMass p S) (hT : 0 < eventMass p T) (v : Fin m → ℝ) :
    (eventMass p S / eventMass p T) * dotProduct v (normEventDensity p u S *ᵥ v) ≤
      dotProduct v (normEventDensity p u T *ᵥ v) := by
  have hnorm : ∀ R : Finset D,
      dotProduct v (normEventDensity p u R *ᵥ v) =
        (eventMass p R)⁻¹ * dotProduct v (eventDensity p u R *ᵥ v) := by
    intro R
    dsimp [normEventDensity]
    rw [Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul]
  rw [hnorm S, hnorm T]
  have heq : (eventMass p S / eventMass p T) *
      ((eventMass p S)⁻¹ * dotProduct v (eventDensity p u S *ᵥ v)) =
      (eventMass p T)⁻¹ * dotProduct v (eventDensity p u S *ᵥ v) := by
    field_simp [hS.ne', hT.ne']
  rw [heq]
  exact mul_le_mul_of_nonneg_left (eventDensity_quad_mono hp u hST v)
    (inv_nonneg.mpr hT.le)

end EventDensity

end InfoGeometry.QuantumContext.TracialGNSAdjointInertiaBridge

private theorem noncomm_witness_mat_3_Real :
    ∃ X Y : Matrix (Fin 3) (Fin 3) ℝ, X * Y ≠ Y * X := by
  let X : Matrix (Fin 3) (Fin 3) ℝ := Matrix.of fun i j => if i = 0 ∧ j = 1 then 1 else 0
  let Y : Matrix (Fin 3) (Fin 3) ℝ := Matrix.of fun i j => if i = 1 ∧ j = 0 then 1 else 0
  refine ⟨X, Y, ?_⟩
  intro h
  have h00 : (X * Y) 0 0 = (Y * X) 0 0 := congrArg (fun M : Matrix (Fin 3) (Fin 3) ℝ => M 0 0) h
  rw [Matrix.mul_apply, Matrix.mul_apply] at h00
  have h1 : (∑ k : Fin 3, X 0 k * Y k 0) = 1 := by
    rw [Finset.sum_eq_single (1 : Fin 3)]
    · simp [X, Y]
    · intro k _ hk; simp [X, Y, hk]
    · intro hmem; exact (hmem (Finset.mem_univ _)).elim
  have h0 : (∑ k : Fin 3, Y 0 k * X k 0) = 0 := by
    simp [X, Y]
  rw [h1, h0] at h00
  exact one_ne_zero h00
