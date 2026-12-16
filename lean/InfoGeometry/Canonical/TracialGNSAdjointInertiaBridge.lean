/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Basic.Real.Basic
import Mathlib.Data.Matrix.Basic
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Tracial GNS–Adjoint Bridge, Weighted Inertia Tensor, Cyclic Gap & Graded Entailment

Formalizes Priority Adapters 1, 2, 4, and 5 of the Grammar–GNS–Cartan–Hopf
literature synthesis using lightweight matrix and finite-sum identities:
1. **Tracial GNS–Adjoint & Cartan Bridge**: for `[x, y] = -2 (x × y)` represented
   by `adMat x : Matrix (Fin 3) (Fin 3) ℝ` and uniform tracial GNS pairing
   `tracialGNS A B = (1 / 3) * trace (Aᵀ * B)`:
   - `(adMat x)ᵀ = -(adMat x)`
   - `dotProduct x y = (3 / 8) * tracialGNS (adMat x) (adMat y)`
   - `cartanHat x y z = -(3 / 16) * tracialGNS (adMat x) (adMat y * adMat z - adMat z * adMat y)`.
2. **Weighted GNS Inertia Tensor**:
   `trace (R * (adMat x)ᵀ * adMat y) = 4 * (dotProduct x y * trace R - dotProduct x (R *ᵥ y))`,
   specializing on normalized diagonals `∑ p = 1` to `4 * ∑ i, (1 - p i) * x i * y i`
   and vanishing along rank-one state direction `v`.
3. **Quantitative Cyclic Hull Obstruction**: `Q = (1/12) !![1, 10, 1; 10, 1, 1; 1, 1, 10]`
   has distance `≥ 3/8` from every matrix `P` satisfying `P 0 0 = P 2 2`.
4. **Measure-and-Prepare Channel & Graded Löwner Entailment**:
   `eventDensity`, `mpChannel`, `mpChannel_diag_event`, and inclusion monotonicity
   `(p S / p T) * qForm (normDensity T_feat S) v ≤ qForm (normDensity T_feat T) v`.
-/

noncomputable section

namespace InfoGeometry.Canonical.TracialGNSAdjointInertiaBridge

open Matrix
open scoped BigOperators

section TracialGNSAdjoint

local notation "M₃" => Matrix (Fin 3) (Fin 3) ℝ

/-- Matrix of `ad_x(y) = -2 (x × y)` in standard `ℝ³` coordinates. -/
def adMat (x : Fin 3 → ℝ) : M₃ :=
  !![0, 2 * x 2, -2 * x 1; -2 * x 2, 0, 2 * x 0; 2 * x 1, -2 * x 0, 0]

theorem adMat_transpose (x : Fin 3 → ℝ) : (adMat x)ᵀ = -(adMat x) := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [adMat]

/-- Uniform tracial real GNS inner product `ω(Aᵀ B) = (1/3) tr(Aᵀ B)` on `M₃(ℝ)`. -/
noncomputable def tracialGNS (A B : M₃) : ℝ :=
  (1 / 3 : ℝ) * Matrix.trace (Aᵀ * B)

/-- Compact invariant Killing-normalized metric `g(x, y) = ∑ x_i y_i`. -/
def euclid3 (x y : Fin 3 → ℝ) : ℝ :=
  dotProduct x y

/-- Normalized Cartan three-form `(1/16) tr(ad_x [ad_y, ad_z])`. -/
noncomputable def cartanHat (x y z : Fin 3 → ℝ) : ℝ :=
  (1 / 16 : ℝ) * Matrix.trace (adMat x * (adMat y * adMat z - adMat z * adMat y))

theorem killing_eq_neg_eight_euclid (x y : Fin 3 → ℝ) :
    Matrix.trace (adMat x * adMat y) = -8 * euclid3 x y := by
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Fin.sum_univ_three,
    adMat, euclid3, dotProduct, of_apply, cons_val_zero, cons_val_one, cons_val_two,
    tail_cons, head_cons]
  ring

theorem euclid3_eq_tracialGNS (x y : Fin 3 → ℝ) :
    euclid3 x y = (3 / 8 : ℝ) * tracialGNS (adMat x) (adMat y) := by
  dsimp only [tracialGNS]
  rw [adMat_transpose, Matrix.neg_mul, Matrix.trace_neg, killing_eq_neg_eight_euclid]
  ring

theorem cartanHat_eq_tracialGNS (x y z : Fin 3 → ℝ) :
    cartanHat x y z =
      -(3 / 16 : ℝ) * tracialGNS (adMat x) (adMat y * adMat z - adMat z * adMat y) := by
  dsimp only [cartanHat, tracialGNS]
  rw [adMat_transpose, Matrix.neg_mul, Matrix.trace_neg]
  ring

end TracialGNSAdjoint

section WeightedInertiaTensor

/-- Weighted GNS form `tr(R * ad_xᵀ * ad_y)` for any `3×3` matrix `R`. -/
def weightedGNS (R : Matrix (Fin 3) (Fin 3) ℝ) (x y : Fin 3 → ℝ) : ℝ :=
  Matrix.trace (R * ((adMat x)ᵀ * adMat y))

/-- Exact identification of `weightedGNS R x y` with `4` times the moment-of-inertia
bilinear form `4 ((x · y) tr R - xᵀ R y)`. -/
theorem weightedGNS_eq_inertia (R : Matrix (Fin 3) (Fin 3) ℝ) (hR : Rᵀ = R)
    (x y : Fin 3 → ℝ) :
    weightedGNS R x y = 4 * (dotProduct x y * Matrix.trace R - dotProduct x (R *ᵥ y)) := by
  dsimp only [weightedGNS]
  rw [adMat_transpose, Matrix.neg_mul, Matrix.mul_neg, Matrix.trace_neg]
  have _ := hR
  simp [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.mulVec, dotProduct,
    adMat, Fin.sum_univ_three]
  ring

theorem weightedGNS_diagonal_prob (p x y : Fin 3 → ℝ) (hp : ∑ i, p i = 1) :
    weightedGNS (Matrix.diagonal p) x y = 4 * ∑ i : Fin 3, (1 - p i) * x i * y i := by
  have hsym : (Matrix.diagonal p)ᵀ = Matrix.diagonal p := Matrix.diagonal_transpose p
  rw [weightedGNS_eq_inertia _ hsym, Matrix.trace_diagonal, hp, mul_one]
  simp only [dotProduct, Matrix.mulVec_diagonal, Fin.sum_univ_three]
  ring

theorem weightedGNS_rankOne_null (v : Fin 3 → ℝ) :
    weightedGNS (Matrix.of fun i j => v i * v j) v v = 0 := by
  have hsym : (Matrix.of fun i j => v i * v j)ᵀ = Matrix.of fun i j => v i * v j := by
    ext i j; simp [Matrix.of_apply, mul_comm]
  rw [weightedGNS_eq_inertia _ hsym]
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mulVec, dotProduct, Matrix.of_apply,
    Fin.sum_univ_three]
  ring

end WeightedInertiaTensor

section QuantitativeCyclicGap

/-- Non-realizable positive bistochastic counterexample `Q = (1/12) !![1, 10, 1; 10, 1, 1; 1, 1, 10]`. -/
def cyclicWitnessQ : Matrix (Fin 3) (Fin 3) ℝ :=
  (1 / 12 : ℝ) • !![1, 10, 1; 10, 1, 1; 1, 1, 10]

theorem cyclicWitnessQ_00 : cyclicWitnessQ 0 0 = 1 / 12 := by
  simp only [cyclicWitnessQ, Matrix.smul_apply, smul_eq_mul, of_apply, cons_val_zero]
  norm_num

theorem cyclicWitnessQ_22 : cyclicWitnessQ 2 2 = 10 / 12 := by
  simp only [cyclicWitnessQ, Matrix.smul_apply, smul_eq_mul, of_apply,
    cons_val_two, tail_cons, head_cons]
  norm_num

/-- Quantitative lower bound `≥ 3/8` separating `cyclicWitnessQ` from every matrix `P`
whose `(0,0)` and `(2,2)` diagonal entries coincide (as holds on the cyclic hull). -/
theorem cyclic_hull_gap_ge_three_eighths (P : Matrix (Fin 3) (Fin 3) ℝ)
    (hdiag : P 0 0 = P 2 2) :
    (3 / 8 : ℝ) ≤ max |cyclicWitnessQ 0 0 - P 0 0| |cyclicWitnessQ 2 2 - P 2 2| := by
  rw [cyclicWitnessQ_00, cyclicWitnessQ_22, hdiag]
  have htri : (9 / 12 : ℝ) ≤ |1 / 12 - P 2 2| + |10 / 12 - P 2 2| := by
    have h1 := le_abs_self (10 / 12 - P 2 2)
    have h2 := neg_le_abs (1 / 12 - P 2 2)
    linarith
  have hmax : |1 / 12 - P 2 2| + |10 / 12 - P 2 2| ≤
      2 * max |1 / 12 - P 2 2| |10 / 12 - P 2 2| := by
    linarith [le_max_left |1 / 12 - P 2 2| |10 / 12 - P 2 2|,
      le_max_right |1 / 12 - P 2 2| |10 / 12 - P 2 2|]
  linarith

end QuantitativeCyclicGap

section GradedLowenerChannel

variable {D F : Type*} [Fintype F]

/-- Unnormalized event density operator `∑_{d ∈ S} p_d u_d u_dᵀ`. -/
def eventDensity (p : D → ℝ) (u : D → F → ℝ) (S : Finset D) : Matrix F F ℝ :=
  ∑ d ∈ S, p d • Matrix.of fun i j => u d i * u d j

/-- Measure-and-prepare channel `Φ(X) = ∑_d K_d X K_dᵀ` for `K_d = u_d e_dᵀ`. -/
def mpChannel [Fintype D] (u : D → F → ℝ) (X : Matrix D D ℝ) : Matrix F F ℝ :=
  ∑ d : D, Matrix.of fun i j => (u d i * X d d) * u d j

omit [Fintype F] in
theorem mpChannel_diag_event [Fintype D] [DecidableEq D]
    (p : D → ℝ) (u : D → F → ℝ) (S : Finset D) :
    mpChannel u (Matrix.diagonal fun d => if d ∈ S then p d else 0) = eventDensity p u S := by
  ext i j
  simp only [mpChannel, eventDensity, Matrix.sum_apply, Matrix.of_apply, Matrix.diagonal_apply,
    ↓reduceIte, Matrix.smul_apply, smul_eq_mul]
  have hterm : ∀ c : D, (u c i * if c ∈ S then p c else 0) * u c j =
      if c ∈ S then p c * (u c i * u c j) else 0 := fun c => by
    split_ifs <;> ring
  simp_rw [hterm]
  rw [← Finset.sum_filter]
  have hf : Finset.univ.filter (fun d : D => d ∈ S) = S := by
    ext d; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  rw [hf]

/-- Quadratic form `vᵀ M v` certifying positive semidefinite Löwner comparison. -/
def quadForm (M : Matrix F F ℝ) (v : F → ℝ) : ℝ :=
  dotProduct v (M *ᵥ v)

theorem quadForm_rankOne (u v : F → ℝ) :
    quadForm (Matrix.of fun i j => u i * u j) v = (dotProduct v u) ^ 2 := by
  simp only [quadForm, Matrix.mulVec, dotProduct, Matrix.of_apply, sq, Finset.sum_mul,
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  ring

theorem quadForm_eventDensity (p : D → ℝ) (u : D → F → ℝ) (S : Finset D) (v : F → ℝ) :
    quadForm (eventDensity p u S) v = ∑ d ∈ S, p d * (dotProduct v (u d)) ^ 2 := by
  simp only [quadForm, eventDensity, Matrix.sum_mulVec, dotProduct_sum, Matrix.smul_mulVec,
    dotProduct_smul, smul_eq_mul]
  refine Finset.sum_congr rfl fun d _ => ?_
  have h1 : dotProduct v ((Matrix.of fun i j => u d i * u d j) *ᵥ v) = (dotProduct v (u d)) ^ 2 :=
    quadForm_rankOne (u d) v
  rw [h1]

/-- Monotonicity of unnormalized event density in the Löwner (PSD) order:
for `S ⊆ T` and nonnegative `p`, `vᵀ ρ̃_S v ≤ vᵀ ρ̃_T v`. -/
theorem eventDensity_lowner_mono (p : D → ℝ) (hp : ∀ d, 0 ≤ p d) (u : D → F → ℝ)
    {S T : Finset D} (hST : S ⊆ T) (v : F → ℝ) :
    quadForm (eventDensity p u S) v ≤ quadForm (eventDensity p u T) v := by
  rw [quadForm_eventDensity, quadForm_eventDensity]
  exact Finset.sum_le_sum_of_subset_of_nonneg hST fun d _ _ =>
    mul_nonneg (hp d) (sq_nonneg _)

/-- Graded entailment inequality: for normalized event densities
`ρ_S = (∑_{d ∈ S} p_d)⁻¹ • ρ̃_S`, `S ⊆ T` yields `(p S / p T) ρ_S ⪯ ρ_T`. -/
theorem graded_lowner_entailment (p : D → ℝ) (hp : ∀ d, 0 ≤ p d) (u : D → F → ℝ)
    {S T : Finset D} (hST : S ⊆ T) (hS : 0 < ∑ d ∈ S, p d) (hT : 0 < ∑ d ∈ T, p d)
    (v : F → ℝ) :
    ((∑ d ∈ S, p d) / ∑ d ∈ T, p d) *
        quadForm ((∑ d ∈ S, p d)⁻¹ • eventDensity p u S) v ≤
      quadForm ((∑ d ∈ T, p d)⁻¹ • eventDensity p u T) v := by
  dsimp only [quadForm]
  rw [Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul,
    Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul]
  have hmono : dotProduct v (eventDensity p u S *ᵥ v) ≤
      dotProduct v (eventDensity p u T *ᵥ v) := eventDensity_lowner_mono p hp u hST v
  have hs1 : ((∑ d ∈ S, p d) / ∑ d ∈ T, p d) *
      ((∑ d ∈ S, p d)⁻¹ * dotProduct v (eventDensity p u S *ᵥ v)) =
      (∑ d ∈ T, p d)⁻¹ * dotProduct v (eventDensity p u S *ᵥ v) := by
    field_simp [hS.ne', hT.ne']
  rw [hs1]
  exact mul_le_mul_of_nonneg_left hmono (inv_nonneg.mpr hT.le)

end GradedLowenerChannel

end InfoGeometry.Canonical.TracialGNSAdjointInertiaBridge
