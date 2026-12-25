/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import InfoGeometry.OperatorAlgebra.RecursivePeirceTowerFiveGrading
import Mathlib.Algebra.Algebra.Basic
import Mathlib.Algebra.Star.Basic
import Mathlib.Basic.Complex.Basic
import Mathlib.Data.Matrix.Basic
import Mathlib.Basic.Real.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NoncommRing
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# `(1, 4, 1)` Relativistic Peirce Bridge, `𝒫₊(2)` Causal Cone & `(4, 4)` Keldysh Polarization

Built cleanly on top of `InfoGeometry.OperatorAlgebra.RecursivePeirceTowerFiveGrading`:

1. **`(1, 4, 1)` Peirce Partition & `so(2, 4)` Quadratic Unipotent Exponential (`n³ = 0`)**:
   - Abstract `quadExpNPlus` on any `ThreePeircePartition A` over `[Ring A] [Algebra ℝ A]` with
     global horizon-free inverse `quadExpNPlus X * quadExpNPlus (-X) = 1`.
   - Explicit `ℝ^{2, 4} = ℝ e_+ ⊕ ℝ^{1, 3} ⊕ ℝ e_-` Peirce triple `peirce141`, translation
     generators `transGen x`, special conformal generators `specConfGen b`, exact conformal
     bracket `[K_μ, P_ν] = -η_{μν} H_5 + M_{μν}`, `n³ = 0`, and null Klein-quadric rays.
2. **`𝒫₊(2)` ↔ Future Causal Cone, Null Boundary `∂𝒫₊(2)`, Weyl Split & Iwasawa `AN`**:
   - Hermitian Pauli map `pauliHerm x` with `det (pauliHerm x) = minkowskiNormSq x`, trace `2 x₀`,
     null boundary equivalence, Weyl `H³` velocity normalization, `SL(2, ℂ)` determinant preservation,
     and unipotent Iwasawa factor `(N - 1)² = 0`, `det (A * N * (A * N)ᴴ) = 1`.
3. **The `(6, 2)` vs. `(4, 4)` Doubling Fork & Brauer–Wall `ℤ/8ℤ` Cancellation**:
   - Same-sign `(3, 1) ⊕ (3, 1) = (6, 2)` lands in Brauer–Wall class `4 : ZMod 8` (`Q₆,₂(x,x) = 2 x²`),
     whereas Krein/Keldysh opposite-sign `(3, 1) ⊕ (1, 3) = (4, 4)` cancels to `0 : ZMod 8`.
4. **Schwinger–Keldysh Para-Kähler Polarization on `ℝ^{4, 4}`**:
   - `Q₄,₄(x_fwd, x_back) = x_fwd² - x_back² = 2 x_cl · x_q`, making both the classical diagonal
     `x_q = 0` and the quantum anti-diagonal `x_cl = 0` exact 4D maximal isotropic sheets, and
     identifying the `(4, 4)` null cone with equal mass shells `x_fwd² = x_back²`.
-/

namespace InfoGeometry.OperatorAlgebra.RelativisticPeirceCausalConeKeldysh

open RecursivePeirceTowerFiveGrading
open RecursivePeirceTowerFiveGrading.ThreePeircePartition
open scoped Matrix

/-! ## Part 1: `(1, 4, 1)` Relativistic Peirce Bridge & `so(2, 4)` Quadratic Exponential -/

section QuadExpNPlus

variable {A : Type*} [Ring A] [Algebra ℝ A]

/-- Exact quadratic truncation of the 5-graded unipotent exponential `exp(n₊ X)` since `(n₊ X)³ = 0`. -/
noncomputable def quadExpNPlus (T : ThreePeircePartition A) (X : A) : A :=
  1 + T.nPlus X + (1 / 2 : ℝ) • (T.nPlus X * T.nPlus X)

omit [Algebra ℝ A] in
private theorem nPlus_neg (T : ThreePeircePartition A) (X : A) :
    T.nPlus (-X) = -T.nPlus X := by
  dsimp only [nPlus, gradePos1, gradePos2]
  noncomm_ring

/-- Right horizon-free inverse: `exp(n₊ X) * exp(n₊ (-X)) = 1`. -/
theorem quadExpNPlus_mul_neg (T : ThreePeircePartition A) (X : A) :
    quadExpNPlus T X * quadExpNPlus T (-X) = 1 := by
  let x := T.nPlus X
  let r : A := algebraMap ℝ A (1 / 2 : ℝ)
  have hx3 : x * x * x = 0 := T.nPlus_cube_eq_zero X X X
  have hx4 : x * x * (x * x) = 0 := by
    calc
      x * x * (x * x) = (x * x * x) * x := by rw [← mul_assoc]
      _ = 0 := by rw [hx3, zero_mul]
  have hrx : x * r = r * x := (Algebra.commutes (1 / 2 : ℝ) x).symm
  have hrxx : (x * x) * r = r * (x * x) := (Algebra.commutes (1 / 2 : ℝ) (x * x)).symm
  have hr2 : r + r = 1 := by
    have hhalf : (1 / 2 : ℝ) + (1 / 2 : ℝ) = 1 := by norm_num
    change algebraMap ℝ A (1 / 2 : ℝ) + algebraMap ℝ A (1 / 2 : ℝ) = 1
    rw [← map_add, hhalf, map_one]
  have hc1 : x * r * (x * x) - r * (x * x * x) = 0 := by
    rw [hrx, mul_assoc r x (x * x), ← mul_assoc x x x, sub_self]
  have hc2 : r * (x * x) * (r * (x * x)) = 0 := by
    calc
      r * (x * x) * (r * (x * x)) = r * ((x * x) * r) * (x * x) := by noncomm_ring
      _ = r * (r * (x * x)) * (x * x) := by rw [hrxx]
      _ = (r * r) * (x * x * (x * x)) := by noncomm_ring
      _ = 0 := by rw [hx4, mul_zero]
  dsimp only [quadExpNPlus]
  rw [nPlus_neg]
  change (1 + x + (1 / 2 : ℝ) • (x * x)) * (1 + (-x) + (1 / 2 : ℝ) • ((-x) * (-x))) = 1
  simp only [neg_mul_neg, Algebra.smul_def]
  change (1 + x + r * (x * x)) * (1 + (-x) + r * (x * x)) = 1
  calc
    (1 + x + r * (x * x)) * (1 + (-x) + r * (x * x))
        = 1 + (r + r - 1) * (x * x) + (x * r * (x * x) - r * (x * x * x)) +
            r * (x * x) * (r * (x * x)) := by noncomm_ring
    _ = 1 + (1 - 1) * (x * x) + 0 + 0 := by rw [hr2, hc1, hc2]
    _ = 1 := by simp

/-- Left horizon-free inverse: `exp(n₊ (-X)) * exp(n₊ X) = 1`. -/
theorem quadExpNPlus_neg_mul (T : ThreePeircePartition A) (X : A) :
    quadExpNPlus T (-X) * quadExpNPlus T X = 1 := by
  have h := quadExpNPlus_mul_neg T (-X)
  rwa [neg_neg] at h

end QuadExpNPlus

section Relativistic141
noncomputable section

/-- Standard `(+,-,-,-)` Minkowski inner product on `ℝ^{1,3}`. -/
def minkowskiDot (u v : Fin 4 → ℝ) : ℝ :=
  u 0 * v 0 - u 1 * v 1 - u 2 * v 2 - u 3 * v 3

/-- Minkowski quadratic norm `x₀² - x₁² - x₂² - x₃²`. -/
def minkowskiNormSq (x : Fin 4 → ℝ) : ℝ :=
  minkowskiDot x x

theorem minkowskiDot_comm (u v : Fin 4 → ℝ) :
    minkowskiDot u v = minkowskiDot v u := by
  dsimp only [minkowskiDot]
  ring

/-- Sign vector `(+1, -1, -1, -1)` for `η_{1,3}`. -/
def sig13 (i : Fin 4) : ℝ :=
  if i = 0 then 1 else -1

/-- `4 × 4` Minkowski metric matrix `η_{1,3} = diag(1, -1, -1, -1)`. -/
def eta13 : Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.diagonal sig13

/-- Standard coordinate basis vector `e_μ` in `Fin 4 → ℝ`. -/
def stdBasis4 (μ : Fin 4) : Fin 4 → ℝ :=
  fun i => if i = μ then 1 else 0

theorem minkowskiDot_stdBasis4 (μ ν : Fin 4) :
    minkowskiDot (stdBasis4 μ) (stdBasis4 ν) = eta13 μ ν := by
  fin_cases μ <;> fin_cases ν <;>
    simp [minkowskiDot, stdBasis4, eta13, sig13, Matrix.diagonal_apply] <;>
    norm_num

/-- `6 × 6` ambient `(2, 4)` Krein metric `η_{2,4} = [[0, 0, 1], [0, η_{1,3}, 0], [1, 0, 0]]`. -/
def eta24 : Matrix (Fin 6) (Fin 6) ℝ :=
  Matrix.of fun i j =>
    match i, j with
    | 0, 5 => 1
    | 5, 0 => 1
    | 1, 1 => 1
    | 2, 2 => -1
    | 3, 3 => -1
    | 4, 4 => -1
    | _, _ => 0

private def p1_141 : Matrix (Fin 6) (Fin 6) ℝ :=
  Matrix.of fun i j => if i = 0 ∧ j = 0 then 1 else 0

private def p2_141 : Matrix (Fin 6) (Fin 6) ℝ :=
  Matrix.of fun i j =>
    match i, j with
    | 1, 1 => 1
    | 2, 2 => 1
    | 3, 3 => 1
    | 4, 4 => 1
    | _, _ => 0

private def p3_141 : Matrix (Fin 6) (Fin 6) ℝ :=
  Matrix.of fun i j => if i = 5 ∧ j = 5 then 1 else 0

/-- Explicit `(1, 4, 1)` Peirce partition of `ℝ^{2, 4} = ℝ e_+ ⊕ ℝ^{1, 3} ⊕ ℝ e_-`. -/
def peirce141 : ThreePeircePartition (Matrix (Fin 6) (Fin 6) ℝ) where
  P₁ := p1_141
  P₂ := p2_141
  P₃ := p3_141
  idem₁ := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [p1_141, Matrix.mul_apply, Fin.sum_univ_six]
  idem₂ := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [p2_141, Matrix.mul_apply, Fin.sum_univ_six]
  idem₃ := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [p3_141, Matrix.mul_apply, Fin.sum_univ_six]
  orth₁₂ := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [p1_141, p2_141, Matrix.mul_apply, Fin.sum_univ_six]
  orth₂₁ := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [p1_141, p2_141, Matrix.mul_apply, Fin.sum_univ_six]
  orth₁₃ := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [p1_141, p3_141, Matrix.mul_apply, Fin.sum_univ_six]
  orth₃₁ := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [p1_141, p3_141, Matrix.mul_apply, Fin.sum_univ_six]
  orth₂₃ := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [p2_141, p3_141, Matrix.mul_apply, Fin.sum_univ_six]
  orth₃₂ := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [p2_141, p3_141, Matrix.mul_apply, Fin.sum_univ_six]
  sum_one := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [p1_141, p2_141, p3_141]

/-- Dilatation generator `H₅ = P₁ - P₃` in the `(1, 4, 1)` Peirce partition. -/
def H5_141 : Matrix (Fin 6) (Fin 6) ℝ :=
  peirce141.P₁ - peirce141.P₃

/-- Conformal translation generator `x · P` on `ℝ^{2,4}`.

With the repository convention `grade k = ⨁_{i-j=k} Pᵢ A Pⱼ`, this occupies grade `+1`. -/
def transGen (x : Fin 4 → ℝ) : Matrix (Fin 6) (Fin 6) ℝ :=
  Matrix.of fun i j =>
    match i, j with
    | 1, 0 => x 0
    | 2, 0 => x 1
    | 3, 0 => x 2
    | 4, 0 => x 3
    | 5, 1 => -(x 0)
    | 5, 2 => x 1
    | 5, 3 => x 2
    | 5, 4 => x 3
    | _, _ => 0

/-- Special conformal generator `b · K` on `ℝ^{2,4}`.

With the repository convention `grade k = ⨁_{i-j=k} Pᵢ A Pⱼ`, this occupies grade `-1`. -/
def specConfGen (b : Fin 4 → ℝ) : Matrix (Fin 6) (Fin 6) ℝ :=
  Matrix.of fun i j =>
    match i, j with
    | 0, 1 => -(b 0)
    | 0, 2 => b 1
    | 0, 3 => b 2
    | 0, 4 => b 3
    | 1, 5 => b 0
    | 2, 5 => b 1
    | 3, 5 => b 2
    | 4, 5 => b 3
    | _, _ => 0

/-- The conformal translation generator occupies the `+1` Peirce grade in this file's
`i-j` convention. -/
theorem transGen_gradePos1 (x : Fin 4 → ℝ) :
    peirce141.gradePos1 (transGen x) = transGen x := by
  change p2_141 * transGen x * p1_141 + p3_141 * transGen x * p2_141 = transGen x
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [transGen, p1_141, p2_141, p3_141, Matrix.mul_apply, Fin.sum_univ_six]

/-- The special conformal generator occupies the `-1` Peirce grade in this file's
`i-j` convention. -/
theorem specConfGen_gradeNeg1 (b : Fin 4 → ℝ) :
    peirce141.gradeNeg1 (specConfGen b) = specConfGen b := by
  change p1_141 * specConfGen b * p2_141 + p2_141 * specConfGen b * p3_141 = specConfGen b
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [specConfGen, p1_141, p2_141, p3_141, Matrix.mul_apply, Fin.sum_univ_six]

/-- Grade-`0` Lorentz generator `(x b^T - b x^T) η_{1,3}` embedded in the middle `P₂` block. -/
def lorentzGenVec (b x : Fin 4 → ℝ) : Matrix (Fin 6) (Fin 6) ℝ :=
  Matrix.of fun i j =>
    match i, j with
    | 1, 1 => (x 0 * b 0 - b 0 * x 0)
    | 1, 2 => -(x 0 * b 1 - b 0 * x 1)
    | 1, 3 => -(x 0 * b 2 - b 0 * x 2)
    | 1, 4 => -(x 0 * b 3 - b 0 * x 3)
    | 2, 1 => (x 1 * b 0 - b 1 * x 0)
    | 2, 2 => -(x 1 * b 1 - b 1 * x 1)
    | 2, 3 => -(x 1 * b 2 - b 1 * x 2)
    | 2, 4 => -(x 1 * b 3 - b 1 * x 3)
    | 3, 1 => (x 2 * b 0 - b 2 * x 0)
    | 3, 2 => -(x 2 * b 1 - b 2 * x 1)
    | 3, 3 => -(x 2 * b 2 - b 2 * x 2)
    | 3, 4 => -(x 2 * b 3 - b 2 * x 3)
    | 4, 1 => (x 3 * b 0 - b 3 * x 0)
    | 4, 2 => -(x 3 * b 1 - b 3 * x 1)
    | 4, 3 => -(x 3 * b 2 - b 3 * x 2)
    | 4, 4 => -(x 3 * b 3 - b 3 * x 3)
    | _, _ => 0

/-- Basis Lorentz generator `M_{μν}` in the `(1, 4, 1)` Levi block `P₂`. -/
def lorentzGen (μ ν : Fin 4) : Matrix (Fin 6) (Fin 6) ℝ :=
  lorentzGenVec (stdBasis4 μ) (stdBasis4 ν)

set_option maxHeartbeats 400000 in
theorem transGen_in_so24 (x : Fin 4 → ℝ) :
    (transGen x)ᵀ * eta24 + eta24 * transGen x = 0 := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp only [transGen, eta24, Matrix.add_apply, Matrix.mul_apply, Matrix.transpose_apply,
      Matrix.zero_apply, Matrix.of_apply, Fin.sum_univ_six] <;>
    norm_num <;>
    ring

set_option maxHeartbeats 400000 in
theorem specConfGen_in_so24 (b : Fin 4 → ℝ) :
    (specConfGen b)ᵀ * eta24 + eta24 * specConfGen b = 0 := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp only [specConfGen, eta24, Matrix.add_apply, Matrix.mul_apply, Matrix.transpose_apply,
      Matrix.zero_apply, Matrix.of_apply, Fin.sum_univ_six] <;>
    norm_num <;>
    ring

private lemma lorentzGenVec_so24_row0 (b x : Fin 4 → ℝ) (j : Fin 6) :
    ((lorentzGenVec b x)ᵀ * eta24 + eta24 * lorentzGenVec b x) 0 j = 0 := by
  fin_cases j <;>
    simp only [lorentzGenVec, eta24, Matrix.add_apply, Matrix.mul_apply, Matrix.transpose_apply,
      Matrix.of_apply, Fin.sum_univ_six] <;>
    norm_num

private lemma lorentzGenVec_so24_row1 (b x : Fin 4 → ℝ) (j : Fin 6) :
    ((lorentzGenVec b x)ᵀ * eta24 + eta24 * lorentzGenVec b x) 1 j = 0 := by
  fin_cases j <;>
    simp only [lorentzGenVec, eta24, Matrix.add_apply, Matrix.mul_apply, Matrix.transpose_apply,
      Matrix.of_apply, Fin.sum_univ_six] <;>
    norm_num <;>
    simp only [sub_eq_add_neg, neg_add, neg_neg, mul_comm (x _)] <;>
    abel

private lemma lorentzGenVec_so24_row2 (b x : Fin 4 → ℝ) (j : Fin 6) :
    ((lorentzGenVec b x)ᵀ * eta24 + eta24 * lorentzGenVec b x) 2 j = 0 := by
  fin_cases j <;>
    simp only [lorentzGenVec, eta24, Matrix.add_apply, Matrix.mul_apply, Matrix.transpose_apply,
      Matrix.of_apply, Fin.sum_univ_six] <;>
    norm_num <;>
    simp only [sub_eq_add_neg, neg_add, neg_neg, mul_comm (x _)] <;>
    abel

private lemma lorentzGenVec_so24_row3 (b x : Fin 4 → ℝ) (j : Fin 6) :
    ((lorentzGenVec b x)ᵀ * eta24 + eta24 * lorentzGenVec b x) 3 j = 0 := by
  fin_cases j <;>
    simp only [lorentzGenVec, eta24, Matrix.add_apply, Matrix.mul_apply, Matrix.transpose_apply,
      Matrix.of_apply, Fin.sum_univ_six] <;>
    norm_num <;>
    simp only [sub_eq_add_neg, neg_add, neg_neg, mul_comm (x _)] <;>
    abel

private lemma lorentzGenVec_so24_row4 (b x : Fin 4 → ℝ) (j : Fin 6) :
    ((lorentzGenVec b x)ᵀ * eta24 + eta24 * lorentzGenVec b x) 4 j = 0 := by
  fin_cases j <;>
    simp only [lorentzGenVec, eta24, Matrix.add_apply, Matrix.mul_apply, Matrix.transpose_apply,
      Matrix.of_apply, Fin.sum_univ_six] <;>
    norm_num <;>
    simp only [sub_eq_add_neg, neg_add, neg_neg, mul_comm (x _)] <;>
    abel

private lemma lorentzGenVec_so24_row5 (b x : Fin 4 → ℝ) (j : Fin 6) :
    ((lorentzGenVec b x)ᵀ * eta24 + eta24 * lorentzGenVec b x) 5 j = 0 := by
  fin_cases j <;>
    simp only [lorentzGenVec, eta24, Matrix.add_apply, Matrix.mul_apply, Matrix.transpose_apply,
      Matrix.of_apply, Fin.sum_univ_six] <;>
    norm_num

theorem lorentzGenVec_in_so24 (b x : Fin 4 → ℝ) :
    (lorentzGenVec b x)ᵀ * eta24 + eta24 * lorentzGenVec b x = 0 := by
  ext i j
  rw [Matrix.zero_apply]
  fin_cases i
  · exact lorentzGenVec_so24_row0 b x j
  · exact lorentzGenVec_so24_row1 b x j
  · exact lorentzGenVec_so24_row2 b x j
  · exact lorentzGenVec_so24_row3 b x j
  · exact lorentzGenVec_so24_row4 b x j
  · exact lorentzGenVec_so24_row5 b x j

theorem transGen_mul_apply (x y : Fin 4 → ℝ) (i j : Fin 6) :
    (transGen x * transGen y) i j =
      if i = 5 ∧ j = 0 then -minkowskiDot x y else 0 := by
  fin_cases i <;> fin_cases j <;>
    simp [transGen, minkowskiDot, Matrix.mul_apply, Fin.sum_univ_six] <;>
    ring

theorem transGen_comm (x y : Fin 4 → ℝ) :
    transGen x * transGen y = transGen y * transGen x := by
  ext i j
  rw [transGen_mul_apply, transGen_mul_apply, minkowskiDot_comm]

theorem transGen_cube_eq_zero (x y z : Fin 4 → ℝ) :
    transGen x * transGen y * transGen z = 0 := by
  ext i j
  rw [Matrix.mul_apply, Fin.sum_univ_six]
  simp only [transGen_mul_apply, Matrix.zero_apply]
  fin_cases i <;> fin_cases j <;> simp [transGen]

private lemma H5_141_eq : H5_141 = p1_141 - p3_141 := rfl

private lemma conformal_comm_row0 (b x : Fin 4 → ℝ) (j : Fin 6) :
    (specConfGen b * transGen x - transGen x * specConfGen b) 0 j =
      (-(minkowskiDot b x) • (p1_141 - p3_141) + lorentzGenVec b x) 0 j := by
  fin_cases j <;>
    simp only [specConfGen, transGen, minkowskiDot, p1_141, p3_141, lorentzGenVec,
      Matrix.sub_apply, Matrix.add_apply, Matrix.mul_apply, Matrix.smul_apply, Matrix.of_apply,
      smul_eq_mul, Fin.sum_univ_six] <;>
    norm_num <;>
    simp only [sub_eq_add_neg, neg_add, neg_neg, mul_comm (x _)] <;>
    abel

private lemma conformal_comm_row1 (b x : Fin 4 → ℝ) (j : Fin 6) :
    (specConfGen b * transGen x - transGen x * specConfGen b) 1 j =
      (-(minkowskiDot b x) • (p1_141 - p3_141) + lorentzGenVec b x) 1 j := by
  fin_cases j <;>
    simp only [specConfGen, transGen, minkowskiDot, p1_141, p3_141, lorentzGenVec,
      Matrix.sub_apply, Matrix.add_apply, Matrix.mul_apply, Matrix.smul_apply, Matrix.of_apply,
      smul_eq_mul, Fin.sum_univ_six] <;>
    norm_num <;>
    simp only [sub_eq_add_neg, neg_add, neg_neg, mul_comm (x _)] <;>
    abel

private lemma conformal_comm_row2 (b x : Fin 4 → ℝ) (j : Fin 6) :
    (specConfGen b * transGen x - transGen x * specConfGen b) 2 j =
      (-(minkowskiDot b x) • (p1_141 - p3_141) + lorentzGenVec b x) 2 j := by
  fin_cases j <;>
    simp only [specConfGen, transGen, minkowskiDot, p1_141, p3_141, lorentzGenVec,
      Matrix.sub_apply, Matrix.add_apply, Matrix.mul_apply, Matrix.smul_apply, Matrix.of_apply,
      smul_eq_mul, Fin.sum_univ_six] <;>
    norm_num <;>
    simp only [sub_eq_add_neg, neg_add, neg_neg, mul_comm (x _)] <;>
    abel

private lemma conformal_comm_row3 (b x : Fin 4 → ℝ) (j : Fin 6) :
    (specConfGen b * transGen x - transGen x * specConfGen b) 3 j =
      (-(minkowskiDot b x) • (p1_141 - p3_141) + lorentzGenVec b x) 3 j := by
  fin_cases j <;>
    simp only [specConfGen, transGen, minkowskiDot, p1_141, p3_141, lorentzGenVec,
      Matrix.sub_apply, Matrix.add_apply, Matrix.mul_apply, Matrix.smul_apply, Matrix.of_apply,
      smul_eq_mul, Fin.sum_univ_six] <;>
    norm_num <;>
    simp only [sub_eq_add_neg, neg_add, neg_neg, mul_comm (x _)] <;>
    abel

private lemma conformal_comm_row4 (b x : Fin 4 → ℝ) (j : Fin 6) :
    (specConfGen b * transGen x - transGen x * specConfGen b) 4 j =
      (-(minkowskiDot b x) • (p1_141 - p3_141) + lorentzGenVec b x) 4 j := by
  fin_cases j <;>
    simp only [specConfGen, transGen, minkowskiDot, p1_141, p3_141, lorentzGenVec,
      Matrix.sub_apply, Matrix.add_apply, Matrix.mul_apply, Matrix.smul_apply, Matrix.of_apply,
      smul_eq_mul, Fin.sum_univ_six] <;>
    norm_num <;>
    simp only [sub_eq_add_neg, neg_add, neg_neg, mul_comm (x _)] <;>
    abel

private lemma conformal_comm_row5 (b x : Fin 4 → ℝ) (j : Fin 6) :
    (specConfGen b * transGen x - transGen x * specConfGen b) 5 j =
      (-(minkowskiDot b x) • (p1_141 - p3_141) + lorentzGenVec b x) 5 j := by
  fin_cases j <;>
    simp only [specConfGen, transGen, minkowskiDot, p1_141, p3_141, lorentzGenVec,
      Matrix.sub_apply, Matrix.add_apply, Matrix.mul_apply, Matrix.smul_apply, Matrix.of_apply,
      smul_eq_mul, Fin.sum_univ_six] <;>
    norm_num <;>
    simp only [sub_eq_add_neg, neg_add, neg_neg, mul_comm (x _)] <;>
    abel

/-- Exact conformal commutator `[K(b), P(x)] = -(b · x) H₅ + M(b, x)`. -/
theorem conformal_comm_bilinear (b x : Fin 4 → ℝ) :
    specConfGen b * transGen x - transGen x * specConfGen b =
      -(minkowskiDot b x) • H5_141 + lorentzGenVec b x := by
  rw [H5_141_eq]
  ext i j
  fin_cases i
  · exact conformal_comm_row0 b x j
  · exact conformal_comm_row1 b x j
  · exact conformal_comm_row2 b x j
  · exact conformal_comm_row3 b x j
  · exact conformal_comm_row4 b x j
  · exact conformal_comm_row5 b x j

/-- Basis conformal commutator `[K_μ, P_ν] = -(η_{1,3})_{μν} H₅ + M_{μν}`. -/
theorem conformal_comm_KP (μ ν : Fin 4) :
    specConfGen (stdBasis4 μ) * transGen (stdBasis4 ν) -
        transGen (stdBasis4 ν) * specConfGen (stdBasis4 μ) =
      -(eta13 μ ν) • H5_141 + lorentzGen μ ν := by
  rw [conformal_comm_bilinear, minkowskiDot_stdBasis4]
  rfl

/-- Reference null origin ray `e_+ = (1, 0, 0, 0, 0, 0)^T`. -/
def ePlus : Fin 6 → ℝ :=
  ![1, 0, 0, 0, 0, 0]

/-- Emergent homogeneous Klein-quadric ray `exp(x · P) e_+ = (1, x, -1/2 x²)`. -/
def kleinRay (x : Fin 4 → ℝ) : Fin 6 → ℝ :=
  ![1, x 0, x 1, x 2, x 3, -(1 / 2 : ℝ) * minkowskiNormSq x]

theorem kleinRay_eq (x : Fin 4 → ℝ) :
    (1 + transGen x + (1 / 2 : ℝ) • (transGen x * transGen x)) *ᵥ ePlus = kleinRay x := by
  ext i
  rw [Matrix.mulVec, dotProduct, Fin.sum_univ_six]
  fin_cases i <;>
    simp only [Matrix.add_apply, Matrix.one_apply, Matrix.smul_apply, smul_eq_mul,
      transGen_mul_apply] <;>
    simp [transGen, ePlus, kleinRay, minkowskiNormSq, minkowskiDot] <;>
    ring

theorem kleinRay_null (x : Fin 4 → ℝ) :
    dotProduct (kleinRay x) (eta24 *ᵥ kleinRay x) = 0 := by
  simp [dotProduct, Matrix.mulVec, Fin.sum_univ_six, eta24, kleinRay,
    minkowskiNormSq, minkowskiDot]
  ring

end
end Relativistic141

/-! ## Part 2: `𝒫₊(2)` ↔ Future Causal Cone, Weyl `H³` Hyperboloid & Iwasawa `AN` -/

section CausalConeP2
noncomputable section

/-- Pauli bijection `x ↦ ∑ x^μ σ_μ` sending `ℝ^{1,3}` onto `2 × 2` Hermitian matrices. -/
def pauliHerm (x : Fin 4 → ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  !![((x 0 : ℂ) + (x 3 : ℂ)), ((x 1 : ℂ) - Complex.I * (x 2 : ℂ));
     ((x 1 : ℂ) + Complex.I * (x 2 : ℂ)), ((x 0 : ℂ) - (x 3 : ℂ))]

theorem pauliHerm_conjTranspose (x : Fin 4 → ℝ) :
    (pauliHerm x)ᴴ = pauliHerm x := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [pauliHerm, Complex.conj_ofReal, Complex.conj_I] <;>
    ring

theorem pauliHerm_trace (x : Fin 4 → ℝ) :
    (pauliHerm x).trace = ((2 * x 0 : ℝ) : ℂ) := by
  simp [Matrix.trace, pauliHerm, Fin.sum_univ_two]
  push_cast
  ring

theorem pauliHerm_det (x : Fin 4 → ℝ) :
    (pauliHerm x).det = (minkowskiNormSq x : ℂ) := by
  rw [pauliHerm, Matrix.det_fin_two_of]
  dsimp only [minkowskiNormSq, minkowskiDot]
  push_cast
  ring_nf
  simp [Complex.I_sq]
  ring

theorem pauliHerm_null_iff (x : Fin 4 → ℝ) :
    (pauliHerm x).det = 0 ↔ x 0 ^ 2 = x 1 ^ 2 + x 2 ^ 2 + x 3 ^ 2 := by
  rw [pauliHerm_det, Complex.ofReal_eq_zero]
  dsimp only [minkowskiNormSq, minkowskiDot]
  constructor <;> intro h <;> linarith

/-- Weyl scale factor vs. unit-determinant `H³` 4-velocity hyperboloid split `X = τ · u · σ`. -/
theorem pauliHerm_weyl_split (x : Fin 4 → ℝ) (τ : ℝ) (hτ : τ ≠ 0)
    (hnorm : τ ^ 2 = minkowskiNormSq x) :
    let u : Fin 4 → ℝ := fun i => x i / τ
    minkowskiNormSq u = 1 ∧ pauliHerm x = (τ : ℂ) • pauliHerm u := by
  intro u
  have hu : minkowskiNormSq u = 1 := by
    dsimp only [minkowskiNormSq, minkowskiDot, u]
    have hτ2 : τ ^ 2 ≠ 0 := pow_ne_zero 2 hτ
    field_simp [hτ, hτ2]
    dsimp only [minkowskiNormSq, minkowskiDot] at hnorm
    linarith
  have hmat : pauliHerm x = (τ : ℂ) • pauliHerm u := by
    have hτC : (τ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hτ
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [pauliHerm, u] <;>
      field_simp [hτC] <;>
      ring
  exact ⟨hu, hmat⟩

/-- `SL(2, ℂ)` acts on `Herm(2)` preserving the Lorentz quadratic form `det (pauliHerm x)`. -/
theorem sl2c_preserves_det (g : Matrix (Fin 2) (Fin 2) ℂ) (hg : g.det = 1) (x : Fin 4 → ℝ) :
    (g * pauliHerm x * gᴴ).det = (pauliHerm x).det := by
  rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_conjTranspose, hg, star_one, one_mul, mul_one]

/-- Lower-triangular Iwasawa `A * N` factor has exact unipotent radical `(N - 1)² = 0`
and unimodular Hermitian image `(A * N) * (A * N)ᴴ`. -/
theorem iwasawa_AN_unipotent_and_det (a₁ a₂ : ℝ) (z : ℂ) (ha : a₁ * a₂ = 1) :
    let A : Matrix (Fin 2) (Fin 2) ℂ := !![(a₁ : ℂ), 0; 0, (a₂ : ℂ)]
    let N : Matrix (Fin 2) (Fin 2) ℂ := !![1, 0; z, 1]
    (N - 1) * (N - 1) = 0 ∧ (A * N).det = 1 ∧ ((A * N) * (A * N)ᴴ).det = 1 := by
  intro A N
  have hN : (N - 1) * (N - 1) = 0 := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [N, Matrix.mul_apply, Fin.sum_univ_two]
  have hAN : (A * N).det = 1 := by
    rw [Matrix.det_mul, Matrix.det_fin_two_of, Matrix.det_fin_two_of]
    simp only [mul_zero, sub_zero, zero_mul, mul_one]
    calc
      (a₁ : ℂ) * (a₂ : ℂ) = ((a₁ * a₂ : ℝ) : ℂ) := by push_cast; rfl
      _ = ((1 : ℝ) : ℂ) := by rw [ha]
      _ = 1 := Complex.ofReal_one
  have hgram : ((A * N) * (A * N)ᴴ).det = 1 := by
    rw [Matrix.det_mul, Matrix.det_conjTranspose, hAN, star_one, mul_one]
  exact ⟨hN, hAN, hgram⟩

end
end CausalConeP2

/-! ## Part 3: The `(6, 2)` vs. `(4, 4)` Doubling Fork & Brauer–Wall Cancellation -/

section BrauerWallDoubling

/-- Brauer–Wall `ℤ/8ℤ` class `(p - q) mod 8` of a real Clifford algebra `Cl(p, q)`. -/
def brauerWallClass (p q : ℕ) : ZMod 8 :=
  (p : ZMod 8) - (q : ZMod 8)

theorem brauerWall_add (p₁ q₁ p₂ q₂ : ℕ) :
    brauerWallClass (p₁ + p₂) (q₁ + q₂) =
      brauerWallClass p₁ q₁ + brauerWallClass p₂ q₂ := by
  dsimp only [brauerWallClass]
  push_cast
  ring

/-- Same-sign doubling `(3, 1) ⊕ (3, 1) = (6, 2)` lands in quaternionic class `4 : ZMod 8`. -/
theorem brauerWall_same_sign_62 :
    brauerWallClass (3 + 3) (1 + 1) = 4 := by
  decide

/-- Opposite-sign Krein/Keldysh flip `(3, 1) ⊕ (1, 3) = (4, 4)` cancels to `0 : ZMod 8`. -/
theorem brauerWall_keldysh_flip_44 :
    brauerWallClass (3 + 1) (1 + 3) = 0 := by
  decide

/-- Same-sign `(6, 2)` quadratic form on `ℝ^{3,1} ⊕ ℝ^{3,1}`. -/
noncomputable def Q62 (x y : Fin 4 → ℝ) : ℝ :=
  minkowskiNormSq x + minkowskiNormSq y

theorem Q62_diag (x : Fin 4 → ℝ) :
    Q62 x x = 2 * minkowskiNormSq x := by
  dsimp only [Q62]
  ring

end BrauerWallDoubling

/-! ## Part 4: Schwinger–Keldysh Para-Kähler Polarization on `ℝ^{4, 4}` -/

section KeldyshParaKahler
noncomputable section

/-- Split `(4, 4)` Krein quadratic form `x_fwd² - x_back²` on `ℝ^{3,1}_fwd ⊕ ℝ^{1,3}_back`. -/
def Q44 (x_fwd x_back : Fin 4 → ℝ) : ℝ :=
  minkowskiNormSq x_fwd - minkowskiNormSq x_back

/-- Keldysh classical coordinate `x_cl = (1/2) (x_fwd + x_back)`. -/
def xCl (x_fwd x_back : Fin 4 → ℝ) : Fin 4 → ℝ :=
  fun i => (1 / 2 : ℝ) * (x_fwd i + x_back i)

/-- Keldysh quantum coordinate `x_q = x_fwd - x_back`. -/
def xQ (x_fwd x_back : Fin 4 → ℝ) : Fin 4 → ℝ :=
  fun i => x_fwd i - x_back i

/-- Exact Keldysh off-diagonal pairing `Q₄,₄(x_fwd, x_back) = 2 x_cl · x_q`. -/
theorem Q44_eq_two_keldysh_dot (x_fwd x_back : Fin 4 → ℝ) :
    Q44 x_fwd x_back = 2 * minkowskiDot (xCl x_fwd x_back) (xQ x_fwd x_back) := by
  dsimp only [Q44, minkowskiNormSq, minkowskiDot, xCl, xQ]
  ring

/-- The classical diagonal `x_q = 0` (`x_fwd = x_back`) is an exact maximal `Q₄,₄`-isotropic sheet. -/
theorem Q44_diag_isotropic (x : Fin 4 → ℝ) :
    Q44 x x = 0 := by
  dsimp only [Q44]
  ring

/-- The quantum anti-diagonal `x_cl = 0` (`x_back = -x_fwd`) is an exact maximal `Q₄,₄`-isotropic sheet. -/
theorem Q44_antidiag_isotropic (x : Fin 4 → ℝ) :
    Q44 x (-x) = 0 := by
  dsimp only [Q44, minkowskiNormSq, minkowskiDot, Pi.neg_apply]
  ring

/-- `(4, 4)` null cone equivalence: `Q₄,₄ = 0` iff equal mass shell `x_fwd² = x_back²`. -/
theorem Q44_null_iff_equal_mass_shell (x_fwd x_back : Fin 4 → ℝ) :
    Q44 x_fwd x_back = 0 ↔ minkowskiNormSq x_fwd = minkowskiNormSq x_back := by
  dsimp only [Q44]
  exact sub_eq_zero

theorem keldysh_reconstruct_fwd (x_fwd x_back : Fin 4 → ℝ) (i : Fin 4) :
    xCl x_fwd x_back i + (1 / 2 : ℝ) * xQ x_fwd x_back i = x_fwd i := by
  dsimp only [xCl, xQ]
  ring

theorem keldysh_reconstruct_back (x_fwd x_back : Fin 4 → ℝ) (i : Fin 4) :
    xCl x_fwd x_back i - (1 / 2 : ℝ) * xQ x_fwd x_back i = x_back i := by
  dsimp only [xCl, xQ]
  ring

theorem keldysh_swap_anti_isometry (x_fwd x_back : Fin 4 → ℝ) :
    Q44 x_back x_fwd = -Q44 x_fwd x_back := by
  dsimp only [Q44]
  ring

end
end KeldyshParaKahler

/-! ## Part 5: Circularly Polarized Pauli Algebra & Total Spin Casimir `S² = (3/4) I₂` -/

section CircularPauliSpinCasimir
noncomputable section

private theorem i_mul_i : Complex.I * Complex.I = -1 := by
  rw [← sq, Complex.I_sq]

/-- Pauli identity matrix `σ₀ = I₂`. -/
def sigma0 : Matrix (Fin 2) (Fin 2) ℂ :=
  !![(1 : ℂ), 0; 0, 1]

/-- Pauli matrix `σ₁`. -/
def sigma1 : Matrix (Fin 2) (Fin 2) ℂ :=
  !![(0 : ℂ), 1; 1, 0]

/-- Pauli matrix `σ₂`. -/
def sigma2 : Matrix (Fin 2) (Fin 2) ℂ :=
  !![(0 : ℂ), -Complex.I; Complex.I, 0]

/-- Pauli matrix `σ₃`. -/
def sigma3 : Matrix (Fin 2) (Fin 2) ℂ :=
  !![(1 : ℂ), 0; 0, -1]

/-- Circularly polarized raising operator `σ₊ = (1/2) (σ₁ + i σ₂)`. -/
def sigmaPlus : Matrix (Fin 2) (Fin 2) ℂ :=
  (1 / 2 : ℂ) • (sigma1 + Complex.I • sigma2)

/-- Circularly polarized lowering operator `σ₋ = (1/2) (σ₁ - i σ₂)`. -/
def sigmaMinus : Matrix (Fin 2) (Fin 2) ℂ :=
  (1 / 2 : ℂ) • (sigma1 - Complex.I • sigma2)

theorem sigmaPlus_eq :
    sigmaPlus = !![(0 : ℂ), 1; 0, 0] := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [sigmaPlus, sigma1, sigma2, mul_neg, i_mul_i] <;>
    norm_num

theorem sigmaMinus_eq :
    sigmaMinus = !![(0 : ℂ), 0; 1, 0] := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [sigmaMinus, sigma1, sigma2, mul_neg, i_mul_i] <;>
    norm_num

/-- Spin-`1/2` generator `S₁ = (1/2) σ₁`. -/
def S1 : Matrix (Fin 2) (Fin 2) ℂ := (1 / 2 : ℂ) • sigma1

/-- Spin-`1/2` generator `S₂ = (1/2) σ₂`. -/
def S2 : Matrix (Fin 2) (Fin 2) ℂ := (1 / 2 : ℂ) • sigma2

/-- Spin-`1/2` generator `S₃ = (1/2) σ₃`. -/
def S3 : Matrix (Fin 2) (Fin 2) ℂ := (1 / 2 : ℂ) • sigma3

/-- Spherical raising spin operator `S₊ = S₁ + i S₂`. -/
def Splus : Matrix (Fin 2) (Fin 2) ℂ := S1 + Complex.I • S2

/-- Spherical lowering spin operator `S₋ = S₁ - i S₂`. -/
def Sminus : Matrix (Fin 2) (Fin 2) ℂ := S1 - Complex.I • S2

/-- Total spin quadratic Casimir `S² = S₁² + S₂² + S₃²`. -/
def spinCasimir : Matrix (Fin 2) (Fin 2) ℂ :=
  S1 * S1 + S2 * S2 + S3 * S3

theorem Splus_eq_sigmaPlus : Splus = sigmaPlus := by
  dsimp only [Splus, S1, S2, sigmaPlus]
  rw [smul_add, smul_comm]

theorem Sminus_eq_sigmaMinus : Sminus = sigmaMinus := by
  dsimp only [Sminus, S1, S2, sigmaMinus]
  rw [smul_sub, smul_comm]

theorem sigmaPlus_sq : sigmaPlus * sigmaPlus = 0 := by
  rw [sigmaPlus_eq]
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_two]

theorem sigmaMinus_sq : sigmaMinus * sigmaMinus = 0 := by
  rw [sigmaMinus_eq]
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_two]

theorem sigmaPlus_conjTranspose : sigmaPlusᴴ = sigmaMinus := by
  rw [sigmaPlus_eq, sigmaMinus_eq]
  ext i j; fin_cases i <;> fin_cases j <;> simp

theorem sigmaMinus_conjTranspose : sigmaMinusᴴ = sigmaPlus := by
  rw [sigmaPlus_eq, sigmaMinus_eq]
  ext i j; fin_cases i <;> fin_cases j <;> simp

theorem comm_S3_Splus : S3 * Splus - Splus * S3 = Splus := by
  rw [Splus_eq_sigmaPlus, sigmaPlus_eq]
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [S3, sigma3, Matrix.mul_apply, Fin.sum_univ_two] <;>
    norm_num

theorem comm_S3_Sminus : S3 * Sminus - Sminus * S3 = -Sminus := by
  rw [Sminus_eq_sigmaMinus, sigmaMinus_eq]
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [S3, sigma3, Matrix.mul_apply, Fin.sum_univ_two] <;>
    norm_num

theorem comm_Splus_Sminus : Splus * Sminus - Sminus * Splus = (2 : ℂ) • S3 := by
  rw [Splus_eq_sigmaPlus, Sminus_eq_sigmaMinus, sigmaPlus_eq, sigmaMinus_eq]
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [S3, sigma3, Matrix.mul_apply, Fin.sum_univ_two] <;>
    norm_num

theorem anticomm_Splus_Sminus : Splus * Sminus + Sminus * Splus = 1 := by
  rw [Splus_eq_sigmaPlus, Sminus_eq_sigmaMinus, sigmaPlus_eq, sigmaMinus_eq]
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_two]

theorem spinCasimir_eq_three_quarters :
    spinCasimir = (3 / 4 : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
  ext i j; fin_cases i <;> fin_cases j <;>
    (simp [spinCasimir, S1, S2, S3, sigma1, sigma2, sigma3,
      Matrix.mul_apply, Fin.sum_univ_two, mul_neg] <;>
      ring_nf <;>
      simp [Complex.I_sq] <;>
      norm_num)

theorem spinCasimir_eq_circular :
    spinCasimir = (1 / 2 : ℂ) • (Splus * Sminus + Sminus * Splus) + S3 * S3 := by
  rw [spinCasimir_eq_three_quarters, anticomm_Splus_Sminus]
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [S3, sigma3, Matrix.mul_apply, Fin.sum_univ_two] <;>
    norm_num

theorem spinCasimir_central (M : Matrix (Fin 2) (Fin 2) ℂ) :
    spinCasimir * M = M * spinCasimir := by
  rw [spinCasimir_eq_three_quarters, smul_mul_assoc, mul_smul_comm, one_mul, mul_one]

/-- Circularly polarized expansion of `pauliHerm x = x₀ σ₀ + x₃ σ₃ + (x₁ - i x₂) σ₊ + (x₁ + i x₂) σ₋`. -/
theorem pauliHerm_eq_circular (x : Fin 4 → ℝ) :
    pauliHerm x =
      (x 0 : ℂ) • sigma0 + (x 3 : ℂ) • sigma3 +
        ((x 1 : ℂ) - Complex.I * (x 2 : ℂ)) • sigmaPlus +
        ((x 1 : ℂ) + Complex.I * (x 2 : ℂ)) • sigmaMinus := by
  rw [sigmaPlus_eq, sigmaMinus_eq]
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [pauliHerm, sigma0, sigma3] <;>
    ring

end
end CircularPauliSpinCasimir

/-! ## Part 6: Pauli–Minkowski Soldering, Circular / Newman–Penrose Transition & Cartan Weights -/

section PauliSolderingNewmanPenrose
noncomputable section

/-- Indexed Cartesian Pauli soldering vector `σ_μ = (I₂, σ₁, σ₂, σ₃)`. -/
def sigmaVec (μ : Fin 4) : Matrix (Fin 2) (Fin 2) ℂ :=
  match μ with
  | 0 => sigma0
  | 1 => sigma1
  | 2 => sigma2
  | 3 => sigma3

/-- Indexed conjugate Pauli vector `σ̄_μ = (I₂, -σ₁, -σ₂, -σ₃)`. -/
def sigmaBarVec (μ : Fin 4) : Matrix (Fin 2) (Fin 2) ℂ :=
  match μ with
  | 0 => sigma0
  | 1 => -sigma1
  | 2 => -sigma2
  | 3 => -sigma3

/-- Weyl–Clifford soldering anticommutator `σ_μ σ̄_ν + σ_ν σ̄_μ = 2 η_{μν} I₂`. -/
theorem weyl_clifford_anticomm (μ ν : Fin 4) :
    sigmaVec μ * sigmaBarVec ν + sigmaVec ν * sigmaBarVec μ =
      ((2 * eta13 μ ν : ℝ) : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
  fin_cases μ <;> fin_cases ν <;>
    (ext i j; fin_cases i <;> fin_cases j <;>
      simp [sigmaVec, sigmaBarVec, sigma0, sigma1, sigma2, sigma3, eta13, sig13,
        Matrix.diagonal_apply, Matrix.mul_apply, Fin.sum_univ_two, mul_neg, i_mul_i] <;>
      norm_num)

/-- Trace metric pairing `Tr(σ_μ σ̄_ν) = 2 η_{μν}`. -/
theorem weyl_trace_eta (μ ν : Fin 4) :
    (sigmaVec μ * sigmaBarVec ν).trace = ((2 * eta13 μ ν : ℝ) : ℂ) := by
  fin_cases μ <;> fin_cases ν <;>
    (simp [Matrix.trace, sigmaVec, sigmaBarVec, sigma0, sigma1, sigma2, sigma3, eta13, sig13,
      Matrix.diagonal_apply, Matrix.mul_apply, Fin.sum_univ_two, mul_neg, i_mul_i] <;>
      norm_num)

/-- Dual trace Kronecker pairing `Tr(σ_μ σ̄^ν) = Tr(σ_μ σ_ν) = 2 δ_μ^ν`. -/
theorem weyl_trace_delta (μ ν : Fin 4) :
    (sigmaVec μ * sigmaVec ν).trace = if μ = ν then (2 : ℂ) else 0 := by
  fin_cases μ <;> fin_cases ν <;>
    (simp [Matrix.trace, sigmaVec, sigma0, sigma1, sigma2, sigma3,
      Matrix.mul_apply, Fin.sum_univ_two, mul_neg, i_mul_i] <;>
      norm_num)

/-- Conjugate soldered matrix `V̄ = x⁰ σ₀ - x¹ σ₁ - x² σ₂ - x³ σ₃ = adj(V)`. -/
def pauliHermBar (x : Fin 4 → ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  !![((x 0 : ℂ) - (x 3 : ℂ)), (-(x 1 : ℂ) + Complex.I * (x 2 : ℂ));
     (-(x 1 : ℂ) - Complex.I * (x 2 : ℂ)), ((x 0 : ℂ) + (x 3 : ℂ))]

theorem pauliHerm_mul_bar (x : Fin 4 → ℝ) :
    pauliHerm x * pauliHermBar x = (minkowskiNormSq x : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
  ext i j; fin_cases i <;> fin_cases j <;>
    (simp [pauliHerm, pauliHermBar, minkowskiNormSq, minkowskiDot,
      Matrix.mul_apply, Fin.sum_univ_two] <;>
      push_cast <;>
      ring_nf <;>
      simp [Complex.I_sq] <;>
      ring)

theorem pauliHerm_trace_dot (u v : Fin 4 → ℝ) :
    (pauliHerm u * pauliHermBar v).trace = ((2 * minkowskiDot u v : ℝ) : ℂ) := by
  simp [Matrix.trace, pauliHerm, pauliHermBar, minkowskiDot,
    Matrix.mul_apply, Fin.sum_univ_two]
  push_cast
  ring_nf
  simp [Complex.I_sq]
  ring

theorem pauliHerm_recover_coord (x : Fin 4 → ℝ) (μ : Fin 4) :
    (1 / 2 : ℂ) * (pauliHerm x * sigmaVec μ).trace = (x μ : ℂ) := by
  fin_cases μ <;>
    (simp [Matrix.trace, pauliHerm, sigmaVec, sigma0, sigma1, sigma2, sigma3,
      Fin.sum_univ_two, mul_neg] <;>
      ring_nf <;>
      simp [Complex.I_sq] <;>
      ring)

/-- `4 × 4` block-unitary transition matrix `U_{Cart → circ}` (for `c = 1 / √2`, i.e. `2 c² = 1`). -/
def U_cartToCirc (c : ℝ) : Matrix (Fin 4) (Fin 4) ℂ :=
  (c : ℂ) • !![1, 1, 0, 0;
                 1, -1, 0, 0;
                 0, 0, 1, -Complex.I;
                 0, 0, 1, Complex.I]

/-- Minkowski metric `diag(+1, -1, -1, -1)` in reordered `(v⁰, v³; v¹, v²)` coordinates. -/
def eta13_reordered : Matrix (Fin 4) (Fin 4) ℂ :=
  !![1, 0, 0, 0;
     0, -1, 0, 0;
     0, 0, -1, 0;
     0, 0, 0, -1]

/-- Newman–Penrose off-diagonal split-Krein metric `η_NP`. -/
def etaNP : Matrix (Fin 4) (Fin 4) ℂ :=
  !![0, 1, 0, 0;
     1, 0, 0, 0;
     0, 0, 0, -1;
     0, 0, -1, 0]

theorem U_cartToCirc_unitary (c : ℝ) (hc : 2 * c ^ 2 = 1) :
    U_cartToCirc c * (U_cartToCirc c)ᴴ = 1 ∧ (U_cartToCirc c)ᴴ * U_cartToCirc c = 1 := by
  have hcC : (c : ℂ) ^ 2 = 1 / 2 := by
    have h : (2 : ℂ) * (c : ℂ) ^ 2 = 1 := by exact_mod_cast hc
    linear_combination (1 / 2 : ℂ) * h
  constructor <;>
    (ext i j; fin_cases i <;> fin_cases j <;>
      simp [U_cartToCirc, Matrix.mul_apply, Fin.sum_univ_four,
        Complex.conj_ofReal, Complex.conj_I] <;>
      ring_nf <;>
      (try simp [Complex.I_sq, hcC]) <;>
      (try norm_num))

theorem U_cartToCirc_metric_to_etaNP (c : ℝ) (hc : 2 * c ^ 2 = 1) :
    U_cartToCirc c * eta13_reordered * (U_cartToCirc c)ᵀ = etaNP := by
  have hcC : (c : ℂ) ^ 2 = 1 / 2 := by
    have h : (2 : ℂ) * (c : ℂ) ^ 2 = 1 := by exact_mod_cast hc
    linear_combination (1 / 2 : ℂ) * h
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [U_cartToCirc, eta13_reordered, etaNP, Matrix.mul_apply, Fin.sum_univ_four] <;>
    ring_nf <;>
    (try simp [Complex.I_sq, hcC]) <;>
    (try norm_num)

/-- Spin-up outer product `P_↑ = o ō^T` in the real `Cl(1, 1)` circular basis. -/
def P_up : Matrix (Fin 2) (Fin 2) ℂ :=
  !![(1 : ℂ), 0; 0, 0]

/-- Spin-down outer product `P_↓ = ι ῑ^T` in the real `Cl(1, 1)` circular basis. -/
def P_down : Matrix (Fin 2) (Fin 2) ℂ :=
  !![(0 : ℂ), 0; 0, 1]

/-- Real rank-1 circular / Newman–Penrose decomposition
`V = (x⁰ + x³) P_↑ + (x⁰ - x³) P_↓ + (x¹ - i x²) σ₊ + (x¹ + i x²) σ₋`. -/
theorem pauliHerm_eq_np_basis (x : Fin 4 → ℝ) :
    pauliHerm x =
      ((x 0 + x 3 : ℝ) : ℂ) • P_up + ((x 0 - x 3 : ℝ) : ℂ) • P_down +
        ((x 1 : ℂ) - Complex.I * (x 2 : ℂ)) • sigmaPlus +
        ((x 1 : ℂ) + Complex.I * (x 2 : ℂ)) • sigmaMinus := by
  rw [sigmaPlus_eq, sigmaMinus_eq]
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [pauliHerm, P_up, P_down] <;>
    push_cast <;>
    ring

/-- Cartan subgroup element `diag(r u, r⁻¹ ū)` (`r ≠ 0`, `|u| = 1`) combining a `z`-boost and `z`-rotation. -/
def cartanMat (r : ℝ) (u : ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  !![(r : ℂ) * u, 0; 0, (r⁻¹ : ℂ) * star u]

theorem cartanMat_det (r : ℝ) (hr : r ≠ 0) (u : ℂ) (hu : u * star u = 1) :
    (cartanMat r u).det = 1 := by
  rw [cartanMat, Matrix.det_fin_two_of]
  simp only [mul_zero, sub_zero]
  have hrC : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr
  calc
    (r : ℂ) * u * ((r : ℂ)⁻¹ * star u) = ((r : ℂ) * (r : ℂ)⁻¹) * (u * star u) := by ring
    _ = 1 * 1 := by rw [mul_inv_cancel₀ hrC, hu]
    _ = 1 := one_mul 1

/-- Boost weight `+1`, helicity `0`: `A P_↑ Aᴴ = r² P_↑`. -/
theorem cartan_act_Pup (r : ℝ) (u : ℂ) (hu : u * star u = 1) :
    cartanMat r u * P_up * (cartanMat r u)ᴴ = ((r ^ 2 : ℝ) : ℂ) • P_up := by
  have hu' : u * starRingEnd ℂ u = 1 := hu
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [cartanMat, P_up, Matrix.mul_apply, Fin.sum_univ_two, Complex.conj_ofReal]
  push_cast
  linear_combination (r : ℂ) ^ 2 * hu'

/-- Boost weight `-1`, helicity `0`: `A P_↓ Aᴴ = r⁻² P_↓`. -/
theorem cartan_act_Pdown (r : ℝ) (u : ℂ) (hu : u * star u = 1) :
    cartanMat r u * P_down * (cartanMat r u)ᴴ = (((r ^ 2)⁻¹ : ℝ) : ℂ) • P_down := by
  have hu' : u * starRingEnd ℂ u = 1 := hu
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [cartanMat, P_down, Matrix.mul_apply, Fin.sum_univ_two, Complex.conj_ofReal]
  push_cast
  rw [← inv_pow]
  linear_combination ((r : ℂ)⁻¹ ^ 2) * hu'

/-- Boost weight `0`, helicity `+1`: `A σ₊ Aᴴ = u² σ₊`. -/
theorem cartan_act_sigmaPlus (r : ℝ) (hr : r ≠ 0) (u : ℂ) :
    cartanMat r u * sigmaPlus * (cartanMat r u)ᴴ = (u ^ 2) • sigmaPlus := by
  have hrC : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr
  rw [sigmaPlus_eq]
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [cartanMat, Matrix.mul_apply, Fin.sum_univ_two, Complex.conj_ofReal]
  field_simp

/-- Boost weight `0`, helicity `-1`: `A σ₋ Aᴴ = ū² σ₋`. -/
theorem cartan_act_sigmaMinus (r : ℝ) (hr : r ≠ 0) (u : ℂ) :
    cartanMat r u * sigmaMinus * (cartanMat r u)ᴴ = (star u ^ 2) • sigmaMinus := by
  have hrC : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr
  rw [sigmaMinus_eq]
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [cartanMat, Matrix.mul_apply, Fin.sum_univ_two, Complex.conj_ofReal]
  field_simp

/-- Explicit non-commutativity witness in the `2 × 2` Pauli/Peirce algebra:
`P_↑ σ₊ = σ₊ ≠ 0 = σ₊ P_↑`. -/
theorem peirce_noncomm_witness : P_up * sigmaPlus ≠ sigmaPlus * P_up := by
  intro h
  have h01 := congrFun (congrFun h 0) 1
  rw [sigmaPlus_eq] at h01
  simp [P_up, Matrix.mul_apply, Fin.sum_univ_two] at h01

/-- Existential non-commutativity witnesses covering all concrete matrix carriers in this file. -/
theorem mat2_complex_noncomm_witness :
    ∃ A B : Matrix (Fin 2) (Fin 2) ℂ, A * B ≠ B * A :=
  ⟨P_up, sigmaPlus, peirce_noncomm_witness⟩

theorem mat4_real_noncomm_witness :
    ∃ A B : Matrix (Fin 4) (Fin 4) ℝ, A * B ≠ B * A := by
  let E01 : Matrix (Fin 4) (Fin 4) ℝ := Matrix.of fun i j => if i = 0 ∧ j = 1 then 1 else 0
  refine ⟨eta13, E01, ?_⟩
  intro h
  have h01 := congrFun (congrFun h 0) 1
  simp [eta13, sig13, E01, Matrix.mul_apply, Fin.sum_univ_four] at h01
  norm_num at h01

theorem mat6_real_noncomm_witness :
    ∃ A B : Matrix (Fin 6) (Fin 6) ℝ, A * B ≠ B * A := by
  let E01 : Matrix (Fin 6) (Fin 6) ℝ := Matrix.of fun i j => if i = 0 ∧ j = 1 then 1 else 0
  refine ⟨p1_141, E01, ?_⟩
  intro h
  have h01 := congrFun (congrFun h 0) 1
  simp [p1_141, E01, Matrix.mul_apply, Fin.sum_univ_six] at h01

theorem mat4_complex_noncomm_witness :
    ∃ A B : Matrix (Fin 4) (Fin 4) ℂ, A * B ≠ B * A := by
  refine ⟨etaNP, eta13_reordered, ?_⟩
  intro h
  have h01 := congrFun (congrFun h 0) 1
  simp [etaNP, eta13_reordered, Matrix.mul_apply, Fin.sum_univ_four] at h01
  norm_num at h01

theorem mat2_ring_noncomm_witness {K : Type*} [CommRing K] [Nontrivial K] :
    ∃ A B : Matrix (Fin 2) (Fin 2) K, A * B ≠ B * A := by
  refine ⟨!![0, 1; 0, 0], !![0, 0; 1, 0], ?_⟩
  intro h
  have h00 := congrArg (fun M : Matrix (Fin 2) (Fin 2) K => M 0 0) h
  simp [Matrix.mul_apply, Fin.sum_univ_two] at h00

theorem mat3_ring_noncomm_witness {K : Type*} [CommRing K] [Nontrivial K] :
    ∃ A B : Matrix (Fin 3) (Fin 3) K, A * B ≠ B * A := by
  refine ⟨!![0, 1, 0; 0, 0, 0; 0, 0, 0], !![0, 0, 0; 1, 0, 0; 0, 0, 0], ?_⟩
  intro h
  have h00 := congrArg (fun M : Matrix (Fin 3) (Fin 3) K => M 0 0) h
  simp [Matrix.mul_apply, Fin.sum_univ_three] at h00

end
end PauliSolderingNewmanPenrose

/-! ## Part 7: Lightcone/Screen Peirce Split & Weyl-Invariant DeWitt Supermetric -/

section PeirceDeWittSplit
noncomputable section

/-- Longitudinal lightcone diagonal Peirce projection `P_↑ M P_↑ + P_↓ M P_↓`. -/
def peirceDiag2 (M : Matrix (Fin 2) (Fin 2) ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  P_up * M * P_up + P_down * M * P_down

/-- Transverse circular-polarization off-diagonal Peirce projection `P_↑ M P_↓ + P_↓ M P_↑`. -/
def peirceOffDiag2 (M : Matrix (Fin 2) (Fin 2) ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  P_up * M * P_down + P_down * M * P_up

theorem peirce2_decomp (M : Matrix (Fin 2) (Fin 2) ℂ) :
    peirceDiag2 M + peirceOffDiag2 M = M := by
  have hsum : P_up + P_down = 1 := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [P_up, P_down]
  calc
    peirceDiag2 M + peirceOffDiag2 M
        = (P_up + P_down) * M * (P_up + P_down) := by
          dsimp only [peirceDiag2, peirceOffDiag2]
          noncomm_ring
    _ = M := by rw [hsum, one_mul, mul_one]

theorem peirceDiag2_pauliHerm (x : Fin 4 → ℝ) :
    peirceDiag2 (pauliHerm x) =
      ((x 0 + x 3 : ℝ) : ℂ) • P_up + ((x 0 - x 3 : ℝ) : ℂ) • P_down := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [peirceDiag2, pauliHerm, P_up, P_down]

theorem peirceOffDiag2_pauliHerm (x : Fin 4 → ℝ) :
    peirceOffDiag2 (pauliHerm x) =
      ((x 1 : ℂ) - Complex.I * (x 2 : ℂ)) • sigmaPlus +
        ((x 1 : ℂ) + Complex.I * (x 2 : ℂ)) • sigmaMinus := by
  rw [sigmaPlus_eq, sigmaMinus_eq]
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [peirceOffDiag2, pauliHerm, P_up, P_down]

/-- DeWitt supermetric quadratic form (`λ = 1`): `Tr(X²) - (Tr X)²`. -/
def dewittQuad (X : Matrix (Fin 2) (Fin 2) ℂ) : ℂ :=
  (X * X).trace - X.trace ^ 2

/-- Exact `2 × 2` DeWitt–determinant identity `Tr(X²) - (Tr X)² = -2 det(X)`. -/
theorem dewittQuad_eq_neg_two_det (X : Matrix (Fin 2) (Fin 2) ℂ) :
    dewittQuad X = -2 * X.det := by
  rw [dewittQuad, Matrix.trace, Matrix.trace, Matrix.det_fin_two]
  simp [Matrix.mul_apply, Fin.sum_univ_two]
  ring

/-- DeWitt supermetric splits `pauliHerm x` into negative-norm Weyl trace (`x₀`) and
positive-norm shear (`x₁, x₂, x₃`). -/
theorem dewittQuad_pauliHerm (x : Fin 4 → ℝ) :
    dewittQuad (pauliHerm x) =
      ((-2 * x 0 ^ 2 + 2 * (x 1 ^ 2 + x 2 ^ 2 + x 3 ^ 2) : ℝ) : ℂ) := by
  rw [dewittQuad_eq_neg_two_det, pauliHerm_det]
  dsimp only [minkowskiNormSq, minkowskiDot]
  push_cast
  ring

/-- Unnormalized-cone DeWitt metric `G_{DW, V}(δV, δV) = Tr((V⁻¹ δV)²) - Tr(V⁻¹ δV)²`. -/
def dewittConeQuad (Vinv dV : Matrix (Fin 2) (Fin 2) ℂ) : ℂ :=
  dewittQuad (Vinv * dV)

theorem dewittConeQuad_weyl_invariant (c : ℂ) (hc : c ≠ 0)
    (Vinv dV : Matrix (Fin 2) (Fin 2) ℂ) :
    dewittConeQuad (c⁻¹ • Vinv) (c • dV) = dewittConeQuad Vinv dV := by
  dsimp only [dewittConeQuad]
  rw [smul_mul_assoc, mul_smul_comm, smul_smul, inv_mul_cancel₀ hc, one_smul]

theorem dewittConeQuad_eq_ratio (V Vinv dV : Matrix (Fin 2) (Fin 2) ℂ) (hinv : Vinv * V = 1) :
    dewittConeQuad Vinv dV = -2 * dV.det / V.det := by
  have hdet : Vinv.det * V.det = 1 := by
    rw [← Matrix.det_mul, hinv, Matrix.det_one]
  have hVinv : Vinv.det = (V.det)⁻¹ := eq_inv_of_mul_eq_one_left hdet
  dsimp only [dewittConeQuad]
  rw [dewittQuad_eq_neg_two_det, Matrix.det_mul, hVinv,
    mul_comm (V.det)⁻¹, ← mul_assoc, ← div_eq_mul_inv]

theorem dewittQuad_weyl_ray (dphi : ℂ) :
    dewittQuad (dphi • (1 : Matrix (Fin 2) (Fin 2) ℂ)) = -2 * dphi ^ 2 := by
  rw [dewittQuad_eq_neg_two_det, Matrix.det_fin_two]
  simp [← sq]

theorem dewittQuad_traceless_shear (X : Matrix (Fin 2) (Fin 2) ℂ) (htr : X.trace = 0) :
    dewittQuad X = (X * X).trace := by
  rw [dewittQuad, htr, zero_pow (by norm_num), sub_zero]

end
end PeirceDeWittSplit

/-! ## Part 8: Universal Volume Acceleration `(D log det)² + D²(log det) = -G_{DW}` -/

section UniversalVolumeAccelDeWitt

/-- Universal second-variation / volume-acceleration quadratic form
`Tr(X)² - Tr(X²) = -G_{DW}(X, X)` over any commutative ring `K` and dimension `n`. -/
def volAccelQuad {n : ℕ} {K : Type*} [CommRing K] (X : Matrix (Fin n) (Fin n) K) : K :=
  X.trace ^ 2 - (X * X).trace

/-- Orthogonal Weyl-trace / unimodular-shear split in arbitrary dimension `n`:
`volAccelQuad (δφ Iₙ + X₀) = (n² - n) δφ² - Tr(X₀²)` whenever `Tr(X₀) = 0`. -/
theorem volAccelQuad_weyl_shear_split {n : ℕ} {K : Type*} [CommRing K]
    (dphi : K) (X0 : Matrix (Fin n) (Fin n) K) (htr : X0.trace = 0) :
    volAccelQuad (dphi • (1 : Matrix (Fin n) (Fin n) K) + X0) =
      ((n : K) ^ 2 - (n : K)) * dphi ^ 2 - (X0 * X0).trace := by
  let I : Matrix (Fin n) (Fin n) K := 1
  have htr1 : (dphi • I + X0).trace = (n : K) * dphi := by
    rw [Matrix.trace_add, Matrix.trace_smul, htr, add_zero, Matrix.trace_one,
      Fintype.card_fin, smul_eq_mul, mul_comm]
  have hsq : (dphi • I + X0) * (dphi • I + X0) =
      (dphi ^ 2) • I + ((2 * dphi) • X0 + X0 * X0) := by
    simp only [I, add_mul, mul_add, smul_mul_assoc, mul_smul_comm, smul_add, smul_smul,
      one_mul, mul_one]
    rw [two_mul, add_smul, sq]
    abel
  have htr2 : ((dphi • I + X0) * (dphi • I + X0)).trace =
      (n : K) * dphi ^ 2 + (X0 * X0).trace := by
    rw [hsq, Matrix.trace_add, Matrix.trace_add, Matrix.trace_smul, Matrix.trace_smul,
      Matrix.trace_one, Fintype.card_fin, htr, smul_zero, zero_add, smul_eq_mul, mul_comm]
  dsimp only [volAccelQuad]
  rw [htr1, htr2]
  ring

/-- `n = 2` Minkowski `(1, 3)` coefficient `n(n - 1) = 2`: `2 δφ² - Tr(X₀²)`. -/
theorem volAccelQuad_weyl_shear_split_n2 {K : Type*} [CommRing K]
    (dphi : K) (X0 : Matrix (Fin 2) (Fin 2) K) (htr : X0.trace = 0) :
    volAccelQuad (dphi • (1 : Matrix (Fin 2) (Fin 2) K) + X0) =
      2 * dphi ^ 2 - (X0 * X0).trace := by
  rw [volAccelQuad_weyl_shear_split dphi X0 htr]
  norm_num

/-- `n = 3` Wheeler–DeWitt `(1, 5)` superspace coefficient `n(n - 1) = 6`: `6 δφ² - Tr(X₀²)`. -/
theorem volAccelQuad_weyl_shear_split_n3 {K : Type*} [CommRing K]
    (dphi : K) (X0 : Matrix (Fin 3) (Fin 3) K) (htr : X0.trace = 0) :
    volAccelQuad (dphi • (1 : Matrix (Fin 3) (Fin 3) K) + X0) =
      6 * dphi ^ 2 - (X0 * X0).trace := by
  rw [volAccelQuad_weyl_shear_split dphi X0 htr]
  norm_num

/-- Exact finite quadratic expansion `det(I + t X) = 1 + t Tr(X) + (t² / 2) volAccelQuad X` for `n = 2`. -/
theorem det_one_add_smul_fin2 (X : Matrix (Fin 2) (Fin 2) ℂ) (t : ℂ) :
    (1 + t • X).det = 1 + t * X.trace + (t ^ 2 / 2) * volAccelQuad X := by
  rw [Matrix.det_fin_two, volAccelQuad, Matrix.trace, Matrix.trace]
  simp [Matrix.mul_apply, Fin.sum_univ_two]
  ring

/-- Exact relative volume expansion `det(V + t δV) / det(V)` on `det → 𝒫₊(2)`:
its `t² / 2` coefficient is `(D log det)² + D²(log det) = -G_{DW, V}(δV, δV)`. -/
theorem det_rel_variation_fin2 (V Vinv dV : Matrix (Fin 2) (Fin 2) ℂ)
    (hinv : Vinv * V = 1) (t : ℂ) :
    (V + t • dV).det / V.det =
      1 + t * (Vinv * dV).trace + (t ^ 2 / 2) * volAccelQuad (Vinv * dV) := by
  have hdet : Vinv.det * V.det = 1 := by
    rw [← Matrix.det_mul, hinv, Matrix.det_one]
  have hVinv : Vinv.det = (V.det)⁻¹ := eq_inv_of_mul_eq_one_left hdet
  calc
    (V + t • dV).det / V.det = (V.det)⁻¹ * (V + t • dV).det := by rw [div_eq_inv_mul]
    _ = Vinv.det * (V + t • dV).det := by rw [hVinv]
    _ = (Vinv * (V + t • dV)).det := by rw [Matrix.det_mul]
    _ = (1 + t • (Vinv * dV)).det := by rw [mul_add, hinv, mul_smul_comm]
    _ = 1 + t * (Vinv * dV).trace + (t ^ 2 / 2) * volAccelQuad (Vinv * dV) :=
        det_one_add_smul_fin2 (Vinv * dV) t

/-- Relative volume change under `V ↦ A V Aᴴ` equals the Jacobian norm `|det A|²`. -/
theorem det_conj_ratio {n : ℕ} (A V : Matrix (Fin n) (Fin n) ℂ) (hV : V.det ≠ 0) :
    (A * V * Aᴴ).det / V.det = A.det * star A.det := by
  rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_conjTranspose]
  calc
    (A.det * V.det * star A.det) / V.det = A.det * star A.det * (V.det / V.det) := by ring
    _ = A.det * star A.det := by rw [div_self hV, mul_one]

/-- Unimodular `SL(n, ℂ)` transformations preserve volume identically (isometries along `H³`). -/
theorem det_conj_ratio_sl {n : ℕ} (A V : Matrix (Fin n) (Fin n) ℂ)
    (hA : A.det = 1) (hV : V.det ≠ 0) :
    (A * V * Aᴴ).det / V.det = 1 := by
  rw [det_conj_ratio A V hV, hA, star_one, mul_one]

end UniversalVolumeAccelDeWitt

/-! ## Part 9: Global Iwasawa `N A` Cone Parameterization & Horospherical DeWitt Metric -/

section KANHorosphericalDeWitt
noncomputable section

/-- Global lower-triangular Iwasawa `N A` representative `s • n₋(z) a(r⁻¹)` (`s = e^{φ/2}`, `r = e^{χ/2}`),
whose left-invariant Maurer–Cartan form yields the diagonal Poincaré–horospherical `H³` metric. -/
def bNA (s r : ℝ) (z : ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  (s : ℂ) • !![(r⁻¹ : ℂ), 0; (r⁻¹ : ℂ) * z, (r : ℂ)]

/-- Explicit algebraic inverse `bNA_inv` of `bNA s r z`. -/
def bNA_inv (s r : ℝ) (z : ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  (s⁻¹ : ℂ) • !![(r : ℂ), 0; -(r⁻¹ : ℂ) * z, (r⁻¹ : ℂ)]

/-- Unnormalized cone point `V = bNA * bNAᴴ ∈ 𝒫₊(2)`. -/
def V_NA (s r : ℝ) (z : ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  bNA s r z * (bNA s r z)ᴴ

/-- Explicit inverse `V⁻¹ = (bNA⁻¹)ᴴ * bNA⁻¹`. -/
def V_NA_inv (s r : ℝ) (z : ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  (bNA_inv s r z)ᴴ * bNA_inv s r z

theorem bNA_inv_mul (s r : ℝ) (hs : s ≠ 0) (hr : r ≠ 0) (z : ℂ) :
    bNA_inv s r z * bNA s r z = 1 := by
  have hsC : (s : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hs
  have hrC : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [bNA_inv, bNA, Matrix.mul_apply, Fin.sum_univ_two, Complex.ofReal_inv] <;>
    field_simp <;>
    ring

theorem bNA_mul_inv (s r : ℝ) (hs : s ≠ 0) (hr : r ≠ 0) (z : ℂ) :
    bNA s r z * bNA_inv s r z = 1 := by
  have hsC : (s : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hs
  have hrC : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [bNA_inv, bNA, Matrix.mul_apply, Fin.sum_univ_two, Complex.ofReal_inv] <;>
    field_simp <;>
    ring

theorem V_NA_inv_mul (s r : ℝ) (hs : s ≠ 0) (hr : r ≠ 0) (z : ℂ) :
    V_NA_inv s r z * V_NA s r z = 1 := by
  dsimp only [V_NA_inv, V_NA]
  calc
    (bNA_inv s r z)ᴴ * bNA_inv s r z * (bNA s r z * (bNA s r z)ᴴ)
        = (bNA_inv s r z)ᴴ * (bNA_inv s r z * bNA s r z) * (bNA s r z)ᴴ := by
          simp only [mul_assoc]
    _ = (bNA_inv s r z)ᴴ * (bNA s r z)ᴴ := by rw [bNA_inv_mul s r hs hr z, mul_one]
    _ = (bNA s r z * bNA_inv s r z)ᴴ := by rw [← Matrix.conjTranspose_mul]
    _ = 1 := by rw [bNA_mul_inv s r hs hr z, Matrix.conjTranspose_one]

/-- Exact determinant `det(V_NA) = s⁴` (unipotent `N` cancels `|z|²` identically). -/
theorem V_NA_det (s r : ℝ) (hr : r ≠ 0) (z : ℂ) :
    (V_NA s r z).det = ((s ^ 4 : ℝ) : ℂ) := by
  have hrC : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr
  have hbdet : (bNA s r z).det = ((s ^ 2 : ℝ) : ℂ) := by
    rw [bNA, Matrix.det_fin_two]
    simp [Complex.ofReal_inv]
    field_simp
  dsimp only [V_NA]
  rw [Matrix.det_mul, Matrix.det_conjTranspose, hbdet, Complex.star_def, Complex.conj_ofReal]
  push_cast
  ring

/-- Left-invariant `N A` Maurer–Cartan 1-form
`θ_{NA} = (δφ/2) σ₀ - (δχ/2) σ₃ + r⁻² δz σ₋`. -/
def thetaNA (r dphi dchi : ℝ) (dz : ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  ((dphi / 2 : ℝ) : ℂ) • sigma0 - ((dchi / 2 : ℝ) : ℂ) • sigma3 +
    ((((r ^ 2)⁻¹ : ℝ) : ℂ) * dz) • sigmaMinus

/-- First variation `δV = b_{NA} (θ_{NA} + θ_{NA}ᴴ) b_{NA}ᴴ` on `𝒫₊(2)`. -/
def dV_NA (s r dphi dchi : ℝ) (z dz : ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  bNA s r z * (thetaNA r dphi dchi dz + (thetaNA r dphi dchi dz)ᴴ) * (bNA s r z)ᴴ

private theorem thetaNA_add_conj (r dphi dchi : ℝ) (dz : ℂ) :
    thetaNA r dphi dchi dz + (thetaNA r dphi dchi dz)ᴴ =
      !![((dphi - dchi : ℝ) : ℂ), (((r ^ 2)⁻¹ : ℝ) : ℂ) * star dz;
         (((r ^ 2)⁻¹ : ℝ) : ℂ) * dz, ((dphi + dchi : ℝ) : ℂ)] := by
  dsimp only [thetaNA]
  rw [sigmaMinus_eq]
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [sigma0, sigma3, Complex.conj_ofReal] <;>
    push_cast <;>
    ring

private theorem V_NA_inv_mul_dV_NA (s r dphi dchi : ℝ) (hs : s ≠ 0) (hr : r ≠ 0) (z dz : ℂ) :
    V_NA_inv s r z * dV_NA s r dphi dchi z dz =
      (bNA_inv s r z)ᴴ * (thetaNA r dphi dchi dz + (thetaNA r dphi dchi dz)ᴴ) * (bNA s r z)ᴴ := by
  dsimp only [V_NA_inv, dV_NA]
  calc
    (bNA_inv s r z)ᴴ * bNA_inv s r z *
        (bNA s r z * (thetaNA r dphi dchi dz + (thetaNA r dphi dchi dz)ᴴ) * (bNA s r z)ᴴ)
        = (bNA_inv s r z)ᴴ * (bNA_inv s r z * bNA s r z) *
            (thetaNA r dphi dchi dz + (thetaNA r dphi dchi dz)ᴴ) * (bNA s r z)ᴴ := by
          simp only [mul_assoc]
    _ = (bNA_inv s r z)ᴴ * (thetaNA r dphi dchi dz + (thetaNA r dphi dchi dz)ᴴ) *
          (bNA s r z)ᴴ := by rw [bNA_inv_mul s r hs hr z, mul_one]

/-- Determinant line bundle connection 1-form `Tr(V⁻¹ δV) = 2 δφ` depends purely on Weyl scale. -/
theorem kan_connection_trace (s r dphi dchi : ℝ) (hs : s ≠ 0) (hr : r ≠ 0) (z dz : ℂ) :
    (V_NA_inv s r z * dV_NA s r dphi dchi z dz).trace = ((2 * dphi : ℝ) : ℂ) := by
  rw [V_NA_inv_mul_dV_NA s r dphi dchi hs hr z dz, Matrix.trace_mul_comm, ← mul_assoc,
    ← Matrix.conjTranspose_mul, bNA_inv_mul s r hs hr z, Matrix.conjTranspose_one, one_mul,
    thetaNA_add_conj]
  simp [Matrix.trace, Fin.sum_univ_two]
  push_cast
  ring

/-- Exact `KAN` horospherical DeWitt metric on `𝒫₊(2)`:
`G_{DW, V}(δV, δV) = -2 δφ² + 2 (δχ² + r⁻⁴ |δz|²)` (Weyl time `⊕` hyperbolic `H³` metric). -/
theorem kan_horospherical_dewitt (s r dphi dchi : ℝ) (hs : s ≠ 0) (hr : r ≠ 0) (z dz : ℂ) :
    dewittConeQuad (V_NA_inv s r z) (dV_NA s r dphi dchi z dz) =
      ((-2 * dphi ^ 2 + 2 * dchi ^ 2 : ℝ) : ℂ) +
        (2 : ℂ) * (((r ^ 4)⁻¹ : ℝ) : ℂ) * (dz * star dz) := by
  dsimp only [dewittConeQuad]
  rw [dewittQuad_eq_neg_two_det, V_NA_inv_mul_dV_NA s r dphi dchi hs hr z dz,
    Matrix.det_mul, Matrix.det_mul]
  have hconj : (bNA_inv s r z)ᴴ.det * (bNA s r z)ᴴ.det = 1 := by
    rw [← Matrix.det_mul, ← Matrix.conjTranspose_mul, bNA_mul_inv s r hs hr z,
      Matrix.conjTranspose_one, Matrix.det_one]
  calc
    -2 * (((bNA_inv s r z)ᴴ).det *
        (thetaNA r dphi dchi dz + (thetaNA r dphi dchi dz)ᴴ).det * (bNA s r z)ᴴ.det)
        = -2 * (((bNA_inv s r z)ᴴ.det * (bNA s r z)ᴴ.det) *
            (thetaNA r dphi dchi dz + (thetaNA r dphi dchi dz)ᴴ).det) := by ring
    _ = -2 * (thetaNA r dphi dchi dz + (thetaNA r dphi dchi dz)ᴴ).det := by
          rw [hconj, one_mul]
    _ = ((-2 * dphi ^ 2 + 2 * dchi ^ 2 : ℝ) : ℂ) +
          (2 : ℂ) * (((r ^ 4)⁻¹ : ℝ) : ℂ) * (dz * star dz) := by
          rw [thetaNA_add_conj, Matrix.det_fin_two_of]
          have hr4 : (((r ^ 2)⁻¹ : ℝ) : ℂ) * (((r ^ 2)⁻¹ : ℝ) : ℂ) = (((r ^ 4)⁻¹ : ℝ) : ℂ) := by
            push_cast
            ring
          calc
            -2 * (((dphi - dchi : ℝ) : ℂ) * ((dphi + dchi : ℝ) : ℂ) -
                ((((r ^ 2)⁻¹ : ℝ) : ℂ) * star dz) * ((((r ^ 2)⁻¹ : ℝ) : ℂ) * dz))
                = -2 * (((dphi - dchi : ℝ) : ℂ) * ((dphi + dchi : ℝ) : ℂ)) +
                    2 * ((((r ^ 2)⁻¹ : ℝ) : ℂ) * (((r ^ 2)⁻¹ : ℝ) : ℂ)) * (dz * star dz) := by ring
            _ = ((-2 * dphi ^ 2 + 2 * dchi ^ 2 : ℝ) : ℂ) +
                  (2 : ℂ) * (((r ^ 4)⁻¹ : ℝ) : ℂ) * (dz * star dz) := by
                  rw [hr4]
                  push_cast
                  ring

end
end KANHorosphericalDeWitt

end InfoGeometry.OperatorAlgebra.RelativisticPeirceCausalConeKeldysh
