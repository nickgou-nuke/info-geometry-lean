/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import InfoGeometry.Geometry.PlanarMeanWidth
import InfoGeometry.Arithmetic.ERHArithmeticTensor.SharedDiagonalAndMatrixRank
import InfoGeometry.Arithmetic.ERHArithmeticTensor.ProjectiveTensorHeightAndPrimeFamily
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

/-!
# Euclidean and Arithmetic Tensor Geometry: 3–4–5 Triangle, Two-Error Rank, and Beal

Formalizes the core geometric and arithmetic theorems of Euclidean and arithmetic tensor geometry
in the native `InfoGeometry.Geometry.PlanarMeanWidth` and `ERHArithmeticTensor` vocabulary:

1. **3–4–5 Triangle Planar Mean Width & Shared Info Cost**:
   - Vertices `triA = ![0, 0]`, `triB = ![4, 0]`, `triC = ![0, 3]` in `Fin 2 → ℝ`.
   - Exact side widths `4`, `5`, `3` via `meanWidth_pair_eq_abs_length` and
     `meanWidth {triA, triB, triC} = 6` (half-perimeter `(4 + 5 + 3) / 2`) via
     `meanWidth_triple`, with `sharedInfoCost {triA, triB, triC} 2 = 6`.
2. **Two-Error (Archimedean Small + 2-Adic Divisible) Matrix Rank Survival vs. Destruction**:
   - `two_error_rank_survival_int`: any `2 × 2` integer matrix congruent to `I` mod `2` has odd
     determinant, hence `det ≠ 0` and full real rank `2`.
   - `two_error_rank_drop_witness`: explicit `1 = Z + G + L` decomposition of
     `1 : Matrix (Fin 2) (Fin 2) ℚ` with `Z = !![1, 16; 1/16, 1]` (`Z.det = 0`, rank drops to `1`),
     `16`-divisible `G`, and small `L`.
3. **Beal-to-FLT Division Reduction & Prime-Power Hidden-Dependence Rank Drop**:
   - `flt_of_beal`: dividing a same-exponent solution `a^n + b^n = c^n` by `gcd a (gcd b c)`
     reduces Fermat's Last Theorem (`n ≥ 3`) to Beal's Conjecture.
   - `hiddenDependence_primePow_det_and_mod`: `hiddenDependenceMatrix (p ^ k)` has rational
     determinant `p ^ k ≠ 0` and `ZMod p` determinant `0` for `0 < k`.
-/

noncomputable section

namespace InfoGeometry.Arithmetic.ERHArithmeticTensor

open scoped BigOperators Matrix
open InfoGeometry.Geometry.PlanarMeanWidth

/-! ## 1. The 3–4–5 Triangle: Mean Width `6` and Shared Bit Cost -/

/-- Vertex `a = (0, 0)` of the 3–4–5 right triangle. -/
def triA : Fin 2 → ℝ := ![0, 0]

/-- Vertex `b = (4, 0)` of the 3–4–5 right triangle. -/
def triB : Fin 2 → ℝ := ![4, 0]

/-- Vertex `c = (0, 3)` of the 3–4–5 right triangle. -/
def triC : Fin 2 → ℝ := ![0, 3]

private lemma triB_eq_triA_add : triB = triA + (4 : ℝ) • unitDir 0 := by
  ext i
  fin_cases i <;> simp [triA, triB, unitDir]

private lemma triC_eq_triA_add : triC = triA + (3 : ℝ) • unitDir (Real.pi / 2) := by
  ext i
  fin_cases i <;> simp [triA, triC, unitDir]

private lemma triC_eq_triB_add :
    triC = triB + (5 : ℝ) • unitDir (Real.arccos (-4 / 5 : ℝ)) := by
  ext i
  have hcos : Real.cos (Real.arccos (-4 / 5 : ℝ)) = -4 / 5 :=
    Real.cos_arccos (by norm_num) (by norm_num)
  have hsin : Real.sin (Real.arccos (-4 / 5 : ℝ)) = 3 / 5 := by
    rw [Real.sin_arccos]
    have h925 : (1 : ℝ) - (-4 / 5 : ℝ) ^ 2 = (3 / 5 : ℝ) ^ 2 := by norm_num
    rw [h925, Real.sqrt_sq (by norm_num)]
  fin_cases i
  · simp [triB, triC, unitDir, hcos]; norm_num
  · simp [triB, triC, unitDir, hsin]; norm_num

/-- Side `a–b` has planar mean width `4`. -/
theorem tri345_width_ab :
    meanWidth {triA, triB} (Finset.insert_nonempty triA {triB}) = 4 := by
  rw [triB_eq_triA_add, meanWidth_pair_eq_abs_length]
  norm_num

/-- Side `a–c` has planar mean width `3`. -/
theorem tri345_width_ca :
    meanWidth {triC, triA} (Finset.insert_nonempty triC {triA}) = 3 := by
  have hpair : ({triC, triA} : Finset (Fin 2 → ℝ)) = {triA, triC} := Finset.pair_comm triC triA
  simp_rw [hpair, triC_eq_triA_add]
  rw [meanWidth_pair_eq_abs_length]
  norm_num

/-- Side `b–c` has planar mean width `5`. -/
theorem tri345_width_bc :
    meanWidth {triB, triC} (Finset.insert_nonempty triB {triC}) = 5 := by
  rw [triC_eq_triB_add, meanWidth_pair_eq_abs_length]
  norm_num

/-- **3–4–5 Triangle Half-Perimeter Width**: `meanWidth {triA, triB, triC} = 6`. -/
theorem tri345_meanWidth_eq_six :
    meanWidth {triA, triB, triC} (Finset.insert_nonempty triA {triB, triC}) = 6 := by
  rw [meanWidth_triple, tri345_width_ab, tri345_width_bc, tri345_width_ca]
  norm_num

/-- **3–4–5 Triangle Shared Binary Label Cost**: `sharedInfoCost {triA, triB, triC} 2 = 6`. -/
theorem tri345_sharedInfoCost_two :
    sharedInfoCost {triA, triB, triC} (Finset.insert_nonempty triA {triB, triC}) 2 = 6 := by
  unfold sharedInfoCost
  rw [tri345_meanWidth_eq_six]
  simp [Real.logb_self_eq_one]

/-! ## 2. Two-Error (Small + 2-Adic Divisible) Rank Survival vs. Destruction -/

/-- **Integer Two-Error Rank Survival**: any `2 × 2` integer matrix congruent to `I` modulo `2`
has odd determinant, hence nonzero determinant over `ℤ` and `ℝ`. -/
theorem two_error_rank_survival_int (Z : Matrix (Fin 2) (Fin 2) ℤ)
    (h00 : Z 0 0 % 2 = 1) (h11 : Z 1 1 % 2 = 1)
    (h01 : Z 0 1 % 2 = 0) (h10 : Z 1 0 % 2 = 0) :
    Z.det % 2 = 1 ∧ Z.det ≠ 0 := by
  have hdet : Z.det = Z 0 0 * Z 1 1 - Z 0 1 * Z 1 0 := Matrix.det_fin_two Z
  have hmod : Z.det % 2 = 1 := by
    rw [hdet, Int.sub_emod, Int.mul_emod, Int.mul_emod (Z 0 1) (Z 1 0),
      h00, h11, h01, h10]
    norm_num
  refine ⟨hmod, ?_⟩
  intro hz
  rw [hz] at hmod
  omega

/-- Explicit `2 × 2` two-error rank-drop witness over `ℚ`:
`Z = !![1, 16; 1/16, 1]` has `Z.det = 0` (rank `1`), while `Z + G + L = 1` with `16`-divisible
`G = !![0, -16; 0, 0]` and small `L = !![0, 0; -1/16, 0]`. -/
theorem two_error_rank_drop_witness :
    let Z : Matrix (Fin 2) (Fin 2) ℚ := !![1, 16; (1 / 16 : ℚ), 1]
    let G : Matrix (Fin 2) (Fin 2) ℚ := !![0, -16; 0, 0]
    let L : Matrix (Fin 2) (Fin 2) ℚ := !![0, 0; (-1 / 16 : ℚ), 0]
    Z + G + L = (1 : Matrix (Fin 2) (Fin 2) ℚ) ∧ Z.det = 0 := by
  refine ⟨?_, ?_⟩
  · ext i j
    fin_cases i <;> fin_cases j <;> norm_num
  · rw [Matrix.det_fin_two]
    norm_num

/-- Non-commutativity witness on `Matrix (Fin 2) (Fin 2) ℝ` for the operator algebra. -/
theorem tensor_matrix2_noncomm_witness :
    ∃ A B : Matrix (Fin 2) (Fin 2) ℝ, A * B ≠ B * A := by
  refine ⟨!![1, 16; 0, 1], !![1, 0; 1, 1], ?_⟩
  intro h
  have h00 := congr_fun (congr_fun h 0) 0
  simp [Matrix.mul_apply, Fin.sum_univ_two] at h00

/-! ## 3. Beal-to-FLT Division Reduction and Prime-Power Rank Drop -/

/-- **Beal's Conjecture Statement**: any `A^x + B^y = C^z` with `A, B, C > 0` and `x, y, z ≥ 3`
has a common prime factor dividing `A`, `B`, and `C`. -/
def BealConjecture : Prop :=
  ∀ A B C x y z : ℕ, 0 < A → 0 < B → 0 < C → 3 ≤ x → 3 ≤ y → 3 ≤ z →
    A ^ x + B ^ y = C ^ z → ∃ p : ℕ, p.Prime ∧ p ∣ A ∧ p ∣ B ∧ p ∣ C

/-- **Fermat's Last Theorem from Beal's Conjecture**: dividing by `gcd a (gcd b c)` turns any
positive `a^n + b^n = c^n` (`n ≥ 3`) into a coprime solution forbidden by `BealConjecture`. -/
theorem flt_of_beal (hBeal : BealConjecture) :
    ∀ a b c n : ℕ, 0 < a → 0 < b → 0 < c → 3 ≤ n → a ^ n + b ^ n ≠ c ^ n := by
  intro a b c n ha hb hc hn heq
  let d : ℕ := Nat.gcd a (Nat.gcd b c)
  have hd_pos : 0 < d := Nat.gcd_pos_of_pos_left _ ha
  have hda : d ∣ a := Nat.gcd_dvd_left a (Nat.gcd b c)
  have hdbc : d ∣ Nat.gcd b c := Nat.gcd_dvd_right a (Nat.gcd b c)
  have hdb : d ∣ b := dvd_trans hdbc (Nat.gcd_dvd_left b c)
  have hdc : d ∣ c := dvd_trans hdbc (Nat.gcd_dvd_right b c)
  let a' := a / d
  let b' := b / d
  let c' := c / d
  have ha' : 0 < a' := Nat.div_pos (Nat.le_of_dvd ha hda) hd_pos
  have hb' : 0 < b' := Nat.div_pos (Nat.le_of_dvd hb hdb) hd_pos
  have hc' : 0 < c' := Nat.div_pos (Nat.le_of_dvd hc hdc) hd_pos
  have heq' : a' ^ n + b' ^ n = c' ^ n := by
    have hdn : 0 < d ^ n := pow_pos hd_pos n
    apply Nat.eq_of_mul_eq_mul_right hdn
    rw [add_mul, ← mul_pow, ← mul_pow, ← mul_pow,
      Nat.div_mul_cancel hda, Nat.div_mul_cancel hdb, Nat.div_mul_cancel hdc, heq]
  obtain ⟨p, hp, hpa, hpb, hpc⟩ := hBeal a' b' c' n n n ha' hb' hc' hn hn hn heq'
  have hpd_a : d * p ∣ a := by
    rw [← Nat.div_mul_cancel hda, mul_comm (a / d) d]
    exact Nat.mul_dvd_mul_left d hpa
  have hpd_b : d * p ∣ b := by
    rw [← Nat.div_mul_cancel hdb, mul_comm (b / d) d]
    exact Nat.mul_dvd_mul_left d hpb
  have hpd_c : d * p ∣ c := by
    rw [← Nat.div_mul_cancel hdc, mul_comm (c / d) d]
    exact Nat.mul_dvd_mul_left d hpc
  have hpd_d : d * p ∣ d := Nat.dvd_gcd hpd_a (Nat.dvd_gcd hpd_b hpd_c)
  have hle : d * p ≤ d := Nat.le_of_dvd hd_pos hpd_d
  have hp1 : p ≤ 1 := by nlinarith
  exact absurd hp1 (not_le_of_gt hp.one_lt)

/-- **Prime-Power Hidden-Dependence Determinant & Modular Drop**:
For `k ≥ 1`, `hiddenDependenceMatrix ((p : ℤ) ^ k)` has rational determinant
`p ^ k` and vanishes modulo `p`. -/
theorem hiddenDependence_primePow_det_and_mod (p k : ℕ) (hk : 0 < k) :
    ((hiddenDependenceMatrix ((p : ℤ) ^ k)).map (Int.cast : ℤ → ℚ)).det = (p : ℚ) ^ k ∧
    ((hiddenDependenceMatrix ((p : ℤ) ^ k)).map (Int.cast : ℤ → ZMod p)).det = 0 := by
  refine ⟨?_, ?_⟩
  · simp [hiddenDependenceMatrix, Matrix.det_fin_two]
  · simp [hiddenDependenceMatrix, Matrix.det_fin_two, Nat.ne_of_gt hk]

end InfoGeometry.Arithmetic.ERHArithmeticTensor
