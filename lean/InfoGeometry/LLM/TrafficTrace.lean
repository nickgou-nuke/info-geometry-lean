/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import InfoGeometry.LLM.TrafficLogarithm
import Mathlib.LinearAlgebra.Matrix.Rank

/-!
# Normalized Correspondence Matrix, Positive Gram Defect, and Sharp Rank Bound

Formalizes marginal normalization `P = D_{√m}⁺ * J * D_{√n}⁺` for a finite
nonnegative probability table `J : Matrix I J' ℝ` (`IsProbTraffic J`):

1. `factorization_eq` & `rank_normMatrix_eq`: exact reverse factorization
   `J = D_{√m} * P * D_{√n}` (zero-marginal safe) and `P.rank = J.rank`.
2. `normMatrix_mulVec_sqrtCol`, `leftGram_normMatrix_mulVec_sqrtRow`:
   `P *ᵥ √n = √m`, `Pᵀ *ᵥ √m = √n`, and `L *ᵥ √m = √m` with `√m ≠ 0`.
3. `rightGram_contraction` & `rightDefect_posSemidef`:
   Cauchy–Schwarz proves `1 - R ⪰ 0`, hence `E - R = E * (1 - R) * Eᵀ ⪰ 0`
   for `E = R * R⁺`.
4. `trace_defect_eq`, `pearson_bounds`, `pearson_eq_rank_sub_one_iff_partialIsometry`:
   `tr(E - R) = rank J - 1 - D(J)`, `0 ≤ D(J) ≤ rank J - 1`, and
   `D(J) = rank J - 1 ↔ P * Pᵀ * P = P`.
-/

namespace InfoGeometry.LLM.TrafficTrace

open scoped BigOperators Matrix
open InfoGeometry.Singular.MoorePenrose
open InfoGeometry.LLM.TrafficPartialIsometry
open InfoGeometry.LLM.TrafficCoordinates

section Normalization

/-- Joint nonnegative probability traffic table (`J ≥ 0`, `∑ J = 1`). -/
def IsProbTraffic {I J' : Type*} [Fintype I] [Fintype J'] (J : Matrix I J' ℝ) : Prop :=
  (∀ i j, 0 ≤ J i j) ∧ ∑ i : I, ∑ j : J', J i j = 1

/-- Row marginal `m_i = ∑_j J_{ij}`. -/
def rowMargin {I J' : Type*} [Fintype J'] (J : Matrix I J' ℝ) (i : I) : ℝ :=
  ∑ j : J', J i j

/-- Column marginal `n_j = ∑_i J_{ij}`. -/
def colMargin {I J' : Type*} [Fintype I] (J : Matrix I J' ℝ) (j : J') : ℝ :=
  ∑ i : I, J i j

/-- Square root row marginal `√m_i`. -/
noncomputable def sqrtRowMargin {I J' : Type*} [Fintype J'] (J : Matrix I J' ℝ) (i : I) : ℝ :=
  Real.sqrt (rowMargin J i)

/-- Square root column marginal `√n_j`. -/
noncomputable def sqrtColMargin {I J' : Type*} [Fintype I] (J : Matrix I J' ℝ) (j : J') : ℝ :=
  Real.sqrt (colMargin J j)

/-- Marginal normalization `P = D_{√m}⁺ * J * D_{√n}⁺`, vanishing on zero marginals. -/
noncomputable def normMatrix {I J' : Type*} [Fintype I] [Fintype J']
    (J : Matrix I J' ℝ) : Matrix I J' ℝ :=
  fun i j =>
    if rowMargin J i = 0 ∨ colMargin J j = 0 then 0
    else J i j / (sqrtRowMargin J i * sqrtColMargin J j)

/-- Pearson dependence statistic `D(J) = ∑_{m_i n_j > 0} (J_{ij} - m_i n_j)^2 / (m_i n_j)`. -/
noncomputable def pearsonDependence {I J' : Type*} [Fintype I] [Fintype J']
    (J : Matrix I J' ℝ) : ℝ :=
  ∑ i : I, ∑ j : J',
    if 0 < rowMargin J i * colMargin J j then
      (J i j - rowMargin J i * colMargin J j) ^ 2 / (rowMargin J i * colMargin J j)
    else 0

variable {I J' : Type*} [Fintype I] [Fintype J']

theorem rowMargin_nonneg {J : Matrix I J' ℝ} (hJ : IsProbTraffic J) (i : I) :
    0 ≤ rowMargin J i :=
  Finset.sum_nonneg fun j _ => hJ.1 i j

theorem colMargin_nonneg {J : Matrix I J' ℝ} (hJ : IsProbTraffic J) (j : J') :
    0 ≤ colMargin J j :=
  Finset.sum_nonneg fun i _ => hJ.1 i j

theorem rowMargin_sum_one {J : Matrix I J' ℝ} (hJ : IsProbTraffic J) :
    ∑ i : I, rowMargin J i = 1 :=
  hJ.2

theorem colMargin_sum_one {J : Matrix I J' ℝ} (hJ : IsProbTraffic J) :
    ∑ j : J', colMargin J j = 1 := by
  unfold colMargin
  rw [Finset.sum_comm]
  exact hJ.2

theorem eq_zero_of_rowMargin_eq_zero {J : Matrix I J' ℝ} (hJ : IsProbTraffic J)
    {i : I} (hi : rowMargin J i = 0) (j : J') : J i j = 0 :=
  (Finset.sum_eq_zero_iff_of_nonneg fun j _ => hJ.1 i j).mp hi j (Finset.mem_univ j)

theorem eq_zero_of_colMargin_eq_zero {J : Matrix I J' ℝ} (hJ : IsProbTraffic J)
    {j : J'} (hj : colMargin J j = 0) (i : I) : J i j = 0 :=
  (Finset.sum_eq_zero_iff_of_nonneg fun i _ => hJ.1 i j).mp hj i (Finset.mem_univ i)

theorem normMatrix_nonneg {J : Matrix I J' ℝ} (hJ : IsProbTraffic J) (i : I) (j : J') :
    0 ≤ normMatrix J i j := by
  unfold normMatrix
  split
  · exact le_rfl
  · exact div_nonneg (hJ.1 i j)
      (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))

theorem normMatrix_eq_zero_of_rowMargin {J : Matrix I J' ℝ} {i : I} (hi : rowMargin J i = 0)
    (j : J') : normMatrix J i j = 0 := by
  simp [normMatrix, hi]

theorem normMatrix_eq_zero_of_colMargin {J : Matrix I J' ℝ} {j : J'} (hj : colMargin J j = 0)
    (i : I) : normMatrix J i j = 0 := by
  simp [normMatrix, hj]

/-- Entrywise factorization `√m_i * P_{ij} * √n_j = J_{ij}`. -/
theorem entry_factorization {J : Matrix I J' ℝ} (hJ : IsProbTraffic J) (i : I) (j : J') :
    sqrtRowMargin J i * normMatrix J i j * sqrtColMargin J j = J i j := by
  unfold normMatrix
  by_cases hi : rowMargin J i = 0
  · simp [hi, sqrtRowMargin, eq_zero_of_rowMargin_eq_zero hJ hi j]
  · by_cases hj : colMargin J j = 0
    · simp [hj, sqrtColMargin, eq_zero_of_colMargin_eq_zero hJ hj i]
    · have hri : sqrtRowMargin J i ≠ 0 :=
        (Real.sqrt_pos.mpr (lt_of_le_of_ne (rowMargin_nonneg hJ i) (Ne.symm hi))).ne'
      have hcj : sqrtColMargin J j ≠ 0 :=
        (Real.sqrt_pos.mpr (lt_of_le_of_ne (colMargin_nonneg hJ j) (Ne.symm hj))).ne'
      simp only [hi, hj, or_self, ↓reduceIte]
      field_simp [hri, hcj]

/-- Matrix reverse factorization `D_{√m} * P * D_{√n} = J`. -/
theorem factorization_eq [DecidableEq I] [DecidableEq J']
    {J : Matrix I J' ℝ} (hJ : IsProbTraffic J) :
    Matrix.diagonal (sqrtRowMargin J) * normMatrix J * Matrix.diagonal (sqrtColMargin J) = J := by
  ext i j
  simp only [Matrix.mul_apply, Matrix.diagonal_apply, ite_mul, zero_mul, mul_ite, mul_zero,
    Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  exact entry_factorization hJ i j

/-- Explicit normalized formula `P = D_{√m}⁺ * J * D_{√n}⁺`. -/
theorem normMatrix_eq_pinv_mul [DecidableEq I] [DecidableEq J'] (J : Matrix I J' ℝ) :
    normMatrix J =
      Matrix.diagonal (fun i => if rowMargin J i = 0 then 0 else (sqrtRowMargin J i)⁻¹) * J *
        Matrix.diagonal (fun j => if colMargin J j = 0 then 0 else (sqrtColMargin J j)⁻¹) := by
  ext i j
  simp only [normMatrix, Matrix.mul_apply, Matrix.diagonal_apply, ite_mul, zero_mul, mul_ite,
    mul_zero, Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  by_cases hi : rowMargin J i = 0
  · simp [hi]
  · by_cases hj : colMargin J j = 0
    · simp [hj]
    · simp only [hi, hj, or_self, ↓reduceIte]
      rw [div_eq_mul_inv, mul_inv_rev]
      ring

/-- Rank preservation under marginal normalization: `rank P = rank J`. -/
theorem rank_normMatrix_eq [DecidableEq I] [DecidableEq J']
    {J : Matrix I J' ℝ} (hJ : IsProbTraffic J) :
    (normMatrix J).rank = J.rank := by
  apply le_antisymm
  · conv_lhs => rw [normMatrix_eq_pinv_mul J]
    exact (Matrix.rank_mul_le_left _ _).trans (Matrix.rank_mul_le_right _ _)
  · conv_lhs => rw [← factorization_eq hJ]
    exact (Matrix.rank_mul_le_left _ _).trans (Matrix.rank_mul_le_right _ _)

/-- Singular mode identity `P *ᵥ √n = √m`. -/
theorem normMatrix_mulVec_sqrtCol {J : Matrix I J' ℝ} (hJ : IsProbTraffic J) :
    (normMatrix J).mulVec (sqrtColMargin J) = sqrtRowMargin J := by
  ext i
  simp only [Matrix.mulVec, dotProduct]
  by_cases hi : rowMargin J i = 0
  · simp [normMatrix_eq_zero_of_rowMargin hi, sqrtRowMargin, hi]
  · have hpos : 0 < rowMargin J i := lt_of_le_of_ne (rowMargin_nonneg hJ i) (Ne.symm hi)
    have hsqrt_pos : 0 < sqrtRowMargin J i := Real.sqrt_pos.mpr hpos
    have hsum :
        (∑ j : J', normMatrix J i j * sqrtColMargin J j) =
          (∑ j : J', J i j) / sqrtRowMargin J i := by
      rw [Finset.sum_div]
      refine Finset.sum_congr rfl fun j _ => ?_
      by_cases hj : colMargin J j = 0
      · simp [normMatrix_eq_zero_of_colMargin hj, eq_zero_of_colMargin_eq_zero hJ hj i]
      · have hcj : sqrtColMargin J j ≠ 0 :=
          (Real.sqrt_pos.mpr (lt_of_le_of_ne (colMargin_nonneg hJ j) (Ne.symm hj))).ne'
        simp only [normMatrix, hi, hj, or_self, ↓reduceIte]
        field_simp [hcj]
    rw [hsum]
    change rowMargin J i / sqrtRowMargin J i = sqrtRowMargin J i
    rw [div_eq_iff hsqrt_pos.ne']
    exact (Real.mul_self_sqrt (le_of_lt hpos)).symm

/-- Transpose singular mode identity `Pᵀ *ᵥ √m = √n`. -/
theorem normMatrix_transpose_mulVec_sqrtRow {J : Matrix I J' ℝ} (hJ : IsProbTraffic J) :
    (normMatrix J)ᵀ.mulVec (sqrtRowMargin J) = sqrtColMargin J := by
  ext j
  simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply]
  by_cases hj : colMargin J j = 0
  · simp [normMatrix_eq_zero_of_colMargin hj, sqrtColMargin, hj]
  · have hpos : 0 < colMargin J j := lt_of_le_of_ne (colMargin_nonneg hJ j) (Ne.symm hj)
    have hsqrt_pos : 0 < sqrtColMargin J j := Real.sqrt_pos.mpr hpos
    have hsum :
        (∑ i : I, normMatrix J i j * sqrtRowMargin J i) =
          (∑ i : I, J i j) / sqrtColMargin J j := by
      rw [Finset.sum_div]
      refine Finset.sum_congr rfl fun i _ => ?_
      by_cases hi : rowMargin J i = 0
      · simp [normMatrix_eq_zero_of_rowMargin hi, eq_zero_of_rowMargin_eq_zero hJ hi j]
      · have hri : sqrtRowMargin J i ≠ 0 :=
          (Real.sqrt_pos.mpr (lt_of_le_of_ne (rowMargin_nonneg hJ i) (Ne.symm hi))).ne'
        simp only [normMatrix, hi, hj, or_self, ↓reduceIte]
        field_simp [hri]
    rw [hsum]
    change colMargin J j / sqrtColMargin J j = sqrtColMargin J j
    rw [div_eq_iff hsqrt_pos.ne']
    exact (Real.mul_self_sqrt (le_of_lt hpos)).symm

/-- Distinguished fixed vector `L *ᵥ √m = √m` with `√m ≠ 0`. -/
theorem leftGram_normMatrix_mulVec_sqrtRow {J : Matrix I J' ℝ} (hJ : IsProbTraffic J) :
    (leftGram (normMatrix J)).mulVec (sqrtRowMargin J) = sqrtRowMargin J := by
  calc
    (leftGram (normMatrix J)).mulVec (sqrtRowMargin J)
        = (normMatrix J).mulVec ((normMatrix J)ᵀ.mulVec (sqrtRowMargin J)) := by
            simp only [leftGram, Matrix.mulVec_mulVec]
    _ = (normMatrix J).mulVec (sqrtColMargin J) := by
          rw [normMatrix_transpose_mulVec_sqrtRow hJ]
    _ = sqrtRowMargin J := normMatrix_mulVec_sqrtCol hJ

theorem sqrtRowMargin_ne_zero {J : Matrix I J' ℝ} (hJ : IsProbTraffic J) :
    sqrtRowMargin J ≠ 0 := by
  intro h0
  have hsum : ∑ i : I, rowMargin J i = 0 := by
    refine Finset.sum_eq_zero fun i _ => ?_
    have hi : Real.sqrt (rowMargin J i) = 0 := congrFun h0 i
    have hm := congrArg (fun x => x * x) hi
    simpa [Real.mul_self_sqrt (rowMargin_nonneg hJ i)] using hm
  exact one_ne_zero ((rowMargin_sum_one hJ).symm.trans hsum)

end Normalization

section SharpBoundAndDefect

variable {I J' : Type*} [Fintype I] [Fintype J']

private theorem pearson_term_identity (j m n : ℝ) (hm : 0 ≤ m) (hn : 0 ≤ n) :
    (if 0 < m * n then (j - m * n) ^ 2 / (m * n) else 0) =
      (if m = 0 ∨ n = 0 then 0 else j / (Real.sqrt m * Real.sqrt n)) ^ 2 -
        (if m = 0 ∨ n = 0 then 0 else 2 * j - m * n) := by
  by_cases hmn : 0 < m * n
  · have hm_pos : 0 < m := by nlinarith [hm, hn, hmn]
    have hn_pos : 0 < n := by nlinarith [hm, hn, hmn]
    have hm_ne : m ≠ 0 := hm_pos.ne'
    have hn_ne : n ≠ 0 := hn_pos.ne'
    have hsm : Real.sqrt m ^ 2 = m := Real.sq_sqrt hm
    have hsn : Real.sqrt n ^ 2 = n := Real.sq_sqrt hn
    simp only [hmn, ↓reduceIte, hm_ne, hn_ne, or_self]
    field_simp [hmn.ne', hm_ne, hn_ne]
    rw [hsm, hsn]
    ring
  · have hzero : m = 0 ∨ n = 0 := by
      by_contra hboth
      push Not at hboth
      have h1 : 0 < m := lt_of_le_of_ne hm (Ne.symm hboth.1)
      have h2 : 0 < n := lt_of_le_of_ne hn (Ne.symm hboth.2)
      exact hmn (mul_pos h1 h2)
    simp only [hmn, ↓reduceIte, hzero]
    ring

/-- Pearson statistic equals `‖P‖_F^2 - 1`. -/
theorem pearsonDependence_eq_frob_sub_one {J : Matrix I J' ℝ} (hJ : IsProbTraffic J) :
    pearsonDependence J = frobInner (normMatrix J) (normMatrix J) - 1 := by
  unfold pearsonDependence
  rw [frobInner_eq_sum]
  have hterm :
      ∀ i j,
        (if 0 < rowMargin J i * colMargin J j then
          (J i j - rowMargin J i * colMargin J j) ^ 2 / (rowMargin J i * colMargin J j)
        else 0) =
          normMatrix J i j * normMatrix J i j -
            (if rowMargin J i = 0 ∨ colMargin J j = 0 then 0
             else 2 * J i j - rowMargin J i * colMargin J j) := by
    intro i j
    have h := pearson_term_identity (J i j) (rowMargin J i) (colMargin J j)
      (rowMargin_nonneg hJ i) (colMargin_nonneg hJ j)
    simpa only [sq, normMatrix, sqrtRowMargin, sqrtColMargin] using h
  simp_rw [hterm, Finset.sum_sub_distrib]
  have hlin :
      (∑ i : I, ∑ j : J',
        if rowMargin J i = 0 ∨ colMargin J j = 0 then 0
        else 2 * J i j - rowMargin J i * colMargin J j) = 1 := by
    have hzero :
        ∀ i j,
          (if rowMargin J i = 0 ∨ colMargin J j = 0 then (0 : ℝ)
           else 2 * J i j - rowMargin J i * colMargin J j) =
            2 * J i j - rowMargin J i * colMargin J j := by
      intro i j
      split_ifs with h
      · rcases h with hi | hj
        · simp [hi, eq_zero_of_rowMargin_eq_zero hJ hi j]
        · simp [hj, eq_zero_of_colMargin_eq_zero hJ hj i]
      · rfl
    have h2J : (∑ i : I, ∑ j : J', 2 * J i j) = 2 := by
      have h1 : (∑ i : I, ∑ j : J', J i j) = 1 := hJ.2
      calc
        (∑ i : I, ∑ j : J', 2 * J i j) = 2 * ∑ i : I, ∑ j : J', J i j := by
          simp_rw [← Finset.mul_sum]
        _ = 2 := by rw [h1, mul_one]
    have hprod : (∑ i : I, ∑ j : J', rowMargin J i * colMargin J j) = 1 := by
      simp_rw [← Finset.mul_sum, colMargin_sum_one hJ, mul_one, rowMargin_sum_one hJ]
    rw [Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => hzero i j]
    simp_rw [Finset.sum_sub_distrib]
    rw [h2J, hprod]
    norm_num
  rw [hlin]

/-- Cauchy–Schwarz contraction inequality `vᵀ (Pᵀ * P) v ≤ vᵀ v`. -/
theorem rightGram_contraction {J : Matrix I J' ℝ} (hJ : IsProbTraffic J) (v : J' → ℝ) :
    dotProduct v ((rightGram (normMatrix J)).mulVec v) ≤ dotProduct v v := by
  have hlhs :
      dotProduct v ((rightGram (normMatrix J)).mulVec v) =
        ∑ i : I, (∑ j : J', normMatrix J i j * v j) ^ 2 := by
    calc
      dotProduct v ((rightGram (normMatrix J)).mulVec v)
          = ∑ j : J', v j * ∑ k : J', (∑ i : I, normMatrix J i j * normMatrix J i k) * v k := by
              simp only [rightGram, dotProduct, Matrix.mulVec, Matrix.mul_apply,
                Matrix.transpose_apply]
      _ = ∑ j : J', ∑ k : J', ∑ i : I,
            (normMatrix J i j * v j) * (normMatrix J i k * v k) := by
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun k _ => ?_
          rw [Finset.sum_mul, Finset.mul_sum]
          exact Finset.sum_congr rfl fun i _ => by ring
      _ = ∑ j : J', ∑ i : I, ∑ k : J',
            (normMatrix J i j * v j) * (normMatrix J i k * v k) :=
          Finset.sum_congr rfl fun _ _ => Finset.sum_comm
      _ = ∑ i : I, ∑ j : J', ∑ k : J',
            (normMatrix J i j * v j) * (normMatrix J i k * v k) := Finset.sum_comm
      _ = ∑ i : I, (∑ j : J', normMatrix J i j * v j) ^ 2 := by
          refine Finset.sum_congr rfl fun i _ => ?_
          simp_rw [← Finset.mul_sum, ← Finset.sum_mul, sq]
  rw [hlhs]
  have hrow_cs :
      ∀ i : I, (∑ j : J', normMatrix J i j * v j) ^ 2 ≤
        ∑ j : J', if colMargin J j = 0 then 0 else (J i j / colMargin J j) * v j ^ 2 := by
    intro i
    by_cases hi : rowMargin J i = 0
    · have hzero : (∑ j : J', normMatrix J i j * v j) ^ 2 = 0 := by
        simp [normMatrix_eq_zero_of_rowMargin hi]
      rw [hzero]
      exact Finset.sum_nonneg fun j _ => by
        split_ifs with hj
        · exact le_rfl
        · exact mul_nonneg (div_nonneg (hJ.1 i j) (colMargin_nonneg hJ j)) (sq_nonneg _)
    · have hmi_pos : 0 < rowMargin J i := lt_of_le_of_ne (rowMargin_nonneg hJ i) (Ne.symm hi)
      let f : J' → ℝ := fun j => Real.sqrt (J i j)
      let g : J' → ℝ := fun j =>
        if colMargin J j = 0 then 0
        else Real.sqrt (J i j / (rowMargin J i * colMargin J j)) * v j
      have hfg : ∀ j : J', normMatrix J i j * v j = f j * g j := by
        intro j
        by_cases hj : colMargin J j = 0
        · simp [normMatrix_eq_zero_of_colMargin hj, g, hj]
        · have hnj_pos : 0 < colMargin J j :=
            lt_of_le_of_ne (colMargin_nonneg hJ j) (Ne.symm hj)
          have hmn_pos : 0 < rowMargin J i * colMargin J j := mul_pos hmi_pos hnj_pos
          simp only [normMatrix, hi, hj, or_self, ↓reduceIte, f, g, sqrtRowMargin, sqrtColMargin]
          calc
            J i j / (Real.sqrt (rowMargin J i) * Real.sqrt (colMargin J j)) * v j
                = (Real.sqrt (J i j) * Real.sqrt (J i j)) /
                    Real.sqrt (rowMargin J i * colMargin J j) * v j := by
                    rw [Real.mul_self_sqrt (hJ.1 i j), Real.sqrt_mul hmi_pos.le]
            _ = Real.sqrt (J i j) *
                  ((Real.sqrt (J i j) / Real.sqrt (rowMargin J i * colMargin J j)) * v j) := by
                  ring
            _ = Real.sqrt (J i j) *
                  (Real.sqrt (J i j / (rowMargin J i * colMargin J j)) * v j) := by
                  rw [← Real.sqrt_div (hJ.1 i j)]
      simp_rw [hfg]
      have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset J') f g
      have hf2 : (∑ j : J', f j ^ 2) = rowMargin J i := by
        refine Finset.sum_congr rfl fun j _ => Real.sq_sqrt (hJ.1 i j)
      have hg2 :
          (∑ j : J', g j ^ 2) =
            (rowMargin J i)⁻¹ *
              ∑ j : J', if colMargin J j = 0 then 0 else (J i j / colMargin J j) * v j ^ 2 := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        by_cases hj : colMargin J j = 0
        · simp [g, hj]
        · have hnj_pos : 0 < colMargin J j :=
            lt_of_le_of_ne (colMargin_nonneg hJ j) (Ne.symm hj)
          have hdiv_nn : 0 ≤ J i j / (rowMargin J i * colMargin J j) :=
            div_nonneg (hJ.1 i j) (mul_pos hmi_pos hnj_pos).le
          simp only [g, hj, ↓reduceIte, mul_pow, Real.sq_sqrt hdiv_nn]
          field_simp [hmi_pos.ne', hnj_pos.ne']
      rw [hf2, hg2] at hcs
      have hcancel :
          rowMargin J i * ((rowMargin J i)⁻¹ *
              ∑ j : J', if colMargin J j = 0 then 0 else (J i j / colMargin J j) * v j ^ 2) =
            ∑ j : J', if colMargin J j = 0 then 0 else (J i j / colMargin J j) * v j ^ 2 := by
        rw [← mul_assoc, mul_inv_cancel₀ hmi_pos.ne', one_mul]
      linarith [hcs, hcancel]
  calc
    (∑ i : I, (∑ j : J', normMatrix J i j * v j) ^ 2)
        ≤ ∑ i : I, ∑ j : J',
            if colMargin J j = 0 then 0 else (J i j / colMargin J j) * v j ^ 2 :=
          Finset.sum_le_sum fun i _ => hrow_cs i
    _ = ∑ j : J', ∑ i : I,
          if colMargin J j = 0 then 0 else (J i j / colMargin J j) * v j ^ 2 :=
        Finset.sum_comm
    _ ≤ ∑ j : J', v j ^ 2 := by
        refine Finset.sum_le_sum fun j _ => ?_
        by_cases hj : colMargin J j = 0
        · simp [hj, sq_nonneg]
        · simp only [hj, ↓reduceIte, ← Finset.sum_mul, ← Finset.sum_div]
          change (colMargin J j / colMargin J j) * v j ^ 2 ≤ v j ^ 2
          rw [div_self hj, one_mul]
    _ = dotProduct v v := by
        simp only [dotProduct, sq]

section MatrixBounds

theorem one_sub_rightGram_posSemidef [DecidableEq J']
    {J : Matrix I J' ℝ} (hJ : IsProbTraffic J) :
    (1 - rightGram (normMatrix J)).PosSemidef := by
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg ?_ fun v => ?_
  · change (1 - rightGram (normMatrix J))ᵀ = 1 - rightGram (normMatrix J)
    rw [Matrix.transpose_sub, Matrix.transpose_one, rightGram_transpose]
  · rw [Matrix.sub_mulVec, Matrix.one_mulVec, dotProduct_sub, sub_nonneg]
    exact rightGram_contraction hJ v

/-- Support-restricted Gram defect `E - R` with `E = R * R⁺` is positive semidefinite. -/
theorem rightDefect_posSemidef [DecidableEq J'] {J : Matrix I J' ℝ} (hJ : IsProbTraffic J) :
    (rightGram (normMatrix J) * rightGramPinv (normMatrix J) -
      rightGram (normMatrix J)).PosSemidef := by
  set P := normMatrix J
  set R := rightGram P
  set Rpinv := rightGramPinv P
  set E := R * Rpinv
  have hmp := rightGramPinv_isMoorePenrose P
  have hE_tr : Eᵀ = E := hmp.2.2.1
  have hE_sym : Eᴴ = E := hmp.2.2.1
  have hE_idem : E * E = E := by
    calc
      E * E = (R * Rpinv * R) * Rpinv := by simp only [E, Matrix.mul_assoc]
      _ = R * Rpinv := by rw [hmp.1]
  have hER : E * R = R := hmp.1
  have hRE : R * E = R := by
    change rightGram P * E = rightGram P
    rw [← rightGram_transpose P, ← hE_tr, ← Matrix.transpose_mul]
    exact congrArg Matrix.transpose hER
  have hconj : E * (1 - R) * Eᴴ = E - R := by
    rw [hE_sym, Matrix.mul_sub, Matrix.mul_one, Matrix.sub_mul, hE_idem, hER, hRE]
  rw [← hconj]
  exact (one_sub_rightGram_posSemidef hJ).mul_mul_conjTranspose_same E

private lemma rank_unit_conj {n : Type*} [Fintype n] [DecidableEq n]
    (U M : Matrix n n ℝ) (h1 : star U * U = 1) :
    (U * M * star U).rank = M.rank := by
  apply le_antisymm
  · exact (Matrix.rank_mul_le_left _ _).trans (Matrix.rank_mul_le_right _ _)
  · have hM : star U * (U * M * star U) * U = M := by
      calc
        star U * (U * M * star U) * U
            = (star U * U) * M * (star U * U) := by simp only [Matrix.mul_assoc]
        _ = M := by rw [h1, Matrix.one_mul, Matrix.mul_one]
    conv_lhs => rw [← hM]
    exact (Matrix.rank_mul_le_left _ _).trans (Matrix.rank_mul_le_right _ _)

/-- Exact trace of the support projector `E = R * R⁺`: `tr(E) = rank J`. -/
theorem rightProj_trace_eq_rank [DecidableEq I] [DecidableEq J']
    {J : Matrix I J' ℝ} (hJ : IsProbTraffic J) :
    (rightGram (normMatrix J) * rightGramPinv (normMatrix J)).trace = (J.rank : ℝ) := by
  let P := normMatrix J
  let hR := rightGram_isHermitian P
  let U : Matrix J' J' ℝ := (hR.eigenvectorUnitary : Matrix J' J' ℝ)
  let μ := hR.eigenvalues
  have hU1 : star U * U = 1 := Unitary.coe_star_mul_self hR.eigenvectorUnitary
  have htrace :
      (rightGram P * rightGramPinv P).trace =
        ∑ j : J', if μ j = 0 then (0 : ℝ) else 1 := by
    rw [rightProj_spectral P]
    rw [Matrix.mul_assoc ((rightGram_isHermitian P).eigenvectorUnitary : Matrix J' J' ℝ),
      Matrix.trace_mul_comm ((rightGram_isHermitian P).eigenvectorUnitary : Matrix J' J' ℝ),
      Matrix.mul_assoc
        (Matrix.diagonal fun j => if (rightGram_isHermitian P).eigenvalues j = 0 then (0 : ℝ) else 1)
        (star ((rightGram_isHermitian P).eigenvectorUnitary : Matrix J' J' ℝ))
        ((rightGram_isHermitian P).eigenvectorUnitary : Matrix J' J' ℝ),
      Unitary.coe_star_mul_self (rightGram_isHermitian P).eigenvectorUnitary,
      Matrix.mul_one, Matrix.trace_diagonal]
  have hrank : J.rank = (rightGram P).rank := by
    rw [← rank_normMatrix_eq hJ, ← Matrix.rank_transpose_mul_self P]
    rfl
  have hR_rank : (rightGram P).rank = (Matrix.diagonal μ).rank := by
    conv_lhs => rw [hR.spectral_theorem]
    exact rank_unit_conj U (Matrix.diagonal μ) hU1
  have hdiag_rank : ((Matrix.diagonal μ).rank : ℝ) =
      ∑ j : J', if μ j = 0 then (0 : ℝ) else 1 := by
    rw [Matrix.rank_diagonal]
    have hcard :
        ((Fintype.card { j : J' // μ j ≠ 0 } : ℕ) : ℝ) =
          ∑ j : J', if μ j = 0 then (0 : ℝ) else 1 := by
      rw [Fintype.card_subtype, Finset.card_filter, Nat.cast_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      by_cases hj : μ j = 0 <;> simp [hj]
    exact hcard
  rw [htrace, hrank, hR_rank, hdiag_rank]

/-- Trace of the right Gram matrix: `tr(Pᵀ * P) = 1 + D(J)`. -/
theorem rightGram_trace_eq {J : Matrix I J' ℝ} (hJ : IsProbTraffic J) :
    (rightGram (normMatrix J)).trace = 1 + pearsonDependence J := by
  have hfrob : (rightGram (normMatrix J)).trace = frobInner (normMatrix J) (normMatrix J) := rfl
  rw [hfrob, pearsonDependence_eq_frob_sub_one hJ]
  ring

/-- Trace-defect identity: `tr(E - R) = rank J - 1 - D(J)`. -/
theorem trace_defect_eq [DecidableEq I] [DecidableEq J']
    {J : Matrix I J' ℝ} (hJ : IsProbTraffic J) :
    (rightGram (normMatrix J) * rightGramPinv (normMatrix J) -
      rightGram (normMatrix J)).trace = (J.rank : ℝ) - 1 - pearsonDependence J := by
  rw [Matrix.trace_sub, rightProj_trace_eq_rank hJ, rightGram_trace_eq hJ]
  ring

/-- Sharp spectral dependence bounds: `0 ≤ D(J) ≤ rank J - 1`. -/
theorem pearson_bounds [DecidableEq I] [DecidableEq J']
    {J : Matrix I J' ℝ} (hJ : IsProbTraffic J) :
    0 ≤ pearsonDependence J ∧ pearsonDependence J ≤ (J.rank : ℝ) - 1 := by
  refine ⟨?_, ?_⟩
  · unfold pearsonDependence
    exact Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => by
      split_ifs with h
      · exact div_nonneg (sq_nonneg _) (le_of_lt h)
      · exact le_rfl
  · have htr : 0 ≤ (rightGram (normMatrix J) * rightGramPinv (normMatrix J) -
        rightGram (normMatrix J)).trace :=
      (rightDefect_posSemidef hJ).trace_nonneg
    rw [trace_defect_eq hJ, sub_nonneg] at htr
    exact htr

/-- Endpoint rigidity: `D(J) = rank J - 1` iff the correspondence matrix `P` is a
partial isometry (`P * Pᵀ * P = P`). -/
theorem pearson_eq_rank_sub_one_iff_partialIsometry [DecidableEq I] [DecidableEq J']
    {J : Matrix I J' ℝ} (hJ : IsProbTraffic J) :
    pearsonDependence J = (J.rank : ℝ) - 1 ↔ IsPartialIsometry (normMatrix J) := by
  set P := normMatrix J
  set R := rightGram P
  set Rpinv := rightGramPinv P
  set E := R * Rpinv
  constructor
  · intro hD
    have htr0 : (E - R).trace = 0 := by
      rw [trace_defect_eq hJ, hD]
      ring
    have hER0 : E - R = 0 := (rightDefect_posSemidef hJ).trace_eq_zero_iff.mp htr0
    have hRE : R = E := (sub_eq_zero.mp hER0).symm
    have hmp := rightGramPinv_isMoorePenrose P
    have hE_idem : E * E = E := by
      calc
        E * E = (R * Rpinv * R) * Rpinv := by simp only [E, Matrix.mul_assoc]
        _ = R * Rpinv := by rw [hmp.1]
    have hR_idem : R * R = R := by
      calc
        R * R = E * E := by rw [hRE]
        _ = E := hE_idem
        _ = R := hRE.symm
    exact (partialIsometry_iff_rightGram_idem P).mpr hR_idem
  · intro hiso
    have hR_idem : R * R = R := (partialIsometry_iff_rightGram_idem P).mp hiso
    have hmp := rightGramPinv_isMoorePenrose P
    have hpinv : Rpinv = R := moorePenrose_eq_self_of_idem (rightGram_transpose P) hR_idem hmp
    have hER0 : E - R = 0 := by
      change R * Rpinv - R = 0
      rw [hpinv, hR_idem, sub_self]
    have htr0 : (E - R).trace = 0 := by rw [hER0, Matrix.trace_zero]
    rw [trace_defect_eq hJ, sub_eq_zero] at htr0
    exact htr0.symm

end MatrixBounds

end SharpBoundAndDefect

end InfoGeometry.LLM.TrafficTrace
