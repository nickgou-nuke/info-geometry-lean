/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import InfoGeometry.LLM.ProofTrafficRigidity
import Mathlib.Logic.Relation

/-!
# Sparse Connected-Support Converse for the Zero-Logarithm Criterion

Constructs the row-overlap graph on nonempty rows (`0 < rowMargin J i`), where
`RowOverlap J i k` holds iff there exists column `j` with `0 < J i j ∧ 0 < J k j`:

1. `leftGram_nonneg` & `leftGram_pos_of_rowOverlap`: every row-overlap edge forces
   strictly positive left-Gram entry `0 < (P * Pᵀ)_{ik}`.
2. `max_principle_prop`: if `(P * Pᵀ) *ᵥ v = v`, `0 ≤ c * √m - v`, and `w i = 0`,
   positivity of `(P * Pᵀ)_{ik}` propagates zeros across every `RowOverlap` edge.
3. `connected_log_zero_iff_independent`: on any connected probability table `J`,
   `log Δ_P|_{S_P} = 0 ↔ J = m nᵀ`.
-/

namespace InfoGeometry.LLM.TrafficConnected

open scoped BigOperators Matrix
open InfoGeometry.LLM.TrafficPartialIsometry
open InfoGeometry.LLM.TrafficLogarithm
open InfoGeometry.LLM.TrafficTrace
open InfoGeometry.LLM.ProofTrafficRigidity

section RowOverlapGraph

variable {I J' : Type*} [Fintype I] [Fintype J']

/-- Active rows have positive marginal mass. -/
def ActiveRow (J : Matrix I J' ℝ) (i : I) : Prop :=
  0 < rowMargin J i

/-- Two rows overlap in the support graph iff they share a positive column. -/
def RowOverlap (J : Matrix I J' ℝ) (i k : I) : Prop :=
  ∃ j : J', 0 < J i j ∧ 0 < J k j

/-- Connectivity of active rows under transitive closure of positive column overlaps. -/
def RowGraphConnected (J : Matrix I J' ℝ) : Prop :=
  ∀ i k : I, ActiveRow J i → ActiveRow J k → Relation.ReflTransGen (RowOverlap J) i k

theorem activeRow_iff_rowMargin_ne_zero {J : Matrix I J' ℝ} (hJ : IsProbTraffic J) (i : I) :
    ActiveRow J i ↔ rowMargin J i ≠ 0 :=
  ⟨ne_of_gt, fun h => lt_of_le_of_ne (rowMargin_nonneg hJ i) (Ne.symm h)⟩

theorem exists_activeRow {J : Matrix I J' ℝ} (hJ : IsProbTraffic J) :
    ∃ i : I, ActiveRow J i := by
  by_contra hnone
  push Not at hnone
  have h0 : ∑ i : I, rowMargin J i = 0 := by
    refine Finset.sum_eq_zero fun i _ => ?_
    have hle : rowMargin J i ≤ 0 := not_lt.mp (hnone i)
    exact le_antisymm hle (rowMargin_nonneg hJ i)
  exact one_ne_zero ((rowMargin_sum_one hJ).symm.trans h0)

theorem leftGram_nonneg {J : Matrix I J' ℝ} (hJ : IsProbTraffic J) (i k : I) :
    0 ≤ leftGram (normMatrix J) i k := by
  unfold leftGram
  simp only [Matrix.mul_apply, Matrix.transpose_apply]
  exact Finset.sum_nonneg fun j _ =>
    mul_nonneg (normMatrix_nonneg hJ i j) (normMatrix_nonneg hJ k j)

theorem normMatrix_pos_of_pos {J : Matrix I J' ℝ} (hJ : IsProbTraffic J)
    {i : I} {j : J'} (hij : 0 < J i j) :
    0 < normMatrix J i j := by
  have hmi : 0 < rowMargin J i :=
    lt_of_lt_of_le hij (Finset.single_le_sum (fun j' _ => hJ.1 i j') (Finset.mem_univ j))
  have hnj : 0 < colMargin J j :=
    lt_of_lt_of_le hij (Finset.single_le_sum (fun i' _ => hJ.1 i' j) (Finset.mem_univ i))
  simp only [normMatrix, hmi.ne', hnj.ne', or_self, ↓reduceIte, sqrtRowMargin, sqrtColMargin]
  exact div_pos hij (mul_pos (Real.sqrt_pos.mpr hmi) (Real.sqrt_pos.mpr hnj))

theorem leftGram_pos_of_rowOverlap {J : Matrix I J' ℝ} (hJ : IsProbTraffic J)
    {i k : I} (hov : RowOverlap J i k) :
    0 < leftGram (normMatrix J) i k := by
  rcases hov with ⟨j, hij, hkj⟩
  have hterm : 0 < normMatrix J i j * normMatrix J k j :=
    mul_pos (normMatrix_pos_of_pos hJ hij) (normMatrix_pos_of_pos hJ hkj)
  unfold leftGram
  simp only [Matrix.mul_apply, Matrix.transpose_apply]
  exact lt_of_lt_of_le hterm
    (Finset.single_le_sum
      (fun j' _ => mul_nonneg (normMatrix_nonneg hJ i j') (normMatrix_nonneg hJ k j'))
      (Finset.mem_univ j))

private lemma propagate_zero_step {J : Matrix I J' ℝ} (hJ : IsProbTraffic J)
    {w : I → ℝ} (hw_nn : ∀ i, 0 ≤ w i) (hw_fix : (leftGram (normMatrix J)).mulVec w = w)
    {i k : I} (hwi : w i = 0) (hov : RowOverlap J i k) :
    w k = 0 := by
  have hsum : ∑ k' : I, leftGram (normMatrix J) i k' * w k' = 0 := by
    have hfix := congrFun hw_fix i
    simp only [Matrix.mulVec, dotProduct] at hfix
    exact hfix.trans hwi
  have hterm : leftGram (normMatrix J) i k * w k = 0 :=
    (Finset.sum_eq_zero_iff_of_nonneg fun k' _ =>
      mul_nonneg (leftGram_nonneg hJ i k') (hw_nn k')).mp hsum k (Finset.mem_univ k)
  have hL_pos := leftGram_pos_of_rowOverlap hJ hov
  exact (mul_eq_zero.mp hterm).resolve_left hL_pos.ne'

private lemma propagate_zero_reach {J : Matrix I J' ℝ} (hJ : IsProbTraffic J)
    {w : I → ℝ} (hw_nn : ∀ i, 0 ≤ w i) (hw_fix : (leftGram (normMatrix J)).mulVec w = w)
    {i₀ k : I} (hwi : w i₀ = 0) (hreach : Relation.ReflTransGen (RowOverlap J) i₀ k) :
    w k = 0 := by
  induction hreach with
  | refl => exact hwi
  | tail _ hstep ih => exact propagate_zero_step hJ hw_nn hw_fix ih hstep

private lemma column_proportional_of_connected {J : Matrix I J' ℝ} (hJ : IsProbTraffic J)
    (hconn : RowGraphConnected J) (hiso : IsPartialIsometry (normMatrix J)) (j₀ : J') :
    ∀ i : I, normMatrix J i j₀ = Real.sqrt (colMargin J j₀) * sqrtRowMargin J i := by
  classical
  let P := normMatrix J
  let L := leftGram P
  let u := sqrtRowMargin J
  let v : I → ℝ := fun i => P i j₀
  have hv_fix : L.mulVec v = v := by
    have hLP : leftGram P * P = P := hiso
    ext i
    have hij := congrFun (congrFun hLP i) j₀
    simpa [L, P, v, Matrix.mulVec, dotProduct, Matrix.mul_apply] using hij
  have hu_fix : L.mulVec u = u := leftGram_normMatrix_mulVec_sqrtRow hJ
  let S : Finset I := Finset.univ.filter (fun i => 0 < rowMargin J i)
  have hS_ne : S.Nonempty := by
    obtain ⟨i₀, hi₀⟩ := exists_activeRow hJ
    exact ⟨i₀, Finset.mem_filter.mpr ⟨Finset.mem_univ i₀, hi₀⟩⟩
  obtain ⟨i_max, hi_max_mem, hmax⟩ := Finset.exists_max_image S (fun i => v i / u i) hS_ne
  let c : ℝ := v i_max / u i_max
  let w : I → ℝ := fun i => c * u i - v i
  have hi_max_pos : 0 < rowMargin J i_max := (Finset.mem_filter.mp hi_max_mem).2
  have hui_max_pos : 0 < u i_max := Real.sqrt_pos.mpr hi_max_pos
  have hw_nn : ∀ i : I, 0 ≤ w i := by
    intro i
    by_cases hi : 0 < rowMargin J i
    · have hiS : i ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩
      have hui_pos : 0 < u i := Real.sqrt_pos.mpr hi
      have hdiv : v i / u i ≤ c := hmax i hiS
      have hle : v i ≤ c * u i := (div_le_iff₀ hui_pos).mp hdiv
      exact sub_nonneg.mpr hle
    · have hri0 : rowMargin J i = 0 :=
        le_antisymm (not_lt.mp hi) (rowMargin_nonneg hJ i)
      have hu0 : u i = 0 := by simp [u, sqrtRowMargin, hri0]
      have hv0 : v i = 0 := normMatrix_eq_zero_of_rowMargin hri0 j₀
      simp [w, hu0, hv0]
  have hw_fix : L.mulVec w = w := by
    ext i
    simp only [Matrix.mulVec, dotProduct, w]
    have hl : (∑ k : I, L i k * (c * u k - v k)) =
        c * (∑ k : I, L i k * u k) - ∑ k : I, L i k * v k := by
      simp_rw [mul_sub, Finset.sum_sub_distrib, mul_left_comm (L i _), ← Finset.mul_sum]
    have hu_i := congrFun hu_fix i
    have hv_i := congrFun hv_fix i
    simp only [Matrix.mulVec, dotProduct] at hu_i hv_i
    rw [hl, hu_i, hv_i]
  have hw_max : w i_max = 0 := by
    simp only [w, c]
    rw [div_mul_cancel₀ _ hui_max_pos.ne', sub_self]
  have hw_zero_active : ∀ i : I, ActiveRow J i → w i = 0 := fun i hi =>
    propagate_zero_reach hJ hw_nn hw_fix hw_max (hconn i_max i hi_max_pos hi)
  have hv_prop : ∀ i : I, v i = c * u i := by
    intro i
    by_cases hi : 0 < rowMargin J i
    · exact (sub_eq_zero.mp (hw_zero_active i hi)).symm
    · have hri0 : rowMargin J i = 0 :=
        le_antisymm (not_lt.mp hi) (rowMargin_nonneg hJ i)
      have hu0 : u i = 0 := by simp [u, sqrtRowMargin, hri0]
      have hv0 : v i = 0 := normMatrix_eq_zero_of_rowMargin hri0 j₀
      simp [hv0, hu0]
  intro i
  by_cases hnj : colMargin J j₀ = 0
  · have hP0 : P i j₀ = 0 := normMatrix_eq_zero_of_colMargin hnj i
    simpa [P, hnj] using hP0
  · have hnj_pos : 0 < colMargin J j₀ :=
      lt_of_le_of_ne (colMargin_nonneg hJ j₀) (Ne.symm hnj)
    have hsn_pos : 0 < Real.sqrt (colMargin J j₀) := Real.sqrt_pos.mpr hnj_pos
    have hsum_j :
        colMargin J j₀ = c * Real.sqrt (colMargin J j₀) := by
      calc
        colMargin J j₀ = ∑ i' : I, J i' j₀ := rfl
        _ = ∑ i' : I, u i' * v i' * sqrtColMargin J j₀ := by
              refine Finset.sum_congr rfl fun i' _ => ?_
              exact (entry_factorization hJ i' j₀).symm
        _ = ∑ i' : I, c * rowMargin J i' * Real.sqrt (colMargin J j₀) := by
              refine Finset.sum_congr rfl fun i' _ => ?_
              rw [hv_prop i']
              change u i' * (c * u i') * Real.sqrt (colMargin J j₀) =
                c * rowMargin J i' * Real.sqrt (colMargin J j₀)
              rw [mul_left_comm (u i') c,
                show u i' * u i' = rowMargin J i' from
                  Real.mul_self_sqrt (rowMargin_nonneg hJ i')]
        _ = c * (∑ i' : I, rowMargin J i') * Real.sqrt (colMargin J j₀) := by
              simp_rw [← Finset.sum_mul, ← Finset.mul_sum]
        _ = c * Real.sqrt (colMargin J j₀) := by
              rw [rowMargin_sum_one hJ, mul_one]
    have hc_eq : c = Real.sqrt (colMargin J j₀) := by
      have hsq : Real.sqrt (colMargin J j₀) * Real.sqrt (colMargin J j₀) =
          c * Real.sqrt (colMargin J j₀) := by
        rw [Real.mul_self_sqrt hnj_pos.le]
        exact hsum_j
      exact (mul_right_cancel₀ hsn_pos.ne' hsq).symm
    change v i = Real.sqrt (colMargin J j₀) * u i
    rw [hv_prop i, hc_eq]

/-- Connected zero-logarithm independence converse:
whenever the row-overlap graph is connected, `log Δ_P|_{S_P} = 0 ↔ J = m nᵀ`. -/
theorem connected_log_zero_iff_independent [DecidableEq I] [DecidableEq J']
    {J : Matrix I J' ℝ} (hJ : IsProbTraffic J) (hconn : RowGraphConnected J) :
    logModularMap (normMatrix J) = 0 ↔
      J = Matrix.vecMulVec (rowMargin J) (colMargin J) := by
  have hrig := traffic_log_zero_iff hJ
  constructor
  · intro hlog
    have hiso : IsPartialIsometry (normMatrix J) := (hrig.1.trans hrig.2.1).mp hlog
    ext i j
    simp only [Matrix.vecMulVec_apply]
    have hPij := column_proportional_of_connected hJ hconn hiso j i
    calc
      J i j = sqrtRowMargin J i * normMatrix J i j * sqrtColMargin J j :=
          (entry_factorization hJ i j).symm
      _ = sqrtRowMargin J i * (sqrtColMargin J j * sqrtRowMargin J i) *
            sqrtColMargin J j := by
          rw [hPij]
          rfl
      _ = (sqrtRowMargin J i * sqrtRowMargin J i) *
            (sqrtColMargin J j * sqrtColMargin J j) := by
          rw [mul_comm (sqrtColMargin J j) (sqrtRowMargin J i), ← mul_assoc,
            mul_assoc (sqrtRowMargin J i * sqrtRowMargin J i)]
      _ = rowMargin J i * colMargin J j := by
          change Real.sqrt (rowMargin J i) * Real.sqrt (rowMargin J i) *
            (Real.sqrt (colMargin J j) * Real.sqrt (colMargin J j)) = _
          rw [Real.mul_self_sqrt (rowMargin_nonneg hJ i),
            Real.mul_self_sqrt (colMargin_nonneg hJ j)]
  · intro hind
    have hrank : J.rank = 1 := by
      rw [← rank_normMatrix_eq hJ]
      exact (independent_iff_rank_normMatrix_eq_one hJ).mp hind
    have hD0 : pearsonDependence J = 0 :=
      (pearsonDependence_eq_zero_iff_independent hJ).mpr hind
    have hD_end : pearsonDependence J = (J.rank : ℝ) - 1 := by
      rw [hD0, hrank, Nat.cast_one, sub_self]
    exact (hrig.1.trans (hrig.2.1.trans hrig.2.2)).mpr hD_end

end RowOverlapGraph

end InfoGeometry.LLM.TrafficConnected
