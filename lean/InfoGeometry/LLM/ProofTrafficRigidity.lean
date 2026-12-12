/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import InfoGeometry.LLM.TrafficTrace

/-!
# Proof Traffic Rigidity: Unified Normalization, Independence, Rank, and Modular Theorem

Combines the preceding layers into the main structural theorems:

1. `one_le_rank_of_isProbTraffic` & `pearsonDependence_eq_zero_iff_independent`:
   `D(J) = 0 ↔ J = m nᵀ`.
2. `independent_iff_rank_normMatrix_eq_one` & `independent_iff_minors_zero`:
   sparse polynomial independence criteria
   `J = m nᵀ ↔ (normMatrix J).rank = 1 ↔ ∀ i k j l, J i j * J k l - J i l * J k j = 0`.
3. `traffic_log_zero_iff` & `traffic_log_zero_iff_spectrum`:
   five-way zero-logarithm equivalence
   `log Δ_P|_{S_P} = 0 ↔ Δ_P|_{S_P} = id ↔ P * Pᵀ * P = P ↔ spec(Pᵀ * P) ⊆ {0, 1} ↔ D(J) = rank J - 1`.
4. `proof_traffic_rigidity`: unified summary package for normalized probability traffic `J`.
-/

namespace InfoGeometry.LLM.ProofTrafficRigidity

open scoped BigOperators Matrix
open InfoGeometry.Singular.MoorePenrose
open InfoGeometry.LLM.TrafficPartialIsometry
open InfoGeometry.LLM.TrafficCoordinates
open InfoGeometry.LLM.TrafficLogarithm
open InfoGeometry.LLM.TrafficTrace

section Independence

variable {I J' : Type*} [Fintype I] [Fintype J']

/-- Every probability traffic matrix has `1 ≤ rank J` from `0 ≤ D(J) ≤ rank J - 1`. -/
theorem one_le_rank_of_isProbTraffic [DecidableEq I] [DecidableEq J']
    {J : Matrix I J' ℝ} (hJ : IsProbTraffic J) :
    1 ≤ J.rank := by
  have hb := pearson_bounds hJ
  have h1 : (1 : ℝ) ≤ (J.rank : ℝ) := sub_nonneg.mp (hb.1.trans hb.2)
  exact_mod_cast h1

/-- Vanishing Pearson statistic characterizes statistical independence `J = m nᵀ`. -/
theorem pearsonDependence_eq_zero_iff_independent {J : Matrix I J' ℝ} (hJ : IsProbTraffic J) :
    pearsonDependence J = 0 ↔ J = Matrix.vecMulVec (rowMargin J) (colMargin J) := by
  constructor
  · intro hD
    unfold pearsonDependence at hD
    have hnonneg :
        ∀ i ∈ (Finset.univ : Finset I),
          0 ≤ ∑ j : J',
            if 0 < rowMargin J i * colMargin J j then
              (J i j - rowMargin J i * colMargin J j) ^ 2 / (rowMargin J i * colMargin J j)
            else 0 := fun i _ => Finset.sum_nonneg fun j _ => by
      split_ifs with h
      · exact div_nonneg (sq_nonneg _) h.le
      · exact le_rfl
    have hi := (Finset.sum_eq_zero_iff_of_nonneg hnonneg).mp hD
    ext i j
    simp only [Matrix.vecMulVec_apply]
    by_cases hmn : 0 < rowMargin J i * colMargin J j
    · have hj_nn :
          ∀ j ∈ (Finset.univ : Finset J'),
            0 ≤ if 0 < rowMargin J i * colMargin J j then
              (J i j - rowMargin J i * colMargin J j) ^ 2 / (rowMargin J i * colMargin J j)
            else 0 := fun j _ => by
          split_ifs with h
          · exact div_nonneg (sq_nonneg _) h.le
          · exact le_rfl
      have hterm := (Finset.sum_eq_zero_iff_of_nonneg hj_nn).mp
        (hi i (Finset.mem_univ i)) j (Finset.mem_univ j)
      simp only [hmn, ↓reduceIte, div_eq_zero_iff] at hterm
      rcases hterm with hsq | hden
      · exact sub_eq_zero.mp (sq_eq_zero_iff.mp hsq)
      · exact (hmn.ne' hden).elim
    · have hzero : rowMargin J i = 0 ∨ colMargin J j = 0 := by
        by_contra hboth
        push Not at hboth
        exact hmn (mul_pos (lt_of_le_of_ne (rowMargin_nonneg hJ i) (Ne.symm hboth.1))
          (lt_of_le_of_ne (colMargin_nonneg hJ j) (Ne.symm hboth.2)))
      rcases hzero with hri | hcj
      · simp [hri, eq_zero_of_rowMargin_eq_zero hJ hri j]
      · simp [hcj, eq_zero_of_colMargin_eq_zero hJ hcj i]
  · intro hind
    unfold pearsonDependence
    refine Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun j _ => ?_
    have hij : J i j = rowMargin J i * colMargin J j := by
      simpa [Matrix.vecMulVec_apply] using congrFun (congrFun hind i) j
    split_ifs <;> simp [hij]

/-- Rank-one characterization: `J = m nᵀ ↔ (normMatrix J).rank = 1`. -/
theorem independent_iff_rank_normMatrix_eq_one [DecidableEq I] [DecidableEq J']
    {J : Matrix I J' ℝ} (hJ : IsProbTraffic J) :
    J = Matrix.vecMulVec (rowMargin J) (colMargin J) ↔ (normMatrix J).rank = 1 := by
  rw [rank_normMatrix_eq hJ]
  constructor
  · intro hind
    apply le_antisymm
    · conv_lhs => rw [hind]
      exact Matrix.rank_vecMulVec_le (rowMargin J) (colMargin J)
    · exact one_le_rank_of_isProbTraffic hJ
  · intro hr
    have hb := pearson_bounds hJ
    rw [hr, Nat.cast_one, sub_self] at hb
    have hD0 : pearsonDependence J = 0 := le_antisymm hb.2 hb.1
    exact (pearsonDependence_eq_zero_iff_independent hJ).mp hD0

/-- Sparse polynomial independence test: all `2 × 2` minors vanish iff `J = m nᵀ`. -/
theorem independent_iff_minors_zero {J : Matrix I J' ℝ} (hJ : IsProbTraffic J) :
    (∀ i k : I, ∀ j l : J', J i j * J k l - J i l * J k j = 0) ↔
      J = Matrix.vecMulVec (rowMargin J) (colMargin J) := by
  constructor
  · intro hmin
    ext i j
    simp only [Matrix.vecMulVec_apply]
    have hres :
        (∑ k : I, ∑ l : J', (J i j * J k l - J i l * J k j)) =
          J i j - rowMargin J i * colMargin J j := by
      calc
        (∑ k : I, ∑ l : J', (J i j * J k l - J i l * J k j))
            = ∑ k : I, (J i j * rowMargin J k - (∑ l : J', J i l) * J k j) := by
                refine Finset.sum_congr rfl fun k _ => ?_
                rw [Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.sum_mul]
                rfl
        _ = J i j * (∑ k : I, rowMargin J k) - rowMargin J i * ∑ k : I, J k j := by
              rw [Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
              rfl
        _ = J i j - rowMargin J i * colMargin J j := by
              rw [rowMargin_sum_one hJ, mul_one]
              rfl
    have hsum0 : (∑ k : I, ∑ l : J', (J i j * J k l - J i l * J k j)) = 0 :=
      Finset.sum_eq_zero fun k _ => Finset.sum_eq_zero fun l _ => hmin i k j l
    exact sub_eq_zero.mp (hres.symm.trans hsum0)
  · intro hind i k j l
    have hij : J i j = rowMargin J i * colMargin J j := by
      simpa [Matrix.vecMulVec_apply] using congrFun (congrFun hind i) j
    have hkl : J k l = rowMargin J k * colMargin J l := by
      simpa [Matrix.vecMulVec_apply] using congrFun (congrFun hind k) l
    have hil : J i l = rowMargin J i * colMargin J l := by
      simpa [Matrix.vecMulVec_apply] using congrFun (congrFun hind i) l
    have hkj : J k j = rowMargin J k * colMargin J j := by
      simpa [Matrix.vecMulVec_apply] using congrFun (congrFun hind k) j
    rw [hij, hkl, hil, hkj]
    ring

end Independence

section ZeroLogarithmAndRigidity

variable {I J' : Type*} [Fintype I] [Fintype J'] [DecidableEq I] [DecidableEq J']

/-- Full equivalence of modular triviality, partial-isometry identity, and Pearson endpoint:
`log Δ_P|_{S_P} = 0 ↔ Δ_P|_{S_P} = id ↔ P * Pᵀ * P = P ↔ D(J) = rank J - 1`. -/
theorem traffic_log_zero_iff {J : Matrix I J' ℝ} (hJ : IsProbTraffic J) :
    let P := normMatrix J
    (logModularMap P = 0 ↔ supportedModularMap P = LinearMap.id) ∧
      (supportedModularMap P = LinearMap.id ↔ IsPartialIsometry P) ∧
      (IsPartialIsometry P ↔ pearsonDependence J = (J.rank : ℝ) - 1) := by
  intro P
  have hu : ∃ u : I → ℝ, u ≠ 0 ∧ (leftGram P).mulVec u = u :=
    ⟨sqrtRowMargin J, sqrtRowMargin_ne_zero hJ, leftGram_normMatrix_mulVec_sqrtRow hJ⟩
  have h1 : logModularMap P = 0 ↔ supportedModularMap P = LinearMap.id :=
    logModularMap_eq_zero_iff_id P
  have h2 : supportedModularMap P = LinearMap.id ↔ IsPartialIsometry P :=
    (supportedModularMap_eq_id_iff P).trans
      (supported_identity_iff_partialIsometry P (rightGramPinv P)
        (rightGramPinv_isMoorePenrose P) hu)
  have h3 : IsPartialIsometry P ↔ pearsonDependence J = (J.rank : ℝ) - 1 :=
    (pearson_eq_rank_sub_one_iff_partialIsometry hJ).symm
  exact ⟨h1, h2, h3⟩

/-- Spectral formulation of the zero-logarithm equivalence:
`log Δ_P|_{S_P} = 0 ↔ spectrum ℝ (Pᵀ * P) ⊆ {0, 1}`. -/
theorem traffic_log_zero_iff_spectrum {J : Matrix I J' ℝ} (hJ : IsProbTraffic J) :
    let P := normMatrix J
    logModularMap P = 0 ↔ ∀ x ∈ spectrum ℝ (rightGram P), x = (0 : ℝ) ∨ x = 1 := by
  intro P
  have ht := traffic_log_zero_iff hJ
  exact ht.1.trans (ht.2.1.trans (partialIsometry_iff_spectrum_subset P))

/-- Master proof-traffic rigidity theorem unifying factorization, rank preservation,
sparse minor independence, Pearson bounds, modular stationarity, and zero-logarithm criteria. -/
theorem proof_traffic_rigidity {J : Matrix I J' ℝ} (hJ : IsProbTraffic J) :
    let P := normMatrix J
    let Rpinv := rightGramPinv P
    Matrix.diagonal (sqrtRowMargin J) * P * Matrix.diagonal (sqrtColMargin J) = J ∧
      P.rank = J.rank ∧
      modularOp P Rpinv P = P ∧
      (0 ≤ pearsonDependence J ∧ pearsonDependence J ≤ (J.rank : ℝ) - 1) ∧
      ((∀ i k : I, ∀ j l : J', J i j * J k l - J i l * J k j = 0) ↔ P.rank = 1) ∧
      (logModularMap P = 0 ↔ pearsonDependence J = (J.rank : ℝ) - 1) ∧
      (logModularMap P = 0 ↔ ∀ x ∈ spectrum ℝ (rightGram P), x = (0 : ℝ) ∨ x = 1) := by
  intro P Rpinv
  have hspec := traffic_log_zero_iff hJ
  refine ⟨factorization_eq hJ, rank_normMatrix_eq hJ, ?_, pearson_bounds hJ, ?_, ?_, ?_⟩
  · exact modularOp_self P Rpinv (rightGramPinv_isMoorePenrose P)
  · exact (independent_iff_minors_zero hJ).trans (independent_iff_rank_normMatrix_eq_one hJ)
  · exact hspec.1.trans (hspec.2.1.trans hspec.2.2)
  · exact traffic_log_zero_iff_spectrum hJ

end ZeroLogarithmAndRigidity

end InfoGeometry.LLM.ProofTrafficRigidity
