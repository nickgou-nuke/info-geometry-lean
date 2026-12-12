/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import InfoGeometry.LLM.TrafficConnected

/-!
# Proof Traffic Rigidity Counterexamples, Rational Bounds, and Axiom Audit

1. `disconnectedDiag`: rank-two disconnected matrix `diag(1/2, 1/2)` with
   `normMatrix = I₂`, `logModularMap = 0`, `pearsonDependence = 1 = rank - 1`,
   yet `J ≠ m nᵀ`, showing connectivity in `TrafficConnected` is sharp.
2. `nonintegral_pearson_log_nonzero`: any probability table whose Pearson
   statistic lies strictly between two consecutive integers (`k < D(J) < k + 1`,
   including `6 < D(J) < 7`) cannot have zero supported modular logarithm.
3. `skewConnected`: connected rank-two interior witness `[[1/2, 1/4], [0, 1/4]]`
   with `D(J) = 1/3 ∈ (0, 1)` and `logModularMap ≠ 0`.
4. Axiom verification of the key rigidity theorems.
-/

namespace InfoGeometry.LLM.ProofTrafficRigidityAudit

open scoped BigOperators Matrix
open InfoGeometry.LLM.TrafficPartialIsometry
open InfoGeometry.LLM.TrafficFactor
open InfoGeometry.LLM.TrafficCoordinates
open InfoGeometry.LLM.TrafficLogarithm
open InfoGeometry.LLM.TrafficTrace
open InfoGeometry.LLM.ProofTrafficRigidity
open InfoGeometry.LLM.TrafficConnected

section RankFreeNonTriviality

/-- Rank-free non-triviality certificate: whenever `D(J)` lies strictly between
consecutive integers `(k : ℝ) < D(J) < (k : ℝ) + 1` (e.g. `6 < D(J) < 7`),
`D(J) ≠ rank J - 1` and hence `log Δ_P|_{S_P} ≠ 0`. -/
theorem nonintegral_pearson_log_nonzero {I J' : Type*} [Fintype I] [Fintype J']
    [DecidableEq I] [DecidableEq J'] {J : Matrix I J' ℝ} (hJ : IsProbTraffic J)
    (k : ℕ) (hlow : (k : ℝ) < pearsonDependence J)
    (hhigh : pearsonDependence J < (k : ℝ) + 1) :
    logModularMap (normMatrix J) ≠ 0 := by
  intro hlog
  have hrig := traffic_log_zero_iff hJ
  have hD : pearsonDependence J = (J.rank : ℝ) - 1 :=
    (hrig.1.trans (hrig.2.1.trans hrig.2.2)).mp hlog
  have h1 : 1 ≤ J.rank := one_le_rank_of_isProbTraffic hJ
  have hr_nat : ((J.rank - 1 : ℕ) : ℝ) = (J.rank : ℝ) - 1 := by
    rw [Nat.cast_sub h1, Nat.cast_one]
  rw [← hr_nat] at hD
  rw [hD] at hlow hhigh
  have hk1 : k < J.rank - 1 := by exact_mod_cast hlow
  have hk2 : J.rank - 1 < k + 1 := by exact_mod_cast hhigh
  omega

/-- Concrete `6 < D(J) < 7` specialization. -/
theorem pearson_between_six_and_seven_log_nonzero {I J' : Type*} [Fintype I] [Fintype J']
    [DecidableEq I] [DecidableEq J'] {J : Matrix I J' ℝ} (hJ : IsProbTraffic J)
    (hlow : (6 : ℝ) < pearsonDependence J) (hhigh : pearsonDependence J < 7) :
    logModularMap (normMatrix J) ≠ 0 := by
  have hhigh' : pearsonDependence J < ((6 : ℕ) : ℝ) + 1 := by norm_num; exact hhigh
  exact nonintegral_pearson_log_nonzero hJ 6 (by norm_num; exact hlow) hhigh'

end RankFreeNonTriviality

section DisconnectedCounterexample

/-- Two-component diagonal traffic `diag(1/2, 1/2)`. -/
noncomputable def disconnectedDiag : Matrix (Fin 2) (Fin 2) ℝ :=
  !![1 / 2, 0; 0, 1 / 2]

theorem disconnectedDiag_isProbTraffic : IsProbTraffic disconnectedDiag := by
  constructor
  · intro i j
    fin_cases i <;> fin_cases j <;> simp [disconnectedDiag]
  · simp [disconnectedDiag, Fin.sum_univ_two]
    norm_num

theorem disconnectedDiag_rowMargin (i : Fin 2) : rowMargin disconnectedDiag i = 1 / 2 := by
  fin_cases i <;> simp [rowMargin, disconnectedDiag, Fin.sum_univ_two]

theorem disconnectedDiag_colMargin (j : Fin 2) : colMargin disconnectedDiag j = 1 / 2 := by
  fin_cases j <;> simp [colMargin, disconnectedDiag, Fin.sum_univ_two]

theorem disconnectedDiag_normMatrix_eq_one :
    normMatrix disconnectedDiag = (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
  ext i j
  have hhalf : (1 / 2 : ℝ) ≠ 0 := by norm_num
  have hsq : Real.sqrt (1 / 2 : ℝ) * Real.sqrt (1 / 2 : ℝ) = 1 / 2 :=
    Real.mul_self_sqrt (by norm_num)
  fin_cases i <;> fin_cases j <;>
    · simp only [normMatrix, sqrtRowMargin, sqrtColMargin,
        disconnectedDiag_rowMargin, disconnectedDiag_colMargin,
        hhalf, or_self, ↓reduceIte, hsq]
      simp [disconnectedDiag]

theorem disconnectedDiag_log_zero :
    logModularMap (normMatrix disconnectedDiag) = 0 := by
  have hiso : IsPartialIsometry (normMatrix disconnectedDiag) := by
    rw [disconnectedDiag_normMatrix_eq_one]
    simp [IsPartialIsometry]
  have hrig := traffic_log_zero_iff disconnectedDiag_isProbTraffic
  exact (hrig.1.trans hrig.2.1).mpr hiso

theorem disconnectedDiag_pearson :
    pearsonDependence disconnectedDiag = 1 := by
  unfold pearsonDependence
  simp only [Fin.sum_univ_two, disconnectedDiag_rowMargin, disconnectedDiag_colMargin]
  simp only [disconnectedDiag, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
  norm_num

theorem disconnectedDiag_rank : disconnectedDiag.rank = 2 := by
  rw [← rank_normMatrix_eq disconnectedDiag_isProbTraffic, disconnectedDiag_normMatrix_eq_one,
    Matrix.rank_one]
  simp

theorem disconnectedDiag_not_independent :
    disconnectedDiag ≠
      Matrix.vecMulVec (rowMargin disconnectedDiag) (colMargin disconnectedDiag) := by
  intro heq
  have h00 := congrFun (congrFun heq 0) 0
  simp only [Matrix.vecMulVec_apply, disconnectedDiag_rowMargin,
    disconnectedDiag_colMargin] at h00
  simp only [disconnectedDiag, Matrix.of_apply, Matrix.cons_val_zero] at h00
  norm_num at h00

theorem disconnectedDiag_not_connected : ¬ RowGraphConnected disconnectedDiag := by
  intro hconn
  have ha0 : ActiveRow disconnectedDiag 0 := by
    simp [ActiveRow, disconnectedDiag_rowMargin]
  have ha1 : ActiveRow disconnectedDiag 1 := by
    simp [ActiveRow, disconnectedDiag_rowMargin]
  have hreach := hconn 0 1 ha0 ha1
  have hno : ∀ k : Fin 2, RowOverlap disconnectedDiag 0 k → k = 0 := by
    intro k hk
    rcases hk with ⟨j, h0j, hkj⟩
    fin_cases j
    · fin_cases k
      · rfl
      · simp [disconnectedDiag] at hkj
    · simp [disconnectedDiag] at h0j
  have hzero : ∀ k : Fin 2, Relation.ReflTransGen (RowOverlap disconnectedDiag) 0 k → k = 0 := by
    intro k hr
    induction hr with
    | refl => rfl
    | @tail b c _ hbc ih =>
        subst ih
        exact hno c hbc
  exact one_ne_zero (hzero 1 hreach)

end DisconnectedCounterexample

section ConnectedInteriorWitness

/-- Connected rank-two traffic with strictly interior Pearson dependence `1 / 3 ∈ (0, 1)`. -/
noncomputable def skewConnected : Matrix (Fin 2) (Fin 2) ℝ :=
  !![1 / 2, 1 / 4; 0, 1 / 4]

theorem skewConnected_isProbTraffic : IsProbTraffic skewConnected := by
  constructor
  · intro i j
    fin_cases i <;> fin_cases j <;> simp [skewConnected]
  · simp [skewConnected, Fin.sum_univ_two]
    norm_num

theorem skewConnected_pearson : pearsonDependence skewConnected = 1 / 3 := by
  have hr0 : rowMargin skewConnected 0 = 3 / 4 := by
    simp [rowMargin, skewConnected, Fin.sum_univ_two]; norm_num
  have hr1 : rowMargin skewConnected 1 = 1 / 4 := by
    simp [rowMargin, skewConnected, Fin.sum_univ_two]
  have hc0 : colMargin skewConnected 0 = 1 / 2 := by
    simp [colMargin, skewConnected, Fin.sum_univ_two]
  have hc1 : colMargin skewConnected 1 = 1 / 2 := by
    simp [colMargin, skewConnected, Fin.sum_univ_two]; norm_num
  unfold pearsonDependence
  simp only [Fin.sum_univ_two, hr0, hr1, hc0, hc1]
  simp only [skewConnected, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
  norm_num

theorem skewConnected_log_nonzero :
    logModularMap (normMatrix skewConnected) ≠ 0 := by
  have hlow : ((0 : ℕ) : ℝ) < pearsonDependence skewConnected := by
    rw [skewConnected_pearson]; norm_num
  have hhigh : pearsonDependence skewConnected < ((0 : ℕ) : ℝ) + 1 := by
    rw [skewConnected_pearson]; norm_num
  exact nonintegral_pearson_log_nonzero skewConnected_isProbTraffic 0 hlow hhigh

end ConnectedInteriorWitness

#print axioms modularOp_self
#print axioms supported_identity_iff_partialIsometry
#print axioms frobInner_modularOp_eq_frobInner_factorOp
#print axioms frobInner_modularOp_self_pos
#print axioms rightGramPinv_isMoorePenrose
#print axioms supportedEigenvalues_pos
#print axioms logModularMap_eq_zero_iff_id
#print axioms trace_defect_eq
#print axioms pearson_bounds
#print axioms traffic_log_zero_iff
#print axioms traffic_log_zero_iff_spectrum
#print axioms proof_traffic_rigidity
#print axioms connected_log_zero_iff_independent
#print axioms disconnectedDiag_log_zero
#print axioms disconnectedDiag_not_independent
#print axioms skewConnected_log_nonzero

end InfoGeometry.LLM.ProofTrafficRigidityAudit
