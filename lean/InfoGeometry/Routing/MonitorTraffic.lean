/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import InfoGeometry.LLM.ProofTrafficRigidity
import InfoGeometry.Routing.MonitorRisk

set_option autoImplicit false

/-!
# Monitor Verdict Traffic Matrices and Binary Modular Rigidity

Constructs the empirical joint verdict matrix `verdictTraffic w v₁ v₂` from
two finite observations `(v₁, v₂)` on a probability space `(X, w)` and
connects it to `InfoGeometry.LLM.ProofTrafficRigidity`:

1. `verdictTraffic_isProbTraffic`, `verdictTraffic_rowMargin`, `verdictTraffic_colMargin`:
   normalized traffic structure whose marginals match `MonitorRisk.fiberWeight`.
2. `verdictTraffic_independent_iff` & `verdictTraffic_log_zero_iff`:
   direct specialization of the 2×2-minor independence criterion and the
   five-way zero-logarithm theorem `log Δ_P|_{S_P} = 0 ↔ D(J) = rank J - 1`.
3. `binaryDet` & `binary_pearsonDependence_eq`:
   exact `2 × 2` binary-verdict formula
   `D(J) = (J₀₀ J₁₁ - J₀₁ J₁₀)^2 / (m₀ m₁ n₀ n₁)` whenever all marginals are
   strictly positive, proving `0 ≤ D(J) ≤ 1` directly for binary verdicts.
-/

namespace InfoGeometry.Routing.MonitorTraffic

open scoped BigOperators Matrix
open InfoGeometry.Singular.MoorePenrose
open InfoGeometry.LLM.TrafficPartialIsometry
open InfoGeometry.LLM.TrafficCoordinates
open InfoGeometry.LLM.TrafficLogarithm
open InfoGeometry.LLM.TrafficTrace
open InfoGeometry.LLM.ProofTrafficRigidity
open InfoGeometry.Routing.MonitorRisk

section JointTraffic

variable {X I J' : Type*} [Fintype X] [Fintype I] [Fintype J'] [DecidableEq I] [DecidableEq J']

/-- Empirical joint traffic matrix `J_{ij} = ∑_{v₁(x)=i, v₂(x)=j} w(x)` induced by a pair
of finite verdict maps `v₁ : X → I`, `v₂ : X → J'`. -/
def verdictTraffic (w : X → ℝ) (v₁ : X → I) (v₂ : X → J') : Matrix I J' ℝ :=
  fun i j => ∑ x : X, if v₁ x = i ∧ v₂ x = j then w x else 0

omit [Fintype I] in
theorem verdictTraffic_rowMargin (w : X → ℝ) (v₁ : X → I) (v₂ : X → J') (i : I) :
    rowMargin (verdictTraffic w v₁ v₂) i = fiberWeight w v₁ i := by
  unfold rowMargin verdictTraffic fiberWeight
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun x _ => ?_
  by_cases hi : v₁ x = i
  · simp [hi, Finset.sum_ite_eq]
  · simp [hi]

omit [Fintype J'] in
theorem verdictTraffic_colMargin (w : X → ℝ) (v₁ : X → I) (v₂ : X → J') (j : J') :
    colMargin (verdictTraffic w v₁ v₂) j = fiberWeight w v₂ j := by
  unfold colMargin verdictTraffic fiberWeight
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun x _ => ?_
  by_cases hj : v₂ x = j
  · simp [hj, Finset.sum_ite_eq]
  · simp [hj]

theorem verdictTraffic_isProbTraffic {w : X → ℝ} (hw : ∀ x, 0 ≤ w x)
    (hsum : ∑ x : X, w x = 1) (v₁ : X → I) (v₂ : X → J') :
    IsProbTraffic (verdictTraffic w v₁ v₂) := by
  refine ⟨?_, ?_⟩
  · intro i j
    exact Finset.sum_nonneg fun x _ => by split_ifs <;> simp [hw x]
  · have hrow : (∑ i : I, ∑ j : J', verdictTraffic w v₁ v₂ i j) =
        ∑ i : I, rowMargin (verdictTraffic w v₁ v₂) i := rfl
    rw [hrow]
    simp_rw [verdictTraffic_rowMargin, sum_fiberWeight, hsum]

theorem verdictTraffic_independent_iff {w : X → ℝ} (hw : ∀ x, 0 ≤ w x)
    (hsum : ∑ x : X, w x = 1) (v₁ : X → I) (v₂ : X → J') :
    let J := verdictTraffic w v₁ v₂
    (pearsonDependence J = 0 ↔ J = Matrix.vecMulVec (rowMargin J) (colMargin J)) ∧
      ((∀ i k : I, ∀ j l : J', J i j * J k l - J i l * J k j = 0) ↔
        J = Matrix.vecMulVec (rowMargin J) (colMargin J)) ∧
      ((normMatrix J).rank = 1 ↔ J = Matrix.vecMulVec (rowMargin J) (colMargin J)) := by
  intro J
  have hJ : IsProbTraffic J := verdictTraffic_isProbTraffic hw hsum v₁ v₂
  exact ⟨pearsonDependence_eq_zero_iff_independent hJ,
    independent_iff_minors_zero hJ,
    (independent_iff_rank_normMatrix_eq_one hJ).symm⟩

theorem verdictTraffic_log_zero_iff {w : X → ℝ} (hw : ∀ x, 0 ≤ w x)
    (hsum : ∑ x : X, w x = 1) (v₁ : X → I) (v₂ : X → J') :
    let J := verdictTraffic w v₁ v₂
    let P := normMatrix J
    (logModularMap P = 0 ↔ pearsonDependence J = (J.rank : ℝ) - 1) ∧
      (logModularMap P = 0 ↔ ∀ x ∈ spectrum ℝ (rightGram P), x = (0 : ℝ) ∨ x = 1) := by
  intro J P
  have hJ : IsProbTraffic J := verdictTraffic_isProbTraffic hw hsum v₁ v₂
  have ht := traffic_log_zero_iff hJ
  exact ⟨ht.1.trans (ht.2.1.trans ht.2.2), traffic_log_zero_iff_spectrum hJ⟩

end JointTraffic

section BinaryVerdictRigidity

/-- Determinant `J₀₀ J₁₁ - J₀₁ J₁₀` of a `2 × 2` binary verdict traffic table. -/
def binaryDet (J : Matrix (Fin 2) (Fin 2) ℝ) : ℝ :=
  J 0 0 * J 1 1 - J 0 1 * J 1 0

private theorem binary_deviation_scalar (a b c d det : ℝ)
    (htot : a + b + c + d = 1) (hdet : det = a * d - b * c) :
    (a - (a + b) * (a + c) = det) ∧
      (b - (a + b) * (b + d) = -det) ∧
      (c - (c + d) * (a + c) = -det) ∧
      (d - (c + d) * (b + d) = det) := by
  rw [hdet]
  refine ⟨?_, ?_, ?_, ?_⟩
  · calc
      a - (a + b) * (a + c) = a * (a + b + c + d) - (a + b) * (a + c) := by rw [htot, mul_one]
      _ = a * d - b * c := by ring
  · calc
      b - (a + b) * (b + d) = b * (a + b + c + d) - (a + b) * (b + d) := by rw [htot, mul_one]
      _ = -(a * d - b * c) := by ring
  · calc
      c - (c + d) * (a + c) = c * (a + b + c + d) - (c + d) * (a + c) := by rw [htot, mul_one]
      _ = -(a * d - b * c) := by ring
  · calc
      d - (c + d) * (b + d) = d * (a + b + c + d) - (c + d) * (b + d) := by rw [htot, mul_one]
      _ = a * d - b * c := by ring

private theorem binary_pearson_scalar (m₀ m₁ n₀ n₁ det : ℝ)
    (hm : m₀ + m₁ = 1) (hn : n₀ + n₁ = 1)
    (hm0 : m₀ ≠ 0) (hm1 : m₁ ≠ 0) (hn0 : n₀ ≠ 0) (hn1 : n₁ ≠ 0) :
    (det ^ 2 / (m₀ * n₀) + det ^ 2 / (m₀ * n₁)) +
        (det ^ 2 / (m₁ * n₀) + det ^ 2 / (m₁ * n₁)) =
      det ^ 2 / (m₀ * m₁ * n₀ * n₁) := by
  have hm' : 1 / m₀ + 1 / m₁ = 1 / (m₀ * m₁) := by
    rw [div_add_div _ _ hm0 hm1, one_mul, mul_one, add_comm m₁ m₀, hm]
  have hn' : 1 / n₀ + 1 / n₁ = 1 / (n₀ * n₁) := by
    rw [div_add_div _ _ hn0 hn1, one_mul, mul_one, add_comm n₁ n₀, hn]
  calc
    (det ^ 2 / (m₀ * n₀) + det ^ 2 / (m₀ * n₁)) +
        (det ^ 2 / (m₁ * n₀) + det ^ 2 / (m₁ * n₁))
        = det ^ 2 * ((1 / m₀ + 1 / m₁) * (1 / n₀ + 1 / n₁)) := by ring
    _ = det ^ 2 * ((1 / (m₀ * m₁)) * (1 / (n₀ * n₁))) := by rw [hm', hn']
    _ = det ^ 2 / (m₀ * m₁ * n₀ * n₁) := by ring

theorem binary_deviation_identities {J : Matrix (Fin 2) (Fin 2) ℝ} (hJ : IsProbTraffic J) :
    (J 0 0 - rowMargin J 0 * colMargin J 0 = binaryDet J) ∧
      (J 0 1 - rowMargin J 0 * colMargin J 1 = -binaryDet J) ∧
      (J 1 0 - rowMargin J 1 * colMargin J 0 = -binaryDet J) ∧
      (J 1 1 - rowMargin J 1 * colMargin J 1 = binaryDet J) := by
  have htot : J 0 0 + J 0 1 + J 1 0 + J 1 1 = 1 := by
    have hs := hJ.2
    rw [Fin.sum_univ_two, Fin.sum_univ_two, Fin.sum_univ_two] at hs
    simpa [add_assoc] using hs
  have hm0 : rowMargin J 0 = J 0 0 + J 0 1 := by simp [rowMargin, Fin.sum_univ_two]
  have hm1 : rowMargin J 1 = J 1 0 + J 1 1 := by simp [rowMargin, Fin.sum_univ_two]
  have hn0 : colMargin J 0 = J 0 0 + J 1 0 := by simp [colMargin, Fin.sum_univ_two]
  have hn1 : colMargin J 1 = J 0 1 + J 1 1 := by simp [colMargin, Fin.sum_univ_two]
  rw [hm0, hm1, hn0, hn1]
  exact binary_deviation_scalar (J 0 0) (J 0 1) (J 1 0) (J 1 1) (binaryDet J) htot rfl

/-- **Binary Pearson–Determinant Identity:**
For any `2 × 2` probability traffic matrix with strictly positive marginals, the Pearson
dependence statistic equals `(det J)^2 / (m₀ m₁ n₀ n₁)` exactly. -/
theorem binary_pearsonDependence_eq {J : Matrix (Fin 2) (Fin 2) ℝ} (hJ : IsProbTraffic J)
    (hm0 : 0 < rowMargin J 0) (hm1 : 0 < rowMargin J 1)
    (hn0 : 0 < colMargin J 0) (hn1 : 0 < colMargin J 1) :
    pearsonDependence J =
      binaryDet J ^ 2 / (rowMargin J 0 * rowMargin J 1 * colMargin J 0 * colMargin J 1) := by
  have hm_sum : rowMargin J 0 + rowMargin J 1 = 1 := by
    simpa [Fin.sum_univ_two] using rowMargin_sum_one hJ
  have hn_sum : colMargin J 0 + colMargin J 1 = 1 := by
    simpa [Fin.sum_univ_two] using colMargin_sum_one hJ
  rcases binary_deviation_identities hJ with ⟨h00, h01, h10, h11⟩
  have hp00 : 0 < rowMargin J 0 * colMargin J 0 := mul_pos hm0 hn0
  have hp01 : 0 < rowMargin J 0 * colMargin J 1 := mul_pos hm0 hn1
  have hp10 : 0 < rowMargin J 1 * colMargin J 0 := mul_pos hm1 hn0
  have hp11 : 0 < rowMargin J 1 * colMargin J 1 := mul_pos hm1 hn1
  unfold pearsonDependence
  rw [Fin.sum_univ_two, Fin.sum_univ_two, Fin.sum_univ_two]
  simp only [hp00, hp01, hp10, hp11, ↓reduceIte, h00, h01, h10, h11, neg_sq]
  exact binary_pearson_scalar (rowMargin J 0) (rowMargin J 1) (colMargin J 0) (colMargin J 1)
    (binaryDet J) hm_sum hn_sum hm0.ne' hm1.ne' hn0.ne' hn1.ne'

/-- Every `2 × 2` binary verdict traffic table obeys `0 ≤ D(J) ≤ 1`. -/
theorem binary_pearsonDependence_le_one {J : Matrix (Fin 2) (Fin 2) ℝ} (hJ : IsProbTraffic J) :
    0 ≤ pearsonDependence J ∧ pearsonDependence J ≤ 1 := by
  have hb := pearson_bounds hJ
  have hr : (J.rank : ℝ) ≤ 2 := by
    have hrk : J.rank ≤ Fintype.card (Fin 2) := Matrix.rank_le_card_height J
    have hcard : Fintype.card (Fin 2) = 2 := Fintype.card_fin 2
    rw [hcard] at hrk
    exact_mod_cast hrk
  have hsub : (J.rank : ℝ) - 1 ≤ 1 :=
    sub_le_iff_le_add.mpr (hr.trans_eq (by norm_num))
  exact ⟨hb.1, hb.2.trans hsub⟩

/-- Non-commutativity witness for finite real traffic operators. -/
theorem exists_noncomm_verdictMatrix :
    ∃ A B : Matrix (Fin 2) (Fin 2) ℝ, A * B ≠ B * A := by
  refine ⟨!![1, 0; 0, 0], !![0, 1; 1, 0], ?_⟩
  intro h
  have h01 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℝ => M 0 1) h
  norm_num [Matrix.mul_apply] at h01

end BinaryVerdictRigidity

end InfoGeometry.Routing.MonitorTraffic
