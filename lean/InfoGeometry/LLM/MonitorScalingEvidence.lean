/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import InfoGeometry.LLM.MonitorObservability
import InfoGeometry.Routing.ProofNGram
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic

/-!
# Mandatory Abstention, Positive Scaling Invariance, Aitchison Energy, and Shift Example

Extends `MonitorObservability` and `ProofNGram` with three decision-theoretic and
geometric invariance theorems plus the concrete faulty-grader distribution shift:

1. **Section 1 (`MonitorEvidence`):**
   `SoundPartial`, `abstainingRule` (via `ProofNGram.support`), `abstainingRule_sound`,
   `abstainingRule_maximal`, and `abstainingRule_min_reviews`.
2. **Section 2 (`MonitorScaling`):**
   `diagScale`, `diagScale_minor_zero_iff`, `diagScale_binary_log_zero_iff`
   (positive diagonal scaling preserves the binary zero-logarithm property),
   `logOdds`, `aitchisonEnergy`, and `positive_binary_log_zero_iff_aitchisonEnergy`.
3. **Section 3 (`MonitorExample`):**
   `batch1`, `batch2` (both with `binaryMinRisk = 1/8`, `pearsonDependence = 9/16`,
   and `logModularMap ≠ 0`) together with `frozen_rule_reversal` showing the identity
   decoder degrades from error `1/8` on `batch1` to `7/8` on `batch2`.
-/

noncomputable section

namespace InfoGeometry.LLM.MonitorScalingEvidence

open scoped BigOperators Matrix
open InfoGeometry.Routing.ProofNGram
open InfoGeometry.LLM.TrafficPartialIsometry
open InfoGeometry.LLM.TrafficLogarithm
open InfoGeometry.LLM.TrafficTrace
open InfoGeometry.LLM.ProofTrafficRigidity
open InfoGeometry.LLM.MonitorObservability

set_option autoImplicit false

section MonitorEvidence

/-- A partial monitor rule `d : O → Option Bool` is sound on `rows` if every definite
verdict `some b` matches the true label `y r`. -/
def SoundPartial {Row O : Type*} (rows : Finset Row) (v : Row → O) (y : Row → Bool)
    (d : O → Option Bool) : Prop :=
  ∀ r ∈ rows, ∀ b : Bool, d (v r) = some b → y r = b

/-- Canonical abstaining empirical rule returning `some b` iff every observed row in
fiber `o` has label `b`, and `none` (`⊥`) otherwise. -/
def abstainingRule {Row O : Type*} [DecidableEq O] (rows : Finset Row)
    (v : Row → O) (y : Row → Bool) (o : O) : Option Bool :=
  if support rows v y o = {false} then some false
  else if support rows v y o = {true} then some true
  else none

theorem abstainingRule_sound {Row O : Type*} [DecidableEq O]
    (rows : Finset Row) (v : Row → O) (y : Row → Bool) :
    SoundPartial rows v y (abstainingRule rows v y) := by
  intro r hr b hdec
  have hmem : y r ∈ support rows v y (v r) :=
    mem_support.mpr ⟨r, hr, rfl, rfl⟩
  unfold abstainingRule at hdec
  by_cases hf : support rows v y (v r) = {false}
  · simp only [hf, ↓reduceIte, Option.some.injEq] at hdec
    rw [hf, Finset.mem_singleton] at hmem
    exact hmem.trans hdec
  · by_cases ht : support rows v y (v r) = {true}
    · simp only [hf, ↓reduceIte] at hdec
      simp only [ht, ↓reduceIte, Option.some.injEq] at hdec
      rw [ht, Finset.mem_singleton] at hmem
      exact hmem.trans hdec
    · simp [hf, ht] at hdec

theorem abstainingRule_maximal {Row O : Type*} [DecidableEq O]
    (rows : Finset Row) (v : Row → O) (y : Row → Bool) {d : O → Option Bool}
    (hs : SoundPartial rows v y d) {r : Row} (hr : r ∈ rows) {b : Bool}
    (hdec : d (v r) = some b) :
    abstainingRule rows v y (v r) = some b := by
  have hsupp : support rows v y (v r) = {b} := by
    apply Finset.Subset.antisymm
    · intro c hc
      obtain ⟨r', hr', hv', hy'⟩ := mem_support.mp hc
      rw [Finset.mem_singleton, ← hy']
      exact hs r' hr' b (hv'.symm ▸ hdec)
    · rw [Finset.singleton_subset_iff]
      have hyr : y r = b := hs r hr b hdec
      exact hyr ▸ mem_support.mpr ⟨r, hr, rfl, rfl⟩
  cases b
  · simp [abstainingRule, hsupp]
  · simp [abstainingRule, hsupp]

/-- `abstainingRule` minimizes mandatory review workload among all sound partial rules
on `rows`. -/
theorem abstainingRule_min_reviews {Row O : Type*} [DecidableEq O]
    (rows : Finset Row) (v : Row → O) (y : Row → Bool) {d : O → Option Bool}
    (hs : SoundPartial rows v y d) :
    (rows.filter fun r => abstainingRule rows v y (v r) = none).card ≤
      (rows.filter fun r => d (v r) = none).card := by
  refine Finset.card_le_card fun r hr => ?_
  simp only [Finset.mem_filter] at hr ⊢
  refine ⟨hr.1, ?_⟩
  cases hres : d (v r) with
  | none => rfl
  | some b =>
    have hsome := abstainingRule_maximal rows v y hs hr.1 hres
    rw [hr.2] at hsome
    cases hsome

end MonitorEvidence

section MonitorScaling

/-- Positive diagonal scaling `J' i j = r i * J i j * c j`. -/
def diagScale {I J' : Type*} (r : I → ℝ) (c : J' → ℝ) (J : Matrix I J' ℝ) :
    Matrix I J' ℝ :=
  fun i j => r i * J i j * c j

theorem diagScale_eq_zero_iff {I J' : Type*} (r : I → ℝ) (c : J' → ℝ) (J : Matrix I J' ℝ)
    (hr : ∀ i : I, 0 < r i) (hc : ∀ j : J', 0 < c j) (i : I) (j : J') :
    diagScale r c J i j = 0 ↔ J i j = 0 := by
  unfold diagScale
  constructor
  · intro h
    have hrc : r i * c j ≠ 0 := mul_ne_zero (hr i).ne' (hc j).ne'
    have hmul : (r i * c j) * J i j = 0 := by linarith
    exact (mul_eq_zero.mp hmul).resolve_left hrc
  · intro h
    simp [h]

theorem diagScale_minor_zero_iff {I J' : Type*} (r : I → ℝ) (c : J' → ℝ) (J : Matrix I J' ℝ)
    (hr : ∀ i : I, 0 < r i) (hc : ∀ j : J', 0 < c j)
    (i k : I) (j l : J') :
    diagScale r c J i j * diagScale r c J k l - diagScale r c J i l * diagScale r c J k j = 0 ↔
      J i j * J k l - J i l * J k j = 0 := by
  have hfac :
      diagScale r c J i j * diagScale r c J k l - diagScale r c J i l * diagScale r c J k j =
        (r i * r k * c j * c l) * (J i j * J k l - J i l * J k j) := by
    simp only [diagScale]
    ring
  rw [hfac, mul_eq_zero]
  have hpos : r i * r k * c j * c l ≠ 0 :=
    mul_ne_zero (mul_ne_zero (mul_ne_zero (hr i).ne' (hr k).ne') (hc j).ne') (hc l).ne'
  exact ⟨fun h => h.resolve_left hpos, fun h => Or.inr h⟩

theorem diagScale_binaryMinRisk_eq_zero_iff {O : Type*} [Fintype O]
    (r : Bool → ℝ) (c : O → ℝ) (J : Matrix Bool O ℝ)
    (hr : ∀ b : Bool, 0 < r b) (hc : ∀ o : O, 0 < c o)
    (hJ : IsProbTraffic J) (hJ' : IsProbTraffic (diagScale r c J)) :
    binaryMinRisk (diagScale r c J) = 0 ↔ binaryMinRisk J = 0 := by
  rw [binaryMinRisk_eq_zero_iff hJ', binaryMinRisk_eq_zero_iff hJ]
  refine forall_congr' fun o => ?_
  rw [diagScale_eq_zero_iff r c J hr hc false o, diagScale_eq_zero_iff r c J hr hc true o]

/-- Positive diagonal scaling preserves vanishing of the support-restricted modular logarithm
across arbitrary normalized binary probability tables. -/
theorem diagScale_binary_log_zero_iff {O : Type*} [Fintype O] [DecidableEq O]
    (r : Bool → ℝ) (c : O → ℝ) (J : Matrix Bool O ℝ)
    (hr : ∀ b : Bool, 0 < r b) (hc : ∀ o : O, 0 < c o)
    (hJ : IsProbTraffic J) (hJ' : IsProbTraffic (diagScale r c J)) :
    logModularMap (normMatrix (diagScale r c J)) = 0 ↔
      logModularMap (normMatrix J) = 0 := by
  rw [binary_log_zero_iff_independent_or_zero_risk hJ',
    binary_log_zero_iff_independent_or_zero_risk hJ,
    diagScale_binaryMinRisk_eq_zero_iff r c J hr hc hJ hJ',
    ← independent_iff_minors_zero hJ', ← independent_iff_minors_zero hJ]
  have hmin :
      (∀ i k : Bool, ∀ j l : O,
          diagScale r c J i j * diagScale r c J k l -
            diagScale r c J i l * diagScale r c J k j = 0) ↔
        ∀ i k : Bool, ∀ j l : O, J i j * J k l - J i l * J k j = 0 := by
    refine forall_congr' fun i => forall_congr' fun k =>
      forall_congr' fun j => forall_congr' fun l => ?_
    exact diagScale_minor_zero_iff r c J hr hc i k j l
  rw [hmin]

/-- Binary log-odds ratio `log(J_{1o}) - log(J_{0o})`. -/
def logOdds {O : Type*} (J : Matrix Bool O ℝ) (o : O) : ℝ :=
  Real.log (J true o) - Real.log (J false o)

/-- Squared Aitchison pairwise interaction energy `∑_{o₁, o₂} (ℓ(o₁) - ℓ(o₂))²`. -/
def aitchisonEnergy {O : Type*} [Fintype O] (J : Matrix Bool O ℝ) : ℝ :=
  ∑ o₁ : O, ∑ o₂ : O, (logOdds J o₁ - logOdds J o₂) ^ 2

theorem aitchisonEnergy_eq_zero_iff {O : Type*} [Fintype O] (J : Matrix Bool O ℝ) :
    aitchisonEnergy J = 0 ↔ ∀ o₁ o₂ : O, logOdds J o₁ = logOdds J o₂ := by
  unfold aitchisonEnergy
  have h1 : ∀ o₁ ∈ (Finset.univ : Finset O), 0 ≤ ∑ o₂ : O, (logOdds J o₁ - logOdds J o₂) ^ 2 :=
    fun o₁ _ => Finset.sum_nonneg fun o₂ _ => sq_nonneg _
  rw [Finset.sum_eq_zero_iff_of_nonneg h1]
  simp only [Finset.mem_univ, true_implies]
  constructor
  · intro h o₁ o₂
    have h2 : ∀ o₂ ∈ (Finset.univ : Finset O), 0 ≤ (logOdds J o₁ - logOdds J o₂) ^ 2 :=
      fun _ _ => sq_nonneg _
    have hsq := (Finset.sum_eq_zero_iff_of_nonneg h2).mp (h o₁) o₂ (Finset.mem_univ o₂)
    exact sub_eq_zero.mp (sq_eq_zero_iff.mp hsq)
  · intro h o₁
    refine Finset.sum_eq_zero fun o₂ _ => ?_
    rw [h o₁ o₂, sub_self, zero_pow two_ne_zero]

/-- For every strictly positive binary probability table `J`, the supported modular logarithm
vanishes iff the Aitchison interaction energy vanishes. -/
theorem positive_binary_log_zero_iff_aitchisonEnergy {O : Type*} [Fintype O] [DecidableEq O]
    {J : Matrix Bool O ℝ} (hJ : IsProbTraffic J) (hpos : ∀ b : Bool, ∀ o : O, 0 < J b o) :
    logModularMap (normMatrix J) = 0 ↔ aitchisonEnergy J = 0 := by
  have hnrisk : binaryMinRisk J ≠ 0 := by
    intro h0
    have hpure := (binaryMinRisk_eq_zero_iff hJ).mp h0
    have hnonempty : ∃ o : O, True := by
      by_contra hempty
      have hsum : ∑ b : Bool, ∑ o : O, J b o = 0 := by
        refine Finset.sum_eq_zero fun b _ => Finset.sum_eq_zero fun o _ => ?_
        exact (hempty ⟨o, trivial⟩).elim
      exact one_ne_zero (hJ.2.symm.trans hsum)
    rcases hnonempty with ⟨o, _⟩
    rcases hpure o with hf | ht
    · exact (hpos false o).ne' hf
    · exact (hpos true o).ne' ht
  rw [binary_log_zero_iff_independent_or_zero_risk hJ, ← independent_iff_minors_zero hJ,
    aitchisonEnergy_eq_zero_iff]
  have hor : (∀ i k : Bool, ∀ j l : O, J i j * J k l - J i l * J k j = 0) ∨ binaryMinRisk J = 0 ↔
      ∀ i k : Bool, ∀ j l : O, J i j * J k l - J i l * J k j = 0 :=
    ⟨fun h => h.resolve_right hnrisk, Or.inl⟩
  rw [hor]
  constructor
  · intro hmin o₁ o₂
    have hm := sub_eq_zero.mp (hmin true false o₁ o₂)
    have hdiv : J true o₁ / J false o₁ = J true o₂ / J false o₂ := by
      have hf1 : J false o₁ ≠ 0 := (hpos false o₁).ne'
      have hf2 : J false o₂ ≠ 0 := (hpos false o₂).ne'
      field_simp [hf1, hf2]
      linarith
    have hlog := congrArg Real.log hdiv
    rw [Real.log_div (hpos true o₁).ne' (hpos false o₁).ne',
      Real.log_div (hpos true o₂).ne' (hpos false o₂).ne'] at hlog
    exact hlog
  · intro hlog i k j l
    cases i <;> cases k
    · exact sub_eq_zero.mpr (mul_comm _ _)
    · have hlo := (hlog l j).symm
      rw [logOdds, logOdds, ← Real.log_div (hpos true l).ne' (hpos false l).ne',
        ← Real.log_div (hpos true j).ne' (hpos false j).ne'] at hlo
      have hdiv := Real.log_injOn_pos
        (Set.mem_Ioi.mpr (div_pos (hpos true l) (hpos false l)))
        (Set.mem_Ioi.mpr (div_pos (hpos true j) (hpos false j))) hlo.symm
      have hf1 : J false j ≠ 0 := (hpos false j).ne'
      have hf2 : J false l ≠ 0 := (hpos false l).ne'
      field_simp [hf1, hf2] at hdiv
      exact sub_eq_zero.mpr (by rw [mul_comm (J false j), hdiv, mul_comm])
    · have hlo := hlog j l
      rw [logOdds, logOdds, ← Real.log_div (hpos true j).ne' (hpos false j).ne',
        ← Real.log_div (hpos true l).ne' (hpos false l).ne'] at hlo
      have hdiv := Real.log_injOn_pos
        (Set.mem_Ioi.mpr (div_pos (hpos true j) (hpos false j)))
        (Set.mem_Ioi.mpr (div_pos (hpos true l) (hpos false l))) hlo
      have hf1 : J false j ≠ 0 := (hpos false j).ne'
      have hf2 : J false l ≠ 0 := (hpos false l).ne'
      field_simp [hf1, hf2] at hdiv
      exact sub_eq_zero.mpr (by rw [hdiv, mul_comm])
    · exact sub_eq_zero.mpr (mul_comm _ _)

end MonitorScaling

section MonitorExample

/-- Historical faulty-grader batch (`7/8` self-report accuracy). -/
def batch1 : Matrix Bool Bool ℝ :=
  fun b o => if b = o then 7 / 16 else 1 / 16

/-- Distribution-shifted faulty-grader batch (`1/8` frozen self-report accuracy). -/
def batch2 : Matrix Bool Bool ℝ :=
  fun b o => if b = o then 1 / 16 else 7 / 16

theorem batch1_isProbTraffic : IsProbTraffic batch1 := by
  refine ⟨fun b o => by cases b <;> cases o <;> simp [batch1] <;> norm_num, ?_⟩
  simp [batch1]
  norm_num

theorem batch2_isProbTraffic : IsProbTraffic batch2 := by
  refine ⟨fun b o => by cases b <;> cases o <;> simp [batch2] <;> norm_num, ?_⟩
  simp [batch2]
  norm_num

theorem batch1_binaryMinRisk : binaryMinRisk batch1 = 1 / 8 := by
  simp [binaryMinRisk, batch1]
  norm_num

theorem batch2_binaryMinRisk : binaryMinRisk batch2 = 1 / 8 := by
  simp [binaryMinRisk, batch2]
  norm_num

private theorem batch1_rowMargin (b : Bool) : rowMargin batch1 b = 1 / 2 := by
  cases b <;> simp [rowMargin, batch1] <;> norm_num

private theorem batch1_colMargin (o : Bool) : colMargin batch1 o = 1 / 2 := by
  cases o <;> simp [colMargin, batch1] <;> norm_num

private theorem batch2_rowMargin (b : Bool) : rowMargin batch2 b = 1 / 2 := by
  cases b <;> simp [rowMargin, batch2] <;> norm_num

private theorem batch2_colMargin (o : Bool) : colMargin batch2 o = 1 / 2 := by
  cases o <;> simp [colMargin, batch2] <;> norm_num

theorem batch1_pearson : pearsonDependence batch1 = 9 / 16 := by
  simp only [pearsonDependence, batch1_rowMargin, batch1_colMargin]
  simp [batch1]
  norm_num

theorem batch2_pearson : pearsonDependence batch2 = 9 / 16 := by
  simp only [pearsonDependence, batch2_rowMargin, batch2_colMargin]
  simp [batch2]
  norm_num

theorem batch1_log_ne_zero : logModularMap (normMatrix batch1) ≠ 0 := by
  rw [binary_log_ne_zero_iff batch1_isProbTraffic, batch1_pearson, batch1_binaryMinRisk]
  constructor <;> norm_num

theorem batch2_log_ne_zero : logModularMap (normMatrix batch2) ≠ 0 := by
  rw [binary_log_ne_zero_iff batch2_isProbTraffic, batch2_pearson, batch2_binaryMinRisk]
  constructor <;> norm_num

/-- Both batches preserve `D = 9/16` and `E* = 1/8`, while the frozen identity decision
`b = o` suffers probability reversal `1/8` → `7/8`. -/
theorem frozen_rule_reversal :
    (∑ b : Bool, ∑ o : Bool, if b ≠ o then batch1 b o else 0) = 1 / 8 ∧
      (∑ b : Bool, ∑ o : Bool, if b ≠ o then batch2 b o else 0) = 7 / 8 := by
  simp [batch1, batch2]
  norm_num

end MonitorExample

end InfoGeometry.LLM.MonitorScalingEvidence
