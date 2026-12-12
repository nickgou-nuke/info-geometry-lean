/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import InfoGeometry.LLM.TrafficConnected
import InfoGeometry.Core.PeirceCompressionDefect
import Mathlib.Tactic

/-!
# Observable Verdicts, Irreducible Binary Risk, Peirce Traces, and Binary Modular Rigidity

Connects proof-search observability, exact decision risk, noncommutative Peirce corner
traces, and support-restricted modular operators:

1. **Section 1 (Exact Binary Risk & Strict Refinement):**
   `minBinaryError`, `majorityDecoder`, `minBinaryError_le_decisionError`,
   `decisionError_majorityDecoder`, `minBinaryError_refine_le`, and
   `minBinaryError_refine_strict_iff` (an auxiliary bit strictly reduces minimum risk iff
   it splits some observation fiber into two opposite strict majorities).
2. **Section 2 (Dynamical Peirce Trace Observability):**
   `trace_iff_corner` (`∀ x y, p x = p y → ∀ n, p (T^n x) = p (T^n y) ↔ p T (1 - p) = 0`),
   `corner_zero_imp_defect_zero`, and `two_by_two_counterexample` showing the two-step
   compression defect can vanish while `p T (1 - p) ≠ 0`.
3. **Section 3 (Binary Modular Rigidity):**
   `binaryMinRisk`, `binary_pure_isPartialIsometry`,
   `binary_log_zero_iff_independent_or_zero_risk` (`log Δ = 0 ↔ J = m nᵀ ∨ E* = 0`), and
   `binary_log_ne_zero_iff` (`log Δ ≠ 0 ↔ 0 < D(J) ∧ 0 < E*`).
-/

noncomputable section

namespace InfoGeometry.LLM.MonitorObservability

open scoped BigOperators Matrix
open InfoGeometry.Core.PeirceCompressionDefect
open InfoGeometry.LLM.TrafficPartialIsometry
open InfoGeometry.LLM.TrafficLogarithm
open InfoGeometry.LLM.TrafficTrace
open InfoGeometry.LLM.ProofTrafficRigidity
open InfoGeometry.LLM.TrafficConnected

set_option autoImplicit false

section MonitorRisk

/-- Total weight of observations with fiber `o` and true binary label `b`. -/
def classWeight {X O : Type*} [Fintype X] [DecidableEq O]
    (w : X → ℝ) (v : X → O) (y : X → Bool) (b : Bool) (o : O) : ℝ :=
  ∑ x : X, if v x = o ∧ y x = b then w x else 0

/-- Weighted classification error of a binary decision rule `d : O → Bool`. -/
def decisionError {X O : Type*} [Fintype X]
    (w : X → ℝ) (v : X → O) (y : X → Bool) (d : O → Bool) : ℝ :=
  ∑ x : X, if d (v x) ≠ y x then w x else 0

/-- Irreducible Bayes binary classification error `∑ o, min (n₀(o)) (n₁(o))`. -/
def minBinaryError {X O : Type*} [Fintype X] [Fintype O] [DecidableEq O]
    (w : X → ℝ) (v : X → O) (y : X → Bool) : ℝ :=
  ∑ o : O, min (classWeight w v y false o) (classWeight w v y true o)

/-- Conditional majority decision rule minimizing weighted binary error. -/
def majorityDecoder {X O : Type*} [Fintype X] [DecidableEq O]
    (w : X → ℝ) (v : X → O) (y : X → Bool) (o : O) : Bool :=
  decide (classWeight w v y false o < classWeight w v y true o)

theorem decisionError_eq_sum_fibers {X O : Type*} [Fintype X] [Fintype O] [DecidableEq O]
    (w : X → ℝ) (v : X → O) (y : X → Bool) (d : O → Bool) :
    decisionError w v y d =
      ∑ o : O, classWeight w v y (!(d o)) o := by
  unfold decisionError classWeight
  have hpart : ∀ x : X,
      (if d (v x) ≠ y x then w x else 0) =
        ∑ o : O, if v x = o ∧ y x = !(d o) then w x else 0 := by
    intro x
    have hsplit :
        ∀ o : O, (if v x = o ∧ y x = !(d o) then w x else 0) =
          if o = v x then (if d (v x) ≠ y x then w x else 0) else 0 := by
      intro o
      by_cases ho : o = v x
      · subst ho
        cases d (v x) <;> cases y x <;> simp
      · simp [ho, Ne.symm ho]
    simp_rw [hsplit]
    simp [Finset.sum_ite_eq']
  simp_rw [hpart]
  exact Finset.sum_comm

theorem minBinaryError_le_decisionError {X O : Type*} [Fintype X] [Fintype O] [DecidableEq O]
    (w : X → ℝ) (v : X → O) (y : X → Bool) (d : O → Bool) :
    minBinaryError w v y ≤ decisionError w v y d := by
  rw [minBinaryError, decisionError_eq_sum_fibers]
  refine Finset.sum_le_sum fun o _ => ?_
  cases d o
  · simp
  · simp

theorem decisionError_majorityDecoder {X O : Type*} [Fintype X] [Fintype O] [DecidableEq O]
    (w : X → ℝ) (v : X → O) (y : X → Bool) :
    decisionError w v y (majorityDecoder w v y) = minBinaryError w v y := by
  rw [decisionError_eq_sum_fibers, minBinaryError]
  refine Finset.sum_congr rfl fun o _ => ?_
  unfold majorityDecoder
  by_cases hlt : classWeight w v y false o < classWeight w v y true o
  · simp [hlt, min_eq_left hlt.le]
  · have hle : classWeight w v y true o ≤ classWeight w v y false o := not_lt.mp hlt
    simp [hlt, min_eq_right hle]

private theorem classWeight_split_bit {X O : Type*} [Fintype X] [DecidableEq O]
    (w : X → ℝ) (v : X → O) (g : X → Bool) (y : X → Bool) (b : Bool) (o : O) :
    classWeight w v y b o =
      classWeight w (fun x => (v x, g x)) y b (o, false) +
        classWeight w (fun x => (v x, g x)) y b (o, true) := by
  simp only [classWeight, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun x _ => ?_
  by_cases hv : v x = o <;> by_cases hy : y x = b <;> by_cases hg : g x = true <;>
    simp [hv, hy, hg]

private theorem min_add_min_le_min_add (a₀ a₁ b₀ b₁ : ℝ) :
    min a₀ b₀ + min a₁ b₁ ≤ min (a₀ + a₁) (b₀ + b₁) := by
  simp only [min_def]
  split_ifs <;> linarith

private theorem min_add_min_lt_min_add_iff (a₀ a₁ b₀ b₁ : ℝ) :
    min a₀ b₀ + min a₁ b₁ < min (a₀ + a₁) (b₀ + b₁) ↔
      (b₀ - a₀) * (b₁ - a₁) < 0 := by
  constructor
  · intro hlt
    by_contra hge
    have hnonneg : 0 ≤ (b₀ - a₀) * (b₁ - a₁) := not_lt.mp hge
    rcases le_total a₀ b₀ with h0 | h0 <;> rcases le_total a₁ b₁ with h1 | h1
    · have hmin : min (a₀ + a₁) (b₀ + b₁) = a₀ + a₁ := min_eq_left (by linarith)
      simp [min_eq_left h0, min_eq_left h1, hmin] at hlt
    · have hmul : (b₀ - a₀) * (b₁ - a₁) ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr h0) (sub_nonpos.mpr h1)
      have heq : (b₀ - a₀) * (b₁ - a₁) = 0 := le_antisymm hmul hnonneg
      rcases mul_eq_zero.mp heq with h0' | h1'
      · have h0'' : a₀ = b₀ := (sub_eq_zero.mp h0').symm
        subst h0''
        have hmin : min (a₀ + a₁) (a₀ + b₁) = a₀ + b₁ := min_eq_right (by linarith)
        simp [min_eq_right h1, hmin] at hlt
      · have h1'' : a₁ = b₁ := (sub_eq_zero.mp h1').symm
        subst h1''
        have hmin : min (a₀ + a₁) (b₀ + a₁) = a₀ + a₁ := min_eq_left (by linarith)
        simp [min_eq_left h0, hmin] at hlt
    · have hmul : (b₀ - a₀) * (b₁ - a₁) ≤ 0 :=
        mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr h0) (sub_nonneg.mpr h1)
      have heq : (b₀ - a₀) * (b₁ - a₁) = 0 := le_antisymm hmul hnonneg
      rcases mul_eq_zero.mp heq with h0' | h1'
      · have h0'' : a₀ = b₀ := (sub_eq_zero.mp h0').symm
        subst h0''
        have hmin : min (a₀ + a₁) (a₀ + b₁) = a₀ + a₁ := min_eq_left (by linarith)
        simp [min_eq_left h1, hmin] at hlt
      · have h1'' : a₁ = b₁ := (sub_eq_zero.mp h1').symm
        subst h1''
        have hmin : min (a₀ + a₁) (b₀ + a₁) = b₀ + a₁ := min_eq_right (by linarith)
        simp [min_eq_right h0, hmin] at hlt
    · have hmin : min (a₀ + a₁) (b₀ + b₁) = b₀ + b₁ := min_eq_right (by linarith)
      simp [min_eq_right h0, min_eq_right h1, hmin] at hlt
  · intro hneg
    rcases lt_trichotomy a₀ b₀ with h0 | h0 | h0
    · have h1 : b₁ < a₁ := by
        by_contra hle
        have : 0 ≤ (b₀ - a₀) * (b₁ - a₁) :=
          mul_nonneg (sub_nonneg.mpr h0.le) (sub_nonneg.mpr (not_lt.mp hle))
        linarith
      simp only [min_eq_left h0.le, min_eq_right h1.le, lt_min_iff]
      constructor <;> linarith
    · subst h0; simp at hneg
    · have h1 : a₁ < b₁ := by
        by_contra hle
        have : 0 ≤ (b₀ - a₀) * (b₁ - a₁) :=
          mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr h0.le) (sub_nonpos.mpr (not_lt.mp hle))
        linarith
      simp only [min_eq_right h0.le, min_eq_left h1.le, lt_min_iff]
      constructor <;> linarith

private theorem minBinaryError_pair_eq {X O : Type*} [Fintype X] [Fintype O] [DecidableEq O]
    (w : X → ℝ) (v : X → O) (g : X → Bool) (y : X → Bool) :
    minBinaryError w (fun x => (v x, g x)) y =
      ∑ o : O, (min (classWeight w (fun x => (v x, g x)) y false (o, false))
          (classWeight w (fun x => (v x, g x)) y true (o, false)) +
        min (classWeight w (fun x => (v x, g x)) y false (o, true))
          (classWeight w (fun x => (v x, g x)) y true (o, true))) := by
  unfold minBinaryError
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun o _ => ?_
  rw [Fintype.sum_bool, add_comm]

theorem minBinaryError_refine_le {X O : Type*} [Fintype X] [Fintype O] [DecidableEq O]
    (w : X → ℝ) (v : X → O) (g : X → Bool) (y : X → Bool) :
    minBinaryError w (fun x => (v x, g x)) y ≤ minBinaryError w v y := by
  rw [minBinaryError_pair_eq, minBinaryError]
  refine Finset.sum_le_sum fun o _ => ?_
  rw [classWeight_split_bit w v g y false o, classWeight_split_bit w v g y true o]
  exact min_add_min_le_min_add _ _ _ _

/-- Adding a binary feature `g` strictly reduces irreducible classification risk iff
there exists an observation fiber `o` split into two opposite strict majorities. -/
theorem minBinaryError_refine_strict_iff {X O : Type*} [Fintype X] [Fintype O] [DecidableEq O]
    (w : X → ℝ) (v : X → O) (g : X → Bool) (y : X → Bool) :
    minBinaryError w (fun x => (v x, g x)) y < minBinaryError w v y ↔
      ∃ o : O,
        (classWeight w (fun x => (v x, g x)) y true (o, false) -
            classWeight w (fun x => (v x, g x)) y false (o, false)) *
          (classWeight w (fun x => (v x, g x)) y true (o, true) -
            classWeight w (fun x => (v x, g x)) y false (o, true)) < 0 := by
  rw [minBinaryError_pair_eq, minBinaryError]
  have hle : ∀ o ∈ (Finset.univ : Finset O),
      min (classWeight w (fun x => (v x, g x)) y false (o, false))
          (classWeight w (fun x => (v x, g x)) y true (o, false)) +
        min (classWeight w (fun x => (v x, g x)) y false (o, true))
          (classWeight w (fun x => (v x, g x)) y true (o, true)) ≤
        min (classWeight w v y false o) (classWeight w v y true o) := by
    intro o _
    rw [classWeight_split_bit w v g y false o, classWeight_split_bit w v g y true o]
    exact min_add_min_le_min_add _ _ _ _
  constructor
  · intro hlt
    have hex : ∃ o ∈ (Finset.univ : Finset O),
        min (classWeight w (fun x => (v x, g x)) y false (o, false))
            (classWeight w (fun x => (v x, g x)) y true (o, false)) +
          min (classWeight w (fun x => (v x, g x)) y false (o, true))
            (classWeight w (fun x => (v x, g x)) y true (o, true)) <
          min (classWeight w v y false o) (classWeight w v y true o) := by
      by_contra hnone
      push Not at hnone
      have hge :
          ∑ o : O, min (classWeight w v y false o) (classWeight w v y true o) ≤
            ∑ o : O, (min (classWeight w (fun x => (v x, g x)) y false (o, false))
                (classWeight w (fun x => (v x, g x)) y true (o, false)) +
              min (classWeight w (fun x => (v x, g x)) y false (o, true))
                (classWeight w (fun x => (v x, g x)) y true (o, true))) :=
        Finset.sum_le_sum fun o ho => hnone o ho
      linarith
    rcases hex with ⟨o, _, ho⟩
    rw [classWeight_split_bit w v g y false o, classWeight_split_bit w v g y true o,
      min_add_min_lt_min_add_iff] at ho
    exact ⟨o, ho⟩
  · rintro ⟨o, ho⟩
    refine Finset.sum_lt_sum hle ⟨o, Finset.mem_univ o, ?_⟩
    rw [classWeight_split_bit w v g y false o, classWeight_split_bit w v g y true o,
      min_add_min_lt_min_add_iff]
    exact ho

end MonitorRisk

section MonitorDynamics

/-- Exact dynamical observability criterion in an associative ring:
every multi-step trace `p (T^n x)` is determined by `p x` iff the hidden-to-visible
Peirce corner `p * T * (1 - p)` vanishes. -/
theorem trace_iff_corner {A : Type*} [Ring A] (p T : A) (hp : p * p = p) :
    (∀ x y : A, p * x = p * y → ∀ n : ℕ, p * (T ^ n * x) = p * (T ^ n * y)) ↔
      p * T * (1 - p) = 0 := by
  constructor
  · intro hobs
    have hp_idem : p * (1 - p) = 0 := by noncomm_ring [hp]
    have h1 := hobs (1 - p) 0 (by rw [hp_idem, mul_zero]) 1
    simpa [pow_one, mul_zero, ← mul_assoc] using h1
  · intro hcorner x y hxy n
    induction n with
    | zero => simpa using hxy
    | succ k ih =>
      have hpT : p * T = p * T * p := by
        calc
          p * T = p * T * p + p * T * (1 - p) := by noncomm_ring
          _ = p * T * p := by rw [hcorner, add_zero]
      calc
        p * (T ^ (k + 1) * x) = (p * T) * (T ^ k * x) := by
            rw [pow_succ', mul_assoc, mul_assoc]
        _ = (p * T * p) * (T ^ k * x) := by conv_lhs => rw [hpT]
        _ = (p * T) * (p * (T ^ k * x)) := by noncomm_ring
        _ = (p * T) * (p * (T ^ k * y)) := by rw [ih]
        _ = (p * T * p) * (T ^ k * y) := by noncomm_ring
        _ = (p * T) * (T ^ k * y) := by rw [← hpT]
        _ = p * (T ^ (k + 1) * y) := by rw [pow_succ', mul_assoc, mul_assoc]

theorem corner_zero_imp_defect_zero {A : Type*} [Ring A] (p T : A) (hp : p * p = p)
    (hcorner : p * T * (1 - p) = 0) :
    p * (T * T) * p - (p * T * p) * (p * T * p) = 0 := by
  rw [compression_square_defect p T hp, hcorner, zero_mul]

/-- Explicit `2 × 2` counterexample showing vanishing two-step Peirce compression defect
does NOT imply dynamical observability (`p T (1 - p) ≠ 0`). -/
theorem two_by_two_counterexample :
    let p : Matrix (Fin 2) (Fin 2) ℝ := !![1, 0; 0, 0]
    let T : Matrix (Fin 2) (Fin 2) ℝ := !![0, 1; 0, 0]
    p * p = p ∧ p * T * (1 - p) ≠ 0 ∧
      p * (T * T) * p - (p * T * p) * (p * T * p) = 0 := by
  intro p T
  refine ⟨?_, ?_, ?_⟩
  · ext i j; fin_cases i <;> fin_cases j <;> simp [p]
  · intro h0
    have h01 := congrFun (congrFun h0 0) 1
    norm_num [p, T, Matrix.mul_apply] at h01
  · ext i j; fin_cases i <;> fin_cases j <;> simp [p, T]

end MonitorDynamics

section MonitorTraffic

/-- Irreducible Bayes error of a normalized binary probability traffic table `J : Matrix Bool O ℝ`. -/
def binaryMinRisk {O : Type*} [Fintype O] (J : Matrix Bool O ℝ) : ℝ :=
  ∑ o : O, min (J false o) (J true o)

theorem binaryMinRisk_eq_zero_iff {O : Type*} [Fintype O]
    {J : Matrix Bool O ℝ} (hJ : IsProbTraffic J) :
    binaryMinRisk J = 0 ↔ ∀ o : O, J false o = 0 ∨ J true o = 0 := by
  unfold binaryMinRisk
  have hnn : ∀ o ∈ (Finset.univ : Finset O), 0 ≤ min (J false o) (J true o) := fun o _ =>
    le_min (hJ.1 false o) (hJ.1 true o)
  rw [Finset.sum_eq_zero_iff_of_nonneg hnn]
  simp only [Finset.mem_univ, true_implies, min_eq_iff]
  constructor
  · intro h o
    rcases h o with ⟨hf, _⟩ | ⟨ht, _⟩
    · exact Or.inl hf
    · exact Or.inr ht
  · intro h o
    rcases h o with hf | ht
    · exact Or.inl ⟨hf, hf ▸ hJ.1 true o⟩
    · exact Or.inr ⟨ht, ht ▸ hJ.1 false o⟩

/-- Every zero-error (pure-column) binary probability table normalizes to an exact
partial isometry `P * Pᵀ * P = P`. -/
theorem binary_pure_isPartialIsometry {O : Type*} [Fintype O] [DecidableEq O]
    {J : Matrix Bool O ℝ} (hJ : IsProbTraffic J)
    (hpure : ∀ o : O, J false o = 0 ∨ J true o = 0) :
    IsPartialIsometry (normMatrix J) := by
  set P := normMatrix J
  have hP_pure : ∀ o : O, P false o = 0 ∨ P true o = 0 := by
    intro o
    rcases hpure o with hf | ht
    · left; simp [P, normMatrix, hf]
    · right; simp [P, normMatrix, ht]
  have hoff_ft : leftGram P false true = 0 := by
    simp only [leftGram, Matrix.mul_apply, Matrix.transpose_apply]
    refine Finset.sum_eq_zero fun o _ => ?_
    rcases hP_pure o with h0 | h0 <;> simp [h0]
  have hoff_tf : leftGram P true false = 0 := by
    simp only [leftGram, Matrix.mul_apply, Matrix.transpose_apply]
    refine Finset.sum_eq_zero fun o _ => ?_
    rcases hP_pure o with h0 | h0 <;> simp [h0]
  have hdiag : ∀ b : Bool, rowMargin J b ≠ 0 → leftGram P b b = 1 := by
    intro b hb
    have hfix := congrFun (leftGram_normMatrix_mulVec_sqrtRow hJ) b
    simp only [Matrix.mulVec, dotProduct, Fintype.sum_bool] at hfix
    have hterm : leftGram P b b * sqrtRowMargin J b = sqrtRowMargin J b := by
      cases b
      · rw [hoff_ft, zero_mul, zero_add] at hfix; exact hfix
      · rw [hoff_tf, zero_mul, add_zero] at hfix; exact hfix
    have hsq_pos : 0 < sqrtRowMargin J b :=
      Real.sqrt_pos.mpr (lt_of_le_of_ne (rowMargin_nonneg hJ b) (Ne.symm hb))
    exact mul_right_cancel₀ hsq_pos.ne' (by simpa using hterm)
  show leftGram P * P = P
  ext b o
  simp only [Matrix.mul_apply, Fintype.sum_bool]
  cases b
  · rw [hoff_ft, zero_mul, zero_add]
    by_cases hb : rowMargin J false = 0
    · have hPb : P false o = 0 := by simp [P, normMatrix, hb]
      simp [hPb]
    · rw [hdiag false hb, one_mul]
  · rw [hoff_tf, zero_mul, add_zero]
    by_cases hb : rowMargin J true = 0
    · have hPb : P true o = 0 := by simp [P, normMatrix, hb]
      simp [hPb]
    · rw [hdiag true hb, one_mul]

/-- Binary Modular Rigidity Theorem:
for any binary probability traffic table `J : Matrix Bool O ℝ`, the supported modular
logarithm vanishes iff `J` is statistically independent (`J = m nᵀ`) OR exact binary
classification is achievable (`binaryMinRisk J = 0`). -/
theorem binary_log_zero_iff_independent_or_zero_risk {O : Type*} [Fintype O] [DecidableEq O]
    {J : Matrix Bool O ℝ} (hJ : IsProbTraffic J) :
    logModularMap (normMatrix J) = 0 ↔
      J = Matrix.vecMulVec (rowMargin J) (colMargin J) ∨ binaryMinRisk J = 0 := by
  by_cases hmix : ∃ o : O, 0 < J false o ∧ 0 < J true o
  · have hconn : RowGraphConnected J := by
      intro i k _ _
      cases i <;> cases k
      · exact Relation.ReflTransGen.refl
      · exact Relation.ReflTransGen.single hmix
      · rcases hmix with ⟨o, hf, ht⟩
        exact Relation.ReflTransGen.single ⟨o, ht, hf⟩
      · exact Relation.ReflTransGen.refl
    have hlog := connected_log_zero_iff_independent hJ hconn
    have hnrisk : binaryMinRisk J ≠ 0 := by
      intro h0
      have hpure := (binaryMinRisk_eq_zero_iff hJ).mp h0
      rcases hmix with ⟨o, hf, ht⟩
      rcases hpure o with h | h <;> linarith
    rw [hlog]
    exact ⟨fun h => Or.inl h, fun h => h.resolve_right hnrisk⟩
  · have hpure : ∀ o : O, J false o = 0 ∨ J true o = 0 := by
      intro o
      by_contra hboth
      push Not at hboth
      have hf : 0 < J false o := lt_of_le_of_ne (hJ.1 false o) (Ne.symm hboth.1)
      have ht : 0 < J true o := lt_of_le_of_ne (hJ.1 true o) (Ne.symm hboth.2)
      exact hmix ⟨o, hf, ht⟩
    have hiso : IsPartialIsometry (normMatrix J) := binary_pure_isPartialIsometry hJ hpure
    have hrig := traffic_log_zero_iff hJ
    have hlog : logModularMap (normMatrix J) = 0 := (hrig.1.trans hrig.2.1).mpr hiso
    have hrisk : binaryMinRisk J = 0 := (binaryMinRisk_eq_zero_iff hJ).mpr hpure
    exact iff_of_true hlog (Or.inr hrisk)

/-- Equivalent contrapositive form: nontrivial modular flow occurs iff dependence is strictly
positive and irreducible classification error remains strictly positive. -/
theorem binary_log_ne_zero_iff {O : Type*} [Fintype O] [DecidableEq O]
    {J : Matrix Bool O ℝ} (hJ : IsProbTraffic J) :
    logModularMap (normMatrix J) ≠ 0 ↔
      0 < pearsonDependence J ∧ 0 < binaryMinRisk J := by
  have hlog := binary_log_zero_iff_independent_or_zero_risk hJ
  have hD_nn : 0 ≤ pearsonDependence J := (pearson_bounds hJ).1
  have hR_nn : 0 ≤ binaryMinRisk J :=
    Finset.sum_nonneg fun o _ => le_min (hJ.1 false o) (hJ.1 true o)
  rw [ne_eq, hlog, not_or, ← pearsonDependence_eq_zero_iff_independent hJ]
  constructor
  · rintro ⟨hD, hR⟩
    exact ⟨lt_of_le_of_ne hD_nn (Ne.symm hD), lt_of_le_of_ne hR_nn (Ne.symm hR)⟩
  · rintro ⟨hD, hR⟩
    exact ⟨hD.ne', hR.ne'⟩

end MonitorTraffic

private def mat2E01 : Matrix (Fin 2) (Fin 2) ℝ := !![0, 1; 0, 0]
private def mat2E10 : Matrix (Fin 2) (Fin 2) ℝ := !![0, 0; 1, 0]

theorem matrix2_real_noncomm_witness : mat2E01 * mat2E10 ≠ mat2E10 * mat2E01 := by
  intro h
  have h00 := congrFun (congrFun h 0) 0
  simp [mat2E01, mat2E10, Matrix.mul_apply, Fin.sum_univ_two] at h00

end InfoGeometry.LLM.MonitorObservability
