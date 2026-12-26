/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Data.ZMod.Basic
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.Hermitian
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import Mathlib.Topology.Order.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

set_option autoImplicit false

noncomputable section

namespace InfoGeometry.Topology.PlabicTwistedSpinConsequences

open Matrix MeasureTheory
open scoped ComplexOrder

section PoincareStructuralDuality

structure PoincareDualitySystem (Presentation Invariant : Type*) where
  sem : Presentation → Invariant
  rel : Setoid Presentation
  sound : ∀ p₁ p₂ : Presentation, @Setoid.r _ rel p₁ p₂ ↔ sem p₁ = sem p₂

def poincareMathName {P I : Type*} (S : PoincareDualitySystem P I) :
    Quotient S.rel → I :=
  Quotient.lift S.sem (fun a b h => (S.sound a b).mp h)

theorem poincare_duality_injective_and_multiChart {P I : Type*}
    (S : PoincareDualitySystem P I) :
    Function.Injective (poincareMathName S) ∧
      (∀ p₁ p₂ : P, poincareMathName S (Quotient.mk S.rel p₁) =
        poincareMathName S (Quotient.mk S.rel p₂) ↔ @Setoid.r _ S.rel p₁ p₂) := by
  refine ⟨?_, fun p₁ p₂ => (S.sound p₁ p₂).symm⟩
  intro q₁ q₂ h
  refine Quotient.inductionOn₂ q₁ q₂ (fun p₁ p₂ hsem => ?_) h
  exact Quotient.sound ((S.sound p₁ p₂).mpr hsem)

end PoincareStructuralDuality

section Consequence1_MultipartiteHiddenGeometryAndImpossibility

abbrev Tensor3 (d : ℕ) := Fin d → Fin d → Fin d → ℂ

def flattenX {d : ℕ} (T : Tensor3 d) : Matrix (Fin d) (Fin d × Fin d) ℂ :=
  fun i jk => T i jk.1 jk.2

def flattenY {d : ℕ} (T : Tensor3 d) : Matrix (Fin d) (Fin d × Fin d) ℂ :=
  fun j ik => T ik.1 j ik.2

def flattenZ {d : ℕ} (T : Tensor3 d) : Matrix (Fin d) (Fin d × Fin d) ℂ :=
  fun k ij => T ij.1 ij.2 k

def sharedSpiderY (d : ℕ) : Tensor3 d :=
  fun i j k => if i = j ∧ j = k then 1 else 0

def pairwiseThreeWireU (d : ℕ) (hd : 2 ≤ d) : Tensor3 d :=
  let z0 : Fin d := ⟨0, by omega⟩
  fun i j k =>
    (if i = z0 ∧ j = k ∧ j ≠ z0 then 1 else 0) +
      (if j = z0 ∧ i = k ∧ i ≠ z0 then 1 else 0) +
      (if k = z0 ∧ i = j ∧ i ≠ z0 then 1 else 0)

private theorem rank_eq_card_of_right_inv {d : ℕ}
    (M : Matrix (Fin d) (Fin d × Fin d) ℂ)
    (R : Matrix (Fin d × Fin d) (Fin d) ℂ)
    (hMR : M * R = 1) : M.rank = d := by
  have hle : M.rank ≤ d := by
    calc M.rank = ((1 : Matrix (Fin d) (Fin d) ℂ) * M).rank := by rw [Matrix.one_mul]
      _ ≤ (1 : Matrix (Fin d) (Fin d) ℂ).rank := Matrix.rank_mul_le_left _ _
      _ = d := by rw [Matrix.rank_one, Fintype.card_fin]
  have hge : d ≤ M.rank := by
    calc d = (1 : Matrix (Fin d) (Fin d) ℂ).rank := by
          rw [Matrix.rank_one, Fintype.card_fin]
      _ = (M * R).rank := by rw [hMR]
      _ ≤ M.rank := Matrix.rank_mul_le_left _ _
  exact le_antisymm hle hge

theorem bipartite_cut_rank_blindness {d : ℕ} (hd : 2 ≤ d) :
    let Y := sharedSpiderY d
    let U := pairwiseThreeWireU d hd
    (flattenX Y).rank = (flattenX U).rank ∧
      (flattenY Y).rank = (flattenY U).rank ∧
      (flattenZ Y).rank = (flattenZ U).rank ∧
      (flattenX Y).rank = d := by
  intro Y U
  let RY : Matrix (Fin d × Fin d) (Fin d) ℂ := fun jk l => if jk = (l, l) then 1 else 0
  have hYX : flattenX Y * RY = 1 := by
    ext i l
    rw [Matrix.mul_apply, Finset.sum_eq_single (l, l)]
    · by_cases hil : i = l
      · subst hil; simp [flattenX, Y, sharedSpiderY, RY]
      · simp [flattenX, Y, sharedSpiderY, RY, hil]
    · intro jk _ hjk; simp [RY, hjk]
    · intro hl; exact absurd (Finset.mem_univ (l, l)) hl
  have hYY : flattenY Y = flattenX Y := by
    ext i ⟨j, k⟩; simp only [flattenY, flattenX, Y, sharedSpiderY]
    congr 1; exact propext ⟨fun ⟨h1, h2⟩ => ⟨h1.symm, h1 ▸ h2⟩, fun ⟨h1, h2⟩ => ⟨h1.symm, h1.symm ▸ h2⟩⟩
  have hYZ : flattenZ Y = flattenX Y := by
    ext i ⟨j, k⟩; simp only [flattenZ, flattenX, Y, sharedSpiderY]
    congr 1; exact propext ⟨fun ⟨h1, h2⟩ => ⟨(h1.trans h2).symm, h1⟩, fun ⟨h1, h2⟩ => ⟨h2, (h1.trans h2).symm⟩⟩
  let z0 : Fin d := ⟨0, by omega⟩
  let z1 : Fin d := ⟨1, by omega⟩
  have hz10 : z1 ≠ z0 := fun h => by have hv := congrArg Fin.val h; simp [z0, z1] at hv
  let colU : Fin d → Fin d × Fin d := fun l => if l = z0 then (z1, z1) else (z0, l)
  let RU : Matrix (Fin d × Fin d) (Fin d) ℂ := fun jk l => if jk = colU l then 1 else 0
  have hUX : flattenX U * RU = 1 := by
    ext i l
    rw [Matrix.mul_apply, Finset.sum_eq_single (colU l)]
    · simp only [RU, ↓reduceIte, mul_one, flattenX, U]
      by_cases hl : l = z0
      · subst hl
        simp only [colU, ↓reduceIte, pairwiseThreeWireU]
        by_cases hi : i = z0
        · subst hi; rw [Matrix.one_apply_eq]; simp [z0, z1]
        · rw [Matrix.one_apply_ne hi]; simp [z0, z1, hi]
      · simp only [colU, hl, ↓reduceIte, pairwiseThreeWireU]
        by_cases hi : i = l
        · subst hi; rw [Matrix.one_apply_eq]; simp [z0, hl]
        · rw [Matrix.one_apply_ne hi]; simp [z0, hi, hl, Ne.symm hl]
    · intro jk _ hjk; simp [RU, hjk]
    · intro hl; exact absurd (Finset.mem_univ (colU l)) hl
  have hswap : ∀ (a b c : Fin d),
      (if a = ⟨0, by omega⟩ ∧ b = c ∧ b ≠ ⟨0, by omega⟩ then (1 : ℂ) else 0) =
        (if a = ⟨0, by omega⟩ ∧ c = b ∧ c ≠ ⟨0, by omega⟩ then 1 else 0) := by
    intro a b c
    by_cases h : b = c
    · subst h; rfl
    · simp [h, Ne.symm h]
  have hUY : flattenY U = flattenX U := by
    ext j ⟨i, k⟩
    change U i j k = U j i k
    dsimp [U, pairwiseThreeWireU]
    rw [hswap i j k, hswap j i k, hswap k i j]
    ring
  have hUZ : flattenZ U = flattenX U := by
    ext k ⟨i, j⟩
    change U i j k = U k i j
    dsimp [U, pairwiseThreeWireU]
    rw [hswap i j k, hswap j i k]
    ring
  have rY := rank_eq_card_of_right_inv (flattenX Y) RY hYX
  have rU := rank_eq_card_of_right_inv (flattenX U) RU hUX
  rw [hYY, hYZ, hUY, hUZ, rY, rU]
  exact ⟨rfl, rfl, rfl, rfl⟩

def sharedSpiderCost (d : ℕ) : ℝ :=
  (3 / 2 : ℝ) * Real.logb 2 (d : ℝ)

def pairwiseNetworkCost (d : ℕ) : ℝ :=
  Real.logb 2 ((d : ℝ) - 1) + (3 / 2 : ℝ) * Real.logb 2 3

theorem polynomial_threshold_d27 {d : ℕ} (hd : 27 ≤ d) :
    27 * ((d : ℝ) - 1) ^ 2 < (d : ℝ) ^ 3 := by
  have hdR : (27 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  have hid : (d : ℝ) ^ 3 - 27 * ((d : ℝ) - 1) ^ 2 =
      ((d : ℝ) - 27) * (d : ℝ) ^ 2 + 54 * (d : ℝ) - 27 := by ring
  nlinarith

theorem pairwise_cost_strictly_below_shared {d : ℕ} (hd : 27 ≤ d) :
    pairwiseNetworkCost d < sharedSpiderCost d := by
  unfold pairwiseNetworkCost sharedSpiderCost
  have hd1 : (0 : ℝ) < (d : ℝ) - 1 := by
    have : (27 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
    linarith
  have hd0 : (0 : ℝ) < (d : ℝ) := by linarith
  have hpoly := polynomial_threshold_d27 hd
  have hlhs_pos : 0 < 27 * ((d : ℝ) - 1) ^ 2 := by positivity
  have hlog_lt : Real.log (27 * ((d : ℝ) - 1) ^ 2) < Real.log ((d : ℝ) ^ 3) :=
    Real.log_lt_log hlhs_pos hpoly
  have h27 : (27 : ℝ) = (3 : ℝ) ^ 3 := by norm_num
  have hlog1 : Real.log (27 * ((d : ℝ) - 1) ^ 2) =
      3 * Real.log 3 + 2 * Real.log ((d : ℝ) - 1) := by
    rw [h27, Real.log_mul (by norm_num) (pow_ne_zero 2 hd1.ne'), Real.log_pow, Real.log_pow]
    push_cast; ring
  have hlog2 : Real.log ((d : ℝ) ^ 3) = 3 * Real.log (d : ℝ) := by
    rw [Real.log_pow]; push_cast; rfl
  rw [hlog1, hlog2] at hlog_lt
  have hln2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hdiv := (div_lt_div_iff_of_pos_right hln2).mpr hlog_lt
  unfold Real.logb
  have hA : (3 * Real.log 3 + 2 * Real.log ((d : ℝ) - 1)) / Real.log 2 =
      2 * (Real.log ((d : ℝ) - 1) / Real.log 2 + (3 / 2 : ℝ) * (Real.log 3 / Real.log 2)) := by
    field_simp [hln2.ne']; ring
  have hB : (3 * Real.log (d : ℝ)) / Real.log 2 =
      2 * ((3 / 2 : ℝ) * (Real.log (d : ℝ) / Real.log 2)) := by
    field_simp [hln2.ne']
  linarith

theorem asymptotic_pairwise_simulation_impossible {d : ℕ} (hd : 27 ≤ d)
    (Pn αn βn : ℕ → ℝ) (diamS logDY1 ΔS : ℝ)
    (hα : Filter.Tendsto αn Filter.atTop (nhds 0))
    (hβ : Filter.Tendsto βn Filter.atTop (nhds 0))
    (hineq : ∀ᶠ n : ℕ in Filter.atTop,
      (1 - αn n - βn n) * ((n : ℝ) * sharedSpiderCost d - Pn n) ≤
        (αn n + βn n) * diamS * ((n : ℝ) * logDY1) + ΔS * Real.logb 2 3) :
    ∀ᶠ n : ℕ in Filter.atTop, pairwiseNetworkCost d < Pn n / (n : ℝ) := by
  let LB : ℕ → ℝ := fun n =>
    sharedSpiderCost d -
      ((αn n + βn n) / (1 - αn n - βn n)) * (diamS * logDY1) -
      ((ΔS * Real.logb 2 3) / (1 - αn n - βn n)) * ((n : ℝ))⁻¹
  have hsum0 : Filter.Tendsto (fun n => αn n + βn n) Filter.atTop (nhds 0) := by
    simpa using hα.add hβ
  have hden1 : Filter.Tendsto (fun n => 1 - αn n - βn n) Filter.atTop (nhds 1) := by
    simpa using (tendsto_const_nhds.sub hα).sub hβ
  have hterm1 : Filter.Tendsto
      (fun n => ((αn n + βn n) / (1 - αn n - βn n)) * (diamS * logDY1))
      Filter.atTop (nhds 0) := by
    have hq := hsum0.div hden1 one_ne_zero
    simpa using hq.mul_const (diamS * logDY1)
  have hinv_n : Filter.Tendsto (fun n : ℕ => ((n : ℝ))⁻¹) Filter.atTop (nhds 0) :=
    tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
  have hterm2 : Filter.Tendsto
      (fun n : ℕ => ((ΔS * Real.logb 2 3) / (1 - αn n - βn n)) * ((n : ℝ))⁻¹)
      Filter.atTop (nhds 0) := by
    have hq := (tendsto_const_nhds (x := ΔS * Real.logb 2 3)).div hden1 one_ne_zero
    simpa using hq.mul hinv_n
  have hLB : Filter.Tendsto LB Filter.atTop (nhds (sharedSpiderCost d)) := by
    dsimp [LB]
    simpa using (tendsto_const_nhds.sub hterm1).sub hterm2
  have hgap : pairwiseNetworkCost d < sharedSpiderCost d :=
    pairwise_cost_strictly_below_shared hd
  have hev_LB : ∀ᶠ n : ℕ in Filter.atTop, pairwiseNetworkCost d < LB n :=
    hLB.eventually (Ioi_mem_nhds hgap)
  have hev_lt1 : ∀ᶠ n : ℕ in Filter.atTop, αn n + βn n < 1 :=
    hsum0.eventually (Iio_mem_nhds zero_lt_one)
  have hev_pos : ∀ᶠ n : ℕ in Filter.atTop, 0 < n :=
    Filter.eventually_gt_atTop 0
  filter_upwards [hineq, hev_LB, hev_lt1, hev_pos] with n hn hlb hlt1 hnpos
  have hθ : 0 < 1 - αn n - βn n := by linarith
  have hnR : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hnpos
  have hden_pos : 0 < (1 - αn n - βn n) * (n : ℝ) := mul_pos hθ hnR
  have hdiv := (div_le_div_iff_of_pos_right hden_pos).mpr hn
  have hL : (1 - αn n - βn n) * ((n : ℝ) * sharedSpiderCost d - Pn n) /
      ((1 - αn n - βn n) * (n : ℝ)) = sharedSpiderCost d - Pn n / (n : ℝ) := by
    field_simp [hθ.ne', hnR.ne']
  have hR : ((αn n + βn n) * diamS * ((n : ℝ) * logDY1) + ΔS * Real.logb 2 3) /
      ((1 - αn n - βn n) * (n : ℝ)) =
      ((αn n + βn n) / (1 - αn n - βn n)) * (diamS * logDY1) +
        ((ΔS * Real.logb 2 3) / (1 - αn n - βn n)) * ((n : ℝ))⁻¹ := by
    field_simp [hθ.ne', hnR.ne']
  rw [hL, hR] at hdiv
  dsimp [LB] at hlb
  linarith

def euclidDist2 (p q : Fin 2 → ℝ) : ℝ :=
  Real.sqrt ((p 0 - q 0) ^ 2 + (p 1 - q 1) ^ 2)

def projRay (p : Fin 2 → ℝ) (θ : ℝ) : ℝ :=
  p 0 * Real.cos θ + p 1 * Real.sin θ

def triangleProjWidth (p₁ p₂ p₃ : Fin 2 → ℝ) (θ : ℝ) : ℝ :=
  max (projRay p₁ θ) (max (projRay p₂ θ) (projRay p₃ θ)) -
    min (projRay p₁ θ) (min (projRay p₂ θ) (projRay p₃ θ))

private theorem range3_half_abs (a b c : ℝ) :
    max a (max b c) - min a (min b c) = (|a - b| + |b - c| + |c - a|) / 2 := by
  rcases le_total a b with hab | hba <;>
    rcases le_total b c with hbc | hcb <;>
    rcases le_total a c with hac | hca
  · rw [max_eq_right hbc, max_eq_right hac, min_eq_left hbc, min_eq_left hab,
      abs_of_nonpos (sub_nonpos.mpr hab), abs_of_nonpos (sub_nonpos.mpr hbc),
      abs_of_nonneg (sub_nonneg.mpr hac)]; ring
  · have h1 : a = c := le_antisymm (le_trans hab hbc) hca
    have h2 : a = b := le_antisymm hab (h1 ▸ hbc)
    subst h1; subst h2; simp
  · rw [max_eq_left hcb, max_eq_right hab, min_eq_right hcb, min_eq_left hac,
      abs_of_nonpos (sub_nonpos.mpr hab), abs_of_nonneg (sub_nonneg.mpr hcb),
      abs_of_nonneg (sub_nonneg.mpr hac)]; ring
  · rw [max_eq_left hcb, max_eq_right hab, min_eq_right hcb, min_eq_right hca,
      abs_of_nonpos (sub_nonpos.mpr hab), abs_of_nonneg (sub_nonneg.mpr hcb),
      abs_of_nonpos (sub_nonpos.mpr hca)]; ring
  · rw [max_eq_right hbc, max_eq_right hac, min_eq_left hbc, min_eq_right hba,
      abs_of_nonneg (sub_nonneg.mpr hba), abs_of_nonpos (sub_nonpos.mpr hbc),
      abs_of_nonneg (sub_nonneg.mpr hac)]; ring
  · rw [max_eq_right hbc, max_eq_left hca, min_eq_left hbc, min_eq_right hba,
      abs_of_nonneg (sub_nonneg.mpr hba), abs_of_nonpos (sub_nonpos.mpr hbc),
      abs_of_nonpos (sub_nonpos.mpr hca)]; ring
  · have h1 : a = c := le_antisymm hac (le_trans hcb hba)
    have h2 : b = c := le_antisymm (h1 ▸ hba) hcb
    subst h1; subst h2; simp
  · rw [max_eq_left hcb, max_eq_left hba, min_eq_right hcb, min_eq_right hca,
      abs_of_nonneg (sub_nonneg.mpr hba), abs_of_nonneg (sub_nonneg.mpr hcb),
      abs_of_nonpos (sub_nonpos.mpr hca)]; ring

private theorem integral_abs_cos_pi :
    (∫ θ in (0 : ℝ)..Real.pi, |Real.cos θ|) = 2 := by
  have hpi2 : 0 ≤ Real.pi / 2 := by linarith [Real.pi_pos]
  have hpi_le : Real.pi / 2 ≤ Real.pi := by linarith [Real.pi_pos]
  have hint1 : IntervalIntegrable (fun θ => |Real.cos θ|) volume 0 (Real.pi / 2) :=
    (Real.continuous_cos.abs).intervalIntegrable _ _
  have hint2 : IntervalIntegrable (fun θ => |Real.cos θ|) volume (Real.pi / 2) Real.pi :=
    (Real.continuous_cos.abs).intervalIntegrable _ _
  rw [← intervalIntegral.integral_add_adjacent_intervals hint1 hint2]
  have hi1 : (∫ θ in (0 : ℝ)..(Real.pi / 2), |Real.cos θ|) = 1 := by
    have hcongr : Set.EqOn (fun θ => |Real.cos θ|) Real.cos (Set.uIcc 0 (Real.pi / 2)) := by
      rw [Set.uIcc_of_le hpi2]
      intro θ hθ
      exact abs_of_nonneg (Real.cos_nonneg_of_mem_Icc ⟨by linarith [hθ.1], hθ.2⟩)
    rw [intervalIntegral.integral_congr hcongr,
      intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => Real.hasDerivAt_sin x)
        (Real.continuous_cos.intervalIntegrable _ _),
      Real.sin_pi_div_two, Real.sin_zero, sub_zero]
  have hi2 : (∫ θ in (Real.pi / 2)..Real.pi, |Real.cos θ|) = 1 := by
    have hcongr : Set.EqOn (fun θ => |Real.cos θ|) (fun θ => -Real.cos θ)
        (Set.uIcc (Real.pi / 2) Real.pi) := by
      rw [Set.uIcc_of_le hpi_le]
      intro θ hθ
      have hcos_eq : Real.cos θ = -Real.sin (θ - Real.pi / 2) := by
        have hshift : θ = (θ - Real.pi / 2) + Real.pi / 2 := by ring
        conv_lhs => rw [hshift]
        rw [Real.cos_add, Real.cos_pi_div_two, Real.sin_pi_div_two]; ring
      have hsin_nn : 0 ≤ Real.sin (θ - Real.pi / 2) :=
        Real.sin_nonneg_of_nonneg_of_le_pi (by linarith [hθ.1]) (by linarith [hθ.2, Real.pi_pos])
      exact abs_of_nonpos (by linarith)
    rw [intervalIntegral.integral_congr hcongr,
      intervalIntegral.integral_eq_sub_of_hasDerivAt
        (fun x _ => (Real.hasDerivAt_sin x).neg)
        ((Real.continuous_cos.neg).intervalIntegrable _ _)]
    dsimp
    rw [Real.sin_pi, Real.sin_pi_div_two]
    ring
  rw [hi1, hi2]; norm_num

private theorem integral_abs_proj_diff (p q : Fin 2 → ℝ) :
    (∫ θ in (0 : ℝ)..Real.pi, |projRay p θ - projRay q θ|) = 2 * euclidDist2 p q := by
  let v0 : ℝ := p 0 - q 0
  let v1 : ℝ := p 1 - q 1
  have hdiff : ∀ θ : ℝ, projRay p θ - projRay q θ = v0 * Real.cos θ + v1 * Real.sin θ := by
    intro θ; unfold projRay; dsimp [v0, v1]; ring
  simp_rw [hdiff]
  by_cases hv : v0 ^ 2 + v1 ^ 2 = 0
  · have hv0 : v0 = 0 := by nlinarith [sq_nonneg v0, sq_nonneg v1]
    have hv1 : v1 = 0 := by nlinarith [sq_nonneg v0, sq_nonneg v1]
    unfold euclidDist2
    change (∫ θ in (0 : ℝ)..Real.pi, |v0 * Real.cos θ + v1 * Real.sin θ|) =
      2 * Real.sqrt (v0 ^ 2 + v1 ^ 2)
    rw [hv, hv0, hv1]; simp
  · let z : ℂ := (v0 : ℂ) + Complex.I * (v1 : ℂ)
    have hns : Complex.normSq z = v0 ^ 2 + v1 ^ 2 := by simp [z, Complex.normSq_apply]; ring
    have hz_ne : z ≠ 0 := fun h0 => hv (by rw [← hns, h0, Complex.normSq_zero])
    have hnorm_z : ‖z‖ = euclidDist2 p q := by
      unfold euclidDist2; change ‖z‖ = Real.sqrt (v0 ^ 2 + v1 ^ 2)
      rw [← hns, Complex.normSq_eq_norm_sq, Real.sqrt_sq (norm_nonneg z)]
    have hnorm_ne : ‖z‖ ≠ 0 := norm_ne_zero_iff.mpr hz_ne
    have hv0_eq : v0 = ‖z‖ * Real.cos z.arg := by
      have hc := Complex.cos_arg hz_ne
      have hre : z.re = v0 := by simp [z]
      rw [hre, eq_div_iff hnorm_ne] at hc; linarith
    have hv1_eq : v1 = ‖z‖ * Real.sin z.arg := by
      have hs := Complex.sin_arg z
      have him : z.im = v1 := by simp [z]
      rw [him, eq_div_iff hnorm_ne] at hs; linarith
    have htrig : ∀ θ : ℝ, |v0 * Real.cos θ + v1 * Real.sin θ| =
        ‖z‖ * |Real.cos (θ - z.arg)| := fun θ => by
      have h1 : v0 * Real.cos θ + v1 * Real.sin θ = ‖z‖ * Real.cos (θ - z.arg) := by
        rw [hv0_eq, hv1_eq, Real.cos_sub]; ring
      rw [h1, abs_mul, abs_of_nonneg (norm_nonneg z)]
    simp_rw [htrig]
    rw [intervalIntegral.integral_const_mul,
      intervalIntegral.integral_comp_sub_right (fun u => |Real.cos u|) z.arg]
    have hper : Function.Periodic (fun u => |Real.cos u|) Real.pi := by
      intro u; simp [Real.cos_add_pi]
    have hper_int : (∫ u in (0 - z.arg)..(Real.pi - z.arg), |Real.cos u|) =
        ∫ u in (0 : ℝ)..Real.pi, |Real.cos u| := by
      rw [zero_sub, show Real.pi - z.arg = -z.arg + Real.pi by ring]
      simpa using hper.intervalIntegral_add_eq (-z.arg) 0
    rw [hper_int, integral_abs_cos_pi, hnorm_z, mul_comm]

theorem crofton_half_perimeter_formula (p₁ p₂ p₃ : Fin 2 → ℝ) :
    (1 / 2 : ℝ) * (∫ θ in (0 : ℝ)..Real.pi, triangleProjWidth p₁ p₂ p₃ θ) =
      (euclidDist2 p₁ p₂ + euclidDist2 p₂ p₃ + euclidDist2 p₃ p₁) / 2 := by
  have hwidth : ∀ θ : ℝ, triangleProjWidth p₁ p₂ p₃ θ =
      (1 / 2 : ℝ) * |projRay p₁ θ - projRay p₂ θ| +
        (1 / 2 : ℝ) * |projRay p₂ θ - projRay p₃ θ| +
        (1 / 2 : ℝ) * |projRay p₃ θ - projRay p₁ θ| := fun θ => by
    unfold triangleProjWidth; rw [range3_half_abs]; ring
  simp_rw [hwidth]
  have hc12 : Continuous (fun θ => (1 / 2 : ℝ) * |projRay p₁ θ - projRay p₂ θ|) := by
    unfold projRay; fun_prop
  have hc23 : Continuous (fun θ => (1 / 2 : ℝ) * |projRay p₂ θ - projRay p₃ θ|) := by
    unfold projRay; fun_prop
  have hc31 : Continuous (fun θ => (1 / 2 : ℝ) * |projRay p₃ θ - projRay p₁ θ|) := by
    unfold projRay; fun_prop
  have hadd1 := intervalIntegral.integral_add (μ := volume)
    ((hc12.add hc23).intervalIntegrable 0 Real.pi) (hc31.intervalIntegrable 0 Real.pi)
  have hadd2 := intervalIntegral.integral_add (μ := volume)
    (hc12.intervalIntegrable 0 Real.pi) (hc23.intervalIntegrable 0 Real.pi)
  dsimp at hadd1 hadd2
  rw [hadd1, hadd2,
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul, integral_abs_proj_diff,
    integral_abs_proj_diff, integral_abs_proj_diff]
  ring

theorem strict_geometric_perimeter_excess {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1)
    {q₁ q₂ q₃ : Fin 2 → ℝ}
    (hq12 : euclidDist2 q₁ q₂ = 1) (hq23 : euclidDist2 q₂ q₃ = 1)
    (hq31 : euclidDist2 q₃ q₁ = 1) :
    let p₁ : Fin 2 → ℝ := ![0, 0]
    let p₂ : Fin 2 → ℝ := ![1, 0]
    let p₃ : Fin 2 → ℝ := ![t, 0]
    (1 / 2 : ℝ) * (∫ θ in (0 : ℝ)..Real.pi, triangleProjWidth p₁ p₂ p₃ θ) = 1 ∧
      (1 / 2 : ℝ) * (∫ θ in (0 : ℝ)..Real.pi, triangleProjWidth q₁ q₂ q₃ θ) = 3 / 2 ∧
      (1 / 2 : ℝ) * (∫ θ in (0 : ℝ)..Real.pi, triangleProjWidth p₁ p₂ p₃ θ) <
        (1 / 2 : ℝ) * (∫ θ in (0 : ℝ)..Real.pi, triangleProjWidth q₁ q₂ q₃ θ) := by
  intro p₁ p₂ p₃
  have hd12 : euclidDist2 p₁ p₂ = 1 := by
    unfold euclidDist2; simp [p₁, p₂]
  have hd23 : euclidDist2 p₂ p₃ = 1 - t := by
    unfold euclidDist2; simp only [p₂, p₃, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.head_cons, sub_self, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
      add_zero, Real.sqrt_sq_eq_abs]
    exact abs_of_nonneg (by linarith)
  have hd31 : euclidDist2 p₃ p₁ = t := by
    unfold euclidDist2; simp only [p₃, p₁, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.head_cons, sub_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
      add_zero, Real.sqrt_sq_eq_abs]
    exact abs_of_nonneg ht0
  have hcol : (1 / 2 : ℝ) * (∫ θ in (0 : ℝ)..Real.pi, triangleProjWidth p₁ p₂ p₃ θ) = 1 := by
    rw [crofton_half_perimeter_formula, hd12, hd23, hd31]; ring
  have htri : (1 / 2 : ℝ) * (∫ θ in (0 : ℝ)..Real.pi, triangleProjWidth q₁ q₂ q₃ θ) = 3 / 2 := by
    rw [crofton_half_perimeter_formula, hq12, hq23, hq31]; norm_num
  exact ⟨hcol, htri, by linarith⟩

end Consequence1_MultipartiteHiddenGeometryAndImpossibility

section Consequence2_HolographicBoundaryCascadeAndAreaGapFiniteness

def twistedCheckRecover (d : ℕ) (ε : ℤ) (u v : ZMod d) : ZMod d :=
  -(ε : ZMod d) * (u + v)

private theorem twisted_step_iff (d : ℕ) {ε : ℤ} (hε : ε ^ 2 = 1) (u v z : ZMod d) :
    u + v + (ε : ZMod d) * z = 0 ↔ z = twistedCheckRecover d ε u v := by
  have hεZ : (ε : ZMod d) * (ε : ZMod d) = 1 := by
    have : ((ε ^ 2 : ℤ) : ZMod d) = (1 : ZMod d) := by rw [hε]; norm_cast
    simpa [sq] using this
  constructor
  · intro h0
    unfold twistedCheckRecover
    have hz : (ε : ZMod d) * z = -(u + v) := eq_neg_of_add_eq_zero_right h0
    calc z = ((ε : ZMod d) * (ε : ZMod d)) * z := by rw [hεZ, one_mul]
      _ = (ε : ZMod d) * ((ε : ZMod d) * z) := mul_assoc _ _ _
      _ = -(ε : ZMod d) * (u + v) := by rw [hz]; ring
  · intro hz
    rw [hz]; unfold twistedCheckRecover
    calc u + v + (ε : ZMod d) * (-(ε : ZMod d) * (u + v))
        = (1 - (ε : ZMod d) * (ε : ZMod d)) * (u + v) := by ring
      _ = 0 := by rw [hεZ, sub_self, zero_mul]

private def cascadeNat (d : ℕ) (ε : ℤ) (b₀ : ZMod d) (v : ℕ → ZMod d) : ℕ → ZMod d
  | 0 => b₀
  | k + 1 => twistedCheckRecover d ε (cascadeNat d ε b₀ v k) (v k)

def cascadeWitness (d L : ℕ) (ε : ℤ) (b₀ : ZMod d) (v : Fin L → ZMod d)
    (i : Fin (L + 1)) : ZMod d :=
  cascadeNat d ε b₀ (fun k => if hk : k < L then v ⟨k, hk⟩ else 0) (i : ℕ)

theorem holographic_cascade_unique_interior_recovery (d L : ℕ) {ε : ℤ} (hε : ε ^ 2 = 1)
    (b₀ : ZMod d) (v : Fin L → ZMod d) :
    ∃! x : Fin (L + 1) → ZMod d,
      x 0 = b₀ ∧ ∀ k : Fin L, x k.castSucc + v k + (ε : ZMod d) * x k.succ = 0 := by
  refine ⟨cascadeWitness d L ε b₀ v, ⟨rfl, ?_⟩, ?_⟩
  · intro k
    rw [twisted_step_iff d hε]
    unfold cascadeWitness
    change cascadeNat d ε b₀ _ ((k : ℕ) + 1) = _
    simp [cascadeNat, k.isLt]
  · rintro y ⟨hy0, hystep⟩
    have hind : ∀ m : ℕ, ∀ hm : m < L + 1,
        y ⟨m, hm⟩ = cascadeWitness d L ε b₀ v ⟨m, hm⟩ := by
      intro m
      induction m with
      | zero =>
          intro hm
          have h0 : (⟨0, hm⟩ : Fin (L + 1)) = 0 := Fin.ext rfl
          rw [h0, hy0]
          rfl
      | succ k ih =>
          intro hm
          have hk : k < L := by omega
          let kFin : Fin L := ⟨k, hk⟩
          have hc : kFin.castSucc = ⟨k, by omega⟩ := Fin.ext rfl
          have hs : kFin.succ = ⟨k + 1, hm⟩ := Fin.ext rfl
          have hstep := (twisted_step_iff d hε _ _ _).mp (hystep kFin)
          rw [hc, hs] at hstep
          rw [hstep, ih (by omega)]
          unfold cascadeWitness
          change twistedCheckRecover d ε (cascadeNat d ε b₀ _ k) (v kFin) =
            cascadeNat d ε b₀ _ (k + 1)
          simp [cascadeNat, hk, kFin]
    ext i
    exact hind (i : ℕ) i.isLt

def lqgAreaEigenvalue (γ lPSq j : ℝ) : ℝ :=
  8 * Real.pi * γ * lPSq * Real.sqrt (j * (j + 1))

def lqgAreaGap (γ lPSq : ℝ) : ℝ :=
  4 * Real.sqrt 3 * Real.pi * γ * lPSq

theorem lqg_horizon_puncture_count_finiteness {ι : Type*} (S : Finset ι)
    {γ lPSq Atot : ℝ} (hγ : 0 < γ) (hlP : 0 < lPSq)
    (j : ι → ℝ) (hj : ∀ e ∈ S, (1 / 2 : ℝ) ≤ j e)
    (harea : (∑ e ∈ S, lqgAreaEigenvalue γ lPSq (j e)) ≤ Atot) :
    0 < lqgAreaGap γ lPSq ∧
      (S.card : ℝ) ≤ Atot / lqgAreaGap γ lPSq := by
  have hpi : 0 < Real.pi := Real.pi_pos
  have hrt3 : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  have hgap_pos : 0 < lqgAreaGap γ lPSq := by unfold lqgAreaGap; positivity
  have hlink_ge : ∀ e ∈ S, lqgAreaGap γ lPSq ≤ lqgAreaEigenvalue γ lPSq (j e) := by
    intro e he
    have hje := hj e he
    have hmono : Real.sqrt ((1 / 2 : ℝ) * (1 / 2 + 1)) ≤ Real.sqrt (j e * (j e + 1)) :=
      Real.sqrt_le_sqrt (by nlinarith)
    have hhalf : Real.sqrt ((1 / 2 : ℝ) * (1 / 2 + 1)) = Real.sqrt 3 / 2 := by
      rw [show (1 / 2 : ℝ) * (1 / 2 + 1) = 3 / 2 ^ 2 by norm_num,
        Real.sqrt_div (by norm_num), Real.sqrt_sq (by norm_num)]
    rw [hhalf] at hmono
    have hfac : 0 ≤ 8 * Real.pi * γ * lPSq := by positivity
    have hmul := mul_le_mul_of_nonneg_left hmono hfac
    unfold lqgAreaGap lqgAreaEigenvalue
    linarith
  have hcard_mul : (S.card : ℝ) * lqgAreaGap γ lPSq ≤ Atot := by
    calc (S.card : ℝ) * lqgAreaGap γ lPSq
        = ∑ _e ∈ S, lqgAreaGap γ lPSq := by
            rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ e ∈ S, lqgAreaEigenvalue γ lPSq (j e) := Finset.sum_le_sum hlink_ge
      _ ≤ Atot := harea
  exact ⟨hgap_pos, (le_div_iff₀ hgap_pos).mpr hcard_mul⟩

end Consequence2_HolographicBoundaryCascadeAndAreaGapFiniteness

section Consequence3_EmergentCausalityTwistorHemispheresAndPluckerDualities

structure Twistor where
  ω : Fin 2 → ℂ
  π : Fin 2 → ℂ

def twistorNorm (Z : Twistor) : ℝ :=
  ((star Z.ω ⬝ᵥ Z.π) + (star Z.π ⬝ᵥ Z.ω)).re

def penroseIncident (X : Matrix (Fin 2) (Fin 2) ℂ) (Z : Twistor) : Prop :=
  Z.ω = Complex.I • (X *ᵥ Z.π)

theorem twistor_matrix2_noncomm_witness :
    ∃ A B : Matrix (Fin 2) (Fin 2) ℂ, A * B ≠ B * A := by
  let A : Matrix (Fin 2) (Fin 2) ℂ := !![0, 1; 0, 0]
  let B : Matrix (Fin 2) (Fin 2) ℂ := !![1, 0; 0, 0]
  refine ⟨A, B, ?_⟩
  intro h
  have h01 : (A * B) 0 1 = (B * A) 0 1 := congrFun (congrFun h 0) 1
  simp [A, B, Matrix.mul_apply, Fin.sum_univ_two] at h01

theorem nonNull_events_disjoint_celestial_spheres
    {X₁ X₂ : Matrix (Fin 2) (Fin 2) ℂ} (hnonNull : (X₁ - X₂).det ≠ 0) :
    ¬ ∃ Z : Twistor, Z.π ≠ 0 ∧ penroseIncident X₁ Z ∧ penroseIncident X₂ Z := by
  rintro ⟨Z, hπ, h1, h2⟩
  have heq : Complex.I • ((X₁ - X₂) *ᵥ Z.π) = 0 := by
    rw [Matrix.sub_mulVec, smul_sub, ← h1, ← h2, sub_self]
  have hker : (X₁ - X₂) *ᵥ Z.π = 0 :=
    (smul_eq_zero.mp heq).resolve_left Complex.I_ne_zero
  let D := X₁ - X₂
  have h0 : D 0 0 * Z.π 0 + D 0 1 * Z.π 1 = 0 := by
    simpa [D, Matrix.mulVec, dotProduct, Fin.sum_univ_two] using congrFun hker 0
  have h1' : D 1 0 * Z.π 0 + D 1 1 * Z.π 1 = 0 := by
    simpa [D, Matrix.mulVec, dotProduct, Fin.sum_univ_two] using congrFun hker 1
  have hdet0 : D.det * Z.π 0 = 0 := by
    rw [Matrix.det_fin_two]; linear_combination (D 1 1) * h0 - (D 0 1) * h1'
  have hdet1 : D.det * Z.π 1 = 0 := by
    rw [Matrix.det_fin_two]; linear_combination -(D 1 0) * h0 + (D 0 0) * h1'
  have hz0 : Z.π 0 = 0 := (mul_eq_zero.mp hdet0).resolve_left hnonNull
  have hz1 : Z.π 1 = 0 := (mul_eq_zero.mp hdet1).resolve_left hnonNull
  apply hπ; ext i; fin_cases i <;> simp [hz0, hz1]

theorem forward_backward_tube_twistor_hemisphere_split
    {XR Y : Matrix (Fin 2) (Fin 2) ℂ} (hXR : XR.IsHermitian) (hY : Y.PosDef)
    {Z : Twistor} (hπ : Z.π ≠ 0) :
    (penroseIncident (XR - Complex.I • Y) Z → 0 < twistorNorm Z) ∧
      (penroseIncident XR Z → twistorNorm Z = 0) ∧
      (penroseIncident (XR + Complex.I • Y) Z → twistorNorm Z < 0) := by
  have hY_pos : 0 < (star Z.π ⬝ᵥ (Y *ᵥ Z.π)).re :=
    hY.re_dotProduct_pos hπ
  refine ⟨fun hinc => ?_, fun hinc => ?_, fun hinc => ?_⟩
  · unfold twistorNorm; rw [hinc]
    have hZω : Complex.I • ((XR - Complex.I • Y) *ᵥ Z.π) =
        Complex.I • (XR *ᵥ Z.π) + Y *ᵥ Z.π := by
      rw [Matrix.sub_mulVec, Matrix.smul_mulVec, smul_sub, smul_smul, Complex.I_mul_I,
        neg_one_smul, sub_neg_eq_add]
    rw [hZω, star_add, star_smul, RCLike.star_def, Complex.conj_I, Matrix.star_mulVec,
      Matrix.star_mulVec, hXR.eq, hY.1.eq, add_dotProduct, dotProduct_add, smul_dotProduct,
      dotProduct_smul, Matrix.dotProduct_mulVec, Matrix.dotProduct_mulVec, smul_eq_mul,
      smul_eq_mul]
    let sX : ℂ := star Z.π ᵥ* XR ⬝ᵥ Z.π
    let sY : ℂ := star Z.π ᵥ* Y ⬝ᵥ Z.π
    have hc : -Complex.I * sX + sY + (Complex.I * sX + sY) = 2 * sY := by ring
    change 0 < (-Complex.I * sX + sY + (Complex.I * sX + sY)).re
    rw [hc]
    dsimp [sY]
    rw [← Matrix.dotProduct_mulVec]
    simp only [Complex.mul_re, Complex.re_ofNat, Complex.im_ofNat, zero_mul, sub_zero]
    exact mul_pos two_pos hY_pos
  · unfold twistorNorm; rw [hinc]
    have hstar : star (Complex.I • (XR *ᵥ Z.π)) = (-Complex.I) • (star Z.π ᵥ* XR) := by
      rw [star_smul, RCLike.star_def, Complex.conj_I, Matrix.star_mulVec, hXR.eq]
    rw [hstar, smul_dotProduct, dotProduct_smul, Matrix.dotProduct_mulVec, smul_eq_mul,
      smul_eq_mul]
    let sX : ℂ := star Z.π ᵥ* XR ⬝ᵥ Z.π
    have h0 : -Complex.I * sX + Complex.I * sX = 0 := by ring
    change (-Complex.I * sX + Complex.I * sX).re = 0
    rw [h0, Complex.zero_re]
  · unfold twistorNorm; rw [hinc]
    have hZω : Complex.I • ((XR + Complex.I • Y) *ᵥ Z.π) =
        Complex.I • (XR *ᵥ Z.π) - Y *ᵥ Z.π := by
      rw [Matrix.add_mulVec, Matrix.smul_mulVec, smul_add, smul_smul, Complex.I_mul_I,
        neg_one_smul, ← sub_eq_add_neg]
    rw [hZω, star_sub, star_smul, RCLike.star_def, Complex.conj_I, Matrix.star_mulVec,
      Matrix.star_mulVec, hXR.eq, hY.1.eq, sub_dotProduct, dotProduct_sub, smul_dotProduct,
      dotProduct_smul, Matrix.dotProduct_mulVec, Matrix.dotProduct_mulVec, smul_eq_mul,
      smul_eq_mul]
    let sX : ℂ := star Z.π ᵥ* XR ⬝ᵥ Z.π
    let sY : ℂ := star Z.π ᵥ* Y ⬝ᵥ Z.π
    have hc : -Complex.I * sX - sY + (Complex.I * sX - sY) = -(2 * sY) := by ring
    change (-Complex.I * sX - sY + (Complex.I * sX - sY)).re < 0
    rw [hc]
    dsimp [sY]
    rw [← Matrix.dotProduct_mulVec]
    simp only [Complex.neg_re, Complex.mul_re, Complex.re_ofNat, Complex.im_ofNat,
      zero_mul, sub_zero]
    exact neg_lt_zero.mpr (mul_pos two_pos hY_pos)

def spinBracket (u v : Fin 2 → ℂ) : ℂ :=
  u 0 * v 1 - u 1 * v 0

def spinCrossRatio («λ₁» «λ₂» «λ₃» «λ₄» : Fin 2 → ℂ) : ℂ :=
  (spinBracket «λ₁» «λ₂» * spinBracket «λ₃» «λ₄») /
    (spinBracket «λ₁» «λ₃» * spinBracket «λ₂» «λ₄»)

theorem spinBracket_gl2_det_covariant (Λ : Matrix (Fin 2) (Fin 2) ℂ)
    (u v : Fin 2 → ℂ) :
    spinBracket (Λ *ᵥ u) (Λ *ᵥ v) = Λ.det * spinBracket u v := by
  rw [Matrix.det_fin_two]
  unfold spinBracket
  simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  ring

private theorem spinBracket_antisymm (a b : Fin 2 → ℂ) :
    spinBracket a b = -spinBracket b a := by
  unfold spinBracket; ring

private theorem spinBracket_schouten («λ₁» «λ₂» «λ₃» «λ₄» : Fin 2 → ℂ) :
    spinBracket «λ₁» «λ₂» * spinBracket «λ₃» «λ₄» -
      spinBracket «λ₁» «λ₃» * spinBracket «λ₂» «λ₄» +
      spinBracket «λ₁» «λ₄» * spinBracket «λ₂» «λ₃» = 0 := by
  unfold spinBracket; ring

theorem spinCrossRatio_gl2_invariant_and_plucker_duality
    {Λ : Matrix (Fin 2) (Fin 2) ℂ} (hΛ : Λ.det ≠ 0)
    («λ₁» «λ₂» «λ₃» «λ₄» : Fin 2 → ℂ)
    (h13 : spinBracket «λ₁» «λ₃» ≠ 0) (h24 : spinBracket «λ₂» «λ₄» ≠ 0) :
    spinCrossRatio (Λ *ᵥ «λ₁») (Λ *ᵥ «λ₂») (Λ *ᵥ «λ₃») (Λ *ᵥ «λ₄») =
        spinCrossRatio «λ₁» «λ₂» «λ₃» «λ₄» ∧
      spinCrossRatio «λ₁» «λ₂» «λ₃» «λ₄» + spinCrossRatio «λ₁» «λ₄» «λ₃» «λ₂» = 1 := by
  refine ⟨?_, ?_⟩
  · unfold spinCrossRatio
    rw [spinBracket_gl2_det_covariant, spinBracket_gl2_det_covariant,
      spinBracket_gl2_det_covariant, spinBracket_gl2_det_covariant]
    have hnum : (Λ.det * spinBracket «λ₁» «λ₂») * (Λ.det * spinBracket «λ₃» «λ₄») =
        (Λ.det ^ 2) * (spinBracket «λ₁» «λ₂» * spinBracket «λ₃» «λ₄») := by
      rw [sq]; simp only [mul_assoc, mul_left_comm, mul_comm]
    have hden : (Λ.det * spinBracket «λ₁» «λ₃») * (Λ.det * spinBracket «λ₂» «λ₄») =
        (Λ.det ^ 2) * (spinBracket «λ₁» «λ₃» * spinBracket «λ₂» «λ₄») := by
      rw [sq]; simp only [mul_assoc, mul_left_comm, mul_comm]
    rw [hnum, hden, mul_div_mul_left _ _ (pow_ne_zero 2 hΛ)]
  · unfold spinCrossRatio
    rw [spinBracket_antisymm «λ₄» «λ₂», spinBracket_antisymm «λ₃» «λ₂»]
    field_simp [h13, h24]
    linear_combination spinBracket_schouten «λ₁» «λ₂» «λ₃» «λ₄»

end Consequence3_EmergentCausalityTwistorHemispheresAndPluckerDualities

section Consequence4_AdelicPrecisionObstructionAndLeeYangCriticalLine

def archimedeanThreshold (H g : ℝ) : ℝ :=
  H / g ^ 4

theorem adelic_spectral_saving_obstruction
    {ρ Q H g : ℝ} (hρ : 0 < ρ) (hg : 0 < g)
    (hbudget : Q < H / (ρ * g ^ 4)) :
    ¬ (archimedeanThreshold H g ≤ ρ * Q) ∧
      archimedeanThreshold H (g / 2) = 16 * archimedeanThreshold H g := by
  refine ⟨?_, ?_⟩
  · intro hle
    unfold archimedeanThreshold at hle
    have hg4 : 0 < g ^ 4 := pow_pos hg 4
    have hmul1 : ρ * Q < H / g ^ 4 := by
      have h1 := (lt_div_iff₀ (mul_pos hρ hg4)).mp hbudget
      rw [lt_div_iff₀ hg4]
      linarith
    linarith
  · unfold archimedeanThreshold
    field_simp [hg.ne']
    ring

theorem dyadic_trace_divisibility_obstruction {m : ℤ} {q : ℕ}
    (hdiv : (2 : ℤ) ^ q ∣ m) (harch : |m| < (2 : ℤ) ^ q) :
    m = 0 := by
  have hQ : (0 : ℤ) < (2 : ℤ) ^ q := pow_pos (by norm_num) q
  rcases hdiv with ⟨k, rfl⟩
  rw [abs_mul, abs_of_pos hQ] at harch
  by_cases hk : k = 0
  · rw [hk, mul_zero]
  · have hk1 : 1 ≤ |k| := Int.one_le_abs hk
    have hge : (2 : ℤ) ^ q * 1 ≤ (2 : ℤ) ^ q * |k| :=
      mul_le_mul_of_nonneg_left hk1 hQ.le
    omega

theorem selfReciprocal_exteriorZeroFree_forces_unitCircle
    {P : ℂ → ℂ} {N : ℕ}
    (hP0 : P 0 ≠ 0)
    (hext : ∀ z : ℂ, 1 < ‖z‖ → P z ≠ 0)
    (hrecip : ∀ z : ℂ, z ≠ 0 → P z⁻¹ = (z⁻¹) ^ N * P z) :
    (∀ z : ℂ, ‖z‖ < 1 → P z ≠ 0) ∧
      (∀ z : ℂ, P z = 0 → ‖z‖ = 1) := by
  have hint : ∀ z : ℂ, ‖z‖ < 1 → P z ≠ 0 := by
    intro z hz hzero
    by_cases hz0 : z = 0
    · subst hz0; exact hP0 hzero
    · have hnorm_pos : 0 < ‖z‖ := norm_pos_iff.mpr hz0
      have hinv_gt : 1 < ‖z⁻¹‖ := by
        rw [norm_inv]
        exact one_lt_inv_iff₀.mpr ⟨hnorm_pos, hz⟩
      have hPinv : P z⁻¹ = 0 := by
        rw [hrecip z hz0, hzero, mul_zero]
      exact hext z⁻¹ hinv_gt hPinv
  refine ⟨hint, fun z hzero => ?_⟩
  rcases lt_trichotomy ‖z‖ 1 with hlt | heq | hgt
  · exact absurd hzero (hint z hlt)
  · exact heq
  · exact absurd hzero (hext z hgt)

def cayleyFugacity (s : ℂ) : ℂ :=
  s / (1 - s)

theorem leeYang_cayley_criticalLine_localization
    {P : ℂ → ℂ} {N : ℕ}
    (hP0 : P 0 ≠ 0)
    (hext : ∀ z : ℂ, 1 < ‖z‖ → P z ≠ 0)
    (hrecip : ∀ z : ℂ, z ≠ 0 → P z⁻¹ = (z⁻¹) ^ N * P z)
    {s : ℂ} (hs1 : s ≠ 1) (hroot : P (cayleyFugacity s) = 0) :
    ‖cayleyFugacity s‖ = 1 ∧ s.re = 1 / 2 := by
  have hnorm1 : ‖cayleyFugacity s‖ = 1 :=
    (selfReciprocal_exteriorZeroFree_forces_unitCircle hP0 hext hrecip).2
      (cayleyFugacity s) hroot
  refine ⟨hnorm1, ?_⟩
  have h1s : 1 - s ≠ 0 := sub_ne_zero.mpr hs1.symm
  have hden : 0 < ‖1 - s‖ := norm_pos_iff.mpr h1s
  unfold cayleyFugacity at hnorm1
  rw [norm_div, div_eq_one_iff_eq hden.ne'] at hnorm1
  have hsq : Complex.normSq s = Complex.normSq (1 - s) := by
    rw [Complex.normSq_eq_norm_sq, Complex.normSq_eq_norm_sq, hnorm1]
  have hdiff : Complex.normSq s - Complex.normSq (1 - s) = 2 * s.re - 1 := by
    simp only [Complex.normSq_apply, Complex.sub_re, Complex.sub_im, Complex.one_re,
      Complex.one_im]
    ring
  linarith

end Consequence4_AdelicPrecisionObstructionAndLeeYangCriticalLine

end InfoGeometry.Topology.PlabicTwistedSpinConsequences
