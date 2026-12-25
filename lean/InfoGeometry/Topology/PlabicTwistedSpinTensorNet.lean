/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Matrix.Normed
import Mathlib.Analysis.Normed.Algebra.Exponential
import Mathlib.Analysis.Normed.Algebra.MatrixExponential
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
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

set_option autoImplicit false

noncomputable section

namespace InfoGeometry.Topology.PlabicTwistedSpinTensorNet

open Matrix MeasureTheory

/-! ### Section 1: Bicolored Plabic Tensor Net & Cut-Rank Blindness -/
section BicoloredPlabicTensorNetAndCutRankBlindness

abbrev Tensor3 (d : ℕ) := Fin d → Fin d → Fin d → ℂ

def flattenX {d : ℕ} (T : Tensor3 d) : Matrix (Fin d) (Fin d × Fin d) ℂ :=
  fun i jk => T i jk.1 jk.2

def flattenY {d : ℕ} (T : Tensor3 d) : Matrix (Fin d) (Fin d × Fin d) ℂ :=
  fun j ik => T ik.1 j ik.2

def flattenZ {d : ℕ} (T : Tensor3 d) : Matrix (Fin d) (Fin d × Fin d) ℂ :=
  fun k ij => T ij.1 ij.2 k

def sharedLabelTensor (d : ℕ) : Tensor3 d :=
  fun i j k => if i = j ∧ j = k then 1 else 0

def wireYZ (d : ℕ) (_hd : 2 ≤ d) : Tensor3 d :=
  let z0 : Fin d := ⟨0, by omega⟩
  fun i j k => if i = z0 ∧ j = k ∧ j ≠ z0 then 1 else 0

def wireZX (d : ℕ) (_hd : 2 ≤ d) : Tensor3 d :=
  let z0 : Fin d := ⟨0, by omega⟩
  fun i j k => if j = z0 ∧ i = k ∧ i ≠ z0 then 1 else 0

def wireXY (d : ℕ) (_hd : 2 ≤ d) : Tensor3 d :=
  let z0 : Fin d := ⟨0, by omega⟩
  fun i j k => if k = z0 ∧ i = j ∧ i ≠ z0 then 1 else 0

def threeWireTensor (d : ℕ) (hd : 2 ≤ d) : Tensor3 d :=
  fun i j k => wireYZ d hd i j k + wireZX d hd i j k + wireXY d hd i j k

private theorem rank_eq_of_right_inv {d : ℕ}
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

theorem sharedLabel_and_threeWire_identical_cut_ranks {d : ℕ} (hd : 2 ≤ d) :
    let Y := sharedLabelTensor d
    let U := threeWireTensor d hd
    (flattenX Y).rank = d ∧ (flattenY Y).rank = d ∧ (flattenZ Y).rank = d ∧
      (flattenX U).rank = d ∧ (flattenY U).rank = d ∧ (flattenZ U).rank = d := by
  intro Y U
  let RY : Matrix (Fin d × Fin d) (Fin d) ℂ :=
    fun jk l => if jk = (l, l) then 1 else 0
  have hYX : flattenX Y * RY = 1 := by
    ext i l
    rw [Matrix.mul_apply]
    simp [RY, flattenX, Y, sharedLabelTensor, Matrix.one_apply]
  have hYY : flattenY Y = flattenX Y := by
    ext i ⟨j, k⟩
    dsimp only [flattenY, flattenX, Y, sharedLabelTensor]
    have hiff : (j = i ∧ i = k) ↔ (i = j ∧ j = k) :=
      ⟨fun ⟨h1, h2⟩ => ⟨h1.symm, h1.trans h2⟩, fun ⟨h1, h2⟩ => ⟨h1.symm, h1.trans h2⟩⟩
    exact if_congr hiff rfl rfl
  have hYZ : flattenZ Y = flattenX Y := by
    ext i ⟨j, k⟩
    dsimp only [flattenZ, flattenX, Y, sharedLabelTensor]
    have hiff : (j = k ∧ k = i) ↔ (i = j ∧ j = k) :=
      ⟨fun ⟨h1, h2⟩ => ⟨h2.symm.trans h1.symm, h1⟩, fun ⟨h1, h2⟩ => ⟨h2, (h1.trans h2).symm⟩⟩
    exact if_congr hiff rfl rfl
  let z0 : Fin d := ⟨0, by omega⟩
  let z1 : Fin d := ⟨1, by omega⟩
  have hz10 : z1 ≠ z0 := by
    intro h; have hv := congrArg Fin.val h; simp [z0, z1] at hv
  let colU : Fin d → Fin d × Fin d := fun l => if l = z0 then (z1, z1) else (z0, l)
  let RU : Matrix (Fin d × Fin d) (Fin d) ℂ :=
    fun jk l => if jk = colU l then 1 else 0
  have hUX : flattenX U * RU = 1 := by
    ext i l
    rw [Matrix.mul_apply]
    simp only [RU, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte,
      flattenX, U, threeWireTensor, wireYZ, wireZX, wireXY, Matrix.one_apply]
    change (if i = z0 ∧ (colU l).1 = (colU l).2 ∧ ¬(colU l).1 = z0 then (1 : ℂ) else 0) +
        (if (colU l).1 = z0 ∧ i = (colU l).2 ∧ ¬i = z0 then 1 else 0) +
        (if (colU l).2 = z0 ∧ i = (colU l).1 ∧ ¬i = z0 then 1 else 0) =
      if i = l then 1 else 0
    by_cases hl : l = z0
    · subst hl
      simp [colU, hz10]
    · simp only [colU, hl, ↓reduceIte, true_and]
      by_cases hi : i = l
      · subst hi; simp [hl, Ne.symm hl]
      · simp [hi]
  have hUY : flattenY U = flattenX U := by
    ext j ⟨i, k⟩
    dsimp only [flattenY, flattenX, U, threeWireTensor, wireYZ, wireZX, wireXY]
    have h3 : (k = z0 ∧ j = i ∧ ¬j = z0) ↔ (k = z0 ∧ i = j ∧ ¬i = z0) :=
      ⟨fun ⟨hk, hji, hj⟩ => ⟨hk, hji.symm, hji ▸ hj⟩,
       fun ⟨hk, hij, hi⟩ => ⟨hk, hij.symm, hij ▸ hi⟩⟩
    change (if i = z0 ∧ j = k ∧ ¬j = z0 then (1 : ℂ) else 0) +
        (if j = z0 ∧ i = k ∧ ¬i = z0 then 1 else 0) +
        (if k = z0 ∧ i = j ∧ ¬i = z0 then 1 else 0) =
      (if j = z0 ∧ i = k ∧ ¬i = z0 then 1 else 0) +
        (if i = z0 ∧ j = k ∧ ¬j = z0 then 1 else 0) +
        (if k = z0 ∧ j = i ∧ ¬j = z0 then 1 else 0)
    rw [if_congr h3 rfl rfl, add_comm (if i = z0 ∧ j = k ∧ ¬j = z0 then (1 : ℂ) else 0)]
  have hUZ : flattenZ U = flattenX U := by
    ext k ⟨i, j⟩
    dsimp only [flattenZ, flattenX, U, threeWireTensor, wireYZ, wireZX, wireXY]
    have h1 : (i = z0 ∧ k = j ∧ ¬k = z0) ↔ (i = z0 ∧ j = k ∧ ¬j = z0) :=
      ⟨fun ⟨hi, hkj, hk⟩ => ⟨hi, hkj.symm, hkj ▸ hk⟩,
       fun ⟨hi, hjk, hj⟩ => ⟨hi, hjk.symm, hjk ▸ hj⟩⟩
    have h2 : (j = z0 ∧ k = i ∧ ¬k = z0) ↔ (j = z0 ∧ i = k ∧ ¬i = z0) :=
      ⟨fun ⟨hj, hki, hk⟩ => ⟨hj, hki.symm, hki ▸ hk⟩,
       fun ⟨hj, hik, hi⟩ => ⟨hj, hik.symm, hik ▸ hi⟩⟩
    change (if i = z0 ∧ j = k ∧ ¬j = z0 then (1 : ℂ) else 0) +
        (if j = z0 ∧ i = k ∧ ¬i = z0 then 1 else 0) +
        (if k = z0 ∧ i = j ∧ ¬i = z0 then 1 else 0) =
      (if k = z0 ∧ i = j ∧ ¬i = z0 then 1 else 0) +
        (if i = z0 ∧ k = j ∧ ¬k = z0 then 1 else 0) +
        (if j = z0 ∧ k = i ∧ ¬k = z0 then 1 else 0)
    rw [if_congr h1 rfl rfl, if_congr h2 rfl rfl]
    abel
  have rYX := rank_eq_of_right_inv (flattenX Y) RY hYX
  have rUX := rank_eq_of_right_inv (flattenX U) RU hUX
  exact ⟨rYX, hYY ▸ rYX, hYZ ▸ rYX, rUX, hUY ▸ rUX, hUZ ▸ rUX⟩

theorem threeWire_supports_disjoint {d : ℕ} (hd : 2 ≤ d) (i j k : Fin d) :
    ¬ (wireYZ d hd i j k ≠ 0 ∧ wireZX d hd i j k ≠ 0) ∧
      ¬ (wireZX d hd i j k ≠ 0 ∧ wireXY d hd i j k ≠ 0) ∧
      ¬ (wireYZ d hd i j k ≠ 0 ∧ wireXY d hd i j k ≠ 0) := by
  dsimp [wireYZ, wireZX, wireXY]
  refine ⟨?_, ?_, ?_⟩
  · rintro ⟨h1, h2⟩
    split_ifs at h1 h2 with c1 c2
    · exact c1.2.2 (c1.2.1.trans (c2.2.1.symm.trans c1.1))
    · exact h2 rfl
    · exact h1 rfl
    · exact h1 rfl
  · rintro ⟨h1, h2⟩
    split_ifs at h1 h2 with c1 c2
    · exact c1.2.2 (c1.2.1.trans c2.1)
    · exact h2 rfl
    · exact h1 rfl
    · exact h1 rfl
  · rintro ⟨h1, h2⟩
    split_ifs at h1 h2 with c1 c2
    · exact c1.2.2 (c1.2.1.trans c2.1)
    · exact h2 rfl
    · exact h1 rfl
    · exact h1 rfl

def triangleSharedCost (d : ℕ) : ℝ :=
  (3 / 2 : ℝ) * Real.logb 2 (d : ℝ)

def threeWireUpperCost (d : ℕ) : ℝ :=
  Real.logb 2 ((d : ℝ) - 1) + (3 / 2 : ℝ) * Real.logb 2 3

theorem triangle_geometric_cost_gap {d : ℕ} (hd : 2 ≤ d) :
    (1 / 2 : ℝ) * Real.logb 2 (d : ℝ) - (3 / 2 : ℝ) * Real.logb 2 3 <
      triangleSharedCost d - threeWireUpperCost d := by
  unfold triangleSharedCost threeWireUpperCost
  have hd1_pos : (0 : ℝ) < (d : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
    linarith
  have hlog_lt : Real.logb 2 ((d : ℝ) - 1) < Real.logb 2 (d : ℝ) :=
    Real.logb_lt_logb (by norm_num) hd1_pos (by linarith)
  linarith

end BicoloredPlabicTensorNetAndCutRankBlindness

/-! ### Section 2: Celestial Cauchy–Crofton Projection & Convex-Hull Invariance -/
section CelestialCauchyCroftonAndConvexHullInvariance

def euclidDist2 (p q : Fin 2 → ℝ) : ℝ :=
  Real.sqrt ((p 0 - q 0) ^ 2 + (p 1 - q 1) ^ 2)

def projRay (p : Fin 2 → ℝ) (θ : ℝ) : ℝ :=
  p 0 * Real.cos θ + p 1 * Real.sin θ

def triangleProjWidth (p₁ p₂ p₃ : Fin 2 → ℝ) (θ : ℝ) : ℝ :=
  max (projRay p₁ θ) (max (projRay p₂ θ) (projRay p₃ θ)) -
    min (projRay p₁ θ) (min (projRay p₂ θ) (projRay p₃ θ))

theorem range3_eq_half_abs_perimeter (a b c : ℝ) :
    max a (max b c) - min a (min b c) =
      (|a - b| + |b - c| + |c - a|) / 2 := by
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

private theorem integral_abs_cos_zero_pi :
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
        rw [Real.cos_add, Real.cos_pi_div_two, Real.sin_pi_div_two]
        ring
      have hsin_nn : 0 ≤ Real.sin (θ - Real.pi / 2) :=
        Real.sin_nonneg_of_nonneg_of_le_pi (by linarith [hθ.1]) (by linarith [hθ.2, Real.pi_pos])
      exact abs_of_nonpos (by linarith)
    rw [intervalIntegral.integral_congr hcongr,
      intervalIntegral.integral_neg,
      intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => Real.hasDerivAt_sin x)
        (Real.continuous_cos.intervalIntegrable _ _),
      Real.sin_pi, Real.sin_pi_div_two]
    norm_num
  rw [hi1, hi2]
  norm_num

private theorem integral_abs_projRay_diff (p q : Fin 2 → ℝ) :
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
    rw [hv, hv0, hv1]
    simp
  · let z : ℂ := (v0 : ℂ) + Complex.I * (v1 : ℂ)
    have hns : Complex.normSq z = v0 ^ 2 + v1 ^ 2 := by
      simp [z, Complex.normSq_apply]; ring
    have hz_ne : z ≠ 0 := fun h0 => hv (by rw [← hns, h0, Complex.normSq_zero])
    have hnorm_z : ‖z‖ = euclidDist2 p q := by
      unfold euclidDist2
      change ‖z‖ = Real.sqrt (v0 ^ 2 + v1 ^ 2)
      rw [← hns, Complex.normSq_eq_norm_sq, Real.sqrt_sq (norm_nonneg z)]
    have hnorm_ne : ‖z‖ ≠ 0 := norm_ne_zero_iff.mpr hz_ne
    have hv0_eq : v0 = ‖z‖ * Real.cos z.arg := by
      have hc := Complex.cos_arg hz_ne
      have hre : z.re = v0 := by simp [z]
      rw [hre, eq_div_iff hnorm_ne] at hc
      linarith
    have hv1_eq : v1 = ‖z‖ * Real.sin z.arg := by
      have hs := Complex.sin_arg z
      have him : z.im = v1 := by simp [z]
      rw [him, eq_div_iff hnorm_ne] at hs
      linarith
    have htrig : ∀ θ : ℝ, |v0 * Real.cos θ + v1 * Real.sin θ| =
        ‖z‖ * |Real.cos (θ - z.arg)| := fun θ => by
      have h1 : v0 * Real.cos θ + v1 * Real.sin θ = ‖z‖ * Real.cos (θ - z.arg) := by
        rw [hv0_eq, hv1_eq, Real.cos_sub]
        ring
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
    rw [hper_int, integral_abs_cos_zero_pi, hnorm_z, mul_comm]

theorem cauchy_crofton_triangle_half_perimeter (p₁ p₂ p₃ : Fin 2 → ℝ) :
    (1 / 2 : ℝ) * (∫ θ in (0 : ℝ)..Real.pi, triangleProjWidth p₁ p₂ p₃ θ) =
      (euclidDist2 p₁ p₂ + euclidDist2 p₂ p₃ + euclidDist2 p₃ p₁) / 2 := by
  have hwidth : ∀ θ : ℝ, triangleProjWidth p₁ p₂ p₃ θ =
      (1 / 2 : ℝ) * |projRay p₁ θ - projRay p₂ θ| +
        (1 / 2 : ℝ) * |projRay p₂ θ - projRay p₃ θ| +
        (1 / 2 : ℝ) * |projRay p₃ θ - projRay p₁ θ| := fun θ => by
    unfold triangleProjWidth
    rw [range3_eq_half_abs_perimeter]
    ring
  simp_rw [hwidth]
  have hc12 : Continuous (fun θ => (1 / 2 : ℝ) * |projRay p₁ θ - projRay p₂ θ|) := by
    unfold projRay; fun_prop
  have hc23 : Continuous (fun θ => (1 / 2 : ℝ) * |projRay p₂ θ - projRay p₃ θ|) := by
    unfold projRay; fun_prop
  have hc31 : Continuous (fun θ => (1 / 2 : ℝ) * |projRay p₃ θ - projRay p₁ θ|) := by
    unfold projRay; fun_prop
  have hint12 : IntervalIntegrable
      (fun θ => (1 / 2 : ℝ) * |projRay p₁ θ - projRay p₂ θ| +
        (1 / 2 : ℝ) * |projRay p₂ θ - projRay p₃ θ|) volume 0 Real.pi :=
    (hc12.add hc23).intervalIntegrable _ _
  rw [intervalIntegral.integral_add hint12 (hc31.intervalIntegrable _ _),
    intervalIntegral.integral_add (hc12.intervalIntegrable _ _)
      (hc23.intervalIntegrable _ _),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul, integral_abs_projRay_diff,
    integral_abs_projRay_diff, integral_abs_projRay_diff]
  ring

theorem unit_equilateral_triangle_half_perimeter {p₁ p₂ p₃ : Fin 2 → ℝ}
    (h12 : euclidDist2 p₁ p₂ = 1) (h23 : euclidDist2 p₂ p₃ = 1)
    (h31 : euclidDist2 p₃ p₁ = 1) :
    (1 / 2 : ℝ) * (∫ θ in (0 : ℝ)..Real.pi, triangleProjWidth p₁ p₂ p₃ θ) = 3 / 2 := by
  rw [cauchy_crofton_triangle_half_perimeter, h12, h23, h31]
  norm_num

theorem convexHull_interior_point_width_invariant (p₁ p₂ p₃ p₄ : Fin 2 → ℝ)
    {w₁ w₂ w₃ : ℝ} (hw₁ : 0 ≤ w₁) (hw₂ : 0 ≤ w₂) (hw₃ : 0 ≤ w₃)
    (hsum : w₁ + w₂ + w₃ = 1)
    (hconv : ∀ i : Fin 2, p₄ i = w₁ * p₁ i + w₂ * p₂ i + w₃ * p₃ i) (θ : ℝ) :
    max (projRay p₄ θ) (max (projRay p₁ θ) (max (projRay p₂ θ) (projRay p₃ θ))) -
        min (projRay p₄ θ) (min (projRay p₁ θ) (min (projRay p₂ θ) (projRay p₃ θ))) =
      triangleProjWidth p₁ p₂ p₃ θ := by
  have hp4 : projRay p₄ θ = w₁ * projRay p₁ θ + w₂ * projRay p₂ θ + w₃ * projRay p₃ θ := by
    unfold projRay
    rw [hconv 0, hconv 1]
    ring
  let M := max (projRay p₁ θ) (max (projRay p₂ θ) (projRay p₃ θ))
  let m := min (projRay p₁ θ) (min (projRay p₂ θ) (projRay p₃ θ))
  have h1M : projRay p₁ θ ≤ M := le_max_left _ _
  have h2M : projRay p₂ θ ≤ M := le_trans (le_max_left _ _) (le_max_right _ _)
  have h3M : projRay p₃ θ ≤ M := le_trans (le_max_right _ _) (le_max_right _ _)
  have h1m : m ≤ projRay p₁ θ := min_le_left _ _
  have h2m : m ≤ projRay p₂ θ := le_trans (min_le_right _ _) (min_le_left _ _)
  have h3m : m ≤ projRay p₃ θ := le_trans (min_le_right _ _) (min_le_right _ _)
  have hp4_le : projRay p₄ θ ≤ M := by
    calc projRay p₄ θ ≤ w₁ * M + w₂ * M + w₃ * M := by
          rw [hp4]
          linarith [mul_le_mul_of_nonneg_left h1M hw₁,
            mul_le_mul_of_nonneg_left h2M hw₂,
            mul_le_mul_of_nonneg_left h3M hw₃]
      _ = (w₁ + w₂ + w₃) * M := by ring
      _ = M := by rw [hsum, one_mul]
  have hm_le : m ≤ projRay p₄ θ := by
    calc m = (w₁ + w₂ + w₃) * m := by rw [hsum, one_mul]
      _ = w₁ * m + w₂ * m + w₃ * m := by ring
      _ ≤ projRay p₄ θ := by
          rw [hp4]
          linarith [mul_le_mul_of_nonneg_left h1m hw₁,
            mul_le_mul_of_nonneg_left h2m hw₂,
            mul_le_mul_of_nonneg_left h3m hw₃]
  change max (projRay p₄ θ) M - min (projRay p₄ θ) m = M - m
  rw [max_eq_right hp4_le, min_eq_right hm_le]

end CelestialCauchyCroftonAndConvexHullInvariance

/-! ### Section 3: Strassen Asymptotic Spectrum, Boundary Recovery & Number-Field Trace -/
section StrassenAsymptoticSpectrumAndArithmeticTraceStability

structure LogSpectralFunctional (α : Type*) [One α] [Mul α] where
  H : α → ℝ
  H_one : H 1 = 0
  H_mul : ∀ a b : α, H (a * b) = H a + H b

/-- Constructive non-degeneracy witness for `LogSpectralFunctional`. -/
def logSpectralFunctional_zero_witness : LogSpectralFunctional ℕ :=
  ⟨fun _ => 0, rfl, fun _ _ => (add_zero 0).symm⟩

theorem logSpectral_pow_linear {α : Type*} [Monoid α]
    (S : LogSpectralFunctional α) (a : α) (n : ℕ) :
    S.H (a ^ n) = (n : ℝ) * S.H a := by
  induction n with
  | zero => simp [S.H_one]
  | succ k ih =>
      rw [pow_succ, S.H_mul, ih]
      push_cast
      ring

theorem subexponential_sum_overhead_tendsto_zero
    (ΔS : ℝ) (m : ℕ → ℕ)
    (hsub : Filter.Tendsto (fun n : ℕ => Real.logb 2 (m n : ℝ) / (n : ℝ))
      Filter.atTop (nhds 0)) :
    Filter.Tendsto (fun n : ℕ => (ΔS * Real.logb 2 (m n : ℝ)) / (n : ℝ))
      Filter.atTop (nhds 0) := by
  have hfun : (fun n : ℕ => (ΔS * Real.logb 2 (m n : ℝ)) / (n : ℝ)) =
      fun n : ℕ => ΔS * (Real.logb 2 (m n : ℝ) / (n : ℝ)) := by
    funext n; ring
  rw [hfun]
  simpa using hsub.const_mul ΔS

def twistedBlackRecover (d : ℕ) (ε : ℤ) (u v : ZMod d) : ZMod d :=
  -(ε : ZMod d) * (u + v)

def whiteCopyTile (d : ℕ) (z : ZMod d) : ZMod d × ZMod d :=
  (z, z)

theorem twisted_plabic_tile_unique_recovery (d : ℕ) {ε : ℤ} (hε : ε ^ 2 = 1)
    (u v z : ZMod d) :
    (u + v + (ε : ZMod d) * z = 0 ↔ z = twistedBlackRecover d ε u v) ∧
      (whiteCopyTile d (twistedBlackRecover d ε u v)).1 =
        (whiteCopyTile d (twistedBlackRecover d ε u v)).2 := by
  have hεZ : (ε : ZMod d) * (ε : ZMod d) = 1 := by
    have : ((ε ^ 2 : ℤ) : ZMod d) = (1 : ZMod d) := by rw [hε]; norm_cast
    simpa [sq] using this
  refine ⟨?_, rfl⟩
  constructor
  · intro h0
    unfold twistedBlackRecover
    have hz : (ε : ZMod d) * z = -(u + v) := eq_neg_of_add_eq_zero_right h0
    calc z = 1 * z := (one_mul z).symm
      _ = ((ε : ZMod d) * (ε : ZMod d)) * z := by rw [hεZ]
      _ = (ε : ZMod d) * ((ε : ZMod d) * z) := mul_assoc _ _ _
      _ = -(ε : ZMod d) * (u + v) := by rw [hz]; ring
  · intro hz
    rw [hz]
    unfold twistedBlackRecover
    calc u + v + (ε : ZMod d) * (-(ε : ZMod d) * (u + v))
        = (1 - (ε : ZMod d) * (ε : ZMod d)) * (u + v) := by ring
      _ = 0 := by rw [hεZ, sub_self, zero_mul]

theorem twoError_per_copy_lower_bound
    {wY Pn α β diamS logDY1 ΔS : ℝ} {n : ℕ} (hn : 0 < n)
    (hsum_lt : α + β < 1)
    (hineq : (1 - α - β) * ((n : ℝ) * wY - Pn) ≤
      (α + β) * diamS * ((n : ℝ) * logDY1) + ΔS * Real.logb 2 3) :
    wY - ((α + β) / (1 - α - β)) * (diamS * logDY1) -
        (ΔS * Real.logb 2 3) / ((1 - α - β) * (n : ℝ)) ≤
      Pn / (n : ℝ) := by
  have hθ : 0 < 1 - α - β := by rw [sub_sub]; exact sub_pos.mpr hsum_lt
  have hnR : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hden : 0 < (1 - α - β) * (n : ℝ) := mul_pos hθ hnR
  have hdiv := (div_le_div_iff_of_pos_right hden).mpr hineq
  have hLHS : (1 - α - β) * ((n : ℝ) * wY - Pn) / ((1 - α - β) * (n : ℝ)) =
      wY - Pn / (n : ℝ) := by
    field_simp [hθ.ne', hnR.ne']
  have hRHS : ((α + β) * diamS * ((n : ℝ) * logDY1) + ΔS * Real.logb 2 3) /
        ((1 - α - β) * (n : ℝ)) =
      ((α + β) / (1 - α - β)) * (diamS * logDY1) +
        (ΔS * Real.logb 2 3) / ((1 - α - β) * (n : ℝ)) := by
    field_simp [hθ.ne', hnR.ne']
  rw [hLHS, hRHS] at hdiv
  linarith

theorem numberField_divisibility_archimedean_zero {m Q : ℤ} (hQ : 0 < Q)
    (hdiv : Q ∣ m) (harch : |m| < Q) : m = 0 := by
  rcases hdiv with ⟨k, rfl⟩
  rw [abs_mul, abs_of_pos hQ] at harch
  by_cases hk : k = 0
  · rw [hk, mul_zero]
  · have hk1 : 1 ≤ |k| := Int.one_le_abs hk
    have hge : Q * 1 ≤ Q * |k| := mul_le_mul_of_nonneg_left hk1 hQ.le
    omega

def quadSqrt2Embed1 (a b : ℤ) : ℝ :=
  (a : ℝ) + (b : ℝ) * Real.sqrt 2

def quadSqrt2Embed2 (a b : ℤ) : ℝ :=
  (a : ℝ) - (b : ℝ) * Real.sqrt 2

theorem quadSqrt2_fieldTrace_integral (a b : ℤ) :
    quadSqrt2Embed1 a b + quadSqrt2Embed2 a b = ((2 * a : ℤ) : ℝ) ∧
      quadSqrt2Embed1 3 1 + quadSqrt2Embed2 3 1 = 6 := by
  unfold quadSqrt2Embed1 quadSqrt2Embed2
  refine ⟨?_, ?_⟩
  · push_cast; ring
  · push_cast; ring

def archimedeanThreshold (H g : ℝ) : ℝ :=
  H / g ^ 4

theorem archimedean_precision_sixteenfold_scaling (H : ℝ) {g : ℝ} (hg : g ≠ 0) :
    archimedeanThreshold H (g / 2) = 16 * archimedeanThreshold H g := by
  unfold archimedeanThreshold
  field_simp [hg]
  ring

end StrassenAsymptoticSpectrumAndArithmeticTraceStability

/-! ### Section 4: Penrose Spinors, Hopf Fibration, Twistors & Amplituhedron Net -/
section PenroseSpinorsHopfTwistorsAndAmplituhedronNet

def spinorRotZ (φ : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.diagonal ![Complex.exp (Complex.I * (φ / 2 : ℝ)),
    Complex.exp (-Complex.I * (φ / 2 : ℝ))]

def plabicSpinX : Matrix (Fin 2) (Fin 2) ℂ :=
  !![0, 1; 1, 0]

def plabicSpinZ : Matrix (Fin 2) (Fin 2) ℂ :=
  !![1, 0; 0, -1]

theorem spinor_matrix2_noncomm_witness :
    plabicSpinX * plabicSpinZ ≠ plabicSpinZ * plabicSpinX := by
  intro hcomm
  have h01 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℂ => M 0 1) hcomm
  simp only [plabicSpinX, plabicSpinZ, Matrix.mul_apply, Fin.sum_univ_two,
    Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one] at h01
  norm_num at h01

theorem spinor_2pi_negation_and_4pi_identity (ξ : Fin 2 → ℂ) :
    spinorRotZ (2 * Real.pi) *ᵥ ξ = -ξ ∧
      spinorRotZ (4 * Real.pi) *ᵥ ξ = ξ := by
  have h1 : Complex.exp (Complex.I * ((2 * Real.pi / 2 : ℝ) : ℂ)) = -1 := by
    have : (2 * Real.pi / 2 : ℝ) = Real.pi := by ring
    rw [this, mul_comm, Complex.exp_pi_mul_I]
  have h1m : Complex.exp (-Complex.I * ((2 * Real.pi / 2 : ℝ) : ℂ)) = -1 := by
    have : -Complex.I * ((2 * Real.pi / 2 : ℝ) : ℂ) = -(Real.pi * Complex.I) := by
      push_cast; ring
    rw [this, Complex.exp_neg, Complex.exp_pi_mul_I, inv_neg, inv_one]
  have h2 : Complex.exp (Complex.I * ((4 * Real.pi / 2 : ℝ) : ℂ)) = 1 := by
    have : Complex.I * ((4 * Real.pi / 2 : ℝ) : ℂ) = (1 : ℤ) * (2 * Real.pi * Complex.I) := by
      push_cast; ring
    rw [this, Complex.exp_int_mul_two_pi_mul_I]
  have h2m : Complex.exp (-Complex.I * ((4 * Real.pi / 2 : ℝ) : ℂ)) = 1 := by
    have : -Complex.I * ((4 * Real.pi / 2 : ℝ) : ℂ) = (-1 : ℤ) * (2 * Real.pi * Complex.I) := by
      push_cast; ring
    rw [this, Complex.exp_int_mul_two_pi_mul_I]
  refine ⟨?_, ?_⟩
  · ext i
    rcases (show i = 0 ∨ i = 1 by fin_cases i <;> simp) with rfl | rfl <;>
      simp only [spinorRotZ, Matrix.mulVec_diagonal, Matrix.cons_val_zero, Matrix.cons_val_one,
        Pi.neg_apply, h1, h1m, neg_one_mul]
  · ext i
    rcases (show i = 0 ∨ i = 1 by fin_cases i <;> simp) with rfl | rfl <;>
      simp only [spinorRotZ, Matrix.mulVec_diagonal, Matrix.cons_val_zero, Matrix.cons_val_one,
        h2, h2m, one_mul]

def celestialCoord (ξ : Fin 2 → ℂ) : ℂ :=
  ξ 0 / ξ 1

def mobiusAct (Λ : Matrix (Fin 2) (Fin 2) ℂ) (z : ℂ) : ℂ :=
  (Λ 0 0 * z + Λ 0 1) / (Λ 1 0 * z + Λ 1 1)

theorem celestial_mobius_equivariance (Λ : Matrix (Fin 2) (Fin 2) ℂ) (ξ : Fin 2 → ℂ)
    (h1 : ξ 1 ≠ 0) (h2 : (Λ *ᵥ ξ) 1 ≠ 0) :
    celestialCoord (Λ *ᵥ ξ) = mobiusAct Λ (celestialCoord ξ) := by
  unfold celestialCoord mobiusAct
  have hden : Λ 1 0 * ξ 0 + Λ 1 1 * ξ 1 ≠ 0 := by
    simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_two] using h2
  simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  field_simp [h1, hden]

def hopfMap (ξ : Fin 2 → ℂ) : Fin 3 → ℝ :=
  ![2 * (ξ 0 * star (ξ 1)).re,
    2 * (ξ 0 * star (ξ 1)).im,
    Complex.normSq (ξ 0) - Complex.normSq (ξ 1)]

theorem hopfMap_sphere_norm_and_u1_invariance (θ : ℝ) (ξ : Fin 2 → ℂ) :
    (hopfMap ξ 0) ^ 2 + (hopfMap ξ 1) ^ 2 + (hopfMap ξ 2) ^ 2 =
      (Complex.normSq (ξ 0) + Complex.normSq (ξ 1)) ^ 2 ∧
      hopfMap (fun i => Complex.exp (Complex.I * (θ : ℂ)) * ξ i) = hopfMap ξ := by
  refine ⟨?_, ?_⟩
  · unfold hopfMap
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, Matrix.cons_val_two,
      Matrix.tail_cons]
    have hreim : ((ξ 0 * star (ξ 1)).re) ^ 2 + ((ξ 0 * star (ξ 1)).im) ^ 2 =
        Complex.normSq (ξ 0) * Complex.normSq (ξ 1) := by
      rw [sq, sq, ← Complex.normSq_apply, Complex.normSq_mul, RCLike.star_def, Complex.normSq_conj]
    calc (2 * (ξ 0 * star (ξ 1)).re) ^ 2 + (2 * (ξ 0 * star (ξ 1)).im) ^ 2 +
          (Complex.normSq (ξ 0) - Complex.normSq (ξ 1)) ^ 2
        = 4 * (((ξ 0 * star (ξ 1)).re) ^ 2 + ((ξ 0 * star (ξ 1)).im) ^ 2) +
            (Complex.normSq (ξ 0) - Complex.normSq (ξ 1)) ^ 2 := by ring
      _ = (Complex.normSq (ξ 0) + Complex.normSq (ξ 1)) ^ 2 := by rw [hreim]; ring
  · have hunit : Complex.exp (Complex.I * (θ : ℂ)) *
        star (Complex.exp (Complex.I * (θ : ℂ))) = 1 := by
      rw [RCLike.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, mul_comm,
        Complex.norm_exp_ofReal_mul_I, one_pow, Complex.ofReal_one]
    have hns1 : Complex.normSq (Complex.exp (Complex.I * (θ : ℂ))) = 1 := by
      rw [Complex.normSq_eq_norm_sq, mul_comm, Complex.norm_exp_ofReal_mul_I, one_pow]
    have hprod : (Complex.exp (Complex.I * (θ : ℂ)) * ξ 0) *
        star (Complex.exp (Complex.I * (θ : ℂ)) * ξ 1) = ξ 0 * star (ξ 1) := by
      rw [star_mul]
      calc (Complex.exp (Complex.I * ↑θ) * ξ 0) *
            (star (ξ 1) * star (Complex.exp (Complex.I * ↑θ)))
          = (Complex.exp (Complex.I * ↑θ) * star (Complex.exp (Complex.I * ↑θ))) *
              (ξ 0 * star (ξ 1)) := by ring
        _ = ξ 0 * star (ξ 1) := by rw [hunit, one_mul]
    ext i
    rcases (show i = 0 ∨ i = 1 ∨ i = 2 by fin_cases i <;> simp) with rfl | rfl | rfl <;>
      simp only [hopfMap, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.tail_cons, hprod, Complex.normSq_mul, hns1, one_mul]

structure Twistor where
  ω : Fin 2 → ℂ
  π : Fin 2 → ℂ

instance : Inhabited Twistor := ⟨⟨0, 0⟩⟩

/-- Constructive non-degeneracy witness for `Twistor`. -/
def twistor_unit_witness : Twistor := ⟨![1, 0], ![0, 1]⟩

def twistorNorm (Z : Twistor) : ℝ :=
  ((star Z.ω ⬝ᵥ Z.π) + (star Z.π ⬝ᵥ Z.ω)).re

def penroseIncident (X : Matrix (Fin 2) (Fin 2) ℂ) (Z : Twistor) : Prop :=
  Z.ω = Complex.I • (X *ᵥ Z.π)

theorem penrose_realEvent_null_and_forwardTube_sign
    {XR Y : Matrix (Fin 2) (Fin 2) ℂ} (hXR : XR.IsHermitian) (hY : Y.IsHermitian)
    (Z : Twistor) :
    (penroseIncident XR Z → twistorNorm Z = 0) ∧
      (penroseIncident (XR - Complex.I • Y) Z →
        twistorNorm Z = 2 * (star Z.π ⬝ᵥ (Y *ᵥ Z.π)).re) := by
  refine ⟨fun hinc => ?_, fun hinc => ?_⟩
  · unfold twistorNorm
    rw [hinc]
    have hstar : star (Complex.I • (XR *ᵥ Z.π)) = (-Complex.I) • (star Z.π ᵥ* XR) := by
      rw [star_smul, RCLike.star_def, Complex.conj_I, Matrix.star_mulVec, hXR.eq]
    rw [hstar, smul_dotProduct, dotProduct_smul, ← Matrix.dotProduct_mulVec, smul_eq_mul,
      smul_eq_mul]
    have h0 : -Complex.I * (star Z.π ⬝ᵥ (XR *ᵥ Z.π)) +
        Complex.I * (star Z.π ⬝ᵥ (XR *ᵥ Z.π)) = 0 := by
      rw [← add_mul, neg_add_cancel, zero_mul]
    rw [h0, Complex.zero_re]
  · unfold twistorNorm
    rw [hinc]
    have hZω : Complex.I • ((XR - Complex.I • Y) *ᵥ Z.π) =
        Complex.I • (XR *ᵥ Z.π) + Y *ᵥ Z.π := by
      rw [Matrix.sub_mulVec, Matrix.smul_mulVec, smul_sub, smul_smul, Complex.I_mul_I,
        neg_one_smul, sub_neg_eq_add]
    rw [hZω, star_add, star_smul, RCLike.star_def, Complex.conj_I, Matrix.star_mulVec,
      Matrix.star_mulVec, hXR.eq, hY.eq, add_dotProduct, dotProduct_add, smul_dotProduct,
      dotProduct_smul, ← Matrix.dotProduct_mulVec, ← Matrix.dotProduct_mulVec, smul_eq_mul,
      smul_eq_mul]
    have hc : -Complex.I * (star Z.π ⬝ᵥ (XR *ᵥ Z.π)) + (star Z.π ⬝ᵥ (Y *ᵥ Z.π)) +
        (Complex.I * (star Z.π ⬝ᵥ (XR *ᵥ Z.π)) + (star Z.π ⬝ᵥ (Y *ᵥ Z.π))) =
        2 * (star Z.π ⬝ᵥ (Y *ᵥ Z.π)) := by
      calc -Complex.I * (star Z.π ⬝ᵥ (XR *ᵥ Z.π)) + (star Z.π ⬝ᵥ (Y *ᵥ Z.π)) +
            (Complex.I * (star Z.π ⬝ᵥ (XR *ᵥ Z.π)) + (star Z.π ⬝ᵥ (Y *ᵥ Z.π)))
          = (-Complex.I + Complex.I) * (star Z.π ⬝ᵥ (XR *ᵥ Z.π)) +
              ((star Z.π ⬝ᵥ (Y *ᵥ Z.π)) + (star Z.π ⬝ᵥ (Y *ᵥ Z.π))) := by
            rw [add_mul]; abel
        _ = 2 * (star Z.π ⬝ᵥ (Y *ᵥ Z.π)) := by
            rw [neg_add_cancel, zero_mul, zero_add, two_mul]
    rw [hc]
    simp [Complex.mul_re]

theorem celestial_spheres_intersect_iff_null_separated (X₁ X₂ : Matrix (Fin 2) (Fin 2) ℂ) :
    (∃ Z : Twistor, Z.π ≠ 0 ∧ penroseIncident X₁ Z ∧ penroseIncident X₂ Z) ↔
      (X₁ - X₂).det = 0 := by
  constructor
  · rintro ⟨Z, hπ, h1, h2⟩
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
    by_contra hne
    have hz0 : Z.π 0 = 0 := (mul_eq_zero.mp hdet0).resolve_left hne
    have hz1 : Z.π 1 = 0 := (mul_eq_zero.mp hdet1).resolve_left hne
    apply hπ; ext i; fin_cases i <;> simp [hz0, hz1]
  · intro hdet
    let D := X₁ - X₂
    by_cases hD0 : D 0 0 = 0 ∧ D 0 1 = 0
    · let π : Fin 2 → ℂ := if D 1 0 = 0 ∧ D 1 1 = 0 then ![1, 0] else ![-D 1 1, D 1 0]
      have hπ_ne : π ≠ 0 := by
        dsimp [π]; split_ifs with h1
        · intro h; have := congrFun h 0; simp at this
        · intro h
          have ha := congrFun h 0; have hb := congrFun h 1
          simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons,
            Pi.zero_apply, neg_eq_zero] at ha hb
          exact h1 ⟨hb, ha⟩
      have hDπ : D *ᵥ π = 0 := by
        ext i; fin_cases i
        · simp [π, Matrix.mulVec, dotProduct, Fin.sum_univ_two, hD0.1, hD0.2]
        · dsimp [π]; split_ifs with h1
          · simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, h1.1, h1.2]
          · simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]; ring
      refine ⟨⟨Complex.I • (X₁ *ᵥ π), π⟩, hπ_ne, rfl, ?_⟩
      unfold penroseIncident; dsimp
      have hX : X₁ *ᵥ π = X₂ *ᵥ π := sub_eq_zero.mp (by rwa [← Matrix.sub_mulVec])
      rw [hX]
    · let π : Fin 2 → ℂ := ![-D 0 1, D 0 0]
      have hπ_ne : π ≠ 0 := by
        intro h
        have ha := congrFun h 0; have hb := congrFun h 1
        simp only [π, Matrix.cons_val_zero, Matrix.cons_val_one,
          Pi.zero_apply, neg_eq_zero] at ha hb
        exact hD0 ⟨hb, ha⟩
      have hDπ : D *ᵥ π = 0 := by
        ext i; fin_cases i
        · simp [π, Matrix.mulVec, dotProduct, Fin.sum_univ_two]; ring
        · simp only [π, Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.cons_val_zero,
            Matrix.cons_val_one, Pi.zero_apply]
          change D 1 0 * (-D 0 1) + D 1 1 * D 0 0 = 0
          have hd2 : D 0 0 * D 1 1 - D 0 1 * D 1 0 = 0 := by
            simpa [D, Matrix.det_fin_two] using hdet
          linear_combination hd2
      refine ⟨⟨Complex.I • (X₁ *ᵥ π), π⟩, hπ_ne, rfl, ?_⟩
      unfold penroseIncident; dsimp
      have hX : X₁ *ᵥ π = X₂ *ᵥ π := sub_eq_zero.mp (by rwa [← Matrix.sub_mulVec])
      rw [hX]

def spinBracket (u v : Fin 2 → ℂ) : ℂ :=
  u 0 * v 1 - u 1 * v 0

theorem schouten_plucker_identity (a b c d : Fin 2 → ℂ) :
    spinBracket a b * spinBracket c d -
      spinBracket a c * spinBracket b d +
      spinBracket a d * spinBracket b c = 0 := by
  unfold spinBracket
  ring

def parkeTaylor4 (l1 l2 l3 l4 : Fin 2 → ℂ) : ℂ :=
  spinBracket l1 l2 ^ 4 /
    (spinBracket l1 l2 * spinBracket l2 l3 * spinBracket l3 l4 * spinBracket l4 l1)

theorem parkeTaylor4_littleGroup_helicity_scaling
    (l1 l2 l3 l4 : Fin 2 → ℂ) {t1 t3 : ℂ} (ht1 : t1 ≠ 0) (ht3 : t3 ≠ 0)
    (h12 : spinBracket l1 l2 ≠ 0) (h23 : spinBracket l2 l3 ≠ 0)
    (h34 : spinBracket l3 l4 ≠ 0) (h41 : spinBracket l4 l1 ≠ 0) :
    parkeTaylor4 (t1 • l1) l2 l3 l4 = t1 ^ 2 * parkeTaylor4 l1 l2 l3 l4 ∧
      parkeTaylor4 l1 l2 (t3 • l3) l4 = (t3 ^ 2)⁻¹ * parkeTaylor4 l1 l2 l3 l4 := by
  have hb_l : ∀ (t : ℂ) (u v : Fin 2 → ℂ), spinBracket (t • u) v = t * spinBracket u v := by
    intro t u v; unfold spinBracket; simp; ring
  have hb_r : ∀ (t : ℂ) (u v : Fin 2 → ℂ), spinBracket u (t • v) = t * spinBracket u v := by
    intro t u v; unfold spinBracket; simp; ring
  unfold parkeTaylor4
  refine ⟨?_, ?_⟩
  · rw [hb_l, hb_r]; field_simp [ht1, h12, h23, h34, h41]
  · rw [hb_r, hb_l]; field_simp [ht3, h12, h23, h34, h41]

theorem palatial_noncommutative_twistor_commutator (ħ : ℂ) {f : ℂ → ℂ} {f' z : ℂ}
    (hf : HasDerivAt f f' z) :
    HasDerivAt (fun w : ℂ => w * f w) (f z + z * f') z ∧
      ħ * ((f z + z * f') - z * f') = ħ * f z := by
  refine ⟨?_, by ring⟩
  simpa [one_mul] using (hasDerivAt_id' z).fun_mul hf

end PenroseSpinorsHopfTwistorsAndAmplituhedronNet

/-! ### Section 5: Loop Quantum Gravity Area Spectrum & LQC Big Bounce -/
section LoopQuantumGravityAreaSpectrumAndLQCBounce

def lqgAreaLink (γ lPSq j : ℝ) : ℝ :=
  8 * Real.pi * γ * lPSq * Real.sqrt (j * (j + 1))

theorem lqg_spinHalf_minimum_area_gap {γ lPSq : ℝ} (hγ : 0 < γ) (hlP : 0 < lPSq) :
    lqgAreaLink γ lPSq (1 / 2) = 4 * Real.sqrt 3 * Real.pi * γ * lPSq ∧
      0 < lqgAreaLink γ lPSq (1 / 2) := by
  unfold lqgAreaLink
  have h34 : Real.sqrt ((1 / 2 : ℝ) * (1 / 2 + 1)) = Real.sqrt 3 / 2 := by
    rw [show (1 / 2 : ℝ) * (1 / 2 + 1) = 3 / 2 ^ 2 by norm_num,
      Real.sqrt_div (by norm_num), Real.sqrt_sq (by norm_num)]
  rw [h34]
  have hpi : 0 < Real.pi := Real.pi_pos
  have hrt3 : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  refine ⟨by ring,
    mul_pos (mul_pos (mul_pos (mul_pos (by norm_num) hpi) hγ) hlP) (div_pos hrt3 (by norm_num))⟩

theorem immirzi_bekensteinHawking_calibration {lPSq : ℝ} (hlP : lPSq ≠ 0) (N : ℕ) :
    let γBH := Real.log 2 / (Real.pi * Real.sqrt 3)
    ((N : ℝ) * lqgAreaLink γBH lPSq (1 / 2)) / (4 * lPSq) = (N : ℝ) * Real.log 2 := by
  intro γBH
  have hgap : lqgAreaLink γBH lPSq (1 / 2) = 4 * Real.sqrt 3 * Real.pi * γBH * lPSq := by
    unfold lqgAreaLink
    have h34 : Real.sqrt ((1 / 2 : ℝ) * (1 / 2 + 1)) = Real.sqrt 3 / 2 := by
      rw [show (1 / 2 : ℝ) * (1 / 2 + 1) = 3 / 2 ^ 2 by norm_num,
        Real.sqrt_div (by norm_num), Real.sqrt_sq (by norm_num)]
    rw [h34]; ring
  have hpi : Real.pi ≠ 0 := Real.pi_pos.ne'
  have hrt3 : Real.sqrt 3 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
  rw [hgap]
  dsimp [γBH]
  field_simp [hlP, hpi, hrt3]

def lqcFriedmannH2 (G ρ ρc : ℝ) : ℝ :=
  (8 * Real.pi * G / 3) * ρ * (1 - ρ / ρc)

theorem lqc_big_bounce_and_max_density {G ρ ρc : ℝ} (hG : 0 < G) (hρc : 0 < ρc) :
    (lqcFriedmannH2 G ρ ρc = 0 ↔ ρ = 0 ∨ ρ = ρc) ∧
      (0 ≤ ρ ∧ ρ ≤ ρc → 0 ≤ lqcFriedmannH2 G ρ ρc) ∧
      lqcFriedmannH2 G ρ ρc ≤ lqcFriedmannH2 G (ρc / 2) ρc := by
  have hpi : 0 < Real.pi := Real.pi_pos
  have hfac : 0 < 8 * Real.pi * G / 3 :=
    div_pos (mul_pos (mul_pos (by norm_num) hpi) hG) (by norm_num)
  refine ⟨?_, ?_, ?_⟩
  · unfold lqcFriedmannH2
    rw [mul_eq_zero, mul_eq_zero]
    constructor
    · rintro ((h0 | hρ0) | h1)
      · exact absurd h0 hfac.ne'
      · exact Or.inl hρ0
      · right
        have hdiv : ρ / ρc = 1 := (sub_eq_zero.mp h1).symm
        exact (div_eq_one_iff_eq hρc.ne').mp hdiv
    · rintro (rfl | rfl)
      · left; right; rfl
      · right; rw [div_self hρc.ne', sub_self]
  · rintro ⟨h0, hle⟩
    unfold lqcFriedmannH2
    have hdiv : ρ / ρc ≤ 1 := (div_le_one hρc).mpr hle
    exact mul_nonneg (mul_nonneg hfac.le h0) (sub_nonneg.mpr hdiv)
  · have hdiff : lqcFriedmannH2 G (ρc / 2) ρc - lqcFriedmannH2 G ρ ρc =
        (8 * Real.pi * G / (3 * ρc)) * (ρ - ρc / 2) ^ 2 := by
      unfold lqcFriedmannH2
      field_simp [hρc.ne']
      ring
    have hnn : 0 ≤ (8 * Real.pi * G / (3 * ρc)) * (ρ - ρc / 2) ^ 2 := by positivity
    linarith

end LoopQuantumGravityAreaSpectrumAndLQCBounce

/-! ### Section 6: Elementary Asano–Ruelle Contraction, Cayley Bridge & LogCFT Shear -/
section SymmetricAsanoContractionCayleyAndLogCFTShear

theorem exists_elementary_complex_sqrt (z : ℂ) : ∃ w : ℂ, w ^ 2 = z := by
  let x : ℝ := z.re
  let y : ℝ := z.im
  let r : ℝ := Real.sqrt (x ^ 2 + y ^ 2)
  have hrx : |x| ≤ r := by
    rw [← Real.sqrt_sq_eq_abs]
    exact Real.sqrt_le_sqrt (by linarith [sq_nonneg y])
  have hpos_p : 0 ≤ (r + x) / 2 := by linarith [(abs_le.mp hrx).1]
  have hpos_m : 0 ≤ (r - x) / 2 := by linarith [(abs_le.mp hrx).2]
  let a : ℝ := Real.sqrt ((r + x) / 2)
  let sgn : ℝ := if 0 ≤ y then 1 else -1
  let b : ℝ := sgn * Real.sqrt ((r - x) / 2)
  have hsgn2 : sgn ^ 2 = 1 := by
    dsimp [sgn]; split_ifs <;> norm_num
  have hr2 : r ^ 2 = x ^ 2 + y ^ 2 := Real.sq_sqrt (by positivity)
  have hab_diff : a ^ 2 - b ^ 2 = x := by
    dsimp [a, b]
    rw [mul_pow, hsgn2, one_mul, Real.sq_sqrt hpos_p, Real.sq_sqrt hpos_m]
    ring
  have hab_prod : 2 * a * b = y := by
    have hmul : Real.sqrt ((r + x) / 2) * Real.sqrt ((r - x) / 2) = |y| / 2 := by
      rw [← Real.sqrt_mul hpos_p,
        show ((r + x) / 2) * ((r - x) / 2) = (r ^ 2 - x ^ 2) / 2 ^ 2 by ring,
        hr2, add_sub_cancel_left, Real.sqrt_div (sq_nonneg y), Real.sqrt_sq_eq_abs,
        Real.sqrt_sq (by norm_num)]
    calc 2 * a * b = sgn * (2 * (Real.sqrt ((r + x) / 2) * Real.sqrt ((r - x) / 2))) := by
          dsimp [a, b]; ring
      _ = sgn * |y| := by rw [hmul]; ring
      _ = y := by
          dsimp [sgn]
          split_ifs with hy
          · rw [abs_of_nonneg hy, one_mul]
          · rw [abs_of_neg (lt_of_not_ge hy)]; ring
  refine ⟨(a : ℂ) + Complex.I * (b : ℂ), ?_⟩
  apply Complex.ext
  · rw [sq]; simp [Complex.mul_re]; linarith
  · rw [sq]; simp [Complex.mul_im]; linarith

theorem ruelle_asano_contraction_exterior {a b c d : ℂ}
    (hfree : ∀ z₁ z₂ : ℂ, 1 < ‖z₁‖ → 1 < ‖z₂‖ → a + b * z₁ + c * z₂ + d * z₁ * z₂ ≠ 0)
    (hnondeg : d = 0 → a ≠ 0) :
    ∀ ζ : ℂ, 1 < ‖ζ‖ → a + d * ζ ≠ 0 := by
  intro ζ hζ hzero
  by_cases hd : d = 0
  · subst hd; simp only [zero_mul, add_zero] at hzero; exact hnondeg rfl hzero
  · obtain ⟨s, hs⟩ := exists_elementary_complex_sqrt ((b + c) ^ 2 - 4 * a * d)
    let r₁ : ℂ := (-(b + c) + s) / (2 * d)
    let r₂ : ℂ := (-(b + c) - s) / (2 * d)
    have hprod : r₁ * r₂ = a / d := by
      dsimp [r₁, r₂]
      have hnum : (-(b + c) + s) * (-(b + c) - s) = 4 * a * d := by
        calc (-(b + c) + s) * (-(b + c) - s) = (b + c) ^ 2 - s ^ 2 := by ring
          _ = 4 * a * d := by rw [hs]; ring
      field_simp [hd]
      linear_combination hnum
    have hnorm_prod : ‖r₁‖ * ‖r₂‖ = ‖ζ‖ := by
      have hdiv : a / d = -ζ := by rw [div_eq_iff hd]; linear_combination hzero
      rw [← norm_mul, hprod, hdiv, norm_neg]
    have hgt : 1 < ‖r₁‖ ∨ 1 < ‖r₂‖ := by
      by_contra hle
      push Not at hle
      have hm : ‖r₁‖ * ‖r₂‖ ≤ 1 * 1 :=
        mul_le_mul hle.1 hle.2 (norm_nonneg _) (by norm_num)
      linarith
    rcases hgt with h1 | h2
    · apply hfree r₁ r₁ h1 h1
      dsimp [r₁]; field_simp [hd]; linear_combination hs
    · apply hfree r₂ r₂ h2 h2
      dsimp [r₂]; field_simp [hd]; linear_combination hs

theorem ferromagnetic_quadratic_roots_unitCircle {u : ℝ} (hu : |u| ≤ 1)
    {z : ℂ} (hroot : 1 + 2 * (u : ℂ) * z + z ^ 2 = 0) :
    ‖z‖ = 1 := by
  have hu2 : 0 ≤ 1 - u ^ 2 := by
    have h1 : u ^ 2 ≤ 1 ^ 2 := sq_le_sq.mpr (by rw [abs_one]; exact hu)
    linarith
  let t : ℝ := Real.sqrt (1 - u ^ 2)
  have ht2 : t ^ 2 = 1 - u ^ 2 := Real.sq_sqrt hu2
  have hfac : (z - (-(u : ℂ) + Complex.I * (t : ℂ))) *
      (z - (-(u : ℂ) - Complex.I * (t : ℂ))) = 0 := by
    have hid : (z - (-(u : ℂ) + Complex.I * (t : ℂ))) *
        (z - (-(u : ℂ) - Complex.I * (t : ℂ))) =
        1 + 2 * (u : ℂ) * z + z ^ 2 := by
      have htC : (t : ℂ) ^ 2 = 1 - (u : ℂ) ^ 2 := by exact_mod_cast ht2
      calc (z - (-(u : ℂ) + Complex.I * (t : ℂ))) *
            (z - (-(u : ℂ) - Complex.I * (t : ℂ)))
          = (z + (u : ℂ)) ^ 2 - Complex.I ^ 2 * (t : ℂ) ^ 2 := by ring
        _ = 1 + 2 * (u : ℂ) * z + z ^ 2 := by rw [Complex.I_sq, htC]; ring
    rw [hid, hroot]
  rcases mul_eq_zero.mp hfac with h1 | h2
  · have hz : z = -(u : ℂ) + Complex.I * (t : ℂ) := sub_eq_zero.mp h1
    have hns : Complex.normSq z = 1 := by
      rw [hz]; simp only [Complex.normSq_apply, Complex.add_re, Complex.neg_re,
        Complex.ofReal_re, Complex.mul_re, Complex.I_re, Complex.I_im, Complex.ofReal_im,
        Complex.add_im, Complex.neg_im, Complex.mul_im]
      linarith [ht2]
    rw [Complex.normSq_eq_norm_sq] at hns
    nlinarith [norm_nonneg z]
  · have hz : z = -(u : ℂ) - Complex.I * (t : ℂ) := sub_eq_zero.mp h2
    have hns : Complex.normSq z = 1 := by
      rw [hz]; simp only [Complex.normSq_apply, Complex.sub_re, Complex.neg_re,
        Complex.ofReal_re, Complex.mul_re, Complex.I_re, Complex.I_im, Complex.ofReal_im,
        Complex.sub_im, Complex.neg_im, Complex.mul_im]
      linarith [ht2]
    rw [Complex.normSq_eq_norm_sq] at hns
    nlinarith [norm_nonneg z]

theorem cayley_criticalLine_iff {s : ℂ} (hs : s ≠ 1) :
    ‖s / (1 - s)‖ = 1 ↔ s.re = 1 / 2 := by
  have h1s : 1 - s ≠ 0 := sub_ne_zero.mpr hs.symm
  have hden : 0 < ‖1 - s‖ := norm_pos_iff.mpr h1s
  have hdiff : Complex.normSq s - Complex.normSq (1 - s) = 2 * s.re - 1 := by
    simp only [Complex.normSq_apply, Complex.sub_re, Complex.sub_im, Complex.one_re,
      Complex.one_im]
    ring
  rw [norm_div, div_eq_one_iff_eq hden.ne']
  constructor
  · intro heq
    have hsq : ‖s‖ ^ 2 = ‖1 - s‖ ^ 2 := by rw [heq]
    rw [← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq] at hsq
    linarith
  · intro hre
    have hsq : ‖s‖ ^ 2 = ‖1 - s‖ ^ 2 := by
      rw [← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq]
      linarith
    nlinarith [norm_nonneg s, norm_nonneg (1 - s)]

def logJordanCell : Matrix (Fin 2) (Fin 2) ℂ :=
  !![0, 1; 0, 0]

def unipotentKMSFlow (t : ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  1 + t • logJordanCell

def shearReadoutProbe : Matrix (Fin 2) (Fin 2) ℂ :=
  !![0, 0; 1, 0]

section JordanExpSection

attribute [local instance] Matrix.linftyOpNormedRing Matrix.linftyOpNormedAlgebra

theorem logCFT_unipotent_kms_shear_flow (t₁ t₂ : ℂ) :
    logJordanCell * logJordanCell = 0 ∧
      NormedSpace.exp (t₁ • logJordanCell) = unipotentKMSFlow t₁ ∧
      unipotentKMSFlow (t₁ + t₂) = unipotentKMSFlow t₁ * unipotentKMSFlow t₂ ∧
      (shearReadoutProbe * unipotentKMSFlow t₁).trace = t₁ := by
  have hN2 : logJordanCell * logJordanCell = 0 := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [logJordanCell, Matrix.mul_apply, Fin.sum_univ_two]
  have hexp : NormedSpace.exp (t₁ • logJordanCell) = unipotentKMSFlow t₁ := by
    have htsum : NormedSpace.exp (t₁ • logJordanCell) =
        ∑' n : ℕ, ((Nat.factorial n : ℂ)⁻¹) • (t₁ • logJordanCell) ^ n :=
      congrFun (NormedSpace.exp_eq_tsum ℂ) (t₁ • logJordanCell)
    have hsq : (t₁ • logJordanCell) ^ 2 = 0 := by
      rw [sq, Matrix.smul_mul, Matrix.mul_smul, hN2, smul_zero, smul_zero]
    have hzero : ∀ n : ℕ, n ∉ Finset.range 2 →
        ((Nat.factorial n : ℂ)⁻¹) • (t₁ • logJordanCell) ^ n = 0 := by
      intro n hn
      have hge : 2 ≤ n := by simp only [Finset.mem_range, not_lt] at hn; exact hn
      have hpow : (t₁ • logJordanCell) ^ n = 0 := by
        rw [← Nat.add_sub_cancel' hge, pow_add, hsq, Matrix.zero_mul]
      rw [hpow, smul_zero]
    rw [htsum, tsum_eq_sum hzero, Finset.sum_range_succ, Finset.sum_range_one]
    simp [unipotentKMSFlow]
  have hgrp : unipotentKMSFlow (t₁ + t₂) = unipotentKMSFlow t₁ * unipotentKMSFlow t₂ := by
    unfold unipotentKMSFlow
    rw [Matrix.add_mul, Matrix.mul_add, Matrix.mul_add, Matrix.one_mul, Matrix.mul_one,
      Matrix.smul_mul, Matrix.mul_smul, Matrix.mul_smul, hN2, smul_zero, smul_zero,
      add_zero, add_smul]
    simp [add_assoc, add_comm]
  have hshear : (shearReadoutProbe * unipotentKMSFlow t₁).trace = t₁ := by
    unfold shearReadoutProbe unipotentKMSFlow logJordanCell
    simp [Matrix.trace, Matrix.diag, Matrix.mul_apply, Fin.sum_univ_two]
  exact ⟨hN2, hexp, hgrp, hshear⟩

end JordanExpSection

end SymmetricAsanoContractionCayleyAndLogCFTShear

end InfoGeometry.Topology.PlabicTwistedSpinTensorNet
