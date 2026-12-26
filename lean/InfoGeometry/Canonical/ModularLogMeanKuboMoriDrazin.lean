/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/

import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.Hermitian
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NoncommRing
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

set_option autoImplicit false

noncomputable section

namespace InfoGeometry.Canonical.ModularLogMeanKuboMoriDrazin

open Matrix MeasureTheory

theorem modular_kubo_mori_noncomm_witness :
    ∃ A B : Matrix (Fin 2) (Fin 2) ℂ, A * B ≠ B * A := by
  let A : Matrix (Fin 2) (Fin 2) ℂ := !![0, 1; 0, 0]
  let B : Matrix (Fin 2) (Fin 2) ℂ := !![1, 0; 0, 0]
  refine ⟨A, B, ?_⟩
  intro h
  have h01 := congr_fun (congr_fun h 0) 1
  simp [A, B] at h01

section ModularLogarithmicMean

def logMean (a b : ℝ) : ℝ :=
  ∫ t in (0 : ℝ)..1, a ^ t * b ^ (1 - t)

def logMeanRatio (δ : ℝ) : ℝ :=
  if δ = 1 then 1 else (δ - 1) / Real.log δ

theorem logMean_eq_self {a : ℝ} (ha : 0 < a) :
    logMean a a = a := by
  unfold logMean
  have hfun : ∀ t : ℝ, a ^ t * a ^ (1 - t) = a := fun t => by
    rw [← Real.rpow_add ha, add_sub_cancel, Real.rpow_one]
  simp_rw [hfun]
  simp [intervalIntegral.integral_const]

theorem logMean_pos {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    0 < logMean a b := by
  unfold logMean
  have hcont : Continuous (fun t : ℝ => a ^ t * b ^ (1 - t)) := by
    have hfun : (fun t : ℝ => a ^ t * b ^ (1 - t)) =
        fun t => Real.exp (t * Real.log a) * Real.exp ((1 - t) * Real.log b) :=
      funext fun t => by
        rw [Real.rpow_def_of_pos ha, Real.rpow_def_of_pos hb,
          mul_comm (Real.log a) t, mul_comm (Real.log b) (1 - t)]
    rw [hfun]
    exact (Real.continuous_exp.comp (continuous_id.mul continuous_const)).mul
      (Real.continuous_exp.comp ((continuous_const.sub continuous_id).mul continuous_const))
  have hmin : 0 < min a b := lt_min ha hb
  have hle : ∀ t ∈ Set.Icc (0 : ℝ) 1, min a b ≤ a ^ t * b ^ (1 - t) := by
    intro t ht
    have hm_le_a : min a b ≤ a := min_le_left a b
    have hm_le_b : min a b ≤ b := min_le_right a b
    have ht0 : 0 ≤ t := ht.1
    have ht1 : 0 ≤ 1 - t := sub_nonneg.mpr ht.2
    have hpa : (min a b) ^ t ≤ a ^ t := Real.rpow_le_rpow hmin.le hm_le_a ht0
    have hpb : (min a b) ^ (1 - t) ≤ b ^ (1 - t) := Real.rpow_le_rpow hmin.le hm_le_b ht1
    calc min a b
        = (min a b) ^ (t + (1 - t)) := by rw [add_sub_cancel, Real.rpow_one]
      _ = (min a b) ^ t * (min a b) ^ (1 - t) := Real.rpow_add hmin t (1 - t)
      _ ≤ a ^ t * b ^ (1 - t) :=
            mul_le_mul hpa hpb (Real.rpow_nonneg hmin.le _) (Real.rpow_nonneg ha.le _)
  have hint := intervalIntegral.integral_mono_on (μ := volume) (by norm_num : (0 : ℝ) ≤ 1)
    intervalIntegrable_const (hcont.intervalIntegrable 0 1) hle
  simp only [intervalIntegral.integral_const, sub_zero, one_smul] at hint
  exact lt_of_lt_of_le hmin hint

theorem logMean_eq_div_sub_log {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (hne : a ≠ b) :
    logMean a b = (a - b) / (Real.log a - Real.log b) := by
  unfold logMean
  let c : ℝ := Real.log a - Real.log b
  have hc : c ≠ 0 := sub_ne_zero.mpr (fun h => hne (Real.log_injOn_pos ha hb h))
  have hfun : ∀ t : ℝ, a ^ t * b ^ (1 - t) = b * Real.exp (t * c) := by
    intro t
    rw [Real.rpow_def_of_pos ha, Real.rpow_def_of_pos hb]
    have hexp : b = Real.exp (Real.log b) := (Real.exp_log hb).symm
    conv_rhs => rw [hexp]
    rw [← Real.exp_add, ← Real.exp_add]
    congr 1
    dsimp [c]
    ring
  simp_rw [hfun]
  have hderiv : ∀ t : ℝ,
      HasDerivAt (fun x : ℝ => (b / c) * Real.exp (x * c)) (b * Real.exp (t * c)) t := by
    intro t
    have hl : HasDerivAt (fun x : ℝ => x * c) c t := by
      simpa using (hasDerivAt_id t).mul_const c
    have he := (hl.exp).const_mul (b / c)
    convert he using 1
    field_simp [hc]
  have hcont : Continuous (fun t : ℝ => b * Real.exp (t * c)) :=
    continuous_const.mul (Real.continuous_exp.comp (continuous_id.mul continuous_const))
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hderiv t)
    (hcont.intervalIntegrable _ _)]
  have hexp1 : Real.exp (1 * c) = a / b := by
    rw [one_mul]
    dsimp [c]
    rw [Real.exp_sub, Real.exp_log ha, Real.exp_log hb]
  rw [hexp1, zero_mul, Real.exp_zero, mul_one]
  dsimp [c]
  field_simp [hb.ne', hc]

theorem logMean_eq_modular_ratio {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    logMean a b = b * logMeanRatio (a / b) := by
  by_cases hab : a = b
  · subst hab
    rw [logMean_eq_self ha, div_self ha.ne', logMeanRatio, if_pos rfl, mul_one]
  · have hdiv1 : a / b ≠ 1 := fun h => hab (eq_of_div_eq_one h)
    rw [logMean_eq_div_sub_log ha hb hab, logMeanRatio, if_neg hdiv1,
      Real.log_div ha.ne' hb.ne']
    field_simp [hb.ne', sub_ne_zero.mpr (fun h => hab (Real.log_injOn_pos ha hb h))]

theorem tendsto_logMeanRatio_one :
    Filter.Tendsto logMeanRatio (nhdsWithin 1 {1}ᶜ) (nhds 1) := by
  have hlog : HasDerivAt Real.log 1 1 := by
    simpa using Real.hasDerivAt_log one_ne_zero
  have hslope : Filter.Tendsto (fun δ : ℝ => (Real.log δ - Real.log 1) / (δ - 1))
      (nhdsWithin 1 {1}ᶜ) (nhds 1) := by
    have hfun : (fun δ : ℝ => (Real.log δ - Real.log 1) / (δ - 1)) = slope Real.log 1 := by
      ext δ; simp [slope_def_field, div_eq_inv_mul]
    rw [hfun]
    exact hasDerivAt_iff_tendsto_slope.mp hlog
  have hinv : Filter.Tendsto (fun δ : ℝ => ((Real.log δ - Real.log 1) / (δ - 1))⁻¹)
      (nhdsWithin 1 {1}ᶜ) (nhds (1 : ℝ)⁻¹) :=
    hslope.inv₀ one_ne_zero
  rw [inv_one] at hinv
  refine hinv.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with δ hδ
  have hne : δ ≠ 1 := hδ
  simp [logMeanRatio, hne, Real.log_one]

end ModularLogarithmicMean

section KuboMoriSusceptibilityAndPositivity

def kuboMoriDiag {n : ℕ} (d : Fin n → ℝ) (X : Matrix (Fin n) (Fin n) ℂ) :
    Matrix (Fin n) (Fin n) ℂ :=
  Matrix.of fun i j => (logMean (d i) (d j) : ℂ) * X i j

theorem kuboMoriDiag_commuting_limit {n : ℕ} {a : ℝ} (ha : 0 < a)
    (X : Matrix (Fin n) (Fin n) ℂ) :
    kuboMoriDiag (fun _ => a) X = (a : ℂ) • X := by
  ext i j
  simp [kuboMoriDiag, logMean_eq_self ha]

theorem kuboMoriDiag_pos_form {n : ℕ} (d : Fin n → ℝ) (hd : ∀ i, 0 < d i)
    {X : Matrix (Fin n) (Fin n) ℂ} (hX : X ≠ 0) :
    0 < ((Xᴴ * kuboMoriDiag d X).trace).re := by
  have htrace : ((Xᴴ * kuboMoriDiag d X).trace).re =
      ∑ i : Fin n, ∑ j : Fin n, logMean (d i) (d j) * Complex.normSq (X i j) := by
    simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.conjTranspose_apply,
      kuboMoriDiag, Matrix.of_apply, Complex.re_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => ?_
    refine Finset.sum_congr rfl fun j _ => ?_
    have hmul : star (X i j) * ((logMean (d i) (d j) : ℂ) * X i j) =
        (logMean (d i) (d j) : ℂ) * (X i j * star (X i j)) := by ring
    rw [hmul, Complex.star_def, Complex.mul_conj, ← Complex.ofReal_mul, Complex.ofReal_re]
  rw [htrace]
  have hne : ∃ i₀ j₀ : Fin n, X i₀ j₀ ≠ 0 := by
    by_contra hall
    push_neg at hall
    apply hX
    ext i j
    exact hall i j
  obtain ⟨i₀, j₀, hij⟩ := hne
  have hterm_pos : 0 < logMean (d i₀) (d j₀) * Complex.normSq (X i₀ j₀) :=
    mul_pos (logMean_pos (hd i₀) (hd j₀)) (Complex.normSq_pos.mpr hij)
  have hnn : ∀ i j : Fin n, 0 ≤ logMean (d i) (d j) * Complex.normSq (X i j) := fun i j =>
    mul_nonneg (logMean_pos (hd i) (hd j)).le (Complex.normSq_nonneg _)
  have hrow_pos : 0 < ∑ j : Fin n, logMean (d i₀) (d j) * Complex.normSq (X i₀ j) :=
    lt_of_lt_of_le hterm_pos
      (Finset.single_le_sum (fun j _ => hnn i₀ j) (Finset.mem_univ j₀))
  exact lt_of_lt_of_le hrow_pos
    (Finset.single_le_sum (fun i _ => Finset.sum_nonneg fun j _ => hnn i j) (Finset.mem_univ i₀))

def kuboMoriUnitary {n : ℕ} (U : Matrix (Fin n) (Fin n) ℂ) (d : Fin n → ℝ)
    (Y : Matrix (Fin n) (Fin n) ℂ) : Matrix (Fin n) (Fin n) ℂ :=
  U * kuboMoriDiag d (Uᴴ * Y * U) * Uᴴ

theorem kuboMoriUnitary_equivariant {n : ℕ} (U : Matrix (Fin n) (Fin n) ℂ)
    (hU : Uᴴ * U = 1) (d : Fin n → ℝ) (X : Matrix (Fin n) (Fin n) ℂ) :
    kuboMoriUnitary U d (U * X * Uᴴ) = U * kuboMoriDiag d X * Uᴴ := by
  unfold kuboMoriUnitary
  have hconj : Uᴴ * (U * X * Uᴴ) * U = X := by
    calc Uᴴ * (U * X * Uᴴ) * U
        = (Uᴴ * U) * X * (Uᴴ * U) := by simp only [Matrix.mul_assoc]
      _ = 1 * X * 1 := by rw [hU]
      _ = X := by simp
  rw [hconj]

end KuboMoriSusceptibilityAndPositivity

section DrazinPeirceCurvatureAndGradedTransport

def peirceCurvature {n : ℕ} (P A B : Matrix (Fin n) (Fin n) ℂ) :
    Matrix (Fin n) (Fin n) ℂ :=
  let Q : Matrix (Fin n) (Fin n) ℂ := 1 - P
  P * B * Q * A * P - P * A * Q * B * P

theorem peirceCurvature_eq_projected_commutator {n : ℕ}
    (P A B : Matrix (Fin n) (Fin n) ℂ) (hP : P * P = P) :
    peirceCurvature P A B =
      P * ((A * P - P * A) * (B * P - P * B) -
        (B * P - P * B) * (A * P - P * A)) * P := by
  unfold peirceCurvature
  have hQ : (1 - P) * (1 - P) = 1 - P := by
    simp only [mul_sub, sub_mul, one_mul, mul_one, hP]
    abel
  have hL : ∀ X : Matrix (Fin n) (Fin n) ℂ, P * (X * P - P * X) = -(P * X * (1 - P)) := fun X => by
    simp only [mul_sub, sub_mul, mul_one, ← mul_assoc, hP]
    abel
  have hR : ∀ Y : Matrix (Fin n) (Fin n) ℂ, (Y * P - P * Y) * P = (1 - P) * Y * P := fun Y => by
    simp only [sub_mul, mul_sub, one_mul, mul_assoc, hP]
  have hterm : ∀ X Y : Matrix (Fin n) (Fin n) ℂ,
      P * ((X * P - P * X) * (Y * P - P * Y)) * P =
        -(P * X * (1 - P) * Y * P) := fun X Y => by
    calc P * ((X * P - P * X) * (Y * P - P * Y)) * P
        = (P * (X * P - P * X)) * ((Y * P - P * Y) * P) := by simp only [Matrix.mul_assoc]
      _ = (-(P * X * (1 - P))) * ((1 - P) * Y * P) := by rw [hL X, hR Y]
      _ = -(P * X * ((1 - P) * (1 - P)) * Y * P) := by
            simp only [Matrix.neg_mul, Matrix.mul_assoc]
      _ = -(P * X * (1 - P) * Y * P) := by rw [hQ]
  rw [Matrix.mul_sub, Matrix.sub_mul, hterm A B, hterm B A]
  abel

theorem kuboMoriDiag_preserves_peirce_block {n : ℕ} (d : Fin n → ℝ)
    (S : Set (Fin n)) [DecidablePred (· ∈ S)] (X : Matrix (Fin n) (Fin n) ℂ) :
    let P : Matrix (Fin n) (Fin n) ℂ := Matrix.diagonal fun i => if i ∈ S then 1 else 0
    kuboMoriDiag d (P * X * P) = P * kuboMoriDiag d X * P := by
  intro P
  ext i j
  by_cases hi : i ∈ S <;> by_cases hj : j ∈ S <;>
    simp [kuboMoriDiag, P, Matrix.diagonal_mul, Matrix.mul_diagonal, hi, hj]

theorem graded_peirce_curvature_supertrace {n₀ n₁ : ℕ}
    (P₀ A₀ B₀ : Matrix (Fin n₀) (Fin n₀) ℂ) (hP₀ : P₀ * P₀ = P₀)
    (P₁ A₁ B₁ : Matrix (Fin n₁) (Fin n₁) ℂ) (hP₁ : P₁ * P₁ = P₁) :
    (peirceCurvature P₀ A₀ B₀).trace - (peirceCurvature P₁ A₁ B₁).trace =
      ((1 - P₀) * A₀ * P₀ * B₀ - (1 - P₀) * B₀ * P₀ * A₀).trace -
        ((1 - P₁) * A₁ * P₁ * B₁ - (1 - P₁) * B₁ * P₁ * A₁).trace := by
  have htr : ∀ {m : ℕ} (P A B : Matrix (Fin m) (Fin m) ℂ), P * P = P →
      (peirceCurvature P A B).trace =
        ((1 - P) * A * P * B - (1 - P) * B * P * A).trace := by
    intro m P A B hP
    unfold peirceCurvature
    rw [Matrix.trace_sub, Matrix.trace_sub]
    have hcyc : ∀ X Y : Matrix (Fin m) (Fin m) ℂ,
        (P * X * (1 - P) * Y * P).trace = ((1 - P) * Y * P * X).trace := by
      intro X Y
      calc (P * X * (1 - P) * Y * P).trace
          = (P * (X * ((1 - P) * Y * P))).trace := by simp only [Matrix.mul_assoc]
        _ = ((X * ((1 - P) * Y * P)) * P).trace := Matrix.trace_mul_comm _ _
        _ = (X * ((1 - P) * Y * (P * P))).trace := by simp only [Matrix.mul_assoc]
        _ = (X * ((1 - P) * Y * P)).trace := by rw [hP]
        _ = (((1 - P) * Y * P) * X).trace := Matrix.trace_mul_comm _ _
        _ = ((1 - P) * Y * P * X).trace := by simp only [Matrix.mul_assoc]
    rw [hcyc B A, hcyc A B]
  rw [htr P₀ A₀ B₀ hP₀, htr P₁ A₁ B₁ hP₁]

end DrazinPeirceCurvatureAndGradedTransport

end InfoGeometry.Canonical.ModularLogMeanKuboMoriDrazin
