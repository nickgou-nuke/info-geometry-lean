/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import Mathlib.Tactic
import InfoGeometry.Physics.HestenesKreinOperatorCalculus
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Operator Root, Exponential, and Infinitesimal Commutator Limits

Establishes the real Banach-algebra limit formulas reconstructing exponentials,
logarithms, commutators, and lifted phase paths from discrete `n`-th steps:

1. `tendsto_nat_mul_rpow_inv_sub_one`: `n * (x ^ (1 / n) - 1) → log x` for `0 < x`.
2. `tendsto_nat_mul_exp_div_sub_one`: `n • (exp (a / n) - 1) → a`.
3. `tendsto_sq_mul_exp_commutator`:
   `n^2 • (exp (a / n) * exp (b / n) - exp (b / n) * exp (a / n)) → a * b - b * a`.
4. `phase_recovered`: for `I^2 = -1`, `S n = exp ((2π / n) • I)` satisfies
   `S n ^ n = 1` (`n ≠ 0`) and `n • (S n - 1) → 2π • I`, contrasting with the
   constant root `R n = 1` whose generator limit is `0`.
-/

noncomputable section

namespace InfoGeometry.Analysis.OperatorRootLimits

open Filter Topology

section BanachExpLimits

variable {A : Type*} [NormedRing A] [NormedAlgebra ℝ A] [CompleteSpace A]

local instance : NormedAlgebra ℚ A :=
  NormedAlgebra.restrictScalars ℚ ℝ A

private theorem real_exp_hasSum (r : ℝ) :
    HasSum (fun k : ℕ => (Nat.factorial k : ℝ)⁻¹ * r ^ k) (Real.exp r) := by
  have h := NormedSpace.exp_series_hasSum_exp' (𝕂 := ℝ) (𝔸 := ℝ) r
  rw [← Real.exp_eq_exp_ℝ] at h
  simpa [smul_eq_mul] using h

private theorem norm_le_of_hasSum_norm_le {B : Type*} [NormedAddCommGroup B]
    {f : ℕ → B} {g : ℕ → ℝ} {s : B} {t : ℝ}
    (hf : HasSum f s) (hg : HasSum g t) (hfg : ∀ k, ‖f k‖ ≤ g k) :
    ‖s‖ ≤ t := by
  have hsum_norm : Summable fun k => ‖f k‖ :=
    Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hfg hg.summable
  calc
    ‖s‖ = ‖∑' k, f k‖ := by rw [hf.tsum_eq]
    _ ≤ ∑' k, ‖f k‖ := norm_tsum_le_tsum_norm hsum_norm
    _ ≤ ∑' k, g k := hsum_norm.tsum_le_tsum hfg hg.summable
    _ = t := hg.tsum_eq

/-- First-order remainder bound for the exponential in any real Banach algebra. -/
theorem norm_exp_sub_one_sub_self_le (x : A) :
    ‖NormedSpace.exp x - (1 + x)‖ ≤ ‖x‖ ^ 2 * Real.exp ‖x‖ := by
  have hsum0 : HasSum (fun n : ℕ => ((Nat.factorial n : ℝ)⁻¹ • x ^ n)) (NormedSpace.exp x) :=
    NormedSpace.exp_series_hasSum_exp' (𝕂 := ℝ) x
  have hsum2 : HasSum (fun k : ℕ => ((Nat.factorial (k + 2) : ℝ)⁻¹ • x ^ (k + 2)))
      (NormedSpace.exp x - (1 + x)) := by
    have hshift := (hasSum_nat_add_iff' 2).mpr hsum0
    convert hshift using 1
    simp [Finset.sum_range_succ]
  have hbound_sum : HasSum (fun k : ℕ => ‖x‖ ^ 2 * ((Nat.factorial k : ℝ)⁻¹ * ‖x‖ ^ k))
      (‖x‖ ^ 2 * Real.exp ‖x‖) :=
    (real_exp_hasSum ‖x‖).mul_left (‖x‖ ^ 2)
  refine norm_le_of_hasSum_norm_le hsum2 hbound_sum fun k => ?_
  rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  have hpow : ‖x ^ (k + 2)‖ ≤ ‖x‖ ^ (k + 2) := norm_pow_le' x (by omega)
  have hfac : (Nat.factorial k : ℝ) ≤ (Nat.factorial (k + 2) : ℝ) := by
    exact_mod_cast Nat.factorial_le (by omega)
  have hfac_inv : ((Nat.factorial (k + 2) : ℝ)⁻¹) ≤ (Nat.factorial k : ℝ)⁻¹ :=
    inv_anti₀ (by positivity) hfac
  calc
    (Nat.factorial (k + 2) : ℝ)⁻¹ * ‖x ^ (k + 2)‖
        ≤ (Nat.factorial k : ℝ)⁻¹ * ‖x‖ ^ (k + 2) :=
      mul_le_mul hfac_inv hpow (norm_nonneg _) (by positivity)
    _ = ‖x‖ ^ 2 * ((Nat.factorial k : ℝ)⁻¹ * ‖x‖ ^ k) := by
      rw [pow_add, mul_comm (‖x‖ ^ k) (‖x‖ ^ 2)]; ring

/-- Second-order remainder bound for the exponential in any real Banach algebra. -/
theorem norm_exp_sub_quad_le (x : A) :
    ‖NormedSpace.exp x - (1 + x + (2 : ℝ)⁻¹ • x ^ 2)‖ ≤ ‖x‖ ^ 3 * Real.exp ‖x‖ := by
  have hsum0 : HasSum (fun n : ℕ => ((Nat.factorial n : ℝ)⁻¹ • x ^ n)) (NormedSpace.exp x) :=
    NormedSpace.exp_series_hasSum_exp' (𝕂 := ℝ) x
  have hsum3 : HasSum (fun k : ℕ => ((Nat.factorial (k + 3) : ℝ)⁻¹ • x ^ (k + 3)))
      (NormedSpace.exp x - (1 + x + (2 : ℝ)⁻¹ • x ^ 2)) := by
    have hshift := (hasSum_nat_add_iff' 3).mpr hsum0
    convert hshift using 1
    simp [Finset.sum_range_succ, Nat.factorial, add_assoc]
  have hbound_sum : HasSum (fun k : ℕ => ‖x‖ ^ 3 * ((Nat.factorial k : ℝ)⁻¹ * ‖x‖ ^ k))
      (‖x‖ ^ 3 * Real.exp ‖x‖) :=
    (real_exp_hasSum ‖x‖).mul_left (‖x‖ ^ 3)
  refine norm_le_of_hasSum_norm_le hsum3 hbound_sum fun k => ?_
  rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  have hpow : ‖x ^ (k + 3)‖ ≤ ‖x‖ ^ (k + 3) := norm_pow_le' x (by omega)
  have hfac : (Nat.factorial k : ℝ) ≤ (Nat.factorial (k + 3) : ℝ) := by
    exact_mod_cast Nat.factorial_le (by omega)
  have hfac_inv : ((Nat.factorial (k + 3) : ℝ)⁻¹) ≤ (Nat.factorial k : ℝ)⁻¹ :=
    inv_anti₀ (by positivity) hfac
  calc
    (Nat.factorial (k + 3) : ℝ)⁻¹ * ‖x ^ (k + 3)‖
        ≤ (Nat.factorial k : ℝ)⁻¹ * ‖x‖ ^ (k + 3) :=
      mul_le_mul hfac_inv hpow (norm_nonneg _) (by positivity)
    _ = ‖x‖ ^ 3 * ((Nat.factorial k : ℝ)⁻¹ * ‖x‖ ^ k) := by
      rw [pow_add, mul_comm (‖x‖ ^ k) (‖x‖ ^ 3)]; ring

/-- Discrete root logarithm in any real Banach algebra: `n • (exp (a / n) - 1) → a`. -/
theorem tendsto_nat_mul_exp_div_sub_one (a : A) :
    Tendsto (fun n : ℕ => (n : ℝ) • (NormedSpace.exp ((n : ℝ)⁻¹ • a) - 1))
      atTop (𝓝 a) := by
  have hbound : Tendsto (fun n : ℕ => (n : ℝ)⁻¹ * ‖a‖ ^ 2 * Real.exp (‖a‖ * (n : ℝ)⁻¹))
      atTop (𝓝 0) := by
    have h1 : Tendsto (fun n : ℕ => (n : ℝ)⁻¹) atTop (𝓝 0) := tendsto_inv_atTop_nhds_zero_nat
    have h2 : Tendsto (fun n : ℕ => Real.exp (‖a‖ * (n : ℝ)⁻¹)) atTop (𝓝 (Real.exp (‖a‖ * 0))) :=
      (Real.continuous_exp.comp (continuous_const.mul continuous_id)).tendsto 0 |>.comp h1
    simpa using ((h1.mul_const (‖a‖ ^ 2)).mul h2)
  rw [Metric.tendsto_nhds] at hbound ⊢
  intro ε hε
  filter_upwards [hbound ε hε, eventually_ge_atTop 1] with n hn_bd hn1
  have hn_pos : (0 : ℝ) < n := by positivity
  have hdiff : (n : ℝ) • (NormedSpace.exp ((n : ℝ)⁻¹ • a) - 1) - a =
      (n : ℝ) • (NormedSpace.exp ((n : ℝ)⁻¹ • a) - (1 + (n : ℝ)⁻¹ • a)) := by
    simp only [smul_sub, smul_add, smul_smul, mul_inv_cancel₀ hn_pos.ne', one_smul]
    abel
  rw [dist_eq_norm, hdiff, norm_smul, Real.norm_of_nonneg hn_pos.le]
  have hrem := norm_exp_sub_one_sub_self_le ((n : ℝ)⁻¹ • a)
  rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hn_pos.le)] at hrem
  have hle : (n : ℝ) * ‖NormedSpace.exp ((n : ℝ)⁻¹ • a) - (1 + (n : ℝ)⁻¹ • a)‖ ≤
      (n : ℝ)⁻¹ * ‖a‖ ^ 2 * Real.exp (‖a‖ * (n : ℝ)⁻¹) := by
    calc
      (n : ℝ) * ‖NormedSpace.exp ((n : ℝ)⁻¹ • a) - (1 + (n : ℝ)⁻¹ • a)‖
          ≤ (n : ℝ) * (((n : ℝ)⁻¹ * ‖a‖) ^ 2 * Real.exp ((n : ℝ)⁻¹ * ‖a‖)) :=
        mul_le_mul_of_nonneg_left hrem hn_pos.le
      _ = (n : ℝ)⁻¹ * ‖a‖ ^ 2 * Real.exp (‖a‖ * (n : ℝ)⁻¹) := by
        rw [mul_pow, mul_comm ((n : ℝ)⁻¹) ‖a‖]
        field_simp [hn_pos.ne']
  calc
    (n : ℝ) * ‖NormedSpace.exp ((n : ℝ)⁻¹ • a) - (1 + (n : ℝ)⁻¹ • a)‖
        ≤ (n : ℝ)⁻¹ * ‖a‖ ^ 2 * Real.exp (‖a‖ * (n : ℝ)⁻¹) := hle
    _ = dist ((n : ℝ)⁻¹ * ‖a‖ ^ 2 * Real.exp (‖a‖ * (n : ℝ)⁻¹)) 0 := by
      rw [dist_zero_right, Real.norm_of_nonneg (by positivity)]
    _ < ε := hn_bd

/-- For any positive real `x`, `n * (x ^ (1 / n) - 1)` converges to `Real.log x`. -/
theorem tendsto_nat_mul_rpow_inv_sub_one {x : ℝ} (hx : 0 < x) :
    Tendsto (fun n : ℕ => (n : ℝ) * (x ^ ((n : ℝ)⁻¹) - 1)) atTop (𝓝 (Real.log x)) := by
  refine (tendsto_nat_mul_exp_div_sub_one (A := ℝ) (Real.log x)).congr fun n => ?_
  rw [smul_eq_mul, smul_eq_mul, Real.rpow_def_of_pos hx, mul_comm (Real.log x) (n : ℝ)⁻¹,
    Real.exp_eq_exp_ℝ]

private theorem comm_quad_poly {R : Type*} [Ring R] [Module ℝ R]
    [IsScalarTower ℝ R R] [SMulCommClass ℝ R R] (a b : R) (t : ℝ) :
    (1 + t • a + (2 : ℝ)⁻¹ • (t • a) ^ 2) *
      (1 + t • b + (2 : ℝ)⁻¹ • (t • b) ^ 2) -
    (1 + t • b + (2 : ℝ)⁻¹ • (t • b) ^ 2) *
      (1 + t • a + (2 : ℝ)⁻¹ • (t • a) ^ 2) =
      (t ^ 2) • (a * b - b * a) +
        (t ^ 3 * (2 : ℝ)⁻¹) • (a * b ^ 2 - b ^ 2 * a + (a ^ 2 * b - b * a ^ 2)) +
        (t ^ 4 * (4 : ℝ)⁻¹) • (a ^ 2 * b ^ 2 - b ^ 2 * a ^ 2) := by
  have h23 : t * (t ^ 2 * (2 : ℝ)⁻¹) = t ^ 3 * (2 : ℝ)⁻¹ := by ring
  have h32 : t ^ 2 * (2 : ℝ)⁻¹ * t = t ^ 3 * (2 : ℝ)⁻¹ := by ring
  have h44 : t ^ 2 * (2 : ℝ)⁻¹ * (t ^ 2 * (2 : ℝ)⁻¹) = t ^ 4 * (4 : ℝ)⁻¹ := by ring
  have h22 : t * t = t ^ 2 := by ring
  simp only [smul_pow, smul_smul, mul_comm (2 : ℝ)⁻¹ (t ^ 2)]
  simp only [add_mul, mul_add, one_mul, mul_one, smul_mul_assoc, mul_smul_comm]
  simp only [smul_smul, h23, h32, h44, h22, smul_sub, smul_add]
  abel

/-- Second-order Baker–Campbell–Hausdorff commutator limit:
`n^2 • (exp (a / n) * exp (b / n) - exp (b / n) * exp (a / n)) → a * b - b * a`. -/
theorem tendsto_sq_mul_exp_commutator (a b : A) :
    Tendsto
      (fun n : ℕ =>
        ((n : ℝ) ^ 2) •
          (NormedSpace.exp ((n : ℝ)⁻¹ • a) * NormedSpace.exp ((n : ℝ)⁻¹ • b) -
           NormedSpace.exp ((n : ℝ)⁻¹ • b) * NormedSpace.exp ((n : ℝ)⁻¹ • a)))
      atTop (𝓝 (a * b - b * a)) := by
  let P : A → ℝ → A := fun x t => 1 + t • x + (2 : ℝ)⁻¹ • (t • x) ^ 2
  let Q : A → ℝ → A := fun x t => NormedSpace.exp (t • x) - P x t
  have hQ : ∀ (x : A), Tendsto (fun n : ℕ => (n : ℝ) ^ 2 • Q x (n : ℝ)⁻¹) atTop (𝓝 0) := by
    intro x
    have h0 : Tendsto (fun n : ℕ => (n : ℝ)⁻¹ * ‖x‖ ^ 3 * Real.exp (‖x‖ * (n : ℝ)⁻¹))
        atTop (𝓝 0) := by
      have h1 : Tendsto (fun n : ℕ => (n : ℝ)⁻¹) atTop (𝓝 0) := tendsto_inv_atTop_nhds_zero_nat
      have h2 : Tendsto (fun n : ℕ => Real.exp (‖x‖ * (n : ℝ)⁻¹)) atTop (𝓝 (Real.exp (‖x‖ * 0))) :=
        (Real.continuous_exp.comp (continuous_const.mul continuous_id)).tendsto 0 |>.comp h1
      simpa using ((h1.mul_const (‖x‖ ^ 3)).mul h2)
    refine squeeze_zero_norm' (Eventually.of_forall fun n => ?_) h0
    obtain rfl | hn := Nat.eq_zero_or_pos n
    · simp [Q]
    have hn_pos : (0 : ℝ) < n := by positivity
    rw [norm_smul, Real.norm_of_nonneg (sq_nonneg (n : ℝ))]
    have hrem := norm_exp_sub_quad_le ((n : ℝ)⁻¹ • x)
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hn_pos.le)] at hrem
    calc
      (n : ℝ) ^ 2 * ‖Q x (n : ℝ)⁻¹‖
          ≤ (n : ℝ) ^ 2 * (((n : ℝ)⁻¹ * ‖x‖) ^ 3 * Real.exp ((n : ℝ)⁻¹ * ‖x‖)) :=
        mul_le_mul_of_nonneg_left hrem (by positivity)
      _ = (n : ℝ)⁻¹ * ‖x‖ ^ 3 * Real.exp (‖x‖ * (n : ℝ)⁻¹) := by
        rw [mul_pow, mul_comm ((n : ℝ)⁻¹) ‖x‖]
        field_simp [hn_pos.ne']
  have hE : ∀ (x : A), Tendsto (fun n : ℕ => NormedSpace.exp ((n : ℝ)⁻¹ • x)) atTop (𝓝 1) := by
    intro x
    have hinv : Tendsto (fun n : ℕ => (n : ℝ)⁻¹ • x) atTop (𝓝 ((0 : ℝ) • x)) :=
      (tendsto_inv_atTop_nhds_zero_nat).smul_const x
    rw [zero_smul] at hinv
    have hc := (NormedSpace.exp_continuous.tendsto (0 : A)).comp hinv
    rw [NormedSpace.exp_zero] at hc
    exact hc
  have hA1 : Tendsto (fun n : ℕ => P a (n : ℝ)⁻¹) atTop (𝓝 1) := by
    have ht0 : Tendsto (fun n : ℕ => (n : ℝ)⁻¹ • a) atTop (𝓝 0) := by
      have hinv := (tendsto_inv_atTop_nhds_zero_nat (𝕜 := ℝ)).smul_const a
      rwa [zero_smul] at hinv
    have hsq : Tendsto (fun n : ℕ => ((2 : ℝ)⁻¹ : ℝ) • ((n : ℝ)⁻¹ • a) ^ 2) atTop (𝓝 0) := by
      have h2 := ((tendsto_const_nhds (x := ((2 : ℝ)⁻¹ : ℝ))).smul (ht0.pow 2))
      simpa using h2
    have hsum := (tendsto_const_nhds (x := (1 : A)).add ht0).add hsq
    simpa [P] using hsum
  have ht1 := (hQ a).mul (hE b)
  have ht2 := (hE b).mul (hQ a)
  have ht3 := hA1.mul (hQ b)
  have ht4 := (hQ b).mul hA1
  have ht5 : Tendsto (fun n : ℕ => ((n : ℝ)⁻¹ * (2 : ℝ)⁻¹) • (a * b ^ 2 - b ^ 2 * a + (a ^ 2 * b - b * a ^ 2)) +
      (((n : ℝ) ^ 2)⁻¹ * (4 : ℝ)⁻¹) • (a ^ 2 * b ^ 2 - b ^ 2 * a ^ 2)) atTop (𝓝 0) := by
    have hi : Tendsto (fun n : ℕ => (n : ℝ)⁻¹) atTop (𝓝 0) := tendsto_inv_atTop_nhds_zero_nat
    have hi2 : Tendsto (fun n : ℕ => ((n : ℝ) ^ 2)⁻¹) atTop (𝓝 0) := by
      simpa using hi.pow 2
    have h1 := (hi.mul_const (2 : ℝ)⁻¹).smul_const (a * b ^ 2 - b ^ 2 * a + (a ^ 2 * b - b * a ^ 2))
    have h2 := (hi2.mul_const (4 : ℝ)⁻¹).smul_const (a ^ 2 * b ^ 2 - b ^ 2 * a ^ 2)
    simpa using h1.add h2
  have hmain : Tendsto
      (fun n : ℕ =>
        (a * b - b * a) +
          (((n : ℝ) ^ 2 • Q a (n : ℝ)⁻¹) * NormedSpace.exp ((n : ℝ)⁻¹ • b) -
           NormedSpace.exp ((n : ℝ)⁻¹ • b) * ((n : ℝ) ^ 2 • Q a (n : ℝ)⁻¹)) +
          (P a (n : ℝ)⁻¹ * ((n : ℝ) ^ 2 • Q b (n : ℝ)⁻¹) -
           ((n : ℝ) ^ 2 • Q b (n : ℝ)⁻¹) * P a (n : ℝ)⁻¹) +
          (((n : ℝ)⁻¹ * (2 : ℝ)⁻¹) • (a * b ^ 2 - b ^ 2 * a + (a ^ 2 * b - b * a ^ 2)) +
           (((n : ℝ) ^ 2)⁻¹ * (4 : ℝ)⁻¹) • (a ^ 2 * b ^ 2 - b ^ 2 * a ^ 2)))
      atTop (𝓝 (a * b - b * a)) := by
    simpa using (((tendsto_const_nhds.add (ht1.sub ht2)).add (ht3.sub ht4)).add ht5)
  refine hmain.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hEa : NormedSpace.exp ((n : ℝ)⁻¹ • a) = P a (n : ℝ)⁻¹ + Q a (n : ℝ)⁻¹ := by simp [Q]
  have hEb : NormedSpace.exp ((n : ℝ)⁻¹ • b) = P b (n : ℝ)⁻¹ + Q b (n : ℝ)⁻¹ := by simp [Q]
  have hsplit :
      NormedSpace.exp ((n : ℝ)⁻¹ • a) * NormedSpace.exp ((n : ℝ)⁻¹ • b) -
        NormedSpace.exp ((n : ℝ)⁻¹ • b) * NormedSpace.exp ((n : ℝ)⁻¹ • a) =
      (Q a (n : ℝ)⁻¹ * NormedSpace.exp ((n : ℝ)⁻¹ • b) -
        NormedSpace.exp ((n : ℝ)⁻¹ • b) * Q a (n : ℝ)⁻¹) +
      (P a (n : ℝ)⁻¹ * Q b (n : ℝ)⁻¹ - Q b (n : ℝ)⁻¹ * P a (n : ℝ)⁻¹) +
      (P a (n : ℝ)⁻¹ * P b (n : ℝ)⁻¹ - P b (n : ℝ)⁻¹ * P a (n : ℝ)⁻¹) := by
    conv_lhs => rw [hEa]
    simp only [add_mul, mul_add]
    conv_lhs =>
      arg 1; arg 1; arg 2; rw [hEb]
    conv_lhs =>
      arg 2; arg 1; rw [hEb]
    simp only [mul_add, add_mul]
    abel
  rw [hsplit, smul_add, smul_add, comm_quad_poly a b (n : ℝ)⁻¹]
  have hs1 : (n : ℝ) ^ 2 * (n : ℝ)⁻¹ ^ 2 = 1 := by field_simp [hn0]
  have hs2 : (n : ℝ) ^ 2 * ((n : ℝ)⁻¹ ^ 3 * (2 : ℝ)⁻¹) = (n : ℝ)⁻¹ * (2 : ℝ)⁻¹ := by field_simp [hn0]
  have hs3 : (n : ℝ) ^ 2 * ((n : ℝ)⁻¹ ^ 4 * (4 : ℝ)⁻¹) = ((n : ℝ) ^ 2)⁻¹ * (4 : ℝ)⁻¹ := by field_simp [hn0]
  simp only [smul_add, smul_sub, smul_mul_assoc, mul_smul_comm, smul_smul, hs1, one_smul, hs2, hs3]
  abel

/-- On any elliptic generator `I^2 = -1`, the lifted phase roots `S n = exp ((2π / n) • I)`
satisfy `S n ^ n = 1` for `n ≠ 0` while recovering generator `2π • I` in the root limit,
whereas the constant root `R n = 1` recovers `0`. -/
theorem phase_recovered (I : A) (hI : I ^ 2 = -1) :
    (∀ n : ℕ, n ≠ 0 →
      (NormedSpace.exp (((2 * Real.pi) / (n : ℝ)) • I)) ^ n = 1) ∧
    Tendsto
      (fun n : ℕ => (n : ℝ) • (NormedSpace.exp (((2 * Real.pi) / (n : ℝ)) • I) - 1))
      atTop (𝓝 ((2 * Real.pi) • I)) := by
  constructor
  · intro n hn
    have hns : (n : ℝ) • (((2 * Real.pi) / (n : ℝ)) • I) = (2 * Real.pi) • I := by
      rw [smul_smul, mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr hn)]
    rw [← NormedSpace.exp_nsmul, ← Nat.cast_smul_eq_nsmul ℝ, hns,
      InfoGeometry.Physics.HestenesKreinOperatorCalculus.exp_of_sq_eq_neg_one I hI]
    simp [Real.cos_two_pi, Real.sin_two_pi]
  · refine (tendsto_nat_mul_exp_div_sub_one ((2 * Real.pi) • I)).congr' ?_
    filter_upwards with n
    rw [smul_smul, div_eq_mul_inv, mul_comm (2 * Real.pi) (n : ℝ)⁻¹]

/-- Exponential roots recombine exactly for every nonzero natural index. -/
theorem coherent_root_pow (x : A) {n : ℕ} (hn : n ≠ 0) :
    NormedSpace.exp ((n : ℝ)⁻¹ • x) ^ n = NormedSpace.exp x := by
  let _ : NormedAlgebra ℚ A := NormedAlgebra.restrictScalars ℚ ℝ A
  rw [← NormedSpace.exp_nsmul, ← Nat.cast_smul_eq_nsmul ℝ, smul_smul,
    mul_inv_cancel₀ (Nat.cast_ne_zero.mpr hn), one_smul]

/-- Compatibility name for the scaled infinitesimal root limit. -/
theorem tendsto_scaled_root (x : A) :
    Tendsto (fun n : ℕ =>
      (n : ℝ) • (NormedSpace.exp ((n : ℝ)⁻¹ • x) - 1))
      atTop (𝓝 x) :=
  tendsto_nat_mul_exp_div_sub_one x

/-- Compatibility name for the ordered exponential commutator limit. -/
theorem tendsto_order_difference (x y : A) :
    Tendsto (fun n : ℕ => (n : ℝ)^2 •
      (NormedSpace.exp ((n : ℝ)⁻¹ • x) * NormedSpace.exp ((n : ℝ)⁻¹ • y) -
       NormedSpace.exp ((n : ℝ)⁻¹ • y) * NormedSpace.exp ((n : ℝ)⁻¹ • x)))
      atTop (𝓝 (x*y - y*x)) :=
  tendsto_sq_mul_exp_commutator x y

/-- Compatibility name for the real logarithm recovered from positive roots. -/
theorem tendsto_log_from_roots {x : ℝ} (hx : 0 < x) :
    Tendsto (fun n : ℕ => (n : ℝ) * (x ^ ((n : ℝ)⁻¹) - 1))
      atTop (𝓝 (Real.log x)) :=
  tendsto_nat_mul_rpow_inv_sub_one hx

end BanachExpLimits

end InfoGeometry.Analysis.OperatorRootLimits
