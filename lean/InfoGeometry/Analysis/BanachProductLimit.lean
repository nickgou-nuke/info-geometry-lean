/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import Mathlib.Tactic
import InfoGeometry.Analysis.OperatorRootLimits

/-!
# General Banach-Algebra Product Limit, Euler Exponential, and Lie–Trotter Formula

Establishes the noncommutative product-limit theorem in any complete unital
real Banach algebra with `‖1‖ = 1`:

1. `tendsto_pow_of_tendsto_nat_mul_sub_one`:
   `n • (u n - 1) → a  ⟹  (u n) ^ n → NormedSpace.exp a`.
2. `tendsto_euler_exp`: `(1 + (1 / n) • a) ^ n → NormedSpace.exp a`.
3. `tendsto_lie_trotter`: `(exp (a / n) * exp (b / n)) ^ n → NormedSpace.exp (a + b)`.
-/

noncomputable section

namespace InfoGeometry.Analysis.BanachProductLimit

open Filter Topology

section ProductLimit

variable {A : Type*} [NormedRing A] [NormedAlgebra ℝ A] [NormOneClass A] [CompleteSpace A]

local instance : NormedAlgebra ℚ A :=
  NormedAlgebra.restrictScalars ℚ ℝ A

private theorem pow_sub_pow_eq_sum {R : Type*} [Ring R] (u v : R) :
    ∀ n : ℕ, u ^ n - v ^ n = ∑ k ∈ Finset.range n, u ^ k * (u - v) * v ^ (n - 1 - k)
  | 0 => by simp
  | n + 1 => by
    rw [Finset.sum_range_succ']
    have ih := pow_sub_pow_eq_sum u v n
    have hsplit : u ^ (n + 1) - v ^ (n + 1) = u * (u ^ n - v ^ n) + (u - v) * v ^ n := by
      simp only [pow_succ', mul_sub, sub_mul]
      abel
    rw [hsplit, ih, Finset.mul_sum]
    congr 1
    · refine Finset.sum_congr rfl fun k hk => ?_
      have _ : k < n := Finset.mem_range.mp hk
      simp only [pow_succ', mul_assoc]
      have hidx : n - 1 - k = n + 1 - 1 - (k + 1) := by omega
      rw [hidx]
    · simp

private theorem norm_exp_le_exp_norm (x : A) :
    ‖NormedSpace.exp x‖ ≤ Real.exp ‖x‖ := by
  have hsum : HasSum (fun n : ℕ => (Nat.factorial n : ℝ)⁻¹ • x ^ n) (NormedSpace.exp x) :=
    NormedSpace.exp_series_hasSum_exp' (𝕂 := ℝ) x
  have hreal : HasSum (fun n : ℕ => (Nat.factorial n : ℝ)⁻¹ * ‖x‖ ^ n) (Real.exp ‖x‖) := by
    have h := NormedSpace.exp_series_hasSum_exp' (𝕂 := ℝ) (𝔸 := ℝ) ‖x‖
    rw [← Real.exp_eq_exp_ℝ] at h
    simpa [smul_eq_mul] using h
  have hsum_norm : Summable fun n : ℕ => ‖(Nat.factorial n : ℝ)⁻¹ • x ^ n‖ := by
    refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun n => ?_) hreal.summable
    rw [norm_smul, Real.norm_of_nonneg (by positivity)]
    exact mul_le_mul_of_nonneg_left (norm_pow_le x n) (by positivity)
  calc
    ‖NormedSpace.exp x‖ = ‖∑' n, (Nat.factorial n : ℝ)⁻¹ • x ^ n‖ := by rw [hsum.tsum_eq]
    _ ≤ ∑' n, ‖(Nat.factorial n : ℝ)⁻¹ • x ^ n‖ := norm_tsum_le_tsum_norm hsum_norm
    _ ≤ ∑' n, (Nat.factorial n : ℝ)⁻¹ * ‖x‖ ^ n :=
      hsum_norm.tsum_le_tsum (fun n => by
        rw [norm_smul, Real.norm_of_nonneg (by positivity)]
        exact mul_le_mul_of_nonneg_left (norm_pow_le x n) (by positivity)) hreal.summable
    _ = Real.exp ‖x‖ := hreal.tsum_eq

omit [NormOneClass A] in
private theorem tendsto_nat_mul_norm_sub_zero
    {u : ℕ → A} {a : A}
    (hu : Tendsto (fun n : ℕ => (n : ℝ) • (u n - 1)) atTop (𝓝 a)) :
    Tendsto (fun n : ℕ => (n : ℝ) * ‖u n - NormedSpace.exp ((n : ℝ)⁻¹ • a)‖) atTop (𝓝 0) := by
  have hv := InfoGeometry.Analysis.OperatorRootLimits.tendsto_nat_mul_exp_div_sub_one a
  have hdiff : Tendsto (fun n : ℕ => (n : ℝ) • (u n - 1) -
      (n : ℝ) • (NormedSpace.exp ((n : ℝ)⁻¹ • a) - 1)) atTop (𝓝 (a - a)) :=
    hu.sub hv
  rw [sub_self] at hdiff
  have hnorm := hdiff.norm
  rw [norm_zero] at hnorm
  refine hnorm.congr' (Eventually.of_forall fun n => ?_)
  rw [← smul_sub, sub_sub_sub_cancel_right, norm_smul, Real.norm_of_nonneg (Nat.cast_nonneg n)]

/-- Noncommutative Banach-algebra product-limit theorem:
if `n • (u n - 1) → a`, then `u n ^ n → exp a`. -/
theorem tendsto_pow_of_tendsto_nat_mul_sub_one
    {u : ℕ → A} {a : A}
    (hu : Tendsto (fun n : ℕ => (n : ℝ) • (u n - 1)) atTop (𝓝 a)) :
    Tendsto (fun n : ℕ => u n ^ n) atTop (𝓝 (NormedSpace.exp a)) := by
  let v : ℕ → A := fun n => NormedSpace.exp ((n : ℝ)⁻¹ • a)
  let M : ℝ := ‖a‖ + 1
  have hM_nonneg : 0 ≤ M := by positivity
  have hbound_u : ∀ᶠ (n : ℕ) in atTop, ‖u n‖ ≤ Real.exp (M / (n : ℝ)) := by
    have hball : ∀ᶠ (n : ℕ) in atTop, dist ((n : ℝ) • (u n - 1)) a < 1 :=
      (Metric.tendsto_nhds.mp hu) 1 one_pos
    filter_upwards [hball, eventually_ge_atTop 1] with n hn1 hn_ge
    have hn_pos : (0 : ℝ) < n := by positivity
    have hnorm_smul : ‖(n : ℝ) • (u n - 1)‖ < M := by
      calc
        ‖(n : ℝ) • (u n - 1)‖ = ‖((n : ℝ) • (u n - 1) - a) + a‖ := by rw [sub_add_cancel]
        _ ≤ ‖(n : ℝ) • (u n - 1) - a‖ + ‖a‖ := norm_add_le _ _
        _ = dist ((n : ℝ) • (u n - 1)) a + ‖a‖ := by rw [dist_eq_norm]
        _ < 1 + ‖a‖ := by linarith
        _ = M := add_comm _ _
    rw [norm_smul, Real.norm_of_nonneg hn_pos.le] at hnorm_smul
    have hsub : ‖u n - 1‖ ≤ M / (n : ℝ) := (le_div_iff₀' hn_pos).mpr hnorm_smul.le
    calc
      ‖u n‖ = ‖1 + (u n - 1)‖ := by rw [add_sub_cancel]
      _ ≤ ‖(1 : A)‖ + ‖u n - 1‖ := norm_add_le _ _
      _ = 1 + ‖u n - 1‖ := by rw [norm_one]
      _ ≤ M / (n : ℝ) + 1 := by linarith
      _ ≤ Real.exp (M / (n : ℝ)) := Real.add_one_le_exp _
  have hdiff_zero : Tendsto (fun n : ℕ => u n ^ n - v n ^ n) atTop (𝓝 0) := by
    have hprod_zero : Tendsto
        (fun n : ℕ => (Real.exp M * Real.exp ‖a‖) * ((n : ℝ) * ‖u n - v n‖)) atTop (𝓝 0) := by
      simpa using (tendsto_nat_mul_norm_sub_zero hu).const_mul (Real.exp M * Real.exp ‖a‖)
    refine squeeze_zero_norm' ?_ hprod_zero
    filter_upwards [hbound_u, eventually_ge_atTop 1] with n hnu hn_ge
    have hn_pos : (0 : ℝ) < n := by positivity
    rw [pow_sub_pow_eq_sum]
    have hv_le : ‖v n‖ ≤ Real.exp (‖a‖ / (n : ℝ)) := by
      calc
        ‖v n‖ ≤ Real.exp ‖(n : ℝ)⁻¹ • a‖ := norm_exp_le_exp_norm _
        _ = Real.exp (‖a‖ / (n : ℝ)) := by
          rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hn_pos.le),
            div_eq_mul_inv, mul_comm]
    have hsum_le :
        ‖∑ k ∈ Finset.range n, u n ^ k * (u n - v n) * v n ^ (n - 1 - k)‖ ≤
          ∑ _k ∈ Finset.range n, (Real.exp M * Real.exp ‖a‖) * ‖u n - v n‖ := by
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun k hk => ?_)
      have hk_lt : k < n := Finset.mem_range.mp hk
      have h1 : ‖u n ^ k * (u n - v n) * v n ^ (n - 1 - k)‖ ≤
          ‖u n‖ ^ k * ‖u n - v n‖ * ‖v n‖ ^ (n - 1 - k) := by
        calc
          ‖u n ^ k * (u n - v n) * v n ^ (n - 1 - k)‖
              ≤ ‖u n ^ k * (u n - v n)‖ * ‖v n ^ (n - 1 - k)‖ := norm_mul_le _ _
          _ ≤ (‖u n ^ k‖ * ‖u n - v n‖) * ‖v n ^ (n - 1 - k)‖ :=
            mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _)
          _ ≤ (‖u n‖ ^ k * ‖u n - v n‖) * ‖v n‖ ^ (n - 1 - k) := by
            gcongr <;> exact norm_pow_le _ _
      have hu_ge1 : 1 ≤ Real.exp (M / (n : ℝ)) := Real.one_le_exp (by positivity)
      have hv_ge1 : 1 ≤ Real.exp (‖a‖ / (n : ℝ)) := Real.one_le_exp (by positivity)
      have hu_k : ‖u n‖ ^ k ≤ Real.exp M := by
        calc
          ‖u n‖ ^ k ≤ (Real.exp (M / (n : ℝ))) ^ k := pow_le_pow_left₀ (norm_nonneg _) hnu k
          _ ≤ (Real.exp (M / (n : ℝ))) ^ n := pow_le_pow_right₀ hu_ge1 hk_lt.le
          _ = Real.exp (↑n * (M / (n : ℝ))) := (Real.exp_nat_mul _ n).symm
          _ = Real.exp M := by rw [mul_div_cancel₀ _ hn_pos.ne']
      have hv_nk : ‖v n‖ ^ (n - 1 - k) ≤ Real.exp ‖a‖ := by
        calc
          ‖v n‖ ^ (n - 1 - k) ≤ (Real.exp (‖a‖ / (n : ℝ))) ^ (n - 1 - k) :=
            pow_le_pow_left₀ (norm_nonneg _) hv_le _
          _ ≤ (Real.exp (‖a‖ / (n : ℝ))) ^ n := pow_le_pow_right₀ hv_ge1 (by omega)
          _ = Real.exp (↑n * (‖a‖ / (n : ℝ))) := (Real.exp_nat_mul _ n).symm
          _ = Real.exp ‖a‖ := by rw [mul_div_cancel₀ _ hn_pos.ne']
      calc
        ‖u n ^ k * (u n - v n) * v n ^ (n - 1 - k)‖
            ≤ ‖u n‖ ^ k * ‖u n - v n‖ * ‖v n‖ ^ (n - 1 - k) := h1
        _ ≤ Real.exp M * ‖u n - v n‖ * Real.exp ‖a‖ := by
          gcongr
        _ = (Real.exp M * Real.exp ‖a‖) * ‖u n - v n‖ := by ring
    calc
      ‖∑ k ∈ Finset.range n, u n ^ k * (u n - v n) * v n ^ (n - 1 - k)‖
          ≤ ∑ _k ∈ Finset.range n, (Real.exp M * Real.exp ‖a‖) * ‖u n - v n‖ := hsum_le
      _ = (n : ℝ) * ((Real.exp M * Real.exp ‖a‖) * ‖u n - v n‖) := by
        simp [Finset.sum_const, nsmul_eq_mul]
      _ = (Real.exp M * Real.exp ‖a‖) * ((n : ℝ) * ‖u n - v n‖) := by ring
  have hv_const : Tendsto (fun n : ℕ => v n ^ n) atTop (𝓝 (NormedSpace.exp a)) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    dsimp [v]
    rw [← NormedSpace.exp_nsmul, ← Nat.cast_smul_eq_nsmul ℝ, smul_smul, mul_inv_cancel₀ hn0, one_smul]
  have hsum := hv_const.add hdiff_zero
  rw [add_zero] at hsum
  refine hsum.congr' (Eventually.of_forall fun n => ?_)
  abel

/-- Euler's exponential limit formula `(1 + a / n) ^ n → exp a`. -/
theorem tendsto_euler_exp (a : A) :
    Tendsto (fun n : ℕ => (1 + (n : ℝ)⁻¹ • a) ^ n) atTop (𝓝 (NormedSpace.exp a)) := by
  refine tendsto_pow_of_tendsto_nat_mul_sub_one ?_
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [add_sub_cancel_left, smul_smul, mul_inv_cancel₀ hn0, one_smul]

/-- Lie–Trotter product formula `(exp (a / n) * exp (b / n)) ^ n → exp (a + b)`. -/
theorem tendsto_lie_trotter (a b : A) :
    Tendsto
      (fun n : ℕ => (NormedSpace.exp ((n : ℝ)⁻¹ • a) * NormedSpace.exp ((n : ℝ)⁻¹ • b)) ^ n)
      atTop (𝓝 (NormedSpace.exp (a + b))) := by
  refine tendsto_pow_of_tendsto_nat_mul_sub_one ?_
  have ha := InfoGeometry.Analysis.OperatorRootLimits.tendsto_nat_mul_exp_div_sub_one a
  have hb := InfoGeometry.Analysis.OperatorRootLimits.tendsto_nat_mul_exp_div_sub_one b
  have hEa : Tendsto (fun n : ℕ => NormedSpace.exp ((n : ℝ)⁻¹ • a)) atTop (𝓝 1) := by
    have hinv : Tendsto (fun n : ℕ => (n : ℝ)⁻¹ • a) atTop (𝓝 ((0 : ℝ) • a)) :=
      (tendsto_inv_atTop_nhds_zero_nat).smul_const a
    rw [zero_smul] at hinv
    have hc := (NormedSpace.exp_continuous.tendsto (0 : A)).comp hinv
    rwa [NormedSpace.exp_zero] at hc
  have hcomb := ha.add (hEa.mul hb)
  rw [one_mul] at hcomb
  refine hcomb.congr' (Eventually.of_forall fun n => ?_)
  simp only [smul_sub, mul_sub, mul_one, mul_smul_comm]
  abel

/-- Compatibility name for the near-identity product criterion. -/
theorem tendsto_pow_of_increment {u : ℕ → A} {x : A}
    (hu : Tendsto (fun n : ℕ => (n : ℝ) • (u n - 1)) atTop (𝓝 x)) :
    Tendsto (fun n : ℕ => u n ^ n) atTop (𝓝 (NormedSpace.exp x)) :=
  tendsto_pow_of_tendsto_nat_mul_sub_one hu

/-- Compatibility name for the Euler exponential limit. -/
theorem euler_limit (x : A) :
    Tendsto (fun n : ℕ => (1 + (n : ℝ)⁻¹ • x)^n)
      atTop (𝓝 (NormedSpace.exp x)) :=
  tendsto_euler_exp x

/-- Compatibility name for the Lie--Trotter product limit. -/
theorem lie_trotter (x y : A) :
    Tendsto (fun n : ℕ =>
      (NormedSpace.exp ((n : ℝ)⁻¹ • x) *
        NormedSpace.exp ((n : ℝ)⁻¹ • y)) ^ n)
      atTop (𝓝 (NormedSpace.exp (x + y))) :=
  tendsto_lie_trotter x y

end ProductLimit

end InfoGeometry.Analysis.BanachProductLimit
