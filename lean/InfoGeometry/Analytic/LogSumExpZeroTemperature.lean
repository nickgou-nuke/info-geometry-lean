/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import InfoGeometry.Analytic.LogSumExp

/-!
# Zero-Temperature Limit for `InfoGeometry.Analytic.LogSumExp.logSumExpScaled`

Extends `InfoGeometry.Analytic.logSumExpScaled` with:
- Quantitative finite-temperature sandwich bounds (`logSumExpScaled_ge_sup`,
  `logSumExpScaled_le_sup_add`).
- One-sided zero-temperature limit as `ε → 0⁺` (`tendsto_logSumExpScaled_zero_temp`).
- Two-logit specialization recovering `max 0 x` (`tendsto_softplus_zero_temp`).
-/

noncomputable section

namespace InfoGeometry.Analytic.LogSumExpZeroTemperature

open Filter
open scoped BigOperators Topology

/-- `[kernel_verified]`: Uniform-weight `ε`-scaled log-sum-exp is bounded below by the finite
maximum of logits when `ε > 0`. -/
theorem logSumExpScaled_ge_sup
    {ι : Type*} [Fintype ι] [Nonempty ι] (a : ι → ℝ) {ε : ℝ} (hε : 0 < ε) :
    (Finset.univ.sup' Finset.univ_nonempty a) ≤
      InfoGeometry.Analytic.logSumExpScaled (fun _ => (1 : ℝ)) a ε 1 := by
  let M : ℝ := Finset.univ.sup' Finset.univ_nonempty a
  obtain ⟨i₀, _, hi₀⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty a
  have hM : a i₀ = M := hi₀.symm
  have hsingle : Real.exp (M / ε) ≤
      InfoGeometry.Analytic.logSumExpScaledPartition (fun _ => (1 : ℝ)) a ε 1 := by
    unfold InfoGeometry.Analytic.logSumExpScaledPartition
      InfoGeometry.Analytic.logSumExpPartition
    have hle := Finset.single_le_sum
      (f := fun i : ι => (1 : ℝ) * Real.exp (1 * (a i / ε)))
      (fun i _ => mul_nonneg zero_le_one (Real.exp_pos _).le)
      (Finset.mem_univ i₀)
    simpa [hM] using hle
  have hlog : M / ε ≤
      Real.log (InfoGeometry.Analytic.logSumExpScaledPartition (fun _ => (1 : ℝ)) a ε 1) := by
    rw [← Real.log_exp (M / ε)]
    exact Real.log_le_log (Real.exp_pos _) hsingle
  have hmul : ε * (M / ε) ≤
      ε * Real.log (InfoGeometry.Analytic.logSumExpScaledPartition (fun _ => (1 : ℝ)) a ε 1) :=
    mul_le_mul_of_nonneg_left hlog hε.le
  rw [mul_div_cancel₀ M hε.ne'] at hmul
  rw [InfoGeometry.Analytic.logSumExpScaled, InfoGeometry.Analytic.logSumExp]
  exact hmul

/-- `[kernel_verified]`: Uniform-weight `ε`-scaled log-sum-exp is bounded above by the finite
maximum plus `ε * log |ι|` when `ε > 0`. -/
theorem logSumExpScaled_le_sup_add
    {ι : Type*} [Fintype ι] [Nonempty ι] (a : ι → ℝ) {ε : ℝ} (hε : 0 < ε) :
    InfoGeometry.Analytic.logSumExpScaled (fun _ => (1 : ℝ)) a ε 1 ≤
      (Finset.univ.sup' Finset.univ_nonempty a) + ε * Real.log (Fintype.card ι : ℝ) := by
  let M : ℝ := Finset.univ.sup' Finset.univ_nonempty a
  have hsum :
      InfoGeometry.Analytic.logSumExpScaledPartition (fun _ => (1 : ℝ)) a ε 1 ≤
        (Fintype.card ι : ℝ) * Real.exp (M / ε) := by
    unfold InfoGeometry.Analytic.logSumExpScaledPartition
      InfoGeometry.Analytic.logSumExpPartition
    calc
      ∑ i : ι, (1 : ℝ) * Real.exp (1 * (a i / ε))
          ≤ ∑ _i : ι, Real.exp (M / ε) := by
        refine Finset.sum_le_sum fun i _ => ?_
        have hle : a i / ε ≤ M / ε :=
          div_le_div_of_nonneg_right (Finset.le_sup' a (Finset.mem_univ i)) hε.le
        simpa using Real.exp_le_exp.mpr hle
      _ = (Fintype.card ι : ℝ) * Real.exp (M / ε) := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have hZpos : 0 < InfoGeometry.Analytic.logSumExpScaledPartition (fun _ => (1 : ℝ)) a ε 1 :=
    InfoGeometry.Analytic.logSumExpScaledPartition_pos (w := fun _ => (1 : ℝ)) (a := a)
      (ε := ε) (fun _ => zero_lt_one) 1
  have hcard : (0 : ℝ) < Fintype.card ι := Nat.cast_pos.mpr Fintype.card_pos
  have hlog :
      Real.log (InfoGeometry.Analytic.logSumExpScaledPartition (fun _ => (1 : ℝ)) a ε 1) ≤
        Real.log (Fintype.card ι : ℝ) + M / ε := by
    calc
      Real.log (InfoGeometry.Analytic.logSumExpScaledPartition (fun _ => (1 : ℝ)) a ε 1)
          ≤ Real.log ((Fintype.card ι : ℝ) * Real.exp (M / ε)) :=
        Real.log_le_log hZpos hsum
      _ = Real.log (Fintype.card ι : ℝ) + Real.log (Real.exp (M / ε)) :=
        Real.log_mul hcard.ne' (Real.exp_pos _).ne'
      _ = Real.log (Fintype.card ι : ℝ) + M / ε := by rw [Real.log_exp]
  have hmul :
      ε * Real.log (InfoGeometry.Analytic.logSumExpScaledPartition (fun _ => (1 : ℝ)) a ε 1) ≤
        ε * (Real.log (Fintype.card ι : ℝ) + M / ε) :=
    mul_le_mul_of_nonneg_left hlog hε.le
  have hrhs : ε * (Real.log (Fintype.card ι : ℝ) + M / ε) =
      M + ε * Real.log (Fintype.card ι : ℝ) := by
    rw [mul_add, mul_div_cancel₀ M hε.ne', add_comm]
  rw [hrhs] at hmul
  rw [InfoGeometry.Analytic.logSumExpScaled, InfoGeometry.Analytic.logSumExp]
  exact hmul

/-- `[kernel_verified]`: One-sided zero-temperature limit `ε → 0⁺`: `logSumExpScaled` converges to
`max_i a_i`. -/
theorem tendsto_logSumExpScaled_zero_temp
    {ι : Type*} [Fintype ι] [Nonempty ι] (a : ι → ℝ) :
    Tendsto
      (fun ε : ℝ => InfoGeometry.Analytic.logSumExpScaled (fun _ => (1 : ℝ)) a ε 1)
      (𝓝[>] 0) (𝓝 (Finset.univ.sup' Finset.univ_nonempty a)) := by
  let M : ℝ := Finset.univ.sup' Finset.univ_nonempty a
  have hup : Tendsto (fun ε : ℝ => M + ε * Real.log (Fintype.card ι : ℝ)) (𝓝[>] 0) (𝓝 M) := by
    have h0 : Tendsto (fun ε : ℝ => M + ε * Real.log (Fintype.card ι : ℝ)) (𝓝 0)
        (𝓝 (M + 0 * Real.log (Fintype.card ι : ℝ))) :=
      (continuous_const.add (continuous_id.mul continuous_const)).tendsto 0
    simpa using h0.mono_left nhdsWithin_le_nhds
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hup ?_ ?_
  · exact eventually_nhdsWithin_of_forall fun ε hε => logSumExpScaled_ge_sup a hε
  · exact eventually_nhdsWithin_of_forall fun ε hε => logSumExpScaled_le_sup_add a hε

/-- `[kernel_verified]`: Two-logit zero-temperature specialization recovering `max 0 x` (ReLU). -/
theorem tendsto_softplus_zero_temp (x : ℝ) :
    Tendsto (fun ε : ℝ => ε * Real.log (1 + Real.exp (x / ε))) (𝓝[>] 0) (𝓝 (max 0 x)) := by
  let a : Fin 2 → ℝ := ![0, x]
  have hsup : Finset.univ.sup' Finset.univ_nonempty a = max 0 x := by
    refine le_antisymm ?_ ?_
    · refine Finset.sup'_le Finset.univ_nonempty a fun i _ => ?_
      fin_cases i
      · simp [a]
      · simp [a]
    · exact max_le (Finset.le_sup' a (Finset.mem_univ (0 : Fin 2)))
        (Finset.le_sup' a (Finset.mem_univ (1 : Fin 2)))
  have hlim := tendsto_logSumExpScaled_zero_temp a
  rw [hsup] at hlim
  refine hlim.congr' (eventually_nhdsWithin_of_forall fun ε _ => ?_)
  simp [a, InfoGeometry.Analytic.logSumExpScaled, InfoGeometry.Analytic.logSumExp,
    InfoGeometry.Analytic.logSumExpPartition, Fin.sum_univ_two]

end InfoGeometry.Analytic.LogSumExpZeroTemperature
