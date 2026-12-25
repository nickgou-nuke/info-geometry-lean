/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/

import InfoGeometry.Inference.PoissonBregman
import InfoGeometry.Nuclear.RelativisticDopplerSinkhornRLTomography
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Richardson–Lucy / Poisson–Bregman Monotone Descent & Support Preservation

Reuses `RelativisticDopplerSinkhornRLTomography.rlUpdate` and `InfoGeometry.Inference.poissonBregman`
directly (zero duplicate definitions) to establish the two missing general finite-domain theorems:

1. **Zero-support / causal-cone preservation (`rlUpdate_preserves_zero`)**:
   any masked entry (`f j = 0`, e.g., outside `v₂ ≤ v₁`) remains strictly `0`.
2. **Csiszár–Tusnády / EM Monotone Poisson-Bregman Descent (`rlUpdate_poissonBregman_le`)**:
   `∑ i, poissonBregman (Y i) (∑ j, A i j * rlUpdate A Y f j) ≤ ∑ i, poissonBregman (Y i) (∑ j, A i j * f j)`,
   proved directly from `Real.log_le_sub_one_of_pos` for arbitrary `[Fintype ι] [Fintype κ]`.
-/

noncomputable section
set_option autoImplicit false

namespace InfoGeometry.Inference.PoissonBregmanRichardsonLucyDescent

open InfoGeometry.Inference
open InfoGeometry.Nuclear.RelativisticDopplerSinkhornRLTomography
open scoped BigOperators

section Definitions

variable {ι κ : Type*} [Fintype ι] [Fintype κ]

/-- Linear forward projection `(A f)_i = ∑_j A_{ij} f_j`. -/
def forwardProj (A : ι → κ → ℝ) (f : κ → ℝ) (i : ι) : ℝ :=
  ∑ j : κ, A i j * f j

/-- Total finite Poisson-Bregman divergence `∑_i poissonBregman (Y_i) (Ŷ_i)`. -/
def poissonBregmanTotal (Y Yhat : ι → ℝ) : ℝ :=
  ∑ i : ι, poissonBregman (Y i) (Yhat i)

end Definitions

section SupportAndMonotoneDescent

variable {ι κ : Type*} [Fintype ι] [Fintype κ]

theorem forwardProj_sum_eq_colSum (A : ι → κ → ℝ) (f : κ → ℝ) :
    ∑ i : ι, forwardProj A f i = ∑ j : κ, (∑ i : ι, A i j) * f j := by
  unfold forwardProj
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j _
  rw [Finset.sum_mul]

theorem colSum_mul_rlUpdate (A : ι → κ → ℝ) (Y : ι → ℝ) (f : κ → ℝ)
    (hc : ∀ j, ∑ i : ι, A i j ≠ 0) (j : κ) :
    (∑ i : ι, A i j) * rlUpdate A Y f j =
      f j * ∑ i : ι, A i j * (Y i / forwardProj A f i) := by
  unfold rlUpdate forwardProj
  have hcj : ∑ i : ι, A i j ≠ 0 := hc j
  field_simp [hcj]

/-- Zero-support preservation: masked voxels (`f j = 0`) stay zero under `rlUpdate`. -/
theorem rlUpdate_preserves_zero (A : ι → κ → ℝ) (Y : ι → ℝ) (f : κ → ℝ)
    {j : κ} (hz : f j = 0) :
    rlUpdate A Y f j = 0 := by
  unfold rlUpdate
  simp [hz]

private lemma row_log_jensen (A : ι → κ → ℝ) (f f' : κ → ℝ)
    (hA : ∀ i j, 0 ≤ A i j) (hf : ∀ j, 0 < f j) (hf' : ∀ j, 0 < f' j)
    (hYp : ∀ i, 0 < forwardProj A f i) (hYp' : ∀ i, 0 < forwardProj A f' i) (i : ι) :
    ∑ j : κ, (A i j * f j / forwardProj A f i) * Real.log (f' j / f j) ≤
      Real.log (forwardProj A f' i / forwardProj A f i) := by
  have hYp_pos : 0 < forwardProj A f i := hYp i
  have hYp'_pos : 0 < forwardProj A f' i := hYp' i
  have hpt : ∀ j : κ,
      (A i j * f j / forwardProj A f i) *
          (Real.log (f' j / f j) - Real.log (forwardProj A f' i / forwardProj A f i)) ≤
        A i j * f' j / forwardProj A f' i - A i j * f j / forwardProj A f i := by
    intro j
    have hq_nonneg : 0 ≤ A i j * f j / forwardProj A f i :=
      div_nonneg (mul_nonneg (hA i j) (hf j).le) hYp_pos.le
    have hlog_eq :
        Real.log (f' j / f j) - Real.log (forwardProj A f' i / forwardProj A f i) =
          Real.log ((f' j / f j) / (forwardProj A f' i / forwardProj A f i)) :=
      (Real.log_div (div_pos (hf' j) (hf j)).ne'
        (div_pos hYp'_pos hYp_pos).ne').symm
    have harg_pos : 0 < (f' j / f j) / (forwardProj A f' i / forwardProj A f i) :=
      div_pos (div_pos (hf' j) (hf j)) (div_pos hYp'_pos hYp_pos)
    have hle := mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos harg_pos) hq_nonneg
    rw [← hlog_eq] at hle
    have hrhs :
        (A i j * f j / forwardProj A f i) *
            ((f' j / f j) / (forwardProj A f' i / forwardProj A f i) - 1) =
          A i j * f' j / forwardProj A f' i - A i j * f j / forwardProj A f i := by
      have hfj : f j ≠ 0 := (hf j).ne'
      field_simp [hfj, hYp_pos.ne', hYp'_pos.ne']
    linarith [hle, hrhs]
  have hsum := Finset.sum_le_sum (fun j (_ : j ∈ (Finset.univ : Finset κ)) => hpt j)
  have hsum_q : ∑ j : κ, A i j * f j / forwardProj A f i = 1 := by
    rw [← Finset.sum_div]
    change forwardProj A f i / forwardProj A f i = 1
    exact div_self hYp_pos.ne'
  have hsum_q' : ∑ j : κ, A i j * f' j / forwardProj A f' i = 1 := by
    rw [← Finset.sum_div]
    change forwardProj A f' i / forwardProj A f' i = 1
    exact div_self hYp'_pos.ne'
  have hlhs_eq :
      ∑ j : κ, (A i j * f j / forwardProj A f i) *
          (Real.log (f' j / f j) - Real.log (forwardProj A f' i / forwardProj A f i)) =
        (∑ j : κ, (A i j * f j / forwardProj A f i) * Real.log (f' j / f j)) -
          Real.log (forwardProj A f' i / forwardProj A f i) := by
    simp_rw [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hsum_q, one_mul]
  have hrhs_eq :
      ∑ j : κ, (A i j * f' j / forwardProj A f' i - A i j * f j / forwardProj A f i) = 0 := by
    rw [Finset.sum_sub_distrib, hsum_q', hsum_q, sub_self]
  linarith [hsum, hlhs_eq, hrhs_eq]

private lemma voxel_log_lower_bound (A : ι → κ → ℝ) (f f' : κ → ℝ)
    (hf : ∀ j, 0 < f j) (hf' : ∀ j, 0 < f' j) (hc : ∀ j, 0 < ∑ i : ι, A i j) :
    ∑ i : ι, (forwardProj A f' i - forwardProj A f i) ≤
      ∑ j : κ, (∑ i : ι, A i j) * f' j * Real.log (f' j / f j) := by
  have hpt : ∀ j : κ,
      (∑ i : ι, A i j) * (f' j - f j) ≤ (∑ i : ι, A i j) * f' j * Real.log (f' j / f j) := by
    intro j
    have hlog := Real.log_le_sub_one_of_pos (div_pos (hf j) (hf' j))
    have hinv : Real.log (f j / f' j) = -Real.log (f' j / f j) := by
      rw [← Real.log_inv, inv_div]
    have hcf' : 0 ≤ (∑ i : ι, A i j) * f' j := mul_nonneg (hc j).le (hf' j).le
    have hstep := mul_le_mul_of_nonneg_left (show 1 - f j / f' j ≤ Real.log (f' j / f j) by
      linarith [hlog, hinv]) hcf'
    have hlhs :
        (∑ i : ι, A i j) * f' j * (1 - f j / f' j) = (∑ i : ι, A i j) * (f' j - f j) := by
      field_simp [(hf' j).ne']
    linarith [hstep, hlhs]
  have hsum := Finset.sum_le_sum (fun j (_ : j ∈ (Finset.univ : Finset κ)) => hpt j)
  have hmass :
      ∑ j : κ, (∑ i : ι, A i j) * (f' j - f j) =
        ∑ i : ι, (forwardProj A f' i - forwardProj A f i) := by
    simp_rw [mul_sub, Finset.sum_sub_distrib, ← forwardProj_sum_eq_colSum]
  linarith [hsum, hmass]

private lemma poissonBregman_diff_eq (y lam lam' : ℝ) (hlam : 0 < lam) (hlam' : 0 < lam') :
    poissonBregman y lam' - poissonBregman y lam =
      (lam' - lam) - y * Real.log (lam' / lam) := by
  unfold poissonBregman
  by_cases hy : y = 0
  · simp [hy]
  · simp only [hy, ↓reduceIte]
    rw [Real.log_div hy hlam'.ne', Real.log_div hy hlam.ne', Real.log_div hlam'.ne' hlam.ne']
    ring

/-- **Csiszár–Tusnády / EM Monotone Poisson-Bregman Descent for `rlUpdate`:**
one multiplicative update never increases `∑_i poissonBregman (Y_i) ((A f)_i)`. -/
theorem rlUpdate_poissonBregman_le (A : ι → κ → ℝ) (Y : ι → ℝ) (f : κ → ℝ)
    (hA : ∀ i j, 0 ≤ A i j) (hY : ∀ i, 0 ≤ Y i)
    (hf : ∀ j, 0 < f j) (hc : ∀ j, 0 < ∑ i : ι, A i j)
    (hYp : ∀ i, 0 < forwardProj A f i)
    (hf' : ∀ j, 0 < rlUpdate A Y f j)
    (hYp' : ∀ i, 0 < forwardProj A (rlUpdate A Y f) i) :
    poissonBregmanTotal Y (forwardProj A (rlUpdate A Y f)) ≤
      poissonBregmanTotal Y (forwardProj A f) := by
  let f' := rlUpdate A Y f
  have h_sum_jensen :
      ∑ j : κ, (∑ i : ι, A i j) * f' j * Real.log (f' j / f j) ≤
        ∑ i : ι, Y i * Real.log (forwardProj A f' i / forwardProj A f i) := by
    have hrow : ∀ i : ι,
        Y i * ∑ j : κ, (A i j * f j / forwardProj A f i) * Real.log (f' j / f j) ≤
          Y i * Real.log (forwardProj A f' i / forwardProj A f i) :=
      fun i => mul_le_mul_of_nonneg_left
        (row_log_jensen A f f' hA hf hf' hYp hYp' i) (hY i)
    have hsum_row := Finset.sum_le_sum (fun i (_ : i ∈ (Finset.univ : Finset ι)) => hrow i)
    have hswap :
        ∑ i : ι, Y i * ∑ j : κ, (A i j * f j / forwardProj A f i) * Real.log (f' j / f j) =
          ∑ j : κ, (∑ i : ι, A i j) * f' j * Real.log (f' j / f j) := by
      calc
        ∑ i : ι, Y i * ∑ j : κ, (A i j * f j / forwardProj A f i) * Real.log (f' j / f j) =
            ∑ i : ι, ∑ j : κ,
              (A i j * (Y i / forwardProj A f i) * f j) * Real.log (f' j / f j) := by
          apply Finset.sum_congr rfl
          intro i _
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro j _
          ring
        _ = ∑ j : κ, (f j * ∑ i : ι, A i j * (Y i / forwardProj A f i)) * Real.log (f' j / f j) := by
          rw [Finset.sum_comm]
          apply Finset.sum_congr rfl
          intro j _
          rw [← Finset.sum_mul, Finset.mul_sum]
          congr 1
          apply Finset.sum_congr rfl
          intro i _
          ring
        _ = ∑ j : κ, (∑ i : ι, A i j) * f' j * Real.log (f' j / f j) := by
          apply Finset.sum_congr rfl
          intro j _
          rw [colSum_mul_rlUpdate A Y f (fun j' => (hc j').ne') j]
    linarith [hsum_row, hswap]
  have hvox := voxel_log_lower_bound A f f' hf hf' hc
  have hdiff :
      poissonBregmanTotal Y (forwardProj A f') - poissonBregmanTotal Y (forwardProj A f) =
        (∑ i : ι, (forwardProj A f' i - forwardProj A f i)) -
          ∑ i : ι, Y i * Real.log (forwardProj A f' i / forwardProj A f i) := by
    unfold poissonBregmanTotal
    rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro i _
    exact poissonBregman_diff_eq (Y i) (forwardProj A f i) (forwardProj A f' i) (hYp i) (hYp' i)
  linarith [h_sum_jensen, hvox, hdiff]

end SupportAndMonotoneDescent

end InfoGeometry.Inference.PoissonBregmanRichardsonLucyDescent
