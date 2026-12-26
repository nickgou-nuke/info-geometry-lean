/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Data.ZMod.Basic
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.Hermitian
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NoncommRing
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Consequences of Plabic Twisted Spin Networks

Formalizes four consequence clusters for plabic twisted spin networks:
1. Bipartite cut-rank blindness between `whiteCopySpider` and `threeWireTensor`, together
   with strict asymptotic simulation cost separation above `d = 27`.
2. Unique bulk recovery from twisted boundary data, 2D Crofton triangle-width perimeter
   excess for noncollinear points, and LQG horizon puncture-count bounds.
3. Null twistor incidence separation of celestial spheres, particle/antiparticle twistor
   hemisphere separation, and plabic cross-ratio channel duality.
4. Asano–Lee–Yang critical-line root confinement and quartic simultaneous-approximation
   precision explosion.
-/

set_option autoImplicit false

noncomputable section

namespace InfoGeometry.Twistor.PlabicTwistedSpinConsequences

open Matrix MeasureTheory

/-- Closed `M₂(ℂ)` matrix non-commutativity witness for twistor incidence operators. -/
theorem matrix2_noncommutative :
    ∃ A B : Matrix (Fin 2) (Fin 2) ℂ, A * B ≠ B * A := by
  refine ⟨!![(0 : ℂ), 1; 0, 0], !![(0 : ℂ), 0; 1, 0], ?_⟩
  intro h
  have h00 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℂ => M 0 0) h
  simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val_zero,
    Matrix.cons_val_one, mul_one, mul_zero, add_zero, zero_add] at h00
  exact one_ne_zero h00

section Consequence1_BipartiteRankBlindnessAndApproximateSimulationImpossibility

def whiteCopySpider (d : ℕ) (i j k : Fin d) : ℝ :=
  if i = j ∧ j = k then 1 else 0

def threeWireTensor (d : ℕ) (i j k : Fin d) : ℝ :=
  (if (i : ℕ) = 0 ∧ j = k ∧ (j : ℕ) ≠ 0 then 1 else 0) +
    (if (j : ℕ) = 0 ∧ k = i ∧ (k : ℕ) ≠ 0 then 1 else 0) +
    (if (k : ℕ) = 0 ∧ i = j ∧ (i : ℕ) ≠ 0 then 1 else 0)

theorem threeWireTensor_cyclic (d : ℕ) (i j k : Fin d) :
    threeWireTensor d j k i = threeWireTensor d i j k := by
  unfold threeWireTensor
  ring

def flattenX {d : ℕ} (T : Fin d → Fin d → Fin d → ℝ) :
    Matrix (Fin d) (Fin d × Fin d) ℝ :=
  fun i jk => T i jk.1 jk.2

def flattenY {d : ℕ} (T : Fin d → Fin d → Fin d → ℝ) :
    Matrix (Fin d) (Fin d × Fin d) ℝ :=
  fun j ki => T ki.2 j ki.1

def flattenZ {d : ℕ} (T : Fin d → Fin d → Fin d → ℝ) :
    Matrix (Fin d) (Fin d × Fin d) ℝ :=
  fun k ij => T ij.1 ij.2 k

private theorem rank_eq_of_right_inverse {d : ℕ}
    (A : Matrix (Fin d) (Fin d × Fin d) ℝ)
    (B : Matrix (Fin d × Fin d) (Fin d) ℝ)
    (hAB : A * B = 1) : A.rank = d := by
  apply le_antisymm
  · simpa using Matrix.rank_le_card_height A
  · have h := Matrix.rank_mul_le_left A B
    rw [hAB, Matrix.rank_one, Fintype.card_fin] at h
    exact h

theorem bipartite_cut_ranks_indistinguishable {d : ℕ} (hd : 2 ≤ d) :
    (flattenX (whiteCopySpider d)).rank = d ∧
      (flattenY (whiteCopySpider d)).rank = d ∧
      (flattenZ (whiteCopySpider d)).rank = d ∧
      (flattenX (threeWireTensor d)).rank = d ∧
      (flattenY (threeWireTensor d)).rank = d ∧
      (flattenZ (threeWireTensor d)).rank = d := by
  have hd_ne : d ≠ 0 := Nat.ne_of_gt (Nat.lt_of_lt_of_le (by decide : 0 < 2) hd)
  let Bw : Matrix (Fin d × Fin d) (Fin d) ℝ :=
    fun jk m => if jk = (m, m) then 1 else 0
  have hXw : flattenX (whiteCopySpider d) * Bw = 1 := by
    ext i m
    rw [Matrix.mul_apply, Finset.sum_eq_single (m, m)]
    · by_cases him : i = m
      · subst him; simp [flattenX, whiteCopySpider, Bw]
      · simp [flattenX, whiteCopySpider, Bw, him]
    · intro jk _ hjk; simp [Bw, hjk]
    · intro hm; exact absurd (Finset.mem_univ (m, m)) hm
  have hYXw : flattenY (whiteCopySpider d) = flattenX (whiteCopySpider d) := by
    ext j ki
    simp only [flattenY, flattenX, whiteCopySpider]
    congr 1
    refine propext ⟨?_, ?_⟩
    · rintro ⟨h1, h2⟩; exact ⟨h2, (h1.trans h2).symm⟩
    · rintro ⟨h1, h2⟩; exact ⟨(h1.trans h2).symm, h1⟩
  have hZXw : flattenZ (whiteCopySpider d) = flattenX (whiteCopySpider d) := by
    ext k ij
    simp only [flattenZ, flattenX, whiteCopySpider]
    congr 1
    refine propext ⟨?_, ?_⟩
    · rintro ⟨h1, h2⟩; exact ⟨(h1.trans h2).symm, h1⟩
    · rintro ⟨h1, h2⟩; exact ⟨h2, (h1.trans h2).symm⟩
  have hrXw := rank_eq_of_right_inverse _ Bw hXw
  let i₀ : Fin d := ⟨0, Nat.pos_of_ne_zero hd_ne⟩
  let i₁ : Fin d := ⟨1, Nat.lt_of_lt_of_le (by norm_num) hd⟩
  let colMap : Fin d → Fin d × Fin d :=
    fun m => if (m : ℕ) = 0 then (i₁, i₁) else (i₀, m)
  let Bu : Matrix (Fin d × Fin d) (Fin d) ℝ :=
    fun jk m => if jk = colMap m then 1 else 0
  have hXu : flattenX (threeWireTensor d) * Bu = 1 := by
    ext i m
    rw [Matrix.mul_apply, Finset.sum_eq_single (colMap m)]
    · simp only [Bu, ↓reduceIte, mul_one, flattenX]
      by_cases hm0 : (m : ℕ) = 0
      · have hm_eq : m = i₀ := Fin.ext hm0
        subst hm_eq
        have h0 : ((i₀ : Fin d) : ℕ) = 0 := rfl
        simp only [colMap, h0, ↓reduceIte, threeWireTensor, i₁]
        by_cases hi0 : (i : ℕ) = 0
        · have hi_eq : i = i₀ := Fin.ext hi0
          rw [hi_eq, Matrix.one_apply_eq]
          norm_num [i₀]
        · have hne : i ≠ i₀ := fun h => hi0 (congrArg Fin.val h)
          rw [Matrix.one_apply_ne hne]
          simp [hi0]
      · simp only [colMap, hm0, ↓reduceIte, threeWireTensor, i₀]
        by_cases him : i = m
        · subst him
          rw [Matrix.one_apply_eq]
          simp [hm0]
        · rw [Matrix.one_apply_ne him]
          have hmi : m ≠ i := Ne.symm him
          simp [hm0, hmi]
    · intro jk _ hjk; simp [Bu, hjk]
    · intro hm; exact absurd (Finset.mem_univ (colMap m)) hm
  have hYXu : flattenY (threeWireTensor d) = flattenX (threeWireTensor d) := by
    ext j ki
    change threeWireTensor d ki.2 j ki.1 = threeWireTensor d j ki.1 ki.2
    rw [threeWireTensor_cyclic d ki.2 j ki.1]
  have hZYu : flattenZ (threeWireTensor d) = flattenY (threeWireTensor d) := by
    ext k ij
    change threeWireTensor d ij.1 ij.2 k = threeWireTensor d ij.2 k ij.1
    rw [threeWireTensor_cyclic d ij.1 ij.2 k]
  have hrXu := rank_eq_of_right_inverse _ Bu hXu
  exact ⟨hrXw, hYXw ▸ hrXw, hZXw ▸ hrXw, hrXu, hYXu ▸ hrXu, (hZYu.trans hYXu) ▸ hrXu⟩

def sharedTriangleCost (d : ℕ) : ℝ :=
  (3 / 2 : ℝ) * Real.logb 2 (d : ℝ)

def pairwiseThreeWireCostBound (d : ℕ) : ℝ :=
  Real.logb 2 ((d : ℝ) - 1) + (3 / 2 : ℝ) * Real.logb 2 3

theorem strict_cost_separation_above_27 {d : ℕ} (hd : 27 ≤ d) :
    pairwiseThreeWireCostBound d < sharedTriangleCost d := by
  have hdR : (27 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  have hd_pos : 0 < (d : ℝ) := by linarith
  have hd1_pos : 0 < (d : ℝ) - 1 := by linarith
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hpoly : 27 * ((d : ℝ) - 1) ^ 2 < (d : ℝ) ^ 3 := by
    have hid : (d : ℝ) ^ 3 - 27 * ((d : ℝ) - 1) ^ 2 =
        ((d : ℝ) - 27) * (d : ℝ) ^ 2 + (54 * (d : ℝ) - 27) := by ring
    have h1 : 0 ≤ ((d : ℝ) - 27) * (d : ℝ) ^ 2 :=
      mul_nonneg (by linarith) (sq_nonneg _)
    have h2 : 0 < 54 * (d : ℝ) - 27 := by linarith
    linarith
  have hlog_ineq : Real.log (27 * ((d : ℝ) - 1) ^ 2) < Real.log ((d : ℝ) ^ 3) :=
    Real.log_lt_log (by positivity) hpoly
  have h27 : (27 : ℝ) = (3 : ℝ) ^ 3 := by norm_num
  rw [h27, Real.log_mul (by norm_num) (pow_ne_zero 2 hd1_pos.ne'),
    Real.log_pow, Real.log_pow, Real.log_pow] at hlog_ineq
  unfold pairwiseThreeWireCostBound sharedTriangleCost
  change Real.log ((d : ℝ) - 1) / Real.log 2 + (3 / 2 : ℝ) * (Real.log 3 / Real.log 2) <
    (3 / 2 : ℝ) * (Real.log (d : ℝ) / Real.log 2)
  have hdiv : (2 * Real.log ((d : ℝ) - 1) + 3 * Real.log 3) / (2 * Real.log 2) <
      (3 * Real.log (d : ℝ)) / (2 * Real.log 2) := by
    refine div_lt_div_of_pos_right ?_ (by positivity)
    push_cast at hlog_ineq
    linarith
  linarith [show Real.log ((d : ℝ) - 1) / Real.log 2 + (3 / 2 : ℝ) * (Real.log 3 / Real.log 2) =
      (2 * Real.log ((d : ℝ) - 1) + 3 * Real.log 3) / (2 * Real.log 2) by
        field_simp [hlog2.ne'],
    show (3 / 2 : ℝ) * (Real.log (d : ℝ) / Real.log 2) =
      (3 * Real.log (d : ℝ)) / (2 * Real.log 2) by
        field_simp [hlog2.ne']]

theorem consequence_no_approximate_pairwise_simulation_of_shared_spider
    {d : ℕ} (hd : 27 ≤ d)
    (diamLogD Δlog3 : ℝ) (P α β : ℕ → ℝ)
    (hbound : ∀ n : ℕ, 1 ≤ n → α n + β n < 1 →
      (1 - α n - β n) * ((n : ℝ) * sharedTriangleCost d - P n) ≤
        (α n + β n) * ((n : ℝ) * diamLogD) + Δlog3)
    (hα : Filter.Tendsto α Filter.atTop (nhds 0))
    (hβ : Filter.Tendsto β Filter.atTop (nhds 0)) :
    ((flattenX (whiteCopySpider d)).rank = (flattenX (threeWireTensor d)).rank ∧
      (flattenY (whiteCopySpider d)).rank = (flattenY (threeWireTensor d)).rank ∧
      (flattenZ (whiteCopySpider d)).rank = (flattenZ (threeWireTensor d)).rank) ∧
    (∀ᶠ n : ℕ in Filter.atTop, pairwiseThreeWireCostBound d < P n / (n : ℝ)) := by
  have hranks := bipartite_cut_ranks_indistinguishable (by omega : 2 ≤ d)
  refine ⟨⟨hranks.1.trans hranks.2.2.2.1.symm,
    hranks.2.1.trans hranks.2.2.2.2.1.symm,
    hranks.2.2.1.trans hranks.2.2.2.2.2.symm⟩, ?_⟩
  have hstrict := strict_cost_separation_above_27 hd
  let ε : ℝ := (sharedTriangleCost d - pairwiseThreeWireCostBound d) / 2
  have hε : 0 < ε := by dsimp [ε]; linarith
  have hsum_lim : Filter.Tendsto (fun n => α n + β n) Filter.atTop (nhds 0) := by
    simpa using hα.add hβ
  let δ : ℝ := min (1 / 4) (ε / (4 * (|sharedTriangleCost d| + |diamLogD| + 1)))
  have hδ : 0 < δ := lt_min (by norm_num) (div_pos hε (by positivity))
  have hev_ab : ∀ᶠ n : ℕ in Filter.atTop, |α n + β n| < δ := by
    filter_upwards [hsum_lim (Metric.ball_mem_nhds 0 hδ)] with n hn
    simpa [Real.dist_eq] using hn
  obtain ⟨N₀, hN₀⟩ := exists_nat_gt (max 1 (2 * |Δlog3| / ε))
  filter_upwards [hev_ab, Filter.eventually_ge_atTop N₀] with n hab hn
  have hn1_R : (1 : ℝ) < (n : ℝ) :=
    lt_of_le_of_lt (le_max_left _ _) (lt_of_lt_of_le hN₀ (by exact_mod_cast hn))
  have hn1 : 1 ≤ n := by exact_mod_cast hn1_R.le
  have hn_pos : 0 < (n : ℝ) := lt_trans zero_lt_one hn1_R
  have hab_lt_q : α n + β n < 1 / 4 :=
    lt_of_le_of_lt (le_abs_self _) (lt_of_lt_of_le hab (min_le_left _ _))
  have htheta_pos : 0 < 1 - α n - β n := by linarith
  have hmain := hbound n hn1 (by linarith)
  have hdiv_n : sharedTriangleCost d - P n / (n : ℝ) ≤
      ((α n + β n) * diamLogD + Δlog3 / (n : ℝ)) / (1 - α n - β n) := by
    refine (le_div_iff₀' htheta_pos).mpr ?_
    have hmul := div_le_div_of_nonneg_right hmain hn_pos.le
    have hL : (1 - α n - β n) * ((n : ℝ) * sharedTriangleCost d - P n) / (n : ℝ) =
        (1 - α n - β n) * (sharedTriangleCost d - P n / (n : ℝ)) := by
      field_simp [hn_pos.ne']
    have hR : ((α n + β n) * ((n : ℝ) * diamLogD) + Δlog3) / (n : ℝ) =
        (α n + β n) * diamLogD + Δlog3 / (n : ℝ) := by
      field_simp [hn_pos.ne']
    rwa [hL, hR] at hmul
  have hab_abs : |α n + β n| ≤ ε / (4 * (|sharedTriangleCost d| + |diamLogD| + 1)) :=
    le_trans hab.le (min_le_right _ _)
  have hterm1 : (α n + β n) * diamLogD ≤ ε / 4 := by
    calc (α n + β n) * diamLogD ≤ |α n + β n| * |diamLogD| := by
          rw [← abs_mul]; exact le_abs_self _
      _ ≤ (ε / (4 * (|sharedTriangleCost d| + |diamLogD| + 1))) *
            (|sharedTriangleCost d| + |diamLogD| + 1) := by
          refine mul_le_mul hab_abs ?_ (abs_nonneg _) (div_nonneg hε.le (by positivity))
          linarith [abs_nonneg (sharedTriangleCost d)]
      _ = ε / 4 := by
          have hne : |sharedTriangleCost d| + |diamLogD| + 1 ≠ 0 := by positivity
          field_simp [hne]
  have hterm2 : Δlog3 / (n : ℝ) ≤ ε / 2 := by
    have hn_gt : 2 * |Δlog3| / ε < (n : ℝ) :=
      lt_of_le_of_lt (le_max_right _ _) (lt_of_lt_of_le hN₀ (by exact_mod_cast hn))
    have hmul : 2 * |Δlog3| < ε * (n : ℝ) := by
      have h := (div_lt_iff₀ hε).mp hn_gt; linarith
    rw [div_le_div_iff₀ hn_pos (by norm_num)]
    linarith [le_abs_self Δlog3]
  have hquot : ((α n + β n) * diamLogD + Δlog3 / (n : ℝ)) / (1 - α n - β n) ≤ ε := by
    rw [div_le_iff₀ htheta_pos]
    nlinarith
  dsimp [ε] at hquot
  linarith

end Consequence1_BipartiteRankBlindnessAndApproximateSimulationImpossibility

section Consequence2_BoundaryRecoveryCroftonAndHorizonFiniteness

theorem consequence_bulk_uniquely_determined_by_twisted_boundary {d : ℕ} :
    ∀ (L : ℕ) (b₀ : ZMod d) (side : Fin L → ZMod d) (ε : Fin L → (ZMod d)ˣ),
      ∃! u : Fin (L + 1) → ZMod d,
        u 0 = b₀ ∧
        ∀ k : Fin L, u k.castSucc + side k + (ε k : ZMod d) * u k.succ = 0
  | 0, b₀, _, _ => by
      refine ⟨fun _ => b₀, ⟨rfl, fun k => Fin.elim0 k⟩, ?_⟩
      rintro v ⟨hv0, _⟩
      ext j
      have hj : j = 0 := Fin.ext (by have := j.isLt; omega)
      rw [hj, hv0]
  | L + 1, b₀, side, ε => by
      let b₁ : ZMod d := -(↑((ε 0)⁻¹) * (b₀ + side 0))
      obtain ⟨u', ⟨hu'0, hu'step⟩, hu'uniq⟩ :=
        consequence_bulk_uniquely_determined_by_twisted_boundary L b₁
          (fun k => side k.succ) (fun k => ε k.succ)
      let u : Fin (L + 2) → ZMod d := fun j =>
        if h : (j : ℕ) = 0 then b₀ else u' ⟨(j : ℕ) - 1, by have := j.isLt; omega⟩
      have hu0 : u 0 = b₀ := by simp [u]
      have hustep : ∀ k : Fin (L + 1),
          u k.castSucc + side k + (ε k : ZMod d) * u k.succ = 0 := by
        intro k
        by_cases hk0 : (k : ℕ) = 0
        · have hk : k = 0 := Fin.ext hk0
          subst hk
          have hcs : u (0 : Fin (L + 1)).castSucc = b₀ := by simp [u]
          have hsc : u (0 : Fin (L + 1)).succ = b₁ := by
            have h1 : (((0 : Fin (L + 1)).succ : Fin (L + 2)) : ℕ) = 1 := rfl
            have hidx : (⟨1 - 1, by omega⟩ : Fin (L + 1)) = 0 := rfl
            dsimp [u]
            simpa using hu'0
          rw [hcs, hsc]
          dsimp [b₁]
          rw [mul_neg, ← mul_assoc, Units.mul_inv, one_mul, add_neg_cancel]
        · let m : Fin L := ⟨(k : ℕ) - 1, by have := k.isLt; omega⟩
          have hkm : k = m.succ := Fin.ext (by simp [m]; omega)
          have hcs : u k.castSucc = u' m.castSucc := by
            dsimp [u]
            simp only [hk0, ↓reduceIte]
            congr 1
          have hsc : u k.succ = u' m.succ := by
            dsimp [u]
            exact congrArg u' hkm
          rw [hcs, hsc, hkm]
          exact hu'step m
      refine ⟨u, ⟨hu0, hustep⟩, ?_⟩
      rintro v ⟨hv0, hvstep⟩
      have hv1 : v 1 = b₁ := by
        have h0 := hvstep 0
        have hcs0 : (0 : Fin (L + 1)).castSucc = 0 := rfl
        have hsc0 : (0 : Fin (L + 1)).succ = 1 := rfl
        rw [hcs0, hsc0, hv0] at h0
        have h1 : (ε 0 : ZMod d) * v 1 = -(b₀ + side 0) := eq_neg_of_add_eq_zero_right h0
        calc v 1 = (↑((ε 0)⁻¹) * (ε 0 : ZMod d)) * v 1 := by rw [Units.inv_mul, one_mul]
          _ = ↑((ε 0)⁻¹) * ((ε 0 : ZMod d) * v 1) := mul_assoc _ _ _
          _ = b₁ := by rw [h1, mul_neg]
      have hv'_eq : (fun i : Fin (L + 1) => v i.succ) = u' := by
        apply hu'uniq
        refine ⟨hv1, fun m => ?_⟩
        have hm := hvstep m.succ
        have hcs_eq : (m.succ).castSucc = m.castSucc.succ := rfl
        rw [hcs_eq] at hm
        exact hm
      ext j
      by_cases hj0 : (j : ℕ) = 0
      · have hj : j = 0 := Fin.ext hj0
        rw [hj, hv0, hu0]
      · let i : Fin (L + 1) := ⟨(j : ℕ) - 1, by have := j.isLt; omega⟩
        have hj : j = i.succ := Fin.ext (by simp [i]; omega)
        rw [hj, congrFun hv'_eq i]
        dsimp [u]

def euclidNorm2 (v : Fin 2 → ℝ) : ℝ :=
  Real.sqrt (v 0 ^ 2 + v 1 ^ 2)

def proj2 (p : Fin 2 → ℝ) (θ : ℝ) : ℝ :=
  p 0 * Real.cos θ + p 1 * Real.sin θ

def triangleWidth (p₁ p₂ p₃ : Fin 2 → ℝ) (θ : ℝ) : ℝ :=
  max (proj2 p₁ θ) (max (proj2 p₂ θ) (proj2 p₃ θ)) -
    min (proj2 p₁ θ) (min (proj2 p₂ θ) (proj2 p₃ θ))

private theorem three_point_range_id (a b c : ℝ) :
    max a (max b c) - min a (min b c) =
      (1 / 2 : ℝ) * (|a - b| + |b - c| + |c - a|) := by
  rcases le_total a b with hab | hba <;>
    rcases le_total b c with hbc | hcb <;>
    rcases le_total a c with hac | hca
  · rw [max_eq_right hbc, max_eq_right hac, min_eq_left hbc, min_eq_left hab,
      abs_of_nonpos (by linarith), abs_of_nonpos (by linarith), abs_of_nonneg (by linarith)]; ring
  · have h1 : a = b := by linarith
    have h2 : b = c := by linarith
    subst h1; subst h2; simp
  · rw [max_eq_left hcb, max_eq_right hab, min_eq_right hcb, min_eq_left hac,
      abs_of_nonpos (by linarith), abs_of_nonneg (by linarith), abs_of_nonneg (by linarith)]; ring
  · rw [max_eq_left hcb, max_eq_right hab, min_eq_right hcb, min_eq_right hca,
      abs_of_nonpos (by linarith), abs_of_nonneg (by linarith), abs_of_nonpos (by linarith)]; ring
  · rw [max_eq_right hbc, max_eq_right hac, min_eq_left hbc, min_eq_right hba,
      abs_of_nonneg (by linarith), abs_of_nonpos (by linarith), abs_of_nonneg (by linarith)]; ring
  · rw [max_eq_right hbc, max_eq_left hca, min_eq_left hbc, min_eq_right hba,
      abs_of_nonneg (by linarith), abs_of_nonpos (by linarith), abs_of_nonpos (by linarith)]; ring
  · have h1 : a = b := by linarith
    have h2 : b = c := by linarith
    subst h1; subst h2; simp
  · rw [max_eq_left hcb, max_eq_left hba, min_eq_right hcb, min_eq_right (le_trans hcb hba),
      abs_of_nonneg (by linarith), abs_of_nonneg (by linarith), abs_of_nonpos (by linarith)]; ring

private theorem integral_abs_proj2 (v : Fin 2 → ℝ) :
    (∫ θ in (0 : ℝ)..Real.pi, |proj2 v θ|) = 2 * euclidNorm2 v := by
  have hint_cos : (∫ θ in (0 : ℝ)..Real.pi, |Real.cos θ|) = 2 := by
    have hpi : 0 < Real.pi := Real.pi_pos
    have h1 : IntervalIntegrable (fun θ => |Real.cos θ|) volume 0 (Real.pi / 2) :=
      (Real.continuous_cos.abs).intervalIntegrable _ _
    have h2 : IntervalIntegrable (fun θ => |Real.cos θ|) volume (Real.pi / 2) Real.pi :=
      (Real.continuous_cos.abs).intervalIntegrable _ _
    rw [← intervalIntegral.integral_add_adjacent_intervals h1 h2]
    have hL : (∫ θ in (0 : ℝ)..(Real.pi / 2), |Real.cos θ|) = 1 := by
      have he : (∫ θ in (0 : ℝ)..(Real.pi / 2), |Real.cos θ|) =
          ∫ θ in (0 : ℝ)..(Real.pi / 2), Real.cos θ := by
        apply intervalIntegral.integral_congr
        intro θ hθ
        rw [Set.uIcc_of_le (by positivity)] at hθ
        exact abs_of_nonneg (Real.cos_nonneg_of_mem_Icc ⟨by linarith [Real.pi_pos, hθ.1], hθ.2⟩)
      rw [he, intervalIntegral.integral_eq_sub_of_hasDerivAt
        (fun x _ => Real.hasDerivAt_sin x) (Real.continuous_cos.intervalIntegrable _ _),
        Real.sin_pi_div_two, Real.sin_zero, sub_zero]
    have hR : (∫ θ in (Real.pi / 2)..Real.pi, |Real.cos θ|) = 1 := by
      have he : (∫ θ in (Real.pi / 2)..Real.pi, |Real.cos θ|) =
          ∫ θ in (Real.pi / 2)..Real.pi, -Real.cos θ := by
        apply intervalIntegral.integral_congr
        intro θ hθ
        rw [Set.uIcc_of_le (by linarith [Real.pi_pos])] at hθ
        have hs : 0 ≤ Real.cos (Real.pi - θ) :=
          Real.cos_nonneg_of_mem_Icc ⟨by linarith [hθ.2, Real.pi_pos], by linarith [hθ.1]⟩
        rw [Real.cos_pi_sub] at hs
        exact abs_of_nonpos (by linarith)
      rw [he, intervalIntegral.integral_eq_sub_of_hasDerivAt
        (fun x _ => (Real.hasDerivAt_sin x).neg)
        (Real.continuous_cos.neg.intervalIntegrable _ _)]
      change -Real.sin Real.pi - -Real.sin (Real.pi / 2) = 1
      rw [Real.sin_pi, Real.sin_pi_div_two]
      ring
    rw [hL, hR]; norm_num
  let z : ℂ := ⟨v 0, v 1⟩
  have hpolar := Complex.norm_mul_cos_add_sin_mul_I z
  have hre : ‖z‖ * Real.cos z.arg = v 0 := by simp [z]
  have him : ‖z‖ * Real.sin z.arg = v 1 := by simp [z]
  have hnorm : ‖z‖ = euclidNorm2 v := by
    rw [← Real.sqrt_sq (norm_nonneg z), Complex.sq_norm]
    simp [z, euclidNorm2, Complex.normSq_apply, sq]
  have hfun : (fun θ : ℝ => |proj2 v θ|) = fun θ : ℝ => ‖z‖ * |Real.cos (θ - z.arg)| := by
    funext θ; unfold proj2; rw [← hre, ← him]
    have hc : ‖z‖ * Real.cos z.arg * Real.cos θ + ‖z‖ * Real.sin z.arg * Real.sin θ =
        ‖z‖ * Real.cos (θ - z.arg) := by rw [Real.cos_sub]; ring
    rw [hc, abs_mul, abs_of_nonneg (norm_nonneg z)]
  have hper : Function.Periodic (fun u : ℝ => |Real.cos u|) Real.pi := fun u => by
    dsimp; rw [Real.cos_add_pi, abs_neg]
  rw [hfun, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_comp_sub_right (fun u : ℝ => |Real.cos u|) z.arg,
    show (0 : ℝ) - z.arg = -z.arg by ring,
    show Real.pi - z.arg = -z.arg + Real.pi by ring,
    hper.intervalIntegral_add_eq (-z.arg) 0, zero_add, hint_cos, hnorm, mul_comm]

theorem consequence_noncollinear_strict_perimeter_excess {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    let p₁ : Fin 2 → ℝ := ![0, 0]
    let p₂ : Fin 2 → ℝ := ![1, 0]
    let pCol : Fin 2 → ℝ := ![t, 0]
    let pTri : Fin 2 → ℝ := ![1 / 2, Real.sqrt 3 / 2]
    (1 / 2 : ℝ) * (∫ θ in (0 : ℝ)..Real.pi, triangleWidth p₁ p₂ pCol θ) = 1 ∧
      (1 / 2 : ℝ) * (∫ θ in (0 : ℝ)..Real.pi, triangleWidth p₁ p₂ pTri θ) = 3 / 2 ∧
      (1 / 2 : ℝ) * (∫ θ in (0 : ℝ)..Real.pi, triangleWidth p₁ p₂ pCol θ) <
        (1 / 2 : ℝ) * (∫ θ in (0 : ℝ)..Real.pi, triangleWidth p₁ p₂ pTri θ) := by
  intro p₁ p₂ pCol pTri
  have hcrofton : ∀ a b c : Fin 2 → ℝ,
      (1 / 2 : ℝ) * (∫ θ in (0 : ℝ)..Real.pi, triangleWidth a b c θ) =
        (1 / 2 : ℝ) * (euclidNorm2 (a - b) + euclidNorm2 (b - c) + euclidNorm2 (c - a)) := by
    intro a b c
    have hfun : (fun θ => triangleWidth a b c θ) =
        fun θ => (1 / 2 : ℝ) *
          (|proj2 (a - b) θ| + |proj2 (b - c) θ| + |proj2 (c - a) θ|) := by
      funext θ; unfold triangleWidth; rw [three_point_range_id]
      congr 2
      · congr 1 <;> (congr 1; simp [proj2]; ring)
      · congr 1; simp [proj2]; ring
    have hint : ∀ v : Fin 2 → ℝ, IntervalIntegrable (fun θ => |proj2 v θ|) volume 0 Real.pi :=
      fun v => (((continuous_const.mul Real.continuous_cos).add
        (continuous_const.mul Real.continuous_sin)).abs).intervalIntegrable _ _
    rw [hfun, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_add ((hint (a - b)).add (hint (b - c))) (hint (c - a)),
      intervalIntegral.integral_add (hint (a - b)) (hint (b - c)),
      integral_abs_proj2, integral_abs_proj2, integral_abs_proj2]
    ring
  have hCol : (1 / 2 : ℝ) * (∫ θ in (0 : ℝ)..Real.pi, triangleWidth p₁ p₂ pCol θ) = 1 := by
    rw [hcrofton]
    have n1 : euclidNorm2 (p₁ - p₂) = 1 := by unfold euclidNorm2; simp [p₁, p₂]
    have n2 : euclidNorm2 (p₂ - pCol) = 1 - t := by
      unfold euclidNorm2
      have hnonneg : 0 ≤ 1 - t := sub_nonneg.mpr ht1
      simp [p₂, pCol, Real.sqrt_sq hnonneg]
    have n3 : euclidNorm2 (pCol - p₁) = t := by
      unfold euclidNorm2; simp [p₁, pCol, Real.sqrt_sq ht0]
    rw [n1, n2, n3]; ring
  have hTri : (1 / 2 : ℝ) * (∫ θ in (0 : ℝ)..Real.pi, triangleWidth p₁ p₂ pTri θ) = 3 / 2 := by
    rw [hcrofton]
    have n1 : euclidNorm2 (p₁ - p₂) = 1 := by unfold euclidNorm2; simp [p₁, p₂]
    have n2 : euclidNorm2 (p₂ - pTri) = 1 := by
      unfold euclidNorm2
      have h : (p₂ - pTri) 0 ^ 2 + (p₂ - pTri) 1 ^ 2 = 1 := by
        simp [p₂, pTri, div_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]; norm_num
      rw [h, Real.sqrt_one]
    have n3 : euclidNorm2 (pTri - p₁) = 1 := by
      unfold euclidNorm2
      have h : (pTri - p₁) 0 ^ 2 + (pTri - p₁) 1 ^ 2 = 1 := by
        simp [p₁, pTri, div_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]; norm_num
      rw [h, Real.sqrt_one]
    rw [n1, n2, n3]; norm_num
  exact ⟨hCol, hTri, by rw [hCol, hTri]; norm_num⟩

def lqgAreaSpectrum {k : ℕ} (γ lP : ℝ) (twoJ : Fin k → ℕ) : ℝ :=
  8 * Real.pi * γ * lP ^ 2 *
    ∑ l : Fin k, Real.sqrt (((twoJ l : ℝ) / 2) * (((twoJ l : ℝ) / 2) + 1))

theorem consequence_horizon_puncture_count_bounded_by_area
    {k : ℕ} {γ lP ABH : ℝ} (hγ : 0 < γ) (hlP : 0 < lP)
    (twoJ : Fin k → ℕ) (hactive : ∀ l : Fin k, 1 ≤ twoJ l)
    (harea : lqgAreaSpectrum γ lP twoJ ≤ ABH) :
    let amin := 4 * Real.sqrt 3 * Real.pi * γ * lP ^ 2
    0 < amin ∧ (k : ℝ) ≤ ABH / amin := by
  intro amin
  have hpi : 0 < Real.pi := Real.pi_pos
  have hsqrt3 : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  have hamin_pos : 0 < amin := by dsimp [amin]; positivity
  have hterm : ∀ l : Fin k,
      Real.sqrt 3 / 2 ≤ Real.sqrt (((twoJ l : ℝ) / 2) * (((twoJ l : ℝ) / 2) + 1)) := by
    intro l
    have h1 : (1 : ℝ) ≤ (twoJ l : ℝ) := by exact_mod_cast hactive l
    have h34 : Real.sqrt 3 / 2 = Real.sqrt (3 / 4) := by
      rw [Real.sqrt_div (by norm_num : (0 : ℝ) ≤ 3)]
      have hs : Real.sqrt (4 : ℝ) = 2 := by
        nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 4), Real.sqrt_nonneg (4 : ℝ)]
      rw [hs]
    rw [h34]
    exact Real.sqrt_le_sqrt (by nlinarith)
  have hsum : (k : ℝ) * (Real.sqrt 3 / 2) ≤
      ∑ l : Fin k, Real.sqrt (((twoJ l : ℝ) / 2) * (((twoJ l : ℝ) / 2) + 1)) := by
    calc (k : ℝ) * (Real.sqrt 3 / 2)
        = ∑ _l : Fin k, (Real.sqrt 3 / 2) := by simp
      _ ≤ ∑ l : Fin k, Real.sqrt (((twoJ l : ℝ) / 2) * (((twoJ l : ℝ) / 2) + 1)) :=
          Finset.sum_le_sum fun l _ => hterm l
  have hfac : 0 < 8 * Real.pi * γ * lP ^ 2 := by
    exact mul_pos (mul_pos (mul_pos (by norm_num) hpi) hγ)
      (sq_pos_of_pos hlP)
  have hmul : (k : ℝ) * amin ≤ lqgAreaSpectrum γ lP twoJ := by
    unfold lqgAreaSpectrum
    calc (k : ℝ) * amin
        = (8 * Real.pi * γ * lP ^ 2) * ((k : ℝ) * (Real.sqrt 3 / 2)) := by dsimp [amin]; ring
      _ ≤ (8 * Real.pi * γ * lP ^ 2) *
            ∑ l : Fin k, Real.sqrt (((twoJ l : ℝ) / 2) * (((twoJ l : ℝ) / 2) + 1)) :=
          mul_le_mul_of_nonneg_left hsum hfac.le
  exact ⟨hamin_pos, (le_div_iff₀ hamin_pos).mpr (hmul.trans harea)⟩

end Consequence2_BoundaryRecoveryCroftonAndHorizonFiniteness

section Consequence3_EmergentCausalityEnergyHemispheresAndPlabicDuality

def twistorNorm (ω π : Fin 2 → ℂ) : ℝ :=
  2 * (star π ⬝ᵥ ω).re

theorem consequence_disjoint_celestial_spheres_iff_nonnull_separation
    (X₁ X₂ : Matrix (Fin 2) (Fin 2) ℂ) :
    (∀ π : Fin 2 → ℂ, π ≠ 0 → Complex.I • (X₁ *ᵥ π) ≠ Complex.I • (X₂ *ᵥ π)) ↔
      (X₁ - X₂).det ≠ 0 := by
  rw [← not_iff_not]
  push Not
  rw [← Matrix.exists_mulVec_eq_zero_iff (M := X₁ - X₂)]
  constructor
  · rintro ⟨π, hπ, heq⟩
    refine ⟨π, hπ, ?_⟩
    rw [Matrix.sub_mulVec, smul_right_injective _ Complex.I_ne_zero heq, sub_self]
  · rintro ⟨π, hπ, h0⟩
    rw [Matrix.sub_mulVec, sub_eq_zero] at h0
    exact ⟨π, hπ, by rw [h0]⟩

theorem consequence_particle_antiparticle_twistor_hemisphere_separation
    {X Y : Matrix (Fin 2) (Fin 2) ℂ}
    (hX : X.IsHermitian)
    (hYpos : ∀ v : Fin 2 → ℂ, v ≠ 0 → 0 < (star v ⬝ᵥ (Y *ᵥ v)).re)
    {π : Fin 2 → ℂ} (hπ : π ≠ 0) :
    0 < twistorNorm (Complex.I • ((X - Complex.I • Y) *ᵥ π)) π ∧
      twistorNorm (Complex.I • (X *ᵥ π)) π = 0 ∧
      twistorNorm (Complex.I • ((X + Complex.I • Y) *ᵥ π)) π < 0 := by
  have hreal : (star π ⬝ᵥ (X *ᵥ π)).im = 0 := by
    have hconj : star (star π ⬝ᵥ (X *ᵥ π)) = star π ⬝ᵥ (X *ᵥ π) := by
      calc star (star π ⬝ᵥ (X *ᵥ π))
          = ∑ i : Fin 2, ∑ j : Fin 2, star (X i j) * star (π j) * π i := by
              simp only [dotProduct, Pi.star_apply, Matrix.mulVec, star_sum, star_mul',
                star_star, Finset.mul_sum]
              refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
        _ = ∑ j : Fin 2, star (π j) * ∑ i : Fin 2, Xᴴ j i * π i := by
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun j _ => ?_
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun i _ => ?_
              simp [Matrix.conjTranspose_apply]; ring
        _ = star π ⬝ᵥ (X *ᵥ π) := by rw [hX.eq]; rfl
    have him := congrArg Complex.im hconj
    rw [Complex.star_def, Complex.conj_im] at him
    linarith
  have h0 : twistorNorm (Complex.I • (X *ᵥ π)) π = 0 := by
    unfold twistorNorm
    rw [dotProduct_smul, smul_eq_mul]
    simp only [Complex.mul_re, Complex.I_re, Complex.I_im, zero_mul,
      zero_sub, hreal, neg_zero, mul_zero]
  have hp : 0 < twistorNorm (Complex.I • ((X - Complex.I • Y) *ᵥ π)) π := by
    have hsplit : Complex.I • ((X - Complex.I • Y) *ᵥ π) =
        Complex.I • (X *ᵥ π) + Y *ᵥ π := by
      rw [Matrix.sub_mulVec, Matrix.smul_mulVec, smul_sub, smul_smul, Complex.I_mul_I,
        neg_one_smul, sub_neg_eq_add]
    unfold twistorNorm at h0 ⊢
    rw [hsplit, dotProduct_add, Complex.add_re]
    linarith [hYpos π hπ]
  have hm : twistorNorm (Complex.I • ((X + Complex.I • Y) *ᵥ π)) π < 0 := by
    have hsplit : Complex.I • ((X + Complex.I • Y) *ᵥ π) =
        Complex.I • (X *ᵥ π) - Y *ᵥ π := by
      rw [Matrix.add_mulVec, Matrix.smul_mulVec, smul_add, smul_smul, Complex.I_mul_I,
        neg_one_smul, ← sub_eq_add_neg]
    unfold twistorNorm at h0 ⊢
    rw [hsplit, dotProduct_sub, Complex.sub_re]
    linarith [hYpos π hπ]
  exact ⟨hp, h0, hm⟩

def spinorBracket (a b : Fin 2 → ℂ) : ℂ :=
  a 0 * b 1 - a 1 * b 0

theorem consequence_plabic_crossRatio_channel_duality (l₁ l₂ l₃ l₄ : Fin 2 → ℂ)
    (h14 : spinorBracket l₁ l₄ ≠ 0) (h23 : spinorBracket l₂ l₃ ≠ 0) :
    (spinorBracket l₁ l₂ * spinorBracket l₃ l₄) /
        (spinorBracket l₁ l₄ * spinorBracket l₂ l₃) +
      (spinorBracket l₁ l₃ * spinorBracket l₄ l₂) /
        (spinorBracket l₁ l₄ * spinorBracket l₂ l₃) = -1 := by
  have hden : spinorBracket l₁ l₄ * spinorBracket l₂ l₃ ≠ 0 := mul_ne_zero h14 h23
  rw [← add_div, div_eq_iff hden]
  unfold spinorBracket
  ring

end Consequence3_EmergentCausalityEnergyHemispheresAndPlabicDuality

section Consequence4_AsanoLeeYangCriticalLineAndAdelicPrecisionBarrier

theorem consequence_asano_reciprocal_roots_on_critical_line
    (P : ℂ → ℂ) (N : ℕ)
    (hP0 : P 0 ≠ 0)
    (hext : ∀ z : ℂ, 1 < ‖z‖ → P z ≠ 0)
    (hrecip : ∀ z : ℂ, z ≠ 0 → P z = z ^ N * star (P ((star z)⁻¹))) :
    (∀ z : ℂ, P z = 0 → ‖z‖ = 1) ∧
      (∀ s : ℂ, 1 - s ≠ 0 → P (s / (1 - s)) = 0 → s.re = 1 / 2) := by
  have hunit : ∀ z : ℂ, P z = 0 → ‖z‖ = 1 := by
    intro z hz
    have hzne : z ≠ 0 := fun h0 => hP0 (h0 ▸ hz)
    have hle : ‖z‖ ≤ 1 := by
      by_contra hgt
      push Not at hgt
      exact hext z hgt hz
    have hge : 1 ≤ ‖z‖ := by
      by_contra hlt
      push Not at hlt
      have hpos : 0 < ‖z‖ := norm_pos_iff.mpr hzne
      let w : ℂ := (star z)⁻¹
      have hw_gt : 1 < ‖w‖ := by
        dsimp [w]
        rw [norm_inv, Complex.norm_conj]
        exact (one_lt_inv₀ hpos).mpr hlt
      have hPw : P w ≠ 0 := hext w hw_gt
      have hrec := hrecip z hzne
      rw [hz] at hrec
      have hmul : z ^ N * star (P w) = 0 := hrec.symm
      rcases mul_eq_zero.mp hmul with hzN | hstar0
      · exact hzne (eq_zero_of_pow_eq_zero hzN)
      · exact hPw (star_eq_zero.mp hstar0)
    exact le_antisymm hle hge
  refine ⟨hunit, fun s hs hPs => ?_⟩
  have hnorm1 : ‖s / (1 - s)‖ = 1 := hunit (s / (1 - s)) hPs
  have hden : 0 < ‖1 - s‖ := norm_pos_iff.mpr hs
  rw [norm_div, div_eq_one_iff_eq hden.ne'] at hnorm1
  have hsq : ‖s‖ ^ 2 = ‖1 - s‖ ^ 2 := by rw [hnorm1]
  rw [Complex.sq_norm, Complex.sq_norm, Complex.normSq_apply, Complex.normSq_apply] at hsq
  simp only [Complex.sub_re, Complex.one_re, Complex.sub_im, Complex.one_im, zero_sub] at hsq
  linarith

theorem consequence_simultaneous_approximation_precision_explosion
    {H ρ g : ℝ} (hH : 0 < H) (hρ : 0 < ρ) (hg : 0 < g) (k : ℕ) :
    let Qmin := fun s : ℝ => H / (ρ * s ^ 4)
    Qmin (g / (2 : ℝ) ^ k) = (16 : ℝ) ^ k * Qmin g ∧
      ∀ Q : ℝ, Q < Qmin (g / (2 : ℝ) ^ k) → ¬ (H / (g / (2 : ℝ) ^ k) ^ 4 ≤ ρ * Q) := by
  intro Qmin
  have h2k : (2 : ℝ) ^ k ≠ 0 := pow_ne_zero k (by norm_num)
  have hscale : Qmin (g / (2 : ℝ) ^ k) = (16 : ℝ) ^ k * Qmin g := by
    dsimp [Qmin]
    have h16 : ((2 : ℝ) ^ k) ^ 4 = (16 : ℝ) ^ k := by
      rw [← pow_mul, mul_comm k 4, pow_mul]
      norm_num
    field_simp [hρ.ne', hg.ne', h2k]
    rw [h16]
  refine ⟨hscale, fun Q hQ hle => ?_⟩
  have hQmin : Qmin (g / (2 : ℝ) ^ k) ≤ Q := by
    dsimp [Qmin]
    rw [div_le_iff₀ (mul_pos hρ (pow_pos (div_pos hg (by positivity)) 4))]
    calc
      H = (H / (g / (2 : ℝ) ^ k) ^ 4) * (g / (2 : ℝ) ^ k) ^ 4 := by
        field_simp [hH.ne', hg.ne', h2k]
      _ ≤ (ρ * Q) * (g / (2 : ℝ) ^ k) ^ 4 :=
          mul_le_mul_of_nonneg_right hle (by positivity)
      _ = Q * (ρ * (g / (2 : ℝ) ^ k) ^ 4) := by ring
  linarith

end Consequence4_AsanoLeeYangCriticalLineAndAdelicPrecisionBarrier

end InfoGeometry.Twistor.PlabicTwistedSpinConsequences
