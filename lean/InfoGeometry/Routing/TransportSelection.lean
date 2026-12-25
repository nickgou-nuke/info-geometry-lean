/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import InfoGeometry.Optimization.ZeroTemperature
import InfoGeometry.Routing.RectangularLogSinkhorn
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.Tactic.LinearCombination
import Mathlib.Topology.Order.Compact

/-!
# Entropic selection for rectangular transport

Scores are maximized. For fixed feasible marginals the generalized KL against
the Gibbs kernel agrees with the negative regularized objective up to scale
and an additive constant. The limiting optimization allows boundary entries.
In `sinkhorn_then_zero_temperature` the inner iteration converges first for
each fixed temperature. No simultaneous cooling schedule is assumed.
-/

noncomputable section

namespace InfoGeometry.Routing.RectangularLogSinkhorn

open Filter
open scoped Topology
open InfoGeometry.Physics.AmariSinkhornAlternatingProjections
open InfoGeometry.Prequantum.JaynesKLPotential
open InfoGeometry.Optimization.ZeroTemperature

variable {I J : Type*} [Fintype I] [Fintype J] {a : I → ℝ} {b : J → ℝ}

/-- The zero-mass case has the all-zero coupling. Otherwise use the
independence coupling, allowing individual zero rows and columns. -/
theorem transportPolytope_nonempty_iff :
    (transportPolytope a b).Nonempty ↔
      (∀ i, 0 ≤ a i) ∧ (∀ j, 0 ≤ b j) ∧ (∑ i, a i) = ∑ j, b j := by
  constructor
  · rintro ⟨P, hP⟩
    refine ⟨?_, ?_, mass_eq hP⟩
    · intro i
      rw [← hP.2.1 i]
      exact Finset.sum_nonneg fun j _ => hP.1 i j
    · intro j
      rw [← hP.2.2 j]
      exact Finset.sum_nonneg fun i _ => hP.1 i j
  · rintro ⟨ha, hb, hm⟩
    by_cases hz : (∑ i, a i) = 0
    · have az := (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => ha i)).mp hz
      have bz := (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => hb j)).mp (hm.symm.trans hz)
      refine ⟨0, fun _ _ => le_rfl, ?_, ?_⟩
      · intro i
        simp [rowMass, az i (Finset.mem_univ i)]
      · intro j
        simp [colMass, bz j (Finset.mem_univ j)]
    · refine ⟨productCoupling a b, fun i j =>
        div_nonneg (mul_nonneg (ha i) (hb j)) (Finset.sum_nonneg fun k _ => ha k), ?_, ?_⟩
      · intro i
        unfold rowMass productCoupling
        rw [← Finset.sum_div, ← Finset.mul_sum, ← hm, mul_div_cancel_right₀ _ hz]
      · intro j
        unfold colMass productCoupling
        rw [← Finset.sum_div, ← Finset.sum_mul, mul_div_cancel_left₀ _ hz]

def score (S P : TransportPlan I J) : ℝ := ∑ i, ∑ j, P i j * S i j

def entropy (P : TransportPlan I J) : ℝ := ∑ i, ∑ j, Real.negMulLog (P i j)

def optimalFace (S : TransportPlan I J) (a : I → ℝ) (b : J → ℝ) : Set (TransportPlan I J) :=
  {P | P ∈ transportPolytope a b ∧ IsMaxOn (score S) (transportPolytope a b) P}

theorem continuous_score (S : TransportPlan I J) : Continuous (score S) := by
  unfold score
  have hcoord (i : I) (j : J) : Continuous (fun P : TransportPlan I J => P i j) :=
    (continuous_apply j).comp (continuous_apply i)
  exact continuous_finsetSum _ fun i _ => continuous_finsetSum _ fun j _ =>
    (hcoord i j).mul continuous_const

theorem continuous_entropy : Continuous (entropy (I := I) (J := J)) := by
  unfold entropy
  exact continuous_finsetSum _ fun i _ => continuous_finsetSum _ fun j _ =>
    Real.continuous_negMulLog.comp ((continuous_apply j).comp (continuous_apply i))

theorem score_concave (S : TransportPlan I J) :
    ConcaveOn ℝ (transportPolytope a b) (score S) := by
  refine ⟨convex_transportPolytope a b, ?_⟩
  intro P _ Q _ u v _ _ _
  apply le_of_eq
  simp only [score, Pi.add_apply, Pi.smul_apply, smul_eq_mul, add_mul, mul_assoc,
    Finset.sum_add_distrib, Finset.mul_sum]

/-- There is a strict Jensen inequality at some entry whenever the two
couplings differ. Other entries contribute weak inequalities. -/
theorem entropy_strictConcave : StrictConcaveOn ℝ (transportPolytope a b) entropy := by
  refine ⟨convex_transportPolytope a b, ?_⟩
  intro P hP Q hQ hne u v hu hv huv
  have hd : ∃ i j, P i j ≠ Q i j := by
    by_contra h
    apply hne
    funext i j
    exact Classical.byContradiction fun hn => h ⟨i, j, hn⟩
  obtain ⟨r, c, hrc⟩ := hd
  have hw (i : I) (j : J) :
      u * Real.negMulLog (P i j) + v * Real.negMulLog (Q i j) ≤
        Real.negMulLog (u * P i j + v * Q i j) :=
    Real.concaveOn_negMulLog.2 (hP.1 i j) (hQ.1 i j) hu.le hv.le huv
  simp only [entropy, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
    Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_lt_sum (fun i _ => Finset.sum_le_sum fun j _ => hw i j)
    ⟨r, Finset.mem_univ r, Finset.sum_lt_sum (fun j _ => hw r j) ?_⟩
  exact ⟨c, Finset.mem_univ c,
    Real.strictConcaveOn_negMulLog.2 (hP.1 r c) (hQ.1 r c) hrc hu hv huv⟩

theorem existsUnique_entropy_optimum (S : TransportPlan I J)
    (hne : (transportPolytope a b).Nonempty) :
    ∃! Q, Q ∈ optimalFace S a b ∧ IsMaxOn entropy (optimalFace S a b) Q := by
  have hc := compact_transportPolytope a b
  obtain ⟨R, hR, hmax⟩ := hc.exists_isMaxOn hne (continuous_score S).continuousOn
  have hface : IsCompact (optimalFace S a b) := by
    have heq : optimalFace S a b = transportPolytope a b ∩ {P | score S R ≤ score S P} := by
      ext P
      exact ⟨fun h => ⟨h.1, isMaxOn_iff.mp h.2 R hR⟩,
        fun h => ⟨h.1, isMaxOn_iff.mpr fun X hX => (isMaxOn_iff.mp hmax X hX).trans h.2⟩⟩
    rw [heq]
    exact hc.inter_right (isClosed_le continuous_const (continuous_score S))
  obtain ⟨Q, hQ, hH⟩ := hface.exists_isMaxOn ⟨R, hR, hmax⟩ continuous_entropy.continuousOn
  have hstrict : StrictConcaveOn ℝ (optimalFace S a b) entropy :=
    (entropy_strictConcave (a := a) (b := b)).subset (fun _ h => h.1)
      (convex_maximizers (score_concave S))
  exact ⟨Q, ⟨hQ, hH⟩, fun _ h => hstrict.eq_of_isMaxOn h.2 hH h.1 hQ⟩

private theorem scalar_gibbs {ε : ℝ} (he : 0 < ε) (x s : ℝ) :
    ε * scalarKLDivergence x (Real.exp (s / ε)) =
      ε * Real.exp (s / ε) - ε * x - (x * s + ε * Real.negMulLog x) := by
  by_cases hx : x = 0
  · simp [hx, scalarKLDivergence]
  · rw [scalarKLDivergence, Real.log_div hx (Real.exp_pos _).ne', Real.log_exp,
      Real.negMulLog]
    linear_combination -x * (mul_div_cancel₀ s he.ne')

/-- This identity includes zero entries of the competing coupling. -/
theorem matrixKL_gibbs {ε : ℝ} (he : 0 < ε) (S : TransportPlan I J)
    {P : TransportPlan I J} (hP : P ∈ transportPolytope a b) :
    ε * matrixKL P (gibbs ε S) =
      ε * (∑ i, ∑ j, gibbs ε S i j) - ε * (∑ i, a i) - (score S P + ε * entropy P) := by
  have hmass : (∑ i, a i) = ∑ i, ∑ j, P i j :=
    Finset.sum_congr rfl fun i _ => (hP.2.1 i).symm
  rw [hmass]
  simp only [matrixKL, gibbs, score, entropy, Finset.mul_sum, scalar_gibbs he,
    Finset.sum_sub_distrib, Finset.sum_add_distrib]

theorem isMaxOn_of_gibbs_min {ε : ℝ} (he : 0 < ε) (S : TransportPlan I J)
    {Q : TransportPlan I J} (hQ : Q ∈ transportPolytope a b)
    (hmin : ∀ P ∈ transportPolytope a b, matrixKL Q (gibbs ε S) ≤ matrixKL P (gibbs ε S)) :
    IsMaxOn (fun X => score S X + ε * entropy X) (transportPolytope a b) Q := by
  refine isMaxOn_iff.mpr fun P hP => ?_
  have h := mul_le_mul_of_nonneg_left (hmin P hP) he.le
  rw [matrixKL_gibbs he S hQ, matrixKL_gibbs he S hP, sub_le_sub_iff_left] at h
  exact h

/-- Any sequence of exact entropic optimizers selects the unique entropy
maximizer on the optimal face. No uniqueness of the linear optimum is needed. -/
theorem zero_temperature (S : TransportPlan I J) {ε : ℕ → ℝ}
    (hε : Tendsto ε atTop (𝓝 0)) (hpos : ∀ n, 0 < ε n)
    {P : ℕ → TransportPlan I J} (hP : ∀ n, P n ∈ transportPolytope a b)
    (hmax : ∀ n, IsMaxOn (fun X => score S X + ε n * entropy X) (transportPolytope a b) (P n)) :
    ∃ Q ∈ optimalFace S a b, IsMaxOn entropy (optimalFace S a b) Q ∧
      Tendsto P atTop (𝓝 Q) := by
  obtain ⟨Q, hQ, huniq⟩ := existsUnique_entropy_optimum S ⟨P 0, hP 0⟩
  refine ⟨Q, hQ.1, hQ.2, tendsto_of_unique (compact_transportPolytope a b)
    (continuous_score S).continuousOn continuous_entropy.continuousOn hε
    (Eventually.of_forall hpos) (Eventually.of_forall hP) (Eventually.of_forall hmax) ?_⟩
  exact fun X hX hs hH => huniq X ⟨⟨hX, hs⟩, hH⟩

/-- First converge the log-domain iteration for each fixed temperature.
Then send the temperatures to zero. -/
theorem sinkhorn_then_zero_temperature [Nonempty I] [Nonempty J] (S : TransportPlan I J)
    (ha : ∀ i, 0 < a i) (hb : ∀ j, 0 < b j) (hm : ∑ i, a i = ∑ j, b j)
    {ε : ℕ → ℝ} (hε : Tendsto ε atTop (𝓝 0)) (hpos : ∀ n, 0 < ε n) :
    ∃ P : ℕ → TransportPlan I J,
      (∀ n, P n ∈ transportPolytope a b ∧ Tendsto (iteratePlan (ε n) S a b) atTop (𝓝 (P n))) ∧
      ∃ Q ∈ optimalFace S a b, IsMaxOn entropy (optimalFace S a b) Q ∧
        Tendsto P atTop (𝓝 Q) := by
  obtain ⟨P, hP⟩ := Classical.axiomOfChoice fun n =>
    converges_to_KL_projection (hpos n) S ha hb hm
  refine ⟨P, fun n => ⟨(hP n).1, (hP n).2.2.1⟩,
    zero_temperature S hε hpos (fun n => (hP n).1) ?_⟩
  intro n
  exact isMaxOn_of_gibbs_min (hpos n) S (hP n).1 fun X hX =>
    ((hP n).2.2.2 X hX).2.1

end InfoGeometry.Routing.RectangularLogSinkhorn

end
