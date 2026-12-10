/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import InfoGeometry.LLM.AlignmentPolytope
import InfoGeometry.LLM.EntropySelection
import InfoGeometry.LLM.KrausAttentionReadout
import InfoGeometry.LLM.LogDomainAttention
import Mathlib.Analysis.Convex.Topology
import Mathlib.Topology.Instances.Matrix

/-!
# Balanced attention across classical readouts and alignment polytopes

A positive classical transition table can be recovered by choosing the
temperature-matched log cost. Restricted alignments need a separate constrained
optimization. The limit of exact minimizers selects maximum entropy on the
optimal face, including when the optimum is tied.
-/

noncomputable section
open Filter
open scoped Topology Matrix
namespace InfoGeometry.BalancedAttention
open InfoGeometry.Physics.AmariSinkhornAlternatingProjections
open InfoGeometry.Thermodynamics.SinkhornBirkhoff

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- The balanced classical readout of a full-support channel is the unique
optimizer for C = −ε log T. Zero scores on forbidden entries would be incorrect. -/
theorem kraus_log_cost_gap {κ : Type*} [Fintype κ] (K : κ → Matrix n n ℝ)
    (htrace : ∑ k, (K k)ᵀ * K k = 1) (hunital : ∑ k, K k * (K k)ᵀ = 1)
    (hpos : ∀ i j, 0 < krausTransition K i j)
    (E : RegularizationParam) (P : Matrix n n ℝ) (hP : P ∈ doublyStochastic ℝ n) :
    let T := krausTransition K
    let C := fun i j => -E.eps * Real.log (T i j)
    freeEnergy E C P - freeEnergy E C T = E.eps * matrixKL P T ∧
      freeEnergy E C T ≤ freeEnergy E C P ∧ (freeEnergy E C P = freeEnergy E C T ↔ P = T) := by
  let T := krausTransition K
  let C := fun i j => -E.eps * Real.log (T i j)
  let S : ScalingPotentials n n := ⟨fun _ => 1, fun _ => 1,
    fun _ => zero_lt_one, fun _ => zero_lt_one⟩
  have hT : T ∈ doublyStochastic ℝ n := krausTransition_mem_doublyStochastic K htrace hunital
  have heq : sinkhornCoupling E C S = fun i j => T i j := by
    funext i j
    have hc : -C i j / E.eps = Real.log (T i j) := by
      unfold C
      field_simp [E.eps_ne_zero]
      <;> ring
    simp only [sinkhornCoupling, S, gibbsKernel, one_mul, mul_one, hc]
    exact Real.exp_log (hpos i j)
  have hr (i : n) : rowMass P i = rowMass (sinkhornCoupling E C S) i := by
    rw [heq]
    exact (sum_row_of_mem_doublyStochastic hP i).trans (sum_row_of_mem_doublyStochastic hT i).symm
  have hc (j : n) : colMass P j = colMass (sinkhornCoupling E C S) j := by
    rw [heq]
    exact (sum_col_of_mem_doublyStochastic hP j).trans (sum_col_of_mem_doublyStochastic hT j).symm
  have hg := freeEnergy_gap E C S P hr hc
  have hm := freeEnergy_minimal E C S P (fun _ _ => nonneg_of_mem_doublyStochastic hP) hr hc
  rw [heq] at hg hm
  exact ⟨hg, hm⟩

theorem isCompact_alignmentHull (A : Set (Equiv.Perm n)) :
    IsCompact (alignmentHull A) :=
  ((Set.toFinite A).image (fun σ : Equiv.Perm n => σ.permMatrix ℝ)).isCompact_convexHull ℝ

section Cost
omit [DecidableEq n]

theorem continuous_linearCost (C : TransportPlan n n) :
    Continuous (fun P : Matrix n n ℝ => linearCost C P) := by
  unfold linearCost
  exact continuous_finsetSum _ fun i _ => continuous_finsetSum _ fun j _ =>
    continuous_const.mul (continuous_id.matrix_elem i j)

theorem continuous_negEntropy :
    Continuous (fun P : Matrix n n ℝ => negEntropy P) := by
  unfold negEntropy
  exact continuous_finsetSum _ fun i _ => continuous_finsetSum _ fun j _ =>
    Real.continuous_mul_log.comp (continuous_id.matrix_elem i j)

/-- A single differing entry makes the sum strictly convex, including at zero. -/
theorem strictConvexOn_negEntropy {B : Set (Matrix n n ℝ)} (hB : Convex ℝ B)
    (hn : ∀ P ∈ B, ∀ i j, 0 ≤ P i j) :
    StrictConvexOn ℝ B (fun P => negEntropy P) := by
  refine ⟨hB, ?_⟩
  intro P hP Q hQ hne a b ha hb hab
  have hdiff : ∃ i j, P i j ≠ Q i j := by
    by_contra! h
    exact hne (Matrix.ext h)
  obtain ⟨i, j, hij⟩ := hdiff
  have hle (r s : n) := Real.convexOn_mul_log.2
    (show P r s ∈ Set.Ici (0 : ℝ) from hn P hP r s)
    (show Q r s ∈ Set.Ici (0 : ℝ) from hn Q hQ r s) ha.le hb.le hab
  have hlt := Real.strictConvexOn_mul_log.2
    (show P i j ∈ Set.Ici (0 : ℝ) from hn P hP i j)
    (show Q i j ∈ Set.Ici (0 : ℝ) from hn Q hQ i j) hij ha hb hab
  simp only [negEntropy, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
    Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_lt_sum (fun r _ => Finset.sum_le_sum fun s _ => hle r s)
    ⟨i, Finset.mem_univ i, Finset.sum_lt_sum (fun s _ => hle i s)
      ⟨j, Finset.mem_univ j, hlt⟩⟩

end Cost

/-- Every nonempty set of permitted alignments admits an exact optimizer at
each positive temperature, including when some edges are absent. -/
theorem exists_alignment_minimizer {A : Set (Equiv.Perm n)} (hA : A.Nonempty)
    (C : TransportPlan n n) (E : RegularizationParam) :
    ∃ P ∈ alignmentHull A, IsMinOn (fun Q : Matrix n n ℝ => freeEnergy E C Q)
      (alignmentHull A) P := by
  obtain ⟨σ, hσ⟩ := hA
  have hne : (alignmentHull A).Nonempty :=
    ⟨σ.permMatrix ℝ, (permMatrix_mem_alignmentHull_iff A σ).mpr hσ⟩
  apply (isCompact_alignmentHull A).exists_isMinOn hne
  exact ((continuous_linearCost C).add (continuous_const.mul continuous_negEntropy)).continuousOn

/-- Exact minimizers on an arbitrary alignment hull converge to its
maximum-entropy cost minimizer. No unique assignment hypothesis is needed. -/
theorem alignment_annealing (A : Set (Equiv.Perm n)) (C : TransportPlan n n)
    (E : ℕ → RegularizationParam) (P : ℕ → Matrix n n ℝ)
    (hP : ∀ k, P k ∈ alignmentHull A) (hzero : Tendsto (fun k => (E k).eps) atTop (𝓝 0))
    (hmin : ∀ k, IsMinOn (fun Q : Matrix n n ℝ => freeEnergy (E k) C Q)
      (alignmentHull A) (P k)) :
    ∃ X ∈ alignmentHull A, Tendsto P atTop (𝓝 X) ∧
      IsMinOn (fun Q : Matrix n n ℝ => linearCost C Q) (alignmentHull A) X ∧
      IsMinOn (fun Q : Matrix n n ℝ => negEntropy Q)
        {Y ∈ alignmentHull A | IsMinOn (fun Q : Matrix n n ℝ => linearCost C Q)
          (alignmentHull A) Y} X := by
  let K := alignmentHull A
  let c := fun Q : Matrix n n ℝ => linearCost C Q
  let h := fun Q : Matrix n n ℝ => negEntropy Q
  let B := {Y ∈ K | IsMinOn c K Y}
  have hK : IsCompact K := isCompact_alignmentHull A
  have hcost : ContinuousOn c K := (continuous_linearCost C).continuousOn
  have hh : ContinuousOn h K := continuous_negEntropy.continuousOn
  have hε : ∀ k, 0 < (E k).eps := fun k => (E k).eps_pos
  have hcluster (X : Matrix n n ℝ) (hx : MapClusterPt X atTop P) :
      X ∈ K ∧ IsMinOn c K X ∧ IsMinOn h B X :=
    annealing_cluster hK hcost hh hP hε hzero hmin hx
  obtain ⟨X, hX, hx⟩ := hK.exists_mapClusterPt_of_frequently
    (Eventually.of_forall hP : ∀ᶠ k in atTop, P k ∈ K).frequently
  obtain ⟨_, hcX, hhX⟩ := hcluster X hx
  have hc : ConvexOn ℝ K c := by
    refine ⟨convex_convexHull ℝ _, ?_⟩
    intro U _ V _ a b _ _ _
    apply le_of_eq
    simp only [c, linearCost, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
      mul_add, Finset.sum_add_distrib, Finset.mul_sum]
    congr 1 <;> apply Finset.sum_congr rfl <;> intro i _ <;>
      apply Finset.sum_congr rfl <;> intro j _ <;> ring
  have hB : Convex ℝ B := by
    have heq : B = {Y ∈ K | c Y ≤ c X} := by
      ext Y
      exact ⟨fun hy => ⟨hy.1, isMinOn_iff.mp hy.2 X hX⟩,
        fun hy => ⟨hy.1, isMinOn_iff.mpr fun Z hz => hy.2.trans (isMinOn_iff.mp hcX Z hz)⟩⟩
    rw [heq]
    exact hc.convex_le _
  have hs : StrictConvexOn ℝ B h := strictConvexOn_negEntropy hB
    (fun _ hy _ _ => nonneg_of_mem_doublyStochastic (alignmentHull_subset_doublyStochastic A hy.1))
  refine ⟨X, hX, ?_, hcX, hhX⟩
  apply hK.tendsto_nhds_of_unique_mapClusterPt (Eventually.of_forall hP)
  intro Y hY hy
  obtain ⟨_, hcY, hhY⟩ := hcluster Y hy
  exact hs.eq_of_isMinOn hhY hhX ⟨hY, hcY⟩ ⟨hX, hcX⟩

/-- Tied scores in dimension two. The same strictly fractional solution is
optimal at every positive temperature. -/
theorem tied_two_by_two (E : RegularizationParam) :
    let U : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun _ _ => 1 / 2
    U ∈ doublyStochastic ℝ (Fin 2) ∧
      (∀ σ : Equiv.Perm (Fin 2), U ≠ σ.permMatrix ℝ) ∧
      ∀ P ∈ doublyStochastic ℝ (Fin 2), freeEnergy E 0 U ≤ freeEnergy E 0 P ∧
        (freeEnergy E 0 P = freeEnergy E 0 U ↔ P = U) := by
  let U : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun _ _ => 1 / 2
  let S : ScalingPotentials (Fin 2) (Fin 2) :=
    ⟨fun _ => 1 / 2, fun _ => 1, by intro; norm_num, fun _ => zero_lt_one⟩
  have hu : U ∈ doublyStochastic ℝ (Fin 2) := by
    rw [mem_doublyStochastic_iff_sum]
    refine ⟨?_, ?_, ?_⟩ <;> intros <;> norm_num [U, Fin.sum_univ_two]
  have heq : sinkhornCoupling E 0 S = fun i j => U i j := by
    funext i j
    simp [sinkhornCoupling, S, gibbsKernel, U]
  refine ⟨hu, ?_, ?_⟩
  · intro σ h
    have hx := congrArg (fun X : Matrix (Fin 2) (Fin 2) ℝ => X 0 (σ 0)) h
    norm_num [U, Equiv.Perm.permMatrix, PEquiv.toMatrix_apply, Equiv.toPEquiv_apply] at hx
  · intro P hp
    have hm := freeEnergy_minimal E 0 S P (fun _ _ => nonneg_of_mem_doublyStochastic hp)
      (fun i => by
        rw [heq]
        exact (sum_row_of_mem_doublyStochastic hp i).trans
          (sum_row_of_mem_doublyStochastic hu i).symm)
      (fun j => by
        rw [heq]
        exact (sum_col_of_mem_doublyStochastic hp j).trans
          (sum_col_of_mem_doublyStochastic hu j).symm)
    rw [heq] at hm
    exact hm

end InfoGeometry.BalancedAttention
