/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog

/-!
# Vanishing regularization on a compact feasible set

Every cluster point minimizes the cost and, among the cost minimizers, the
penalty. For negative entropy the second minimization selects maximum entropy.
The sequence consists of exact regularized minimizers at each temperature.
-/

open Filter
open scoped Topology

namespace InfoGeometry.BalancedAttention

variable {X : Type*} [TopologicalSpace X] [T2Space X]
  {K : Set X} {c h : X → ℝ} {P : ℕ → X} {ε : ℕ → ℝ}

/-- The regularizer selects among cost minimizers, including in the presence of ties. -/
theorem annealing_cluster
    (hK : IsCompact K) (hc : ContinuousOn c K) (hh : ContinuousOn h K)
    (hP : ∀ n, P n ∈ K) (hε : ∀ n, 0 < ε n) (hzero : Tendsto ε atTop (𝓝 0))
    (hmin : ∀ n, IsMinOn (fun y => c y + ε n * h y) K (P n))
    {x : X} (hx : MapClusterPt x atTop P) :
    x ∈ K ∧ IsMinOn c K x ∧ IsMinOn h {y | y ∈ K ∧ IsMinOn c K y} x := by
  have hxK := hK.isClosed.mem_of_mapClusterPt hx (Eventually.of_forall hP)
  obtain ⟨U, hu, hlim⟩ := mapClusterPt_iff_ultrafilter.mp hx
  have hwithin : Tendsto P (U : Filter ℕ) (𝓝[K] x) :=
    tendsto_nhdsWithin_iff.mpr ⟨hlim, Eventually.of_forall hP⟩
  have hcP := (hc x hxK).tendsto.comp hwithin
  have hhP := (hh x hxK).tendsto.comp hwithin
  have hεU := hzero.mono_left hu
  refine ⟨hxK, isMinOn_iff.mpr ?_, isMinOn_iff.mpr ?_⟩
  · intro y hy
    have hleft := hcP.add (hεU.mul hhP)
    have hright := (hεU.mul_const (h y)).const_add (c y)
    simpa only [zero_mul, add_zero] using
      le_of_tendsto_of_tendsto' hleft hright (fun n => isMinOn_iff.mp (hmin n) y hy)
  · rintro y ⟨hy, hymin⟩
    apply le_of_tendsto' hhP
    intro n
    have hcost := isMinOn_iff.mp hymin (P n) (hP n)
    have hbound : c y + ε n * h (P n) ≤ c y + ε n * h y := calc
      _ ≤ c (P n) + ε n * h (P n) := add_le_add hcost le_rfl
      _ ≤ _ := isMinOn_iff.mp (hmin n) y hy
    exact le_of_mul_le_mul_left (le_of_add_le_add_left hbound) (hε n)

/-- A unique minimum of the penalty on the optimal set suffices for convergence. -/
theorem annealing_tendsto_of_unique_selection
    (hK : IsCompact K) (hc : ContinuousOn c K) (hh : ContinuousOn h K)
    (hP : ∀ n, P n ∈ K) (hε : ∀ n, 0 < ε n) (hzero : Tendsto ε atTop (𝓝 0))
    (hmin : ∀ n, IsMinOn (fun y => c y + ε n * h y) K (P n))
    {x : X} (hunique : ∀ y ∈ K, IsMinOn c K y →
      IsMinOn h {z | z ∈ K ∧ IsMinOn c K z} y → y = x) :
    Tendsto P atTop (𝓝 x) := by
  apply hK.tendsto_nhds_of_unique_mapClusterPt (Eventually.of_forall hP)
  intro y hy hcluster
  obtain ⟨_, hcost, hpenalty⟩ := annealing_cluster hK hc hh hP hε hzero hmin hcluster
  exact hunique y hy hcost hpenalty

/-- In particular, a unique cost minimizer is the zero-temperature limit. -/
theorem annealing_tendsto_of_unique
    (hK : IsCompact K) (hc : ContinuousOn c K) (hh : ContinuousOn h K)
    (hP : ∀ n, P n ∈ K) (hε : ∀ n, 0 < ε n) (hzero : Tendsto ε atTop (𝓝 0))
    (hmin : ∀ n, IsMinOn (fun y => c y + ε n * h y) K (P n))
    {x : X} (hunique : ∀ y ∈ K, IsMinOn c K y → y = x) :
    Tendsto P atTop (𝓝 x) :=
  annealing_tendsto_of_unique_selection hK hc hh hP hε hzero hmin
    (fun y hy hcmin _ => hunique y hy hcmin)

end InfoGeometry.BalancedAttention
