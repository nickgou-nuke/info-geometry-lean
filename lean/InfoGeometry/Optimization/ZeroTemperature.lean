/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
module

public import Mathlib.Analysis.Convex.Function
public import Mathlib.Order.Filter.Extr
public import Mathlib.Topology.Algebra.Ring.Real
public import Mathlib.Topology.Compactness.Compact
public import Mathlib.Topology.Order.OrderClosed
public import Mathlib.Topology.Separation.Hausdorff

@[expose] public section

/-!
# Selection of score maximizers at zero temperature

The comparison uses the maximized objective `score + ε * H`. For a transport
problem `H` can be Shannon entropy, continuously extended to zero entries.
No condition of strict positivity on limiting plans is used. The variable
filter covers both sequences and a continuous temperature approaching zero
from the right. The hypotheses concern exact optimizers at each temperature.
-/

namespace InfoGeometry.Optimization.ZeroTemperature

open Filter
open scoped Topology

variable {X ι : Type*} {S : Set X} {score H : X → ℝ}

/-- For every positive temperature, the selected plan has regularizer at
least as large as that of every unregularized optimum. -/
theorem regularizer_le_of_optimal {ε : ℝ} (hε : 0 < ε) {x y : X}
    (hx : x ∈ S) (hy : y ∈ S) (hymax : IsMaxOn score S y)
    (hmax : IsMaxOn (fun z => score z + ε * H z) S x) :
    H y ≤ H x := by
  have hscore : score x ≤ score y := isMaxOn_iff.mp hymax x hx
  have hobj : score y + ε * H y ≤ score x + ε * H x := isMaxOn_iff.mp hmax y hy
  exact le_of_mul_le_mul_left
    (le_of_add_le_add_left (hobj.trans (add_le_add hscore le_rfl))) hε

variable [TopologicalSpace X] {l : Filter ι} {ε : ι → ℝ} {P : ι → X} {Q : X}

/-- Every cluster point maximizes the score and then maximizes the regularizer
on the full set of score maximizers. This applies to any convergent subsequence.
Compactness and uniqueness are unnecessary for this implication. -/
theorem selection_of_mapClusterPt (hS : IsClosed S)
    (hs : ContinuousOn score S) (hH : ContinuousOn H S)
    (hε : Tendsto ε l (𝓝 0)) (hpos : ∀ᶠ n in l, 0 < ε n)
    (hP : ∀ᶠ n in l, P n ∈ S)
    (hmax : ∀ᶠ n in l, IsMaxOn (fun x => score x + ε n * H x) S (P n))
    (hc : MapClusterPt Q l P) :
    Q ∈ S ∧ IsMaxOn score S Q ∧ IsMaxOn H {y | y ∈ S ∧ IsMaxOn score S y} Q := by
  have hQ := hS.mem_of_mapClusterPt hc hP
  obtain ⟨u, hu, hlim⟩ := mapClusterPt_iff_ultrafilter.mp hc
  have hPu : Tendsto P (↑u : Filter ι) (𝓝[S] Q) :=
    tendsto_nhdsWithin_iff.mpr ⟨hlim, hP.filter_mono hu⟩
  have h₀ := hε.mono_left hu
  have hscore : Tendsto (fun n => score (P n)) (↑u : Filter ι) (𝓝 (score Q)) :=
    (hs Q hQ).tendsto.comp hPu
  have hent : Tendsto (fun n => H (P n)) (↑u : Filter ι) (𝓝 (H Q)) :=
    (hH Q hQ).tendsto.comp hPu
  refine ⟨hQ, isMaxOn_iff.mpr ?_, isMaxOn_iff.mpr ?_⟩
  · intro y hy
    have hfixed : Tendsto (fun n => score y + ε n * H y) (↑u : Filter ι) (𝓝 (score y)) := by
      simpa only [zero_mul, add_zero] using
        (tendsto_const_nhds (x := score y)).add (h₀.mul (tendsto_const_nhds (x := H y)))
    have hmoving : Tendsto (fun n => score (P n) + ε n * H (P n))
        (↑u : Filter ι) (𝓝 (score Q)) := by
      simpa only [zero_mul, add_zero] using hscore.add (h₀.mul hent)
    exact le_of_tendsto_of_tendsto hfixed hmoving
      ((hmax.filter_mono hu).mono fun _ hn => isMaxOn_iff.mp hn y hy)
  · intro y hy
    apply ge_of_tendsto hent
    exact ((hpos.and (hP.and hmax)).filter_mono hu).mono fun _ hn =>
      regularizer_le_of_optimal hn.1 hn.2.1 hy.1 hy.2 hn.2.2

/-- With a compact feasible set and a unique regularizer maximizer on the
optimal set the entire family converges, even if the raw score has ties. -/
theorem tendsto_of_unique [T2Space X] (hS : IsCompact S)
    (hs : ContinuousOn score S) (hH : ContinuousOn H S)
    (hε : Tendsto ε l (𝓝 0)) (hpos : ∀ᶠ n in l, 0 < ε n)
    (hP : ∀ᶠ n in l, P n ∈ S)
    (hmax : ∀ᶠ n in l, IsMaxOn (fun x => score x + ε n * H x) S (P n))
    (huniq : ∀ x ∈ S, IsMaxOn score S x →
      IsMaxOn H {y | y ∈ S ∧ IsMaxOn score S y} x → x = Q) :
    Tendsto P l (𝓝 Q) := by
  apply hS.tendsto_nhds_of_unique_mapClusterPt hP
  intro x hx hc
  obtain ⟨_, hsx, hHx⟩ :=
    selection_of_mapClusterPt hS.isClosed hs hH hε hpos hP hmax hc
  exact huniq x hx hsx hHx

/-- For a concave score, the score maximizers in the feasible set form
a convex set. Linear transport scores are one instance. -/
theorem convex_maximizers [AddCommMonoid X] [SMul ℝ X] (hc : ConcaveOn ℝ S score) :
    Convex ℝ {y | y ∈ S ∧ IsMaxOn score S y} := by
  intro x hx y hy a b ha hb hab
  refine ⟨hc.1 hx.1 hy.1 ha hb hab, isMaxOn_iff.mpr ?_⟩
  intro z hz
  calc
    score z = a • score z + b • score z := by rw [← add_smul, hab, one_smul]
    _ ≤ a • score x + b • score y :=
      add_le_add (mul_le_mul_of_nonneg_left (isMaxOn_iff.mp hx.2 z hz) ha)
        (mul_le_mul_of_nonneg_left (isMaxOn_iff.mp hy.2 z hz) hb)
    _ ≤ score (a • x + b • y) := hc.2 hx.1 hy.1 ha hb hab

/-- Strict concavity of the regularizer supplies uniqueness. Compactness
supplies a selected limit without assuming the existence of an optimum
of the limiting problem. -/
theorem exists_tendsto_of_strictConcaveOn [T2Space X] [AddCommMonoid X] [SMul ℝ X] [l.NeBot]
    (hS : IsCompact S) (hs : ContinuousOn score S) (hH : ContinuousOn H S)
    (hε : Tendsto ε l (𝓝 0)) (hpos : ∀ᶠ n in l, 0 < ε n)
    (hP : ∀ᶠ n in l, P n ∈ S)
    (hmax : ∀ᶠ n in l, IsMaxOn (fun x => score x + ε n * H x) S (P n))
    (hc : ConcaveOn ℝ S score) (hcH : StrictConcaveOn ℝ S H) :
    ∃ Q ∈ S, IsMaxOn score S Q ∧ IsMaxOn H {y | y ∈ S ∧ IsMaxOn score S y} Q ∧
      Tendsto P l (𝓝 Q) := by
  obtain ⟨q, hq, hcl⟩ := hS.exists_mapClusterPt_of_frequently hP.frequently
  obtain ⟨_, hsq, hHq⟩ :=
    selection_of_mapClusterPt hS.isClosed hs hH hε hpos hP hmax hcl
  have hface := hcH.subset (s := {y | y ∈ S ∧ IsMaxOn score S y})
    (fun _ h => h.1) (convex_maximizers hc)
  refine ⟨q, hq, hsq, hHq, tendsto_of_unique hS hs hH hε hpos hP hmax ?_⟩
  intro x hx hsx hHx
  exact hface.eq_of_isMaxOn hHx hHq ⟨hx, hsx⟩ ⟨hq, hsq⟩

end InfoGeometry.Optimization.ZeroTemperature
