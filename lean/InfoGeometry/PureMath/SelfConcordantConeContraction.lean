/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import InfoGeometry.Projective.GeneralHilbertConeMetric
import InfoGeometry.Erlangen.BirkhoffHilbertConeMetric
import InfoGeometry.Erlangen.ThompsonSymmetricConeMetric
import InfoGeometry.Analysis.LogDetSelfConcordantBarrier
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Topology.MetricSpace.Sequences

/-!
# Self-Concordant Barriers, Dikin Ellipsoids, and Hilbert–Birkhoff Contractions

This module formalizes pure-mathematical extensions of self-concordant cone geometry,
Birkhoff–Hilbert projective contractions, and binary logarithmic partition sums:

1. **Finite-Dimensional Compact Cone Slices & Norm–Birkhoff Equivalence**:
   For a salient proper cone `C` in a finite-dimensional real normed space `E` and a
   strictly positive linear functional `φ : E →ₗ[ℝ] ℝ` on `C \ {0}`, the slice
   `coneSlice C φ = {x ∈ C | φ x = 1}` is compact, and the Birkhoff–Hilbert metric
   controls the norm metric linearly on `coneSlice C φ ∩ interior C`:
   `‖u - v‖ ≤ 4 * R * birkhoffHilbertMetric C u v`.
2. **Denjoy–Wolff / Birkhoff Ray Contraction & Fixed-Ray Convergence**:
   - Positive linear operators `T : E →ₗ[ℝ] E` mapping `C \ {0} → interior C` with
     finite projective diameter `Δ` contract normalized iterates `rayIterate T φ x₀ k`
     to a `CauchySeq` converging to a unique positive eigenray `v* ∈ interior C` with
     `T v* = (φ (T v*)) • v*`.
   - General Hilbert-nonexpansive interior maps satisfy the exact bounded-orbit vs.
     boundary-cluster-point (`frontier C`) dichotomy, with single-ray convergence under
     explicit interior contraction or exposed-boundary monotonicity hypotheses.
3. **Symmetric-Cone Dikin–Birkhoff Radius Bounds & Binary Logarithmic Rate Duality**:
   - Proves that inside the symmetric-matrix Dikin ball `‖B⁻¹/² (A - B) B⁻¹/²‖ ≤ r < 1`,
     `A` lies in `interior (symmPSDCone n)` and `birkhoffHilbertMetric` is bounded by
     `(1 / 2) * Real.log ((1 + r) / (1 - r))`.
   - Establishes the `Real.log 2` duality between base-2 dyadic partition sums
     `∑ x ∈ S, (2 : ℝ) ^ (-len x)` and natural exponential sums
     `∑ x ∈ S, Real.exp (-β * len x)` at `β = Real.log 2`, together with convex rate bounds.

No `sorry`, `admit`, or custom axioms are used.
-/

set_option autoImplicit false

noncomputable section

namespace InfoGeometry.PureMath.SelfConcordantConeContraction

open Filter Set Metric Matrix
open scoped Topology Matrix.Norms.L2Operator MatrixOrder
open InfoGeometry.Projective.GeneralHilbertConeMetric
open InfoGeometry.Erlangen.BirkhoffHilbertConeMetric
open InfoGeometry.Erlangen.ThompsonSymmetricConeMetric
open InfoGeometry.Analysis.SelfConcordant

/-! ## Section 1: Compact Cone Slices and Norm–Birkhoff Comparability -/

section ConeSlice

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Normalized affine slice `{x ∈ C | φ x = 1}` of a proper cone `C` by a linear functional `φ`. -/
def coneSlice (C : ProperCone ℝ E) (φ : E →ₗ[ℝ] ℝ) : Set E :=
  {x : E | x ∈ C ∧ φ x = 1}

/-- Positive ray normalization `x ↦ (φ x)⁻¹ • x`. -/
def rayNormalize (φ : E →ₗ[ℝ] ℝ) (x : E) : E :=
  (φ x)⁻¹ • x

theorem ray_normalize_mem_cone_slice (C : ProperCone ℝ E) (φ : E →ₗ[ℝ] ℝ)
    {x : E} (hx : x ∈ C) (hφx : 0 < φ x) :
    rayNormalize φ x ∈ coneSlice C φ := by
  refine ⟨C.smul_mem hx (inv_pos.mpr hφx).le, ?_⟩
  simp [rayNormalize, map_smul, smul_eq_mul, inv_mul_cancel₀ hφx.ne']

theorem ray_normalize_mem_interior (C : ProperCone ℝ E) (φ : E →ₗ[ℝ] ℝ)
    {x : E} (hx : x ∈ interior (C : Set E)) (hφx : 0 < φ x) :
    rayNormalize φ x ∈ interior (C : Set E) := by
  have hinv : 0 < (φ x)⁻¹ := inv_pos.mpr hφx
  let f : E ≃ₜ E := Homeomorph.smulOfNeZero (φ x)⁻¹ hinv.ne'
  have him : f '' (C : Set E) = (C : Set E) := by
    ext y
    constructor
    · rintro ⟨z, hz, rfl⟩
      exact C.smul_mem hz hinv.le
    · intro hy
      refine ⟨φ x • y, C.smul_mem hy hφx.le, ?_⟩
      simp [f, Homeomorph.smulOfNeZero, smul_smul, inv_mul_cancel₀ hφx.ne']
  have hint : f '' interior (C : Set E) = interior (C : Set E) := by
    rw [f.image_interior, him]
  rw [← hint]
  exact ⟨x, hx, rfl⟩

theorem smul_mem_interior_of_pos (C : ProperCone ℝ E) {c : ℝ} (hc : 0 < c)
    {x : E} (hx : x ∈ interior (C : Set E)) :
    c • x ∈ interior (C : Set E) := by
  let f : E ≃ₜ E := Homeomorph.smulOfNeZero c hc.ne'
  have him : f '' (C : Set E) = (C : Set E) := by
    ext y
    constructor
    · rintro ⟨z, hz, rfl⟩
      exact C.smul_mem hz hc.le
    · intro hy
      refine ⟨c⁻¹ • y, C.smul_mem hy (inv_pos.mpr hc).le, ?_⟩
      simp [f, Homeomorph.smulOfNeZero, smul_smul, mul_inv_cancel₀ hc.ne']
  have hint : f '' interior (C : Set E) = interior (C : Set E) := by
    rw [f.image_interior, him]
  rw [← hint]
  exact ⟨x, hx, rfl⟩

/-- Adding a cone element to an interior point stays in the interior of the cone. -/
theorem add_mem_interior_of_mem_interior_of_mem (C : ProperCone ℝ E)
    {x y : E} (hx : x ∈ interior (C : Set E)) (hy : y ∈ C) :
    x + y ∈ interior (C : Set E) := by
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hx)
  rw [mem_interior_iff_mem_nhds, Metric.mem_nhds_iff]
  refine ⟨ε, hε, fun z hz => ?_⟩
  have hnear : z - y ∈ Metric.ball x ε := by
    rw [Metric.mem_ball, dist_eq_norm] at hz ⊢
    have hrew : z - y - x = z - (x + y) := by abel
    rw [hrew]
    exact hz
  have hzy : z - y ∈ C := hball hnear
  have hsum : (z - y) + y ∈ C := C.add_mem hzy hy
  simpa using hsum

/-- A cone slice by a linear functional is closed in finite dimensions. -/
theorem is_closed_cone_slice [FiniteDimensional ℝ E] (C : ProperCone ℝ E) (φ : E →ₗ[ℝ] ℝ) :
    IsClosed (coneSlice C φ) := by
  have hcont : Continuous φ := φ.continuous_of_finiteDimensional
  exact C.isClosed.inter (isClosed_eq hcont continuous_const)

/-- In finite dimensions, if `φ : E →ₗ[ℝ] ℝ` is strictly positive on `C \ {0}`,
then `coneSlice C φ` is compact and norm-bounded. -/
theorem is_compact_cone_slice [FiniteDimensional ℝ E] (C : ProperCone ℝ E) (φ : E →ₗ[ℝ] ℝ)
    (hφ : ∀ x ∈ C, x ≠ 0 → 0 < φ x) :
    IsCompact (coneSlice C φ) := by
  have hclosed : IsClosed (coneSlice C φ) := is_closed_cone_slice C φ
  let S : Set E := (C : Set E) ∩ Metric.sphere (0 : E) 1
  have hS_compact : IsCompact S := (isCompact_sphere (0 : E) 1).inter_left C.isClosed
  by_cases hS_ne : S.Nonempty
  · have hcont : ContinuousOn φ S := φ.continuous_of_finiteDimensional.continuousOn
    obtain ⟨x₀, hx₀, hmin⟩ := hS_compact.exists_isMinOn hS_ne hcont
    have hx₀_ne : x₀ ≠ 0 := by
      intro h0
      have hmem : x₀ ∈ Metric.sphere (0 : E) 1 := hx₀.2
      simp [h0] at hmem
    have hm_pos : 0 < φ x₀ := hφ x₀ hx₀.1 hx₀_ne
    have hbdd : ∀ x ∈ coneSlice C φ, ‖x‖ ≤ (φ x₀)⁻¹ := by
      intro x hx
      have hx_ne : x ≠ 0 := by
        intro h0
        have h1 : φ x = 1 := hx.2
        simp [h0] at h1
      have hnorm_pos : 0 < ‖x‖ := norm_pos_iff.mpr hx_ne
      let u : E := ‖x‖⁻¹ • x
      have hu_mem : u ∈ S := by
        refine ⟨C.smul_mem hx.1 (inv_pos.mpr hnorm_pos).le, ?_⟩
        rw [Metric.mem_sphere, dist_zero_right, norm_smul, Real.norm_of_nonneg
          (inv_pos.mpr hnorm_pos).le, inv_mul_cancel₀ hnorm_pos.ne']
      have hm_le : φ x₀ ≤ φ u := hmin hu_mem
      have hfu : φ u = ‖x‖⁻¹ := by
        simp [u, map_smul, smul_eq_mul, hx.2]
      rw [hfu] at hm_le
      exact (le_inv_comm₀ hm_pos hnorm_pos).mp hm_le
    have hsub : coneSlice C φ ⊆ Metric.closedBall (0 : E) (φ x₀)⁻¹ := fun x hx => by
      simpa [Metric.mem_closedBall, dist_zero_right] using hbdd x hx
    exact (isCompact_closedBall (0 : E) (φ x₀)⁻¹).of_isClosed_subset hclosed hsub
  · have hempty : coneSlice C φ = ∅ := by
      ext x
      simp only [Set.mem_empty_iff_false, iff_false]
      intro hx
      have hx_ne : x ≠ 0 := by
        intro h0
        have h1 : φ x = 1 := hx.2
        simp [h0] at h1
      have hnorm_pos : 0 < ‖x‖ := norm_pos_iff.mpr hx_ne
      apply hS_ne
      refine ⟨‖x‖⁻¹ • x, C.smul_mem hx.1 (inv_pos.mpr hnorm_pos).le, ?_⟩
      rw [Metric.mem_sphere, dist_zero_right, norm_smul, Real.norm_of_nonneg
        (inv_pos.mpr hnorm_pos).le, inv_mul_cancel₀ hnorm_pos.ne']
    rw [hempty]
    exact isCompact_empty

/-- Explicit norm bound on any compact cone slice `coneSlice C φ`. -/
theorem exists_norm_bound_cone_slice [FiniteDimensional ℝ E] (C : ProperCone ℝ E)
    (φ : E →ₗ[ℝ] ℝ) (hφ : ∀ x ∈ C, x ≠ 0 → 0 < φ x) :
    ∃ R : ℝ, 0 ≤ R ∧ ∀ x ∈ coneSlice C φ, ‖x‖ ≤ R := by
  obtain ⟨R, hR⟩ := (is_compact_cone_slice C φ hφ).isBounded.subset_closedBall (0 : E)
  refine ⟨max R 0, le_max_right _ _, fun x hx => ?_⟩
  have hmem : ‖x‖ ≤ R := by simpa [Metric.mem_closedBall, dist_zero_right] using hR hx
  exact hmem.trans (le_max_left _ _)

/-- **Birkhoff–Norm Lipschitz Bound on `coneSlice C φ`**:
For any two interior slice elements `u, v ∈ coneSlice C φ ∩ interior C`, their norm difference
is controlled linearly by `birkhoffHilbertMetric C u v`. -/
theorem norm_sub_le_of_birkhoff_hilbert_metric
    (C : ProperCone ℝ E) (hC : C.toPointedCone.toConvexCone.Salient) [Nontrivial E]
    (φ : E →ₗ[ℝ] ℝ) (hφ : ∀ x ∈ C, x ≠ 0 → 0 < φ x)
    {R : ℝ} (hR : 0 ≤ R) (hbound : ∀ z ∈ coneSlice C φ, ‖z‖ ≤ R)
    {u v : E} (hu_sl : u ∈ coneSlice C φ) (hv_sl : v ∈ coneSlice C φ)
    (hu_int : u ∈ interior (C : Set E)) (hv_int : v ∈ interior (C : Set E)) :
    ‖u - v‖ ≤ 4 * R * birkhoffHilbertMetric C u v := by
  let β : ℝ := upperGauge C u v
  let α : ℝ := lowerGauge C u v
  have hβ_pos : 0 < β := upperGauge_pos_of_mem_interior C hC hu_int hv_int
  have hMyx_pos : 0 < upperGauge C v u := upperGauge_pos_of_mem_interior C hC hv_int hu_int
  have hα_pos : 0 < α := inv_pos.mpr hMyx_pos
  have hcone_β : β • v - u ∈ C := coneLE_upperGauge_of_mem_interior C hv_int
  have hcone_α : u - α • v ∈ C := by
    have hraw := coneLE_upperGauge_of_mem_interior C hu_int (x := v)
    change upperGauge C v u • u - v ∈ C at hraw
    have hsc := C.smul_mem hraw hα_pos.le
    have hrew : α • (upperGauge C v u • u - v) = u - α • v := by
      dsimp [α, lowerGauge]
      rw [smul_sub, smul_smul, inv_mul_cancel₀ hMyx_pos.ne', one_smul]
    rwa [hrew] at hsc
  have hφ_nonneg : ∀ z ∈ C, 0 ≤ φ z := by
    intro z hz
    by_cases hz0 : z = 0
    · simp [hz0]
    · exact (hφ z hz hz0).le
  have h1_le_β : 1 ≤ β := by
    have h0 := hφ_nonneg _ hcone_β
    rw [map_sub, map_smul, smul_eq_mul, hu_sl.2, hv_sl.2, mul_one] at h0
    linarith
  have hα_le_1 : α ≤ 1 := by
    have h0 := hφ_nonneg _ hcone_α
    rw [map_sub, map_smul, smul_eq_mul, hu_sl.2, hv_sl.2, mul_one] at h0
    linarith
  let d : ℝ := birkhoffHilbertMetric C u v
  have hd_nn : 0 ≤ d := birkhoffHilbertMetric_nonneg C hC hu_int hv_int
  have hratio : β / α = Real.exp (2 * d) := by
    have hd_eq : 2 * d = Real.log (β / α) := by
      dsimp [d, birkhoffHilbertMetric]
      ring
    rw [hd_eq, Real.exp_log (div_pos hβ_pos hα_pos)]
  have hexp_le_α : Real.exp (-(2 * d)) ≤ α := by
    have hinv_le : α⁻¹ ≤ Real.exp (2 * d) := by
      calc
        α⁻¹ = 1 * α⁻¹ := (one_mul _).symm
        _ ≤ β * α⁻¹ := mul_le_mul_of_nonneg_right h1_le_β (inv_pos.mpr hα_pos).le
        _ = β / α := (div_eq_mul_inv β α).symm
        _ = Real.exp (2 * d) := hratio
    rw [Real.exp_neg]
    exact inv_le_of_inv_le₀ hα_pos hinv_le
  have h1_sub_α : 1 - α ≤ 2 * d := by
    linarith [Real.add_one_le_exp (-(2 * d))]
  rcases eq_or_lt_of_le hα_le_1 with hα1 | hα1
  · have hzero_diff : u - α • v = 0 := by
      by_contra hne
      have hpos := hφ _ hcone_α hne
      rw [map_sub, map_smul, smul_eq_mul, hu_sl.2, hv_sl.2, mul_one, hα1, sub_self] at hpos
      exact lt_irrefl 0 hpos
    have huv_eq : u = v := by
      rw [hα1, one_smul, sub_eq_zero] at hzero_diff
      exact hzero_diff
    rw [huv_eq, sub_self, norm_zero]
    exact mul_nonneg (mul_nonneg (by norm_num) hR)
      (birkhoffHilbertMetric_nonneg C hC hv_int hv_int)
  · have hpos_1_α : 0 < 1 - α := sub_pos.mpr hα1
    let w : E := (1 - α)⁻¹ • (u - α • v)
    have hw_slice : w ∈ coneSlice C φ := by
      refine ⟨C.smul_mem hcone_α (inv_pos.mpr hpos_1_α).le, ?_⟩
      simp only [w, map_smul, map_sub, smul_eq_mul, hu_sl.2, hv_sl.2, mul_one]
      exact inv_mul_cancel₀ hpos_1_α.ne'
    have hw_norm : ‖w‖ ≤ R := hbound w hw_slice
    have hdiff_norm : ‖u - α • v‖ ≤ R * (1 - α) := by
      have hrew : u - α • v = (1 - α) • w := by
        simp [w, smul_smul, mul_inv_cancel₀ hpos_1_α.ne']
      rw [hrew, norm_smul, Real.norm_of_nonneg hpos_1_α.le, mul_comm]
      exact mul_le_mul_of_nonneg_right hw_norm hpos_1_α.le
    have hv_norm : ‖v‖ ≤ R := hbound v hv_sl
    have hsplit : u - v = (u - α • v) + (α - 1) • v := by module
    have htail : ‖(α - 1) • v‖ ≤ R * (1 - α) := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonpos (by linarith : α - 1 ≤ 0)]
      have hneg : -(α - 1) = 1 - α := by ring
      rw [hneg, mul_comm]
      exact mul_le_mul_of_nonneg_right hv_norm hpos_1_α.le
    calc
      ‖u - v‖ = ‖(u - α • v) + (α - 1) • v‖ := by rw [hsplit]
      _ ≤ ‖u - α • v‖ + ‖(α - 1) • v‖ := norm_add_le _ _
      _ ≤ R * (1 - α) + R * (1 - α) := add_le_add hdiff_norm htail
      _ = 2 * R * (1 - α) := by ring
      _ ≤ 2 * R * (2 * d) := mul_le_mul_of_nonneg_left h1_sub_α (by positivity)
      _ = 4 * R * d := by ring

/-- Norm convergence to an interior point `v* ∈ interior C` implies Birkhoff-metric convergence
`birkhoffHilbertMetric C (u k) v* → 0`. -/
theorem tendsto_birkhoff_hilbert_metric_of_tendsto_interior
    (C : ProperCone ℝ E) (hC : C.toPointedCone.toConvexCone.Salient) [Nontrivial E]
    {u : ℕ → E} {vstar : E} (hv : vstar ∈ interior (C : Set E))
    (htend : Tendsto u atTop (𝓝 vstar)) :
    Tendsto (fun k => birkhoffHilbertMetric C (u k) vstar) atTop (𝓝 0) := by
  obtain ⟨r, hr_pos, hr_ball⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hv)
  rw [Metric.tendsto_atTop]
  intro ε hε_pos
  let δ : ℝ := min (1 / 2 : ℝ) ((Real.exp ε - 1) / (Real.exp ε + 1))
  have hexp_gt1 : 1 < Real.exp ε := Real.one_lt_exp_iff.mpr hε_pos
  have hδ_pos : 0 < δ := lt_min (by norm_num) (div_pos (sub_pos.mpr hexp_gt1) (by linarith))
  have hδ_lt1 : δ < 1 := lt_of_le_of_lt (min_le_left _ _) (by norm_num)
  have hδ_ratio : (1 + δ) / (1 - δ) ≤ Real.exp ε := by
    have hδ_le : δ ≤ (Real.exp ε - 1) / (Real.exp ε + 1) := min_le_right _ _
    have h1δ : 0 < 1 - δ := sub_pos.mpr hδ_lt1
    have hE1 : 0 < Real.exp ε + 1 := by linarith
    have hmul : δ * (Real.exp ε + 1) ≤ Real.exp ε - 1 := (le_div_iff₀ hE1).mp hδ_le
    rw [div_le_iff₀ h1δ]
    linarith
  obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.mp htend) (δ * r) (mul_pos hδ_pos hr_pos)
  refine ⟨N, fun k hk => ?_⟩
  have hdist : dist (u k) vstar < δ * r := hN k hk
  rw [dist_eq_norm] at hdist
  have h1 : vstar + δ⁻¹ • (vstar - u k) ∈ C := by
    apply hr_ball
    rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg
      (inv_pos.mpr hδ_pos).le, norm_sub_rev]
    calc
      δ⁻¹ * ‖u k - vstar‖ < δ⁻¹ * (δ * r) := mul_lt_mul_of_pos_left hdist (inv_pos.mpr hδ_pos)
      _ = r := by rw [← mul_assoc, inv_mul_cancel₀ hδ_pos.ne', one_mul]
  have h2 : vstar - δ⁻¹ • (vstar - u k) ∈ C := by
    apply hr_ball
    rw [Metric.mem_ball, dist_eq_norm, sub_sub_cancel_left, norm_neg, norm_smul, Real.norm_of_nonneg
      (inv_pos.mpr hδ_pos).le, norm_sub_rev]
    calc
      δ⁻¹ * ‖u k - vstar‖ < δ⁻¹ * (δ * r) := mul_lt_mul_of_pos_left hdist (inv_pos.mpr hδ_pos)
      _ = r := by rw [← mul_assoc, inv_mul_cancel₀ hδ_pos.ne', one_mul]
  have huk_int : u k ∈ interior (C : Set E) := by
    have hball_uk : u k ∈ Metric.ball vstar r := by
      rw [Metric.mem_ball, dist_eq_norm]
      calc
        ‖u k - vstar‖ < δ * r := hdist
        _ < 1 * r := mul_lt_mul_of_pos_right hδ_lt1 hr_pos
        _ = r := one_mul r
    exact interior_maximal hr_ball Metric.isOpen_ball hball_uk
  have hcone_ub : coneLE C (u k) ((1 + δ) • vstar) := by
    change (1 + δ) • vstar - u k ∈ C
    have hrew : (1 + δ) • vstar - u k = δ • (vstar + δ⁻¹ • (vstar - u k)) := by
      rw [smul_add, smul_smul, mul_inv_cancel₀ hδ_pos.ne', one_smul]
      module
    rw [hrew]
    exact C.smul_mem h1 hδ_pos.le
  have hcone_lb : coneLE C vstar ((1 - δ)⁻¹ • u k) := by
    change (1 - δ)⁻¹ • u k - vstar ∈ C
    have h1δ_pos : 0 < 1 - δ := sub_pos.mpr hδ_lt1
    have hbase : u k - (1 - δ) • vstar ∈ C := by
      have hrew : u k - (1 - δ) • vstar = δ • (vstar - δ⁻¹ • (vstar - u k)) := by
        rw [smul_sub, smul_smul, mul_inv_cancel₀ hδ_pos.ne', one_smul]
        module
      rw [hrew]
      exact C.smul_mem h2 hδ_pos.le
    have hsc := C.smul_mem hbase (inv_pos.mpr h1δ_pos).le
    have hrew : (1 - δ)⁻¹ • (u k - (1 - δ) • vstar) = (1 - δ)⁻¹ • u k - vstar := by
      rw [smul_sub, smul_smul, inv_mul_cancel₀ h1δ_pos.ne', one_smul]
    rwa [hrew] at hsc
  have hM1 : upperGauge C (u k) vstar ≤ 1 + δ :=
    upperGauge_le_of_feasible C (u k) vstar ⟨by positivity, hcone_ub⟩
  have hM2 : upperGauge C vstar (u k) ≤ (1 - δ)⁻¹ :=
    upperGauge_le_of_feasible C vstar (u k) ⟨(inv_pos.mpr (sub_pos.mpr hδ_lt1)).le, hcone_lb⟩
  have hM1_pos : 0 < upperGauge C (u k) vstar := upperGauge_pos_of_mem_interior C hC huk_int hv
  have hM2_pos : 0 < upperGauge C vstar (u k) := upperGauge_pos_of_mem_interior C hC hv huk_int
  have hprod : upperGauge C (u k) vstar * upperGauge C vstar (u k) ≤ (1 + δ) / (1 - δ) := by
    rw [div_eq_mul_inv]
    exact mul_le_mul hM1 hM2 hM2_pos.le (by positivity)
  have hd_nn : 0 ≤ birkhoffHilbertMetric C (u k) vstar :=
    birkhoffHilbertMetric_nonneg C hC huk_int hv
  have hd_le : birkhoffHilbertMetric C (u k) vstar ≤ ε / 2 := by
    rw [birkhoffHilbertMetric_eq_half_hilbertOrderDistance, hilbertOrderDistance]
    have hlog := Real.log_le_log (mul_pos hM1_pos hM2_pos) (hprod.trans hδ_ratio)
    rw [Real.log_exp] at hlog
    linarith
  rw [Real.dist_eq, sub_zero, abs_of_nonneg hd_nn]
  linarith

end ConeSlice

/-! ## Section 2: Denjoy–Wolff / Birkhoff Ray Contraction & Nonexpansive Dichotomy -/

section DenjoyWolff

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Normalized `k`-th linear iterate `rayNormalize φ ((T ^ k) x₀)`. -/
def rayIterate (T : E →ₗ[ℝ] E) (φ : E →ₗ[ℝ] ℝ) (x₀ : E) (k : ℕ) : E :=
  rayNormalize φ ((T ^ k) x₀)

theorem tanh_half_nonneg {Δ : ℝ} (hΔ : 0 ≤ Δ) : 0 ≤ Real.tanh (Δ / 2) := by
  rw [Real.tanh_eq_sinh_div_cosh]
  exact div_nonneg (Real.sinh_nonneg_iff.mpr (div_nonneg hΔ (by norm_num)))
    (Real.cosh_pos (Δ / 2)).le

theorem tanh_half_lt_one (Δ : ℝ) : Real.tanh (Δ / 2) < 1 := by
  rw [tanh_half_eq_exp_ratio]
  have hden : 0 < Real.exp Δ + 1 := by positivity
  rw [div_lt_one hden]
  linarith

/-- Iterated interior preservation for a positive linear map sending `C \ {0}` into `interior C`. -/
theorem linear_pow_mem_interior
    (C : ProperCone ℝ E) (hC : C.toPointedCone.toConvexCone.Salient) [Nontrivial E]
    (T : E →ₗ[ℝ] E) (hT_int : ∀ w : E, w ∈ C → w ≠ 0 → T w ∈ interior (C : Set E))
    {x : E} (hx : x ∈ interior (C : Set E)) :
    ∀ k : ℕ, (T ^ k) x ∈ interior (C : Set E) := by
  intro k
  induction k with
  | zero => simpa using hx
  | succ k ih =>
    have hne : (T ^ k) x ≠ 0 := interior_mem_ne_zero_of_salient C hC ih
    simpa [pow_succ'] using hT_int ((T ^ k) x) (interior_subset ih) hne

theorem ray_iterate_mem_slice_and_interior
    (C : ProperCone ℝ E) (hC : C.toPointedCone.toConvexCone.Salient) [Nontrivial E]
    (φ : E →ₗ[ℝ] ℝ) (hφ : ∀ x ∈ C, x ≠ 0 → 0 < φ x)
    (T : E →ₗ[ℝ] E) (hT_int : ∀ w : E, w ∈ C → w ≠ 0 → T w ∈ interior (C : Set E))
    {x₀ : E} (hx₀ : x₀ ∈ interior (C : Set E)) (k : ℕ) :
    rayIterate T φ x₀ k ∈ coneSlice C φ ∧
      rayIterate T φ x₀ k ∈ interior (C : Set E) := by
  have hTk : (T ^ k) x₀ ∈ interior (C : Set E) := linear_pow_mem_interior C hC T hT_int hx₀ k
  have hTk_ne : (T ^ k) x₀ ≠ 0 := interior_mem_ne_zero_of_salient C hC hTk
  have hφ_pos : 0 < φ ((T ^ k) x₀) := hφ _ (interior_subset hTk) hTk_ne
  exact ⟨ray_normalize_mem_cone_slice C φ (interior_subset hTk) hφ_pos,
    ray_normalize_mem_interior C φ hTk hφ_pos⟩

/-- Iterated Birkhoff contraction on normalized rays `rayIterate T φ x₀ k`. -/
theorem birkhoff_ray_iterate_contraction
    (C : ProperCone ℝ E) (hC : C.toPointedCone.toConvexCone.Salient) [Nontrivial E]
    (φ : E →ₗ[ℝ] ℝ) (hφ : ∀ x ∈ C, x ≠ 0 → 0 < φ x)
    (T : E →ₗ[ℝ] E) (hT_int : ∀ w : E, w ∈ C → w ≠ 0 → T w ∈ interior (C : Set E))
    {Δ : ℝ} (hΔ : 0 ≤ Δ)
    (hdiam : ∀ u v : E, u ∈ C → u ≠ 0 → v ∈ C → v ≠ 0 →
      birkhoffHilbertMetric C (T u) (T v) ≤ Δ)
    {x₀ y₀ : E} (hx₀ : x₀ ∈ interior (C : Set E)) (hy₀ : y₀ ∈ interior (C : Set E))
    (k : ℕ) :
    birkhoffHilbertMetric C (rayIterate T φ x₀ k) (rayIterate T φ y₀ k) ≤
      (Real.tanh (Δ / 2)) ^ k * birkhoffHilbertMetric C x₀ y₀ := by
  have hTx : (T ^ k) x₀ ∈ interior (C : Set E) := linear_pow_mem_interior C hC T hT_int hx₀ k
  have hTy : (T ^ k) y₀ ∈ interior (C : Set E) := linear_pow_mem_interior C hC T hT_int hy₀ k
  have hφx : 0 < φ ((T ^ k) x₀) :=
    hφ _ (interior_subset hTx) (interior_mem_ne_zero_of_salient C hC hTx)
  have hφy : 0 < φ ((T ^ k) y₀) :=
    hφ _ (interior_subset hTy) (interior_mem_ne_zero_of_salient C hC hTy)
  have hproj :
      birkhoffHilbertMetric C (rayIterate T φ x₀ k) (rayIterate T φ y₀ k) =
        birkhoffHilbertMetric C ((T ^ k) x₀) ((T ^ k) y₀) :=
    birkhoffHilbertMetric_projective C _ _ (inv_pos.mpr hφx) (inv_pos.mpr hφy) _ _
  rw [hproj]
  have hκ_nn : 0 ≤ Real.tanh (Δ / 2) := tanh_half_nonneg hΔ
  clear hTx hTy hφx hφy hproj
  induction k with
  | zero => simp
  | succ k ih =>
    have hkx := linear_pow_mem_interior C hC T hT_int hx₀ k
    have hky := linear_pow_mem_interior C hC T hT_int hy₀ k
    have hstep := birkhoff_contraction_theorem C C hC hC T hT_int hΔ hdiam hkx hky
    calc
      birkhoffHilbertMetric C ((T ^ (k + 1)) x₀) ((T ^ (k + 1)) y₀)
          = birkhoffHilbertMetric C (T ((T ^ k) x₀)) (T ((T ^ k) y₀)) := by simp [pow_succ']
      _ ≤ Real.tanh (Δ / 2) * birkhoffHilbertMetric C ((T ^ k) x₀) ((T ^ k) y₀) := hstep
      _ ≤ Real.tanh (Δ / 2) * ((Real.tanh (Δ / 2)) ^ k * birkhoffHilbertMetric C x₀ y₀) :=
            mul_le_mul_of_nonneg_left ih hκ_nn
      _ = (Real.tanh (Δ / 2)) ^ (k + 1) * birkhoffHilbertMetric C x₀ y₀ := by
            rw [pow_succ', mul_assoc]

private lemma birkhoff_ray_iterate_tail_bound
    (C : ProperCone ℝ E) (hC : C.toPointedCone.toConvexCone.Salient) [Nontrivial E]
    (φ : E →ₗ[ℝ] ℝ) (hφ : ∀ x ∈ C, x ≠ 0 → 0 < φ x)
    (T : E →ₗ[ℝ] E) (hT_int : ∀ w : E, w ∈ C → w ≠ 0 → T w ∈ interior (C : Set E))
    {Δ : ℝ} (hΔ : 0 ≤ Δ)
    (hdiam : ∀ u v : E, u ∈ C → u ≠ 0 → v ∈ C → v ≠ 0 →
      birkhoffHilbertMetric C (T u) (T v) ≤ Δ)
    {x₀ : E} (hx₀ : x₀ ∈ interior (C : Set E)) :
    ∀ m d : ℕ,
      birkhoffHilbertMetric C (rayIterate T φ x₀ m) (rayIterate T φ x₀ (m + d)) ≤
        ((Real.tanh (Δ / 2)) ^ m / (1 - Real.tanh (Δ / 2))) *
          birkhoffHilbertMetric C x₀ (T x₀) := by
  let κ : ℝ := Real.tanh (Δ / 2)
  have hκ_nn : 0 ≤ κ := tanh_half_nonneg hΔ
  have hκ_lt1 : κ < 1 := tanh_half_lt_one Δ
  have h1κ : 0 < 1 - κ := sub_pos.mpr hκ_lt1
  have hTx₀ : T x₀ ∈ interior (C : Set E) :=
    hT_int x₀ (interior_subset hx₀) (interior_mem_ne_zero_of_salient C hC hx₀)
  let d₁ : ℝ := birkhoffHilbertMetric C x₀ (T x₀)
  have hd₁_nn : 0 ≤ d₁ := birkhoffHilbertMetric_nonneg C hC hx₀ hTx₀
  intro m d
  have hstep_exact :
      birkhoffHilbertMetric C (rayIterate T φ x₀ m) (rayIterate T φ x₀ (m + d)) ≤
        ((κ ^ m - κ ^ (m + d)) / (1 - κ)) * d₁ := by
    induction d with
    | zero =>
      have hself : birkhoffHilbertMetric C (rayIterate T φ x₀ m) (rayIterate T φ x₀ m) = 0 :=
        (birkhoffHilbertMetric_eq_zero_iff_same_ray C hC
          (ray_iterate_mem_slice_and_interior C hC φ hφ T hT_int hx₀ m).2
          (ray_iterate_mem_slice_and_interior C hC φ hφ T hT_int hx₀ m).2).mpr
          ⟨1, one_pos, (one_smul ℝ _).symm⟩
      simp [hself]
    | succ d ih =>
      have hm := (ray_iterate_mem_slice_and_interior C hC φ hφ T hT_int hx₀ m).2
      have hmd := (ray_iterate_mem_slice_and_interior C hC φ hφ T hT_int hx₀ (m + d)).2
      have hmd1 := (ray_iterate_mem_slice_and_interior C hC φ hφ T hT_int hx₀ (m + d + 1)).2
      have htri := birkhoffHilbertMetric_triangle C hC hm hmd hmd1
      have hstep := birkhoff_ray_iterate_contraction C hC φ hφ T hT_int hΔ hdiam hx₀ hTx₀ (m + d)
      have hshift : rayIterate T φ (T x₀) (m + d) = rayIterate T φ x₀ (m + d + 1) := by
        simp [rayIterate, pow_succ]
      rw [hshift] at hstep
      have halg :
          ((κ ^ m - κ ^ (m + d)) / (1 - κ)) * d₁ + κ ^ (m + d) * d₁ =
            ((κ ^ m - κ ^ (m + (d + 1))) / (1 - κ)) * d₁ := by
        have hpow : κ ^ (m + (d + 1)) = κ ^ (m + d) * κ := by
          rw [← Nat.add_assoc, pow_succ]
        rw [hpow]
        field_simp [h1κ.ne']
        ring
      calc
        birkhoffHilbertMetric C (rayIterate T φ x₀ m) (rayIterate T φ x₀ (m + (d + 1)))
            ≤ birkhoffHilbertMetric C (rayIterate T φ x₀ m) (rayIterate T φ x₀ (m + d)) +
                birkhoffHilbertMetric C (rayIterate T φ x₀ (m + d))
                  (rayIterate T φ x₀ (m + d + 1)) := htri
        _ ≤ ((κ ^ m - κ ^ (m + d)) / (1 - κ)) * d₁ + κ ^ (m + d) * d₁ := add_le_add ih hstep
        _ = ((κ ^ m - κ ^ (m + (d + 1))) / (1 - κ)) * d₁ := halg
  have hdrop : (κ ^ m - κ ^ (m + d)) / (1 - κ) ≤ κ ^ m / (1 - κ) := by
    apply div_le_div_of_nonneg_right _ h1κ.le
    linarith [pow_nonneg hκ_nn (m + d)]
  exact hstep_exact.trans (mul_le_mul_of_nonneg_right hdrop hd₁_nn)

/-- In finite dimensions, normalized iterates `rayIterate T φ x₀ k` form a `CauchySeq`. -/
theorem cauchy_seq_ray_iterate [FiniteDimensional ℝ E]
    (C : ProperCone ℝ E) (hC : C.toPointedCone.toConvexCone.Salient) [Nontrivial E]
    (φ : E →ₗ[ℝ] ℝ) (hφ : ∀ x ∈ C, x ≠ 0 → 0 < φ x)
    (T : E →ₗ[ℝ] E) (hT_int : ∀ w : E, w ∈ C → w ≠ 0 → T w ∈ interior (C : Set E))
    {Δ : ℝ} (hΔ : 0 ≤ Δ)
    (hdiam : ∀ u v : E, u ∈ C → u ≠ 0 → v ∈ C → v ≠ 0 →
      birkhoffHilbertMetric C (T u) (T v) ≤ Δ)
    {x₀ : E} (hx₀ : x₀ ∈ interior (C : Set E)) :
    CauchySeq (rayIterate T φ x₀) := by
  obtain ⟨R, hR, hbound⟩ := exists_norm_bound_cone_slice C φ hφ
  let κ : ℝ := Real.tanh (Δ / 2)
  have hκ_nn : 0 ≤ κ := tanh_half_nonneg hΔ
  have hκ_lt1 : κ < 1 := tanh_half_lt_one Δ
  have h1κ : 0 < 1 - κ := sub_pos.mpr hκ_lt1
  have hTx₀ : T x₀ ∈ interior (C : Set E) :=
    hT_int x₀ (interior_subset hx₀) (interior_mem_ne_zero_of_salient C hC hx₀)
  let d₁ : ℝ := birkhoffHilbertMetric C x₀ (T x₀)
  have hd₁_nn : 0 ≤ d₁ := birkhoffHilbertMetric_nonneg C hC hx₀ hTx₀
  let Cconst : ℝ := 4 * R * (d₁ / (1 - κ))
  have hC_nn : 0 ≤ Cconst := by positivity
  have htend_zero : Tendsto (fun m : ℕ => Cconst * κ ^ m) atTop (𝓝 0) := by
    simpa [mul_zero] using (tendsto_pow_atTop_nhds_zero_of_lt_one hκ_nn hκ_lt1).const_mul Cconst
  rw [Metric.cauchySeq_iff]
  intro ε hε_pos
  obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.mp htend_zero) ε hε_pos
  refine ⟨N, fun m hm n hn => ?_⟩
  wlog hmn : m ≤ n generalizing m n
  · rw [dist_comm]
    exact this n hn m hm (le_of_not_ge hmn)
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hmn
  have hm_sl := ray_iterate_mem_slice_and_interior C hC φ hφ T hT_int hx₀ m
  have hmd_sl := ray_iterate_mem_slice_and_interior C hC φ hφ T hT_int hx₀ (m + d)
  have hlip := norm_sub_le_of_birkhoff_hilbert_metric C hC φ hφ hR hbound
    hm_sl.1 hmd_sl.1 hm_sl.2 hmd_sl.2
  have htail := birkhoff_ray_iterate_tail_bound C hC φ hφ T hT_int hΔ hdiam hx₀ m d
  have hdist_m : dist (Cconst * κ ^ m) 0 < ε := hN m hm
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (mul_nonneg hC_nn (pow_nonneg hκ_nn m))] at hdist_m
  have hnorm_le : ‖rayIterate T φ x₀ m - rayIterate T φ x₀ (m + d)‖ ≤ Cconst * κ ^ m := by
    calc
      ‖rayIterate T φ x₀ m - rayIterate T φ x₀ (m + d)‖
          ≤ 4 * R * birkhoffHilbertMetric C (rayIterate T φ x₀ m)
              (rayIterate T φ x₀ (m + d)) := hlip
      _ ≤ 4 * R * ((κ ^ m / (1 - κ)) * d₁) := mul_le_mul_of_nonneg_left htail (by positivity)
      _ = Cconst * κ ^ m := by dsimp [Cconst]; ring
  rw [dist_eq_norm]
  exact hnorm_le.trans_lt hdist_m

/-- **Denjoy–Wolff / Birkhoff Linear Cone Contraction Theorem**:
In a finite-dimensional real normed space with salient proper cone `C` and strictly positive
functional `φ` on `C \ {0}`, any linear operator `T` mapping `C \ {0} → interior C` with
finite projective diameter `Δ ≥ 0` admits a unique normalized positive eigenray
`v* ∈ coneSlice C φ ∩ interior C` (`T v* = φ (T v*) • v*`, `φ (T v*) > 0`) to which all
normalized interior orbits `rayIterate T φ y₀ k` converge both in norm and in
`birkhoffHilbertMetric`. -/
theorem birkhoff_denjoy_wolff_linear_contraction [FiniteDimensional ℝ E]
    (C : ProperCone ℝ E) (hC : C.toPointedCone.toConvexCone.Salient) [Nontrivial E]
    (φ : E →ₗ[ℝ] ℝ) (hφ : ∀ x ∈ C, x ≠ 0 → 0 < φ x)
    (T : E →ₗ[ℝ] E) (hT_int : ∀ w : E, w ∈ C → w ≠ 0 → T w ∈ interior (C : Set E))
    {Δ : ℝ} (hΔ : 0 ≤ Δ)
    (hdiam : ∀ u v : E, u ∈ C → u ≠ 0 → v ∈ C → v ≠ 0 →
      birkhoffHilbertMetric C (T u) (T v) ≤ Δ)
    {x₀ : E} (hx₀ : x₀ ∈ interior (C : Set E)) :
    ∃! vstar : E,
      vstar ∈ coneSlice C φ ∧
      vstar ∈ interior (C : Set E) ∧
      0 < φ (T vstar) ∧
      T vstar = φ (T vstar) • vstar ∧
      (∀ y₀ ∈ interior (C : Set E),
        Tendsto (rayIterate T φ y₀) atTop (𝓝 vstar) ∧
        Tendsto (fun k => birkhoffHilbertMetric C (rayIterate T φ y₀ k) vstar) atTop (𝓝 0)) ∧
      (∀ w ∈ C, w ≠ 0 → ∀ μ : ℝ, T w = μ • w → rayNormalize φ w = vstar) := by
  have hcauchy : CauchySeq (rayIterate T φ x₀) :=
    cauchy_seq_ray_iterate C hC φ hφ T hT_int hΔ hdiam hx₀
  have hmem : ∀ k : ℕ, rayIterate T φ x₀ k ∈ coneSlice C φ := fun k =>
    (ray_iterate_mem_slice_and_interior C hC φ hφ T hT_int hx₀ k).1
  obtain ⟨vstar, htend_x₀⟩ := cauchySeq_tendsto_of_complete hcauchy
  have hv_slice : vstar ∈ coneSlice C φ :=
    (is_closed_cone_slice C φ).mem_of_tendsto htend_x₀ (Eventually.of_forall hmem)
  have hv_ne : vstar ≠ 0 := by
    intro h0
    have h1 := hv_slice.2
    simp [h0] at h1
  have hTv_int : T vstar ∈ interior (C : Set E) := hT_int vstar hv_slice.1 hv_ne
  have hTv_ne : T vstar ≠ 0 := interior_mem_ne_zero_of_salient C hC hTv_int
  have hφTv_pos : 0 < φ (T vstar) := hφ (T vstar) (interior_subset hTv_int) hTv_ne
  have hT_cont : Continuous T := T.continuous_of_finiteDimensional
  have hφ_cont : Continuous φ := φ.continuous_of_finiteDimensional
  have htend_shift : Tendsto (fun k => rayIterate T φ x₀ (k + 1)) atTop (𝓝 vstar) :=
    htend_x₀.comp (tendsto_add_atTop_nat 1)
  have htend_normT :
      Tendsto (fun k => rayNormalize φ (T (rayIterate T φ x₀ k))) atTop
        (𝓝 (rayNormalize φ (T vstar))) := by
    have hT_seq : Tendsto (fun k => T (rayIterate T φ x₀ k)) atTop (𝓝 (T vstar)) :=
      (hT_cont.tendsto vstar).comp htend_x₀
    have hφT_seq : Tendsto (fun k => (φ (T (rayIterate T φ x₀ k)))⁻¹) atTop
        (𝓝 (φ (T vstar))⁻¹) :=
      ((hφ_cont.tendsto (T vstar)).comp hT_seq).inv₀ hφTv_pos.ne'
    exact hφT_seq.smul hT_seq
  have hstep_eq : ∀ k : ℕ, rayNormalize φ (T (rayIterate T φ x₀ k)) = rayIterate T φ x₀ (k + 1) := by
    intro k
    have hTk := linear_pow_mem_interior C hC T hT_int hx₀ k
    have hφTk_pos : 0 < φ ((T ^ k) x₀) :=
      hφ _ (interior_subset hTk) (interior_mem_ne_zero_of_salient C hC hTk)
    have hT_k1 : (T ^ (k + 1)) x₀ ∈ interior (C : Set E) :=
      linear_pow_mem_interior C hC T hT_int hx₀ (k + 1)
    have hφT_k1_pos : 0 < φ ((T ^ (k + 1)) x₀) :=
      hφ _ (interior_subset hT_k1) (interior_mem_ne_zero_of_salient C hC hT_k1)
    have hnum : T (rayIterate T φ x₀ k) = (φ ((T ^ k) x₀))⁻¹ • (T ^ (k + 1)) x₀ := by
      simp [rayIterate, rayNormalize, pow_succ', map_smul]
    rw [rayNormalize, hnum, map_smul, smul_eq_mul, smul_smul]
    have hcancel :
        ((φ ((T ^ k) x₀))⁻¹ * φ ((T ^ (k + 1)) x₀))⁻¹ * (φ ((T ^ k) x₀))⁻¹ =
          (φ ((T ^ (k + 1)) x₀))⁻¹ := by
      field_simp [hφTk_pos.ne', hφT_k1_pos.ne']
    rw [hcancel]
    rfl
  have htend_normT' : Tendsto (fun k => rayIterate T φ x₀ (k + 1)) atTop
      (𝓝 (rayNormalize φ (T vstar))) := by
    simpa [hstep_eq] using htend_normT
  have hv_fixed : rayNormalize φ (T vstar) = vstar :=
    tendsto_nhds_unique htend_normT' htend_shift
  have hTv_eigen : T vstar = φ (T vstar) • vstar := by
    have h1 : (φ (T vstar))⁻¹ • T vstar = vstar := hv_fixed
    calc
      T vstar = φ (T vstar) • ((φ (T vstar))⁻¹ • T vstar) := by
        rw [smul_smul, mul_inv_cancel₀ hφTv_pos.ne', one_smul]
      _ = φ (T vstar) • vstar := by rw [h1]
  have hv_int : vstar ∈ interior (C : Set E) := by
    rw [← hv_fixed]
    exact ray_normalize_mem_interior C φ hTv_int hφTv_pos
  have hall_conv : ∀ y₀ ∈ interior (C : Set E),
      Tendsto (rayIterate T φ y₀) atTop (𝓝 vstar) ∧
      Tendsto (fun k => birkhoffHilbertMetric C (rayIterate T φ y₀ k) vstar) atTop (𝓝 0) := by
    intro y₀ hy₀
    obtain ⟨R, hR, hbound⟩ := exists_norm_bound_cone_slice C φ hφ
    let κ : ℝ := Real.tanh (Δ / 2)
    have hκ_nn : 0 ≤ κ := tanh_half_nonneg hΔ
    have hκ_lt1 : κ < 1 := tanh_half_lt_one Δ
    have htend_diff : Tendsto (fun k => rayIterate T φ y₀ k - rayIterate T φ x₀ k) atTop (𝓝 0) := by
      rw [Metric.tendsto_atTop]
      intro ε hε_pos
      let M : ℝ := 4 * R * birkhoffHilbertMetric C y₀ x₀
      have hM_nn : 0 ≤ M := mul_nonneg (by positivity) (birkhoffHilbertMetric_nonneg C hC hy₀ hx₀)
      have hpow0 : Tendsto (fun k => M * κ ^ k) atTop (𝓝 0) := by
        simpa [mul_zero] using (tendsto_pow_atTop_nhds_zero_of_lt_one hκ_nn hκ_lt1).const_mul M
      obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.mp hpow0) ε hε_pos
      refine ⟨N, fun k hk => ?_⟩
      have hyk := ray_iterate_mem_slice_and_interior C hC φ hφ T hT_int hy₀ k
      have hxk := ray_iterate_mem_slice_and_interior C hC φ hφ T hT_int hx₀ k
      have hlip := norm_sub_le_of_birkhoff_hilbert_metric C hC φ hφ hR hbound
        hyk.1 hxk.1 hyk.2 hxk.2
      have hcontr := birkhoff_ray_iterate_contraction C hC φ hφ T hT_int hΔ hdiam hy₀ hx₀ k
      have hN' : dist (M * κ ^ k) 0 < ε := hN k hk
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (mul_nonneg hM_nn (pow_nonneg hκ_nn k))] at hN'
      rw [dist_zero_right]
      calc
        ‖rayIterate T φ y₀ k - rayIterate T φ x₀ k‖
            ≤ 4 * R * birkhoffHilbertMetric C (rayIterate T φ y₀ k) (rayIterate T φ x₀ k) := hlip
        _ ≤ 4 * R * (κ ^ k * birkhoffHilbertMetric C y₀ x₀) :=
              mul_le_mul_of_nonneg_left hcontr (by positivity)
        _ = M * κ ^ k := by dsimp [M]; ring
        _ < ε := hN'
    have htend_y₀ : Tendsto (rayIterate T φ y₀) atTop (𝓝 vstar) := by
      have hsum : (fun k => (rayIterate T φ y₀ k - rayIterate T φ x₀ k) + rayIterate T φ x₀ k) =
          rayIterate T φ y₀ := by
        ext k
        abel
      rw [← hsum]
      simpa using htend_diff.add htend_x₀
    exact ⟨htend_y₀, tendsto_birkhoff_hilbert_metric_of_tendsto_interior C hC hv_int htend_y₀⟩
  have heigen_unique : ∀ w ∈ C, w ≠ 0 → ∀ μ : ℝ, T w = μ • w → rayNormalize φ w = vstar := by
    intro w hw hw_ne μ hTw
    have hTw_int : T w ∈ interior (C : Set E) := hT_int w hw hw_ne
    have hμ_pos : 0 < μ := by
      rcases lt_trichotomy μ 0 with hneg | rfl | hpos
      · have hneg_w : (-μ) • w ∈ C := C.smul_mem hw (neg_pos.mpr hneg).le
        have hTw_mem : μ • w ∈ C := hTw ▸ interior_subset hTw_int
        have hTw_ne : μ • w ≠ 0 := hTw ▸ interior_mem_ne_zero_of_salient C hC hTw_int
        have hneg_eq : -(μ • w) = (-μ) • w := by module
        exfalso
        exact hC (μ • w) hTw_mem hTw_ne (hneg_eq ▸ hneg_w)
      · simp at hTw
        exact absurd hTw (interior_mem_ne_zero_of_salient C hC hTw_int)
      · exact hpos
    have hw_int : w ∈ interior (C : Set E) := by
      have hrew : w = μ⁻¹ • T w := by
        rw [hTw, smul_smul, inv_mul_cancel₀ hμ_pos.ne', one_smul]
      rw [hrew]
      exact smul_mem_interior_of_pos C (inv_pos.mpr hμ_pos) hTw_int
    have hconst : ∀ k : ℕ, rayIterate T φ w k = rayNormalize φ w := by
      intro k
      have hpow : (T ^ k) w = μ ^ k • w := by
        induction k with
        | zero => simp
        | succ k ih =>
          rw [pow_succ']
          change T ((T ^ k) w) = μ ^ (k + 1) • w
          rw [ih, map_smul, hTw, smul_smul, mul_comm, ← pow_succ']
      have hμk_pos : 0 < μ ^ k := pow_pos hμ_pos k
      have hφw_pos : 0 < φ w := hφ w hw hw_ne
      rw [rayIterate, rayNormalize, hpow, map_smul, smul_eq_mul, smul_smul]
      have hcancel : (μ ^ k * φ w)⁻¹ * μ ^ k = (φ w)⁻¹ := by
        field_simp [hμk_pos.ne', hφw_pos.ne']
      rw [hcancel]
      rfl
    have htend_w := (hall_conv w hw_int).1
    rw [show rayIterate T φ w = fun _ => rayNormalize φ w from funext hconst] at htend_w
    exact tendsto_const_nhds_iff.mp htend_w
  refine ⟨vstar, ⟨hv_slice, hv_int, hφTv_pos, hTv_eigen, hall_conv, heigen_unique⟩, ?_⟩
  rintro w ⟨hw_sl, _, _, hw_eig, _, _⟩
  have hw_ne : w ≠ 0 := by
    intro h0
    have h1 := hw_sl.2
    simp [h0] at h1
  have hw_norm : rayNormalize φ w = w := by
    simp [rayNormalize, hw_sl.2]
  rw [← hw_norm]
  exact heigen_unique w hw_sl.1 hw_ne (φ (T w)) hw_eig

private lemma exists_unbounded_strict_mono_subseq {d : ℕ → ℝ}
    (hunb : ¬ BddAbove (Set.range d)) :
    ∃ seq : ℕ → ℕ, StrictMono seq ∧ ∀ j : ℕ, (j : ℝ) ≤ d (seq j) := by
  have hex : ∀ N : ℕ, ∀ M : ℝ, ∃ k > N, M ≤ d k := by
    intro N M
    by_contra hnone
    push Not at hnone
    let B : ℝ := Finset.sup' (Finset.range (N + 1)) ⟨0, Finset.mem_range.mpr (Nat.zero_lt_succ N)⟩ d
    apply hunb
    refine ⟨max M B, ?_⟩
    rintro _ ⟨k, rfl⟩
    rcases le_or_gt k N with hk | hk
    · have hk_mem : k ∈ Finset.range (N + 1) := Finset.mem_range.mpr (Nat.lt_succ_of_le hk)
      exact (Finset.le_sup' d hk_mem).trans (le_max_right _ _)
    · exact (hnone k hk).le.trans (le_max_left _ _)
  let step : ℕ → ℕ × ℕ := Nat.rec
    (Classical.choose (hex 0 0), 0)
    (fun j p => (Classical.choose (hex p.1 (j + 1)), j + 1))
  let seq : ℕ → ℕ := fun j => (step j).1
  have hspec0 : (seq 0 > 0) ∧ ((0 : ℝ) ≤ d (seq 0)) := by
    simpa [seq, step] using Classical.choose_spec (hex 0 0)
  have hspec_succ : ∀ j : ℕ, seq (j + 1) > seq j ∧ ((j + 1 : ℕ) : ℝ) ≤ d (seq (j + 1)) := by
    intro j
    simpa [seq, step] using Classical.choose_spec (hex (seq j) ((j + 1 : ℕ) : ℝ))
  refine ⟨seq, strictMono_nat_of_lt_succ fun j => (hspec_succ j).1, fun j => ?_⟩
  cases j with
  | zero => exact hspec0.2
  | succ j => exact (hspec_succ j).2

/-- **General Hilbert-Nonexpansive Denjoy–Wolff Dichotomy**:
For any `birkhoffHilbertMetric`-nonexpansive map `f : ConeInteriorPoint C → ConeInteriorPoint C`
on a finite-dimensional salient proper cone with slice functional `φ`, every orbit `x₀` satisfies:
- either the orbit is bounded in `birkhoffHilbertMetric` and every cluster point of the
  normalized orbit lies in `coneSlice C φ ∩ interior C` (with at least one cluster point),
- or the orbit is unbounded in `birkhoffHilbertMetric` and the normalized orbit admits a
  cluster point on the cone boundary `coneSlice C φ ∩ frontier (C : Set E)`. -/
theorem denjoy_wolff_nonexpansive_dichotomy [FiniteDimensional ℝ E]
    (C : ProperCone ℝ E) (hC : C.toPointedCone.toConvexCone.Salient) [Nontrivial E]
    (φ : E →ₗ[ℝ] ℝ) (hφ : ∀ x ∈ C, x ≠ 0 → 0 < φ x)
    (f : ConeInteriorPoint C → ConeInteriorPoint C)
    (hf_nonexp : ∀ x y : ConeInteriorPoint C,
      birkhoffHilbertMetric C (f x).1 (f y).1 ≤ birkhoffHilbertMetric C x.1 y.1)
    (x₀ : ConeInteriorPoint C) :
    let u : ℕ → E := fun k => rayNormalize φ (f^[k] x₀).1
    (BddAbove (Set.range (fun k => birkhoffHilbertMetric C (f^[k] x₀).1 x₀.1)) ∧
      (∃ w ∈ coneSlice C φ ∩ interior (C : Set E), MapClusterPt w atTop u) ∧
      (∀ w : E, MapClusterPt w atTop u → w ∈ coneSlice C φ ∩ interior (C : Set E))) ∨
    (¬ BddAbove (Set.range (fun k => birkhoffHilbertMetric C (f^[k] x₀).1 x₀.1)) ∧
      ∃ w ∈ coneSlice C φ ∩ frontier (C : Set E), MapClusterPt w atTop u) := by
  intro u
  have _ : ∀ x y : ConeInteriorPoint C,
      birkhoffHilbertMetric C (f x).1 (f y).1 ≤ birkhoffHilbertMetric C x.1 y.1 := hf_nonexp
  have hcomp : IsCompact (coneSlice C φ) := is_compact_cone_slice C φ hφ
  have hclosed : IsClosed (coneSlice C φ) := is_closed_cone_slice C φ
  have hu_mem : ∀ k : ℕ, u k ∈ coneSlice C φ := fun k =>
    ray_normalize_mem_cone_slice C φ (interior_subset (f^[k] x₀).2)
      (hφ _ (interior_subset (f^[k] x₀).2) (interior_mem_ne_zero_of_salient C hC (f^[k] x₀).2))
  have hx₀_ne : x₀.1 ≠ 0 := interior_mem_ne_zero_of_salient C hC x₀.2
  have hφx₀ : 0 < φ x₀.1 := hφ _ (interior_subset x₀.2) hx₀_ne
  let u₀ : E := rayNormalize φ x₀.1
  have hu₀_sl : u₀ ∈ coneSlice C φ := ray_normalize_mem_cone_slice C φ (interior_subset x₀.2) hφx₀
  have hu₀_int : u₀ ∈ interior (C : Set E) := ray_normalize_mem_interior C φ x₀.2 hφx₀
  by_cases hbdd : BddAbove (Set.range (fun k => birkhoffHilbertMetric C (f^[k] x₀).1 x₀.1))
  · left
    obtain ⟨M, hM⟩ := hbdd
    let K : Set E := coneSlice C φ ∩ {z : E | z - Real.exp (-(2 * M)) • u₀ ∈ C}
    have hK_closed : IsClosed K :=
      hclosed.inter (C.isClosed.preimage (continuous_id.sub continuous_const))
    have hu_in_K : ∀ k : ℕ, u k ∈ K := by
      intro k
      refine ⟨hu_mem k, ?_⟩
      have hfk_pos : 0 < φ (f^[k] x₀).1 :=
        hφ _ (interior_subset (f^[k] x₀).2) (interior_mem_ne_zero_of_salient C hC (f^[k] x₀).2)
      have hdk : birkhoffHilbertMetric C (u k) u₀ ≤ M := by
        have hproj : birkhoffHilbertMetric C (u k) u₀ =
            birkhoffHilbertMetric C (f^[k] x₀).1 x₀.1 :=
          birkhoffHilbertMetric_projective C _ _ (inv_pos.mpr hfk_pos) (inv_pos.mpr hφx₀) _ _
        rw [hproj]
        exact hM ⟨k, rfl⟩
      have huk_int : u k ∈ interior (C : Set E) :=
        ray_normalize_mem_interior C φ (f^[k] x₀).2 hfk_pos
      let β : ℝ := upperGauge C (u k) u₀
      let α : ℝ := lowerGauge C (u k) u₀
      have hβ_pos : 0 < β := upperGauge_pos_of_mem_interior C hC huk_int hu₀_int
      have hMyx_pos : 0 < upperGauge C u₀ (u k) :=
        upperGauge_pos_of_mem_interior C hC hu₀_int huk_int
      have hα_pos : 0 < α := inv_pos.mpr hMyx_pos
      have hcone_β : β • u₀ - u k ∈ C := coneLE_upperGauge_of_mem_interior C hu₀_int
      have hcone_α : u k - α • u₀ ∈ C := by
        have hraw := coneLE_upperGauge_of_mem_interior C huk_int (x := u₀)
        change upperGauge C u₀ (u k) • u k - u₀ ∈ C at hraw
        have hsc := C.smul_mem hraw hα_pos.le
        have hrew : α • (upperGauge C u₀ (u k) • u k - u₀) = u k - α • u₀ := by
          dsimp [α, lowerGauge]
          rw [smul_sub, smul_smul, inv_mul_cancel₀ hMyx_pos.ne', one_smul]
        rwa [hrew] at hsc
      have hφ_nn : ∀ z ∈ C, 0 ≤ φ z := fun z hz => by
        by_cases hz0 : z = 0 <;> [simp [hz0]; exact (hφ z hz hz0).le]
      have h1_le_β : 1 ≤ β := by
        have h0 := hφ_nn _ hcone_β
        rw [map_sub, map_smul, smul_eq_mul, (hu_mem k).2, hu₀_sl.2, mul_one] at h0
        linarith
      have hratio : β / α = Real.exp (2 * birkhoffHilbertMetric C (u k) u₀) := by
        have h2 : 2 * birkhoffHilbertMetric C (u k) u₀ = Real.log (β / α) := by
          dsimp [birkhoffHilbertMetric]
          ring
        rw [h2, Real.exp_log (div_pos hβ_pos hα_pos)]
      have hexp_le_α : Real.exp (-(2 * M)) ≤ α := by
        have h1 : α⁻¹ ≤ Real.exp (2 * M) := by
          calc
            α⁻¹ = 1 * α⁻¹ := (one_mul _).symm
            _ ≤ β * α⁻¹ := mul_le_mul_of_nonneg_right h1_le_β (inv_pos.mpr hα_pos).le
            _ = β / α := (div_eq_mul_inv β α).symm
            _ = Real.exp (2 * birkhoffHilbertMetric C (u k) u₀) := hratio
            _ ≤ Real.exp (2 * M) := Real.exp_le_exp.mpr (by linarith)
        rw [Real.exp_neg]
        exact inv_le_of_inv_le₀ hα_pos h1
      have hgap : (α - Real.exp (-(2 * M))) • u₀ ∈ C :=
        C.smul_mem (interior_subset hu₀_int) (sub_nonneg.mpr hexp_le_α)
      have hsum : (u k - α • u₀) + (α - Real.exp (-(2 * M))) • u₀ ∈ C :=
        C.add_mem hcone_α hgap
      have hrew : (u k - α • u₀) + (α - Real.exp (-(2 * M))) • u₀ =
          u k - Real.exp (-(2 * M)) • u₀ := by module
      rwa [hrew] at hsum
    have hK_int : ∀ w ∈ K, w ∈ coneSlice C φ ∩ interior (C : Set E) := by
      intro w hw
      refine ⟨hw.1, ?_⟩
      have hrew : w = Real.exp (-(2 * M)) • u₀ + (w - Real.exp (-(2 * M)) • u₀) := by abel
      rw [hrew]
      exact add_mem_interior_of_mem_interior_of_mem C
        (smul_mem_interior_of_pos C (Real.exp_pos _) hu₀_int) hw.2
    have hcluster_in_K : ∀ w : E, MapClusterPt w atTop u → w ∈ K := by
      intro w hw
      have hpr : map u atTop ≤ 𝓟 K := tendsto_principal.mpr (Eventually.of_forall hu_in_K)
      exact hK_closed.closure_subset (mem_closure_iff_clusterPt.mpr (ClusterPt.mono hw hpr))
    obtain ⟨w₀, hw₀_mem, φsub, hφsub_mono, hsub⟩ := hcomp.tendsto_subseq hu_mem
    have hcl₀ : MapClusterPt w₀ atTop u :=
      ClusterPt.mono hsub.mapClusterPt (Filter.map_mono hφsub_mono.tendsto_atTop)
    exact ⟨⟨M, hM⟩, ⟨w₀, hK_int w₀ (hcluster_in_K w₀ hcl₀), hcl₀⟩,
      fun w hw => hK_int w (hcluster_in_K w hw)⟩
  · right
    refine ⟨hbdd, ?_⟩
    obtain ⟨seq, hseq_mono, hseq_ge⟩ := exists_unbounded_strict_mono_subseq hbdd
    obtain ⟨w, hw_sl, ψ, hψ_mono, hsub⟩ := hcomp.tendsto_subseq (fun j => hu_mem (seq j))
    have hcomp_mono : StrictMono (seq ∘ ψ) := hseq_mono.comp hψ_mono
    have hcl : MapClusterPt w atTop u :=
      ClusterPt.mono hsub.mapClusterPt (Filter.map_mono hcomp_mono.tendsto_atTop)
    refine ⟨w, ⟨hw_sl, ?_⟩, hcl⟩
    have hw_not_int : w ∉ interior (C : Set E) := by
      intro hw_int
      have hbd_tend := tendsto_birkhoff_hilbert_metric_of_tendsto_interior C hC hw_int hsub
      obtain ⟨J, hJ⟩ := (Metric.tendsto_atTop.mp hbd_tend) 1 one_pos
      let Mbound : ℝ := 1 + birkhoffHilbertMetric C w x₀.1
      have hbound_all : ∀ j ≥ J,
          birkhoffHilbertMetric C (f^[seq (ψ j)] x₀).1 x₀.1 ≤ Mbound := by
        intro j hj
        let k := seq (ψ j)
        have hfk_pos : 0 < φ (f^[k] x₀).1 :=
          hφ _ (interior_subset (f^[k] x₀).2) (interior_mem_ne_zero_of_salient C hC (f^[k] x₀).2)
        have huk_int : u k ∈ interior (C : Set E) :=
          ray_normalize_mem_interior C φ (f^[k] x₀).2 hfk_pos
        have hproj : birkhoffHilbertMetric C (f^[k] x₀).1 x₀.1 =
            birkhoffHilbertMetric C (u k) x₀.1 := by
          simpa [u, rayNormalize] using (birkhoffHilbertMetric_projective C (φ (f^[k] x₀).1)⁻¹ 1
            (inv_pos.mpr hfk_pos) one_pos (f^[k] x₀).1 x₀.1).symm
        have htri := birkhoffHilbertMetric_triangle C hC huk_int hw_int x₀.2
        have hdist1 : birkhoffHilbertMetric C (u k) w < 1 := by
          have hd := hJ j hj
          change |birkhoffHilbertMetric C (u k) w - 0| < 1 at hd
          rwa [sub_zero, abs_of_nonneg (birkhoffHilbertMetric_nonneg C hC huk_int hw_int)] at hd
        rw [hproj]
        linarith
      obtain ⟨j₀, hj₀⟩ := exists_nat_gt Mbound
      let j := max J j₀
      have hle1 : Mbound < (ψ j : ℝ) := by
        have h1 : (j₀ : ℝ) ≤ (j : ℝ) := by exact_mod_cast le_max_right J j₀
        have h2 : (j : ℝ) ≤ (ψ j : ℝ) := by exact_mod_cast hψ_mono.id_le j
        linarith
      have hle2 : (ψ j : ℝ) ≤ birkhoffHilbertMetric C (f^[seq (ψ j)] x₀).1 x₀.1 :=
        hseq_ge (ψ j)
      have hle3 : birkhoffHilbertMetric C (f^[seq (ψ j)] x₀).1 x₀.1 ≤ Mbound :=
        hbound_all j (le_max_left J j₀)
      linarith
    rw [frontier, C.isClosed.closure_eq]
    exact ⟨hw_sl.1, hw_not_int⟩

/-- **Interior Wolff Contraction Convergence**:
If a map `f : ConeInteriorPoint C → ConeInteriorPoint C` strictly contracts
`birkhoffHilbertMetric` toward an interior point `w*` (`d_H(f x, w*) ≤ κ * d_H(x, w*)`
with `0 ≤ κ < 1`), then every normalized orbit `rayNormalize φ (f^[k] x₀).1` converges
in norm and in `birkhoffHilbertMetric` to `rayNormalize φ w*.1`. -/
theorem denjoy_wolff_interior_contraction_convergence [FiniteDimensional ℝ E]
    (C : ProperCone ℝ E) (hC : C.toPointedCone.toConvexCone.Salient) [Nontrivial E]
    (φ : E →ₗ[ℝ] ℝ) (hφ : ∀ x ∈ C, x ≠ 0 → 0 < φ x)
    (f : ConeInteriorPoint C → ConeInteriorPoint C)
    (wstar : ConeInteriorPoint C)
    {κ : ℝ} (hκ_nn : 0 ≤ κ) (hκ_lt1 : κ < 1)
    (hf_contr : ∀ x : ConeInteriorPoint C,
      birkhoffHilbertMetric C (f x).1 wstar.1 ≤ κ * birkhoffHilbertMetric C x.1 wstar.1)
    (x₀ : ConeInteriorPoint C) :
    let ustar : E := rayNormalize φ wstar.1
    Tendsto (fun k => rayNormalize φ (f^[k] x₀).1) atTop (𝓝 ustar) ∧
      Tendsto (fun k => birkhoffHilbertMetric C (rayNormalize φ (f^[k] x₀).1) ustar) atTop (𝓝 0) := by
  intro ustar
  obtain ⟨R, hR, hbound⟩ := exists_norm_bound_cone_slice C φ hφ
  have hw_pos : 0 < φ wstar.1 :=
    hφ _ (interior_subset wstar.2) (interior_mem_ne_zero_of_salient C hC wstar.2)
  have hustar_sl : ustar ∈ coneSlice C φ :=
    ray_normalize_mem_cone_slice C φ (interior_subset wstar.2) hw_pos
  have hustar_int : ustar ∈ interior (C : Set E) :=
    ray_normalize_mem_interior C φ wstar.2 hw_pos
  have hiter_bound : ∀ k : ℕ,
      birkhoffHilbertMetric C (rayNormalize φ (f^[k] x₀).1) ustar ≤
        κ ^ k * birkhoffHilbertMetric C x₀.1 wstar.1 := by
    intro k
    have hfk_pos : 0 < φ (f^[k] x₀).1 :=
      hφ _ (interior_subset (f^[k] x₀).2) (interior_mem_ne_zero_of_salient C hC (f^[k] x₀).2)
    have hproj : birkhoffHilbertMetric C (rayNormalize φ (f^[k] x₀).1) ustar =
        birkhoffHilbertMetric C (f^[k] x₀).1 wstar.1 :=
      birkhoffHilbertMetric_projective C _ _ (inv_pos.mpr hfk_pos) (inv_pos.mpr hw_pos) _ _
    rw [hproj]
    clear hfk_pos hproj
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Function.iterate_succ_apply']
      calc
        birkhoffHilbertMetric C (f (f^[k] x₀)).1 wstar.1
            ≤ κ * birkhoffHilbertMetric C (f^[k] x₀).1 wstar.1 := hf_contr (f^[k] x₀)
        _ ≤ κ * (κ ^ k * birkhoffHilbertMetric C x₀.1 wstar.1) :=
              mul_le_mul_of_nonneg_left ih hκ_nn
        _ = κ ^ (k + 1) * birkhoffHilbertMetric C x₀.1 wstar.1 := by
              rw [pow_succ', mul_assoc]
  have hd_nn : 0 ≤ birkhoffHilbertMetric C x₀.1 wstar.1 :=
    birkhoffHilbertMetric_nonneg C hC x₀.2 wstar.2
  have htend_bd : Tendsto (fun k => birkhoffHilbertMetric C (rayNormalize φ (f^[k] x₀).1) ustar)
      atTop (𝓝 0) := by
    have htend_rhs : Tendsto (fun k => κ ^ k * birkhoffHilbertMetric C x₀.1 wstar.1) atTop (𝓝 0) := by
      simpa [zero_mul] using
        (tendsto_pow_atTop_nhds_zero_of_lt_one hκ_nn hκ_lt1).mul_const
          (birkhoffHilbertMetric C x₀.1 wstar.1)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds htend_rhs (fun k => ?_) hiter_bound
    have hfk_pos : 0 < φ (f^[k] x₀).1 :=
      hφ _ (interior_subset (f^[k] x₀).2) (interior_mem_ne_zero_of_salient C hC (f^[k] x₀).2)
    exact birkhoffHilbertMetric_nonneg C hC
      (ray_normalize_mem_interior C φ (f^[k] x₀).2 hfk_pos) hustar_int
  have htend_norm : Tendsto (fun k => rayNormalize φ (f^[k] x₀).1) atTop (𝓝 ustar) := by
    rw [Metric.tendsto_atTop]
    intro ε hε_pos
    let M : ℝ := 4 * R + 1
    have hM_pos : 0 < M := by positivity
    obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.mp htend_bd) (ε / M) (div_pos hε_pos hM_pos)
    refine ⟨N, fun k hk => ?_⟩
    have hfk_pos : 0 < φ (f^[k] x₀).1 :=
      hφ _ (interior_subset (f^[k] x₀).2) (interior_mem_ne_zero_of_salient C hC (f^[k] x₀).2)
    have huk_sl : rayNormalize φ (f^[k] x₀).1 ∈ coneSlice C φ :=
      ray_normalize_mem_cone_slice C φ (interior_subset (f^[k] x₀).2) hfk_pos
    have huk_int : rayNormalize φ (f^[k] x₀).1 ∈ interior (C : Set E) :=
      ray_normalize_mem_interior C φ (f^[k] x₀).2 hfk_pos
    have hlip := norm_sub_le_of_birkhoff_hilbert_metric C hC φ hφ hR hbound
      huk_sl hustar_sl huk_int hustar_int
    have hd_lt : birkhoffHilbertMetric C (rayNormalize φ (f^[k] x₀).1) ustar < ε / M := by
      have hd := hN k hk
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (birkhoffHilbertMetric_nonneg C hC huk_int hustar_int)] at hd
      exact hd
    rw [dist_eq_norm]
    calc
      ‖rayNormalize φ (f^[k] x₀).1 - ustar‖
          ≤ 4 * R * birkhoffHilbertMetric C (rayNormalize φ (f^[k] x₀).1) ustar := hlip
      _ ≤ M * birkhoffHilbertMetric C (rayNormalize φ (f^[k] x₀).1) ustar :=
            mul_le_mul_of_nonneg_right (by dsimp [M]; linarith)
              (birkhoffHilbertMetric_nonneg C hC huk_int hustar_int)
      _ < M * (ε / M) := mul_lt_mul_of_pos_left hd_lt hM_pos
      _ = ε := mul_div_cancel₀ ε hM_pos.ne'
  exact ⟨htend_norm, htend_bd⟩

/-- **Boundary Wolff-Point Single-Ray Convergence**:
If `wstar ∈ coneSlice C φ` is exposed by a linear functional `ψ : E →ₗ[ℝ] ℝ`
(`ψ w ≤ ψ wstar` on `coneSlice C φ` with equality iff `w = wstar`) and the
normalized orbit approaches the exposed value `ψ (u k) → ψ wstar` (for instance under
horoball contraction `ψ (u (k + 1)) ≥ ψ (u k) + α * (ψ wstar - ψ (u k))`), then
the normalized orbit converges in norm to `wstar`. -/
theorem denjoy_wolff_boundary_wolff_convergence [FiniteDimensional ℝ E]
    (C : ProperCone ℝ E) (φ : E →ₗ[ℝ] ℝ) (hφ : ∀ x ∈ C, x ≠ 0 → 0 < φ x)
    (ψ : E →ₗ[ℝ] ℝ) (wstar : E)
    (hexp : ∀ w ∈ coneSlice C φ, ψ w = ψ wstar → w = wstar)
    (u : ℕ → E) (hu_mem : ∀ k : ℕ, u k ∈ coneSlice C φ)
    (hψ_tend : Tendsto (fun k => ψ (u k)) atTop (𝓝 (ψ wstar))) :
    Tendsto u atTop (𝓝 wstar) := by
  have hcomp : IsCompact (coneSlice C φ) := is_compact_cone_slice C φ hφ
  have hψ_cont : Continuous ψ := ψ.continuous_of_finiteDimensional
  by_contra hnot
  rw [Metric.tendsto_atTop] at hnot
  push Not at hnot
  obtain ⟨ε, hε_pos, hfreq⟩ := hnot
  let step : ℕ → ℕ := Nat.rec
    (Classical.choose (hfreq 0))
    (fun _ n => Classical.choose (hfreq (n + 1)))
  have hstep_gt : ∀ j : ℕ, step j < step (j + 1) ∧ ε ≤ dist (u (step (j + 1))) wstar := by
    intro j
    have hsp := Classical.choose_spec (hfreq (step j + 1))
    exact ⟨Nat.lt_of_succ_le hsp.1, hsp.2⟩
  have hstep_ge0 : ε ≤ dist (u (step 0)) wstar :=
    (Classical.choose_spec (hfreq 0)).2
  have hstep_dist : ∀ j : ℕ, ε ≤ dist (u (step j)) wstar := by
    intro j
    cases j with
    | zero => exact hstep_ge0
    | succ j => exact (hstep_gt j).2
  have hstep_mono : StrictMono step := strictMono_nat_of_lt_succ fun j => (hstep_gt j).1
  obtain ⟨w, hw_sl, θ, hθ_mono, hsub⟩ := hcomp.tendsto_subseq (fun j => hu_mem (step j))
  have hψ_sub1 : Tendsto (fun j => ψ (u (step (θ j)))) atTop (𝓝 (ψ w)) :=
    (hψ_cont.tendsto w).comp hsub
  have hcomp_mono : StrictMono (step ∘ θ) := hstep_mono.comp hθ_mono
  have hψ_sub2 : Tendsto (fun j => ψ (u (step (θ j)))) atTop (𝓝 (ψ wstar)) :=
    hψ_tend.comp hcomp_mono.tendsto_atTop
  have hψ_eq : ψ w = ψ wstar := tendsto_nhds_unique hψ_sub1 hψ_sub2
  have hw_eq : w = wstar := hexp w hw_sl hψ_eq
  rw [hw_eq] at hsub
  obtain ⟨J, hJ⟩ := (Metric.tendsto_atTop.mp hsub) ε hε_pos
  have h1 := hJ J le_rfl
  have h2 := hstep_dist (θ J)
  change dist (u (step (θ J))) wstar < ε at h1
  linarith

end DenjoyWolff

/-! ## Section 3: Symmetric-Cone Dikin–Birkhoff Bound & Binary Logarithmic Rate Duality -/

section SymmetricConeDikinAndRates

private lemma abs_quad_le_op_norm {n : ℕ} (H : Matrix (Fin n) (Fin n) ℝ) (v : Fin n → ℝ) :
    |v ⬝ᵥ H *ᵥ v| ≤ ‖H‖ * (v ⬝ᵥ v) := by
  let x : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 v
  have hinner : v ⬝ᵥ H *ᵥ v =
      @inner ℝ (EuclideanSpace ℝ (Fin n)) _ x (Matrix.toEuclideanCLM (𝕜 := ℝ) H x) := by
    simpa [x] using (Matrix.inner_toEuclideanCLM H x x).symm
  have hcs : |@inner ℝ (EuclideanSpace ℝ (Fin n)) _ x (Matrix.toEuclideanCLM (𝕜 := ℝ) H x)| ≤
      ‖x‖ * ‖Matrix.toEuclideanCLM (𝕜 := ℝ) H x‖ :=
    abs_real_inner_le_norm x (Matrix.toEuclideanCLM (𝕜 := ℝ) H x)
  have hop : ‖Matrix.toEuclideanCLM (𝕜 := ℝ) H x‖ ≤ ‖H‖ * ‖x‖ := by
    simpa [Matrix.l2_opNorm_toEuclideanCLM] using
      (Matrix.toEuclideanCLM (𝕜 := ℝ) H).le_opNorm x
  have hnorm_sq : ‖x‖ * ‖x‖ = v ⬝ᵥ v := by
    rw [← sq, EuclideanSpace.norm_sq_eq x]
    simp [x, dotProduct, sq]
  rw [hinner]
  calc
    |@inner ℝ (EuclideanSpace ℝ (Fin n)) _ x (Matrix.toEuclideanCLM (𝕜 := ℝ) H x)|
        ≤ ‖x‖ * ‖Matrix.toEuclideanCLM (𝕜 := ℝ) H x‖ := hcs
    _ ≤ ‖x‖ * (‖H‖ * ‖x‖) := mul_le_mul_of_nonneg_left hop (norm_nonneg x)
    _ = ‖H‖ * (‖x‖ * ‖x‖) := mul_left_comm ‖x‖ ‖H‖ ‖x‖
    _ = ‖H‖ * (v ⬝ᵥ v) := by rw [hnorm_sq]

/-- **Symmetric-Cone Dikin Ball → Birkhoff–Hilbert Metric Bound**:
For any positive-definite symmetric `B` and symmetric `A` inside the operator-norm Dikin ball
`‖normalizedSymmMat B (A - B)‖ ≤ r < 1`:
1. `A` is positive definite (`⟨A, hA⟩ ∈ interior (symmPSDCone n)`),
2. `(1 - r) • B ≤ A ≤ (1 + r) • B` in the Loewner cone order,
3. `birkhoffHilbertMetric (symmPSDCone n) ⟨A, hA⟩ ⟨B, hB_symm⟩ ≤ (1 / 2) * Real.log ((1 + r) / (1 - r))`. -/
theorem symm_psd_cone_dikin_birkhoff_bound {n : ℕ}
    {A B : Matrix (Fin n) (Fin n) ℝ}
    (hA : A.IsSymm) (hB : B.PosDef) (hB_symm : B.IsSymm)
    {r : ℝ} (hr_nn : 0 ≤ r) (hr_lt1 : r < 1)
    (hdikin : ‖normalizedSymmMat B (A - B)‖ ≤ r) :
    A.PosDef ∧
      coneLE (symmPSDCone n) ((1 - r) • (⟨B, hB_symm⟩ : SymmMatrix n)) ⟨A, hA⟩ ∧
      coneLE (symmPSDCone n) ⟨A, hA⟩ ((1 + r) • (⟨B, hB_symm⟩ : SymmMatrix n)) ∧
      birkhoffHilbertMetric (symmPSDCone n) ⟨A, hA⟩ ⟨B, hB_symm⟩ ≤
        (1 / 2 : ℝ) * Real.log ((1 + r) / (1 - r)) := by
  let S : Matrix (Fin n) (Fin n) ℝ := CFC.sqrt B
  have hS_symm : S.IsSymm := (CFC.sqrt_nonneg B).posSemidef.isHermitian
  have hSS : S * S = B := CFC.sqrt_mul_sqrt_self B hB.posSemidef.nonneg
  have hS_unit : IsUnit S := by
    rw [Matrix.isUnit_iff_isUnit_det]
    have hdet : S.det * S.det = B.det := by rw [← Matrix.det_mul, hSS]
    exact isUnit_of_mul_isUnit_left (hdet ▸ hB.det_pos.ne'.isUnit)
  have hS_inv : S * invSqrtMat B = 1 := by
    rw [invSqrtMat_eq_inv_sqrt hB]
    let _ := hS_unit.invertible
    exact Matrix.mul_inv_of_invertible S
  have hinv_S : invSqrtMat B * S = 1 := by
    rw [invSqrtMat_eq_inv_sqrt hB]
    let _ := hS_unit.invertible
    exact Matrix.inv_mul_of_invertible S
  have hconj : S * normalizedSymmMat B (A - B) * S = A - B := by
    unfold normalizedSymmMat
    calc
      S * (invSqrtMat B * (A - B) * invSqrtMat B) * S
          = (S * invSqrtMat B) * (A - B) * (invSqrtMat B * S) := by simp only [Matrix.mul_assoc]
      _ = 1 * (A - B) * 1 := by rw [hS_inv, hinv_S]
      _ = A - B := by simp
  have hquad_bound : ∀ v : Fin n → ℝ, |v ⬝ᵥ (A - B) *ᵥ v| ≤ r * (v ⬝ᵥ B *ᵥ v) := by
    intro v
    let z : Fin n → ℝ := S *ᵥ v
    have hvec : v ᵥ* S = z := by
      calc
        v ᵥ* S = v ᵥ* Sᵀ := by rw [hS_symm.eq]
        _ = S *ᵥ v := Matrix.vecMul_transpose S v
    have h1 : v ⬝ᵥ (A - B) *ᵥ v = z ⬝ᵥ normalizedSymmMat B (A - B) *ᵥ z := by
      calc
        v ⬝ᵥ (A - B) *ᵥ v = v ⬝ᵥ (S * (normalizedSymmMat B (A - B) * S)) *ᵥ v := by
            rw [← Matrix.mul_assoc, hconj]
        _ = v ⬝ᵥ S *ᵥ ((normalizedSymmMat B (A - B) * S) *ᵥ v) := by
            rw [Matrix.mulVec_mulVec]
        _ = (v ᵥ* S) ⬝ᵥ (normalizedSymmMat B (A - B) * S) *ᵥ v :=
            Matrix.dotProduct_mulVec v S _
        _ = z ⬝ᵥ normalizedSymmMat B (A - B) *ᵥ z := by
            rw [hvec, Matrix.mulVec_mulVec]
    have h2 : v ⬝ᵥ B *ᵥ v = z ⬝ᵥ z := by
      calc
        v ⬝ᵥ B *ᵥ v = v ⬝ᵥ (S * S) *ᵥ v := by rw [hSS]
        _ = v ⬝ᵥ S *ᵥ (S *ᵥ v) := by rw [Matrix.mulVec_mulVec]
        _ = (v ᵥ* S) ⬝ᵥ (S *ᵥ v) := Matrix.dotProduct_mulVec v S _
        _ = z ⬝ᵥ z := by rw [hvec]
    rw [h1, h2]
    calc
      |z ⬝ᵥ normalizedSymmMat B (A - B) *ᵥ z|
          ≤ ‖normalizedSymmMat B (A - B)‖ * (z ⬝ᵥ z) :=
            abs_quad_le_op_norm (normalizedSymmMat B (A - B)) z
      _ ≤ r * (z ⬝ᵥ z) := mul_le_mul_of_nonneg_right hdikin (dotProduct_self_star_nonneg z)
  have hcone_lb : coneLE (symmPSDCone n) ((1 - r) • (⟨B, hB_symm⟩ : SymmMatrix n)) ⟨A, hA⟩ := by
    rw [coneLE_symmPSDCone_iff]
    intro v
    have hq := (abs_le.mp (hquad_bound v)).1
    have hsub : v ⬝ᵥ (A - (1 - r) • B) *ᵥ v = v ⬝ᵥ (A - B) *ᵥ v + r * (v ⬝ᵥ B *ᵥ v) := by
      simp only [Matrix.sub_mulVec, Matrix.smul_mulVec, dotProduct_sub, dotProduct_smul, smul_eq_mul]
      ring
    change 0 ≤ v ⬝ᵥ (A - (1 - r) • B) *ᵥ v
    linarith
  have hcone_ub : coneLE (symmPSDCone n) ⟨A, hA⟩ ((1 + r) • (⟨B, hB_symm⟩ : SymmMatrix n)) := by
    rw [coneLE_symmPSDCone_iff]
    intro v
    have hq := (abs_le.mp (hquad_bound v)).2
    have hsub : v ⬝ᵥ ((1 + r) • B - A) *ᵥ v = r * (v ⬝ᵥ B *ᵥ v) - v ⬝ᵥ (A - B) *ᵥ v := by
      simp only [Matrix.sub_mulVec, Matrix.smul_mulVec, dotProduct_sub, dotProduct_smul, smul_eq_mul]
      ring
    change 0 ≤ v ⬝ᵥ ((1 + r) • B - A) *ᵥ v
    linarith
  have hA_pd : A.PosDef := by
    rw [Matrix.posDef_iff_dotProduct_mulVec]
    refine ⟨Matrix.isHermitian_iff_isSymm.mpr hA, fun v hv => ?_⟩
    have h1r : 0 < 1 - r := sub_pos.mpr hr_lt1
    have hvB : 0 < v ⬝ᵥ B *ᵥ v := by
      simpa [star_trivial] using hB.dotProduct_mulVec_pos hv
    have hq := (abs_le.mp (hquad_bound v)).1
    have hsplit : v ⬝ᵥ A *ᵥ v = v ⬝ᵥ B *ᵥ v + v ⬝ᵥ (A - B) *ᵥ v := by
      simp [Matrix.sub_mulVec, dotProduct_sub]
    rw [star_trivial, hsplit]
    nlinarith
  have h1r_pos : 0 < 1 - r := sub_pos.mpr hr_lt1
  have h1r_ge0 : 0 ≤ 1 + r := add_nonneg zero_le_one hr_nn
  have hM1 : upperGauge (symmPSDCone n) ⟨A, hA⟩ ⟨B, hB_symm⟩ ≤ 1 + r :=
    upperGauge_le_of_feasible (symmPSDCone n) ⟨A, hA⟩ ⟨B, hB_symm⟩ ⟨h1r_ge0, hcone_ub⟩
  have hM2 : upperGauge (symmPSDCone n) ⟨B, hB_symm⟩ ⟨A, hA⟩ ≤ (1 - r)⁻¹ := by
    apply upperGauge_le_of_feasible (symmPSDCone n) ⟨B, hB_symm⟩ ⟨A, hA⟩
    refine ⟨(inv_pos.mpr h1r_pos).le, ?_⟩
    change (1 - r)⁻¹ • (⟨A, hA⟩ : SymmMatrix n) - ⟨B, hB_symm⟩ ∈ symmPSDCone n
    have hsc := (symmPSDCone n).smul_mem hcone_lb (inv_pos.mpr h1r_pos).le
    have hrew :
        (1 - r)⁻¹ • ((⟨A, hA⟩ : SymmMatrix n) - (1 - r) • ⟨B, hB_symm⟩) =
          (1 - r)⁻¹ • (⟨A, hA⟩ : SymmMatrix n) - ⟨B, hB_symm⟩ := by
      rw [smul_sub, smul_smul, inv_mul_cancel₀ h1r_pos.ne', one_smul]
    rwa [hrew] at hsc
  have hmetric :
      birkhoffHilbertMetric (symmPSDCone n) ⟨A, hA⟩ ⟨B, hB_symm⟩ ≤
        (1 / 2 : ℝ) * Real.log ((1 + r) / (1 - r)) := by
    rcases eq_or_ne n 0 with rfl | hn_ne
    · have hEq : (⟨A, hA⟩ : SymmMatrix 0) = ⟨B, hB_symm⟩ := by
        apply Subtype.ext
        ext i j
        exact Fin.elim0 i
      rw [hEq, birkhoffHilbertMetric_eq_half_hilbertOrderDistance, hilbertOrderDistance]
      have h0 : upperGauge (symmPSDCone 0) ⟨B, hB_symm⟩ ⟨B, hB_symm⟩ ≤ 1 :=
        upperGauge_le_of_feasible _ _ _ ⟨zero_le_one, by simp [coneLE]⟩
      have h0_nn : 0 ≤ upperGauge (symmPSDCone 0) ⟨B, hB_symm⟩ ⟨B, hB_symm⟩ :=
        upperGauge_nonneg_of_mem_interior _
          ((posDef_iff_mem_interior_symmPSDCone hB_symm).mp hB)
      have h0_eq : upperGauge (symmPSDCone 0) ⟨B, hB_symm⟩ ⟨B, hB_symm⟩ = 0 := by
        apply le_antisymm _ h0_nn
        exact upperGauge_le_of_feasible _ _ _ ⟨le_rfl, by
          change (0 : ℝ) • (⟨B, hB_symm⟩ : SymmMatrix 0) - ⟨B, hB_symm⟩ ∈ symmPSDCone 0
          have hz : (-(⟨B, hB_symm⟩ : SymmMatrix 0)) = 0 := by
            apply Subtype.ext; ext i; exact Fin.elim0 i
          rw [zero_smul, zero_sub, hz]
          exact (symmPSDCone 0).zero_mem⟩
      rw [h0_eq, mul_zero, Real.log_zero, mul_zero]
      have hratio_ge1 : 1 ≤ (1 + r) / (1 - r) := (one_le_div h1r_pos).mpr (by linarith)
      exact mul_nonneg (by norm_num) (Real.log_nonneg hratio_ge1)
    · have hn : 0 < n := Nat.pos_of_ne_zero hn_ne
      have _ : Nontrivial (SymmMatrix n) := symmMatrix_nontrivial hn
      have hA_int := (posDef_iff_mem_interior_symmPSDCone hA).mp hA_pd
      have hB_int := (posDef_iff_mem_interior_symmPSDCone hB_symm).mp hB
      have hM1_pos : 0 < upperGauge (symmPSDCone n) ⟨A, hA⟩ ⟨B, hB_symm⟩ :=
        upperGauge_pos_of_mem_interior _ (symmPSDCone_salient n) hA_int hB_int
      have hM2_pos : 0 < upperGauge (symmPSDCone n) ⟨B, hB_symm⟩ ⟨A, hA⟩ :=
        upperGauge_pos_of_mem_interior _ (symmPSDCone_salient n) hB_int hA_int
      have hprod : upperGauge (symmPSDCone n) ⟨A, hA⟩ ⟨B, hB_symm⟩ *
          upperGauge (symmPSDCone n) ⟨B, hB_symm⟩ ⟨A, hA⟩ ≤ (1 + r) / (1 - r) := by
        rw [div_eq_mul_inv]
        exact mul_le_mul hM1 hM2 hM2_pos.le h1r_ge0
      rw [birkhoffHilbertMetric_eq_half_hilbertOrderDistance, hilbertOrderDistance]
      exact mul_le_mul_of_nonneg_left
        (Real.log_le_log (mul_pos hM1_pos hM2_pos) hprod) (by norm_num)
  exact ⟨hA_pd, hcone_lb, hcone_ub, hmetric⟩

/-- Base-2 dyadic partition sum `∑ x ∈ S, 2 ^ (-len x)` for a real length function `len`. -/
def binaryPartitionSum {α : Type*} (S : Finset α) (len : α → ℝ) : ℝ :=
  ∑ x ∈ S, (2 : ℝ) ^ (-len x)

/-- Natural-exponential partition sum `∑ x ∈ S, exp (-β * len x)`. -/
def expPartitionSum {α : Type*} (S : Finset α) (len : α → ℝ) (β : ℝ) : ℝ :=
  ∑ x ∈ S, Real.exp (-β * len x)

/-- **Binary Logarithmic Partition-Function Duality**:
At scale factor `β = Real.log 2`, the natural exponential partition sum equals the
base-2 dyadic partition sum identically for any finite index set and real weights. -/
theorem exp_partition_sum_eq_binary_partition_sum_at_log_two
    {α : Type*} (S : Finset α) (len : α → ℝ) :
    expPartitionSum S len (Real.log 2) = binaryPartitionSum S len := by
  unfold expPartitionSum binaryPartitionSum
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2)]
  congr 1
  ring

/-- Monotonicity of `expPartitionSum` in the inverse scale `β ≥ Real.log 2` for
nonnegative weights, bounding it by `binaryPartitionSum` (and by `1` under a Kraft bound). -/
theorem exp_partition_sum_le_binary_partition_sum
    {α : Type*} (S : Finset α) (len : α → ℝ) (hlen : ∀ x ∈ S, 0 ≤ len x)
    {β : ℝ} (hβ : Real.log 2 ≤ β) :
    expPartitionSum S len β ≤ binaryPartitionSum S len := by
  rw [← exp_partition_sum_eq_binary_partition_sum_at_log_two]
  unfold expPartitionSum
  refine Finset.sum_le_sum fun x hx => ?_
  apply Real.exp_le_exp.mpr
  have hmul : 0 ≤ (β - Real.log 2) * len x := mul_nonneg (sub_nonneg.mpr hβ) (hlen x hx)
  linarith

/-- **Binary-Scale Convex Contraction Rate Bound**:
Combines `exp_partition_sum_eq_binary_partition_sum_at_log_two` with the `Real.log 2` convex
rate scaling factor `η_rate * β * (Real.log 2) * Δ` under a Birkhoff cone contraction
of unscaled Hilbert diameter `Δ₁` (`Real.tanh (Δ₁ / 4)`). -/
theorem binary_rate_contraction_duality
    {E₁ E₂ : Type*}
    [NormedAddCommGroup E₁] [NormedSpace ℝ E₁] [Nontrivial E₁]
    [NormedAddCommGroup E₂] [NormedSpace ℝ E₂] [Nontrivial E₂]
    (C₁ : ProperCone ℝ E₁) (C₂ : ProperCone ℝ E₂)
    (hC₁ : C₁.toPointedCone.toConvexCone.Salient)
    (hC₂ : C₂.toPointedCone.toConvexCone.Salient)
    (T : E₁ →ₗ[ℝ] E₂)
    (hT_int : ∀ w : E₁, w ∈ C₁ → w ≠ 0 → T w ∈ interior (C₂ : Set E₂))
    {Δ₁ β η_rate : ℝ} (hΔ₁ : 0 ≤ Δ₁) (hβ : 0 ≤ β) (hη : 0 ≤ η_rate) (hη1 : η_rate ≤ 1)
    (hdiam : ∀ u v : E₁, u ∈ C₁ → u ≠ 0 → v ∈ C₁ → v ≠ 0 →
      hilbertOrderDistance C₂ (T u) (T v) ≤ Δ₁)
    {α : Type*} (S : Finset α) (len : α → ℝ)
    (hkraft : binaryPartitionSum S len ≤ 1)
    {x y : E₁} (hx : x ∈ interior (C₁ : Set E₁)) (hy : y ∈ interior (C₁ : Set E₁)) :
    expPartitionSum S len (Real.log 2) ≤ 1 ∧
      0 ≤ η_rate * β * Real.log 2 * birkhoffHilbertMetric C₂ (T x) (T y) ∧
      η_rate * β * Real.log 2 * birkhoffHilbertMetric C₂ (T x) (T y) ≤
        β * Real.log 2 * Real.tanh (Δ₁ / 4) * birkhoffHilbertMetric C₁ x y := by
  have hlog2_nn : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  have hcontr := (birkhoff_contraction_unified C₁ C₂ hC₁ hC₂ T hT_int hΔ₁ hdiam hx hy).1
  have hT_int_x : T x ∈ interior (C₂ : Set E₂) :=
    hT_int x (interior_subset hx) (interior_mem_ne_zero_of_salient C₁ hC₁ hx)
  have hT_int_y : T y ∈ interior (C₂ : Set E₂) :=
    hT_int y (interior_subset hy) (interior_mem_ne_zero_of_salient C₁ hC₁ hy)
  have hbd_T_nn : 0 ≤ birkhoffHilbertMetric C₂ (T x) (T y) :=
    birkhoffHilbertMetric_nonneg C₂ hC₂ hT_int_x hT_int_y
  refine ⟨(exp_partition_sum_eq_binary_partition_sum_at_log_two S len).trans_le hkraft,
    mul_nonneg (mul_nonneg (mul_nonneg hη hβ) hlog2_nn) hbd_T_nn, ?_⟩
  have hcoeff : 0 ≤ β * Real.log 2 * birkhoffHilbertMetric C₂ (T x) (T y) :=
    mul_nonneg (mul_nonneg hβ hlog2_nn) hbd_T_nn
  have hstep1 : η_rate * β * Real.log 2 * birkhoffHilbertMetric C₂ (T x) (T y) ≤
      1 * β * Real.log 2 * birkhoffHilbertMetric C₂ (T x) (T y) := by
    have hmul := mul_le_mul_of_nonneg_right hη1 hcoeff
    linarith
  have hstep2 : β * Real.log 2 * birkhoffHilbertMetric C₂ (T x) (T y) ≤
      β * Real.log 2 * (Real.tanh (Δ₁ / 4) * birkhoffHilbertMetric C₁ x y) :=
    mul_le_mul_of_nonneg_left hcontr (mul_nonneg hβ hlog2_nn)
  linarith

end SymmetricConeDikinAndRates

/-! ## Section 4: Constructive Model Witnesses & Non-Commutativity Certification -/

section ModelAndNoncommWitnesses

/-- Bundled finite-dimensional cone-contraction system for a positive linear map `T`
preserving a salient proper cone `C` with positive slice functional `φ`. -/
structure PositiveConeContractionSystem (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] where
  cone : ProperCone ℝ E
  salient : cone.toPointedCone.toConvexCone.Salient
  sliceFunctional : E →ₗ[ℝ] ℝ
  sliceFunctional_pos : ∀ x ∈ cone, x ≠ 0 → 0 < sliceFunctional x
  op : E →ₗ[ℝ] E
  op_maps_interior : ∀ w ∈ cone, w ≠ 0 → op w ∈ interior (cone : Set E)
  projDiam : ℝ
  projDiam_nonneg : 0 ≤ projDiam
  projDiam_bound : ∀ u v : E, u ∈ cone → u ≠ 0 → v ∈ cone → v ≠ 0 →
    birkhoffHilbertMetric cone (op u) (op v) ≤ projDiam

private lemma pos_mat_a_mul_vec_mem_interior {w : Fin 2 → ℝ}
    (hw : w ∈ orthantProperCone 2) (hne : w ≠ 0) :
    posMatA.mulVecLin w ∈ interior (orthantProperCone 2 : Set (Fin 2 → ℝ)) := by
  rw [mem_interior_orthantProperCone_iff_pos]
  have hw0 : 0 ≤ w 0 := hw 0
  have hw1 : 0 ≤ w 1 := hw 1
  have hnot : ¬ (w 0 = 0 ∧ w 1 = 0) := fun ⟨h0, h1⟩ => hne (by
    funext i; fin_cases i <;> assumption)
  have hsum : 0 < w 0 + w 1 := by
    rcases eq_or_lt_of_le hw0 with h0 | h0
    · rcases eq_or_lt_of_le hw1 with h1 | h1
      · exact absurd ⟨h0.symm, h1.symm⟩ hnot
      · linarith
    · linarith
  intro i
  fin_cases i <;> simp [posMatA, Matrix.mulVec, dotProduct, Fin.sum_univ_two] <;> linarith

/-- Constructive parameter-free witness for `PositiveConeContractionSystem (Fin 2 → ℝ)`
using `orthantProperCone 2`, the coordinate-sum functional, and `posMatA = !![2, 1; 1, 2]`. -/
def canonicalOrthant2ContractionSystem : PositiveConeContractionSystem (Fin 2 → ℝ) where
  cone := orthantProperCone 2
  salient := orthantProperCone_salient 2
  sliceFunctional :=
    { toFun := fun v => v 0 + v 1
      map_add' := fun u v => by simp; ring
      map_smul' := fun c u => by simp; ring }
  sliceFunctional_pos := fun x hx hne => by
    have hx0 : 0 ≤ x 0 := hx 0
    have hx1 : 0 ≤ x 1 := hx 1
    by_contra hle
    dsimp at hle
    have h0 : x 0 = 0 := by linarith
    have h1 : x 1 = 0 := by linarith
    apply hne
    funext i
    fin_cases i <;> assumption
  op := posMatA.mulVecLin
  op_maps_interior := fun _ hw hne => pos_mat_a_mul_vec_mem_interior hw hne
  projDiam := Real.log 2
  projDiam_nonneg := Real.log_nonneg (by norm_num)
  projDiam_bound := fun u v hu hu_ne hv hv_ne => by
    have hu_int : posMatA.mulVecLin u ∈ interior (orthantProperCone 2 : Set (Fin 2 → ℝ)) :=
      pos_mat_a_mul_vec_mem_interior hu hu_ne
    have hv_int : posMatA.mulVecLin v ∈ interior (orthantProperCone 2 : Set (Fin 2 → ℝ)) :=
      pos_mat_a_mul_vec_mem_interior hv hv_ne
    have hu_pos : ∀ i : Fin 2, 0 < (posMatA.mulVecLin u) i :=
      mem_interior_orthantProperCone_iff_pos.mp hu_int
    have hv_pos : ∀ i : Fin 2, 0 < (posMatA.mulVecLin v) i :=
      mem_interior_orthantProperCone_iff_pos.mp hv_int
    have hu0 : 0 ≤ u 0 := hu 0
    have hu1 : 0 ≤ u 1 := hu 1
    have hv0 : 0 ≤ v 0 := hv 0
    have hv1 : 0 ≤ v 1 := hv 1
    have ha01 : (posMatA.mulVecLin u) 0 ≤ 2 * (posMatA.mulVecLin u) 1 := by
      simp [posMatA, Matrix.mulVec, dotProduct, Fin.sum_univ_two]; linarith
    have ha10 : (posMatA.mulVecLin u) 1 ≤ 2 * (posMatA.mulVecLin u) 0 := by
      simp [posMatA, Matrix.mulVec, dotProduct, Fin.sum_univ_two]; linarith
    have hb01 : (posMatA.mulVecLin v) 0 ≤ 2 * (posMatA.mulVecLin v) 1 := by
      simp [posMatA, Matrix.mulVec, dotProduct, Fin.sum_univ_two]; linarith
    have hb10 : (posMatA.mulVecLin v) 1 ≤ 2 * (posMatA.mulVecLin v) 0 := by
      simp [posMatA, Matrix.mulVec, dotProduct, Fin.sum_univ_two]; linarith
    rw [birkhoffHilbertMetric_orthant_eq_log_sup_ratio (by norm_num) hu_pos hv_pos]
    let a := posMatA.mulVecLin u
    let b := posMatA.mulVecLin v
    have hrat1 : orthantUpperRatio (by norm_num) a b = max (a 0 / b 0) (a 1 / b 1) := by
      simp [orthantUpperRatio, Fin.univ_succ, Finset.sup'_insert]
    have hrat2 : orthantUpperRatio (by norm_num) b a = max (b 0 / a 0) (b 1 / a 1) := by
      simp [orthantUpperRatio, Fin.univ_succ, Finset.sup'_insert]
    have ha0 := hu_pos 0
    have ha1 := hu_pos 1
    have hb0 := hv_pos 0
    have hb1 := hv_pos 1
    have hprod4 : orthantUpperRatio (by norm_num) a b * orthantUpperRatio (by norm_num) b a ≤ 4 := by
      rw [hrat1, hrat2]
      have h1 : (a 0 / b 0) * (b 0 / a 0) ≤ 4 := by
        have : (a 0 / b 0) * (b 0 / a 0) = 1 := by
          rw [div_mul_div_comm, mul_comm (b 0) (a 0), div_self (mul_ne_zero ha0.ne' hb0.ne')]
        linarith
      have h2 : (a 0 / b 0) * (b 1 / a 1) ≤ 4 := by
        have hr1 : a 0 / a 1 ≤ 2 := (div_le_iff₀ ha1).mpr ha01
        have hr2 : b 1 / b 0 ≤ 2 := (div_le_iff₀ hb0).mpr hb10
        have hid : (a 0 / b 0) * (b 1 / a 1) = (a 0 / a 1) * (b 1 / b 0) := by ring
        rw [hid]
        nlinarith [div_pos ha0 ha1, div_pos hb1 hb0]
      have h3 : (a 1 / b 1) * (b 0 / a 0) ≤ 4 := by
        have hr1 : a 1 / a 0 ≤ 2 := (div_le_iff₀ ha0).mpr ha10
        have hr2 : b 0 / b 1 ≤ 2 := (div_le_iff₀ hb1).mpr hb01
        have hid : (a 1 / b 1) * (b 0 / a 0) = (a 1 / a 0) * (b 0 / b 1) := by ring
        rw [hid]
        nlinarith [div_pos ha1 ha0, div_pos hb0 hb1]
      have h4 : (a 1 / b 1) * (b 1 / a 1) ≤ 4 := by
        have : (a 1 / b 1) * (b 1 / a 1) = 1 := by
          rw [div_mul_div_comm, mul_comm (b 1) (a 1), div_self (mul_ne_zero ha1.ne' hb1.ne')]
        linarith
      rcases le_total (a 0 / b 0) (a 1 / b 1) with hL | hL <;>
        rcases le_total (b 0 / a 0) (b 1 / a 1) with hR | hR <;>
        simp only [max_eq_right, max_eq_left, hL, hR]
      · exact h4
      · exact h3
      · exact h2
      · exact h1
    have hprod_pos :
        0 < orthantUpperRatio (by norm_num) a b * orthantUpperRatio (by norm_num) b a := by
      rw [hrat1, hrat2]
      exact mul_pos (lt_max_of_lt_left (div_pos ha0 hb0)) (lt_max_of_lt_left (div_pos hb0 ha0))
    have hlog4 : Real.log (orthantUpperRatio (by norm_num) a b *
        orthantUpperRatio (by norm_num) b a) ≤ Real.log (2 ^ 2) := by
      rw [show (2 : ℝ) ^ 2 = 4 by norm_num]
      exact Real.log_le_log hprod_pos hprod4
    rw [Real.log_pow] at hlog4
    push_cast at hlog4
    linarith

instance : Inhabited (PositiveConeContractionSystem (Fin 2 → ℝ)) :=
  ⟨canonicalOrthant2ContractionSystem⟩

namespace PositiveConeContractionSystem

/-- Unique eigenray existence for any `PositiveConeContractionSystem` in finite dimension. -/
theorem exists_unique_eigenray
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [Nontrivial E]
    (S : PositiveConeContractionSystem E)
    {x₀ : E} (hx₀ : x₀ ∈ interior (S.cone : Set E)) :
    ∃! vstar : E,
      vstar ∈ coneSlice S.cone S.sliceFunctional ∧
      vstar ∈ interior (S.cone : Set E) ∧
      0 < S.sliceFunctional (S.op vstar) ∧
      S.op vstar = S.sliceFunctional (S.op vstar) • vstar ∧
      (∀ y₀ ∈ interior (S.cone : Set E),
        Tendsto (rayIterate S.op S.sliceFunctional y₀) atTop (𝓝 vstar) ∧
        Tendsto (fun k => birkhoffHilbertMetric S.cone
          (rayIterate S.op S.sliceFunctional y₀ k) vstar) atTop (𝓝 0)) ∧
      (∀ w ∈ S.cone, w ≠ 0 → ∀ μ : ℝ, S.op w = μ • w →
        rayNormalize S.sliceFunctional w = vstar) :=
  birkhoff_denjoy_wolff_linear_contraction S.cone S.salient S.sliceFunctional
    S.sliceFunctional_pos S.op S.op_maps_interior S.projDiam_nonneg S.projDiam_bound hx₀

end PositiveConeContractionSystem

/-- Mandatory Trap T16 non-commutativity witness for `Matrix (Fin 2) (Fin 2) ℝ`. -/
theorem mat2_real_noncomm_witness :
    ∃ A B : Matrix (Fin 2) (Fin 2) ℝ, A * B ≠ B * A :=
  ⟨posMatA, posMatB, posMatA_mul_posMatB_ne⟩

end ModelAndNoncommWitnesses

end InfoGeometry.PureMath.SelfConcordantConeContraction

end noncomputable section
