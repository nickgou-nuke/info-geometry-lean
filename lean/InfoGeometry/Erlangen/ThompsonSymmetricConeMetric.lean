/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import InfoGeometry.Erlangen.BirkhoffHilbertConeMetric
import InfoGeometry.Projective.GeneralHilbertConeMetric
import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Thompson Metric, Subhomogeneous Nonexpansiveness, and Koufany's Symmetric-Cone Theorem

This module builds on `InfoGeometry.Projective.GeneralHilbertConeMetric` (`coneLE`, `upperGauge`,
`hilbertOrderDistance`) and `InfoGeometry.Erlangen.BirkhoffHilbertConeMetric` (`lowerGauge`,
`birkhoffHilbertMetric`, `birkhoff_contraction_theorem`) to formalize:

1. **Thompson's Metric `d_T` on a General `ProperCone ℝ E`**:
   `thompsonMetric C x y := max (Real.log (upperGauge C x y)) (Real.log (upperGauge C y x))`,
   proving nonnegativity, symmetry, triangle inequality, `thompsonMetric C x y = 0 ↔ x = y` on the
   interior of salient cones, a `MetricSpace (ConeInteriorPoint C)` instance, and exact comparison
   inequalities with `hilbertOrderDistance` (`d_H^(1) ≤ 2 * d_T`) and `birkhoffHilbertMetric`
   (`d_H^(1/2) ≤ d_T`).
2. **Subhomogeneous Nonexpansiveness & Degree-`r` Positive Homogeneous Scaling**:
   Proves `upperGauge C₂ (f x) (f y) ≤ (upperGauge C₁ x y) ^ r` and
   `(lowerGauge C₁ x y) ^ r ≤ lowerGauge C₂ (f x) (f y)` for order-preserving degree-`r`
   homogeneous maps (`r > 0`), proves `thompsonMetric C₂ (f x) (f y) ≤ thompsonMetric C₁ x y`
   for order-preserving subhomogeneous maps (`∀ λ ∈ Set.Ioc 0 1, coneLE C₂ (λ • f x) (f (λ • x))`),
   and unifies the Birkhoff contraction constant `Real.tanh (Δ₁ / 4) = Real.tanh ((Δ₁ / 2) / 2)`.
3. **Koufany's Symmetric-Cone Theorem on `SymmMatrix n`**:
   Defines the symmetric-matrix normed subspace `SymmMatrix n := symmMatrixSubmodule n`
   (carrier `{A : Matrix (Fin n) (Fin n) ℝ | A.IsSymm}` under `Matrix.Norms.L2Operator`) and
   its positive-semidefinite proper cone `symmPSDCone n`, characterizes `interior (symmPSDCone n)`
   as `A.PosDef`, characterizes `coneLE` via the quadratic form `0 ≤ v ⬝ᵥ (B - A) *ᵥ v`,
   constructs `B⁻¹/² = CFC.sqrt B⁻¹`, and proves that `upperGauge` and `lowerGauge` equal both the
   maximum/minimum spectral eigenvalues and the supremum/infimum Rayleigh quotients of
   `B⁻¹/² * A * B⁻¹/²`.

No `sorry`, `admit`, `native_decide`, or custom axioms are used.
-/

noncomputable section

namespace InfoGeometry.Erlangen.ThompsonSymmetricConeMetric

open Filter Set Metric Matrix
open InfoGeometry.Projective.GeneralHilbertConeMetric
open InfoGeometry.Erlangen.BirkhoffHilbertConeMetric

/-! ## Section 1: Thompson Metric on a General `ProperCone ℝ E` -/

section GeneralThompson

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Thompson's metric on a proper cone:
`d_T(x, y) = max (log M(x/y)) (log M(y/x))`. -/
def thompsonMetric (C : ProperCone ℝ E) (x y : E) : ℝ :=
  max (Real.log (upperGauge C x y)) (Real.log (upperGauge C y x))

theorem thompsonMetric_symm (C : ProperCone ℝ E) (x y : E) :
    thompsonMetric C x y = thompsonMetric C y x :=
  max_comm _ _

theorem thompsonMetric_nonneg (C : ProperCone ℝ E)
    (hC : C.toPointedCone.toConvexCone.Salient) [Nontrivial E]
    {x y : E} (hx : x ∈ interior (C : Set E)) (hy : y ∈ interior (C : Set E)) :
    0 ≤ thompsonMetric C x y := by
  have hxy : 0 < upperGauge C x y := upperGauge_pos_of_mem_interior C hC hx hy
  have hyx : 0 < upperGauge C y x := upperGauge_pos_of_mem_interior C hC hy hx
  have hself : upperGauge C x x = 1 := upperGauge_self_eq_one_of_mem_interior C hC hx
  have hsub : 1 ≤ upperGauge C x y * upperGauge C y x := by
    rw [← hself]
    exact upperGauge_submultiplicative C x y x hy hx
  have hlog : 0 ≤ Real.log (upperGauge C x y * upperGauge C y x) := Real.log_nonneg hsub
  rw [Real.log_mul hxy.ne' hyx.ne'] at hlog
  unfold thompsonMetric
  by_contra hlt
  rw [not_le] at hlt
  have h1 : Real.log (upperGauge C x y) < 0 := lt_of_le_of_lt (le_max_left _ _) hlt
  have h2 : Real.log (upperGauge C y x) < 0 := lt_of_le_of_lt (le_max_right _ _) hlt
  linarith

theorem thompsonMetric_self (C : ProperCone ℝ E)
    (hC : C.toPointedCone.toConvexCone.Salient) [Nontrivial E]
    {x : E} (hx : x ∈ interior (C : Set E)) :
    thompsonMetric C x x = 0 := by
  simp [thompsonMetric, upperGauge_self_eq_one_of_mem_interior C hC hx]

theorem thompsonMetric_common_scale (C : ProperCone ℝ E)
    (c : ℝ) (hc : 0 < c) (x y : E) :
    thompsonMetric C (c • x) (c • y) = thompsonMetric C x y := by
  simp [thompsonMetric, upperGauge_common_scale C c hc]

theorem thompsonMetric_smul_self (C : ProperCone ℝ E)
    (hC : C.toPointedCone.toConvexCone.Salient) [Nontrivial E]
    {c : ℝ} (hc : 0 < c) {x : E} (hx : x ∈ interior (C : Set E)) :
    thompsonMetric C (c • x) x = |Real.log c| := by
  have hxx : upperGauge C x x = 1 := upperGauge_self_eq_one_of_mem_interior C hC hx
  have h1 : upperGauge C (c • x) x = c := by
    rw [upperGauge_scale_left C c hc x x, hxx, mul_one]
  have h2 : upperGauge C x (c • x) = c⁻¹ := by
    rw [upperGauge_scale_right C c hc x x, hxx, mul_one]
  simp [thompsonMetric, h1, h2, Real.log_inv, abs_eq_max_neg]

theorem thompsonMetric_triangle (C : ProperCone ℝ E)
    (hC : C.toPointedCone.toConvexCone.Salient) [Nontrivial E]
    {x y z : E} (hx : x ∈ interior (C : Set E))
    (hy : y ∈ interior (C : Set E)) (hz : z ∈ interior (C : Set E)) :
    thompsonMetric C x z ≤ thompsonMetric C x y + thompsonMetric C y z := by
  have hxy : 0 < upperGauge C x y := upperGauge_pos_of_mem_interior C hC hx hy
  have hyx : 0 < upperGauge C y x := upperGauge_pos_of_mem_interior C hC hy hx
  have hyz : 0 < upperGauge C y z := upperGauge_pos_of_mem_interior C hC hy hz
  have hzy : 0 < upperGauge C z y := upperGauge_pos_of_mem_interior C hC hz hy
  have hxz : 0 < upperGauge C x z := upperGauge_pos_of_mem_interior C hC hx hz
  have hzx : 0 < upperGauge C z x := upperGauge_pos_of_mem_interior C hC hz hx
  have hfwd_gauge : upperGauge C x z ≤ upperGauge C x y * upperGauge C y z :=
    upperGauge_submultiplicative C x y z hy hz
  have hbwd_gauge : upperGauge C z x ≤ upperGauge C z y * upperGauge C y x :=
    upperGauge_submultiplicative C z y x hy hx
  have hfwd_log : Real.log (upperGauge C x z) ≤ thompsonMetric C x y + thompsonMetric C y z := by
    have hlog := Real.log_le_log hxz hfwd_gauge
    rw [Real.log_mul hxy.ne' hyz.ne'] at hlog
    have h1 : Real.log (upperGauge C x y) ≤ thompsonMetric C x y := le_max_left _ _
    have h2 : Real.log (upperGauge C y z) ≤ thompsonMetric C y z := le_max_left _ _
    linarith
  have hbwd_log : Real.log (upperGauge C z x) ≤ thompsonMetric C x y + thompsonMetric C y z := by
    have hlog := Real.log_le_log hzx hbwd_gauge
    rw [Real.log_mul hzy.ne' hyx.ne'] at hlog
    have h1 : Real.log (upperGauge C y x) ≤ thompsonMetric C x y := le_max_right _ _
    have h2 : Real.log (upperGauge C z y) ≤ thompsonMetric C y z := le_max_right _ _
    linarith
  exact max_le hfwd_log hbwd_log

theorem thompsonMetric_eq_zero_iff (C : ProperCone ℝ E)
    (hC : C.toPointedCone.toConvexCone.Salient) [Nontrivial E]
    {x y : E} (hx : x ∈ interior (C : Set E)) (hy : y ∈ interior (C : Set E)) :
    thompsonMetric C x y = 0 ↔ x = y := by
  constructor
  · intro hzero
    have hxy_pos : 0 < upperGauge C x y := upperGauge_pos_of_mem_interior C hC hx hy
    have hyx_pos : 0 < upperGauge C y x := upperGauge_pos_of_mem_interior C hC hy hx
    have hlog_xy : Real.log (upperGauge C x y) ≤ 0 := by
      unfold thompsonMetric at hzero
      exact (le_max_left _ _).trans_eq hzero
    have hlog_yx : Real.log (upperGauge C y x) ≤ 0 := by
      unfold thompsonMetric at hzero
      exact (le_max_right _ _).trans_eq hzero
    have hxy_le_one : upperGauge C x y ≤ 1 := by
      have h := (Real.log_le_iff_le_exp hxy_pos).mp hlog_xy
      simpa using h
    have hyx_le_one : upperGauge C y x ≤ 1 := by
      have h := (Real.log_le_iff_le_exp hyx_pos).mp hlog_yx
      simpa using h
    have hle1 : coneLE C x (upperGauge C x y • y) := coneLE_upperGauge_of_mem_interior C hy
    have hle2 : coneLE C y (upperGauge C y x • x) := coneLE_upperGauge_of_mem_interior C hx
    have h1y : coneLE C (upperGauge C x y • y) y := by
      change y - upperGauge C x y • y ∈ C
      have hrew : y - upperGauge C x y • y = (1 - upperGauge C x y) • y := by module
      rw [hrew]
      exact C.smul_mem (interior_subset hy) (sub_nonneg.mpr hxy_le_one)
    have h1x : coneLE C (upperGauge C y x • x) x := by
      change x - upperGauge C y x • x ∈ C
      have hrew : x - upperGauge C y x • x = (1 - upperGauge C y x) • x := by module
      rw [hrew]
      exact C.smul_mem (interior_subset hx) (sub_nonneg.mpr hyx_le_one)
    exact coneLE_antisymm C hC (coneLE_trans C hle1 h1y) (coneLE_trans C hle2 h1x)
  · rintro rfl
    exact thompsonMetric_self C hC hx

/-- The interior of a salient proper cone equipped with Thompson's metric as a genuine
`MetricSpace` (separating points, not merely projective rays). -/
@[instance_reducible]
noncomputable def coneInteriorThompsonMetricSpace (C : ProperCone ℝ E)
    (hC : C.toPointedCone.toConvexCone.Salient) [Nontrivial E] :
    MetricSpace (ConeInteriorPoint C) where
  dist x y := thompsonMetric C x.1 y.1
  dist_self x := thompsonMetric_self C hC x.2
  dist_comm x y := thompsonMetric_symm C x.1 y.1
  dist_triangle x y z := thompsonMetric_triangle C hC x.2 y.2 z.2
  eq_of_dist_eq_zero {x y} h := by
    apply Subtype.ext
    exact (thompsonMetric_eq_zero_iff C hC x.2 y.2).mp h

theorem hilbertOrderDistance_le_two_mul_thompsonMetric (C : ProperCone ℝ E)
    {x y : E} (hxy : 0 < upperGauge C x y) (hyx : 0 < upperGauge C y x) :
    hilbertOrderDistance C x y ≤ 2 * thompsonMetric C x y := by
  unfold hilbertOrderDistance thompsonMetric
  rw [Real.log_mul hxy.ne' hyx.ne']
  have h1 : Real.log (upperGauge C x y) ≤ max (Real.log (upperGauge C x y)) (Real.log (upperGauge C y x)) :=
    le_max_left _ _
  have h2 : Real.log (upperGauge C y x) ≤ max (Real.log (upperGauge C x y)) (Real.log (upperGauge C y x)) :=
    le_max_right _ _
  linarith

theorem birkhoffHilbertMetric_le_thompsonMetric (C : ProperCone ℝ E)
    {x y : E} (hxy : 0 < upperGauge C x y) (hyx : 0 < upperGauge C y x) :
    birkhoffHilbertMetric C x y ≤ thompsonMetric C x y := by
  rw [birkhoffHilbertMetric_eq_half_hilbertOrderDistance]
  have hle := hilbertOrderDistance_le_two_mul_thompsonMetric C hxy hyx
  linarith

theorem coneMetrics_comparison_of_mem_interior (C : ProperCone ℝ E)
    (hC : C.toPointedCone.toConvexCone.Salient) [Nontrivial E]
    {x y : E} (hx : x ∈ interior (C : Set E)) (hy : y ∈ interior (C : Set E)) :
    birkhoffHilbertMetric C x y = (1 / 2 : ℝ) * hilbertOrderDistance C x y ∧
    hilbertOrderDistance C x y ≤ 2 * thompsonMetric C x y ∧
    birkhoffHilbertMetric C x y ≤ thompsonMetric C x y := by
  have hxy := upperGauge_pos_of_mem_interior C hC hx hy
  have hyx := upperGauge_pos_of_mem_interior C hC hy hx
  exact ⟨birkhoffHilbertMetric_eq_half_hilbertOrderDistance C x y,
    hilbertOrderDistance_le_two_mul_thompsonMetric C hxy hyx,
    birkhoffHilbertMetric_le_thompsonMetric C hxy hyx⟩

end GeneralThompson

/-! ## Section 2: Degree-`r` Homogeneous Scaling, Subhomogeneous `d_T`-Nonexpansiveness,
and Unified Contraction Constant -/

section ConeMaps

variable {E₁ E₂ : Type*}
  [NormedAddCommGroup E₁] [NormedSpace ℝ E₁]
  [NormedAddCommGroup E₂] [NormedSpace ℝ E₂]

/-- Closedness and salience force `upperGauge C u v > 0` whenever `u ∈ C`, `u ≠ 0`, and the
feasible set `{r ≥ 0 | u ≤_C r • v}` is nonempty (without requiring `u, v ∈ interior C`). -/
theorem upperGauge_pos_of_mem_ne_zero (C : ProperCone ℝ E₁)
    (hC : C.toPointedCone.toConvexCone.Salient)
    {u v : E₁} (hu : u ∈ C) (hu_ne : u ≠ 0)
    (hne : {r : ℝ | 0 ≤ r ∧ coneLE C u (r • v)}.Nonempty) :
    0 < upperGauge C u v := by
  have hneg_not : -u ∉ C := hC u hu hu_ne
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp
    ((C.isClosed.isOpen_compl).mem_nhds hneg_not)
  let δ : ℝ := ε / (2 * (‖v‖ + 1))
  have hden : 0 < 2 * (‖v‖ + 1) := by positivity
  have hδ : 0 < δ := by dsimp [δ]; positivity
  have h_lower : ∀ r ∈ {r : ℝ | 0 ≤ r ∧ coneLE C u (r • v)}, δ ≤ r := by
    intro r hr
    by_contra hnot
    have hrlt : r < δ := lt_of_not_ge hnot
    have hrnorm : ‖r • v‖ < ε := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hr.1]
      dsimp [δ] at hrlt ⊢
      have hv_nonneg : 0 ≤ ‖v‖ := norm_nonneg v
      have hratio : ‖v‖ / (2 * (‖v‖ + 1)) ≤ (1 / 2 : ℝ) := by
        have hsum : 0 < ‖v‖ + 1 := by positivity
        field_simp
        nlinarith
      calc
        r * ‖v‖ ≤ (ε / (2 * (‖v‖ + 1))) * ‖v‖ :=
          mul_le_mul_of_nonneg_right hrlt.le hv_nonneg
        _ = ε * (‖v‖ / (2 * (‖v‖ + 1))) := by ring
        _ ≤ ε / 2 := by nlinarith [mul_le_mul_of_nonneg_left hratio hε.le]
        _ < ε := by linarith
    have hnear : ‖(r • v - u) - -u‖ < ε := by
      simpa [sub_sub] using hrnorm
    have hball_mem : r • v - u ∈ Metric.ball (-u) ε := by
      rw [Metric.mem_ball, dist_eq_norm]
      exact hnear
    exact hball hball_mem hr.2
  change 0 < sInf {r : ℝ | 0 ≤ r ∧ coneLE C u (r • v)}
  exact lt_of_lt_of_le hδ (le_csInf hne h_lower)

/-- Degree-`r` positive homogeneous order-preserving maps satisfy `M(f x / f y) ≤ M(x / y)^r`. -/
theorem upperGauge_homog_le (C₁ : ProperCone ℝ E₁) (C₂ : ProperCone ℝ E₂)
    (hC₁ : C₁.toPointedCone.toConvexCone.Salient)
    (f : E₁ → E₂)
    (hf_mono : ∀ x y, x ∈ C₁ → y ∈ C₁ → coneLE C₁ x y → coneLE C₂ (f x) (f y))
    {r : ℝ} (hr : 0 < r)
    (hf_hom : ∀ c : ℝ, 0 < c → ∀ x ∈ C₁, f (c • x) = c ^ r • f x)
    {x y : E₁} (hx : x ∈ C₁) (hy : y ∈ interior (C₁ : Set E₁)) :
    upperGauge C₂ (f x) (f y) ≤ (upperGauge C₁ x y) ^ r := by
  have hf0 : f 0 = 0 := by
    have h2 : f ((2 : ℝ) • 0) = (2 : ℝ) ^ r • f 0 := hf_hom 2 (by norm_num) 0 C₁.zero_mem
    rw [smul_zero] at h2
    have hne : (2 : ℝ) ^ r - 1 ≠ 0 := by
      have hgt : (1 : ℝ) < (2 : ℝ) ^ r := Real.one_lt_rpow (by norm_num) hr
      linarith
    have hsub : ((2 : ℝ) ^ r - 1) • f 0 = 0 := by
      rw [sub_smul, one_smul, ← h2, sub_self]
    exact (smul_eq_zero.mp hsub).resolve_left hne
  have hfeasible_rpow : ∀ β : ℝ, 0 ≤ β → coneLE C₁ x (β • y) →
      upperGauge C₂ (f x) (f y) ≤ β ^ r := by
    intro β hβ hle
    apply upperGauge_le_of_feasible C₂ (f x) (f y)
    refine ⟨Real.rpow_nonneg hβ r, ?_⟩
    rcases eq_or_lt_of_le hβ with rfl | hβ_pos
    · have hnegx : -x ∈ C₁ := by simpa [coneLE] using hle
      have hx0 : x = 0 := by
        by_contra hx_ne
        exact hC₁ x hx hx_ne hnegx
      subst hx0
      rw [hf0, Real.zero_rpow hr.ne', zero_smul]
      exact coneLE_refl C₂ 0
    · have hβy : β • y ∈ C₁ := C₁.smul_mem (interior_subset hy) hβ
      have hmono := hf_mono x (β • y) hx hβy hle
      rwa [hf_hom β hβ_pos y (interior_subset hy)] at hmono
  have hne : {β : ℝ | 0 ≤ β ∧ coneLE C₁ x (β • y)}.Nonempty :=
    exists_cone_upper_bound_of_mem_interior C₁ hy
  have ha : 0 ≤ upperGauge C₁ x y := upperGauge_nonneg_of_mem_interior C₁ hy
  have hcont : ContinuousAt (fun t : ℝ => t ^ r) (upperGauge C₁ x y) :=
    (Real.continuous_rpow_const hr.le).continuousAt
  refine le_of_forall_pos_le_add fun ε hε => ?_
  obtain ⟨δ, hδ, hball⟩ := Metric.continuousAt_iff.mp hcont ε hε
  obtain ⟨β, hβ_mem, hβ_lt⟩ := exists_lt_of_csInf_lt hne (lt_add_of_pos_right (upperGauge C₁ x y) hδ)
  have hβ_ge : upperGauge C₁ x y ≤ β := csInf_le ⟨0, fun s hs => hs.1⟩ hβ_mem
  have hdist : dist β (upperGauge C₁ x y) < δ := by
    rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hβ_ge)]
    linarith
  have hval := hball hdist
  rw [Real.dist_eq, abs_lt] at hval
  have hle_β := hfeasible_rpow β hβ_mem.1 hβ_mem.2
  linarith

/-- Lower gauge scaling for degree-`r` positive homogeneous order-preserving maps:
`m(x / y)^r ≤ m(f x / f y)`. -/
theorem lowerGauge_homog_le (C₁ : ProperCone ℝ E₁) (C₂ : ProperCone ℝ E₂)
    (hC₁ : C₁.toPointedCone.toConvexCone.Salient)
    (hC₂ : C₂.toPointedCone.toConvexCone.Salient)
    [Nontrivial E₁]
    (f : E₁ → E₂)
    (hf_mem : ∀ x ∈ C₁, f x ∈ C₂)
    (hf_mono : ∀ x y, x ∈ C₁ → y ∈ C₁ → coneLE C₁ x y → coneLE C₂ (f x) (f y))
    {r : ℝ} (hr : 0 < r)
    (hf_hom : ∀ c : ℝ, 0 < c → ∀ x ∈ C₁, f (c • x) = c ^ r • f x)
    {x y : E₁} (hx : x ∈ interior (C₁ : Set E₁)) (hy : y ∈ interior (C₁ : Set E₁))
    (hfy_ne : f y ≠ 0) :
    (lowerGauge C₁ x y) ^ r ≤ lowerGauge C₂ (f x) (f y) := by
  have hub : upperGauge C₂ (f y) (f x) ≤ (upperGauge C₁ y x) ^ r :=
    upperGauge_homog_le C₁ C₂ hC₁ f hf_mono hr hf_hom (interior_subset hy) hx
  have hMyx_pos : 0 < upperGauge C₁ y x := upperGauge_pos_of_mem_interior C₁ hC₁ hy hx
  have hne_f : {s : ℝ | 0 ≤ s ∧ coneLE C₂ (f y) (s • f x)}.Nonempty := by
    obtain ⟨s, hs0, hsle⟩ := exists_cone_upper_bound_of_mem_interior C₁ (z := x) (y := y) hx
    rcases eq_or_lt_of_le hs0 with rfl | hs_pos
    · have hne0 : y ≠ 0 := interior_mem_ne_zero_of_salient C₁ hC₁ hy
      exfalso
      exact hC₁ y (interior_subset hy) hne0 (by simpa [coneLE] using hsle)
    · refine ⟨s ^ r, Real.rpow_nonneg hs0 r, ?_⟩
      have hmono := hf_mono y (s • x) (interior_subset hy) (C₁.smul_mem (interior_subset hx) hs0) hsle
      rwa [hf_hom s hs_pos x (interior_subset hx)] at hmono
  have hMf_pos : 0 < upperGauge C₂ (f y) (f x) :=
    upperGauge_pos_of_mem_ne_zero C₂ hC₂ (hf_mem y (interior_subset hy)) hfy_ne hne_f
  unfold lowerGauge
  rw [Real.inv_rpow hMyx_pos.le]
  exact inv_anti₀ hMf_pos hub

/-- Order-preserving subhomogeneous maps are nonexpansive with respect to Thompson's metric:
if `λ • f x ≤_{C₂} f (λ • x)` for all `λ ∈ Set.Ioc 0 1` and `x ∈ C₁`, then
`thompsonMetric C₂ (f x) (f y) ≤ thompsonMetric C₁ x y`. -/
theorem thompsonMetric_subhomogeneous_nonexpansive (C₁ : ProperCone ℝ E₁) (C₂ : ProperCone ℝ E₂)
    (hC₁ : C₁.toPointedCone.toConvexCone.Salient)
    (hC₂ : C₂.toPointedCone.toConvexCone.Salient)
    [Nontrivial E₁]
    (f : E₁ → E₂)
    (hf_mem : ∀ x ∈ C₁, f x ∈ C₂)
    (hf_mono : ∀ x y, x ∈ C₁ → y ∈ C₁ → coneLE C₁ x y → coneLE C₂ (f x) (f y))
    (hf_subhom : ∀ c ∈ Set.Ioc (0 : ℝ) 1, ∀ x ∈ C₁, coneLE C₂ (c • f x) (f (c • x)))
    {x y : E₁} (hx : x ∈ interior (C₁ : Set E₁)) (hy : y ∈ interior (C₁ : Set E₁))
    (hfx_ne : f x ≠ 0) (hfy_ne : f y ≠ 0) :
    thompsonMetric C₂ (f x) (f y) ≤ thompsonMetric C₁ x y := by
  let d : ℝ := thompsonMetric C₁ x y
  have hd_nn : 0 ≤ d := thompsonMetric_nonneg C₁ hC₁ hx hy
  let c : ℝ := Real.exp (-d)
  have hc_pos : 0 < c := Real.exp_pos (-d)
  have hc_le_one : c ≤ 1 := Real.exp_le_one_iff.mpr (neg_nonpos.mpr hd_nn)
  have hc_mem : c ∈ Set.Ioc (0 : ℝ) 1 := ⟨hc_pos, hc_le_one⟩
  have hcinv : c⁻¹ = Real.exp d := by simp [c, Real.exp_neg]
  have hbound_dir : ∀ u v : E₁, u ∈ interior (C₁ : Set E₁) → v ∈ interior (C₁ : Set E₁) →
      f u ≠ 0 → Real.log (upperGauge C₁ u v) ≤ d →
      Real.log (upperGauge C₂ (f u) (f v)) ≤ d := by
    intro u v hu hv hfu_ne hlog_le
    have huv_pos : 0 < upperGauge C₁ u v := upperGauge_pos_of_mem_interior C₁ hC₁ hu hv
    have huv_le_exp : upperGauge C₁ u v ≤ c⁻¹ := by
      rw [hcinv]
      exact (Real.log_le_iff_le_exp huv_pos).mp hlog_le
    have hcone1 : coneLE C₁ u (upperGauge C₁ u v • v) :=
      coneLE_upperGauge_of_mem_interior C₁ hv
    have hcone2 : coneLE C₁ (upperGauge C₁ u v • v) (c⁻¹ • v) := by
      change c⁻¹ • v - upperGauge C₁ u v • v ∈ C₁
      have hrew : c⁻¹ • v - upperGauge C₁ u v • v = (c⁻¹ - upperGauge C₁ u v) • v := by module
      rw [hrew]
      exact C₁.smul_mem (interior_subset hv) (sub_nonneg.mpr huv_le_exp)
    have hcone_uv : coneLE C₁ u (c⁻¹ • v) := coneLE_trans C₁ hcone1 hcone2
    have hcone_cu : coneLE C₁ (c • u) v := by
      change v - c • u ∈ C₁
      have hscaled := C₁.smul_mem hcone_uv hc_pos.le
      have hrew : c • (c⁻¹ • v - u) = v - c • u := by
        rw [smul_sub, smul_smul, mul_inv_cancel₀ hc_pos.ne', one_smul]
      rwa [hrew] at hscaled
    have hf_mono_cu : coneLE C₂ (f (c • u)) (f v) :=
      hf_mono (c • u) v (C₁.smul_mem (interior_subset hu) hc_pos.le) (interior_subset hv) hcone_cu
    have hf_sub_cu : coneLE C₂ (c • f u) (f (c • u)) :=
      hf_subhom c hc_mem u (interior_subset hu)
    have hcone_cf : coneLE C₂ (c • f u) (f v) := coneLE_trans C₂ hf_sub_cu hf_mono_cu
    have hcone_fc : coneLE C₂ (f u) (c⁻¹ • f v) := by
      change c⁻¹ • f v - f u ∈ C₂
      have hscaled := C₂.smul_mem hcone_cf (inv_pos.mpr hc_pos).le
      have hrew : c⁻¹ • (f v - c • f u) = c⁻¹ • f v - f u := by
        rw [smul_sub, smul_smul, inv_mul_cancel₀ hc_pos.ne', one_smul]
      rwa [hrew] at hscaled
    have hub : upperGauge C₂ (f u) (f v) ≤ c⁻¹ :=
      upperGauge_le_of_feasible C₂ (f u) (f v) ⟨(inv_pos.mpr hc_pos).le, hcone_fc⟩
    have hne_f : {r : ℝ | 0 ≤ r ∧ coneLE C₂ (f u) (r • f v)}.Nonempty :=
      ⟨c⁻¹, (inv_pos.mpr hc_pos).le, hcone_fc⟩
    have hpos_f : 0 < upperGauge C₂ (f u) (f v) :=
      upperGauge_pos_of_mem_ne_zero C₂ hC₂ (hf_mem u (interior_subset hu)) hfu_ne hne_f
    rw [hcinv] at hub
    exact (Real.log_le_iff_le_exp hpos_f).mpr hub
  have h1 : Real.log (upperGauge C₂ (f x) (f y)) ≤ d :=
    hbound_dir x y hx hy hfx_ne (le_max_left _ _)
  have h2 : Real.log (upperGauge C₂ (f y) (f x)) ≤ d :=
    hbound_dir y x hy hx hfy_ne (le_max_right _ _)
  exact max_le h1 h2

/-- Degree-`1` homogeneous order-preserving maps are `d_T`-nonexpansive as a direct corollary. -/
theorem thompsonMetric_homog_one_nonexpansive (C₁ : ProperCone ℝ E₁) (C₂ : ProperCone ℝ E₂)
    (hC₁ : C₁.toPointedCone.toConvexCone.Salient)
    (hC₂ : C₂.toPointedCone.toConvexCone.Salient)
    [Nontrivial E₁]
    (f : E₁ → E₂)
    (hf_mem : ∀ x ∈ C₁, f x ∈ C₂)
    (hf_mono : ∀ x y, x ∈ C₁ → y ∈ C₁ → coneLE C₁ x y → coneLE C₂ (f x) (f y))
    (hf_hom1 : ∀ c : ℝ, 0 < c → ∀ x ∈ C₁, f (c • x) = c • f x)
    {x y : E₁} (hx : x ∈ interior (C₁ : Set E₁)) (hy : y ∈ interior (C₁ : Set E₁))
    (hfx_ne : f x ≠ 0) (hfy_ne : f y ≠ 0) :
    thompsonMetric C₂ (f x) (f y) ≤ thompsonMetric C₁ x y := by
  refine thompsonMetric_subhomogeneous_nonexpansive C₁ C₂ hC₁ hC₂ f hf_mem hf_mono ?_ hx hy
    hfx_ne hfy_ne
  intro c hc u hu
  rw [hf_hom1 c hc.1 u hu]
  exact coneLE_refl C₂ (c • f u)

/-- Unified contraction constant identity between the unscaled Hilbert diameter `Δ_H^(1)`
(`tanh (Δ_H^(1) / 4)`) and the `1/2`-scaled Birkhoff–Hilbert diameter `Δ_H^(1/2) = (1/2) * Δ_H^(1)`
(`tanh (Δ_H^(1/2) / 2)`). -/
theorem tanh_quarter_eq_tanh_half_of_half (Δ : ℝ) :
    Real.tanh (Δ / 4) = Real.tanh (((1 / 2 : ℝ) * Δ) / 2) := by
  congr 1
  ring

/-- Unified Birkhoff contraction theorem in terms of both the unscaled `hilbertOrderDistance`
(diameter `Δ₁`, contraction factor `tanh (Δ₁ / 4)`) and `birkhoffHilbertMetric`
(diameter `Δ₁ / 2`, contraction factor `tanh ((Δ₁ / 2) / 2) = tanh (Δ₁ / 4)`). -/
theorem birkhoff_contraction_unified
    (C₁ : ProperCone ℝ E₁) (C₂ : ProperCone ℝ E₂)
    (hC₁ : C₁.toPointedCone.toConvexCone.Salient)
    (hC₂ : C₂.toPointedCone.toConvexCone.Salient)
    [Nontrivial E₁] [Nontrivial E₂]
    (T : E₁ →ₗ[ℝ] E₂)
    (hT_int : ∀ w : E₁, w ∈ C₁ → w ≠ 0 → T w ∈ interior (C₂ : Set E₂))
    {Δ₁ : ℝ} (hΔ₁ : 0 ≤ Δ₁)
    (hdiam : ∀ u v : E₁, u ∈ C₁ → u ≠ 0 → v ∈ C₁ → v ≠ 0 →
      hilbertOrderDistance C₂ (T u) (T v) ≤ Δ₁)
    {x y : E₁} (hx : x ∈ interior (C₁ : Set E₁)) (hy : y ∈ interior (C₁ : Set E₁)) :
    birkhoffHilbertMetric C₂ (T x) (T y) ≤
      Real.tanh (Δ₁ / 4) * birkhoffHilbertMetric C₁ x y ∧
    hilbertOrderDistance C₂ (T x) (T y) ≤
      Real.tanh (Δ₁ / 4) * hilbertOrderDistance C₁ x y := by
  have hdiam_half : ∀ u v : E₁, u ∈ C₁ → u ≠ 0 → v ∈ C₁ → v ≠ 0 →
      birkhoffHilbertMetric C₂ (T u) (T v) ≤ (1 / 2 : ℝ) * Δ₁ := by
    intro u v hu hu_ne hv hv_ne
    rw [birkhoffHilbertMetric_eq_half_hilbertOrderDistance]
    exact mul_le_mul_of_nonneg_left (hdiam u v hu hu_ne hv hv_ne) (by norm_num)
  have hcontr := birkhoff_contraction_theorem C₁ C₂ hC₁ hC₂ T hT_int (mul_nonneg (by norm_num) hΔ₁)
    hdiam_half hx hy
  rw [← tanh_quarter_eq_tanh_half_of_half Δ₁] at hcontr
  refine ⟨hcontr, ?_⟩
  rw [birkhoffHilbertMetric_eq_half_hilbertOrderDistance,
    birkhoffHilbertMetric_eq_half_hilbertOrderDistance] at hcontr
  linarith

end ConeMaps

/-! ## Section 3: Koufany's Symmetric-Cone Theorem on `SymmMatrix n` -/

section SymmetricCone

open scoped Matrix.Norms.L2Operator MatrixOrder

/-- The closed linear subspace of real symmetric `n × n` matrices, endowed with the
`L2Operator` norm inherited from `Matrix (Fin n) (Fin n) ℝ`. -/
def symmMatrixSubmodule (n : ℕ) : Submodule ℝ (Matrix (Fin n) (Fin n) ℝ) where
  carrier := {A : Matrix (Fin n) (Fin n) ℝ | A.IsSymm}
  add_mem' ha hb := ha.add hb
  zero_mem' := Matrix.isSymm_zero
  smul_mem' _ _ hA := hA.smul _

/-- Type of real symmetric `n × n` matrices `{A : Matrix (Fin n) (Fin n) ℝ // A.IsSymm}`. -/
abbrev SymmMatrix (n : ℕ) := symmMatrixSubmodule n

theorem symmMatrix_nontrivial {n : ℕ} (hn : 0 < n) : Nontrivial (SymmMatrix n) := by
  refine ⟨⟨⟨1, Matrix.isSymm_one⟩, ⟨0, Matrix.isSymm_zero⟩, ?_⟩⟩
  intro h
  have h00 := congrArg (fun X : SymmMatrix n => X.1 ⟨0, hn⟩ ⟨0, hn⟩) h
  simp at h00

/-- The positive-semidefinite proper cone `symmPSDCone n` inside `SymmMatrix n`. -/
def symmPSDCone (n : ℕ) : ProperCone ℝ (SymmMatrix n) where
  carrier := {A : SymmMatrix n | (A : Matrix (Fin n) (Fin n) ℝ).PosSemidef}
  add_mem' ha hb := ha.add hb
  zero_mem' := Matrix.PosSemidef.zero
  smul_mem' c _ hA := hA.smul c.2
  isClosed' := IsClosed.preimage continuous_subtype_val isClosed_setOfPred_posSemidef

theorem symmPSDCone_salient (n : ℕ) :
    (symmPSDCone n).toPointedCone.toConvexCone.Salient := by
  intro A hA hne hnegA
  apply hne
  apply Subtype.ext
  have h1 : (0 : Matrix (Fin n) (Fin n) ℝ) ≤ A.1 := Matrix.PosSemidef.nonneg hA
  have h2 : A.1 ≤ 0 := by
    rw [Matrix.le_iff, zero_sub]
    exact hnegA
  exact le_antisymm h2 h1

/-- Quadratic-form characterization of the Loewner cone order on `SymmMatrix n`. -/
theorem coneLE_symmPSDCone_iff {n : ℕ} (A B : SymmMatrix n) :
    coneLE (symmPSDCone n) A B ↔
      ∀ v : Fin n → ℝ, 0 ≤ v ⬝ᵥ (B.1 - A.1) *ᵥ v := by
  change (B.1 - A.1).PosSemidef ↔ _
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  have hHerm : (B.1 - A.1).IsHermitian := by
    rw [Matrix.isHermitian_iff_isSymm]
    exact B.2.sub A.2
  simp only [star_trivial]
  exact ⟨fun h _ => h.2 _, fun h => ⟨hHerm, h⟩⟩

private lemma abs_dotProduct_mulVec_le_opNorm {n : ℕ} (H : Matrix (Fin n) (Fin n) ℝ)
    (v : Fin n → ℝ) :
    |v ⬝ᵥ H *ᵥ v| ≤ ‖H‖ * (v ⬝ᵥ v) := by
  let x : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 v
  have hinner : v ⬝ᵥ H *ᵥ v = @inner ℝ (EuclideanSpace ℝ (Fin n)) _ x (Matrix.toEuclideanCLM (𝕜 := ℝ) H x) := by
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

private lemma smul_one_eq_diagonal {n : ℕ} (c : ℝ) :
    c • (1 : Matrix (Fin n) (Fin n) ℝ) = Matrix.diagonal (fun _ => c) := by
  ext i j
  by_cases hij : i = j <;> simp [Matrix.diagonal, hij]

/-- Positive-definite matrices form the exact topological interior of `symmPSDCone n` inside
the symmetric-matrix subspace `SymmMatrix n` (avoiding empty-interior vacuity on full
`Matrix (Fin n) (Fin n) ℝ`). -/
theorem posDef_iff_mem_interior_symmPSDCone {n : ℕ}
    {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.IsSymm) :
    A.PosDef ↔ (⟨A, hA⟩ : SymmMatrix n) ∈ interior (symmPSDCone n : Set (SymmMatrix n)) := by
  constructor
  · intro hA_pd
    rcases eq_or_ne n 0 with rfl | hn_ne
    · have huniv : (symmPSDCone 0 : Set (SymmMatrix 0)) = Set.univ := by
        ext X
        simp only [SetLike.mem_coe, Set.mem_univ, iff_true]
        change (X.1).PosSemidef
        rw [Matrix.posSemidef_iff_dotProduct_mulVec]
        refine ⟨X.2, fun v => ?_⟩
        simp [Subsingleton.elim v 0]
      rw [huniv, interior_univ]
      trivial
    · have hn : 0 < n := Nat.pos_of_ne_zero hn_ne
      have hne : (Finset.univ : Finset (Fin n)).Nonempty := ⟨⟨0, hn⟩, Finset.mem_univ _⟩
      let hHerm : A.IsHermitian := Matrix.isHermitian_iff_isSymm.mpr hA
      let lmin : ℝ := Finset.univ.inf' hne hHerm.eigenvalues
      have hlmin_pos : 0 < lmin :=
        (Finset.lt_inf'_iff hne).mpr fun i _ => hA_pd.eigenvalues_pos i
      have hsub_psd : (A - lmin • (1 : Matrix (Fin n) (Fin n) ℝ)).PosSemidef := by
        let U := hHerm.eigenvectorUnitary
        have hdiag_nn : ∀ i : Fin n, 0 ≤ hHerm.eigenvalues i - lmin := fun i =>
          sub_nonneg.mpr (Finset.inf'_le _ (Finset.mem_univ i))
        have hconj :
            A - lmin • (1 : Matrix (Fin n) (Fin n) ℝ) =
              (U : Matrix (Fin n) (Fin n) ℝ) *
                Matrix.diagonal (fun i => hHerm.eigenvalues i - lmin) *
                star (U : Matrix (Fin n) (Fin n) ℝ) := by
          have h1 : lmin • (1 : Matrix (Fin n) (Fin n) ℝ) =
              Unitary.conjStarAlgAut ℝ (Matrix (Fin n) (Fin n) ℝ) U
                (Matrix.diagonal (fun _ => lmin)) := by
            rw [← smul_one_eq_diagonal lmin, map_smul, map_one]
          have hsub :
              A - lmin • (1 : Matrix (Fin n) (Fin n) ℝ) =
                Unitary.conjStarAlgAut ℝ (Matrix (Fin n) (Fin n) ℝ) U
                  (Matrix.diagonal (RCLike.ofReal ∘ hHerm.eigenvalues) -
                    Matrix.diagonal (fun _ => lmin)) := by
            conv_lhs => rw [hHerm.spectral_theorem, h1]
            rw [← map_sub]
          rw [hsub, Unitary.conjStarAlgAut_apply]
          congr 2
          ext i j
          by_cases hij : i = j <;> simp [Matrix.diagonal, hij]
        rw [hconj, (Unitary.isUnit_coe (U := U)).posSemidef_star_right_conjugate_iff]
        exact Matrix.PosSemidef.diagonal hdiag_nn
      rw [mem_interior_iff_mem_nhds, Metric.mem_nhds_iff]
      refine ⟨lmin, hlmin_pos, fun B hB => ?_⟩
      have hdist : ‖B.1 - A‖ < lmin := by
        rw [Metric.mem_ball, dist_eq_norm] at hB
        simpa [← Submodule.norm_coe] using hB
      change (B.1).PosSemidef
      rw [Matrix.posSemidef_iff_dotProduct_mulVec]
      refine ⟨Matrix.isHermitian_iff_isSymm.mpr B.2, fun v => ?_⟩
      have hquad_A : lmin * (v ⬝ᵥ v) ≤ v ⬝ᵥ A *ᵥ v := by
        have hq := hsub_psd.dotProduct_mulVec_nonneg v
        simp only [star_trivial, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec,
          dotProduct_sub, dotProduct_smul, smul_eq_mul] at hq
        linarith
      have hquad_H : -(‖B.1 - A‖ * (v ⬝ᵥ v)) ≤ v ⬝ᵥ (B.1 - A) *ᵥ v := by
        have habs := abs_dotProduct_mulVec_le_opNorm (B.1 - A) v
        exact (abs_le.mp habs).1
      have hvv_nn : 0 ≤ v ⬝ᵥ v := dotProduct_self_star_nonneg v
      have hrew : v ⬝ᵥ B.1 *ᵥ v = v ⬝ᵥ A *ᵥ v + v ⬝ᵥ (B.1 - A) *ᵥ v := by
        simp [Matrix.sub_mulVec, dotProduct_sub]
      rw [star_trivial, hrew]
      have hcoeff : 0 ≤ (lmin - ‖B.1 - A‖) * (v ⬝ᵥ v) :=
        mul_nonneg (sub_nonneg.mpr hdist.le) hvv_nn
      linarith
  · intro hint
    obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hint)
    rw [Matrix.posDef_iff_dotProduct_mulVec]
    refine ⟨Matrix.isHermitian_iff_isSymm.mpr hA, fun v hv => ?_⟩
    let δ : ℝ := ε / 2
    have hδ_pos : 0 < δ := by dsimp [δ]; linarith
    let B : SymmMatrix n := ⟨A - δ • (1 : Matrix (Fin n) (Fin n) ℝ), hA.sub (Matrix.isSymm_one.smul δ)⟩
    have h1_norm : ‖(1 : Matrix (Fin n) (Fin n) ℝ)‖ ≤ 1 := by
      have hdiag : (1 : Matrix (Fin n) (Fin n) ℝ) = Matrix.diagonal (fun _ => 1) := by
        ext i j; simp [Matrix.one_apply, Matrix.diagonal]
      rw [hdiag, Matrix.l2_opNorm_diagonal]
      exact (pi_norm_le_iff_of_nonneg zero_le_one).mpr fun _ => by norm_num
    have hB_dist : B ∈ Metric.ball (⟨A, hA⟩ : SymmMatrix n) ε := by
      rw [Metric.mem_ball, dist_eq_norm]
      have hnorm : ‖B - (⟨A, hA⟩ : SymmMatrix n)‖ ≤ δ := by
        change ‖(A - δ • (1 : Matrix (Fin n) (Fin n) ℝ)) - A‖ ≤ δ
        have hsub : (A - δ • (1 : Matrix (Fin n) (Fin n) ℝ)) - A =
            -(δ • (1 : Matrix (Fin n) (Fin n) ℝ)) := by abel
        rw [hsub, norm_neg, norm_smul, Real.norm_eq_abs, abs_of_pos hδ_pos]
        calc
          δ * ‖(1 : Matrix (Fin n) (Fin n) ℝ)‖ ≤ δ * 1 :=
            mul_le_mul_of_nonneg_left h1_norm hδ_pos.le
          _ = δ := mul_one δ
      exact lt_of_le_of_lt hnorm (by dsimp [δ]; linarith)
    have hB_psd : (B.1).PosSemidef := hball hB_dist
    have hq := hB_psd.dotProduct_mulVec_nonneg v
    have hvv_pos : 0 < v ⬝ᵥ v := by
      by_contra hle
      have hz : v ⬝ᵥ v = 0 := le_antisymm (not_lt.mp hle) (dotProduct_self_star_nonneg v)
      exact hv (dotProduct_self_eq_zero.mp hz)
    have hq_exp : 0 ≤ v ⬝ᵥ A *ᵥ v - δ * (v ⬝ᵥ v) := by
      simpa [B, star_trivial, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec,
        dotProduct_sub, dotProduct_smul, smul_eq_mul] using hq
    have hδvv : 0 < δ * (v ⬝ᵥ v) := mul_pos hδ_pos hvv_pos
    simpa [star_trivial] using lt_of_lt_of_le hδvv (by linarith)

/-- Canonical inverse square root `B⁻¹/² := CFC.sqrt B⁻¹` of a real positive-definite matrix. -/
def invSqrtMat {n : ℕ} (B : Matrix (Fin n) (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  CFC.sqrt B⁻¹

theorem invSqrtMat_posSemidef {n : ℕ} (B : Matrix (Fin n) (Fin n) ℝ) :
    (invSqrtMat B).PosSemidef :=
  (CFC.sqrt_nonneg B⁻¹).posSemidef

theorem invSqrtMat_isSymm {n : ℕ} (B : Matrix (Fin n) (Fin n) ℝ) :
    (invSqrtMat B).IsSymm :=
  (invSqrtMat_posSemidef B).isHermitian

theorem invSqrtMat_mul_self {n : ℕ} {B : Matrix (Fin n) (Fin n) ℝ} (hB : B.PosDef) :
    invSqrtMat B * invSqrtMat B = B⁻¹ :=
  CFC.sqrt_mul_sqrt_self B⁻¹ hB.inv.posSemidef.nonneg

theorem invSqrtMat_isUnit {n : ℕ} {B : Matrix (Fin n) (Fin n) ℝ} (hB : B.PosDef) :
    IsUnit (invSqrtMat B) := by
  rw [Matrix.isUnit_iff_isUnit_det]
  have hdet_sq : (invSqrtMat B).det * (invSqrtMat B).det = B⁻¹.det := by
    rw [← Matrix.det_mul, invSqrtMat_mul_self hB]
  have hu : IsUnit ((invSqrtMat B).det * (invSqrtMat B).det) := by
    rw [hdet_sq]
    exact hB.inv.det_pos.ne'.isUnit
  exact isUnit_of_mul_isUnit_left hu

theorem invSqrtMat_posDef {n : ℕ} {B : Matrix (Fin n) (Fin n) ℝ} (hB : B.PosDef) :
    (invSqrtMat B).PosDef :=
  (invSqrtMat_posSemidef B).posDef_iff_isUnit.mpr (invSqrtMat_isUnit hB)

theorem invSqrtMat_eq_inv_sqrt {n : ℕ} {B : Matrix (Fin n) (Fin n) ℝ} (hB : B.PosDef) :
    invSqrtMat B = (CFC.sqrt B)⁻¹ :=
  hB.posSemidef.inv_sqrt.symm

theorem invSqrtMat_conjugate_self {n : ℕ} {B : Matrix (Fin n) (Fin n) ℝ} (hB : B.PosDef) :
    invSqrtMat B * B * invSqrtMat B = 1 := by
  have hsqrtB_unit : IsUnit (CFC.sqrt B) := by
    rw [Matrix.isUnit_iff_isUnit_det]
    have hdet_sq : (CFC.sqrt B).det * (CFC.sqrt B).det = B.det := by
      rw [← Matrix.det_mul, CFC.sqrt_mul_sqrt_self B hB.posSemidef.nonneg]
    have hu : IsUnit ((CFC.sqrt B).det * (CFC.sqrt B).det) := by
      rw [hdet_sq]
      exact hB.det_pos.ne'.isUnit
    exact isUnit_of_mul_isUnit_left hu
  let hinv := hsqrtB_unit.invertible
  rw [invSqrtMat_eq_inv_sqrt hB]
  calc
    (CFC.sqrt B)⁻¹ * B * (CFC.sqrt B)⁻¹
        = (CFC.sqrt B)⁻¹ * (CFC.sqrt B * CFC.sqrt B) * (CFC.sqrt B)⁻¹ := by
          rw [CFC.sqrt_mul_sqrt_self B hB.posSemidef.nonneg]
    _ = ((CFC.sqrt B)⁻¹ * CFC.sqrt B) * (CFC.sqrt B * (CFC.sqrt B)⁻¹) := by
          simp only [Matrix.mul_assoc]
    _ = 1 * 1 := by rw [Matrix.inv_mul_of_invertible, Matrix.mul_inv_of_invertible]
    _ = 1 := one_mul 1

/-- Normalized congruence `B⁻¹/² * A * B⁻¹/²` in the Euclidean Jordan algebra of symmetric
matrices. -/
def normalizedSymmMat {n : ℕ} (B A : Matrix (Fin n) (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  invSqrtMat B * A * invSqrtMat B

theorem normalizedSymmMat_isHermitian {n : ℕ} {A B : Matrix (Fin n) (Fin n) ℝ}
    (hA : A.IsSymm) :
    (normalizedSymmMat B A).IsHermitian := by
  have hS : (invSqrtMat B)ᴴ = invSqrtMat B := (invSqrtMat_posSemidef B).isHermitian.eq
  have hA' : A.IsHermitian := Matrix.isHermitian_iff_isSymm.mpr hA
  unfold normalizedSymmMat
  simpa only [hS] using Matrix.isHermitian_conjTranspose_mul_mul (invSqrtMat B) hA'

theorem normalizedSymmMat_posSemidef {n : ℕ} {A B : Matrix (Fin n) (Fin n) ℝ}
    (hA : A.PosSemidef) :
    (normalizedSymmMat B A).PosSemidef := by
  have hS : (invSqrtMat B)ᴴ = invSqrtMat B := (invSqrtMat_posSemidef B).isHermitian.eq
  unfold normalizedSymmMat
  simpa only [hS] using hA.conjTranspose_mul_mul_same (invSqrtMat B)

theorem normalizedSymmMat_posDef {n : ℕ} {A B : Matrix (Fin n) (Fin n) ℝ}
    (hA : A.PosDef) (hB : B.PosDef) :
    (normalizedSymmMat B A).PosDef := by
  have hS : (invSqrtMat B)ᴴ = invSqrtMat B := (invSqrtMat_posSemidef B).isHermitian.eq
  unfold normalizedSymmMat
  simpa only [hS] using hA.conjTranspose_mul_mul_same (Matrix.mulVec_injective_of_isUnit (invSqrtMat_isUnit hB))

/-- Maximum spectral eigenvalue of a real Hermitian matrix (`0 < n`). -/
def maxEigenvalue {n : ℕ} (hn : 0 < n) {Z : Matrix (Fin n) (Fin n) ℝ}
    (hZ : Z.IsHermitian) : ℝ :=
  Finset.univ.sup' ⟨⟨0, hn⟩, Finset.mem_univ _⟩ hZ.eigenvalues

/-- Minimum spectral eigenvalue of a real Hermitian matrix (`0 < n`). -/
def minEigenvalue {n : ℕ} (hn : 0 < n) {Z : Matrix (Fin n) (Fin n) ℝ}
    (hZ : Z.IsHermitian) : ℝ :=
  Finset.univ.inf' ⟨⟨0, hn⟩, Finset.mem_univ _⟩ hZ.eigenvalues

theorem eigenvalues_le_maxEigenvalue {n : ℕ} (hn : 0 < n) {Z : Matrix (Fin n) (Fin n) ℝ}
    (hZ : Z.IsHermitian) (i : Fin n) :
    hZ.eigenvalues i ≤ maxEigenvalue hn hZ :=
  Finset.le_sup' hZ.eigenvalues (Finset.mem_univ i)

theorem minEigenvalue_le_eigenvalues {n : ℕ} (hn : 0 < n) {Z : Matrix (Fin n) (Fin n) ℝ}
    (hZ : Z.IsHermitian) (i : Fin n) :
    minEigenvalue hn hZ ≤ hZ.eigenvalues i :=
  Finset.inf'_le hZ.eigenvalues (Finset.mem_univ i)

theorem maxEigenvalue_nonneg_of_posSemidef {n : ℕ} (hn : 0 < n)
    {Z : Matrix (Fin n) (Fin n) ℝ} (hZ : Z.PosSemidef) :
    0 ≤ maxEigenvalue hn hZ.isHermitian :=
  le_trans (hZ.eigenvalues_nonneg ⟨0, hn⟩) (eigenvalues_le_maxEigenvalue hn hZ.isHermitian ⟨0, hn⟩)

theorem minEigenvalue_pos_of_posDef {n : ℕ} (hn : 0 < n)
    {Z : Matrix (Fin n) (Fin n) ℝ} (hZ : Z.PosDef) :
    0 < minEigenvalue hn hZ.isHermitian :=
  (Finset.lt_inf'_iff ⟨⟨0, hn⟩, Finset.mem_univ _⟩).mpr fun i _ => hZ.eigenvalues_pos i

theorem minEigenvalue_le_maxEigenvalue {n : ℕ} (hn : 0 < n) {Z : Matrix (Fin n) (Fin n) ℝ}
    (hZ : Z.IsHermitian) :
    minEigenvalue hn hZ ≤ maxEigenvalue hn hZ :=
  le_trans (minEigenvalue_le_eigenvalues hn hZ ⟨0, hn⟩) (eigenvalues_le_maxEigenvalue hn hZ ⟨0, hn⟩)

private lemma smul_one_sub_hermitian_posSemidef_iff {n : ℕ}
    {Z : Matrix (Fin n) (Fin n) ℝ} (hZ : Z.IsHermitian) (r : ℝ) :
    (r • (1 : Matrix (Fin n) (Fin n) ℝ) - Z).PosSemidef ↔ ∀ i : Fin n, hZ.eigenvalues i ≤ r := by
  let U := hZ.eigenvectorUnitary
  have hrew :
      r • (1 : Matrix (Fin n) (Fin n) ℝ) - Z =
        (U : Matrix (Fin n) (Fin n) ℝ) *
          Matrix.diagonal (fun i => r - hZ.eigenvalues i) *
          star (U : Matrix (Fin n) (Fin n) ℝ) := by
    have h1 : r • (1 : Matrix (Fin n) (Fin n) ℝ) =
        Unitary.conjStarAlgAut ℝ (Matrix (Fin n) (Fin n) ℝ) U
          (Matrix.diagonal (fun _ => r)) := by
      rw [← smul_one_eq_diagonal r, map_smul, map_one]
    have hsub :
        r • (1 : Matrix (Fin n) (Fin n) ℝ) - Z =
          Unitary.conjStarAlgAut ℝ (Matrix (Fin n) (Fin n) ℝ) U
            (Matrix.diagonal (fun _ => r) -
              Matrix.diagonal (RCLike.ofReal ∘ hZ.eigenvalues)) := by
      conv_lhs => rw [hZ.spectral_theorem, h1]
      rw [← map_sub]
    rw [hsub, Unitary.conjStarAlgAut_apply]
    congr 2
    ext i j
    by_cases hij : i = j <;> simp [Matrix.diagonal, hij]
  rw [hrew, (Unitary.isUnit_coe (U := U)).posSemidef_star_right_conjugate_iff,
    Matrix.posSemidef_diagonal_iff]
  simp [sub_nonneg]

private lemma hermitian_sub_smul_one_posSemidef_iff {n : ℕ}
    {Z : Matrix (Fin n) (Fin n) ℝ} (hZ : Z.IsHermitian) (r : ℝ) :
    (Z - r • (1 : Matrix (Fin n) (Fin n) ℝ)).PosSemidef ↔ ∀ i : Fin n, r ≤ hZ.eigenvalues i := by
  let U := hZ.eigenvectorUnitary
  have hrew :
      Z - r • (1 : Matrix (Fin n) (Fin n) ℝ) =
        (U : Matrix (Fin n) (Fin n) ℝ) *
          Matrix.diagonal (fun i => hZ.eigenvalues i - r) *
          star (U : Matrix (Fin n) (Fin n) ℝ) := by
    have h1 : r • (1 : Matrix (Fin n) (Fin n) ℝ) =
        Unitary.conjStarAlgAut ℝ (Matrix (Fin n) (Fin n) ℝ) U
          (Matrix.diagonal (fun _ => r)) := by
      rw [← smul_one_eq_diagonal r, map_smul, map_one]
    have hsub :
        Z - r • (1 : Matrix (Fin n) (Fin n) ℝ) =
          Unitary.conjStarAlgAut ℝ (Matrix (Fin n) (Fin n) ℝ) U
            (Matrix.diagonal (RCLike.ofReal ∘ hZ.eigenvalues) -
              Matrix.diagonal (fun _ => r)) := by
      conv_lhs => rw [hZ.spectral_theorem, h1]
      rw [← map_sub]
    rw [hsub, Unitary.conjStarAlgAut_apply]
    congr 2
    ext i j
    by_cases hij : i = j <;> simp [Matrix.diagonal, hij]
  rw [hrew, (Unitary.isUnit_coe (U := U)).posSemidef_star_right_conjugate_iff,
    Matrix.posSemidef_diagonal_iff]
  simp [sub_nonneg]

private lemma isSymm_of_posSemidef {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.PosSemidef) :
    A.IsSymm :=
  Matrix.isHermitian_iff_isSymm.mp hA.isHermitian

theorem coneLE_symmPSDCone_smul_iff_eigenvalues_le {n : ℕ}
    {A B : Matrix (Fin n) (Fin n) ℝ} (hA : A.IsHermitian) (hB : B.PosDef) (r : ℝ) :
    coneLE (symmPSDCone n) ⟨A, Matrix.isHermitian_iff_isSymm.mp hA⟩
        (r • ⟨B, isSymm_of_posSemidef hB.posSemidef⟩) ↔
      ∀ i : Fin n, (normalizedSymmMat_isHermitian (B := B) hA).eigenvalues i ≤ r := by
  change (r • B - A).PosSemidef ↔ _
  have hS_unit := invSqrtMat_isUnit hB
  have hS_star : star (invSqrtMat B) = invSqrtMat B := (invSqrtMat_posSemidef B).isHermitian.eq
  rw [← hS_unit.posSemidef_star_left_conjugate_iff]
  have hrew : star (invSqrtMat B) * (r • B - A) * invSqrtMat B =
      r • (1 : Matrix (Fin n) (Fin n) ℝ) - normalizedSymmMat B A := by
    rw [hS_star]
    unfold normalizedSymmMat
    rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul,
      invSqrtMat_conjugate_self hB]
  rw [hrew]
  exact smul_one_sub_hermitian_posSemidef_iff (normalizedSymmMat_isHermitian (B := B) hA) r

theorem coneLE_smul_symmPSDCone_iff_le_eigenvalues {n : ℕ}
    {A B : Matrix (Fin n) (Fin n) ℝ} (hA : A.IsHermitian) (hB : B.PosDef) (r : ℝ) :
    coneLE (symmPSDCone n) (r • ⟨B, isSymm_of_posSemidef hB.posSemidef⟩)
        ⟨A, Matrix.isHermitian_iff_isSymm.mp hA⟩ ↔
      ∀ i : Fin n, r ≤ (normalizedSymmMat_isHermitian (B := B) hA).eigenvalues i := by
  change (A - r • B).PosSemidef ↔ _
  have hS_unit := invSqrtMat_isUnit hB
  have hS_star : star (invSqrtMat B) = invSqrtMat B := (invSqrtMat_posSemidef B).isHermitian.eq
  rw [← hS_unit.posSemidef_star_left_conjugate_iff]
  have hrew : star (invSqrtMat B) * (A - r • B) * invSqrtMat B =
      normalizedSymmMat B A - r • (1 : Matrix (Fin n) (Fin n) ℝ) := by
    rw [hS_star]
    unfold normalizedSymmMat
    rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul,
      invSqrtMat_conjugate_self hB]
  rw [hrew]
  exact hermitian_sub_smul_one_posSemidef_iff (normalizedSymmMat_isHermitian (B := B) hA) r

/-- **Koufany's Symmetric-Cone Upper Gauge Formula**: for any positive-semidefinite symmetric
matrix `A` and positive-definite `B` (`0 < n`), `upperGauge (symmPSDCone n) A B` equals the
maximum eigenvalue of `B⁻¹/² * A * B⁻¹/²`. -/
theorem upperGauge_symmPSDCone_eq_maxEigenvalue {n : ℕ} (hn : 0 < n)
    {A B : Matrix (Fin n) (Fin n) ℝ} (hA : A.PosSemidef) (hB : B.PosDef) :
    upperGauge (symmPSDCone n) ⟨A, isSymm_of_posSemidef hA⟩
        ⟨B, isSymm_of_posSemidef hB.posSemidef⟩ =
      maxEigenvalue hn (normalizedSymmMat_isHermitian (B := B) hA.isHermitian) := by
  let hZ : (normalizedSymmMat B A).IsHermitian :=
    normalizedSymmMat_isHermitian (B := B) hA.isHermitian
  let lmax := maxEigenvalue hn hZ
  have hlmax_nn : 0 ≤ lmax :=
    maxEigenvalue_nonneg_of_posSemidef hn (normalizedSymmMat_posSemidef hA)
  have hlmax_mem : lmax ∈ {r : ℝ | 0 ≤ r ∧ coneLE (symmPSDCone n)
      ⟨A, isSymm_of_posSemidef hA⟩ (r • ⟨B, isSymm_of_posSemidef hB.posSemidef⟩)} := by
    refine ⟨hlmax_nn, ?_⟩
    rw [coneLE_symmPSDCone_smul_iff_eigenvalues_le hA.isHermitian hB]
    exact fun i => eigenvalues_le_maxEigenvalue hn hZ i
  have h_lower : ∀ r ∈ {r : ℝ | 0 ≤ r ∧ coneLE (symmPSDCone n)
      ⟨A, isSymm_of_posSemidef hA⟩ (r • ⟨B, isSymm_of_posSemidef hB.posSemidef⟩)},
      lmax ≤ r := by
    intro r hr
    have hle := (coneLE_symmPSDCone_smul_iff_eigenvalues_le hA.isHermitian hB r).mp hr.2
    exact Finset.sup'_le ⟨⟨0, hn⟩, Finset.mem_univ _⟩ hZ.eigenvalues fun i _ => hle i
  exact le_antisymm (csInf_le ⟨0, fun _ h => h.1⟩ hlmax_mem) (le_csInf ⟨lmax, hlmax_mem⟩ h_lower)

/-- **Koufany's Symmetric-Cone Lower Gauge Formula**: for any positive-definite `A` and `B`
(`0 < n`), `lowerGauge (symmPSDCone n) A B` equals the minimum eigenvalue of `B⁻¹/² * A * B⁻¹/²`. -/
theorem lowerGauge_symmPSDCone_eq_minEigenvalue {n : ℕ} (hn : 0 < n)
    {A B : Matrix (Fin n) (Fin n) ℝ} (hA : A.PosDef) (hB : B.PosDef) :
    lowerGauge (symmPSDCone n) ⟨A, isSymm_of_posSemidef hA.posSemidef⟩
        ⟨B, isSymm_of_posSemidef hB.posSemidef⟩ =
      minEigenvalue hn (normalizedSymmMat_isHermitian (B := B) hA.isHermitian) := by
  let hZ : (normalizedSymmMat B A).IsHermitian :=
    normalizedSymmMat_isHermitian (B := B) hA.isHermitian
  have hZ_pd : (normalizedSymmMat B A).PosDef := normalizedSymmMat_posDef hA hB
  let lmin := minEigenvalue hn hZ
  have hlmin_pos : 0 < lmin := minEigenvalue_pos_of_posDef hn hZ_pd
  have h_mem : lmin⁻¹ ∈ {r : ℝ | 0 ≤ r ∧ coneLE (symmPSDCone n)
      ⟨B, isSymm_of_posSemidef hB.posSemidef⟩
      (r • ⟨A, isSymm_of_posSemidef hA.posSemidef⟩)} := by
    refine ⟨(inv_pos.mpr hlmin_pos).le, ?_⟩
    change (lmin⁻¹ • A - B).PosSemidef
    have hscaled : A - lmin • B = lmin • (lmin⁻¹ • A - B) := by
      rw [smul_sub, smul_smul, mul_inv_cancel₀ hlmin_pos.ne', one_smul]
    have hpsd_inv : (lmin⁻¹ • (A - lmin • B)).PosSemidef := by
      refine Matrix.PosSemidef.smul ?_ (inv_pos.mpr hlmin_pos).le
      change coneLE (symmPSDCone n)
        (lmin • ⟨B, isSymm_of_posSemidef hB.posSemidef⟩)
        ⟨A, isSymm_of_posSemidef hA.posSemidef⟩
      rw [coneLE_smul_symmPSDCone_iff_le_eigenvalues hA.isHermitian hB]
      exact fun i => minEigenvalue_le_eigenvalues hn hZ i
    rwa [hscaled, smul_smul, inv_mul_cancel₀ hlmin_pos.ne', one_smul] at hpsd_inv
  have h_lower : ∀ r ∈ {r : ℝ | 0 ≤ r ∧ coneLE (symmPSDCone n)
      ⟨B, isSymm_of_posSemidef hB.posSemidef⟩
      (r • ⟨A, isSymm_of_posSemidef hA.posSemidef⟩)},
      lmin⁻¹ ≤ r := by
    intro r hr
    rcases eq_or_lt_of_le hr.1 with rfl | hr_pos
    · exfalso
      have hNontriv : Nontrivial (SymmMatrix n) := symmMatrix_nontrivial hn
      have hB_int := (posDef_iff_mem_interior_symmPSDCone
        (isSymm_of_posSemidef hB.posSemidef)).mp hB
      have hB_ne : (⟨B, isSymm_of_posSemidef hB.posSemidef⟩ : SymmMatrix n) ≠ 0 :=
        @interior_mem_ne_zero_of_salient _ _ _ (symmPSDCone n) (symmPSDCone_salient n) hNontriv
          _ hB_int
      have hB_mem : (⟨B, isSymm_of_posSemidef hB.posSemidef⟩ : SymmMatrix n) ∈ symmPSDCone n :=
        hB.posSemidef
      have hnegB_mem : -(⟨B, isSymm_of_posSemidef hB.posSemidef⟩ : SymmMatrix n) ∈ symmPSDCone n := by
        simpa [coneLE] using hr.2
      exact symmPSDCone_salient n ⟨B, isSymm_of_posSemidef hB.posSemidef⟩ hB_mem hB_ne hnegB_mem
    · have hcone : coneLE (symmPSDCone n)
          (r⁻¹ • ⟨B, isSymm_of_posSemidef hB.posSemidef⟩)
          ⟨A, isSymm_of_posSemidef hA.posSemidef⟩ := by
        change (A - r⁻¹ • B).PosSemidef
        have hpsd : (r • A - B).PosSemidef := hr.2
        have hscaled := hpsd.smul (inv_pos.mpr hr_pos).le
        have hrew : r⁻¹ • (r • A - B) = A - r⁻¹ • B := by
          rw [smul_sub, smul_smul, inv_mul_cancel₀ hr_pos.ne', one_smul]
        rwa [hrew] at hscaled
      rw [coneLE_smul_symmPSDCone_iff_le_eigenvalues hA.isHermitian hB] at hcone
      have hrinv_le : r⁻¹ ≤ lmin :=
        Finset.le_inf' ⟨⟨0, hn⟩, Finset.mem_univ _⟩ hZ.eigenvalues fun i _ => hcone i
      exact (inv_le_comm₀ hr_pos hlmin_pos).mp hrinv_le
  have hupper_eq : upperGauge (symmPSDCone n)
      ⟨B, isSymm_of_posSemidef hB.posSemidef⟩
      ⟨A, isSymm_of_posSemidef hA.posSemidef⟩ = lmin⁻¹ :=
    le_antisymm (csInf_le ⟨0, fun _ h => h.1⟩ h_mem) (le_csInf ⟨lmin⁻¹, h_mem⟩ h_lower)
  rw [lowerGauge, hupper_eq, inv_inv]
  rfl

/-- Upper Rayleigh quotient bound: for all `v ≠ 0`,
`(v ⬝ᵥ Z *ᵥ v) / (v ⬝ᵥ v) ≤ maxEigenvalue hn hZ`. -/
theorem rayleigh_le_maxEigenvalue {n : ℕ} (hn : 0 < n)
    {Z : Matrix (Fin n) (Fin n) ℝ} (hZ : Z.IsHermitian)
    {v : Fin n → ℝ} (hv : v ≠ 0) :
    (v ⬝ᵥ Z *ᵥ v) / (v ⬝ᵥ v) ≤ maxEigenvalue hn hZ := by
  have hvv_pos : 0 < v ⬝ᵥ v := by
    by_contra hle
    exact hv (dotProduct_self_eq_zero.mp (le_antisymm (not_lt.mp hle) (dotProduct_self_star_nonneg v)))
  have hpsd : (maxEigenvalue hn hZ • (1 : Matrix (Fin n) (Fin n) ℝ) - Z).PosSemidef :=
    (smul_one_sub_hermitian_posSemidef_iff hZ (maxEigenvalue hn hZ)).mpr fun i =>
      eigenvalues_le_maxEigenvalue hn hZ i
  have hq := hpsd.dotProduct_mulVec_nonneg v
  have hle : v ⬝ᵥ Z *ᵥ v ≤ maxEigenvalue hn hZ * (v ⬝ᵥ v) := by
    simp only [star_trivial, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec,
      dotProduct_sub, dotProduct_smul, smul_eq_mul] at hq
    linarith
  exact (div_le_iff₀ hvv_pos).mpr hle

/-- Lower Rayleigh quotient bound: for all `v ≠ 0`,
`minEigenvalue hn hZ ≤ (v ⬝ᵥ Z *ᵥ v) / (v ⬝ᵥ v)`. -/
theorem minEigenvalue_le_rayleigh {n : ℕ} (hn : 0 < n)
    {Z : Matrix (Fin n) (Fin n) ℝ} (hZ : Z.IsHermitian)
    {v : Fin n → ℝ} (hv : v ≠ 0) :
    minEigenvalue hn hZ ≤ (v ⬝ᵥ Z *ᵥ v) / (v ⬝ᵥ v) := by
  have hvv_pos : 0 < v ⬝ᵥ v := by
    by_contra hle
    exact hv (dotProduct_self_eq_zero.mp (le_antisymm (not_lt.mp hle) (dotProduct_self_star_nonneg v)))
  have hpsd : (Z - minEigenvalue hn hZ • (1 : Matrix (Fin n) (Fin n) ℝ)).PosSemidef :=
    (hermitian_sub_smul_one_posSemidef_iff hZ (minEigenvalue hn hZ)).mpr fun i =>
      minEigenvalue_le_eigenvalues hn hZ i
  have hq := hpsd.dotProduct_mulVec_nonneg v
  have hle : minEigenvalue hn hZ * (v ⬝ᵥ v) ≤ v ⬝ᵥ Z *ᵥ v := by
    simp only [star_trivial, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec,
      dotProduct_sub, dotProduct_smul, smul_eq_mul] at hq
    linarith
  exact (le_div_iff₀ hvv_pos).mpr hle

/-- Every eigenvalue of `Z` is realized as the Rayleigh quotient on its eigenvector. -/
theorem rayleigh_eigenvectorBasis {n : ℕ} {Z : Matrix (Fin n) (Fin n) ℝ}
    (hZ : Z.IsHermitian) (i : Fin n) :
    (⇑(hZ.eigenvectorBasis i) ⬝ᵥ Z *ᵥ ⇑(hZ.eigenvectorBasis i)) /
        (⇑(hZ.eigenvectorBasis i) ⬝ᵥ ⇑(hZ.eigenvectorBasis i)) = hZ.eigenvalues i := by
  have hnorm : ⇑(hZ.eigenvectorBasis i) ⬝ᵥ ⇑(hZ.eigenvectorBasis i) = 1 := by
    have h1 : ‖hZ.eigenvectorBasis i‖ ^ 2 = 1 := by
      rw [hZ.eigenvectorBasis.orthonormal.1 i, one_pow]
    rw [EuclideanSpace.norm_sq_eq] at h1
    simpa [dotProduct, sq] using h1
  have heig : ⇑(hZ.eigenvectorBasis i) ⬝ᵥ Z *ᵥ ⇑(hZ.eigenvectorBasis i) = hZ.eigenvalues i := by
    simpa [star_trivial] using (hZ.eigenvalues_eq i).symm
  rw [heig, hnorm, div_one]

/-- Variational Rayleigh quotient identity for `upperGauge` on `symmPSDCone n`:
`upperGauge (symmPSDCone n) A B` equals the supremum of `(v ⬝ᵥ (B⁻¹/² A B⁻¹/²) *ᵥ v) / (v ⬝ᵥ v)`
over nonzero `v : Fin n → ℝ`, and equivalently `sSup {(w ⬝ᵥ A *ᵥ w) / (w ⬝ᵥ B *ᵥ w) | w ≠ 0}`. -/
theorem upperGauge_symmPSDCone_eq_sSup_rayleigh {n : ℕ} (hn : 0 < n)
    {A B : Matrix (Fin n) (Fin n) ℝ} (hA : A.PosSemidef) (hB : B.PosDef) :
    upperGauge (symmPSDCone n) ⟨A, isSymm_of_posSemidef hA⟩
        ⟨B, isSymm_of_posSemidef hB.posSemidef⟩ =
      sSup {q : ℝ | ∃ v : Fin n → ℝ, v ≠ 0 ∧
        q = (v ⬝ᵥ normalizedSymmMat B A *ᵥ v) / (v ⬝ᵥ v)} ∧
    upperGauge (symmPSDCone n) ⟨A, isSymm_of_posSemidef hA⟩
        ⟨B, isSymm_of_posSemidef hB.posSemidef⟩ =
      sSup {q : ℝ | ∃ w : Fin n → ℝ, w ≠ 0 ∧
        q = (w ⬝ᵥ A *ᵥ w) / (w ⬝ᵥ B *ᵥ w)} := by
  let hZ : (normalizedSymmMat B A).IsHermitian :=
    normalizedSymmMat_isHermitian (B := B) hA.isHermitian
  let lmax := maxEigenvalue hn hZ
  have hgauge : upperGauge (symmPSDCone n) ⟨A, isSymm_of_posSemidef hA⟩
      ⟨B, isSymm_of_posSemidef hB.posSemidef⟩ = lmax :=
    upperGauge_symmPSDCone_eq_maxEigenvalue hn hA hB
  obtain ⟨i₀, _, hi₀⟩ := Finset.exists_mem_eq_sup' ⟨⟨0, hn⟩, Finset.mem_univ _⟩ hZ.eigenvalues
  let v₀ : Fin n → ℝ := ⇑(hZ.eigenvectorBasis i₀)
  have hv₀_ne : v₀ ≠ 0 := (WithLp.ofLp_eq_zero 2).ne.2 (hZ.eigenvectorBasis.orthonormal.ne_zero i₀)
  have hv₀_val : (v₀ ⬝ᵥ normalizedSymmMat B A *ᵥ v₀) / (v₀ ⬝ᵥ v₀) = lmax := by
    change (⇑(hZ.eigenvectorBasis i₀) ⬝ᵥ normalizedSymmMat B A *ᵥ ⇑(hZ.eigenvectorBasis i₀)) /
      (⇑(hZ.eigenvectorBasis i₀) ⬝ᵥ ⇑(hZ.eigenvectorBasis i₀)) = lmax
    rw [rayleigh_eigenvectorBasis hZ i₀, ← hi₀]
    rfl
  have hS1_eq : sSup {q : ℝ | ∃ v : Fin n → ℝ, v ≠ 0 ∧
      q = (v ⬝ᵥ normalizedSymmMat B A *ᵥ v) / (v ⬝ᵥ v)} = lmax := by
    apply le_antisymm
    · refine csSup_le ⟨lmax, v₀, hv₀_ne, hv₀_val.symm⟩ ?_
      rintro q ⟨v, hv, rfl⟩
      exact rayleigh_le_maxEigenvalue hn hZ hv
    · exact le_csSup ⟨lmax, by rintro q ⟨v, hv, rfl⟩; exact rayleigh_le_maxEigenvalue hn hZ hv⟩
        ⟨v₀, hv₀_ne, hv₀_val.symm⟩
  have hset_eq :
      {q : ℝ | ∃ v : Fin n → ℝ, v ≠ 0 ∧ q = (v ⬝ᵥ normalizedSymmMat B A *ᵥ v) / (v ⬝ᵥ v)} =
      {q : ℝ | ∃ w : Fin n → ℝ, w ≠ 0 ∧ q = (w ⬝ᵥ A *ᵥ w) / (w ⬝ᵥ B *ᵥ w)} := by
    let S := invSqrtMat B
    have hS_unit := invSqrtMat_isUnit hB
    have hS_inj : Function.Injective S.mulVec := Matrix.mulVec_injective_of_isUnit hS_unit
    have hS_symm : Sᵀ = S := invSqrtMat_isSymm B
    have hquad_pair : ∀ v : Fin n → ℝ,
        v ⬝ᵥ normalizedSymmMat B A *ᵥ v = (S *ᵥ v) ⬝ᵥ A *ᵥ (S *ᵥ v) ∧
        v ⬝ᵥ v = (S *ᵥ v) ⬝ᵥ B *ᵥ (S *ᵥ v) := by
      intro v
      refine ⟨?_, ?_⟩
      · unfold normalizedSymmMat
        change v ⬝ᵥ (S * A * S) *ᵥ v = (S *ᵥ v) ⬝ᵥ A *ᵥ (S *ᵥ v)
        rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
          Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hS_symm]
      · calc
          v ⬝ᵥ v = v ⬝ᵥ (1 : Matrix (Fin n) (Fin n) ℝ) *ᵥ v := by rw [Matrix.one_mulVec]
          _ = v ⬝ᵥ (S * B * S) *ᵥ v := by rw [invSqrtMat_conjugate_self hB]
          _ = (S *ᵥ v) ⬝ᵥ B *ᵥ (S *ᵥ v) := by
            rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
              Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hS_symm]
    ext q
    constructor
    · rintro ⟨v, hv, rfl⟩
      refine ⟨S *ᵥ v, fun h => hv (hS_inj (by simpa using h)), ?_⟩
      rw [(hquad_pair v).1, (hquad_pair v).2]
    · rintro ⟨w, hw, rfl⟩
      let v := S⁻¹ *ᵥ w
      have hSv : S *ᵥ v = w := by
        let hinv := hS_unit.invertible
        dsimp [v]
        rw [Matrix.mulVec_mulVec, Matrix.mul_inv_of_invertible, Matrix.one_mulVec]
      have hv_ne : v ≠ 0 := by
        intro hv0
        apply hw
        rw [← hSv, hv0, Matrix.mulVec_zero]
      refine ⟨v, hv_ne, ?_⟩
      rw [(hquad_pair v).1, (hquad_pair v).2, hSv]
  rw [hgauge, ← hset_eq, hS1_eq]
  exact ⟨rfl, rfl⟩

/-- Variational Rayleigh quotient identity for `lowerGauge` on `symmPSDCone n`. -/
theorem lowerGauge_symmPSDCone_eq_sInf_rayleigh {n : ℕ} (hn : 0 < n)
    {A B : Matrix (Fin n) (Fin n) ℝ} (hA : A.PosDef) (hB : B.PosDef) :
    lowerGauge (symmPSDCone n) ⟨A, isSymm_of_posSemidef hA.posSemidef⟩
        ⟨B, isSymm_of_posSemidef hB.posSemidef⟩ =
      sInf {q : ℝ | ∃ v : Fin n → ℝ, v ≠ 0 ∧
        q = (v ⬝ᵥ normalizedSymmMat B A *ᵥ v) / (v ⬝ᵥ v)} ∧
    lowerGauge (symmPSDCone n) ⟨A, isSymm_of_posSemidef hA.posSemidef⟩
        ⟨B, isSymm_of_posSemidef hB.posSemidef⟩ =
      sInf {q : ℝ | ∃ w : Fin n → ℝ, w ≠ 0 ∧
        q = (w ⬝ᵥ A *ᵥ w) / (w ⬝ᵥ B *ᵥ w)} := by
  let hZ : (normalizedSymmMat B A).IsHermitian :=
    normalizedSymmMat_isHermitian (B := B) hA.isHermitian
  let lmin := minEigenvalue hn hZ
  have hgauge : lowerGauge (symmPSDCone n) ⟨A, isSymm_of_posSemidef hA.posSemidef⟩
      ⟨B, isSymm_of_posSemidef hB.posSemidef⟩ = lmin :=
    lowerGauge_symmPSDCone_eq_minEigenvalue hn hA hB
  obtain ⟨i₀, _, hi₀⟩ := Finset.exists_mem_eq_inf' ⟨⟨0, hn⟩, Finset.mem_univ _⟩ hZ.eigenvalues
  let v₀ : Fin n → ℝ := ⇑(hZ.eigenvectorBasis i₀)
  have hv₀_ne : v₀ ≠ 0 := (WithLp.ofLp_eq_zero 2).ne.2 (hZ.eigenvectorBasis.orthonormal.ne_zero i₀)
  have hv₀_val : (v₀ ⬝ᵥ normalizedSymmMat B A *ᵥ v₀) / (v₀ ⬝ᵥ v₀) = lmin := by
    change (⇑(hZ.eigenvectorBasis i₀) ⬝ᵥ normalizedSymmMat B A *ᵥ ⇑(hZ.eigenvectorBasis i₀)) /
      (⇑(hZ.eigenvectorBasis i₀) ⬝ᵥ ⇑(hZ.eigenvectorBasis i₀)) = lmin
    rw [rayleigh_eigenvectorBasis hZ i₀, ← hi₀]
    rfl
  have hS1_eq : sInf {q : ℝ | ∃ v : Fin n → ℝ, v ≠ 0 ∧
      q = (v ⬝ᵥ normalizedSymmMat B A *ᵥ v) / (v ⬝ᵥ v)} = lmin := by
    apply le_antisymm
    · exact csInf_le ⟨lmin, by rintro q ⟨v, hv, rfl⟩; exact minEigenvalue_le_rayleigh hn hZ hv⟩
        ⟨v₀, hv₀_ne, hv₀_val.symm⟩
    · refine le_csInf ⟨lmin, v₀, hv₀_ne, hv₀_val.symm⟩ ?_
      rintro q ⟨v, hv, rfl⟩
      exact minEigenvalue_le_rayleigh hn hZ hv
  have hset_eq :
      {q : ℝ | ∃ v : Fin n → ℝ, v ≠ 0 ∧ q = (v ⬝ᵥ normalizedSymmMat B A *ᵥ v) / (v ⬝ᵥ v)} =
      {q : ℝ | ∃ w : Fin n → ℝ, w ≠ 0 ∧ q = (w ⬝ᵥ A *ᵥ w) / (w ⬝ᵥ B *ᵥ w)} := by
    let S := invSqrtMat B
    have hS_unit := invSqrtMat_isUnit hB
    have hS_inj : Function.Injective S.mulVec := Matrix.mulVec_injective_of_isUnit hS_unit
    have hS_symm : Sᵀ = S := invSqrtMat_isSymm B
    have hquad_pair : ∀ v : Fin n → ℝ,
        v ⬝ᵥ normalizedSymmMat B A *ᵥ v = (S *ᵥ v) ⬝ᵥ A *ᵥ (S *ᵥ v) ∧
        v ⬝ᵥ v = (S *ᵥ v) ⬝ᵥ B *ᵥ (S *ᵥ v) := by
      intro v
      refine ⟨?_, ?_⟩
      · unfold normalizedSymmMat
        change v ⬝ᵥ (S * A * S) *ᵥ v = (S *ᵥ v) ⬝ᵥ A *ᵥ (S *ᵥ v)
        rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
          Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hS_symm]
      · calc
          v ⬝ᵥ v = v ⬝ᵥ (1 : Matrix (Fin n) (Fin n) ℝ) *ᵥ v := by rw [Matrix.one_mulVec]
          _ = v ⬝ᵥ (S * B * S) *ᵥ v := by rw [invSqrtMat_conjugate_self hB]
          _ = (S *ᵥ v) ⬝ᵥ B *ᵥ (S *ᵥ v) := by
            rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
              Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hS_symm]
    ext q
    constructor
    · rintro ⟨v, hv, rfl⟩
      refine ⟨S *ᵥ v, fun h => hv (hS_inj (by simpa using h)), ?_⟩
      rw [(hquad_pair v).1, (hquad_pair v).2]
    · rintro ⟨w, hw, rfl⟩
      let v := S⁻¹ *ᵥ w
      have hSv : S *ᵥ v = w := by
        let hinv := hS_unit.invertible
        dsimp [v]
        rw [Matrix.mulVec_mulVec, Matrix.mul_inv_of_invertible, Matrix.one_mulVec]
      have hv_ne : v ≠ 0 := by
        intro hv0
        apply hw
        rw [← hSv, hv0, Matrix.mulVec_zero]
      refine ⟨v, hv_ne, ?_⟩
      rw [(hquad_pair v).1, (hquad_pair v).2, hSv]
  rw [hgauge, ← hset_eq, hS1_eq]
  exact ⟨rfl, rfl⟩

/-- **Koufany's Symmetric-Cone Formula for the Birkhoff–Hilbert and Thompson Metrics**:
for positive-definite symmetric `A, B` (`0 < n`),
`birkhoffHilbertMetric (symmPSDCone n) A B = (1 / 2) * log (λ_max(B⁻¹/² A B⁻¹/²) / λ_min(B⁻¹/² A B⁻¹/²))`,
`hilbertOrderDistance (symmPSDCone n) A B = log (λ_max(B⁻¹/² A B⁻¹/²) / λ_min(B⁻¹/² A B⁻¹/²))`, and
`thompsonMetric (symmPSDCone n) A B = max (log λ_max(B⁻¹/² A B⁻¹/²)) (-log λ_min(B⁻¹/² A B⁻¹/²))`. -/
theorem koufany_symmetric_cone_metrics {n : ℕ} (hn : 0 < n)
    {A B : Matrix (Fin n) (Fin n) ℝ} (hA : A.PosDef) (hB : B.PosDef) :
    let hZ := normalizedSymmMat_isHermitian (B := B) hA.isHermitian
    hilbertOrderDistance (symmPSDCone n) ⟨A, isSymm_of_posSemidef hA.posSemidef⟩
        ⟨B, isSymm_of_posSemidef hB.posSemidef⟩ =
      Real.log (maxEigenvalue hn hZ / minEigenvalue hn hZ) ∧
    birkhoffHilbertMetric (symmPSDCone n) ⟨A, isSymm_of_posSemidef hA.posSemidef⟩
        ⟨B, isSymm_of_posSemidef hB.posSemidef⟩ =
      (1 / 2 : ℝ) * Real.log (maxEigenvalue hn hZ / minEigenvalue hn hZ) ∧
    thompsonMetric (symmPSDCone n) ⟨A, isSymm_of_posSemidef hA.posSemidef⟩
        ⟨B, isSymm_of_posSemidef hB.posSemidef⟩ =
      max (Real.log (maxEigenvalue hn hZ)) (-Real.log (minEigenvalue hn hZ)) := by
  dsimp only
  have hM := upperGauge_symmPSDCone_eq_maxEigenvalue hn hA.posSemidef hB
  have hm := lowerGauge_symmPSDCone_eq_minEigenvalue hn hA hB
  have hMyx : upperGauge (symmPSDCone n) ⟨B, isSymm_of_posSemidef hB.posSemidef⟩
      ⟨A, isSymm_of_posSemidef hA.posSemidef⟩ =
      (minEigenvalue hn (normalizedSymmMat_isHermitian (B := B) hA.isHermitian))⁻¹ := by
    have hm_def : lowerGauge (symmPSDCone n) ⟨A, isSymm_of_posSemidef hA.posSemidef⟩
        ⟨B, isSymm_of_posSemidef hB.posSemidef⟩ =
        (upperGauge (symmPSDCone n) ⟨B, isSymm_of_posSemidef hB.posSemidef⟩
          ⟨A, isSymm_of_posSemidef hA.posSemidef⟩)⁻¹ := rfl
    rw [hm_def] at hm
    have hinv := congrArg (·⁻¹) hm
    simpa [inv_inv] using hinv
  have hH : hilbertOrderDistance (symmPSDCone n) ⟨A, isSymm_of_posSemidef hA.posSemidef⟩
      ⟨B, isSymm_of_posSemidef hB.posSemidef⟩ =
      Real.log (maxEigenvalue hn (normalizedSymmMat_isHermitian (B := B) hA.isHermitian) /
        minEigenvalue hn (normalizedSymmMat_isHermitian (B := B) hA.isHermitian)) := by
    rw [hilbertOrderDistance, hM, hMyx, div_eq_mul_inv]
  have hBH : birkhoffHilbertMetric (symmPSDCone n) ⟨A, isSymm_of_posSemidef hA.posSemidef⟩
      ⟨B, isSymm_of_posSemidef hB.posSemidef⟩ =
      (1 / 2 : ℝ) * Real.log (maxEigenvalue hn (normalizedSymmMat_isHermitian (B := B) hA.isHermitian) /
        minEigenvalue hn (normalizedSymmMat_isHermitian (B := B) hA.isHermitian)) := by
    rw [birkhoffHilbertMetric_eq_half_hilbertOrderDistance, hH]
  have hT : thompsonMetric (symmPSDCone n) ⟨A, isSymm_of_posSemidef hA.posSemidef⟩
      ⟨B, isSymm_of_posSemidef hB.posSemidef⟩ =
      max (Real.log (maxEigenvalue hn (normalizedSymmMat_isHermitian (B := B) hA.isHermitian)))
        (-Real.log (minEigenvalue hn (normalizedSymmMat_isHermitian (B := B) hA.isHermitian))) := by
    rw [thompsonMetric, hM, hMyx, Real.log_inv]
  exact ⟨hH, hBH, hT⟩

end SymmetricCone

end InfoGeometry.Erlangen.ThompsonSymmetricConeMetric
