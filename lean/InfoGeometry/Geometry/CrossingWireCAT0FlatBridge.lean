/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import OAI.LinearAlgebra.SpectralBooks.Crossing
import OAI.LinearAlgebra.SpectralBooks.SquaredDistance
import OAI.LinearAlgebra.SpectralBooks.FacetCube
import InfoGeometry.Geometry.PlanarMeanWidth
import InfoGeometry.Spectral.ConformalCutPrice
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Convex.Strong

/-!
# Crossing Wires, CAT(0) Nonpositive Curvature, and Euclidean Flat Bridge

Formalizes the native `InfoGeometry.Geometry` CAT(0) nonpositive-curvature interface,
Euclidean flats in all finite dimensions `EuclideanSpace ℝ (Fin D)`, crossing-wire circle
rate trade-offs (`√(2 ± σ)` and `√(5 ± σ)`), and bridges onto:
- `OAI.LinearAlgebra.SpectralBooks.SquaredDistance.convexOn_sq_distance_sub_norm_sq`
- `OAI.LinearAlgebra.SpectralBooks.FacetCube.coordinateCube`
- `OAI.LinearAlgebra.SpectralBooks.Crossing.network_cost_le`
- `InfoGeometry.Spectral.ConformalCutPrice.pointTensor_twoSitePrice`
- `InfoGeometry.Geometry.PlanarMeanWidth.meanWidth_pair_eq_abs_length`
-/

noncomputable section

namespace InfoGeometry.Geometry.CrossingWireCAT0FlatBridge

open Set
open scoped BigOperators RealInnerProductSpace
open OAI.LinearAlgebra.SpectralBooks
open InfoGeometry.Geometry.PlanarMeanWidth
open InfoGeometry.Spectral.MatrixCutPrice
open InfoGeometry.Spectral.ConformalCutPrice
open InfoGeometry.Clifford.RealConformalIncidence
open HestenesCl14

/-! ## 1. Native CAT(0), Four-Point Inequality, and Euclidean Flats in All Dimensions -/

/-- Native geodesic CAT(0) condition on a metric space `X`: existence of constant-speed
geodesics `γ x y t` satisfying the Bruhat–Tits CN squared-distance convexity inequality. -/
def IsCAT0 (X : Type*) [MetricSpace X] : Prop :=
  ∃ γ : X → X → ℝ → X,
    (∀ x y, γ x y 0 = x ∧ γ x y 1 = y) ∧
    (∀ x y s t, s ∈ Icc (0 : ℝ) 1 → t ∈ Icc (0 : ℝ) 1 →
      dist (γ x y s) (γ x y t) = |s - t| * dist x y) ∧
    (∀ a b q t, t ∈ Icc (0 : ℝ) 1 →
      dist (γ a b t) q ^ 2 ≤
        (1 - t) * dist a q ^ 2 + t * dist b q ^ 2 - t * (1 - t) * dist a b ^ 2)

/-- Reshetnyak / CAT(0) four-point quadrilateral inequality on a metric space `X`. -/
def IsCAT0FourPoint (X : Type*) [MetricSpace X] : Prop :=
  ∀ a b c d : X,
    dist a c ^ 2 + dist b d ^ 2 ≤
      dist a b ^ 2 + dist b c ^ 2 + dist c d ^ 2 + dist d a ^ 2

/-- Geodesic CAT(0) implies the four-point quadrilateral inequality via the diagonal midpoint. -/
theorem isCAT0FourPoint_of_isCAT0 {X : Type*} [MetricSpace X] (hX : IsCAT0 X) :
    IsCAT0FourPoint X := by
  obtain ⟨γ, _, _, hγ⟩ := hX
  intro a b c d
  have hb := hγ a c b (1 / 2) (by norm_num)
  have hd := hγ a c d (1 / 2) (by norm_num)
  have htri : dist b d ≤ dist b (γ a c (1 / 2)) + dist (γ a c (1 / 2)) d :=
    dist_triangle b (γ a c (1 / 2)) d
  have hsq : dist b d ^ 2 ≤
      (dist b (γ a c (1 / 2)) + dist (γ a c (1 / 2)) d) ^ 2 :=
    (sq_le_sq₀ dist_nonneg (add_nonneg dist_nonneg dist_nonneg)).mpr htri
  have hdiff := sq_nonneg (dist b (γ a c (1 / 2)) - dist (γ a c (1 / 2)) d)
  rw [dist_comm c b] at hb
  rw [dist_comm a d] at hd
  rw [dist_comm b (γ a c (1 / 2))] at hsq hdiff
  nlinarith

/-- Exact Euclidean squared-distance identity along `AffineMap.lineMap` in any real inner
product space, for every parameter `t : ℝ`. -/
theorem euclidean_lineMap_dist_sq {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (a v w : E) (t : ℝ) :
    dist (AffineMap.lineMap a v t) w ^ 2 =
      (1 - t) * dist a w ^ 2 + t * dist v w ^ 2 - t * (1 - t) * dist a v ^ 2 := by
  simp only [dist_eq_norm, AffineMap.lineMap_apply_module]
  rw [show (1 - t) • a + t • v - w = (1 - t) • (a - w) + t • (v - w) by module,
    show a - v = (a - w) - (v - w) by abel,
    norm_add_sq_real, norm_sub_sq_real (a - w),
    norm_smul, norm_smul, mul_pow, mul_pow, real_inner_smul_left, real_inner_smul_right,
    Real.norm_eq_abs, Real.norm_eq_abs, sq_abs, sq_abs]
  ring

/-- Every real inner product space satisfies `IsCAT0` via `AffineMap.lineMap`. -/
theorem euclidean_isCAT0 (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E] :
    IsCAT0 E := by
  refine ⟨fun a b t => AffineMap.lineMap a b t, ?_, ?_, ?_⟩
  · intro x y
    exact ⟨AffineMap.lineMap_apply_zero x y, AffineMap.lineMap_apply_one x y⟩
  · intro x y s t _ _
    rw [dist_eq_norm]
    have hdiff : AffineMap.lineMap x y s - AffineMap.lineMap x y t = (s - t) • (y - x) := by
      simp only [AffineMap.lineMap_apply_module]
      module
    rw [hdiff, norm_smul, Real.norm_eq_abs, dist_comm x y, dist_eq_norm]
  · intro a b q t _
    exact (euclidean_lineMap_dist_sq a b q t).le

/-- Every real inner product space satisfies the CAT(0) four-point inequality. -/
theorem euclidean_isCAT0FourPoint (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E] :
    IsCAT0FourPoint E :=
  isCAT0FourPoint_of_isCAT0 (euclidean_isCAT0 E)

/-- `EuclideanSpace ℝ (Fin D)` is CAT(0) in every dimension `D : ℕ`. -/
theorem euclideanSpace_isCAT0 (D : ℕ) : IsCAT0 (EuclideanSpace ℝ (Fin D)) :=
  euclidean_isCAT0 (EuclideanSpace ℝ (Fin D))

/-- `EuclideanSpace ℝ (Fin D)` satisfies the CAT(0) four-point inequality in every dimension `D : ℕ`. -/
theorem euclideanSpace_isCAT0FourPoint (D : ℕ) :
    IsCAT0FourPoint (EuclideanSpace ℝ (Fin D)) :=
  euclidean_isCAT0FourPoint (EuclideanSpace ℝ (Fin D))

/-! ## 2. CAT(0) Isometric Patches, `SquaredDistance`, and `FacetCube.coordinateCube` -/

/-- Complementary-fraction geodesic characterization in any `IsCAT0` space. -/
theorem isCAT0_eq_fraction_point {X : Type*} [MetricSpace X]
    {γ : X → X → ℝ → X}
    (hγ : ∀ a b q t, t ∈ Icc (0 : ℝ) 1 →
      dist (γ a b t) q ^ 2 ≤
        (1 - t) * dist a q ^ 2 + t * dist b q ^ 2 - t * (1 - t) * dist a b ^ 2)
    {a b q : X} {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1)
    (ha : dist a q = t * dist a b) (hb : dist b q = (1 - t) * dist a b) :
    γ a b t = q := by
  have h := hγ a b q t ht
  rw [ha, hb] at h
  ring_nf at h
  exact dist_eq_zero.mp (by nlinarith [dist_nonneg (x := γ a b t) (y := q)])

/-- On a convex isometric Euclidean patch in an `IsCAT0` space, squared distance to any ambient
point `q : X` is strongly convex with parameter `2`. -/
theorem isCAT0_patch_strongConvexOn_dist_sq {E X : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [MetricSpace X]
    (hX : IsCAT0 X) {C : Set E} (hc : Convex ℝ C) {f : E → X}
    (hf : ∀ x ∈ C, ∀ y ∈ C, dist (f x) (f y) = dist x y) (q : X) :
    StrongConvexOn C 2 (fun v => dist (f v) q ^ 2) := by
  obtain ⟨γ, _, _, hγ⟩ := hX
  refine ⟨hc, ?_⟩
  intro x hx y hy a b ha hb hab
  have ht : b ∈ Icc (0 : ℝ) 1 := ⟨hb, by linarith⟩
  have hline : a • x + b • y = AffineMap.lineMap x y b := by
    rw [AffineMap.lineMap_apply_module, show (1 : ℝ) - b = a by linarith]
  have hz : AffineMap.lineMap x y b ∈ C := by
    rw [← hline]
    exact hc hx hy ha hb hab
  have hfrac : γ (f x) (f y) b = f (AffineMap.lineMap x y b) := by
    apply isCAT0_eq_fraction_point hγ ht
    · rw [hf x hx _ hz, hf x hx _ hy, dist_left_lineMap, Real.norm_eq_abs, abs_of_nonneg ht.1]
    · rw [hf y hy _ hz, hf x hx _ hy, dist_right_lineMap, Real.norm_eq_abs,
        abs_of_nonneg (sub_nonneg.mpr ht.2)]
  have h := hγ (f x) (f y) q b ht
  rw [hfrac, ← hline, hf x hx y hy, dist_eq_norm] at h
  have h1 : (1 : ℝ) - b = a := by linarith
  rw [h1] at h
  simpa [smul_eq_mul, mul_comm b a] using h

/-- Bridge to `OAI.LinearAlgebra.SpectralBooks.convexOn_sq_distance_sub_norm_sq`:
on any convex isometric Euclidean patch in an `IsCAT0` space, subtracting `‖v - p‖ ^ 2`
from `dist (f v) q ^ 2` yields a convex function on `C` for every origin `p`. -/
theorem isCAT0_patch_convexOn_sq_distance_sub_norm_sq {E X : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MetricSpace X]
    (hX : IsCAT0 X) {C : Set E} (hc : Convex ℝ C) {f : E → X}
    (hf : ∀ x ∈ C, ∀ y ∈ C, dist (f x) (f y) = dist x y) (q : X) (p : E) :
    ConvexOn ℝ C (fun v => dist (f v) q ^ 2 - ‖v - p‖ ^ 2) :=
  convexOn_sq_distance_sub_norm_sq (isCAT0_patch_strongConvexOn_dist_sq hX hc hf q) p

/-- Convexity of `OAI.LinearAlgebra.SpectralBooks.coordinateCube` in `EuclideanSpace ℝ (Fin D)`. -/
theorem convex_coordinateCube (D : ℕ) (a : ℝ) :
    Convex ℝ (coordinateCube (Fin D) a) := by
  intro x hx y hy c d hc hd hcd j
  change c * x j + d * y j ∈ Icc (-a) a
  have hxj := hx j
  have hyj := hy j
  have hsum : c * (-a) + d * (-a) = -a := by rw [← add_mul, hcd, one_mul]
  have hsum' : c * a + d * a = a := by rw [← add_mul, hcd, one_mul]
  constructor
  · linarith [mul_le_mul_of_nonneg_left hxj.1 hc, mul_le_mul_of_nonneg_left hyj.1 hd]
  · linarith [mul_le_mul_of_nonneg_left hxj.2 hc, mul_le_mul_of_nonneg_left hyj.2 hd]

/-- On the unit coordinate cube `coordinateCube (Fin D) 1` inside the compact doubled cube
`coordinateCube (Fin D) 2`, any CAT(0) isometric chart satisfies the `SquaredDistance`
convexity law and compactness/interior inclusion from `FacetCube`. -/
theorem isCAT0_coordinateCube_one_bridge {X : Type*} [MetricSpace X]
    (hX : IsCAT0 X) (D : ℕ) {f : EuclideanSpace ℝ (Fin D) → X}
    (hf : ∀ x ∈ coordinateCube (Fin D) 2, ∀ y ∈ coordinateCube (Fin D) 2,
      dist (f x) (f y) = dist x y) (q : X) (p : EuclideanSpace ℝ (Fin D)) :
    IsCompact (coordinateCube (Fin D) 1) ∧
      coordinateCube (Fin D) 1 ⊆ interior (coordinateCube (Fin D) 2) ∧
      ConvexOn ℝ (coordinateCube (Fin D) 1) (fun v => dist (f v) q ^ 2 - ‖v - p‖ ^ 2) := by
  have hsub : coordinateCube (Fin D) 1 ⊆ interior (coordinateCube (Fin D) 2) :=
    coordinateCube_one_subset_interior_two
  have hsub2 : coordinateCube (Fin D) 1 ⊆ coordinateCube (Fin D) 2 :=
    hsub.trans interior_subset
  refine ⟨isCompact_coordinateCube 1, hsub, ?_⟩
  exact isCAT0_patch_convexOn_sq_distance_sub_norm_sq hX
    (convex_coordinateCube D 1)
    (fun x hx y hy => hf x (hsub2 hx) y (hsub2 hy)) q p

/-! ## 3. Crossing-Wire Circle Rate Trade-off Theorems -/

/-- General symmetric crossing-wire circle rate inequality:
`√(r + σ) + √(r - σ) ≤ 2 * √r` for `|σ| ≤ r`, with strict inequality whenever `0 < r` and `σ ≠ 0`. -/
theorem crossing_circle_rate_tradeoff {r σ : ℝ} (hr : 0 < r) (hσ : |σ| ≤ r) :
    Real.sqrt (r + σ) + Real.sqrt (r - σ) ≤ 2 * Real.sqrt r ∧
      (σ ≠ 0 → Real.sqrt (r + σ) + Real.sqrt (r - σ) < 2 * Real.sqrt r) := by
  have h_abs := abs_le.mp hσ
  have hplus : 0 ≤ r + σ := by linarith [h_abs.1]
  have hminus : 0 ≤ r - σ := by linarith [h_abs.2]
  have hprod : (r + σ) * (r - σ) = r ^ 2 - σ ^ 2 := by ring
  have hsq_sum : (Real.sqrt (r + σ) + Real.sqrt (r - σ)) ^ 2 =
      2 * r + 2 * Real.sqrt (r ^ 2 - σ ^ 2) := by
    rw [add_sq, Real.sq_sqrt hplus, Real.sq_sqrt hminus, mul_assoc, ← Real.sqrt_mul hplus, hprod]
    ring
  have hsq_rhs : (2 * Real.sqrt r) ^ 2 = 4 * r := by
    rw [mul_pow, Real.sq_sqrt hr.le]
    ring
  have hsqrt_le : Real.sqrt (r ^ 2 - σ ^ 2) ≤ r := by
    calc
      Real.sqrt (r ^ 2 - σ ^ 2) ≤ Real.sqrt (r ^ 2) :=
        Real.sqrt_le_sqrt (by linarith [sq_nonneg σ])
      _ = r := Real.sqrt_sq hr.le
  have hle : Real.sqrt (r + σ) + Real.sqrt (r - σ) ≤ 2 * Real.sqrt r := by
    refine le_of_sq_le_sq ?_ (by positivity)
    linarith [hsq_sum, hsq_rhs, hsqrt_le]
  refine ⟨hle, fun hne => ?_⟩
  have hσ_pos : 0 < σ ^ 2 := sq_pos_of_ne_zero hne
  have hsqrt_lt : Real.sqrt (r ^ 2 - σ ^ 2) < r := by
    calc
      Real.sqrt (r ^ 2 - σ ^ 2) < Real.sqrt (r ^ 2) :=
        Real.sqrt_lt_sqrt (mul_nonneg hplus hminus |>.trans_eq hprod) (by linarith)
      _ = r := Real.sqrt_sq hr.le
  have hsq_lt : (Real.sqrt (r + σ) + Real.sqrt (r - σ)) ^ 2 < (2 * Real.sqrt r) ^ 2 := by
    linarith [hsq_sum, hsq_rhs, hsqrt_lt]
  exact lt_of_pow_lt_pow_left₀ 2 (by positivity) hsq_lt

/-- Crossing-wire `√(2 ± σ)` circle rate trade-off:
`√(2 + σ) + √(2 - σ) ≤ 2√2`, with strict `<` when `σ ≠ 0`. -/
theorem crossing_circle_rate_two_tradeoff (σ : ℝ) (hσ : |σ| ≤ 2) :
    Real.sqrt (2 + σ) + Real.sqrt (2 - σ) ≤ 2 * Real.sqrt 2 ∧
      (σ ≠ 0 → Real.sqrt (2 + σ) + Real.sqrt (2 - σ) < 2 * Real.sqrt 2) :=
  crossing_circle_rate_tradeoff (by norm_num) hσ

/-- Crossing-wire `√(5 ± σ)` circle rate trade-off:
`√(5 + σ) + √(5 - σ) ≤ 2√5`, with strict `<` when `σ ≠ 0`. -/
theorem crossing_circle_rate_five_tradeoff (σ : ℝ) (hσ : |σ| ≤ 5) :
    Real.sqrt (5 + σ) + Real.sqrt (5 - σ) ≤ 2 * Real.sqrt 5 ∧
      (σ ≠ 0 → Real.sqrt (5 + σ) + Real.sqrt (5 - σ) < 2 * Real.sqrt 5) :=
  crossing_circle_rate_tradeoff (by norm_num) hσ

/-! ## 4. Bridge to `Crossing.network_cost_le`, `ConformalCutPrice`, and `PlanarMeanWidth` -/

/-- Exact two-site conformal cut price along any affine segment `AffineMap.lineMap a v t`
in `EuclideanSpace ℝ (Fin D)`. -/
theorem pointTensor_twoSitePrice_lineMap (D : ℕ)
    (a v b : EuclideanSpace ℝ (Fin D)) (t : ℝ) (x : V14) :
    twoSitePrice (AffineMap.lineMap a v t) b (actionMatrix x) =
      4 * dist (AffineMap.lineMap a v t) b :=
  pointTensor_twoSitePrice (AffineMap.lineMap a v t) b x

/-- Exact squared-price CAT(0) flat identity for `pointTensor_twoSitePrice` along any
affine segment `AffineMap.lineMap a v t` in `EuclideanSpace ℝ (Fin D)`. -/
theorem pointTensor_twoSitePrice_lineMap_sq (D : ℕ)
    (a v b : EuclideanSpace ℝ (Fin D)) (t : ℝ) (x : V14) :
    twoSitePrice (AffineMap.lineMap a v t) b (actionMatrix x) ^ 2 =
      (1 - t) * twoSitePrice a b (actionMatrix x) ^ 2 +
        t * twoSitePrice v b (actionMatrix x) ^ 2 -
        t * (1 - t) * twoSitePrice a v (actionMatrix x) ^ 2 := by
  rw [pointTensor_twoSitePrice, pointTensor_twoSitePrice,
    pointTensor_twoSitePrice, pointTensor_twoSitePrice]
  have hsq := euclidean_lineMap_dist_sq a v b t
  calc
    (4 * dist (AffineMap.lineMap a v t) b) ^ 2
        = 16 * dist (AffineMap.lineMap a v t) b ^ 2 := by ring
    _ = 16 * ((1 - t) * dist a b ^ 2 + t * dist v b ^ 2 - t * (1 - t) * dist a v ^ 2) := by
        rw [hsq]
    _ = (1 - t) * (4 * dist a b) ^ 2 + t * (4 * dist v b) ^ 2 -
          t * (1 - t) * (4 * dist a v) ^ 2 := by ring

/-- Bridge `OAI.LinearAlgebra.SpectralBooks.Crossing.network_cost_le` with
`ConformalCutPrice.pointTensor_twoSitePrice` in `EuclideanSpace ℝ (Fin D)` for all `D : ℕ`. -/
theorem crossing_pointTensor_network_cost_le {E : Type*} {D j : ℕ} {bound : ℝ}
    (x : V14) (wires : E → Crossing.Wire (EuclideanSpace ℝ (Fin D)))
    (h : ∀ l, Crossing.wireCost
      (fun u v => twoSitePrice u v (actionMatrix x)) (wires l) ≤ bound)
    (w : Fin j → E) :
    ∑ t, ((wires (w t)).width : ℝ) * (4 * dist (wires (w t)).left (wires (w t)).right) ≤
      bound * j := by
  have hcost := Crossing.network_cost_le
    (fun u v => twoSitePrice u v (actionMatrix x)) wires h w
  simpa only [Crossing.wireCost, pointTensor_twoSitePrice] using hcost

/-- Along a CAT(0) / Euclidean flat segment `AffineMap.lineMap a v`, a word of crossing wires
with endpoints on the segment and bounded `pointTensor_twoSitePrice` cost satisfies the
linearized segment-distance network cost bound. -/
theorem crossing_pointTensor_segment_network_cost_le {D j : ℕ} {bound : ℝ}
    (a v : EuclideanSpace ℝ (Fin D)) (x : V14)
    (s t : Fin j → ℝ) (hwidth : Fin j → ℕ)
    (h : ∀ k, (hwidth k : ℝ) * (4 * |s k - t k| * dist a v) ≤ bound) :
    ∑ k : Fin j, (hwidth k : ℝ) *
      twoSitePrice (AffineMap.lineMap a v (s k)) (AffineMap.lineMap a v (t k))
        (actionMatrix x) ≤ bound * j := by
  have hdist : ∀ k, dist (AffineMap.lineMap a v (s k)) (AffineMap.lineMap a v (t k)) =
      |s k - t k| * dist a v := by
    intro k
    rw [dist_eq_norm, show AffineMap.lineMap a v (s k) - AffineMap.lineMap a v (t k) =
      (s k - t k) • (v - a) by simp [AffineMap.lineMap_apply_module]; module,
      norm_smul, Real.norm_eq_abs, dist_comm a v, dist_eq_norm]
  have hterm : ∀ k : Fin j, (hwidth k : ℝ) *
      twoSitePrice (AffineMap.lineMap a v (s k)) (AffineMap.lineMap a v (t k))
        (actionMatrix x) ≤ bound := by
    intro k
    rw [pointTensor_twoSitePrice, hdist k]
    simpa [mul_assoc] using h k
  simpa [mul_comm] using Finset.sum_le_sum (s := Finset.univ) (fun k _ => hterm k)

private lemma euclideanSpace_two_dist_unitDir (x₀ : Fin 2 → ℝ) (D α : ℝ) :
    dist (WithLp.toLp 2 x₀) (WithLp.toLp 2 (x₀ + D • unitDir α)) = |D| := by
  rw [dist_eq_norm]
  have hsub : WithLp.toLp 2 x₀ - WithLp.toLp 2 (x₀ + D • unitDir α) =
      WithLp.toLp 2 (-(D • unitDir α)) := by
    ext i
    simp
  rw [hsub]
  have hsq : ‖WithLp.toLp 2 (-(D • unitDir α))‖ ^ 2 = |D| ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    simp only [Fin.sum_univ_two, Pi.neg_apply, Pi.smul_apply, smul_eq_mul,
      Real.norm_eq_abs, sq_abs, neg_sq, unitDir, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one]
    calc
      (D * Real.cos α) ^ 2 + (D * Real.sin α) ^ 2
          = D ^ 2 * (Real.cos α ^ 2 + Real.sin α ^ 2) := by ring
      _ = D ^ 2 := by rw [Real.cos_sq_add_sin_sq, mul_one]
  exact (sq_eq_sq₀ (norm_nonneg _) (abs_nonneg D)).mp hsq

/-- Along any segment `{x₀, x₀ + D • unitDir α}` in `Fin 2 → ℝ`, the Euclidean-embedded
`ConformalCutPrice.pointTensor_twoSitePrice` equals `4` times `PlanarMeanWidth.meanWidth`. -/
theorem pointTensor_twoSitePrice_euclideanSpace_two_unitDir
    (x₀ : Fin 2 → ℝ) (D α : ℝ) (x : V14) :
    twoSitePrice (WithLp.toLp 2 x₀) (WithLp.toLp 2 (x₀ + D • unitDir α)) (actionMatrix x) =
      4 * PlanarMeanWidth.meanWidth {x₀, x₀ + D • unitDir α}
        (Finset.insert_nonempty x₀ {x₀ + D • unitDir α}) := by
  rw [pointTensor_twoSitePrice, euclideanSpace_two_dist_unitDir, meanWidth_pair_eq_abs_length]

/-- For arbitrary pairs `a b : Fin 2 → ℝ`, the Euclidean-embedded `pointTensor_twoSitePrice`
equals `4 * PlanarMeanWidth.meanWidth {a, b} _`. -/
theorem pointTensor_twoSitePrice_euclideanSpace_two_eq_meanWidth
    (a b : Fin 2 → ℝ) (x : V14) :
    twoSitePrice (WithLp.toLp 2 a) (WithLp.toLp 2 b) (actionMatrix x) =
      4 * PlanarMeanWidth.meanWidth {a, b} (Finset.insert_nonempty a {b}) := by
  by_cases hab : b = a
  · subst b
    rw [pointTensor_twoSitePrice, dist_self, mul_zero]
    have hset : ({a, a} : Finset (Fin 2 → ℝ)) = {a} := by simp
    simp_rw [hset]
    rw [meanWidth_singleton_eq_zero, mul_zero]
  · let v : Fin 2 → ℝ := b - a
    let w : ℂ := ⟨v 0, v 1⟩
    have hw_ne : w ≠ 0 := by
      intro hw0
      apply hab
      ext i
      fin_cases i
      · have h0 : v 0 = 0 := congrArg Complex.re hw0
        exact sub_eq_zero.mp h0
      · have h1 : v 1 = 0 := congrArg Complex.im hw0
        exact sub_eq_zero.mp h1
    have hr_pos : 0 < ‖w‖ := norm_pos_iff.mpr hw_ne
    have hv_unit : v = ‖w‖ • unitDir w.arg := by
      ext i
      fin_cases i
      · change v 0 = ‖w‖ * Real.cos w.arg
        rw [Complex.cos_arg hw_ne]
        change v 0 = ‖w‖ * (v 0 / ‖w‖)
        field_simp [hr_pos.ne']
      · change v 1 = ‖w‖ * Real.sin w.arg
        rw [Complex.sin_arg w]
        change v 1 = ‖w‖ * (v 1 / ‖w‖)
        field_simp [hr_pos.ne']
    have hb_eq : b = a + ‖w‖ • unitDir w.arg := by
      rw [← hv_unit]
      dsimp [v]
      abel
    rw [hb_eq]
    exact pointTensor_twoSitePrice_euclideanSpace_two_unitDir a ‖w‖ w.arg x

/-- Bridge `Crossing.network_cost_le` with `PlanarMeanWidth.meanWidth` and
`ConformalCutPrice.pointTensor_twoSitePrice` for crossing-wire networks in `Fin 2 → ℝ`. -/
theorem crossing_pointTensor_planarMeanWidth_network_cost_le {E : Type*} {j : ℕ} {bound : ℝ}
    (x : V14) (wires : E → Crossing.Wire (Fin 2 → ℝ))
    (h : ∀ l, ((wires l).width : ℝ) *
      (4 * PlanarMeanWidth.meanWidth {(wires l).left, (wires l).right}
        (Finset.insert_nonempty _ _)) ≤ bound)
    (w : Fin j → E) :
    ∑ t, ((wires (w t)).width : ℝ) *
      (4 * PlanarMeanWidth.meanWidth {(wires (w t)).left, (wires (w t)).right}
        (Finset.insert_nonempty _ _)) ≤ bound * j := by
  let wiresLp : E → Crossing.Wire (EuclideanSpace ℝ (Fin 2)) := fun l =>
    { left := WithLp.toLp 2 (wires l).left
      right := WithLp.toLp 2 (wires l).right
      distinct := fun heq => (wires l).distinct (congrArg WithLp.ofLp heq)
      width := (wires l).width }
  have hLp : ∀ l, Crossing.wireCost
      (fun u v => twoSitePrice u v (actionMatrix x)) (wiresLp l) ≤ bound := by
    intro l
    change ((wires l).width : ℝ) *
      twoSitePrice (WithLp.toLp 2 (wires l).left) (WithLp.toLp 2 (wires l).right)
        (actionMatrix x) ≤ bound
    rw [pointTensor_twoSitePrice_euclideanSpace_two_eq_meanWidth]
    exact h l
  have hcost := Crossing.network_cost_le
    (fun u v => twoSitePrice u v (actionMatrix x)) wiresLp hLp w
  refine hcost.trans_eq' ?_
  refine Finset.sum_congr rfl fun t _ => ?_
  change ((wires (w t)).width : ℝ) *
      twoSitePrice (WithLp.toLp 2 (wires (w t)).left)
        (WithLp.toLp 2 (wires (w t)).right) (actionMatrix x) =
    ((wires (w t)).width : ℝ) *
      (4 * PlanarMeanWidth.meanWidth {(wires (w t)).left, (wires (w t)).right}
        (Finset.insert_nonempty _ _))
  rw [pointTensor_twoSitePrice_euclideanSpace_two_eq_meanWidth]

end InfoGeometry.Geometry.CrossingWireCAT0FlatBridge
