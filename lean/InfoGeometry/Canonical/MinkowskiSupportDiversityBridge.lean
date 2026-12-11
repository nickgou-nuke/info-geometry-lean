/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import Mathlib.Analysis.Convex.Hull
import Mathlib.Tactic
import InfoGeometry.Canonical.RelativisticFMD5Graded
import InfoGeometry.Canonical.ForwardTubeCoherentPacket

set_option autoImplicit false

/-!
# Minkowski-Linear Support Diversities: Euclidean Convex Hulls vs. Lorentzian Obstructions

This module formalizes Minkowski-linear support functionals natively via Mathlib `convexHull`
and `Finset.sup'`, together with the Lorentzian obstructions and Weyl-normalized causal fix:

1. **Euclidean Support Functional, Minkowski-Sum Additivity, & Free Interior Copies:**
   * Support function `supportFn K hK u = sup_{x ∈ K} ⟨u, x⟩` over finite non-empty point sets
     `K ⊂ ℝ^d`;
   * Exact Minkowski-sum linearity `supportFn (minkSum K L) u = supportFn K u + supportFn L u`;
   * Exact native Mathlib `convexHull ℝ K` interior-copy theorem: adding any `y ∈ convexHull ℝ K`
     does not increase `supportFn` in any direction (`supportFn (insert y K) u = supportFn K u`);
   * Quantitative triangle/tripod witnesses: equilateral half-perimeter `3/2 < √3 < 2` and
     tripod ratio `6 / (8/3) = 9/4`.
2. **Lorentzian Support Function, Non-Compactness Obstruction, & Weyl-Normalized Width:**
   * Hyperbolic support function `hyperbolicSupportFn K hK u = sup_{x ∈ K} minkEta u x` obeys
     exact Minkowski-sum additivity and `SO⁺(1,3)` Lorentz covariance;
   * Proves `futureHyperboloid_unbounded`: `ℍ³` is non-compact (`∀ R, ∃ u ∈ ℍ³, R < u₀`), so
     unnormalized cutoffs break exact Lorentz invariance;
   * Proves null-ray degeneracy (`minkEta ![t, t, 0, 0] ![t, t, 0, 0] = 0` for `t ≠ 0`) and the
     proper-time reverse triangle inequality `2 ≤ √(minkEta (u + v) (u + v))` on unit timelike `u, v`;
   * Provides `normalizedCausalWidth`, which is both Minkowski-sum additive and invariant under
     global Weyl weight rescaling `w ↦ c • w` (`c ≠ 0`).
-/

noncomputable section

namespace InfoGeometry.Canonical.MinkowskiSupportDiversityBridge

open scoped BigOperators
open Matrix
open InfoGeometry.Canonical.RelativisticFMD5Graded
open InfoGeometry.Canonical.ForwardTubeCoherentPacket

/-! ## 1. Euclidean Support Function, Minkowski Sums, & Free Interior Copies -/

/-- Standard Euclidean inner product `∑ i, u_i x_i` on `Fin d → ℝ`. -/
def euclidInner {d : ℕ} (u x : Fin d → ℝ) : ℝ :=
  ∑ i : Fin d, u i * x i

/-- Finite Minkowski sum `K + L = { x + y | x ∈ K, y ∈ L }`. -/
def minkSum {d : ℕ} (K L : Finset (Fin d → ℝ)) : Finset (Fin d → ℝ) :=
  (K ×ˢ L).image (fun p => p.1 + p.2)

theorem minkSum_nonempty {d : ℕ} {K L : Finset (Fin d → ℝ)}
    (hK : K.Nonempty) (hL : L.Nonempty) : (minkSum K L).Nonempty :=
  (hK.product hL).image _

/-- Support functional `h_K(u) = max_{x ∈ K} ⟨u, x⟩` on a non-empty finite configuration `K`. -/
def supportFn {d : ℕ} (K : Finset (Fin d → ℝ)) (hK : K.Nonempty) (u : Fin d → ℝ) : ℝ :=
  K.sup' hK (euclidInner u)

private lemma euclidInner_add {d : ℕ} (u x y : Fin d → ℝ) :
    euclidInner u (x + y) = euclidInner u x + euclidInner u y := by
  dsimp [euclidInner]
  simp only [mul_add, Finset.sum_add_distrib]

/-- Minkowski-sum additivity of the support function: `h_{K + L}(u) = h_K(u) + h_L(u)`. -/
theorem supportFn_minkSum {d : ℕ} {K L : Finset (Fin d → ℝ)}
    (hK : K.Nonempty) (hL : L.Nonempty) (u : Fin d → ℝ) :
    supportFn (minkSum K L) (minkSum_nonempty hK hL) u =
      supportFn K hK u + supportFn L hL u := by
  dsimp [supportFn]
  apply le_antisymm
  · refine Finset.sup'_le _ _ fun z hz => ?_
    rcases Finset.mem_image.mp hz with ⟨⟨x, y⟩, hxy, rfl⟩
    rcases Finset.mem_product.mp hxy with ⟨hx, hy⟩
    rw [euclidInner_add]
    exact add_le_add (Finset.le_sup' (euclidInner u) hx) (Finset.le_sup' (euclidInner u) hy)
  · rcases Finset.exists_mem_eq_sup' hK (euclidInner u) with ⟨x₀, hx₀, hx₀eq⟩
    rcases Finset.exists_mem_eq_sup' hL (euclidInner u) with ⟨y₀, hy₀, hy₀eq⟩
    rw [hx₀eq, hy₀eq, ← euclidInner_add]
    refine Finset.le_sup' (euclidInner u) ?_
    exact Finset.mem_image.mpr ⟨⟨x₀, y₀⟩, Finset.mem_product.mpr ⟨hx₀, hy₀⟩, rfl⟩

/-- Every point `y` inside `convexHull ℝ K` satisfies `⟨u, y⟩ ≤ h_K(u)`. -/
theorem euclidInner_le_supportFn_of_mem_convexHull {d : ℕ}
    {K : Finset (Fin d → ℝ)} (hK : K.Nonempty) (u : Fin d → ℝ)
    {y : Fin d → ℝ} (hy : y ∈ convexHull ℝ (K : Set (Fin d → ℝ))) :
    euclidInner u y ≤ supportFn K hK u := by
  let S : Set (Fin d → ℝ) := { z | euclidInner u z ≤ supportFn K hK u }
  have hSub : (K : Set (Fin d → ℝ)) ⊆ S := by
    intro z hz
    exact Finset.le_sup' (euclidInner u) (Finset.mem_coe.mp hz)
  have hConv : Convex ℝ S := by
    intro a ha b hb s t hs ht hst
    change euclidInner u (s • a + t • b) ≤ supportFn K hK u
    have hlin : euclidInner u (s • a + t • b) =
        s * euclidInner u a + t * euclidInner u b := by
      dsimp [euclidInner]
      simp only [mul_add, Finset.sum_add_distrib, mul_left_comm, ← Finset.mul_sum]
    rw [hlin]
    have ha' : euclidInner u a ≤ supportFn K hK u := ha
    have hb' : euclidInner u b ≤ supportFn K hK u := hb
    calc
      s * euclidInner u a + t * euclidInner u b
          ≤ s * supportFn K hK u + t * supportFn K hK u :=
            add_le_add (mul_le_mul_of_nonneg_left ha' hs) (mul_le_mul_of_nonneg_left hb' ht)
      _ = (s + t) * supportFn K hK u := (add_mul s t _).symm
      _ = supportFn K hK u := by rw [hst, one_mul]
  exact convexHull_min hSub hConv hy

/-- Free interior-copy theorem: adding a 4th (or `k`-th) point `y ∈ convexHull ℝ K` leaves
`supportFn` identically unchanged across every direction `u`. -/
theorem supportFn_insert_mem_convexHull {d : ℕ}
    {K : Finset (Fin d → ℝ)} (hK : K.Nonempty) (u : Fin d → ℝ)
    {y : Fin d → ℝ} (hy : y ∈ convexHull ℝ (K : Set (Fin d → ℝ))) :
    supportFn (insert y K) (Finset.insert_nonempty y K) u = supportFn K hK u := by
  dsimp [supportFn]
  apply le_antisymm
  · refine Finset.sup'_le _ _ fun z hz => ?_
    rcases Finset.mem_insert.mp hz with rfl | hzK
    · exact euclidInner_le_supportFn_of_mem_convexHull hK u hy
    · exact Finset.le_sup' (euclidInner u) hzK
  · refine Finset.sup'_le _ _ fun z hz => ?_
    exact Finset.le_sup' (euclidInner u) (Finset.mem_insert_of_mem hz)

/-- Exact quantitative triangle & tripod constants: half-perimeter `3/2 < √3 < 2` and
tripod ratio `6 / (8/3) = 9/4`. -/
theorem equilateral_half_perimeter_lt_steiner :
    (3 / 2 : ℝ) < Real.sqrt 3 ∧ Real.sqrt 3 < 2 := by
  constructor
  · have h1 : ((3 / 2 : ℝ) ^ 2) < 3 := by norm_num
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 3 / 2)]
    exact Real.sqrt_lt_sqrt (by norm_num) h1
  · rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)

theorem tripod_ratio_nine_fourths :
    (6 : ℝ) / (8 / 3 : ℝ) = 9 / 4 := by
  norm_num

/-! ## 2. Lorentzian Support Function, Hyperboloid Non-Compactness, & Weyl Normalization -/

/-- Hyperbolic/Lorentzian support functional `sup_{x ∈ K} η(u, x)` along a future direction `u`. -/
def hyperbolicSupportFn (K : Finset (Fin 4 → ℝ)) (hK : K.Nonempty) (u : Fin 4 → ℝ) : ℝ :=
  K.sup' hK (minkEta u)

private lemma minkEta_add_right (u x y : Fin 4 → ℝ) :
    minkEta u (x + y) = minkEta u x + minkEta u y := by
  dsimp [minkEta]
  ring

theorem hyperbolicSupportFn_minkSum {K L : Finset (Fin 4 → ℝ)}
    (hK : K.Nonempty) (hL : L.Nonempty) (u : Fin 4 → ℝ) :
    hyperbolicSupportFn (minkSum K L) (minkSum_nonempty hK hL) u =
      hyperbolicSupportFn K hK u + hyperbolicSupportFn L hL u := by
  dsimp [hyperbolicSupportFn]
  apply le_antisymm
  · refine Finset.sup'_le _ _ fun z hz => ?_
    rcases Finset.mem_image.mp hz with ⟨⟨x, y⟩, hxy, rfl⟩
    rcases Finset.mem_product.mp hxy with ⟨hx, hy⟩
    rw [minkEta_add_right]
    exact add_le_add (Finset.le_sup' (minkEta u) hx) (Finset.le_sup' (minkEta u) hy)
  · rcases Finset.exists_mem_eq_sup' hK (minkEta u) with ⟨x₀, hx₀, hx₀eq⟩
    rcases Finset.exists_mem_eq_sup' hL (minkEta u) with ⟨y₀, hy₀, hy₀eq⟩
    rw [hx₀eq, hy₀eq, ← minkEta_add_right]
    refine Finset.le_sup' (minkEta u) ?_
    exact Finset.mem_image.mpr ⟨⟨x₀, y₀⟩, Finset.mem_product.mpr ⟨hx₀, hy₀⟩, rfl⟩

/-- Exact `SO⁺(1,3)` covariance of `hyperbolicSupportFn`. -/
theorem hyperbolicSupportFn_lorentz_covariant (Λ : Matrix (Fin 4) (Fin 4) ℝ)
    (hΛ : ∀ a b, minkEta (Λ.mulVec a) (Λ.mulVec b) = minkEta a b)
    {K : Finset (Fin 4 → ℝ)} (hK : K.Nonempty) (u : Fin 4 → ℝ) :
    hyperbolicSupportFn (K.image Λ.mulVec) (hK.image _) (Λ.mulVec u) =
      hyperbolicSupportFn K hK u := by
  dsimp [hyperbolicSupportFn]
  apply le_antisymm
  · refine Finset.sup'_le _ _ fun z hz => ?_
    rcases Finset.mem_image.mp hz with ⟨x, hx, rfl⟩
    rw [hΛ]
    exact Finset.le_sup' (minkEta u) hx
  · refine Finset.sup'_le _ _ fun x hx => ?_
    rw [← hΛ u x]
    exact Finset.le_sup' (minkEta (Λ.mulVec u)) (Finset.mem_image.mpr ⟨x, hx, rfl⟩)

/-- Non-compactness of the unit future hyperboloid `ℍ³`: for any bound `R`, there exist unit
timelike vectors `u ∈ ℍ³` with arbitrarily large `u₀ > R`. Uncompensated rapidity cutoffs
therefore cannot preserve exact `SO⁺(1,3)` invariance. -/
theorem futureHyperboloid_unbounded (R : ℝ) :
    ∃ u : Fin 4 → ℝ, 0 < u 0 ∧ minkEta u u = 1 ∧ R < u 0 := by
  set t : ℝ := max 1 (|R| + 1)
  have ht0 : 1 ≤ t := le_max_left 1 _
  have htR : R < t := by
    have hRle : R ≤ |R| := le_abs_self R
    have hlt : |R| < |R| + 1 := lt_add_one _
    exact lt_of_le_of_lt hRle (lt_of_lt_of_le hlt (le_max_right _ _))
  let s : ℝ := Real.sqrt (t ^ 2 - 1)
  let u : Fin 4 → ℝ := ![t, s, 0, 0]
  refine ⟨u, by dsimp [u]; linarith, ?_, htR⟩
  have hnonneg : 0 ≤ t ^ 2 - 1 := by nlinarith [ht0]
  dsimp [u, minkEta]
  have hsq : s * s = t ^ 2 - 1 := by
    dsimp [s]
    exact Real.mul_self_sqrt hnonneg
  rw [hsq]
  ring

/-- Null-ray degeneracy: distinct points along a light ray (`t ≠ 0`) have zero interval. -/
theorem null_ray_nonzero_zero_interval {t : ℝ} (ht : t ≠ 0) :
    (![t, t, 0, 0] : Fin 4 → ℝ) ≠ 0 ∧ minkEta ![t, t, 0, 0] ![t, t, 0, 0] = 0 := by
  refine ⟨?_, ?_⟩
  · intro h
    have h0 := congrArg (fun v : Fin 4 → ℝ => v 0) h
    exact ht h0
  · dsimp [minkEta]; ring

/-- Proper-time reverse triangle inequality for unit future-timelike vectors: `2 ≤ √(η(u+v, u+v))`. -/
theorem timelike_reverse_triangle_unit {u v : Fin 4 → ℝ}
    (hu0 : 0 < u 0) (hu : minkEta u u = 1)
    (hv0 : 0 < v 0) (hv : minkEta v v = 1) :
    2 ≤ Real.sqrt (minkEta (u + v) (u + v)) := by
  have huv : 1 ≤ minkEta u v := by
    have h := upperTube_pairing_ge (p := u) (y := v)
      ⟨one_pos, hu0, by rw [hu]; norm_num⟩ ⟨hv0, by rw [hv]; norm_num⟩
    simpa [hv] using h
  have hnorm : 4 ≤ minkEta (u + v) (u + v) := by
    have hexpand : minkEta (u + v) (u + v) = minkEta u u + 2 * minkEta u v + minkEta v v := by
      dsimp [minkEta]; ring
    linarith [hu, hv, huv, hexpand]
  rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]
  exact Real.sqrt_le_sqrt (by norm_num; linarith)

/-- Weyl-normalized discrete causal mean width over any weighted family of future directions. -/
def normalizedCausalWidth {m : ℕ} (w : Fin m → ℝ) (dirs : Fin m → Fin 4 → ℝ)
    (K : Finset (Fin 4 → ℝ)) (hK : K.Nonempty) : ℝ :=
  (∑ j : Fin m, w j * hyperbolicSupportFn K hK (dirs j)) / (∑ j : Fin m, w j)

theorem normalizedCausalWidth_minkSum {m : ℕ} (w : Fin m → ℝ) (dirs : Fin m → Fin 4 → ℝ)
    {K L : Finset (Fin 4 → ℝ)} (hK : K.Nonempty) (hL : L.Nonempty) :
    normalizedCausalWidth w dirs (minkSum K L) (minkSum_nonempty hK hL) =
      normalizedCausalWidth w dirs K hK + normalizedCausalWidth w dirs L hL := by
  dsimp [normalizedCausalWidth]
  simp_rw [hyperbolicSupportFn_minkSum hK hL, mul_add, Finset.sum_add_distrib, add_div]

/-- Exact Weyl weight normalization invariance: scaling `w ↦ c • w` (`c ≠ 0`) cancels the
partition normalizer identically. -/
theorem normalizedCausalWidth_weyl_scale_invariant {m : ℕ} {c : ℝ} (hc : c ≠ 0)
    (w : Fin m → ℝ) (dirs : Fin m → Fin 4 → ℝ) (K : Finset (Fin 4 → ℝ)) (hK : K.Nonempty) :
    normalizedCausalWidth (fun j => c * w j) dirs K hK = normalizedCausalWidth w dirs K hK := by
  dsimp [normalizedCausalWidth]
  simp_rw [mul_assoc, ← Finset.mul_sum]
  exact mul_div_mul_left _ _ hc

end InfoGeometry.Canonical.MinkowskiSupportDiversityBridge
