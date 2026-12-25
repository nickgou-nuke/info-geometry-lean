/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Analysis.Convex.Hull
import Mathlib.Analysis.Convex.Topology
import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Topology.Order.Lattice

/-!
# Planar Mean Width, Calibration & Shared-Label Information Cost

Constructs the support function, directional width, normalized planar mean width `W(K)`, and
shared-label information cost `C(K, n) = W(K) * logb 2 n` for nonempty finite subsets
`K : Finset (Fin 2 → ℝ)` using an explicit Euclidean dot product `planarDot`.

Main results:
- Continuity and interval integrability of directional support and width over `[0, π]`.
- Nonnegativity, monotonicity, translation invariance, singleton vanishing, and Minkowski additivity.
- Free interior copies: `z ∈ convexHull ℝ (K : Set (Fin 2 → ℝ)) → C (insert z K) n = C K n`.
- Two-sided strict exterior growth for any separating direction `θ ∈ [0, π]` in `± u_θ`.
- Segment calibration `∫ θ in 0..π, |cos (θ - α)| = 2` and `W({x, x + D • u_α}) = |D|`.
- Triangle identity, equilateral triangle (`3 * |a| / 2`), square (`2 * a`), and
  `sharedInfoCost_equilateral_four_eight : sharedInfoCost (equilateralConfig 4) _ 8 = 18`.
-/

noncomputable section

namespace InfoGeometry.Geometry.PlanarMeanWidth

open scoped Pointwise

/-- `[kernel_verified]`: Explicit Euclidean inner product on `Fin 2 → ℝ`. -/
def planarDot (u x : Fin 2 → ℝ) : ℝ := u 0 * x 0 + u 1 * x 1

/-- `[kernel_verified]`: Squared Euclidean norm on `Fin 2 → ℝ`. -/
def planarNormSq (x : Fin 2 → ℝ) : ℝ := planarDot x x

/-- `[kernel_verified]`: Unit direction vector `(cos θ, sin θ)` in `Fin 2 → ℝ`. -/
def unitDir (θ : ℝ) : Fin 2 → ℝ := ![Real.cos θ, Real.sin θ]

lemma unitDir_zero_eq : unitDir 0 = ![1, 0] := by
  ext i
  fin_cases i <;> simp [unitDir]

lemma unitDir_dot_unitDir_sub (θ α : ℝ) :
    planarDot (unitDir θ) (unitDir α) = Real.cos (θ - α) := by
  simp [planarDot, unitDir, Real.cos_sub]

lemma planarDot_add_left (u v x : Fin 2 → ℝ) :
    planarDot (u + v) x = planarDot u x + planarDot v x := by
  simp [planarDot]; ring

lemma planarDot_add_right (u x y : Fin 2 → ℝ) :
    planarDot u (x + y) = planarDot u x + planarDot u y := by
  simp [planarDot]; ring

lemma planarDot_neg_left (u x : Fin 2 → ℝ) :
    planarDot (-u) x = -planarDot u x := by
  simp [planarDot]; ring

lemma planarDot_smul_right (u : Fin 2 → ℝ) (c : ℝ) (x : Fin 2 → ℝ) :
    planarDot u (c • x) = c * planarDot u x := by
  simp [planarDot]; ring

lemma planarNormSq_smul_unitDir (D α : ℝ) :
    planarNormSq (D • unitDir α) = D ^ 2 := by
  simp only [planarNormSq, planarDot, Pi.smul_apply, smul_eq_mul, unitDir, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_fin_one]
  calc
    (D * Real.cos α) * (D * Real.cos α) + (D * Real.sin α) * (D * Real.sin α)
        = D ^ 2 * (Real.cos α ^ 2 + Real.sin α ^ 2) := by ring
    _ = D ^ 2 := by rw [Real.cos_sq_add_sin_sq, mul_one]

/-- `[kernel_verified]`: Finite support function `h_K(u) = max_{x ∈ K} ⟨u, x⟩`. -/
def supportFun (K : Finset (Fin 2 → ℝ)) (hK : K.Nonempty) (u : Fin 2 → ℝ) : ℝ :=
  K.sup' hK (fun x => planarDot u x)

/-- `[kernel_verified]`: Directional width `w_K(u) = h_K(u) + h_K(-u)`. -/
def dirWidth (K : Finset (Fin 2 → ℝ)) (hK : K.Nonempty) (u : Fin 2 → ℝ) : ℝ :=
  supportFun K hK u + supportFun K hK (-u)

/-- `[kernel_verified]`: Normalized planar mean width `W(K) = (1/2) ∫_0^π w_K(u_θ) dθ`. -/
def meanWidth (K : Finset (Fin 2 → ℝ)) (hK : K.Nonempty) : ℝ :=
  (1 / 2 : ℝ) * ∫ θ in (0 : ℝ)..Real.pi, dirWidth K hK (unitDir θ)

/-- `[kernel_verified]`: Shared-label geometric information cost `C(K, n) = W(K) * log₂ n`. -/
def sharedInfoCost (K : Finset (Fin 2 → ℝ)) (hK : K.Nonempty) (n : ℕ) : ℝ :=
  meanWidth K hK * Real.logb 2 (n : ℝ)

lemma continuous_planarDot_unitDir (x : Fin 2 → ℝ) :
    Continuous (fun θ : ℝ => planarDot (unitDir θ) x) := by
  unfold planarDot unitDir
  exact (Real.continuous_cos.mul continuous_const).add
    (Real.continuous_sin.mul continuous_const)

lemma continuous_supportFun_unitDir (K : Finset (Fin 2 → ℝ)) (hK : K.Nonempty) :
    Continuous (fun θ : ℝ => supportFun K hK (unitDir θ)) := by
  unfold supportFun
  exact Continuous.finset_sup'_apply hK fun x _ => continuous_planarDot_unitDir x

lemma continuous_supportFun_neg_unitDir (K : Finset (Fin 2 → ℝ)) (hK : K.Nonempty) :
    Continuous (fun θ : ℝ => supportFun K hK (-unitDir θ)) := by
  unfold supportFun
  refine Continuous.finset_sup'_apply hK fun x _ => ?_
  have h : (fun θ : ℝ => planarDot (-unitDir θ) x) = fun θ => -planarDot (unitDir θ) x := by
    funext θ; exact planarDot_neg_left (unitDir θ) x
  rw [h]
  exact (continuous_planarDot_unitDir x).neg

lemma continuous_dirWidth_unitDir (K : Finset (Fin 2 → ℝ)) (hK : K.Nonempty) :
    Continuous (fun θ : ℝ => dirWidth K hK (unitDir θ)) :=
  (continuous_supportFun_unitDir K hK).add (continuous_supportFun_neg_unitDir K hK)

lemma intervalIntegrable_dirWidth_unitDir (K : Finset (Fin 2 → ℝ)) (hK : K.Nonempty) (a b : ℝ) :
    IntervalIntegrable (fun θ : ℝ => dirWidth K hK (unitDir θ)) MeasureTheory.volume a b :=
  (continuous_dirWidth_unitDir K hK).intervalIntegrable a b

theorem dirWidth_nonneg (K : Finset (Fin 2 → ℝ)) (hK : K.Nonempty) (u : Fin 2 → ℝ) :
    0 ≤ dirWidth K hK u := by
  have ⟨x, hx⟩ := hK
  have h1 : planarDot u x ≤ supportFun K hK u := Finset.le_sup' (fun y => planarDot u y) hx
  have h2 : planarDot (-u) x ≤ supportFun K hK (-u) :=
    Finset.le_sup' (fun y => planarDot (-u) y) hx
  unfold dirWidth
  linarith [planarDot_neg_left u x]

theorem meanWidth_nonneg (K : Finset (Fin 2 → ℝ)) (hK : K.Nonempty) :
    0 ≤ meanWidth K hK := by
  unfold meanWidth
  refine mul_nonneg (by norm_num) ?_
  exact intervalIntegral.integral_nonneg Real.pi_pos.le fun θ _ =>
    dirWidth_nonneg K hK (unitDir θ)

theorem supportFun_mono {K L : Finset (Fin 2 → ℝ)} (hK : K.Nonempty) (hL : L.Nonempty)
    (hKL : K ⊆ L) (u : Fin 2 → ℝ) :
    supportFun K hK u ≤ supportFun L hL u :=
  Finset.sup'_le hK _ fun _ hx => Finset.le_sup' _ (hKL hx)

theorem dirWidth_mono {K L : Finset (Fin 2 → ℝ)} (hK : K.Nonempty) (hL : L.Nonempty)
    (hKL : K ⊆ L) (u : Fin 2 → ℝ) :
    dirWidth K hK u ≤ dirWidth L hL u :=
  add_le_add (supportFun_mono hK hL hKL u) (supportFun_mono hK hL hKL (-u))

theorem meanWidth_mono {K L : Finset (Fin 2 → ℝ)} (hK : K.Nonempty) (hL : L.Nonempty)
    (hKL : K ⊆ L) :
    meanWidth K hK ≤ meanWidth L hL := by
  unfold meanWidth
  refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
  exact intervalIntegral.integral_mono_on Real.pi_pos.le
    (intervalIntegrable_dirWidth_unitDir K hK 0 Real.pi)
    (intervalIntegrable_dirWidth_unitDir L hL 0 Real.pi)
    fun θ _ => dirWidth_mono hK hL hKL (unitDir θ)

theorem supportFun_singleton (x u : Fin 2 → ℝ) :
    supportFun {x} (Finset.singleton_nonempty x) u = planarDot u x := by
  simp [supportFun]

theorem dirWidth_singleton_eq_zero (x u : Fin 2 → ℝ) :
    dirWidth {x} (Finset.singleton_nonempty x) u = 0 := by
  simp [dirWidth, supportFun_singleton, planarDot_neg_left]

theorem meanWidth_singleton_eq_zero (x : Fin 2 → ℝ) :
    meanWidth {x} (Finset.singleton_nonempty x) = 0 := by
  simp [meanWidth, dirWidth_singleton_eq_zero]

theorem supportFun_add (K L : Finset (Fin 2 → ℝ)) (hK : K.Nonempty) (hL : L.Nonempty)
    (u : Fin 2 → ℝ) :
    supportFun (K + L) (hK.add hL) u = supportFun K hK u + supportFun L hL u := by
  refine le_antisymm ?_ ?_
  · refine Finset.sup'_le (hK.add hL) _ fun z hz => ?_
    rcases Finset.mem_add.mp hz with ⟨x, hx, y, hy, rfl⟩
    rw [planarDot_add_right]
    exact add_le_add (Finset.le_sup' _ hx) (Finset.le_sup' _ hy)
  · obtain ⟨x, hx, hxmax⟩ := Finset.exists_mem_eq_sup' hK (fun x => planarDot u x)
    obtain ⟨y, hy, hymax⟩ := Finset.exists_mem_eq_sup' hL (fun y => planarDot u y)
    have hxy : x + y ∈ K + L := Finset.add_mem_add hx hy
    have hle : planarDot u (x + y) ≤ supportFun (K + L) (hK.add hL) u :=
      Finset.le_sup' (fun z => planarDot u z) hxy
    unfold supportFun at *
    linarith [planarDot_add_right u x y]

theorem dirWidth_add (K L : Finset (Fin 2 → ℝ)) (hK : K.Nonempty) (hL : L.Nonempty)
    (u : Fin 2 → ℝ) :
    dirWidth (K + L) (hK.add hL) u = dirWidth K hK u + dirWidth L hL u := by
  unfold dirWidth
  rw [supportFun_add K L hK hL u, supportFun_add K L hK hL (-u)]
  ring

theorem meanWidth_add (K L : Finset (Fin 2 → ℝ)) (hK : K.Nonempty) (hL : L.Nonempty) :
    meanWidth (K + L) (hK.add hL) = meanWidth K hK + meanWidth L hL := by
  unfold meanWidth
  have hfun : (fun θ : ℝ => dirWidth (K + L) (hK.add hL) (unitDir θ)) =
      fun θ => dirWidth K hK (unitDir θ) + dirWidth L hL (unitDir θ) := by
    funext θ; exact dirWidth_add K L hK hL (unitDir θ)
  rw [hfun, intervalIntegral.integral_add
    (intervalIntegrable_dirWidth_unitDir K hK 0 Real.pi)
    (intervalIntegrable_dirWidth_unitDir L hL 0 Real.pi)]
  ring

theorem dirWidth_translate (K : Finset (Fin 2 → ℝ)) (hK : K.Nonempty) (v u : Fin 2 → ℝ) :
    dirWidth (K + {v}) (hK.add (Finset.singleton_nonempty v)) u = dirWidth K hK u := by
  rw [dirWidth_add K {v} hK (Finset.singleton_nonempty v) u, dirWidth_singleton_eq_zero, add_zero]

theorem meanWidth_translate (K : Finset (Fin 2 → ℝ)) (hK : K.Nonempty) (v : Fin 2 → ℝ) :
    meanWidth (K + {v}) (hK.add (Finset.singleton_nonempty v)) = meanWidth K hK := by
  rw [meanWidth_add K {v} hK (Finset.singleton_nonempty v), meanWidth_singleton_eq_zero, add_zero]

theorem supportFun_insert_of_mem_convexHull {K : Finset (Fin 2 → ℝ)} (hK : K.Nonempty)
    {z : Fin 2 → ℝ} (hz : z ∈ convexHull ℝ (K : Set (Fin 2 → ℝ))) (u : Fin 2 → ℝ) :
    supportFun (insert z K) (Finset.insert_nonempty z K) u = supportFun K hK u := by
  refine le_antisymm ?_ (supportFun_mono hK (Finset.insert_nonempty z K)
    (Finset.subset_insert z K) u)
  refine Finset.sup'_le (Finset.insert_nonempty z K) _ fun y hy => ?_
  rcases Finset.mem_insert.mp hy with rfl | hyK
  · let H : Set (Fin 2 → ℝ) := {x | planarDot u x ≤ supportFun K hK u}
    have hKH : (K : Set (Fin 2 → ℝ)) ⊆ H := fun x hx =>
      Finset.le_sup' (fun w => planarDot u w) hx
    have hConv : Convex ℝ H := by
      intro x hx y hy a b ha hb hab
      show planarDot u (a • x + b • y) ≤ supportFun K hK u
      rw [planarDot_add_right, planarDot_smul_right, planarDot_smul_right]
      have hx' : planarDot u x ≤ supportFun K hK u := hx
      have hy' : planarDot u y ≤ supportFun K hK u := hy
      have hsum : a * supportFun K hK u + b * supportFun K hK u = supportFun K hK u := by
        rw [← add_mul, hab, one_mul]
      linarith [add_le_add (mul_le_mul_of_nonneg_left hx' ha) (mul_le_mul_of_nonneg_left hy' hb), hsum]
    exact (mem_convexHull_iff.mp hz H hKH hConv : planarDot u y ≤ supportFun K hK u)
  · exact Finset.le_sup' (fun w => planarDot u w) hyK

theorem meanWidth_insert_of_mem_convexHull {K : Finset (Fin 2 → ℝ)} (hK : K.Nonempty)
    {z : Fin 2 → ℝ} (hz : z ∈ convexHull ℝ (K : Set (Fin 2 → ℝ))) :
    meanWidth (insert z K) (Finset.insert_nonempty z K) = meanWidth K hK := by
  unfold meanWidth dirWidth
  congr 1
  refine intervalIntegral.integral_congr fun θ _ => ?_
  rw [supportFun_insert_of_mem_convexHull hK hz (unitDir θ),
    supportFun_insert_of_mem_convexHull hK hz (-unitDir θ)]

theorem sharedInfoCost_insert_of_mem_convexHull {K : Finset (Fin 2 → ℝ)} (hK : K.Nonempty)
    {z : Fin 2 → ℝ} (hz : z ∈ convexHull ℝ (K : Set (Fin 2 → ℝ))) (n : ℕ) :
    sharedInfoCost (insert z K) (Finset.insert_nonempty z K) n = sharedInfoCost K hK n := by
  unfold sharedInfoCost
  rw [meanWidth_insert_of_mem_convexHull hK hz]

theorem meanWidth_lt_insert_of_separating_dir {K : Finset (Fin 2 → ℝ)} (hK : K.Nonempty)
    {z : Fin 2 → ℝ}
    (hsep : ∃ θ₀ ∈ Set.Icc (0 : ℝ) Real.pi,
      supportFun K hK (unitDir θ₀) < planarDot (unitDir θ₀) z ∨
      supportFun K hK (-unitDir θ₀) < planarDot (-unitDir θ₀) z) :
    meanWidth K hK < meanWidth (insert z K) (Finset.insert_nonempty z K) := by
  obtain ⟨θ₀, hθ₀, hstrict⟩ := hsep
  have hle : ∀ θ ∈ Set.Ioc (0 : ℝ) Real.pi,
      dirWidth K hK (unitDir θ) ≤ dirWidth (insert z K) (Finset.insert_nonempty z K) (unitDir θ) :=
    fun θ _ => dirWidth_mono hK (Finset.insert_nonempty z K) (Finset.subset_insert z K) (unitDir θ)
  have hlt0 : dirWidth K hK (unitDir θ₀) <
      dirWidth (insert z K) (Finset.insert_nonempty z K) (unitDir θ₀) := by
    unfold dirWidth
    rcases hstrict with h1 | h2
    · have h1' : supportFun K hK (unitDir θ₀) <
          supportFun (insert z K) (Finset.insert_nonempty z K) (unitDir θ₀) :=
        lt_of_lt_of_le h1 (Finset.le_sup' _ (Finset.mem_insert_self z K))
      have h2' := supportFun_mono hK (Finset.insert_nonempty z K)
        (Finset.subset_insert z K) (-unitDir θ₀)
      linarith
    · have h1' := supportFun_mono hK (Finset.insert_nonempty z K)
        (Finset.subset_insert z K) (unitDir θ₀)
      have h2' : supportFun K hK (-unitDir θ₀) <
          supportFun (insert z K) (Finset.insert_nonempty z K) (-unitDir θ₀) :=
        lt_of_lt_of_le h2 (Finset.le_sup' _ (Finset.mem_insert_self z K))
      linarith
  unfold meanWidth
  refine mul_lt_mul_of_pos_left ?_ (by norm_num)
  exact intervalIntegral.integral_lt_integral_of_continuousOn_of_le_of_exists_lt Real.pi_pos
    (continuous_dirWidth_unitDir K hK).continuousOn
    (continuous_dirWidth_unitDir (insert z K) (Finset.insert_nonempty z K)).continuousOn
    hle ⟨θ₀, hθ₀, hlt0⟩

theorem sharedInfoCost_lt_insert_of_separating_dir {K : Finset (Fin 2 → ℝ)} (hK : K.Nonempty)
    {z : Fin 2 → ℝ}
    (hsep : ∃ θ₀ ∈ Set.Icc (0 : ℝ) Real.pi,
      supportFun K hK (unitDir θ₀) < planarDot (unitDir θ₀) z ∨
      supportFun K hK (-unitDir θ₀) < planarDot (-unitDir θ₀) z)
    {n : ℕ} (hn : 1 < n) :
    sharedInfoCost K hK n < sharedInfoCost (insert z K) (Finset.insert_nonempty z K) n := by
  have hlog : 0 < Real.logb 2 (n : ℝ) :=
    Real.logb_pos (by norm_num) (by exact_mod_cast hn)
  exact mul_lt_mul_of_pos_right (meanWidth_lt_insert_of_separating_dir hK hsep) hlog

lemma planarDot_smul_left (r : ℝ) (u x : Fin 2 → ℝ) :
    planarDot (r • u) x = r * planarDot u x := by
  simp [planarDot]; ring

lemma supportFun_smul_of_pos (K : Finset (Fin 2 → ℝ)) (hK : K.Nonempty)
    {r : ℝ} (hr : 0 < r) (u : Fin 2 → ℝ) :
    supportFun K hK (r • u) = r * supportFun K hK u := by
  refine le_antisymm ?_ ?_
  · refine Finset.sup'_le hK _ fun x hx => ?_
    rw [planarDot_smul_left]
    exact mul_le_mul_of_nonneg_left (Finset.le_sup' (fun y => planarDot u y) hx) hr.le
  · have ⟨x, hx, hxmax⟩ := Finset.exists_mem_eq_sup' hK (fun y => planarDot u y)
    have hle : planarDot (r • u) x ≤ supportFun K hK (r • u) :=
      Finset.le_sup' (fun y => planarDot (r • u) y) hx
    rw [planarDot_smul_left] at hle
    unfold supportFun
    rw [hxmax]
    exact hle

/-- `[kernel_verified]`: General Hahn–Banach exterior separation in `Fin 2 → ℝ`: every point
outside `convexHull ℝ (K : Set (Fin 2 → ℝ))` admits a direction `θ₀ ∈ [0, π]` where `± unitDir θ₀`
strictly separates `z` from `K`. -/
theorem exists_separating_unitDir_of_not_mem_convexHull
    {K : Finset (Fin 2 → ℝ)} (hK : K.Nonempty) {z : Fin 2 → ℝ}
    (hz : z ∉ convexHull ℝ (K : Set (Fin 2 → ℝ))) :
    ∃ θ₀ ∈ Set.Icc (0 : ℝ) Real.pi,
      supportFun K hK (unitDir θ₀) < planarDot (unitDir θ₀) z ∨
      supportFun K hK (-unitDir θ₀) < planarDot (-unitDir θ₀) z := by
  obtain ⟨f, u, hfz, hfK⟩ := geometric_hahn_banach_point_closed
    (convex_convexHull ℝ (K : Set (Fin 2 → ℝ)))
    (K.finite_toSet.isCompact_convexHull ℝ).isClosed hz
  let e₀ : Fin 2 → ℝ := ![1, 0]
  let e₁ : Fin 2 → ℝ := ![0, 1]
  let v : Fin 2 → ℝ := ![-(f e₀), -(f e₁)]
  have hdot : ∀ x : Fin 2 → ℝ, planarDot v x = -f x := by
    intro x
    have hx : x = x 0 • e₀ + x 1 • e₁ := by
      ext i
      fin_cases i <;> simp [e₀, e₁]
    have hfx : f x = x 0 * f e₀ + x 1 * f e₁ := by
      calc
        f x = f (x 0 • e₀ + x 1 • e₁) := by rw [← hx]
        _ = x 0 * f e₀ + x 1 * f e₁ := by simp [map_add, map_smul, smul_eq_mul]
    rw [hfx]
    simp [planarDot, v]
    ring
  have hvK : supportFun K hK v < planarDot v z := by
    have ⟨x, hx, hxmax⟩ := Finset.exists_mem_eq_sup' hK (fun y => planarDot v y)
    have hxHull : x ∈ convexHull ℝ (K : Set (Fin 2 → ℝ)) := subset_convexHull ℝ _ hx
    have hux : u < f x := hfK x hxHull
    have hdotx : planarDot v x = -f x := hdot x
    have hdotz : planarDot v z = -f z := hdot z
    show K.sup' hK (fun y => planarDot v y) < planarDot v z
    linarith
  have hv_ne : v ≠ 0 := by
    intro hv0
    rw [hv0] at hvK
    have hzero : supportFun K hK 0 = 0 := by
      have ⟨x, _⟩ := hK
      refine le_antisymm ?_ ?_
      · exact Finset.sup'_le hK _ fun y _ => by simp [planarDot]
      · exact le_trans (by simp [planarDot]) (Finset.le_sup' (fun y => planarDot 0 y) ‹_›)
    rw [hzero] at hvK
    simp [planarDot] at hvK
  let w : ℂ := ⟨v 0, v 1⟩
  have hw_ne : w ≠ 0 := by
    intro hw0
    apply hv_ne
    ext i
    fin_cases i
    · simpa [w] using congrArg Complex.re hw0
    · simpa [w] using congrArg Complex.im hw0
  have hr_pos : 0 < ‖w‖ := norm_pos_iff.mpr hw_ne
  have hcos_arg : Real.cos w.arg = v 0 / ‖w‖ := Complex.cos_arg hw_ne
  have hsin_arg : Real.sin w.arg = v 1 / ‖w‖ := Complex.sin_arg w
  have hv_unit : v = ‖w‖ • unitDir w.arg := by
    ext i
    fin_cases i
    · change v 0 = ‖w‖ * Real.cos w.arg
      rw [hcos_arg]
      field_simp [hr_pos.ne']
    · change v 1 = ‖w‖ * Real.sin w.arg
      rw [hsin_arg]
      field_simp [hr_pos.ne']
  have harg := Complex.arg_mem_Ioc w
  by_cases hnonneg : 0 ≤ w.arg
  · refine ⟨w.arg, ⟨hnonneg, harg.2⟩, Or.inl ?_⟩
    rw [hv_unit, supportFun_smul_of_pos K hK hr_pos, planarDot_smul_left] at hvK
    exact (mul_lt_mul_iff_right₀ hr_pos).mp hvK
  · have hneg : w.arg < 0 := lt_of_not_ge hnonneg
    refine ⟨w.arg + Real.pi, ⟨by linarith [harg.1], by linarith⟩, Or.inr ?_⟩
    have hunit_shift : unitDir w.arg = -unitDir (w.arg + Real.pi) := by
      ext i
      fin_cases i <;> simp [unitDir, Real.cos_add_pi, Real.sin_add_pi]
    have hv_neg : v = ‖w‖ • (-unitDir (w.arg + Real.pi)) := by
      rw [hv_unit, hunit_shift]
    rw [hv_neg, supportFun_smul_of_pos K hK hr_pos, planarDot_smul_left] at hvK
    exact (mul_lt_mul_iff_right₀ hr_pos).mp hvK

/-- `[kernel_verified]`: General exterior-point strict growth without needing an explicit
witness direction: any `z ∉ convexHull ℝ ↑K` strictly increases `meanWidth`. -/
theorem meanWidth_lt_insert_of_not_mem_convexHull {K : Finset (Fin 2 → ℝ)} (hK : K.Nonempty)
    {z : Fin 2 → ℝ} (hz : z ∉ convexHull ℝ (K : Set (Fin 2 → ℝ))) :
    meanWidth K hK < meanWidth (insert z K) (Finset.insert_nonempty z K) :=
  meanWidth_lt_insert_of_separating_dir hK (exists_separating_unitDir_of_not_mem_convexHull hK hz)

/-- `[kernel_verified]`: General exterior-point strict growth of `sharedInfoCost` for `1 < n`. -/
theorem sharedInfoCost_lt_insert_of_not_mem_convexHull {K : Finset (Fin 2 → ℝ)} (hK : K.Nonempty)
    {z : Fin 2 → ℝ} (hz : z ∉ convexHull ℝ (K : Set (Fin 2 → ℝ))) {n : ℕ} (hn : 1 < n) :
    sharedInfoCost K hK n < sharedInfoCost (insert z K) (Finset.insert_nonempty z K) n :=
  sharedInfoCost_lt_insert_of_separating_dir hK
    (exists_separating_unitDir_of_not_mem_convexHull hK hz) hn

/-- `[kernel_verified]`: Exact geometric characterization of the convex hull: inserting `z` leaves
`meanWidth` unchanged if and only if `z ∈ convexHull ℝ ↑K`. -/
theorem mem_convexHull_iff_meanWidth_insert_eq {K : Finset (Fin 2 → ℝ)} (hK : K.Nonempty)
    (z : Fin 2 → ℝ) :
    z ∈ convexHull ℝ (K : Set (Fin 2 → ℝ)) ↔
      meanWidth (insert z K) (Finset.insert_nonempty z K) = meanWidth K hK := by
  constructor
  · exact fun hz => meanWidth_insert_of_mem_convexHull hK hz
  · intro heq
    by_contra hz
    have hlt := meanWidth_lt_insert_of_not_mem_convexHull hK hz
    linarith

/-- `[kernel_verified]`: Exact information-cost characterization of the convex hull for `1 < n`:
inserting `z` leaves `sharedInfoCost` unchanged if and only if `z ∈ convexHull ℝ ↑K`. -/
theorem mem_convexHull_iff_sharedInfoCost_insert_eq {K : Finset (Fin 2 → ℝ)} (hK : K.Nonempty)
    (z : Fin 2 → ℝ) {n : ℕ} (hn : 1 < n) :
    z ∈ convexHull ℝ (K : Set (Fin 2 → ℝ)) ↔
      sharedInfoCost (insert z K) (Finset.insert_nonempty z K) n = sharedInfoCost K hK n := by
  constructor
  · exact fun hz => sharedInfoCost_insert_of_mem_convexHull hK hz n
  · intro heq
    by_contra hz
    have hlt := sharedInfoCost_lt_insert_of_not_mem_convexHull hK hz hn
    linarith

/-! ## Normalization and Segment Calibration -/

theorem integral_abs_cos_zero_pi :
    ∫ θ in (0 : ℝ)..Real.pi, |Real.cos θ| = 2 := by
  have hi1 : IntervalIntegrable (fun θ : ℝ => |Real.cos θ|) MeasureTheory.volume 0 (Real.pi / 2) :=
    Real.continuous_cos.abs.intervalIntegrable _ _
  have hi2 : IntervalIntegrable (fun θ : ℝ => |Real.cos θ|) MeasureTheory.volume (Real.pi / 2) Real.pi :=
    Real.continuous_cos.abs.intervalIntegrable _ _
  have hsplit := (intervalIntegral.integral_add_adjacent_intervals hi1 hi2).symm
  have hleft : ∫ θ in (0 : ℝ)..(Real.pi / 2), |Real.cos θ| = 1 := by
    have hcongr : ∫ θ in (0 : ℝ)..(Real.pi / 2), |Real.cos θ| =
        ∫ θ in (0 : ℝ)..(Real.pi / 2), Real.cos θ := by
      refine intervalIntegral.integral_congr fun θ hθ => ?_
      rw [Set.uIcc_of_le (by positivity : (0 : ℝ) ≤ Real.pi / 2)] at hθ
      exact abs_of_nonneg (Real.cos_nonneg_of_mem_Icc ⟨by linarith [hθ.1, Real.pi_pos], hθ.2⟩)
    rw [hcongr, integral_cos]
    simp
  have hright : ∫ θ in (Real.pi / 2)..Real.pi, |Real.cos θ| = 1 := by
    have hcongr : ∫ θ in (Real.pi / 2)..Real.pi, |Real.cos θ| =
        ∫ θ in (Real.pi / 2)..Real.pi, (-Real.cos θ) := by
      refine intervalIntegral.integral_congr fun θ hθ => ?_
      rw [Set.uIcc_of_le (by linarith [Real.pi_pos] : Real.pi / 2 ≤ Real.pi)] at hθ
      have hnonpos : Real.cos θ ≤ 0 := by
        have hcos : Real.cos (Real.pi - θ) ≥ 0 :=
          Real.cos_nonneg_of_mem_Icc ⟨by linarith [hθ.1, hθ.2, Real.pi_pos], by linarith [hθ.1]⟩
        rw [Real.cos_pi_sub] at hcos
        linarith
      exact abs_of_nonpos hnonpos
    rw [hcongr, intervalIntegral.integral_neg, integral_cos]
    simp
  rw [hsplit, hleft, hright]
  norm_num

theorem integral_abs_cos_sub_zero_pi (α : ℝ) :
    ∫ θ in (0 : ℝ)..Real.pi, |Real.cos (θ - α)| = 2 := by
  let f : ℝ → ℝ := fun t => |Real.cos t|
  have hf_per : Function.Periodic f Real.pi := fun t => by
    simp [f, Real.cos_add_pi]
  have hshift : ∫ θ in (0 : ℝ)..Real.pi, f (θ - α) = ∫ t in (0 - α)..(Real.pi - α), f t :=
    intervalIntegral.integral_comp_sub_right f α
  have hper := hf_per.intervalIntegral_add_eq (-α) 0
  have hpi : -α + Real.pi = Real.pi - α := by ring
  have hzero : (0 : ℝ) + Real.pi = Real.pi := by ring
  rw [hshift]
  have h0sub : (0 - α : ℝ) = -α := by ring
  rw [h0sub]
  rw [hpi, hzero] at hper
  rw [hper, integral_abs_cos_zero_pi]

lemma dirWidth_pair_eq (x v u : Fin 2 → ℝ) :
    dirWidth {x, x + v} (Finset.insert_nonempty x {x + v}) u = |planarDot u v| := by
  have hsup1 : supportFun {x, x + v} (Finset.insert_nonempty x {x + v}) u =
      max (planarDot u x) (planarDot u x + planarDot u v) := by
    simp [supportFun, planarDot_add_right]
  have hsup2 : supportFun {x, x + v} (Finset.insert_nonempty x {x + v}) (-u) =
      max (-planarDot u x) (-(planarDot u x + planarDot u v)) := by
    simp [supportFun, planarDot_neg_left, planarDot_add_right]
  unfold dirWidth
  rw [hsup1, hsup2]
  have hmax1 : max (planarDot u x) (planarDot u x + planarDot u v) =
      planarDot u x + max 0 (planarDot u v) := by
    rcases le_total 0 (planarDot u v) with hv | hv
    · rw [max_eq_right hv, max_eq_right (by linarith)]
    · rw [max_eq_left hv, max_eq_left (by linarith), add_zero]
  have hmax2 : max (-planarDot u x) (-(planarDot u x + planarDot u v)) =
      -planarDot u x + max 0 (-planarDot u v) := by
    rcases le_total 0 (planarDot u v) with hv | hv
    · rw [max_eq_left (by linarith), max_eq_left (by linarith), add_zero]
    · rw [max_eq_right (by linarith), max_eq_right (by linarith)]; ring
  rw [hmax1, hmax2]
  have habs : max 0 (planarDot u v) + max 0 (-planarDot u v) = |planarDot u v| := by
    rcases le_total 0 (planarDot u v) with hv | hv
    · rw [max_eq_right hv, max_eq_left (by linarith), abs_of_nonneg hv, add_zero]
    · rw [max_eq_left hv, max_eq_right (by linarith), abs_of_nonpos hv, zero_add]
  linarith

theorem meanWidth_pair_eq_abs_length (x : Fin 2 → ℝ) (D α : ℝ) :
    meanWidth {x, x + D • unitDir α} (Finset.insert_nonempty x {x + D • unitDir α}) = |D| := by
  unfold meanWidth
  have hcongr :
      (fun θ : ℝ => dirWidth {x, x + D • unitDir α}
        (Finset.insert_nonempty x {x + D • unitDir α}) (unitDir θ)) =
      fun θ : ℝ => |D| * |Real.cos (θ - α)| := by
    funext θ
    rw [dirWidth_pair_eq, planarDot_smul_right, unitDir_dot_unitDir_sub, abs_mul]
  rw [hcongr, intervalIntegral.integral_const_mul, integral_abs_cos_sub_zero_pi]
  ring

/-! ## Triangle, Equilateral, Square & Shared Cost `18` -/

theorem max_sub_min_three (a b c : ℝ) :
    max a (max b c) - min a (min b c) = (|a - b| + |b - c| + |c - a|) / 2 := by
  have habs : ∀ x y : ℝ, |x - y| = if x ≤ y then y - x else x - y := fun x y => by
    by_cases h : x ≤ y
    · simp only [h, ↓reduceIte]; rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr h)]
    · simp only [h, ↓reduceIte]; rw [abs_of_nonneg (sub_nonneg.mpr (le_of_not_ge h))]
  rw [habs a b, habs b c, habs c a]
  simp only [max_def, min_def]
  split_ifs <;> linarith

theorem dirWidth_triple (x y z u : Fin 2 → ℝ) :
    dirWidth {x, y, z} (Finset.insert_nonempty x {y, z}) u =
      (dirWidth {x, y} (Finset.insert_nonempty x {y}) u +
       dirWidth {y, z} (Finset.insert_nonempty y {z}) u +
       dirWidth {z, x} (Finset.insert_nonempty z {x}) u) / 2 := by
  let a := planarDot u x
  let b := planarDot u y
  let c := planarDot u z
  have h1 : supportFun {x, y, z} (Finset.insert_nonempty x {y, z}) u = max a (max b c) := by
    simp [supportFun, a, b, c]
  have h2 : supportFun {x, y, z} (Finset.insert_nonempty x {y, z}) (-u) = -(min a (min b c)) := by
    have hs : supportFun {x, y, z} (Finset.insert_nonempty x {y, z}) (-u) =
        max (-a) (max (-b) (-c)) := by
      simp [supportFun, planarDot_neg_left, a, b, c]
    rw [hs]
    rcases le_total a b with hab | hab <;>
    rcases le_total b c with hbc | hbc <;>
    rcases le_total a c with hac | hac <;>
      simp [max_def, min_def] <;> split_ifs <;> linarith
  have hxy : dirWidth {x, y} (Finset.insert_nonempty x {y}) u = |a - b| := by
    have heq : ({x, y} : Finset (Fin 2 → ℝ)) = {x, x + (y - x)} := by
      congr 1; ext w; simp [add_sub_cancel]
    have hdir := dirWidth_pair_eq x (y - x) u
    have hdot : planarDot u (y - x) = b - a := by
      have h := planarDot_add_right u x (y - x)
      simp only [add_sub_cancel] at h
      linarith
    have hpair : dirWidth {x, y} (Finset.insert_nonempty x {y}) u =
        dirWidth {x, x + (y - x)} (Finset.insert_nonempty x {x + (y - x)}) u := by
      simp_rw [heq]
    rw [hpair, hdir, hdot, abs_sub_comm]
  have hyz : dirWidth {y, z} (Finset.insert_nonempty y {z}) u = |b - c| := by
    have heq : ({y, z} : Finset (Fin 2 → ℝ)) = {y, y + (z - y)} := by
      congr 1; ext w; simp [add_sub_cancel]
    have hdir := dirWidth_pair_eq y (z - y) u
    have hdot : planarDot u (z - y) = c - b := by
      have h := planarDot_add_right u y (z - y)
      simp only [add_sub_cancel] at h
      linarith
    have hpair : dirWidth {y, z} (Finset.insert_nonempty y {z}) u =
        dirWidth {y, y + (z - y)} (Finset.insert_nonempty y {y + (z - y)}) u := by
      simp_rw [heq]
    rw [hpair, hdir, hdot, abs_sub_comm]
  have hzx : dirWidth {z, x} (Finset.insert_nonempty z {x}) u = |c - a| := by
    have heq : ({z, x} : Finset (Fin 2 → ℝ)) = {z, z + (x - z)} := by
      congr 1; ext w; simp [add_sub_cancel]
    have hdir := dirWidth_pair_eq z (x - z) u
    have hdot : planarDot u (x - z) = a - c := by
      have h := planarDot_add_right u z (x - z)
      simp only [add_sub_cancel] at h
      linarith
    have hpair : dirWidth {z, x} (Finset.insert_nonempty z {x}) u =
        dirWidth {z, z + (x - z)} (Finset.insert_nonempty z {z + (x - z)}) u := by
      simp_rw [heq]
    rw [hpair, hdir, hdot, abs_sub_comm]
  rw [hxy, hyz, hzx]
  unfold dirWidth
  rw [h1, h2]
  simpa [sub_eq_add_neg] using max_sub_min_three a b c

theorem meanWidth_triple (x y z : Fin 2 → ℝ) :
    meanWidth {x, y, z} (Finset.insert_nonempty x {y, z}) =
      (meanWidth {x, y} (Finset.insert_nonempty x {y}) +
       meanWidth {y, z} (Finset.insert_nonempty y {z}) +
       meanWidth {z, x} (Finset.insert_nonempty z {x})) / 2 := by
  unfold meanWidth
  have hfun : (fun θ : ℝ => dirWidth {x, y, z} (Finset.insert_nonempty x {y, z}) (unitDir θ)) =
      fun θ => (dirWidth {x, y} (Finset.insert_nonempty x {y}) (unitDir θ) +
                dirWidth {y, z} (Finset.insert_nonempty y {z}) (unitDir θ) +
                dirWidth {z, x} (Finset.insert_nonempty z {x}) (unitDir θ)) / 2 := by
    funext θ; exact dirWidth_triple x y z (unitDir θ)
  rw [hfun, intervalIntegral.integral_div]
  have ixy := intervalIntegrable_dirWidth_unitDir {x, y} (Finset.insert_nonempty x {y}) 0 Real.pi
  have iyz := intervalIntegrable_dirWidth_unitDir {y, z} (Finset.insert_nonempty y {z}) 0 Real.pi
  have izx := intervalIntegrable_dirWidth_unitDir {z, x} (Finset.insert_nonempty z {x}) 0 Real.pi
  rw [intervalIntegral.integral_add (ixy.add iyz) izx, intervalIntegral.integral_add ixy iyz]
  ring

/-- `[kernel_verified]`: Equilateral triangle `{0, a • u_0, a • u_{π/3}}` in `Fin 2 → ℝ`. -/
def equilateralConfig (a : ℝ) : Finset (Fin 2 → ℝ) :=
  {0, a • unitDir 0, a • unitDir (Real.pi / 3)}

lemma equilateralConfig_nonempty (a : ℝ) : (equilateralConfig a).Nonempty :=
  Finset.insert_nonempty 0 _

lemma equilateral_edge_vec (a : ℝ) :
    a • unitDir (Real.pi / 3) - a • unitDir 0 = a • unitDir (2 * Real.pi / 3) := by
  ext i
  fin_cases i
  · dsimp [unitDir]
    have hcos : Real.cos (2 * Real.pi / 3) = Real.cos (Real.pi / 3) - 1 := by
      have h1 : Real.cos (2 * Real.pi / 3) = -1 / 2 := by
        have h : 2 * Real.pi / 3 = Real.pi - Real.pi / 3 := by ring
        rw [h, Real.cos_pi_sub, Real.cos_pi_div_three]; ring
      rw [h1, Real.cos_pi_div_three]; ring
    rw [Real.cos_zero, hcos]; ring
  · dsimp [unitDir]
    have hsin : Real.sin (2 * Real.pi / 3) = Real.sin (Real.pi / 3) := by
      have h : 2 * Real.pi / 3 = Real.pi - Real.pi / 3 := by ring
      rw [h, Real.sin_pi_sub]
    rw [Real.sin_zero, hsin]; ring

theorem meanWidth_equilateral (a : ℝ) :
    meanWidth (equilateralConfig a) (equilateralConfig_nonempty a) = 3 * |a| / 2 := by
  unfold equilateralConfig
  rw [meanWidth_triple 0 (a • unitDir 0) (a • unitDir (Real.pi / 3))]
  have h01 : meanWidth {0, a • unitDir 0} (Finset.insert_nonempty 0 {a • unitDir 0}) = |a| := by
    simpa [zero_add] using meanWidth_pair_eq_abs_length 0 a 0
  have h12 : meanWidth {a • unitDir 0, a • unitDir (Real.pi / 3)}
      (Finset.insert_nonempty (a • unitDir 0) {a • unitDir (Real.pi / 3)}) = |a| := by
    have hset : ({a • unitDir 0, a • unitDir (Real.pi / 3)} : Finset (Fin 2 → ℝ)) =
        {a • unitDir 0, a • unitDir 0 + a • unitDir (2 * Real.pi / 3)} := by
      rw [← equilateral_edge_vec, add_sub_cancel]
    simp_rw [hset]
    exact meanWidth_pair_eq_abs_length (a • unitDir 0) a (2 * Real.pi / 3)
  have h20 : meanWidth {a • unitDir (Real.pi / 3), 0}
      (Finset.insert_nonempty (a • unitDir (Real.pi / 3)) {0}) = |a| := by
    have hcomm : ({a • unitDir (Real.pi / 3), (0 : Fin 2 → ℝ)} : Finset (Fin 2 → ℝ)) =
        {0, 0 + a • unitDir (Real.pi / 3)} := by
      rw [zero_add, Finset.pair_comm]
    simp_rw [hcomm]
    exact meanWidth_pair_eq_abs_length 0 a (Real.pi / 3)
  rw [h01, h12, h20]
  ring

theorem meanWidth_square (a : ℝ) (ha : 0 ≤ a) :
    meanWidth ({0, a • unitDir 0} + {0, a • unitDir (Real.pi / 2)})
      ((Finset.insert_nonempty 0 {a • unitDir 0}).add
        (Finset.insert_nonempty 0 {a • unitDir (Real.pi / 2)})) = 2 * a := by
  rw [meanWidth_add {0, a • unitDir 0} {0, a • unitDir (Real.pi / 2)}
    (Finset.insert_nonempty 0 {a • unitDir 0})
    (Finset.insert_nonempty 0 {a • unitDir (Real.pi / 2)})]
  have h1 : meanWidth {0, a • unitDir 0} (Finset.insert_nonempty 0 {a • unitDir 0}) = |a| := by
    simpa [zero_add] using meanWidth_pair_eq_abs_length 0 a 0
  have h2 : meanWidth {0, a • unitDir (Real.pi / 2)}
      (Finset.insert_nonempty 0 {a • unitDir (Real.pi / 2)}) = |a| := by
    simpa [zero_add] using meanWidth_pair_eq_abs_length 0 a (Real.pi / 2)
  rw [h1, h2, abs_of_nonneg ha]
  ring

theorem sharedInfoCost_nonneg (K : Finset (Fin 2 → ℝ)) (hK : K.Nonempty)
    {n : ℕ} (hn : 1 ≤ n) :
    0 ≤ sharedInfoCost K hK n := by
  unfold sharedInfoCost
  exact mul_nonneg (meanWidth_nonneg K hK) (Real.logb_nonneg (by norm_num) (by exact_mod_cast hn))

theorem sharedInfoCost_mul (K : Finset (Fin 2 → ℝ)) (hK : K.Nonempty)
    {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n) :
    sharedInfoCost K hK (m * n) = sharedInfoCost K hK m + sharedInfoCost K hK n := by
  unfold sharedInfoCost
  have hm0 : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [Nat.cast_mul, Real.logb_mul hm0 hn0, mul_add]

theorem sharedInfoCost_two_pow (K : Finset (Fin 2 → ℝ)) (hK : K.Nonempty) (k : ℕ) :
    sharedInfoCost K hK (2 ^ k) = (k : ℝ) * meanWidth K hK := by
  unfold sharedInfoCost
  have hlog : Real.logb 2 ((2 ^ k : ℕ) : ℝ) = (k : ℝ) := by
    rw [Nat.cast_pow, Nat.cast_ofNat, Real.logb_pow, Real.logb_self_eq_one (by norm_num), mul_one]
  rw [hlog, mul_comm]

theorem sharedInfoCost_equilateral_four_eight :
    sharedInfoCost (equilateralConfig 4) (equilateralConfig_nonempty 4) 8 = 18 := by
  have h8 : (8 : ℕ) = 2 ^ 3 := by norm_num
  rw [h8, sharedInfoCost_two_pow, meanWidth_equilateral]
  norm_num

end InfoGeometry.Geometry.PlanarMeanWidth
