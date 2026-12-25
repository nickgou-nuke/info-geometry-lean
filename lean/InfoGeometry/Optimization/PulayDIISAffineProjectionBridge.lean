/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Pulay DIIS / Anderson Acceleration KKT Affine Minimum-Residual Projection Bridge

Formalizes in native Mathlib `v4.36.0`:
1. **Metric-Weighted Pulay Gram Matrix & Residual Quadratic Form:**
   For positive diagonal/Dikin metric weights `g : Fin n → ℝ` (`0 < g k`) and `m` history
   residuals `r : Fin m → Fin n → ℝ`, proves symmetry of `pulayGram g r i j = ⟨rᵢ, rⱼ⟩_g`
   and exact equivalence `pulayQuad g r c = ‖∑ᵢ cᵢ rᵢ‖_g²`, together with nonnegativity
   and quadratic expansion around an affine candidate `cStar`.
2. **Pulay KKT Optimality & Pythagorean Orthogonal Projection:**
   Whenever `cStar` satisfies the bordered Pulay KKT system
   `∑ j, pulayGram g r i j * cStar j = lam` (`∀ i`) and `∑ i, cStar i = 1`, proves:
   - Exact Pythagorean decomposition
     `pulayQuad g r c = pulayQuad g r cStar + pulayQuad g r (c - cStar)` for all `∑ i, c i = 1`.
   - Global affine optimality `pulayQuad g r cStar ≤ pulayQuad g r c`.
   - Strict improvement over every individual SCF iterate `pulayQuad g r cStar ≤ ‖r i₀‖_g²`.
   - Exact Lagrange-multiplier identity `lam = pulayQuad g r cStar ≥ 0`.
   - Uniqueness of `cStar` on strictly nondegenerate residual spans.
3. **Dikin Metric Scale Equivariance:**
   Rescaling `g k ↦ α * g k` preserves the KKT optimal extrapolation weights `cStar` identically.
-/

namespace InfoGeometry.Optimization.PulayDIISAffineProjectionBridge

/-- Positive-weight inner product `∑ k, g k * u k * v k`. -/
noncomputable def metricInner {n : ℕ} (g u v : Fin n → ℝ) : ℝ :=
  ∑ k : Fin n, g k * u k * v k

/-- Positive-weight squared norm `∑ k, g k * (u k)²`. -/
noncomputable def metricNormSq {n : ℕ} (g u : Fin n → ℝ) : ℝ :=
  ∑ k : Fin n, g k * (u k) ^ 2

/-- Metric-weighted Pulay/DIIS overlap Gram matrix `Bᵢⱼ = ⟨rᵢ, rⱼ⟩_g`. -/
noncomputable def pulayGram {m n : ℕ} (g : Fin n → ℝ) (r : Fin m → Fin n → ℝ)
    (i j : Fin m) : ℝ :=
  metricInner g (r i) (r j)

/-- Quadratic Pulay objective `cᵀ B c = ∑ i j, cᵢ Bᵢⱼ cⱼ`. -/
noncomputable def pulayQuad {m n : ℕ} (g : Fin n → ℝ) (r : Fin m → Fin n → ℝ)
    (c : Fin m → ℝ) : ℝ :=
  ∑ i : Fin m, ∑ j : Fin m, c i * pulayGram g r i j * c j

/-- Affine residual combination `(∑ i, cᵢ rᵢ) k`. -/
noncomputable def affineComb {m n : ℕ} (r : Fin m → Fin n → ℝ) (c : Fin m → ℝ)
    (k : Fin n) : ℝ :=
  ∑ i : Fin m, c i * r i k

theorem pulayGram_symm {m n : ℕ} (g : Fin n → ℝ) (r : Fin m → Fin n → ℝ)
    (i j : Fin m) :
    pulayGram g r i j = pulayGram g r j i := by
  unfold pulayGram metricInner
  refine Finset.sum_congr rfl ?_
  intro k _
  ring

theorem metricNormSq_nonneg {n : ℕ} {g : Fin n → ℝ} (hg : ∀ k, 0 < g k)
    (u : Fin n → ℝ) :
    0 ≤ metricNormSq g u := by
  unfold metricNormSq
  refine Finset.sum_nonneg ?_
  intro k _
  exact mul_nonneg (hg k).le (sq_nonneg (u k))

theorem pulayQuad_eq_metricNormSq {m n : ℕ} (g : Fin n → ℝ)
    (r : Fin m → Fin n → ℝ) (c : Fin m → ℝ) :
    pulayQuad g r c = metricNormSq g (affineComb r c) := by
  unfold pulayQuad pulayGram metricInner metricNormSq affineComb
  have hexp : ∀ i : Fin m,
      (∑ j : Fin m, c i * (∑ k : Fin n, g k * r i k * r j k) * c j) =
        ∑ k : Fin n, ∑ j : Fin m, g k * (c i * r i k) * (c j * r j k) := by
    intro i
    calc
      (∑ j : Fin m, c i * (∑ k : Fin n, g k * r i k * r j k) * c j)
        = ∑ j : Fin m, ∑ k : Fin n, g k * (c i * r i k) * (c j * r j k) := by
          refine Finset.sum_congr rfl ?_
          intro j _
          rw [Finset.mul_sum, Finset.sum_mul]
          refine Finset.sum_congr rfl ?_
          intro k _
          ring
      _ = ∑ k : Fin n, ∑ j : Fin m, g k * (c i * r i k) * (c j * r j k) :=
          Finset.sum_comm
  simp_rw [hexp]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl ?_
  intro k _
  simp only [sq, Finset.sum_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl ?_
  intro i _
  refine Finset.sum_congr rfl ?_
  intro j _
  ring

theorem pulayQuad_nonneg {m n : ℕ} {g : Fin n → ℝ} (hg : ∀ k, 0 < g k)
    (r : Fin m → Fin n → ℝ) (c : Fin m → ℝ) :
    0 ≤ pulayQuad g r c := by
  rw [pulayQuad_eq_metricNormSq]
  exact metricNormSq_nonneg hg (affineComb r c)

theorem pulayQuad_sub_expand {m n : ℕ} (g : Fin n → ℝ) (r : Fin m → Fin n → ℝ)
    (c cStar : Fin m → ℝ) :
    pulayQuad g r c =
      pulayQuad g r cStar +
        2 * (∑ i : Fin m, (c i - cStar i) * (∑ j : Fin m, pulayGram g r i j * cStar j)) +
        pulayQuad g r (fun i => c i - cStar i) := by
  unfold pulayQuad
  have hterm : ∀ i j : Fin m,
      c i * pulayGram g r i j * c j =
        cStar i * pulayGram g r i j * cStar j +
          ((c i - cStar i) * (pulayGram g r i j * cStar j) +
            (c j - cStar j) * (pulayGram g r j i * cStar i)) +
          (c i - cStar i) * pulayGram g r i j * (c j - cStar j) := by
    intro i j
    rw [pulayGram_symm g r j i]
    ring
  calc
    (∑ i : Fin m, ∑ j : Fin m, c i * pulayGram g r i j * c j)
      = ∑ i : Fin m, ∑ j : Fin m,
          (cStar i * pulayGram g r i j * cStar j +
            ((c i - cStar i) * (pulayGram g r i j * cStar j) +
              (c j - cStar j) * (pulayGram g r j i * cStar i)) +
            (c i - cStar i) * pulayGram g r i j * (c j - cStar j)) := by
        refine Finset.sum_congr rfl ?_
        intro i _
        refine Finset.sum_congr rfl ?_
        intro j _
        exact hterm i j
    _ = (∑ i : Fin m, ∑ j : Fin m, cStar i * pulayGram g r i j * cStar j) +
          (∑ i : Fin m, ∑ j : Fin m,
            ((c i - cStar i) * (pulayGram g r i j * cStar j) +
              (c j - cStar j) * (pulayGram g r j i * cStar i))) +
          (∑ i : Fin m, ∑ j : Fin m,
            (c i - cStar i) * pulayGram g r i j * (c j - cStar j)) := by
        simp only [Finset.sum_add_distrib]
    _ = (∑ i : Fin m, ∑ j : Fin m, cStar i * pulayGram g r i j * cStar j) +
          2 * (∑ i : Fin m, (c i - cStar i) * (∑ j : Fin m, pulayGram g r i j * cStar j)) +
          (∑ i : Fin m, ∑ j : Fin m,
            (c i - cStar i) * pulayGram g r i j * (c j - cStar j)) := by
        congr 1
        congr 1
        have hcross1 :
            (∑ i : Fin m, ∑ j : Fin m, (c i - cStar i) * (pulayGram g r i j * cStar j)) =
              ∑ i : Fin m, (c i - cStar i) * (∑ j : Fin m, pulayGram g r i j * cStar j) := by
          refine Finset.sum_congr rfl ?_
          intro i _
          rw [← Finset.mul_sum]
        have hcross2 :
            (∑ i : Fin m, ∑ j : Fin m, (c j - cStar j) * (pulayGram g r j i * cStar i)) =
              ∑ i : Fin m, (c i - cStar i) * (∑ j : Fin m, pulayGram g r i j * cStar j) := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl ?_
          intro j _
          rw [← Finset.mul_sum]
        simp only [Finset.sum_add_distrib, hcross1, hcross2]
        ring

/-- **Pulay Pythagorean Identity:** If `(cStar, lam)` satisfies the DIIS KKT system
`∑ j, Bᵢⱼ c*ⱼ = λ` and `∑ i, c*ᵢ = 1`, then every affine `c` (`∑ i, cᵢ = 1`) splits
orthogonally as `‖R c‖_g² = ‖R c*‖_g² + ‖R (c - c*)‖_g²`. -/
theorem pulay_pythagorean_identity {m n : ℕ} (g : Fin n → ℝ)
    (r : Fin m → Fin n → ℝ) (c cStar : Fin m → ℝ) (lam : ℝ)
    (hc : ∑ i : Fin m, c i = 1) (hcStar : ∑ i : Fin m, cStar i = 1)
    (hkkt : ∀ i : Fin m, ∑ j : Fin m, pulayGram g r i j * cStar j = lam) :
    pulayQuad g r c =
      pulayQuad g r cStar + pulayQuad g r (fun i => c i - cStar i) := by
  have hcross :
      (∑ i : Fin m, (c i - cStar i) * (∑ j : Fin m, pulayGram g r i j * cStar j)) = 0 := by
    calc
      (∑ i : Fin m, (c i - cStar i) * (∑ j : Fin m, pulayGram g r i j * cStar j))
        = ∑ i : Fin m, (c i - cStar i) * lam := by
          refine Finset.sum_congr rfl ?_
          intro i _
          rw [hkkt i]
      _ = (∑ i : Fin m, (c i - cStar i)) * lam := by rw [← Finset.sum_mul]
      _ = ((∑ i : Fin m, c i) - (∑ i : Fin m, cStar i)) * lam := by
          rw [Finset.sum_sub_distrib]
      _ = 0 := by rw [hc, hcStar]; ring
  rw [pulayQuad_sub_expand, hcross]
  ring

/-- Global affine optimality: any KKT solution `cStar` minimizes `‖∑ᵢ cᵢ rᵢ‖_g²` over all
affine combinations `∑ᵢ cᵢ = 1`. -/
theorem pulay_kkt_global_min {m n : ℕ} {g : Fin n → ℝ} (hg : ∀ k, 0 < g k)
    (r : Fin m → Fin n → ℝ) (c cStar : Fin m → ℝ) (lam : ℝ)
    (hc : ∑ i : Fin m, c i = 1) (hcStar : ∑ i : Fin m, cStar i = 1)
    (hkkt : ∀ i : Fin m, ∑ j : Fin m, pulayGram g r i j * cStar j = lam) :
    pulayQuad g r cStar ≤ pulayQuad g r c := by
  rw [pulay_pythagorean_identity g r c cStar lam hc hcStar hkkt]
  have hnonneg : 0 ≤ pulayQuad g r (fun i => c i - cStar i) :=
    pulayQuad_nonneg hg r (fun i => c i - cStar i)
  linarith [hnonneg]

/-- Pulay DIIS strictly improves upon (never worsens) every stored history residual `r i₀`. -/
theorem pulay_le_every_iterate {m n : ℕ} {g : Fin n → ℝ} (hg : ∀ k, 0 < g k)
    (r : Fin m → Fin n → ℝ) (cStar : Fin m → ℝ) (lam : ℝ) (i₀ : Fin m)
    (hcStar : ∑ i : Fin m, cStar i = 1)
    (hkkt : ∀ i : Fin m, ∑ j : Fin m, pulayGram g r i j * cStar j = lam) :
    pulayQuad g r cStar ≤ metricNormSq g (r i₀) := by
  let e : Fin m → ℝ := fun i => if i = i₀ then 1 else 0
  have he : ∑ i : Fin m, e i = 1 := by
    simp [e]
  have hquad_e : pulayQuad g r e = metricNormSq g (r i₀) := by
    rw [pulayQuad_eq_metricNormSq]
    congr 1
    ext k
    unfold affineComb
    simp [e]
  calc
    pulayQuad g r cStar ≤ pulayQuad g r e :=
      pulay_kkt_global_min hg r e cStar lam he hcStar hkkt
    _ = metricNormSq g (r i₀) := hquad_e

/-- The Pulay KKT Lagrange multiplier `λ` equals the minimum squared residual norm `‖R c*‖_g²`. -/
theorem pulay_multiplier_eq_min_norm_sq {m n : ℕ} (g : Fin n → ℝ)
    (r : Fin m → Fin n → ℝ) (cStar : Fin m → ℝ) (lam : ℝ)
    (hcStar : ∑ i : Fin m, cStar i = 1)
    (hkkt : ∀ i : Fin m, ∑ j : Fin m, pulayGram g r i j * cStar j = lam) :
    lam = pulayQuad g r cStar := by
  unfold pulayQuad
  calc
    lam = (∑ i : Fin m, cStar i) * lam := by rw [hcStar, one_mul]
    _ = ∑ i : Fin m, cStar i * lam := Finset.sum_mul ..
    _ = ∑ i : Fin m, cStar i * (∑ j : Fin m, pulayGram g r i j * cStar j) := by
        refine Finset.sum_congr rfl ?_
        intro i _
        rw [hkkt i]
    _ = ∑ i : Fin m, ∑ j : Fin m, cStar i * pulayGram g r i j * cStar j := by
        refine Finset.sum_congr rfl ?_
        intro i _
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl ?_
        intro j _
        ring

/-- Uniqueness of the optimal Pulay extrapolation weights `c*` whenever the residual history
has strictly positive metric quadratic form on nonzero zero-sum perturbations. -/
theorem pulay_kkt_unique {m n : ℕ} {g : Fin n → ℝ} (hg : ∀ k, 0 < g k)
    (r : Fin m → Fin n → ℝ) (c₁ c₂ : Fin m → ℝ) (lam₁ lam₂ : ℝ)
    (hc₁ : ∑ i : Fin m, c₁ i = 1) (hc₂ : ∑ i : Fin m, c₂ i = 1)
    (hkkt₁ : ∀ i : Fin m, ∑ j : Fin m, pulayGram g r i j * c₁ j = lam₁)
    (hkkt₂ : ∀ i : Fin m, ∑ j : Fin m, pulayGram g r i j * c₂ j = lam₂)
    (hstrict : ∀ d : Fin m → ℝ, (∑ i : Fin m, d i = 0) → d ≠ 0 → 0 < pulayQuad g r d) :
    c₁ = c₂ := by
  have h12 : pulayQuad g r c₁ ≤ pulayQuad g r c₂ :=
    pulay_kkt_global_min hg r c₂ c₁ lam₁ hc₂ hc₁ hkkt₁
  have h21 : pulayQuad g r c₂ =
      pulayQuad g r c₁ + pulayQuad g r (fun i => c₂ i - c₁ i) :=
    pulay_pythagorean_identity g r c₂ c₁ lam₁ hc₂ hc₁ hkkt₁
  have hle_diff : pulayQuad g r c₂ ≤ pulayQuad g r c₁ :=
    pulay_kkt_global_min hg r c₁ c₂ lam₂ hc₁ hc₂ hkkt₂
  have hdiff_zero : pulayQuad g r (fun i => c₂ i - c₁ i) = 0 := by linarith [h12, h21, hle_diff]
  have hsum_diff : ∑ i : Fin m, (c₂ i - c₁ i) = 0 := by
    rw [Finset.sum_sub_distrib, hc₁, hc₂, sub_self]
  by_contra hne
  have hd_ne : (fun i => c₂ i - c₁ i) ≠ 0 := by
    intro hd
    apply hne
    ext i
    have hi : c₂ i - c₁ i = 0 := congrFun hd i
    linarith [hi]
  have hpos := hstrict (fun i => c₂ i - c₁ i) hsum_diff hd_ne
  linarith [hdiff_zero, hpos]

/-- Positive metric rescaling invariance: scaling the Dikin weights `g k ↦ α * g k` (`0 < α`)
rescales the Pulay KKT multiplier `λ ↦ α * λ` while preserving the exact optimal extrapolation
weights `cStar` and global optimality. -/
theorem pulay_kkt_metric_scale_invariant {m n : ℕ} {g : Fin n → ℝ} (hg : ∀ k, 0 < g k)
    {α : ℝ} (hα : 0 < α) (r : Fin m → Fin n → ℝ) (c cStar : Fin m → ℝ) (lam : ℝ)
    (hc : ∑ i : Fin m, c i = 1) (hcStar : ∑ i : Fin m, cStar i = 1)
    (hkkt : ∀ i : Fin m, ∑ j : Fin m, pulayGram g r i j * cStar j = lam) :
    (∀ i : Fin m, ∑ j : Fin m, pulayGram (fun k => α * g k) r i j * cStar j = α * lam) ∧
      pulayQuad (fun k => α * g k) r cStar ≤ pulayQuad (fun k => α * g k) r c := by
  have hgram : ∀ i j : Fin m, pulayGram (fun k => α * g k) r i j = α * pulayGram g r i j := by
    intro i j
    unfold pulayGram metricInner
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl ?_
    intro k _
    ring
  have hkkt' :
      ∀ i : Fin m, ∑ j : Fin m, pulayGram (fun k => α * g k) r i j * cStar j = α * lam := by
    intro i
    calc
      (∑ j : Fin m, pulayGram (fun k => α * g k) r i j * cStar j)
        = ∑ j : Fin m, α * (pulayGram g r i j * cStar j) := by
          refine Finset.sum_congr rfl ?_
          intro j _
          rw [hgram i j]
          ring
      _ = α * (∑ j : Fin m, pulayGram g r i j * cStar j) := (Finset.mul_sum ..).symm
      _ = α * lam := by rw [hkkt i]
  have hg' : ∀ k, 0 < α * g k := fun k => mul_pos hα (hg k)
  exact ⟨hkkt', pulay_kkt_global_min hg' r c cStar (α * lam) hc hcStar hkkt'⟩

end InfoGeometry.Optimization.PulayDIISAffineProjectionBridge
