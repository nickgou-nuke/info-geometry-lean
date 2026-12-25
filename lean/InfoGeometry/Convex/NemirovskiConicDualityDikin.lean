/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import InfoGeometry.Analysis.LogDetSelfConcordantBarrier
import InfoGeometry.Erlangen.BirkhoffHilbertConeMetric
import Mathlib.Analysis.Convex.Cone.Dual
import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Nemirovski Conic Duality, Central-Path Optimality, and Nesterov–Todd Dikin Regularity

This module formalizes Milestone M2 (Archetype A06) in native Mathlib v4.36.0:
1. **Conic Programming Duality (`ICMNemirovski` Thm 2.1):**
   - `PrimalConicProblem` and `DualConicProblem` over `ProperCone ℝ (Fin m → ℝ)` and
     `ProperCone.dual (dotProductBilin ℝ ℝ)`.
   - `conic_weak_duality`, `conic_zero_gap_iff_complementary_slackness`, and Strong Duality
     (`conic_strong_duality_primal_strict`, `conic_strong_duality_dual_strict`,
     `conic_strong_duality`) via Hahn–Banach hyperplane separation on `ProperCone`.
2. **Constructive Central-Path Optimality (`ϑ = m` on `orthantProperCone m`, `ϑ = n` on `PosDefCone n`):**
   - `orthant_central_path_optimality_gap`: explicit `-∑ ln x_i` barrier gradient bound `2m/t`.
   - `phi_log_homogeneous`: `phi (scalePosDef t ht A) = phi A - n * Real.log t` on `PosDefCone n`.
   - `posDefCone_gradPhi_sub_eq`, `posDefCone_gradPhi_sub_le`, and `sdp_central_path_optimality_gap`
     reusing `InfoGeometry.Analysis.SelfConcordant.gradPhi`.
3. **Real Nesterov–Todd Dikin Hessian Regularity (`Dikin2` Eq. 2 & Lemmas 2–3):**
   - On `Matrix (Fin n) (Fin n) ℝ` symmetric `PosDef`, given `‖B⁻¹/² (A - B) B⁻¹/²‖ ≤ r < 1`,
     proves `(1 - r) • 1 ≤ B⁻¹/² A B⁻¹/² ≤ (1 + r) • 1`, `A.PosDef`, and the Hessian quadratic
     sandwich `(1 - r)² * hessianQuad B⁻¹ H ≤ hessianQuad A⁻¹ H ≤ (1 - r)⁻² * hessianQuad B⁻¹ H`.
   - Proves the 1D Nesterov–Todd inequality `t - t^2 ≤ -Real.log (1 - t)` for `0 ≤ t < 1`
     together with exact geodesic integral identities.
   - Proves `Dikin2` Lemma 3 comparing the barrier Riemannian distance `d_s(x, y)` and
     `hilbertOrderDistance (orthantProperCone n) x y` on `ℝⁿ_{>0}`.

No `sorry`, `admit`, `native_decide`, or custom axioms are used.
-/

noncomputable section

open Matrix Set
open scoped BigOperators CStarAlgebra MatrixOrder Matrix.Norms.L2Operator

namespace InfoGeometry.Convex.NemirovskiConicDualityDikin

open InfoGeometry.Analysis.SelfConcordant
open InfoGeometry.Projective.GeneralHilbertConeMetric
open InfoGeometry.Erlangen.BirkhoffHilbertConeMetric

/-! ## Section 1: Continuous Perfect Pairing on `Fin m → ℝ` & Orthant Self-Duality -/

/-- The standard Euclidean dot product pairing on `Fin m → ℝ` as a continuous perfect pairing. -/
def dotProductPairing (m : ℕ) : (Fin m → ℝ) →ₗ[ℝ] (Fin m → ℝ) →ₗ[ℝ] ℝ :=
  dotProductBilin ℝ ℝ

private lemma dotProduct_continuous_uncurry (m : ℕ) :
    Continuous (fun p : (Fin m → ℝ) × (Fin m → ℝ) => dotProductPairing m p.1 p.2) := by
  change Continuous (fun p : (Fin m → ℝ) × (Fin m → ℝ) => ∑ i : Fin m, p.1 i * p.2 i)
  fun_prop

private lemma dotProduct_bijective_left (m : ℕ) :
    Function.Bijective (fun x : Fin m → ℝ =>
      ContinuousLinearMap.mk (dotProductPairing m x)
        ((dotProduct_continuous_uncurry m).comp (.prodMk_right x))) := by
  constructor
  · intro x y hxy
    funext i
    have hi := congrArg (fun f : StrongDual ℝ (Fin m → ℝ) => f (Pi.single i 1)) hxy
    simpa [dotProductPairing, dotProductBilin_apply_apply] using hi
  · intro f
    refine ⟨fun i => f (Pi.single i 1), ?_⟩
    ext y
    have hy : y = ∑ i : Fin m, y i • Pi.single i (1 : ℝ) := by
      funext j
      simp [Finset.sum_apply, Pi.single_apply]
    conv_rhs => rw [hy]
    simp [dotProductPairing, dotProductBilin_apply_apply, dotProduct, map_sum, map_smul, mul_comm]

private lemma dotProduct_bijective_right (m : ℕ) :
    Function.Bijective (fun y : Fin m → ℝ =>
      ContinuousLinearMap.mk ((dotProductPairing m).flip y)
        ((dotProduct_continuous_uncurry m).comp (.prodMk_left y))) := by
  constructor
  · intro x y hxy
    funext i
    have hi := congrArg (fun f : StrongDual ℝ (Fin m → ℝ) => f (Pi.single i 1)) hxy
    simpa [dotProductPairing, dotProductBilin_apply_apply, dotProduct_comm] using hi
  · intro f
    refine ⟨fun i => f (Pi.single i 1), ?_⟩
    ext x
    have hx : x = ∑ i : Fin m, x i • Pi.single i (1 : ℝ) := by
      funext j
      simp [Finset.sum_apply, Pi.single_apply]
    conv_rhs => rw [hx]
    simp [dotProductPairing, dotProductBilin_apply_apply, dotProduct, map_sum, map_smul]

instance instIsContPerfPairDotProduct (m : ℕ) :
    (dotProductPairing m).IsContPerfPair where
  continuous_uncurry := dotProduct_continuous_uncurry m
  bijective_left := dotProduct_bijective_left m
  bijective_right := dotProduct_bijective_right m

/-- Self-duality of the positive orthant `ℝᵐ_{≥0}` under `ProperCone.dual (dotProductPairing m)`. -/
theorem orthantProperCone_dual_eq (m : ℕ) :
    ProperCone.dual (dotProductPairing m) (orthantProperCone m : Set (Fin m → ℝ)) =
      orthantProperCone m := by
  ext y
  rw [ProperCone.mem_dual]
  constructor
  · intro hy i
    have hei : (Pi.single i (1 : ℝ) : Fin m → ℝ) ∈ (orthantProperCone m : Set (Fin m → ℝ)) := by
      intro j
      by_cases hij : j = i
      · subst hij; simp
      · simp [hij]
    have hdot := hy hei
    simpa [dotProductPairing, dotProductBilin_apply_apply] using hdot
  · intro hy x hx
    change 0 ≤ x ⬝ᵥ y
    exact Finset.sum_nonneg fun i _ => mul_nonneg (hx i) (hy i)

/-! ## Section 2: Conic Duality (`ICMNemirovski` Thm 2.1) -/

/-- A primal conic optimization problem `min c ⬝ᵥ x` subject to `A *ᵥ x - b ∈ K`. -/
structure PrimalConicProblem (m n : ℕ) where
  K : ProperCone ℝ (Fin m → ℝ)
  A : Matrix (Fin m) (Fin n) ℝ
  b : Fin m → ℝ
  c : Fin n → ℝ

/-- A dual conic optimization problem `max b ⬝ᵥ λ` subject to `Aᵀ *ᵥ λ = c`, `λ ∈ K_star`. -/
structure DualConicProblem (m n : ℕ) where
  K_star : ProperCone ℝ (Fin m → ℝ)
  A : Matrix (Fin m) (Fin n) ℝ
  b : Fin m → ℝ
  c : Fin n → ℝ

namespace PrimalConicProblem

/-- The conic dual associated with `P` via `ProperCone.dual (dotProductPairing m)`. -/
def toDual {m n : ℕ} (P : PrimalConicProblem m n) : DualConicProblem m n where
  K_star := ProperCone.dual (dotProductPairing m) (P.K : Set (Fin m → ℝ))
  A := P.A
  b := P.b
  c := P.c

/-- Primal feasibility: `A *ᵥ x - b ∈ K`. -/
def IsFeasible {m n : ℕ} (P : PrimalConicProblem m n) (x : Fin n → ℝ) : Prop :=
  P.A *ᵥ x - P.b ∈ (P.K : Set (Fin m → ℝ))

/-- Primal strict (Slater) feasibility: `A *ᵥ x - b ∈ interior K`. -/
def IsStrictlyFeasible {m n : ℕ} (P : PrimalConicProblem m n) (x : Fin n → ℝ) : Prop :=
  P.A *ᵥ x - P.b ∈ interior (P.K : Set (Fin m → ℝ))

/-- Primal optimal value `Opt(CP) = inf { c ⬝ᵥ x | IsFeasible P x }`. -/
def optVal {m n : ℕ} (P : PrimalConicProblem m n) : ℝ :=
  sInf { r : ℝ | ∃ x : Fin n → ℝ, P.IsFeasible x ∧ r = P.c ⬝ᵥ x }

end PrimalConicProblem

namespace DualConicProblem

/-- Dual feasibility: `Aᵀ *ᵥ λ = c` and `λ ∈ K_star`. -/
def IsFeasible {m n : ℕ} (D : DualConicProblem m n) (lam : Fin m → ℝ) : Prop :=
  D.Aᵀ *ᵥ lam = D.c ∧ lam ∈ (D.K_star : Set (Fin m → ℝ))

/-- Dual strict (Slater) feasibility: `Aᵀ *ᵥ λ = c` and `λ ∈ interior K_star`. -/
def IsStrictlyFeasible {m n : ℕ} (D : DualConicProblem m n) (lam : Fin m → ℝ) : Prop :=
  D.Aᵀ *ᵥ lam = D.c ∧ lam ∈ interior (D.K_star : Set (Fin m → ℝ))

/-- Dual optimal value `Opt(D) = sup { b ⬝ᵥ λ | IsFeasible D λ }`. -/
def optVal {m n : ℕ} (D : DualConicProblem m n) : ℝ :=
  sSup { r : ℝ | ∃ lam : Fin m → ℝ, D.IsFeasible lam ∧ r = D.b ⬝ᵥ lam }

end DualConicProblem

/-- Exact algebraic duality gap identity when `Aᵀ *ᵥ λ = c`. -/
theorem conic_duality_gap_identity {m n : ℕ} (P : PrimalConicProblem m n)
    {x : Fin n → ℝ} {lam : Fin m → ℝ} (hAT : P.Aᵀ *ᵥ lam = P.c) :
    P.c ⬝ᵥ x - P.b ⬝ᵥ lam = lam ⬝ᵥ (P.A *ᵥ x - P.b) := by
  have hdot : (P.Aᵀ *ᵥ lam) ⬝ᵥ x = lam ⬝ᵥ (P.A *ᵥ x) := by
    rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose]
  rw [← hAT, hdot, dotProduct_sub, dotProduct_comm P.b lam]

/-- **Weak Conic Duality (`ICMNemirovski` Thm 2.1(ii))**:
for every primal-feasible `x` and dual-feasible `λ`, `b ⬝ᵥ λ ≤ c ⬝ᵥ x`. -/
theorem conic_weak_duality {m n : ℕ} (P : PrimalConicProblem m n)
    {x : Fin n → ℝ} {lam : Fin m → ℝ}
    (hx : P.IsFeasible x) (hlam : P.toDual.IsFeasible lam) :
    P.b ⬝ᵥ lam ≤ P.c ⬝ᵥ x := by
  have hgap := conic_duality_gap_identity P (x := x) hlam.1
  have hnonneg : 0 ≤ lam ⬝ᵥ (P.A *ᵥ x - P.b) := by
    have hmem : lam ∈ ProperCone.dual (dotProductPairing m) (P.K : Set (Fin m → ℝ)) := hlam.2
    rw [ProperCone.mem_dual] at hmem
    rw [dotProduct_comm]
    exact hmem hx
  linarith [hgap, hnonneg]

/-- **Zero Duality Gap ↔ Complementary Slackness (`ICMNemirovski` Thm 2.1(iv))**. -/
theorem conic_zero_gap_iff_complementary_slackness {m n : ℕ} (P : PrimalConicProblem m n)
    {x : Fin n → ℝ} {lam : Fin m → ℝ}
    (hlam : P.toDual.IsFeasible lam) :
    P.c ⬝ᵥ x = P.b ⬝ᵥ lam ↔ lam ⬝ᵥ (P.A *ᵥ x - P.b) = 0 := by
  have hgap := conic_duality_gap_identity P (x := x) hlam.1
  constructor
  · intro h
    linarith [hgap, h]
  · intro h
    linarith [hgap, h]

private lemma linear_plus_const_nonneg_eq_zero {n : ℕ} (v : Fin n → ℝ) (d : ℝ)
    (h : ∀ x : Fin n → ℝ, 0 ≤ v ⬝ᵥ x + d) : v = 0 ∧ 0 ≤ d := by
  have hd : 0 ≤ d := by simpa using h 0
  have hv : v = 0 := by
    funext i
    by_contra hvi
    let x : Fin n → ℝ := ((-d - 1) / v i) • Pi.single i (1 : ℝ)
    have hx := h x
    have hdot : v ⬝ᵥ x = -d - 1 := by
      simp [x, dotProduct_smul, dotProduct_single, mul_one, div_mul_cancel₀ _ hvi]
    linarith [hx, hdot]
  exact ⟨hv, hd⟩

private lemma interior_dual_strictly_pos {m : ℕ} {K : ProperCone ℝ (Fin m → ℝ)}
    {ξ : Fin m → ℝ} (hξ : ξ ∈ interior (K : Set (Fin m → ℝ)))
    {lam : Fin m → ℝ} (hlam : lam ∈ ProperCone.dual (dotProductPairing m) (K : Set (Fin m → ℝ)))
    (hle : lam ⬝ᵥ ξ ≤ 0) : lam = 0 := by
  by_contra hne
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hξ)
  have hnorm_pos : 0 < ‖lam‖ := norm_pos_iff.mpr hne
  let δ : ℝ := ε / (2 * ‖lam‖)
  have hδ : 0 < δ := by dsimp [δ]; positivity
  have hmem : ξ - δ • lam ∈ (K : Set (Fin m → ℝ)) := by
    apply hball
    rw [Metric.mem_ball, dist_eq_norm]
    have hdiff : (ξ - δ • lam) - ξ = -(δ • lam) := by abel
    rw [hdiff, norm_neg, norm_smul, Real.norm_eq_abs, abs_of_pos hδ]
    dsimp [δ]
    field_simp [hnorm_pos.ne']
    linarith
  rw [ProperCone.mem_dual] at hlam
  have hdot := hlam hmem
  change 0 ≤ (ξ - δ • lam) ⬝ᵥ lam at hdot
  have hexp : (ξ - δ • lam) ⬝ᵥ lam = lam ⬝ᵥ ξ - δ * (lam ⬝ᵥ lam) := by
    rw [sub_dotProduct, smul_dotProduct, dotProduct_comm ξ lam, smul_eq_mul]
  have hsum_pos : 0 < lam ⬝ᵥ lam := by
    obtain ⟨i, hi⟩ := Function.ne_iff.mp hne
    have hsq : 0 < lam i * lam i := mul_self_pos.mpr hi
    exact lt_of_lt_of_le hsq
      (Finset.single_le_sum (fun j _ => mul_self_nonneg (lam j)) (Finset.mem_univ i))
  linarith [hdot, hexp, hle, mul_pos hδ hsum_pos]

private lemma strongDual_prod_decompose {m : ℕ}
    (F : StrongDual ℝ ((Fin m → ℝ) × ℝ)) :
    ∃ (w : Fin m → ℝ) (μ : ℝ), ∀ (ξ : Fin m → ℝ) (r : ℝ), F (ξ, r) = w ⬝ᵥ ξ + μ * r := by
  let w : Fin m → ℝ := fun i => F (Pi.single i 1, 0)
  let μ : ℝ := F (0, 1)
  refine ⟨w, μ, fun ξ r => ?_⟩
  have hξ : ξ = ∑ i : Fin m, ξ i • Pi.single i (1 : ℝ) := by
    funext j
    simp [Finset.sum_apply, Pi.single_apply]
  have hsplit : (ξ, r) = (∑ i : Fin m, ξ i • (Pi.single i (1 : ℝ), (0 : ℝ))) + r • (0, (1 : ℝ)) := by
    ext i
    · simp only [Prod.fst_add, Prod.fst_sum, Prod.smul_fst, smul_zero, add_zero]
      conv_lhs => rw [hξ]
    · simp [Prod.snd_sum]
  conv_lhs => rw [hsplit]
  rw [map_add, map_sum, map_smul, smul_eq_mul, mul_comm r μ]
  congr 1
  simp only [dotProduct, w]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_smul, smul_eq_mul, mul_comm]

/-- **Strong Conic Duality under Primal Strict Feasibility (`ICMNemirovski` Thm 2.1(iii))**:
if `P` is strictly feasible and bounded below, then the dual is solvable and
`Opt(CP) = Opt(D)`. -/
theorem conic_strong_duality_primal_strict {m n : ℕ} (P : PrimalConicProblem m n)
    (hslater : ∃ x₀ : Fin n → ℝ, P.IsStrictlyFeasible x₀)
    (hbdd : ∃ α : ℝ, ∀ x : Fin n → ℝ, P.IsFeasible x → α ≤ P.c ⬝ᵥ x) :
    (∃ lam : Fin m → ℝ, P.toDual.IsFeasible lam ∧ P.b ⬝ᵥ lam = P.optVal) ∧
      P.optVal = P.toDual.optVal := by
  obtain ⟨x₀, hx₀⟩ := hslater
  obtain ⟨α, hα⟩ := hbdd
  let S_primal : Set ℝ := { r : ℝ | ∃ x : Fin n → ℝ, P.IsFeasible x ∧ r = P.c ⬝ᵥ x }
  have hS_ne : S_primal.Nonempty := ⟨P.c ⬝ᵥ x₀, x₀, interior_subset hx₀, rfl⟩
  have hS_bdd : BddBelow S_primal := by
    refine ⟨α, ?_⟩
    rintro r ⟨x, hx, rfl⟩
    exact hα x hx
  have hopt_le : ∀ x : Fin n → ℝ, P.IsFeasible x → P.optVal ≤ P.c ⬝ᵥ x := fun x hx =>
    csInf_le hS_bdd ⟨x, hx, rfl⟩
  let s : Set ((Fin m → ℝ) × ℝ) := (P.K : Set (Fin m → ℝ)) ×ˢ Set.Ici (0 : ℝ)
  let t : Set ((Fin m → ℝ) × ℝ) :=
    { p : (Fin m → ℝ) × ℝ | ∃ x : Fin n → ℝ, p = (P.A *ᵥ x - P.b, P.optVal - P.c ⬝ᵥ x) }
  have hs_conv : Convex ℝ s := P.K.convex.prod (convex_Ici 0)
  have ht_conv : Convex ℝ t := by
    rintro _ ⟨x₁, rfl⟩ _ ⟨x₂, rfl⟩ a b ha hb hab
    refine ⟨a • x₁ + b • x₂, ?_⟩
    ext i
    · change (a • (P.A *ᵥ x₁ - P.b) + b • (P.A *ᵥ x₂ - P.b)) i =
          (P.A *ᵥ (a • x₁ + b • x₂) - P.b) i
      simp only [Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul,
        Matrix.mulVec_add, Matrix.mulVec_smul]
      have h2 : a * P.b i + b * P.b i = (a + b) * P.b i := by ring
      rw [hab, one_mul] at h2
      linarith
    · change a * (P.optVal - P.c ⬝ᵥ x₁) + b * (P.optVal - P.c ⬝ᵥ x₂) =
          P.optVal - P.c ⬝ᵥ (a • x₁ + b • x₂)
      rw [dotProduct_add, dotProduct_smul, dotProduct_smul, smul_eq_mul, smul_eq_mul]
      calc
        a * (P.optVal - P.c ⬝ᵥ x₁) + b * (P.optVal - P.c ⬝ᵥ x₂)
            = (a + b) * P.optVal - (a * (P.c ⬝ᵥ x₁) + b * (P.c ⬝ᵥ x₂)) := by ring
        _ = P.optVal - (a * (P.c ⬝ᵥ x₁) + b * (P.c ⬝ᵥ x₂)) := by rw [hab, one_mul]
  have hs_int_eq : interior s = interior (P.K : Set (Fin m → ℝ)) ×ˢ Set.Ioi (0 : ℝ) := by
    rw [interior_prod_eq, interior_Ici]
  have hs_int_ne : (interior s).Nonempty := by
    rw [hs_int_eq]
    exact ⟨(P.A *ᵥ x₀ - P.b, 1), hx₀, by norm_num⟩
  have ht_ne : t.Nonempty := ⟨(P.A *ᵥ x₀ - P.b, P.optVal - P.c ⬝ᵥ x₀), x₀, rfl⟩
  have hdisj : Disjoint (interior s) t := by
    rw [Set.disjoint_left]
    rintro ⟨ξ, r⟩ hmem_int ⟨x, heq⟩
    rw [hs_int_eq] at hmem_int
    have hξ_eq : ξ = P.A *ᵥ x - P.b := congrArg Prod.fst heq
    have hr_eq : r = P.optVal - P.c ⬝ᵥ x := congrArg Prod.snd heq
    have hx_feas : P.IsFeasible x := by
      change P.A *ᵥ x - P.b ∈ (P.K : Set (Fin m → ℝ))
      rw [← hξ_eq]
      exact interior_subset hmem_int.1
    have hle : P.optVal ≤ P.c ⬝ᵥ x := hopt_le x hx_feas
    have hr_pos : 0 < r := hmem_int.2
    linarith [hr_eq, hle, hr_pos]
  obtain ⟨F, u, hFne, hs_le, ht_ge⟩ :=
    geometric_hahn_banach_of_nonempty_interior hs_conv ht_conv hdisj hs_int_ne ht_ne
  obtain ⟨w, μ, hF_eq⟩ := strongDual_prod_decompose F
  have hu_nonneg : 0 ≤ u := by
    have h0 : (0 : (Fin m → ℝ) × ℝ) ∈ s := ⟨P.K.zero_mem, (le_refl (0 : ℝ))⟩
    have hF0 := hs_le _ h0
    simpa using hF0
  have hs_nonpos : ∀ p ∈ s, F p ≤ 0 := by
    intro p hp
    by_contra hpos
    have hFp : 0 < F p := lt_of_not_ge hpos
    let c : ℝ := (u + 1) / F p
    have hc : 0 < c := div_pos (by linarith) hFp
    have hcp : c • p ∈ s := ⟨P.K.smul_mem hp.1 hc.le, mul_nonneg hc.le hp.2⟩
    have hle := hs_le _ hcp
    rw [map_smul, smul_eq_mul] at hle
    have hval : c * F p = u + 1 := div_mul_cancel₀ _ hFp.ne'
    linarith [hle, hval]
  let lam0 : Fin m → ℝ := -w
  let ν : ℝ := -μ
  have hlam0_dual : lam0 ∈ ProperCone.dual (dotProductPairing m) (P.K : Set (Fin m → ℝ)) := by
    rw [ProperCone.mem_dual]
    intro ξ hξ
    have hp : (ξ, (0 : ℝ)) ∈ s := ⟨hξ, (le_refl (0 : ℝ))⟩
    have hle := hs_nonpos _ hp
    rw [hF_eq, mul_zero, add_zero, dotProduct_comm] at hle
    change 0 ≤ ξ ⬝ᵥ (-w)
    rw [dotProduct_neg]
    linarith
  have hν_nonneg : 0 ≤ ν := by
    have hp : ((0 : Fin m → ℝ), (1 : ℝ)) ∈ s := ⟨P.K.zero_mem, by norm_num⟩
    have hle := hs_nonpos _ hp
    rw [hF_eq, dotProduct_zero, zero_add, mul_one] at hle
    linarith
  have ht_ineq : ∀ x : Fin n → ℝ, 0 ≤ (ν • P.c - P.Aᵀ *ᵥ lam0) ⬝ᵥ x +
      (lam0 ⬝ᵥ P.b - ν * P.optVal) := by
    intro x
    have hp : (P.A *ᵥ x - P.b, P.optVal - P.c ⬝ᵥ x) ∈ t := ⟨x, rfl⟩
    have hge := le_trans hu_nonneg (ht_ge _ hp)
    rw [hF_eq] at hge
    have hdot : w ⬝ᵥ (P.A *ᵥ x - P.b) = -(lam0 ⬝ᵥ (P.A *ᵥ x - P.b)) := by
      have hw : w = -lam0 := (neg_neg w).symm
      rw [hw, neg_dotProduct]
    have hAT : lam0 ⬝ᵥ (P.A *ᵥ x) = (P.Aᵀ *ᵥ lam0) ⬝ᵥ x := by
      rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose]
    have hrew : (ν • P.c - P.Aᵀ *ᵥ lam0) ⬝ᵥ x + (lam0 ⬝ᵥ P.b - ν * P.optVal) =
        w ⬝ᵥ (P.A *ᵥ x - P.b) + μ * (P.optVal - P.c ⬝ᵥ x) := by
      rw [hdot, dotProduct_sub, hAT, sub_dotProduct, smul_dotProduct, smul_eq_mul]
      have hμ : μ = -ν := (neg_neg μ).symm
      rw [hμ]
      ring
    linarith [hge, hrew]
  obtain ⟨hlin, hconst⟩ := linear_plus_const_nonneg_eq_zero _ _ ht_ineq
  have hAT_eq : P.Aᵀ *ᵥ lam0 = ν • P.c := (sub_eq_zero.mp hlin).symm
  have hν_pos : 0 < ν := by
    rcases eq_or_lt_of_le hν_nonneg with hν0 | hνp
    · exfalso
      have hAT0 : P.Aᵀ *ᵥ lam0 = 0 := by rw [hAT_eq, ← hν0, zero_smul]
      have hconst0 : 0 ≤ lam0 ⬝ᵥ P.b := by
        rw [← hν0, zero_mul, sub_zero] at hconst
        exact hconst
      have hdot0 : lam0 ⬝ᵥ (P.A *ᵥ x₀ - P.b) ≤ 0 := by
        have h1 : lam0 ⬝ᵥ (P.A *ᵥ x₀ - P.b) = (P.Aᵀ *ᵥ lam0) ⬝ᵥ x₀ - lam0 ⬝ᵥ P.b := by
          rw [dotProduct_sub, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose]
        rw [h1, hAT0, zero_dotProduct, zero_sub]
        linarith [hconst0]
      have hlam0_zero : lam0 = 0 := interior_dual_strictly_pos hx₀ hlam0_dual hdot0
      apply hFne
      refine ContinuousLinearMap.ext fun p => ?_
      rcases p with ⟨ξ, r⟩
      change F (ξ, r) = 0
      rw [hF_eq]
      have hw0 : w = 0 := by
        have : w = -lam0 := (neg_neg w).symm
        rw [this, hlam0_zero, neg_zero]
      have hμ0 : μ = 0 := by linarith [hν0]
      simp [hw0, hμ0]
    · exact hνp
  let lam : Fin m → ℝ := ν⁻¹ • lam0
  have hlam_cone : lam ∈ (P.toDual.K_star : Set (Fin m → ℝ)) :=
    P.toDual.K_star.smul_mem hlam0_dual (inv_pos.mpr hν_pos).le
  have hlam_AT : P.Aᵀ *ᵥ lam = P.c := by
    change P.Aᵀ *ᵥ (ν⁻¹ • lam0) = P.c
    rw [Matrix.mulVec_smul, hAT_eq, smul_smul, inv_mul_cancel₀ hν_pos.ne', one_smul]
  have hlam_feas : P.toDual.IsFeasible lam := ⟨hlam_AT, hlam_cone⟩
  have hlam_ge : P.optVal ≤ P.b ⬝ᵥ lam := by
    have hmul : ν⁻¹ * (ν * P.optVal) ≤ ν⁻¹ * (lam0 ⬝ᵥ P.b) :=
      mul_le_mul_of_nonneg_left (by linarith [hconst]) (inv_pos.mpr hν_pos).le
    have hlhs : ν⁻¹ * (ν * P.optVal) = P.optVal := by
      rw [← mul_assoc, inv_mul_cancel₀ hν_pos.ne', one_mul]
    have hrhs : ν⁻¹ * (lam0 ⬝ᵥ P.b) = P.b ⬝ᵥ lam := by
      rw [dotProduct_comm P.b lam]
      change ν⁻¹ * (lam0 ⬝ᵥ P.b) = (ν⁻¹ • lam0) ⬝ᵥ P.b
      rw [smul_dotProduct, smul_eq_mul]
    linarith [hmul, hlhs, hrhs]
  have hlam_le : P.b ⬝ᵥ lam ≤ P.optVal := by
    apply le_csInf hS_ne
    rintro r ⟨x, hx, rfl⟩
    exact conic_weak_duality P hx hlam_feas
  have heq : P.b ⬝ᵥ lam = P.optVal := le_antisymm hlam_le hlam_ge
  refine ⟨⟨lam, hlam_feas, heq⟩, ?_⟩
  let S_dual : Set ℝ := { r : ℝ | ∃ l : Fin m → ℝ, P.toDual.IsFeasible l ∧ r = P.b ⬝ᵥ l }
  have hSd_ne : S_dual.Nonempty := ⟨P.b ⬝ᵥ lam, lam, hlam_feas, rfl⟩
  have hSd_bdd : BddAbove S_dual := by
    refine ⟨P.c ⬝ᵥ x₀, ?_⟩
    rintro r ⟨l, hl, rfl⟩
    exact conic_weak_duality P (interior_subset hx₀) hl
  have hsup_le : P.toDual.optVal ≤ P.optVal := by
    apply csSup_le hSd_ne
    rintro r ⟨l, hl, rfl⟩
    apply le_csInf hS_ne
    rintro s' ⟨x, hx, rfl⟩
    exact conic_weak_duality P hx hl
  have hle_sup : P.optVal ≤ P.toDual.optVal := by
    rw [← heq]
    exact le_csSup hSd_bdd ⟨lam, hlam_feas, rfl⟩
  exact le_antisymm hle_sup hsup_le

private lemma vec_mem_range_mulVec_of_dotProduct_ker {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (v : Fin m → ℝ) (hker : ∀ z : Fin m → ℝ, Aᵀ *ᵥ z = 0 → v ⬝ᵥ z = 0) :
    ∃ x : Fin n → ℝ, A *ᵥ x = v := by
  let L : (Fin n → ℝ) →ₗ[ℝ] (Fin m → ℝ) := A.mulVecLin
  by_contra hnot
  have hv_notin : v ∉ (LinearMap.range L : Set (Fin m → ℝ)) := by
    intro ⟨x, hx⟩
    exact hnot ⟨x, hx⟩
  have hclosed : IsClosed (LinearMap.range L : Set (Fin m → ℝ)) :=
    (LinearMap.range L).isClosed_of_finiteDimensional
  obtain ⟨f, u, hrange, hv_gt⟩ :=
    geometric_hahn_banach_closed_point (LinearMap.range L).convex hclosed hv_notin
  let z : Fin m → ℝ := fun i => f (Pi.single i 1)
  have hf_eq : ∀ y : Fin m → ℝ, f y = z ⬝ᵥ y := by
    intro y
    have hy : y = ∑ i : Fin m, y i • Pi.single i (1 : ℝ) := by
      funext j
      simp [Finset.sum_apply, Pi.single_apply]
    conv_lhs => rw [hy]
    simp [z, dotProduct, map_sum, map_smul, mul_comm]
  have hzero_on_range : ∀ x : Fin n → ℝ, z ⬝ᵥ (A *ᵥ x) = 0 := by
    intro x
    by_contra hne
    let c : ℝ := (u + 1) / (z ⬝ᵥ (A *ᵥ x))
    have hmem : A *ᵥ (c • x) ∈ (LinearMap.range L : Set (Fin m → ℝ)) := ⟨c • x, rfl⟩
    have hlt := hrange _ hmem
    rw [hf_eq, Matrix.mulVec_smul, dotProduct_smul, smul_eq_mul,
      div_mul_cancel₀ _ hne] at hlt
    linarith
  have hATz : Aᵀ *ᵥ z = 0 := by
    funext j
    have hj := hzero_on_range (Pi.single j 1)
    have hdot : (Aᵀ *ᵥ z) j = z ⬝ᵥ (A *ᵥ Pi.single j 1) := by
      have h1 : (Aᵀ *ᵥ z) ⬝ᵥ Pi.single j (1 : ℝ) = z ⬝ᵥ (A *ᵥ Pi.single j 1) := by
        rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose]
      simpa using h1
    rw [hdot, hj]
    rfl
  have h0 := hker z hATz
  have h0_range : (0 : Fin m → ℝ) ∈ (LinearMap.range L : Set (Fin m → ℝ)) :=
    (LinearMap.range L).zero_mem
  have hu_pos : 0 < u := by simpa using hrange 0 h0_range
  rw [hf_eq, dotProduct_comm z v, h0] at hv_gt
  linarith

/-- **Strong Conic Duality under Dual Strict Feasibility (`ICMNemirovski` Thm 2.1(iii))**:
if the dual is strictly feasible and bounded above, then the primal is solvable and
`Opt(CP) = Opt(D)`. Uses `ProperCone.dual_dual_flip` (`ProperCone.hyperplane_separation_point`). -/
theorem conic_strong_duality_dual_strict {m n : ℕ} (P : PrimalConicProblem m n)
    (hslater : ∃ lam₀ : Fin m → ℝ, P.toDual.IsStrictlyFeasible lam₀)
    (hbdd : ∃ β : ℝ, ∀ lam : Fin m → ℝ, P.toDual.IsFeasible lam → P.b ⬝ᵥ lam ≤ β) :
    (∃ x : Fin n → ℝ, P.IsFeasible x ∧ P.c ⬝ᵥ x = P.toDual.optVal) ∧
      P.optVal = P.toDual.optVal := by
  obtain ⟨lam₀, hlam₀_AT, hlam₀_int⟩ := hslater
  change P.Aᵀ *ᵥ lam₀ = P.c at hlam₀_AT
  obtain ⟨β, hβ⟩ := hbdd
  let S_dual : Set ℝ := { r : ℝ | ∃ lam : Fin m → ℝ, P.toDual.IsFeasible lam ∧ r = P.b ⬝ᵥ lam }
  have hSd_ne : S_dual.Nonempty := ⟨P.b ⬝ᵥ lam₀, lam₀, ⟨hlam₀_AT, interior_subset hlam₀_int⟩, rfl⟩
  have hSd_bdd : BddAbove S_dual := by
    refine ⟨β, ?_⟩
    rintro r ⟨lam, hlam, rfl⟩
    exact hβ lam hlam
  have hle_opt : ∀ lam : Fin m → ℝ, P.toDual.IsFeasible lam → P.b ⬝ᵥ lam ≤ P.toDual.optVal :=
    fun lam hlam => le_csSup hSd_bdd ⟨lam, hlam, rfl⟩
  let s : Set ((Fin m → ℝ) × ℝ) := (P.toDual.K_star : Set (Fin m → ℝ)) ×ˢ Set.Ici (0 : ℝ)
  let t : Set ((Fin m → ℝ) × ℝ) :=
    { p : (Fin m → ℝ) × ℝ | ∃ lam : Fin m → ℝ,
        P.Aᵀ *ᵥ lam = P.c ∧ p = (lam, P.b ⬝ᵥ lam - P.toDual.optVal) }
  have hs_conv : Convex ℝ s := P.toDual.K_star.convex.prod (convex_Ici 0)
  have ht_conv : Convex ℝ t := by
    rintro _ ⟨l₁, hl₁, rfl⟩ _ ⟨l₂, hl₂, rfl⟩ a b ha hb hab
    refine ⟨a • l₁ + b • l₂, ?_, ?_⟩
    · rw [Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul, hl₁, hl₂, ← add_smul, hab,
        one_smul]
    · ext i
      · rfl
      · change a * (P.b ⬝ᵥ l₁ - P.toDual.optVal) + b * (P.b ⬝ᵥ l₂ - P.toDual.optVal) =
            P.b ⬝ᵥ (a • l₁ + b • l₂) - P.toDual.optVal
        rw [dotProduct_add, dotProduct_smul, dotProduct_smul, smul_eq_mul, smul_eq_mul]
        calc
          a * (P.b ⬝ᵥ l₁ - P.toDual.optVal) + b * (P.b ⬝ᵥ l₂ - P.toDual.optVal)
              = a * (P.b ⬝ᵥ l₁) + b * (P.b ⬝ᵥ l₂) - (a + b) * P.toDual.optVal := by ring
          _ = a * (P.b ⬝ᵥ l₁) + b * (P.b ⬝ᵥ l₂) - P.toDual.optVal := by rw [hab, one_mul]
  have hs_int_eq : interior s = interior (P.toDual.K_star : Set (Fin m → ℝ)) ×ˢ Set.Ioi (0 : ℝ) := by
    rw [interior_prod_eq, interior_Ici]
  have hs_int_ne : (interior s).Nonempty := by
    rw [hs_int_eq]
    exact ⟨(lam₀, 1), hlam₀_int, by norm_num⟩
  have ht_ne : t.Nonempty := ⟨(lam₀, P.b ⬝ᵥ lam₀ - P.toDual.optVal), lam₀, hlam₀_AT, rfl⟩
  have hdisj : Disjoint (interior s) t := by
    rw [Set.disjoint_left]
    rintro ⟨lam, r⟩ hmem_int ⟨lam', hAT', heq⟩
    rw [hs_int_eq] at hmem_int
    have hl_eq : lam = lam' := congrArg Prod.fst heq
    have hr_eq : r = P.b ⬝ᵥ lam' - P.toDual.optVal := congrArg Prod.snd heq
    have hlam_feas : P.toDual.IsFeasible lam' := by
      refine ⟨hAT', ?_⟩
      rw [← hl_eq]
      exact interior_subset hmem_int.1
    have hle := hle_opt lam' hlam_feas
    have hr_pos : 0 < r := hmem_int.2
    linarith [hr_eq, hle, hr_pos]
  obtain ⟨F, u, hFne, hs_le, ht_ge⟩ :=
    geometric_hahn_banach_of_nonempty_interior hs_conv ht_conv hdisj hs_int_ne ht_ne
  obtain ⟨w, μ, hF_eq⟩ := strongDual_prod_decompose F
  have hu_nonneg : 0 ≤ u := by
    have h0 : (0 : (Fin m → ℝ) × ℝ) ∈ s := ⟨P.toDual.K_star.zero_mem, (le_refl (0 : ℝ))⟩
    simpa using hs_le _ h0
  have hs_nonpos : ∀ p ∈ s, F p ≤ 0 := by
    intro p hp
    by_contra hpos
    have hFp : 0 < F p := lt_of_not_ge hpos
    let c : ℝ := (u + 1) / F p
    have hc : 0 < c := div_pos (by linarith) hFp
    have hcp : c • p ∈ s := ⟨P.toDual.K_star.smul_mem hp.1 hc.le, mul_nonneg hc.le hp.2⟩
    have hle := hs_le _ hcp
    rw [map_smul, smul_eq_mul, div_mul_cancel₀ _ hFp.ne'] at hle
    linarith
  let ξ0 : Fin m → ℝ := -w
  let ν : ℝ := -μ
  have hξ0_K : ξ0 ∈ (P.K : Set (Fin m → ℝ)) := by
    have hdouble : ξ0 ∈ ProperCone.dual (dotProductPairing m).flip
        (ProperCone.dual (dotProductPairing m) (P.K : Set (Fin m → ℝ)) : Set (Fin m → ℝ)) := by
      rw [ProperCone.mem_dual]
      intro lam hlam
      have hp : (lam, (0 : ℝ)) ∈ s := ⟨hlam, (le_refl (0 : ℝ))⟩
      have hle := hs_nonpos _ hp
      rw [hF_eq, mul_zero, add_zero] at hle
      change 0 ≤ (-w) ⬝ᵥ lam
      rw [neg_dotProduct]
      linarith
    rw [ProperCone.dual_flip_dual] at hdouble
    exact hdouble
  have hν_nonneg : 0 ≤ ν := by
    have hp : ((0 : Fin m → ℝ), (1 : ℝ)) ∈ s := ⟨P.toDual.K_star.zero_mem, by norm_num⟩
    have hle := hs_nonpos _ hp
    rw [hF_eq, dotProduct_zero, zero_add, mul_one] at hle
    linarith
  have ht_z : ∀ z : Fin m → ℝ, P.Aᵀ *ᵥ z = 0 → (ξ0 + ν • P.b) ⬝ᵥ z = 0 := by
    intro z hz
    by_contra hne
    let α : ℝ := -(F (lam₀, P.b ⬝ᵥ lam₀ - P.toDual.optVal) + 1) / (-(ξ0 + ν • P.b) ⬝ᵥ z)
    have hden_ne : -(ξ0 + ν • P.b) ⬝ᵥ z ≠ 0 := by
      intro h0
      apply hne
      have : (-(ξ0 + ν • P.b)) ⬝ᵥ z = 0 := h0
      rw [neg_dotProduct] at this
      linarith
    have hAT_comb : P.Aᵀ *ᵥ (lam₀ + α • z) = P.c := by
      rw [Matrix.mulVec_add, Matrix.mulVec_smul, hlam₀_AT, hz, smul_zero, add_zero]
    have hmem_t : (lam₀ + α • z, P.b ⬝ᵥ (lam₀ + α • z) - P.toDual.optVal) ∈ t :=
      ⟨lam₀ + α • z, hAT_comb, rfl⟩
    have hge := le_trans hu_nonneg (ht_ge _ hmem_t)
    rw [hF_eq] at hge
    have hrew : w ⬝ᵥ (lam₀ + α • z) + μ * (P.b ⬝ᵥ (lam₀ + α • z) - P.toDual.optVal) =
        F (lam₀, P.b ⬝ᵥ lam₀ - P.toDual.optVal) + α * (-(ξ0 + ν • P.b) ⬝ᵥ z) := by
      rw [hF_eq, dotProduct_add, dotProduct_add, dotProduct_smul, dotProduct_smul,
        smul_eq_mul, smul_eq_mul]
      have hw : w = -ξ0 := (neg_neg w).symm
      have hμ : μ = -ν := (neg_neg μ).symm
      have hdot_expand : -(ξ0 + ν • P.b) ⬝ᵥ z = -(ξ0 ⬝ᵥ z + ν * (P.b ⬝ᵥ z)) := by
        rw [neg_dotProduct, add_dotProduct, smul_dotProduct, smul_eq_mul]
      have hneg_xi : (-ξ0) ⬝ᵥ lam₀ = -(ξ0 ⬝ᵥ lam₀) := neg_dotProduct ξ0 lam₀
      have hneg_xiz : (-ξ0) ⬝ᵥ z = -(ξ0 ⬝ᵥ z) := neg_dotProduct ξ0 z
      rw [hw, hμ, hneg_xi, hneg_xiz, hdot_expand]
      ring
    rw [hrew, div_mul_cancel₀ _ hden_ne] at hge
    linarith
  have hν_pos : 0 < ν := by
    rcases eq_or_lt_of_le hν_nonneg with hν0 | hνp
    · exfalso
      have hker0 : ∀ z : Fin m → ℝ, P.Aᵀ *ᵥ z = 0 → ξ0 ⬝ᵥ z = 0 := by
        intro z hz
        have := ht_z z hz
        rwa [← hν0, zero_smul, add_zero] at this
      obtain ⟨x_aux, hx_aux⟩ := vec_mem_range_mulVec_of_dotProduct_ker P.A ξ0 hker0
      have hmem0 : (lam₀, P.b ⬝ᵥ lam₀ - P.toDual.optVal) ∈ t := ⟨lam₀, hlam₀_AT, rfl⟩
      have hge0 := le_trans hu_nonneg (ht_ge _ hmem0)
      rw [hF_eq] at hge0
      have hμ0 : μ = 0 := by linarith [hν0]
      have hw0 : w = -ξ0 := (neg_neg w).symm
      rw [hμ0, zero_mul, add_zero, hw0, neg_dotProduct] at hge0
      have hξ0_le : ξ0 ⬝ᵥ lam₀ ≤ 0 := by linarith [hge0]
      have hlam₀_dual : lam₀ ∈ interior (ProperCone.dual (dotProductPairing m)
          (P.K : Set (Fin m → ℝ)) : Set (Fin m → ℝ)) := hlam₀_int
      have hξ0_zero : ξ0 = 0 := by
        by_contra hne
        obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hlam₀_dual)
        have hnorm_pos : 0 < ‖ξ0‖ := norm_pos_iff.mpr hne
        let δ : ℝ := ε / (2 * ‖ξ0‖)
        have hδ : 0 < δ := by dsimp [δ]; positivity
        have hmem_l : lam₀ - δ • ξ0 ∈ ProperCone.dual (dotProductPairing m)
            (P.K : Set (Fin m → ℝ)) := by
          apply hball
          rw [Metric.mem_ball, dist_eq_norm]
          have hdiff : (lam₀ - δ • ξ0) - lam₀ = -(δ • ξ0) := by abel
          rw [hdiff, norm_neg, norm_smul, Real.norm_eq_abs, abs_of_pos hδ]
          dsimp [δ]
          field_simp [hnorm_pos.ne']
          linarith
        rw [ProperCone.mem_dual] at hmem_l
        have hdot := hmem_l hξ0_K
        change 0 ≤ ξ0 ⬝ᵥ (lam₀ - δ • ξ0) at hdot
        rw [dotProduct_sub, dotProduct_smul, smul_eq_mul] at hdot
        have hsum_pos : 0 < ξ0 ⬝ᵥ ξ0 := by
          obtain ⟨i, hi⟩ := Function.ne_iff.mp hne
          exact lt_of_lt_of_le (mul_self_pos.mpr hi)
            (Finset.single_le_sum (fun j _ => mul_self_nonneg (ξ0 j)) (Finset.mem_univ i))
        linarith [hdot, hξ0_le, mul_pos hδ hsum_pos]
      apply hFne
      refine ContinuousLinearMap.ext fun p => ?_
      rcases p with ⟨lam, r⟩
      change F (lam, r) = 0
      rw [hF_eq, hw0, hξ0_zero, neg_zero, hμ0]
      simp
    · exact hνp
  obtain ⟨x_raw, hx_raw⟩ := vec_mem_range_mulVec_of_dotProduct_ker P.A (ξ0 + ν • P.b) ht_z
  let x : Fin n → ℝ := ν⁻¹ • x_raw
  have hx_slack : P.A *ᵥ x - P.b = ν⁻¹ • ξ0 := by
    change P.A *ᵥ (ν⁻¹ • x_raw) - P.b = ν⁻¹ • ξ0
    rw [Matrix.mulVec_smul, hx_raw, smul_add, smul_smul, inv_mul_cancel₀ hν_pos.ne', one_smul]
    abel
  have hx_feas : P.IsFeasible x := by
    change P.A *ᵥ x - P.b ∈ (P.K : Set (Fin m → ℝ))
    rw [hx_slack]
    exact P.K.smul_mem hξ0_K (inv_pos.mpr hν_pos).le
  have hcx_le : P.c ⬝ᵥ x ≤ P.toDual.optVal := by
    have hmem0 : (lam₀, P.b ⬝ᵥ lam₀ - P.toDual.optVal) ∈ t := ⟨lam₀, hlam₀_AT, rfl⟩
    have hge0 := le_trans hu_nonneg (ht_ge _ hmem0)
    rw [hF_eq] at hge0
    have hw0 : w = -ξ0 := (neg_neg w).symm
    have hμ0 : μ = -ν := (neg_neg μ).symm
    have hgap : P.c ⬝ᵥ x - P.b ⬝ᵥ lam₀ = lam₀ ⬝ᵥ (ν⁻¹ • ξ0) := by
      rw [conic_duality_gap_identity P (x := x) hlam₀_AT, hx_slack]
    have hdot_lam0 : lam₀ ⬝ᵥ (ν⁻¹ • ξ0) = ν⁻¹ * (ξ0 ⬝ᵥ lam₀) := by
      rw [dotProduct_smul, smul_eq_mul, dotProduct_comm lam₀ ξ0]
    have hmul : ν⁻¹ * (ξ0 ⬝ᵥ lam₀ + ν * (P.b ⬝ᵥ lam₀ - P.toDual.optVal)) ≤ 0 := by
      have hineq : ξ0 ⬝ᵥ lam₀ + ν * (P.b ⬝ᵥ lam₀ - P.toDual.optVal) ≤ 0 := by
        rw [hw0, hμ0, neg_dotProduct] at hge0
        linarith
      exact mul_nonpos_of_nonneg_of_nonpos (inv_pos.mpr hν_pos).le hineq
    have hsimp : ν⁻¹ * (ξ0 ⬝ᵥ lam₀ + ν * (P.b ⬝ᵥ lam₀ - P.toDual.optVal)) =
        P.c ⬝ᵥ x - P.toDual.optVal := by
      rw [mul_add, ← mul_assoc, inv_mul_cancel₀ hν_pos.ne', one_mul, ← hdot_lam0, ← hgap]
      ring
    linarith [hmul, hsimp]
  have hcx_ge : P.toDual.optVal ≤ P.c ⬝ᵥ x := by
    apply csSup_le hSd_ne
    rintro r ⟨lam, hlam, rfl⟩
    exact conic_weak_duality P hx_feas hlam
  have heq : P.c ⬝ᵥ x = P.toDual.optVal := le_antisymm hcx_le hcx_ge
  refine ⟨⟨x, hx_feas, heq⟩, ?_⟩
  let S_primal : Set ℝ := { r : ℝ | ∃ y : Fin n → ℝ, P.IsFeasible y ∧ r = P.c ⬝ᵥ y }
  have hSp_ne : S_primal.Nonempty := ⟨P.c ⬝ᵥ x, x, hx_feas, rfl⟩
  have hSp_bdd : BddBelow S_primal := by
    refine ⟨P.b ⬝ᵥ lam₀, ?_⟩
    rintro r ⟨y, hy, rfl⟩
    exact conic_weak_duality P hy ⟨hlam₀_AT, interior_subset hlam₀_int⟩
  have hopt_le : P.optVal ≤ P.toDual.optVal := by
    rw [← heq]
    exact csInf_le hSp_bdd ⟨x, hx_feas, rfl⟩
  have hle_opt' : P.toDual.optVal ≤ P.optVal := by
    apply le_csInf hSp_ne
    rintro r ⟨y, hy, rfl⟩
    apply csSup_le hSd_ne
    rintro s' ⟨lam, hlam, rfl⟩
    exact conic_weak_duality P hy hlam
  exact le_antisymm hopt_le hle_opt'

/-- **Symmetric Strong Conic Duality (`ICMNemirovski` Thm 2.1(iii))**:
if both `P` and `P.toDual` are strictly feasible, then both primal and dual programs
attain their optimal values and `Opt(CP) = Opt(D)`. -/
theorem conic_strong_duality {m n : ℕ} (P : PrimalConicProblem m n)
    (hp_strict : ∃ x₀ : Fin n → ℝ, P.IsStrictlyFeasible x₀)
    (hd_strict : ∃ lam₀ : Fin m → ℝ, P.toDual.IsStrictlyFeasible lam₀) :
    (∃ x : Fin n → ℝ, P.IsFeasible x ∧ P.c ⬝ᵥ x = P.optVal) ∧
      (∃ lam : Fin m → ℝ, P.toDual.IsFeasible lam ∧ P.b ⬝ᵥ lam = P.toDual.optVal) ∧
      P.optVal = P.toDual.optVal := by
  obtain ⟨x₀, hx₀⟩ := hp_strict
  obtain ⟨lam₀, hlam₀⟩ := hd_strict
  have hp_bdd : ∃ α : ℝ, ∀ x : Fin n → ℝ, P.IsFeasible x → α ≤ P.c ⬝ᵥ x :=
    ⟨P.b ⬝ᵥ lam₀, fun x hx => conic_weak_duality P hx ⟨hlam₀.1, interior_subset hlam₀.2⟩⟩
  have hd_bdd : ∃ β : ℝ, ∀ lam : Fin m → ℝ, P.toDual.IsFeasible lam → P.b ⬝ᵥ lam ≤ β :=
    ⟨P.c ⬝ᵥ x₀, fun lam hlam => conic_weak_duality P (interior_subset hx₀) hlam⟩
  obtain ⟨⟨lam, hlam_feas, hlam_eq⟩, heq1⟩ :=
    conic_strong_duality_primal_strict P ⟨x₀, hx₀⟩ hp_bdd
  obtain ⟨⟨x, hx_feas, hx_eq⟩, _⟩ :=
    conic_strong_duality_dual_strict P ⟨lam₀, hlam₀⟩ hd_bdd
  refine ⟨⟨x, hx_feas, ?_⟩, ⟨lam, hlam_feas, ?_⟩, heq1⟩
  · rw [hx_eq, heq1]
  · rw [hlam_eq, heq1]

/-! ## Section 3: Constructive Central-Path Optimality (`ϑ = m` on Orthant, `ϑ = n` on `PosDefCone`) -/

/-- Logarithmic barrier on the positive orthant `ℝᵐ_{>0}`: `F(s) = - ∑ i, ln (s i)`. -/
def orthantBarrier {m : ℕ} (s : Fin m → ℝ) : ℝ :=
  - ∑ i : Fin m, Real.log (s i)

/-- Explicit gradient of the orthant logarithmic barrier: `(∇F(s))_i = -(s i)⁻¹`. -/
def orthantBarrierGrad {m : ℕ} (s : Fin m → ℝ) : Fin m → ℝ :=
  fun i => -(s i)⁻¹

/-- Local Hessian quadratic form of the orthant barrier: `∇²F(s)[h, h] = ∑ i, (h i / s i)²`. -/
def orthantBarrierHessQuad {m : ℕ} (s h : Fin m → ℝ) : ℝ :=
  ∑ i : Fin m, (h i / s i) ^ 2

/-- Exact `ϑ = m` logarithmic homogeneity of the orthant barrier. -/
theorem orthantBarrier_log_homogeneous {m : ℕ} {t : ℝ} (ht : 0 < t)
    {s : Fin m → ℝ} (hs : ∀ i : Fin m, 0 < s i) :
    orthantBarrier (t • s) = orthantBarrier s - (m : ℝ) * Real.log t := by
  unfold orthantBarrier
  have hterm : ∀ i : Fin m, Real.log ((t • s) i) = Real.log t + Real.log (s i) := by
    intro i
    change Real.log (t * s i) = Real.log t + Real.log (s i)
    exact Real.log_mul ht.ne' (hs i).ne'
  simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul]
  ring

/-- `ICMNemirovski` Eq. (5.b) for the orthant logarithmic barrier (`ϑ = m`):
`|∇F(s) ⬝ᵥ h| ≤ √m * √(∇²F(s)[h, h])`. -/
theorem orthantBarrierGrad_self_concordant_bound {m : ℕ} (s h : Fin m → ℝ) :
    |orthantBarrierGrad s ⬝ᵥ h| ≤ Real.sqrt (m : ℝ) * Real.sqrt (orthantBarrierHessQuad s h) := by
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin m))
    (fun _ => (1 : ℝ)) (fun i => h i / s i)
  have hones : ∑ _i : Fin m, (1 : ℝ) ^ 2 = (m : ℝ) := by
    simp [Finset.card_univ, Fintype.card_fin]
  have hsum : ∑ i : Fin m, (1 : ℝ) * (h i / s i) = - (orthantBarrierGrad s ⬝ᵥ h) := by
    simp only [orthantBarrierGrad, dotProduct, one_mul, neg_mul, Finset.sum_neg_distrib, neg_neg]
    refine Finset.sum_congr rfl fun i _ => ?_
    ring
  rw [hones, hsum, neg_sq] at hcs
  have hroot := Real.sqrt_le_sqrt hcs
  rw [Real.sqrt_sq_eq_abs, Real.sqrt_mul (Nat.cast_nonneg m)] at hroot
  simpa [orthantBarrierHessQuad] using hroot

/-- Direct analogue of `gradPhi A⁻¹ (Y - A) = n - Tr(A⁻¹ Y) ≤ n` on the orthant. -/
theorem orthantBarrierGrad_sub_le {m : ℕ} {s y : Fin m → ℝ}
    (hs : ∀ i : Fin m, 0 < s i) (hy : ∀ i : Fin m, 0 ≤ y i) :
    orthantBarrierGrad s ⬝ᵥ (y - s) = (m : ℝ) - ∑ i : Fin m, y i / s i ∧
      orthantBarrierGrad s ⬝ᵥ (y - s) ≤ (m : ℝ) := by
  have heq : orthantBarrierGrad s ⬝ᵥ (y - s) = (m : ℝ) - ∑ i : Fin m, y i / s i := by
    simp only [orthantBarrierGrad, dotProduct, Pi.sub_apply, neg_mul, Finset.sum_neg_distrib]
    have hterm : ∀ i : Fin m, (s i)⁻¹ * (y i - s i) = y i / s i - 1 := by
      intro i
      have hsi := (hs i).ne'
      field_simp [hsi]
    simp_rw [hterm, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, mul_one]
    ring
  have hnonneg : 0 ≤ ∑ i : Fin m, y i / s i :=
    Finset.sum_nonneg fun i _ => div_nonneg (hy i) (hs i).le
  exact ⟨heq, by linarith⟩

/-- **Constructive Central-Path Optimality Gap on `orthantProperCone m` (`ϑ = m`)**:
given primal slack `s = A *ᵥ x - b > 0`, dual feasible `λ`, `t > 0`, and primal-dual centering
error `Real.sqrt (∑ i, (t * s i * λ i - 1) ^ 2) ≤ Real.sqrt m`, the duality gap satisfies
`c ⬝ᵥ x - b ⬝ᵥ λ ≤ 2 * m / t`. -/
theorem orthant_central_path_optimality_gap {m n : ℕ} (P : PrimalConicProblem m n)
    (hK : P.K = orthantProperCone m) {x : Fin n → ℝ} {lam : Fin m → ℝ} {t : ℝ}
    (ht : 0 < t)
    (hs_pos : ∀ i : Fin m, 0 < (P.A *ᵥ x - P.b) i)
    (hlam : P.toDual.IsFeasible lam)
    (hcenter : Real.sqrt (∑ i : Fin m, (t * (P.A *ᵥ x - P.b) i * lam i - 1) ^ 2) ≤
      Real.sqrt (m : ℝ)) :
    P.c ⬝ᵥ x - P.b ⬝ᵥ lam ≤ 2 * (m : ℝ) / t := by
  let s : Fin m → ℝ := P.A *ᵥ x - P.b
  have hfeas_x : P.IsFeasible x := by
    change s ∈ (P.K : Set (Fin m → ℝ))
    rw [hK]
    exact fun i => (hs_pos i).le
  have _ : P.b ⬝ᵥ lam ≤ P.c ⬝ᵥ x := conic_weak_duality P hfeas_x hlam
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin m))
    (fun _ => (1 : ℝ)) (fun i => t * s i * lam i - 1)
  have hones : ∑ _i : Fin m, (1 : ℝ) ^ 2 = (m : ℝ) := by
    simp [Finset.card_univ, Fintype.card_fin]
  simp_rw [one_mul] at hcs
  rw [hones] at hcs
  have hsum_abs : |∑ i : Fin m, (t * s i * lam i - 1)| ≤
      Real.sqrt (m : ℝ) * Real.sqrt (∑ i : Fin m, (t * s i * lam i - 1) ^ 2) := by
    have hr := Real.sqrt_le_sqrt hcs
    rw [Real.sqrt_sq_eq_abs, Real.sqrt_mul (Nat.cast_nonneg m)] at hr
    simpa using hr
  have hsum_le : ∑ i : Fin m, (t * s i * lam i - 1) ≤ (m : ℝ) := by
    have h1 := (le_abs_self _).trans hsum_abs
    have h2 : Real.sqrt (m : ℝ) * Real.sqrt (∑ i : Fin m, (t * s i * lam i - 1) ^ 2) ≤
        Real.sqrt (m : ℝ) * Real.sqrt (m : ℝ) :=
      mul_le_mul_of_nonneg_left hcenter (Real.sqrt_nonneg _)
    have h3 : Real.sqrt (m : ℝ) * Real.sqrt (m : ℝ) = (m : ℝ) :=
      Real.mul_self_sqrt (Nat.cast_nonneg m)
    linarith
  have hsum_expand : ∑ i : Fin m, (t * s i * lam i - 1) = t * (lam ⬝ᵥ s) - (m : ℝ) := by
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      mul_one]
    congr 1
    simp only [dotProduct, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    ring
  have hgap := conic_duality_gap_identity P (x := x) hlam.1
  have ht_gap : t * (P.c ⬝ᵥ x - P.b ⬝ᵥ lam) ≤ 2 * (m : ℝ) := by
    rw [hgap]
    change t * (lam ⬝ᵥ s) ≤ 2 * (m : ℝ)
    linarith [hsum_le, hsum_expand]
  exact (le_div_iff₀' ht).mpr ht_gap

/-- On the exact orthant central path `λ = -t⁻¹ • orthantBarrierGrad s`, the duality gap is
exactly `m / t ≤ 2 * m / t`. -/
theorem orthant_exact_central_path_gap {m n : ℕ} (P : PrimalConicProblem m n)
    {x : Fin n → ℝ} {lam : Fin m → ℝ} {t : ℝ}
    (ht : 0 < t)
    (hs_pos : ∀ i : Fin m, 0 < (P.A *ᵥ x - P.b) i)
    (hAT : P.Aᵀ *ᵥ lam = P.c)
    (hcp : lam = (-t⁻¹) • orthantBarrierGrad (P.A *ᵥ x - P.b)) :
    P.c ⬝ᵥ x - P.b ⬝ᵥ lam = (m : ℝ) / t ∧ P.c ⬝ᵥ x - P.b ⬝ᵥ lam ≤ 2 * (m : ℝ) / t := by
  have hgap := conic_duality_gap_identity P (x := x) hAT
  have hdot : lam ⬝ᵥ (P.A *ᵥ x - P.b) = (m : ℝ) / t := by
    rw [hcp]
    simp only [dotProduct, Pi.smul_apply, smul_eq_mul, orthantBarrierGrad]
    have hterm : ∀ i : Fin m, (-t⁻¹ * -((P.A *ᵥ x - P.b) i)⁻¹) * (P.A *ᵥ x - P.b) i = t⁻¹ := by
      intro i
      have hi := (hs_pos i).ne'
      field_simp [hi, ht.ne']
    simp_rw [hterm, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    ring
  have heq : P.c ⬝ᵥ x - P.b ⬝ᵥ lam = (m : ℝ) / t := by linarith
  have hle : (m : ℝ) / t ≤ 2 * (m : ℝ) / t := by
    have hm : 0 ≤ (m : ℝ) := Nat.cast_nonneg m
    exact div_le_div_of_nonneg_right (by linarith) ht.le
  exact ⟨heq, heq ▸ hle⟩

/-- Concrete inhabited witness for `PrimalConicProblem` & `DualConicProblem` over `orthantProperCone 2`. -/
def orthantLPWitness : PrimalConicProblem 2 1 where
  K := orthantProperCone 2
  A := !![1; 1]
  b := ![1, 2]
  c := ![1]

theorem orthantLPWitness_strictly_feasible :
    orthantLPWitness.IsStrictlyFeasible ![3] := by
  change orthantLPWitness.A *ᵥ ![3] - orthantLPWitness.b ∈
    interior (orthantProperCone 2 : Set (Fin 2 → ℝ))
  rw [mem_interior_orthantProperCone_iff_pos]
  intro i
  fin_cases i
  · simp [orthantLPWitness]
  · simp [orthantLPWitness]
    norm_num

/-- Concrete inhabited witness for `DualConicProblem` over `orthantProperCone 2`. -/
def orthantDualWitness : DualConicProblem 2 1 := orthantLPWitness.toDual

theorem orthantLPWitness_dual_feasible :
    orthantLPWitness.toDual.IsFeasible ![0, 1] := by
  refine ⟨?_, ?_⟩
  · ext i
    fin_cases i
    simp [PrimalConicProblem.toDual, orthantLPWitness, Matrix.mulVec, dotProduct]
  · change ![0, 1] ∈ (ProperCone.dual (dotProductPairing 2) (orthantProperCone 2) : Set (Fin 2 → ℝ))
    rw [orthantProperCone_dual_eq 2]
    intro i
    fin_cases i <;> norm_num

/-! ### `PosDefCone n`: `ϑ = n` Log-Homogeneity, Gradient Bound, and SDP Central Path -/

/-- Positive scalar multiplication on `PosDefCone n`. -/
def scalePosDef {n : ℕ} (t : ℝ) (ht : 0 < t) (A : PosDefCone n) : PosDefCone n where
  mat := t • A.mat
  symm := by
    ext i j
    simp [A.symm.apply]
  posDef := A.posDef.smul ht
  det_pos := by
    rw [Matrix.det_smul, Fintype.card_fin]
    exact mul_pos (pow_pos ht n) A.det_pos

/-- Exact `ϑ = n` logarithmic homogeneity of `Φ(A) = -ln det A` on `PosDefCone n`:
`phi (scalePosDef t ht A) = phi A - n * Real.log t`. -/
theorem phi_log_homogeneous {n : ℕ} (t : ℝ) (ht : 0 < t) (A : PosDefCone n) :
    phi (scalePosDef t ht A) = phi A - (n : ℝ) * Real.log t := by
  unfold phi scalePosDef
  have hdet : (t • A.mat).det = t ^ n * A.mat.det := by
    rw [Matrix.det_smul, Fintype.card_fin]
  have htn : t ^ n ≠ 0 := pow_ne_zero n ht.ne'
  rw [hdet, Real.log_mul htn A.det_ne_zero, Real.log_pow]
  ring

private lemma isSymm_conj_mul {n : ℕ} {S H : Matrix (Fin n) (Fin n) ℝ}
    (hS : S.IsSymm) (hH : H.IsSymm) : (S * H * S).IsSymm := by
  have hS_h : S.IsHermitian := Matrix.isHermitian_iff_isSymm.mpr hS
  have hH_h : H.IsHermitian := Matrix.isHermitian_iff_isSymm.mpr hH
  have h_res := Matrix.isHermitian_mul_mul_conjTranspose S hH_h
  have hS_ct : Sᴴ = S := hS_h.eq
  rw [hS_ct] at h_res
  exact Matrix.isHermitian_iff_isSymm.mp h_res

private lemma real_posSemidef_trace_mul_nonneg {n : ℕ} {P Q : Matrix (Fin n) (Fin n) ℝ}
    (hP : P.PosSemidef) (hQ : Q.PosSemidef) : 0 ≤ Matrix.trace (P * Q) := by
  let R : Matrix (Fin n) (Fin n) ℝ := CFC.sqrt P
  have hR_nonneg : 0 ≤ R := CFC.sqrt_nonneg P
  have hR_ct : Rᴴ = R := hR_nonneg.posSemidef.1.eq
  have hR_sq : R * R = P := by
    rw [← pow_two]
    exact CFC.sq_sqrt P hP.nonneg
  have htr : Matrix.trace (P * Q) = Matrix.trace (R * Q * R) := by
    rw [← hR_sq, Matrix.mul_assoc, Matrix.trace_mul_comm R (R * Q), Matrix.mul_assoc]
  have hRQR : (R * Q * R).PosSemidef := by
    have h := hQ.mul_mul_conjTranspose_same R
    rwa [hR_ct] at h
  rw [htr]
  exact hRQR.trace_nonneg

/-- Exact `gradPhi` identity on `PosDefCone n`: `gradPhi A⁻¹ (Y - A) = n - Tr(A⁻¹ Y)`. -/
theorem posDefCone_gradPhi_sub_eq {n : ℕ} (A : PosDefCone n)
    (Y : Matrix (Fin n) (Fin n) ℝ) :
    gradPhi A.mat⁻¹ (Y - A.mat) = (n : ℝ) - Matrix.trace (A.mat⁻¹ * Y) := by
  unfold gradPhi
  have hinv : A.mat⁻¹ * A.mat = 1 :=
    Matrix.nonsing_inv_mul A.mat (isUnit_iff_ne_zero.mpr A.det_ne_zero)
  rw [Matrix.mul_sub, hinv, Matrix.trace_sub, Matrix.trace_one, Fintype.card_fin]
  have hscalar : ∀ x y : ℝ, -(x - y) = y - x := fun x y => by ring
  exact hscalar (Matrix.trace (A.mat⁻¹ * Y)) (n : ℝ)

/-- Reuse of `gradPhi` on `PosDefCone n` (`ϑ = n`): for any `Y.PosSemidef`,
`gradPhi A⁻¹ (Y - A) ≤ n`. -/
theorem posDefCone_gradPhi_sub_le {n : ℕ} (A : PosDefCone n)
    {Y : Matrix (Fin n) (Fin n) ℝ} (hY : Y.PosSemidef) :
    gradPhi A.mat⁻¹ (Y - A.mat) ≤ (n : ℝ) := by
  rw [posDefCone_gradPhi_sub_eq A Y]
  have hnonneg : 0 ≤ Matrix.trace (A.mat⁻¹ * Y) :=
    real_posSemidef_trace_mul_nonneg A.posDef.inv.posSemidef hY
  exact sub_le_self (n : ℝ) hnonneg

private lemma real_symm_trace_sq_bound {n : ℕ} {M : Matrix (Fin n) (Fin n) ℝ}
    (hM : M.IsSymm) :
    (Matrix.trace M) ^ 2 ≤ (n : ℝ) * Matrix.trace (M * M) := by
  have hH : M.IsHermitian := Matrix.isHermitian_iff_isSymm.mpr hM
  have htr : Matrix.trace M = ∑ i : Fin n, hH.eigenvalues i := by
    conv_lhs => rw [hH.spectral_theorem]
    simp only [Unitary.conjStarAlgAut_apply]
    rw [Matrix.trace_mul_comm, ← Matrix.mul_assoc, Unitary.coe_star_mul_self, Matrix.one_mul,
      Matrix.trace_diagonal]
    simp
  have htr2 : Matrix.trace (M * M) = ∑ i : Fin n, (hH.eigenvalues i) ^ 2 := by
    rw [← pow_two]
    conv_lhs => rw [hH.spectral_theorem, ← map_pow]
    simp only [Unitary.conjStarAlgAut_apply]
    rw [Matrix.trace_mul_comm, ← Matrix.mul_assoc, Unitary.coe_star_mul_self, Matrix.one_mul,
      Matrix.diagonal_pow, Matrix.trace_diagonal]
    simp
  rw [htr, htr2]
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin n))
    (fun _ => (1 : ℝ)) hH.eigenvalues
  simpa [Finset.card_univ, Fintype.card_fin] using hcs

/-- Real inverse square root of a symmetric positive-definite matrix via `CFC.sqrt B⁻¹`. -/
def realInvSqrt {n : ℕ} (B : Matrix (Fin n) (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  CFC.sqrt B⁻¹

theorem realInvSqrt_isSymm {n : ℕ} (B : Matrix (Fin n) (Fin n) ℝ) :
    (realInvSqrt B).IsSymm :=
  Matrix.isHermitian_iff_isSymm.mp (CFC.sqrt_nonneg B⁻¹).posSemidef.1

theorem realInvSqrt_mul_self {n : ℕ} {B : Matrix (Fin n) (Fin n) ℝ} (hB : B.PosDef) :
    realInvSqrt B * realInvSqrt B = B⁻¹ := by
  rw [← pow_two]
  exact CFC.sq_sqrt B⁻¹ hB.inv.posSemidef.nonneg

theorem realInvSqrt_conjugate_self {n : ℕ} {B : Matrix (Fin n) (Fin n) ℝ} (hB : B.PosDef) :
    realInvSqrt B * B * realInvSqrt B = 1 := by
  let S := realInvSqrt B
  have hSS : S * S = B⁻¹ := realInvSqrt_mul_self hB
  have hBu_det : IsUnit B.det := (Matrix.isUnit_iff_isUnit_det B).mp hB.isUnit
  have hinvL : B⁻¹ * B = 1 := Matrix.nonsing_inv_mul B hBu_det
  have hinvR : B * B⁻¹ = 1 := Matrix.mul_nonsing_inv B hBu_det
  have hleft : (B * S) * S = 1 := by rw [Matrix.mul_assoc, hSS, hinvR]
  have hright : S * (S * B) = 1 := by rw [← Matrix.mul_assoc, hSS, hinvL]
  have hcomm : B * S = S * B := by
    calc
      B * S = (B * S) * (S * (S * B)) := by rw [hright, Matrix.mul_one]
      _ = ((B * S) * S) * (S * B) := by simp only [Matrix.mul_assoc]
      _ = S * B := by rw [hleft, Matrix.one_mul]
  calc
    S * B * S = S * (B * S) := Matrix.mul_assoc S B S
    _ = S * (S * B) := by rw [hcomm]
    _ = 1 := hright

theorem realInvSqrt_isUnit {n : ℕ} {B : Matrix (Fin n) (Fin n) ℝ} (hB : B.PosDef) :
    IsUnit (realInvSqrt B) := by
  have hBu_det : IsUnit B.det := (Matrix.isUnit_iff_isUnit_det B).mp hB.isUnit
  have hinvL : B⁻¹ * B = 1 := Matrix.nonsing_inv_mul B hBu_det
  have hinvR : B * B⁻¹ = 1 := Matrix.mul_nonsing_inv B hBu_det
  have hright : realInvSqrt B * (realInvSqrt B * B) = 1 := by
    rw [← Matrix.mul_assoc, realInvSqrt_mul_self hB, hinvL]
  have hleft : (B * realInvSqrt B) * realInvSqrt B = 1 := by
    rw [Matrix.mul_assoc, realInvSqrt_mul_self hB, hinvR]
  have hcomm : B * realInvSqrt B = realInvSqrt B * B := by
    calc
      B * realInvSqrt B = (B * realInvSqrt B) * (realInvSqrt B * (realInvSqrt B * B)) := by
        rw [hright, Matrix.mul_one]
      _ = ((B * realInvSqrt B) * realInvSqrt B) * (realInvSqrt B * B) := by
        simp only [Matrix.mul_assoc]
      _ = realInvSqrt B * B := by rw [hleft, Matrix.one_mul]
  refine ⟨⟨realInvSqrt B, realInvSqrt B * B, hright, ?_⟩, rfl⟩
  calc
    (realInvSqrt B * B) * realInvSqrt B = realInvSqrt B * (B * realInvSqrt B) :=
      Matrix.mul_assoc _ _ _
    _ = realInvSqrt B * (realInvSqrt B * B) := by rw [hcomm]
    _ = 1 := hright

/-- `ICMNemirovski` Eq. (5.b) on `PosDefCone n` (`ϑ = n`):
`|gradPhi A⁻¹ H| ≤ √n * √(hessianQuad A⁻¹ H)` for all symmetric `H`. -/
theorem posDefCone_gradPhi_barrier_bound {n : ℕ} (A : PosDefCone n)
    {H : Matrix (Fin n) (Fin n) ℝ} (hH : H.IsSymm) :
    |gradPhi A.mat⁻¹ H| ≤ Real.sqrt (n : ℝ) * Real.sqrt (hessianQuad A.mat⁻¹ H) := by
  let S := realInvSqrt A.mat
  let M := S * H * S
  have hS : S.IsSymm := realInvSqrt_isSymm A.mat
  have hM : M.IsSymm := isSymm_conj_mul hS hH
  have hSS : S * S = A.mat⁻¹ := realInvSqrt_mul_self A.posDef
  have htr1 : gradPhi A.mat⁻¹ H = - Matrix.trace M := by
    unfold gradPhi
    rw [← hSS]
    congr 1
    dsimp [M]
    rw [Matrix.mul_assoc, Matrix.trace_mul_comm S (S * H), Matrix.mul_assoc]
  have htr2 : hessianQuad A.mat⁻¹ H = Matrix.trace (M * M) := by
    unfold hessianQuad
    rw [← hSS]
    dsimp [M]
    calc
      Matrix.trace ((S * S * H) * (S * S * H))
          = Matrix.trace (S * (S * H * S * S * H)) := by simp only [Matrix.mul_assoc]
      _ = Matrix.trace ((S * H * S * S * H) * S) := Matrix.trace_mul_comm _ _
      _ = Matrix.trace ((S * H * S) * (S * H * S)) := by simp only [Matrix.mul_assoc]
  rw [htr1, abs_neg, htr2]
  have hbound := Real.sqrt_le_sqrt (real_symm_trace_sq_bound hM)
  rw [Real.sqrt_sq_eq_abs, Real.sqrt_mul (Nat.cast_nonneg n)] at hbound
  exact hbound

/-- Semidefinite program (SDP) primal problem over `PosDefCone n` / PSD matrices. -/
structure PrimalSDP (p n : ℕ) where
  c : Fin p → ℝ
  F : Fin p → Matrix (Fin n) (Fin n) ℝ
  B : Matrix (Fin n) (Fin n) ℝ
  F_symm : ∀ k, (F k).IsSymm
  B_symm : B.IsSymm

namespace PrimalSDP

def slack {p n : ℕ} (P : PrimalSDP p n) (x : Fin p → ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  (∑ k : Fin p, x k • P.F k) - P.B

lemma slack_isSymm {p n : ℕ} (P : PrimalSDP p n) (x : Fin p → ℝ) : (P.slack x).IsSymm := by
  unfold slack
  refine IsSymm.sub ?_ P.B_symm
  rw [← Matrix.isHermitian_iff_isSymm]
  exact isSelfAdjoint_sum Finset.univ fun k _ =>
    IsSelfAdjoint.smul (IsSelfAdjoint.all (x k)) (Matrix.isHermitian_iff_isSymm.mpr (P.F_symm k))

def IsFeasible {p n : ℕ} (P : PrimalSDP p n) (x : Fin p → ℝ) : Prop :=
  (P.slack x).PosSemidef

def IsDualFeasible {p n : ℕ} (P : PrimalSDP p n) (Λ : Matrix (Fin n) (Fin n) ℝ) : Prop :=
  Λ.PosSemidef ∧ ∀ k : Fin p, Matrix.trace (P.F k * Λ) = P.c k

end PrimalSDP

theorem sdp_weak_duality {p n : ℕ} (P : PrimalSDP p n)
    {x : Fin p → ℝ} {Λ : Matrix (Fin n) (Fin n) ℝ}
    (hx : P.IsFeasible x) (hΛ : P.IsDualFeasible Λ) :
    Matrix.trace (P.B * Λ) ≤ P.c ⬝ᵥ x := by
  have hgap : P.c ⬝ᵥ x - Matrix.trace (P.B * Λ) = Matrix.trace (P.slack x * Λ) := by
    unfold PrimalSDP.slack
    rw [Matrix.sub_mul, Matrix.trace_sub, Matrix.sum_mul, Matrix.trace_sum]
    congr 1
    simp only [dotProduct, Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [hΛ.2 k, mul_comm]
  have hnonneg : 0 ≤ Matrix.trace (P.slack x * Λ) :=
    real_posSemidef_trace_mul_nonneg hx hΛ.1
  exact sub_nonneg.mp (hgap ▸ hnonneg)

/-- **Constructive Central-Path Optimality Gap on `PosDefCone n` (`ϑ = n`)**:
reusing `LogDetSelfConcordantBarrier.gradPhi` and `hessianQuad`, whenever `S.mat = P.slack x`,
`Λ` is dual feasible, and `hessianQuad S.mat⁻¹ (t • (S.mat * Λ.mat * S.mat) - S.mat) ≤ n`,
the SDP duality gap satisfies `c ⬝ᵥ x - Tr(B * Λ) ≤ 2 * n / t`. -/
theorem sdp_central_path_optimality_gap {p n : ℕ} (P : PrimalSDP p n)
    {x : Fin p → ℝ} (S Λ : PosDefCone n) {t : ℝ} (ht : 0 < t)
    (hS : S.mat = P.slack x)
    (hΛ : P.IsDualFeasible Λ.mat)
    (hcenter : hessianQuad S.mat⁻¹ (t • (S.mat * Λ.mat * S.mat) - S.mat) ≤ (n : ℝ)) :
    P.c ⬝ᵥ x - Matrix.trace (P.B * Λ.mat) ≤ 2 * (n : ℝ) / t := by
  let Y : Matrix (Fin n) (Fin n) ℝ := t • (S.mat * Λ.mat * S.mat)
  have hH_symm : (Y - S.mat).IsSymm := by
    have hY_symm : Y.IsSymm := by
      rw [← Matrix.isHermitian_iff_isSymm]
      refine IsSelfAdjoint.smul (IsSelfAdjoint.all t) ?_
      exact Matrix.isHermitian_iff_isSymm.mpr (isSymm_conj_mul S.symm Λ.symm)
    exact hY_symm.sub S.symm
  have hbound := posDefCone_gradPhi_barrier_bound S hH_symm
  have hgrad_eq : gradPhi S.mat⁻¹ (Y - S.mat) = (n : ℝ) - Matrix.trace (S.mat⁻¹ * Y) :=
    posDefCone_gradPhi_sub_eq S Y
  have htrY : Matrix.trace (S.mat⁻¹ * Y) = t * Matrix.trace (S.mat * Λ.mat) := by
    dsimp [Y]
    rw [Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul, ← Matrix.mul_assoc, ← Matrix.mul_assoc,
      Matrix.nonsing_inv_mul S.mat (isUnit_iff_ne_zero.mpr S.det_ne_zero), Matrix.one_mul,
      Matrix.trace_mul_comm Λ.mat S.mat]
  have hroot : Real.sqrt (hessianQuad S.mat⁻¹ (Y - S.mat)) ≤ Real.sqrt (n : ℝ) :=
    Real.sqrt_le_sqrt hcenter
  have hgrad_abs : |gradPhi S.mat⁻¹ (Y - S.mat)| ≤ (n : ℝ) := by
    calc
      |gradPhi S.mat⁻¹ (Y - S.mat)| ≤ Real.sqrt (n : ℝ) * Real.sqrt (hessianQuad S.mat⁻¹ (Y - S.mat)) :=
        hbound
      _ ≤ Real.sqrt (n : ℝ) * Real.sqrt (n : ℝ) :=
        mul_le_mul_of_nonneg_left hroot (Real.sqrt_nonneg _)
      _ = (n : ℝ) := Real.mul_self_sqrt (Nat.cast_nonneg n)
  have htr_le : t * Matrix.trace (S.mat * Λ.mat) ≤ 2 * (n : ℝ) := by
    have hneg := (abs_le.mp hgrad_abs).1
    rw [hgrad_eq, htrY] at hneg
    have hscalar : ∀ a b : ℝ, -b ≤ b - a → a ≤ 2 * b := fun a b h => by linarith
    exact hscalar (t * Matrix.trace (S.mat * Λ.mat)) (n : ℝ) hneg
  have hgap : P.c ⬝ᵥ x - Matrix.trace (P.B * Λ.mat) = Matrix.trace (S.mat * Λ.mat) := by
    rw [hS]
    unfold PrimalSDP.slack
    rw [Matrix.sub_mul, Matrix.trace_sub, Matrix.sum_mul, Matrix.trace_sum]
    congr 1
    simp only [dotProduct, Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [hΛ.2 k, mul_comm]
  have ht_gap : t * (P.c ⬝ᵥ x - Matrix.trace (P.B * Λ.mat)) ≤ 2 * (n : ℝ) := by
    rw [hgap]
    exact htr_le
  exact (le_div_iff₀' ht).mpr ht_gap

/-- Concrete inhabited witness for `PrimalSDP 1 2`. -/
def sdpWitness : PrimalSDP 1 2 where
  c := ![1]
  F := fun _ => (1 : Matrix (Fin 2) (Fin 2) ℝ)
  B := (1 : Matrix (Fin 2) (Fin 2) ℝ)
  F_symm _ := by ext i j; simp [Matrix.one_apply, eq_comm]
  B_symm := by ext i j; simp [Matrix.one_apply, eq_comm]

theorem sdpWitness_feasible : sdpWitness.IsFeasible ![2] := by
  have hslack : sdpWitness.slack ![2] = (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
    ext i j
    simp [PrimalSDP.slack, sdpWitness, Matrix.one_apply]
    split_ifs <;> norm_num
  rw [PrimalSDP.IsFeasible, hslack]
  exact Matrix.PosSemidef.one

/-! ## Section 4: Real Nesterov–Todd Dikin Hessian Regularity (`Dikin2` Eq. 2 & Lemmas 2–3) -/

private lemma symm_loewner_norm_bounds {n : ℕ} {D : Matrix (Fin n) (Fin n) ℝ} {r : ℝ}
    (hD : D.IsSymm) (hnorm : ‖D‖ ≤ r) :
    -(r • (1 : Matrix (Fin n) (Fin n) ℝ)) ≤ D ∧
      D ≤ r • (1 : Matrix (Fin n) (Fin n) ℝ) := by
  have hH : D.IsHermitian := Matrix.isHermitian_iff_isSymm.mpr hD
  have hnorm_diag : ‖Matrix.diagonal hH.eigenvalues‖ ≤ r := by
    have heq : ‖D‖ = ‖Matrix.diagonal hH.eigenvalues‖ := by
      conv_lhs => rw [hH.spectral_theorem]
      simp only [Unitary.conjStarAlgAut_apply, ← Unitary.coe_star,
        CStarRing.norm_mul_coe_unitary, CStarRing.norm_coe_unitary_mul]
      rfl
    exact heq ▸ hnorm
  rw [Matrix.l2_opNorm_diagonal] at hnorm_diag
  have heig : ∀ i : Fin n, |hH.eigenvalues i| ≤ r := by
    intro i
    exact (norm_le_pi_norm hH.eigenvalues i).trans hnorm_diag
  let U : Matrix (Fin n) (Fin n) ℝ := (hH.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℝ)
  have hUU : U * Uᴴ = 1 := by
    simpa [U, Matrix.star_eq_conjTranspose] using
      Unitary.coe_mul_star_self hH.eigenvectorUnitary
  have hspec : D = U * Matrix.diagonal hH.eigenvalues * Uᴴ := by
    conv_lhs => rw [hH.spectral_theorem]
    simp [U, Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose]
  have hr1 : r • (1 : Matrix (Fin n) (Fin n) ℝ) =
      U * Matrix.diagonal (fun _ => r) * Uᴴ := by
    rw [← Matrix.smul_one_eq_diagonal, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, hUU]
  constructor
  · rw [Matrix.le_iff, sub_neg_eq_add, hspec, hr1]
    have hsum : U * Matrix.diagonal hH.eigenvalues * Uᴴ + U * Matrix.diagonal (fun _ => r) * Uᴴ =
        U * Matrix.diagonal (fun i => hH.eigenvalues i + r) * Uᴴ := by
      rw [← Matrix.add_mul, ← Matrix.mul_add]
      congr 1
      ext i j
      by_cases hij : i = j <;> simp [hij]
    rw [hsum]
    have hpsd : (Matrix.diagonal (fun i => hH.eigenvalues i + r)).PosSemidef :=
      Matrix.posSemidef_diagonal_iff.mpr fun i => by
        have h1 : -r ≤ hH.eigenvalues i := (abs_le.mp (heig i)).1
        exact neg_le_iff_add_nonneg.mp h1
    exact hpsd.mul_mul_conjTranspose_same U
  · rw [Matrix.le_iff, hspec, hr1]
    have hsub : U * Matrix.diagonal (fun _ => r) * Uᴴ - U * Matrix.diagonal hH.eigenvalues * Uᴴ =
        U * Matrix.diagonal (fun i => r - hH.eigenvalues i) * Uᴴ := by
      rw [← Matrix.sub_mul, ← Matrix.mul_sub]
      congr 1
      ext i j
      by_cases hij : i = j <;> simp [hij]
    rw [hsub]
    have hpsd : (Matrix.diagonal (fun i => r - hH.eigenvalues i)).PosSemidef :=
      Matrix.posSemidef_diagonal_iff.mpr fun i => by
        have h2 : hH.eigenvalues i ≤ r := (abs_le.mp (heig i)).2
        exact sub_nonneg.mpr h2
    exact hpsd.mul_mul_conjTranspose_same U

private lemma dikin_loewner_sandwich_aux {n : ℕ} {B A S : Matrix (Fin n) (Fin n) ℝ} {r : ℝ}
    (hB : B.PosDef) (hA_symm : A.IsSymm) (hS : S.IsSymm) (hS_unit : IsUnit S)
    (hSBS : S * B * S = 1) (hnorm : ‖S * (A - B) * S‖ ≤ r) (hr : r < 1) :
    (1 - r) • (1 : Matrix (Fin n) (Fin n) ℝ) ≤ S * A * S ∧
      S * A * S ≤ (1 + r) • (1 : Matrix (Fin n) (Fin n) ℝ) ∧
      A.PosDef := by
  let D := S * (A - B) * S
  have hB_symm : B.IsSymm := Matrix.isHermitian_iff_isSymm.mp hB.1
  have hD_symm : D.IsSymm := isSymm_conj_mul hS (hA_symm.sub hB_symm)
  obtain ⟨hlower, hupper⟩ := symm_loewner_norm_bounds hD_symm hnorm
  have hD_eq : S * A * S = 1 + D := by
    dsimp [D]
    rw [Matrix.mul_sub, Matrix.sub_mul, hSBS, add_sub_cancel]
  have hlo : (1 - r) • (1 : Matrix (Fin n) (Fin n) ℝ) ≤ S * A * S := by
    rw [hD_eq, sub_smul, one_smul, sub_eq_add_neg]
    exact add_le_add le_rfl hlower
  have hhi : S * A * S ≤ (1 + r) • (1 : Matrix (Fin n) (Fin n) ℝ) := by
    rw [hD_eq, add_smul, one_smul]
    exact add_le_add le_rfl hupper
  have hpos_M : (S * A * S).PosDef := by
    have h1r : 0 < 1 - r := sub_pos.mpr hr
    have hlo_pos : ((1 - r) • (1 : Matrix (Fin n) (Fin n) ℝ)).PosDef :=
      Matrix.PosDef.one.smul h1r
    have hdiff_psd : (S * A * S - (1 - r) • (1 : Matrix (Fin n) (Fin n) ℝ)).PosSemidef :=
      Matrix.le_iff.mp hlo
    have heq : S * A * S = (1 - r) • (1 : Matrix (Fin n) (Fin n) ℝ) +
        (S * A * S - (1 - r) • (1 : Matrix (Fin n) (Fin n) ℝ)) := by
      rw [add_comm, sub_add_cancel]
    rw [heq]
    exact hlo_pos.add_posSemidef hdiff_psd
  have hA_pos : A.PosDef := by
    have hS_det : IsUnit S.det := (Matrix.isUnit_iff_isUnit_det S).mp hS_unit
    have hSinv : S⁻¹ * S = 1 := Matrix.nonsing_inv_mul S hS_det
    have hSSinv : S * S⁻¹ = 1 := Matrix.mul_nonsing_inv S hS_det
    have hSinv_symm : (S⁻¹).IsSymm := by
      rw [← Matrix.isHermitian_iff_isSymm]
      exact (Matrix.isHermitian_iff_isSymm.mpr hS).inv
    have hSinv_ct : (S⁻¹)ᴴ = S⁻¹ := (Matrix.isHermitian_iff_isSymm.mpr hSinv_symm).eq
    have hSinv_inj : Function.Injective (S⁻¹).vecMul := by
      rw [Matrix.vecMul_injective_iff_isUnit]
      exact Matrix.isUnit_nonsing_inv_iff.mpr hS_unit
    have hconj := hpos_M.mul_mul_conjTranspose_same hSinv_inj
    have heq : S⁻¹ * (S * A * S) * (S⁻¹)ᴴ = A := by
      rw [hSinv_ct, ← Matrix.mul_assoc, ← Matrix.mul_assoc, hSinv, Matrix.one_mul,
        Matrix.mul_assoc, hSSinv, Matrix.mul_one]
    rwa [heq] at hconj
  exact ⟨hlo, hhi, hA_pos⟩

/-- **Dikin Ball Loewner Sandwich & Positive Definiteness (`Dikin2` §2.3)**:
if `B.PosDef`, `A.IsSymm`, and `‖B⁻¹/² (A - B) B⁻¹/²‖ ≤ r < 1`, then
`(1 - r) • 1 ≤ B⁻¹/² A B⁻¹/² ≤ (1 + r) • 1` and `A.PosDef`. -/
theorem dikin_loewner_sandwich {n : ℕ} {B A : Matrix (Fin n) (Fin n) ℝ} {r : ℝ}
    (hB : B.PosDef) (hA_symm : A.IsSymm)
    (hnorm : ‖realInvSqrt B * (A - B) * realInvSqrt B‖ ≤ r) (hr : r < 1) :
    (1 - r) • (1 : Matrix (Fin n) (Fin n) ℝ) ≤ realInvSqrt B * A * realInvSqrt B ∧
      realInvSqrt B * A * realInvSqrt B ≤ (1 + r) • (1 : Matrix (Fin n) (Fin n) ℝ) ∧
      A.PosDef :=
  dikin_loewner_sandwich_aux hB hA_symm (realInvSqrt_isSymm B) (realInvSqrt_isUnit hB)
    (realInvSqrt_conjugate_self hB) hnorm hr

private lemma posDef_loewner_inv_bounds {n : ℕ} {M : Matrix (Fin n) (Fin n) ℝ} {a b : ℝ}
    (hM : M.PosDef) (ha : 0 < a) (hb : 0 < b)
    (hlo : a • (1 : Matrix (Fin n) (Fin n) ℝ) ≤ M)
    (hhi : M ≤ b • (1 : Matrix (Fin n) (Fin n) ℝ)) :
    b⁻¹ • (1 : Matrix (Fin n) (Fin n) ℝ) ≤ M⁻¹ ∧
      M⁻¹ ≤ a⁻¹ • (1 : Matrix (Fin n) (Fin n) ℝ) := by
  let R := realInvSqrt M
  have hR_ct : Rᴴ = R := (Matrix.isHermitian_iff_isSymm.mpr (realInvSqrt_isSymm M)).eq
  have hRR : R * R = M⁻¹ := realInvSqrt_mul_self hM
  have hRMR : R * M * R = 1 := realInvSqrt_conjugate_self hM
  have h1 : 0 ≤ a⁻¹ • (1 - a • M⁻¹) := by
    have hsub : (M - a • (1 : Matrix (Fin n) (Fin n) ℝ)).PosSemidef := Matrix.le_iff.mp hlo
    have hconj : (R * (M - a • 1) * R).PosSemidef := by
      have h := hsub.mul_mul_conjTranspose_same R
      rwa [hR_ct] at h
    have heq : R * (M - a • 1) * R = 1 - a • M⁻¹ := by
      rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, hRMR, hRR]
    rw [heq] at hconj
    exact (hconj.smul (inv_pos.mpr ha).le).nonneg
  have h2 : 0 ≤ b⁻¹ • (b • M⁻¹ - 1) := by
    have hsub : (b • (1 : Matrix (Fin n) (Fin n) ℝ) - M).PosSemidef := Matrix.le_iff.mp hhi
    have hconj : (R * (b • 1 - M) * R).PosSemidef := by
      have h := hsub.mul_mul_conjTranspose_same R
      rwa [hR_ct] at h
    have heq : R * (b • 1 - M) * R = b • M⁻¹ - 1 := by
      rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, hRMR, hRR]
    rw [heq] at hconj
    exact (hconj.smul (inv_pos.mpr hb).le).nonneg
  have hinv_a : a⁻¹ • (1 - a • M⁻¹) = a⁻¹ • (1 : Matrix (Fin n) (Fin n) ℝ) - M⁻¹ := by
    rw [smul_sub, smul_smul, inv_mul_cancel₀ ha.ne', one_smul]
  have hinv_b : b⁻¹ • (b • M⁻¹ - 1) = M⁻¹ - b⁻¹ • (1 : Matrix (Fin n) (Fin n) ℝ) := by
    rw [smul_sub, smul_smul, inv_mul_cancel₀ hb.ne', one_smul]
  rw [hinv_a, sub_nonneg] at h1
  rw [hinv_b, sub_nonneg] at h2
  exact ⟨h2, h1⟩

private lemma trace_sq_sandwich_of_loewner_bounds {n : ℕ}
    {N H : Matrix (Fin n) (Fin n) ℝ} {c₁ c₂ : ℝ}
    (hN : N.PosDef) (hH : H.IsSymm) (hc₁ : 0 ≤ c₁) (hc₂ : 0 ≤ c₂)
    (hlo : c₁ • (1 : Matrix (Fin n) (Fin n) ℝ) ≤ N)
    (hhi : N ≤ c₂ • (1 : Matrix (Fin n) (Fin n) ℝ)) :
    c₁ ^ 2 * Matrix.trace (H * H) ≤ Matrix.trace ((N * H) * (N * H)) ∧
      Matrix.trace ((N * H) * (N * H)) ≤ c₂ ^ 2 * Matrix.trace (H * H) := by
  have hH_ct : Hᴴ = H := (Matrix.isHermitian_iff_isSymm.mpr hH).eq
  have hHH : (H * H).PosSemidef := by
    have h := posSemidef_self_mul_conjTranspose H
    rwa [hH_ct] at h
  have hN_psd : N.PosSemidef := hN.posSemidef
  have htr_assoc : Matrix.trace ((N * H) * (N * H)) = Matrix.trace (N * (H * N * H)) := by
    simp only [Matrix.mul_assoc]
  have h_mid_lo : 0 ≤ Matrix.trace (N * (H * N * H - c₁ • (H * H))) := by
    have hsub : (N - c₁ • (1 : Matrix (Fin n) (Fin n) ℝ)).PosSemidef := Matrix.le_iff.mp hlo
    have hconj : (H * (N - c₁ • 1) * H).PosSemidef := by
      have h := hsub.mul_mul_conjTranspose_same H
      rwa [hH_ct] at h
    have heq : H * (N - c₁ • 1) * H = H * N * H - c₁ • (H * H) := by
      rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one]
    rw [heq] at hconj
    exact real_posSemidef_trace_mul_nonneg hN_psd hconj
  have h_mid_hi : 0 ≤ Matrix.trace (N * (c₂ • (H * H) - H * N * H)) := by
    have hsub : (c₂ • (1 : Matrix (Fin n) (Fin n) ℝ) - N).PosSemidef := Matrix.le_iff.mp hhi
    have hconj : (H * (c₂ • 1 - N) * H).PosSemidef := by
      have h := hsub.mul_mul_conjTranspose_same H
      rwa [hH_ct] at h
    have heq : H * (c₂ • 1 - N) * H = c₂ • (H * H) - H * N * H := by
      rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one]
    rw [heq] at hconj
    exact real_posSemidef_trace_mul_nonneg hN_psd hconj
  have h_hh_lo : 0 ≤ Matrix.trace ((H * H) * (N - c₁ • 1)) :=
    real_posSemidef_trace_mul_nonneg hHH (Matrix.le_iff.mp hlo)
  have h_hh_hi : 0 ≤ Matrix.trace ((H * H) * (c₂ • 1 - N)) :=
    real_posSemidef_trace_mul_nonneg hHH (Matrix.le_iff.mp hhi)
  have h1 : c₁ * Matrix.trace (H * H) ≤ Matrix.trace (N * (H * H)) := by
    rw [Matrix.mul_sub, Matrix.mul_smul, Matrix.mul_one, Matrix.trace_sub, Matrix.trace_smul,
      smul_eq_mul, Matrix.trace_mul_comm (H * H) N] at h_hh_lo
    exact sub_nonneg.mp h_hh_lo
  have h2 : Matrix.trace (N * (H * H)) ≤ c₂ * Matrix.trace (H * H) := by
    rw [Matrix.mul_sub, Matrix.mul_smul, Matrix.mul_one, Matrix.trace_sub, Matrix.trace_smul,
      smul_eq_mul, Matrix.trace_mul_comm (H * H) N] at h_hh_hi
    exact sub_nonneg.mp h_hh_hi
  have h3 : c₁ * Matrix.trace (N * (H * H)) ≤ Matrix.trace ((N * H) * (N * H)) := by
    rw [Matrix.mul_sub, Matrix.mul_smul, Matrix.trace_sub, Matrix.trace_smul, smul_eq_mul,
      ← htr_assoc] at h_mid_lo
    exact sub_nonneg.mp h_mid_lo
  have h4 : Matrix.trace ((N * H) * (N * H)) ≤ c₂ * Matrix.trace (N * (H * H)) := by
    rw [Matrix.mul_sub, Matrix.mul_smul, Matrix.trace_sub, Matrix.trace_smul, smul_eq_mul,
      ← htr_assoc] at h_mid_hi
    exact sub_nonneg.mp h_mid_hi
  constructor
  · calc
      c₁ ^ 2 * Matrix.trace (H * H) = c₁ * (c₁ * Matrix.trace (H * H)) := by rw [sq, mul_assoc]
      _ ≤ c₁ * Matrix.trace (N * (H * H)) := mul_le_mul_of_nonneg_left h1 hc₁
      _ ≤ Matrix.trace ((N * H) * (N * H)) := h3
  · calc
      Matrix.trace ((N * H) * (N * H)) ≤ c₂ * Matrix.trace (N * (H * H)) := h4
      _ ≤ c₂ * (c₂ * Matrix.trace (H * H)) := mul_le_mul_of_nonneg_left h2 hc₂
      _ = c₂ ^ 2 * Matrix.trace (H * H) := by rw [sq, mul_assoc]

private lemma scalar_one_sub_sq_le_inv_one_add_sq {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) :
    (1 - r) ^ 2 ≤ (1 + r)⁻¹ ^ 2 := by
  have h1r : 0 ≤ 1 - r := sub_nonneg.mpr hr1.le
  have h1pr : 0 < 1 + r := by linarith [hr0]
  have hle : 1 - r ≤ (1 + r)⁻¹ := by
    rw [← one_div]
    refine (le_div_iff₀ h1pr).mpr ?_
    nlinarith [sq_nonneg r]
  exact pow_le_pow_left₀ h1r hle 2

/-- **Nesterov–Todd / Dikin Hessian Regularity (`Dikin2` Eq. 2)** on real symmetric positive
definite matrices: if `‖B⁻¹/² (A - B) B⁻¹/²‖ ≤ r < 1`, then for every symmetric `H`,
`(1 - r)² * hessianQuad B⁻¹ H ≤ hessianQuad A⁻¹ H ≤ (1 - r)⁻² * hessianQuad B⁻¹ H`. -/
theorem dikin_hessianQuad_sandwich {n : ℕ} {B A H : Matrix (Fin n) (Fin n) ℝ} {r : ℝ}
    (hB : B.PosDef) (hA_symm : A.IsSymm) (hH : H.IsSymm)
    (hnorm : ‖realInvSqrt B * (A - B) * realInvSqrt B‖ ≤ r) (hr : r < 1) :
    (1 - r) ^ 2 * hessianQuad B⁻¹ H ≤ hessianQuad A⁻¹ H ∧
      hessianQuad A⁻¹ H ≤ (1 - r)⁻¹ ^ 2 * hessianQuad B⁻¹ H := by
  have hr0 : 0 ≤ r := (norm_nonneg _).trans hnorm
  obtain ⟨hlo, hhi, hA⟩ := dikin_loewner_sandwich hB hA_symm hnorm hr
  let S := realInvSqrt B
  let M := S * A * S
  let Ht := S * H * S
  have hS : S.IsSymm := realInvSqrt_isSymm B
  have hS_unit : IsUnit S := realInvSqrt_isUnit hB
  have hM_pos : M.PosDef := by
    have hS_sa : IsSelfAdjoint S := Matrix.isHermitian_iff_isSymm.mpr hS
    exact ((hS_unit.isStrictlyPositive_iff_conjugate_of_isSelfAdjoint A S hS_sa).mpr
      hA.isStrictlyPositive).posDef
  have h1r : 0 < 1 - r := sub_pos.mpr hr
  have h1pr : 0 < 1 + r := by linarith
  obtain ⟨hN_lo, hN_hi⟩ := posDef_loewner_inv_bounds hM_pos h1r h1pr hlo hhi
  have hHt_symm : Ht.IsSymm := isSymm_conj_mul hS hH
  have hquad_B : hessianQuad B⁻¹ H = Matrix.trace (Ht * Ht) := by
    unfold hessianQuad
    rw [← realInvSqrt_mul_self hB]
    dsimp [Ht, S]
    calc
      Matrix.trace ((realInvSqrt B * realInvSqrt B * H) * (realInvSqrt B * realInvSqrt B * H))
          = Matrix.trace (realInvSqrt B * (realInvSqrt B * H * realInvSqrt B * realInvSqrt B * H)) := by
            simp only [Matrix.mul_assoc]
      _ = Matrix.trace ((realInvSqrt B * H * realInvSqrt B * realInvSqrt B * H) * realInvSqrt B) :=
            Matrix.trace_mul_comm _ _
      _ = Matrix.trace ((realInvSqrt B * H * realInvSqrt B) * (realInvSqrt B * H * realInvSqrt B)) := by
            simp only [Matrix.mul_assoc]
  have hMinv_eq : M⁻¹ = S⁻¹ * A⁻¹ * S⁻¹ := by
    have hS_det : IsUnit S.det := (Matrix.isUnit_iff_isUnit_det S).mp hS_unit
    have hA_det : IsUnit A.det := (Matrix.isUnit_iff_isUnit_det A).mp hA.isUnit
    have hSinv : S * S⁻¹ = 1 := Matrix.mul_nonsing_inv S hS_det
    have hAinv : A * A⁻¹ = 1 := Matrix.mul_nonsing_inv A hA_det
    have hmul : M * (S⁻¹ * A⁻¹ * S⁻¹) = 1 := by
      dsimp [M]
      calc
        (S * A * S) * (S⁻¹ * A⁻¹ * S⁻¹)
            = S * A * (S * S⁻¹) * A⁻¹ * S⁻¹ := by simp only [Matrix.mul_assoc]
        _ = S * (A * A⁻¹) * S⁻¹ := by rw [hSinv, Matrix.mul_one]; simp only [Matrix.mul_assoc]
        _ = 1 := by rw [hAinv, Matrix.mul_one, hSinv]
    exact Matrix.inv_eq_right_inv hmul
  have hquad_A : hessianQuad A⁻¹ H = Matrix.trace ((M⁻¹ * Ht) * (M⁻¹ * Ht)) := by
    unfold hessianQuad
    have hS_det : IsUnit S.det := (Matrix.isUnit_iff_isUnit_det S).mp hS_unit
    have hSinv : S⁻¹ * S = 1 := Matrix.nonsing_inv_mul S hS_det
    have hSSinv : S * S⁻¹ = 1 := Matrix.mul_nonsing_inv S hS_det
    have hMHt : M⁻¹ * Ht = S⁻¹ * (A⁻¹ * H) * S := by
      rw [hMinv_eq]
      dsimp [Ht]
      calc
        (S⁻¹ * A⁻¹ * S⁻¹) * (S * H * S)
            = S⁻¹ * A⁻¹ * (S⁻¹ * S) * H * S := by simp only [Matrix.mul_assoc]
        _ = S⁻¹ * (A⁻¹ * H) * S := by rw [hSinv, Matrix.mul_one]; simp only [Matrix.mul_assoc]
    rw [hMHt]
    have hcyc : Matrix.trace ((S⁻¹ * (A⁻¹ * H) * S) * (S⁻¹ * (A⁻¹ * H) * S)) =
        Matrix.trace (S * (S⁻¹ * (A⁻¹ * H) * (S * S⁻¹) * (A⁻¹ * H))) := by
      have h1 : (S⁻¹ * (A⁻¹ * H) * S) * (S⁻¹ * (A⁻¹ * H) * S) =
          (S⁻¹ * (A⁻¹ * H) * (S * S⁻¹) * (A⁻¹ * H)) * S := by
        simp only [Matrix.mul_assoc]
      rw [h1, Matrix.trace_mul_comm]
    have hsimp : S * (S⁻¹ * (A⁻¹ * H) * (S * S⁻¹) * (A⁻¹ * H)) = A⁻¹ * H * (A⁻¹ * H) := by
      rw [hSSinv, Matrix.mul_one]
      calc
        S * (S⁻¹ * (A⁻¹ * H) * (A⁻¹ * H))
            = (S * S⁻¹) * (A⁻¹ * H) * (A⁻¹ * H) := by simp only [Matrix.mul_assoc]
        _ = A⁻¹ * H * (A⁻¹ * H) := by rw [hSSinv, Matrix.one_mul, Matrix.mul_assoc]
    rw [hcyc, hsimp]
  have hsnd := trace_sq_sandwich_of_loewner_bounds hM_pos.inv hHt_symm
    (inv_pos.mpr h1pr).le (inv_pos.mpr h1r).le hN_lo hN_hi
  rw [← hquad_A, ← hquad_B] at hsnd
  have hHt_nn : 0 ≤ hessianQuad B⁻¹ H := by
    rw [hquad_B]
    exact trace_sq_nonneg Ht hHt_symm
  have hlow : (1 - r) ^ 2 * hessianQuad B⁻¹ H ≤ hessianQuad A⁻¹ H := by
    calc
      (1 - r) ^ 2 * hessianQuad B⁻¹ H ≤ (1 + r)⁻¹ ^ 2 * hessianQuad B⁻¹ H :=
        mul_le_mul_of_nonneg_right (scalar_one_sub_sq_le_inv_one_add_sq hr0 hr) hHt_nn
      _ ≤ hessianQuad A⁻¹ H := hsnd.1
  exact ⟨hlow, hsnd.2⟩

/-- **1D Nesterov–Todd Inequality (`Dikin2` Lemma 2)**:
for `0 ≤ t < 1`, `0 ≤ t - t^2 ≤ t - t^2 / 2 ≤ -Real.log (1 - t)`. -/
theorem nesterov_todd_one_dim {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t < 1) :
    t - t ^ 2 ≤ -Real.log (1 - t) ∧
      t - t ^ 2 / 2 ≤ -Real.log (1 - t) ∧
      0 ≤ t - t ^ 2 := by
  have hpos : 0 < 1 - t := sub_pos.mpr ht1
  have hlog : Real.log (1 - t) ≤ (1 - t) - 1 := Real.log_le_sub_one_of_pos hpos
  have hsq : 0 ≤ t ^ 2 := sq_nonneg t
  have hnonneg : 0 ≤ t - t ^ 2 := by
    have : t - t ^ 2 = t * (1 - t) := by ring
    rw [this]
    exact mul_nonneg ht0 hpos.le
  exact ⟨by linarith, by linarith, hnonneg⟩

/-- Exact Riemannian arc-length integrals underlying `Dikin2` Lemma 2 along a radial Dikin chord:
`∫ s in 0..1, (1 - s * t) * t = t - t^2 / 2` and `∫ s in 0..1, (1 - s * t)⁻¹ * t = -Real.log (1 - t)`. -/
theorem nesterov_todd_geodesic_integrals {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t < 1) :
    (∫ s in (0 : ℝ)..1, (1 - s * t) * t) = t - t ^ 2 / 2 ∧
      (∫ s in (0 : ℝ)..1, (1 - s * t)⁻¹ * t) = -Real.log (1 - t) := by
  constructor
  · let F : ℝ → ℝ := fun s => (s - s ^ 2 * t / 2) * t
    have hderiv : ∀ s ∈ Set.uIcc (0 : ℝ) 1, HasDerivAt F ((1 - s * t) * t) s := by
      intro s _
      have h1 : HasDerivAt (fun x => x - x ^ 2 * t / 2) (1 - s * t) s := by
        have hx : HasDerivAt (fun x : ℝ => x) 1 s := hasDerivAt_id s
        have hx2 : HasDerivAt (fun x : ℝ => x ^ 2) (2 * s) s := by simpa using hasDerivAt_pow 2 s
        convert hx.sub ((hx2.mul_const t).div_const 2) using 1
        ring
      exact h1.mul_const t
    have hint : IntervalIntegrable (fun s => (1 - s * t) * t) MeasureTheory.volume 0 1 :=
      (Continuous.intervalIntegrable (by fun_prop) 0 1)
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
    simp only [F]
    ring
  · let G : ℝ → ℝ := fun s => -Real.log (1 - s * t)
    have hpos : ∀ s ∈ Set.uIcc (0 : ℝ) 1, 0 < 1 - s * t := by
      intro s hs
      rw [Set.uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)] at hs
      nlinarith [hs.1, hs.2, ht0, ht1]
    have hderiv : ∀ s ∈ Set.uIcc (0 : ℝ) 1, HasDerivAt G ((1 - s * t)⁻¹ * t) s := by
      intro s hs
      have hlin : HasDerivAt (fun x : ℝ => 1 - x * t) (-t) s := by
        have hx : HasDerivAt (fun x : ℝ => x * t) (1 * t) s := (hasDerivAt_id s).mul_const t
        have hsub : HasDerivAt (fun x : ℝ => (1 : ℝ) - x * t) (0 - 1 * t) s :=
          (hasDerivAt_const s (1 : ℝ)).sub hx
        simpa using hsub
      have hlog := (hlin.log (hpos s hs).ne').neg
      convert hlog using 1
      field_simp [(hpos s hs).ne']
    have hcont : ContinuousOn (fun s : ℝ => (1 - s * t)⁻¹ * t) (Set.uIcc (0 : ℝ) 1) := by
      intro s hs
      have hlin : ContinuousAt (fun x : ℝ => 1 - x * t) s :=
        continuousAt_const.sub (continuousAt_id.mul continuousAt_const)
      exact ((hlin.inv₀ (hpos s hs).ne').mul continuousAt_const).continuousWithinAt
    have hint : IntervalIntegrable (fun s => (1 - s * t)⁻¹ * t) MeasureTheory.volume 0 1 :=
      hcont.intervalIntegrable
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
    simp [G]

/-! ### `Dikin2` Lemma 3: Barrier Distance vs Hilbert Metric on `ℝⁿ_{>0}` -/

/-- Local Minkowski gauge `|h|_z = sup_i |h_i| / z_i` on the positive orthant `ℝⁿ_{>0}`. -/
def orthantMinkowskiNorm {n : ℕ} (z h : Fin n → ℝ) : ℝ :=
  if hn : 0 < n then
    (Finset.univ : Finset (Fin n)).sup' ⟨⟨0, hn⟩, Finset.mem_univ _⟩ (fun i => |h i| / z i)
  else 0

theorem orthantMinkowskiNorm_nonneg {n : ℕ} {z : Fin n → ℝ} (hz : ∀ i, 0 < z i)
    (h : Fin n → ℝ) : 0 ≤ orthantMinkowskiNorm z h := by
  unfold orthantMinkowskiNorm
  split_ifs with hn
  · exact le_trans (div_nonneg (abs_nonneg _) (hz ⟨0, hn⟩).le)
      (Finset.le_sup' (fun i => |h i| / z i) (Finset.mem_univ ⟨0, hn⟩))
  · exact le_rfl

theorem orthantMinkowskiNorm_eq_sInf {n : ℕ} {z : Fin n → ℝ} (hz : ∀ i, 0 < z i)
    (h : Fin n → ℝ) :
    orthantMinkowskiNorm z h = sInf { t : ℝ | 0 ≤ t ∧ ∀ i : Fin n, |h i| ≤ t * z i } := by
  let S : Set ℝ := { t : ℝ | 0 ≤ t ∧ ∀ i : Fin n, |h i| ≤ t * z i }
  have hmem : orthantMinkowskiNorm z h ∈ S := by
    refine ⟨orthantMinkowskiNorm_nonneg hz h, fun i => ?_⟩
    unfold orthantMinkowskiNorm
    have hn : 0 < n := Fin.pos i
    simp only [hn, ↓reduceDIte]
    have hle : |h i| / z i ≤ (Finset.univ : Finset (Fin n)).sup'
        ⟨⟨0, hn⟩, Finset.mem_univ _⟩ (fun j => |h j| / z j) :=
      Finset.le_sup' (fun j => |h j| / z j) (Finset.mem_univ i)
    exact (div_le_iff₀ (hz i)).mp hle
  have hle_all : ∀ t ∈ S, orthantMinkowskiNorm z h ≤ t := by
    rintro t ⟨ht0, hti⟩
    unfold orthantMinkowskiNorm
    split_ifs with hn
    · apply Finset.sup'_le
      intro i _
      exact (div_le_iff₀ (hz i)).mpr (hti i)
    · exact ht0
  have hbdd : BddBelow S := by
    refine ⟨0, ?_⟩
    rintro t ⟨ht0, _⟩
    exact ht0
  exact le_antisymm (le_csInf ⟨_, hmem⟩ hle_all) (csInf_le hbdd hmem)

/-- Exact Riemannian geodesic distance of the logarithmic barrier `-∑ ln x_i` on `ℝⁿ_{>0}`:
`d_log(x, y) = √(∑ i, (ln (y_i / x_i))²)`. -/
def orthantLogDist {n : ℕ} (x y : Fin n → ℝ) : ℝ :=
  Real.sqrt (∑ i : Fin n, (Real.log (y i / x i)) ^ 2)

/-- Whenever `1 ≤ upperGauge x y` and `1 ≤ upperGauge y x` (in particular whenever `x` and `y`
have the same coordinate sum), every log-ratio `|ln (y_i / x_i)|` is bounded by
`hilbertOrderDistance (orthantProperCone n) x y`. -/
theorem sum_eq_imp_upperGauge_ge_one {n : ℕ} (hn : 0 < n) {x y : Fin n → ℝ}
    (hx : ∀ i, 0 < x i) (hy : ∀ i, 0 < y i) (hsum : ∑ i : Fin n, x i = ∑ i : Fin n, y i) :
    1 ≤ upperGauge (orthantProperCone n) x y ∧ 1 ≤ upperGauge (orthantProperCone n) y x := by
  have hge (a b : Fin n → ℝ) (ha : ∀ i, 0 < a i) (hb : ∀ i, 0 < b i)
      (hs : ∑ i, a i = ∑ i, b i) : 1 ≤ upperGauge (orthantProperCone n) a b := by
    rw [upperGauge_orthant_eq_sup_ratio hn ha hb]
    by_contra hlt
    have hsup : orthantUpperRatio hn a b < 1 := lt_of_not_ge hlt
    have hcoord : ∀ i : Fin n, a i < b i := by
      intro i
      have hi : a i / b i ≤ orthantUpperRatio hn a b :=
        Finset.le_sup' (fun j => a j / b j) (Finset.mem_univ i)
      exact (div_lt_one (hb i)).mp (lt_of_le_of_lt hi hsup)
    have hlt_sum : ∑ i : Fin n, a i < ∑ i : Fin n, b i :=
      Finset.sum_lt_sum (fun i _ => (hcoord i).le) ⟨⟨0, hn⟩, Finset.mem_univ _, hcoord _⟩
    linarith
  exact ⟨hge x y hx hy hsum, hge y x hy hx hsum.symm⟩

theorem abs_log_ratio_le_hilbert {n : ℕ} (hn : 0 < n) {x y : Fin n → ℝ}
    (hx : ∀ i, 0 < x i) (hy : ∀ i, 0 < y i)
    (hnorm : 1 ≤ upperGauge (orthantProperCone n) x y ∧ 1 ≤ upperGauge (orthantProperCone n) y x)
    (i : Fin n) :
    |Real.log (y i / x i)| ≤ hilbertOrderDistance (orthantProperCone n) x y := by
  have hMxy : upperGauge (orthantProperCone n) x y = orthantUpperRatio hn x y :=
    upperGauge_orthant_eq_sup_ratio hn hx hy
  have hMyx : upperGauge (orthantProperCone n) y x = orthantUpperRatio hn y x :=
    upperGauge_orthant_eq_sup_ratio hn hy hx
  have hM1 : 1 ≤ orthantUpperRatio hn x y := hMxy ▸ hnorm.1
  have hM2 : 1 ≤ orthantUpperRatio hn y x := hMyx ▸ hnorm.2
  have hlogM1 : 0 ≤ Real.log (orthantUpperRatio hn x y) := Real.log_nonneg hM1
  have hlogM2 : 0 ≤ Real.log (orthantUpperRatio hn y x) := Real.log_nonneg hM2
  have hHilb : hilbertOrderDistance (orthantProperCone n) x y =
      Real.log (orthantUpperRatio hn x y) + Real.log (orthantUpperRatio hn y x) := by
    rw [hilbertOrderDistance, hMxy, hMyx, Real.log_mul (by linarith) (by linarith)]
  rw [hHilb, abs_le]
  have hi_le1 : y i / x i ≤ orthantUpperRatio hn y x :=
    Finset.le_sup' (fun j => y j / x j) (Finset.mem_univ i)
  have hi_le2 : x i / y i ≤ orthantUpperRatio hn x y :=
    Finset.le_sup' (fun j => x j / y j) (Finset.mem_univ i)
  have hlog_pos1 : Real.log (y i / x i) ≤ Real.log (orthantUpperRatio hn y x) :=
    Real.log_le_log (div_pos (hy i) (hx i)) hi_le1
  have hlog_pos2 : -Real.log (y i / x i) ≤ Real.log (orthantUpperRatio hn x y) := by
    have hinv : (y i / x i)⁻¹ = x i / y i := inv_div (y i) (x i)
    rw [← Real.log_inv, hinv]
    exact Real.log_le_log (div_pos (hx i) (hy i)) hi_le2
  constructor <;> linarith

theorem orthantLogDist_le_hilbert {n : ℕ} (hn : 0 < n) {x y : Fin n → ℝ}
    (hx : ∀ i, 0 < x i) (hy : ∀ i, 0 < y i)
    (hnorm : 1 ≤ upperGauge (orthantProperCone n) x y ∧ 1 ≤ upperGauge (orthantProperCone n) y x) :
    orthantLogDist x y ≤ Real.sqrt (n : ℝ) * hilbertOrderDistance (orthantProperCone n) x y := by
  unfold orthantLogDist
  have hsum : ∑ i : Fin n, (Real.log (y i / x i)) ^ 2 ≤
      (n : ℝ) * (hilbertOrderDistance (orthantProperCone n) x y) ^ 2 := by
    have hterm : ∀ i : Fin n, (Real.log (y i / x i)) ^ 2 ≤
        (hilbertOrderDistance (orthantProperCone n) x y) ^ 2 := by
      intro i
      rw [← sq_abs (Real.log (y i / x i))]
      exact pow_le_pow_left₀ (abs_nonneg _) (abs_log_ratio_le_hilbert hn hx hy hnorm i) 2
    calc
      ∑ i : Fin n, (Real.log (y i / x i)) ^ 2
          ≤ ∑ _i : Fin n, (hilbertOrderDistance (orthantProperCone n) x y) ^ 2 :=
            Finset.sum_le_sum fun i _ => hterm i
      _ = (n : ℝ) * (hilbertOrderDistance (orthantProperCone n) x y) ^ 2 := by
            simp [Finset.card_univ, Fintype.card_fin]
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  have hd_nn : 0 ≤ hilbertOrderDistance (orthantProperCone n) x y :=
    hilbertOrderDistance_nonneg (orthantProperCone n) (orthantProperCone_salient n)
      (mem_interior_orthantProperCone_of_pos hx) (mem_interior_orthantProperCone_of_pos hy)
  calc
    Real.sqrt (∑ i : Fin n, (Real.log (y i / x i)) ^ 2)
        ≤ Real.sqrt ((n : ℝ) * (hilbertOrderDistance (orthantProperCone n) x y) ^ 2) :=
          Real.sqrt_le_sqrt hsum
    _ = Real.sqrt (n : ℝ) * hilbertOrderDistance (orthantProperCone n) x y := by
          rw [Real.sqrt_mul (Nat.cast_nonneg n), Real.sqrt_sq hd_nn]

/-- A `C¹` path in `ℝⁿ_{>0}` connecting `x` to `y` over `[0, 1]`. -/
structure OrthantC1Curve (n : ℕ) (x y : Fin n → ℝ) where
  val : ℝ → Fin n → ℝ
  deriv : ℝ → Fin n → ℝ
  start_eq : val 0 = x
  end_eq : val 1 = y
  pos_on : ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ i : Fin n, 0 < val t i
  hasDeriv : ∀ t ∈ Set.Icc (0 : ℝ) 1, HasDerivAt val (deriv t) t
  deriv_cont : ContinuousOn deriv (Set.Icc (0 : ℝ) 1)

/-- The canonical exponential/log-geodesic connecting `x, y ∈ ℝⁿ_{>0}`:
`γ(t)_i = x_i * exp (t * ln (y_i / x_i))`. -/
def logGeodesicCurve {n : ℕ} {x y : Fin n → ℝ}
    (hx : ∀ i, 0 < x i) (hy : ∀ i, 0 < y i) : OrthantC1Curve n x y where
  val t i := x i * Real.exp (t * Real.log (y i / x i))
  deriv t i := x i * Real.exp (t * Real.log (y i / x i)) * Real.log (y i / x i)
  start_eq := by
    funext i
    simp
  end_eq := by
    funext i
    have hdiv : 0 < y i / x i := div_pos (hy i) (hx i)
    rw [one_mul, Real.exp_log hdiv, mul_div_cancel₀ _ (hx i).ne']
  pos_on t _ i := mul_pos (hx i) (Real.exp_pos _)
  hasDeriv t _ := by
    rw [hasDerivAt_pi]
    intro i
    have h1 : HasDerivAt (fun s : ℝ => s * Real.log (y i / x i)) (Real.log (y i / x i)) t := by
      simpa using (hasDerivAt_id t).mul_const (Real.log (y i / x i))
    have h2 := (h1.exp).const_mul (x i)
    convert h2 using 1
    ring
  deriv_cont := by
    rw [continuousOn_pi]
    intro i
    exact ((continuous_const.mul (Real.continuous_exp.comp
      (continuous_id.mul continuous_const))).mul continuous_const).continuousOn

/-- Constructive inhabitant witness for `OrthantC1Curve`. -/
def orthantC1CurveWitness : OrthantC1Curve 2 ![1, 1] ![1, 2] :=
  logGeodesicCurve (fun i => by fin_cases i <;> norm_num) (fun i => by fin_cases i <;> norm_num)

/-- A barrier Riemannian local metric on `ℝⁿ_{>0}` satisfying `Dikin2` Theorem 7:
`|h|_z ≤ ‖h‖_{z, s} ≤ 2 (1 + 3 ν_s) |h|_z`. -/
structure OrthantBarrierLocalMetric (n : ℕ) (ν_s : ℝ) where
  hν_nonneg : 0 ≤ ν_s
  localNorm : (Fin n → ℝ) → (Fin n → ℝ) → ℝ
  localNorm_nonneg : ∀ z h, 0 ≤ localNorm z h
  localNorm_cont : ∀ (γ : ℝ → Fin n → ℝ) (γ' : ℝ → Fin n → ℝ),
    (∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ i, 0 < γ t i) →
    ContinuousOn γ (Set.Icc (0 : ℝ) 1) → ContinuousOn γ' (Set.Icc (0 : ℝ) 1) →
    ContinuousOn (fun t => localNorm (γ t) (γ' t)) (Set.Icc (0 : ℝ) 1)
  localNorm_theorem7 : ∀ z h : Fin n → ℝ, (∀ i, 0 < z i) →
    orthantMinkowskiNorm z h ≤ localNorm z h ∧
      localNorm z h ≤ 2 * (1 + 3 * ν_s) * orthantMinkowskiNorm z h

/-- Riemannian barrier distance `d_s(x, y)` induced by `localNorm` via `intervalIntegral`
over `C¹` paths in `ℝⁿ_{>0}`. -/
def OrthantBarrierLocalMetric.dist {n : ℕ} {ν_s : ℝ}
    (B : OrthantBarrierLocalMetric n ν_s) (x y : Fin n → ℝ) : ℝ :=
  sInf { L : ℝ | ∃ γ : OrthantC1Curve n x y,
    L = ∫ t in (0 : ℝ)..1, B.localNorm (γ.val t) (γ.deriv t) }

/-- Constructive instantiation of `OrthantBarrierLocalMetric` by the genuine Euclidean/Fisher-Rao
log-barrier local norm `√(∑ i, (h_i / z_i)²)` with parameter `ν_s = n`. -/
def orthantLogBarrierLocalMetric (n : ℕ) : OrthantBarrierLocalMetric n (n : ℝ) where
  hν_nonneg := Nat.cast_nonneg n
  localNorm z h := Real.sqrt (∑ i : Fin n, (h i / z i) ^ 2)
  localNorm_nonneg _ _ := Real.sqrt_nonneg _
  localNorm_cont γ γ' hpos hγ hγ' := by
    refine ContinuousOn.sqrt ?_
    have hterm : ∀ i : Fin n,
        ContinuousOn (fun t => (γ' t i / γ t i) ^ 2) (Set.Icc 0 1) := by
      intro i
      have hγi : ContinuousOn (fun t => γ t i) (Set.Icc 0 1) :=
        (continuous_apply i).comp_continuousOn hγ
      have hγ'i : ContinuousOn (fun t => γ' t i) (Set.Icc 0 1) :=
        (continuous_apply i).comp_continuousOn hγ'
      exact (hγ'i.div hγi (fun t ht => (hpos t ht i).ne')).pow 2
    suffices hsum : ∀ s : Finset (Fin n),
        ContinuousOn (fun t => ∑ i ∈ s, (γ' t i / γ t i) ^ 2) (Set.Icc 0 1) from
      hsum Finset.univ
    intro s
    classical
    induction s using Finset.induction_on with
    | empty => simpa using continuousOn_const
    | @insert a s ha ih =>
      simp_rw [Finset.sum_insert ha]
      exact (hterm a).add ih
  localNorm_theorem7 z h hz := by
    constructor
    · unfold orthantMinkowskiNorm
      split_ifs with hn
      · apply Finset.sup'_le
        intro i _
        have hsq : (|h i| / z i) ^ 2 ≤ ∑ j : Fin n, (h j / z j) ^ 2 := by
          have heq : (|h i| / z i) ^ 2 = (h i / z i) ^ 2 := by
            simp only [div_pow, sq_abs]
          rw [heq]
          exact Finset.single_le_sum (fun j _ => sq_nonneg (h j / z j)) (Finset.mem_univ i)
        have hroot := Real.sqrt_le_sqrt hsq
        rwa [Real.sqrt_sq (div_nonneg (abs_nonneg _) (hz i).le)] at hroot
      · exact Real.sqrt_nonneg _
    · by_cases hn : 0 < n
      · have hle : ∑ i : Fin n, (h i / z i) ^ 2 ≤ (n : ℝ) * (orthantMinkowskiNorm z h) ^ 2 := by
          have hterm : ∀ i : Fin n, (h i / z i) ^ 2 ≤ (orthantMinkowskiNorm z h) ^ 2 := by
            intro i
            have habs : (h i / z i) ^ 2 = (|h i| / z i) ^ 2 := by simp only [div_pow, sq_abs]
            rw [habs]
            have h1 : |h i| / z i ≤ orthantMinkowskiNorm z h := by
              simp only [orthantMinkowskiNorm, hn, ↓reduceDIte]
              exact Finset.le_sup' (fun j => |h j| / z j) (Finset.mem_univ i)
            exact pow_le_pow_left₀ (div_nonneg (abs_nonneg _) (hz i).le) h1 2
          calc
            ∑ i : Fin n, (h i / z i) ^ 2 ≤ ∑ _i : Fin n, (orthantMinkowskiNorm z h) ^ 2 :=
              Finset.sum_le_sum fun i _ => hterm i
            _ = (n : ℝ) * (orthantMinkowskiNorm z h) ^ 2 := by
              simp [Finset.card_univ, Fintype.card_fin]
        have hroot := Real.sqrt_le_sqrt hle
        rw [Real.sqrt_mul (Nat.cast_nonneg n), Real.sqrt_sq (orthantMinkowskiNorm_nonneg hz h)] at hroot
        have hsn_le : Real.sqrt (n : ℝ) ≤ 2 * (1 + 3 * (n : ℝ)) := by
          have h1 : Real.sqrt (n : ℝ) ≤ (n : ℝ) + 1 := by
            have hsq : (n : ℝ) ≤ ((n : ℝ) + 1) ^ 2 := by nlinarith [Nat.cast_nonneg (α := ℝ) n]
            have hr := Real.sqrt_le_sqrt hsq
            rwa [Real.sqrt_sq (by positivity)] at hr
          linarith [Nat.cast_nonneg (α := ℝ) n]
        exact hroot.trans (mul_le_mul_of_nonneg_right hsn_le (orthantMinkowskiNorm_nonneg hz h))
      · have hn0 : n = 0 := Nat.eq_zero_of_not_pos hn
        subst hn0
        simp [orthantMinkowskiNorm]

/-- **`Dikin2` Lemma 3 on `ℝⁿ_{>0}`**:
For any `ν_s`-barrier local metric `B` on `ℝⁿ_{>0}` and points `x, y` normalized to a cross-section
(`1 ≤ upperGauge x y ∧ 1 ≤ upperGauge y x`, e.g., `∑ i, x i = ∑ i, y i`),
`B.dist x y ≤ 2 * (1 + 3 * ν_s) * n * hilbertOrderDistance (orthantProperCone n) x y`. -/
theorem dikin2_lemma3_orthant {n : ℕ} {ν_s : ℝ} (B : OrthantBarrierLocalMetric n ν_s)
    {x y : Fin n → ℝ} (hx : ∀ i, 0 < x i) (hy : ∀ i, 0 < y i)
    (hnorm : 1 ≤ upperGauge (orthantProperCone n) x y ∧ 1 ≤ upperGauge (orthantProperCone n) y x) :
    B.dist x y ≤ 2 * (1 + 3 * ν_s) * (n : ℝ) * hilbertOrderDistance (orthantProperCone n) x y := by
  by_cases hn : 0 < n
  · let γ := logGeodesicCurve hx hy
    have hcont_val : ContinuousOn γ.val (Set.Icc 0 1) := by
      rw [continuousOn_pi]
      intro i
      exact (continuous_const.mul (Real.continuous_exp.comp
        (continuous_id.mul continuous_const))).continuousOn
    have hcont_len : ContinuousOn (fun t => B.localNorm (γ.val t) (γ.deriv t)) (Set.Icc 0 1) :=
      B.localNorm_cont γ.val γ.deriv γ.pos_on hcont_val γ.deriv_cont
    have hint : IntervalIntegrable (fun t => B.localNorm (γ.val t) (γ.deriv t))
        MeasureTheory.volume 0 1 := by
      rw [← Set.uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)] at hcont_len
      exact hcont_len.intervalIntegrable
    have hbdd : BddBelow { L : ℝ | ∃ c : OrthantC1Curve n x y,
        L = ∫ t in (0 : ℝ)..1, B.localNorm (c.val t) (c.deriv t) } := by
      refine ⟨0, ?_⟩
      rintro L ⟨c, rfl⟩
      exact intervalIntegral.integral_nonneg (by norm_num) fun t _ => B.localNorm_nonneg _ _
    have hdist_le : B.dist x y ≤ ∫ t in (0 : ℝ)..1, B.localNorm (γ.val t) (γ.deriv t) :=
      csInf_le hbdd ⟨γ, rfl⟩
    let M := hilbertOrderDistance (orthantProperCone n) x y
    have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
    have hM_nn : 0 ≤ M :=
      hilbertOrderDistance_nonneg (orthantProperCone n) (orthantProperCone_salient n)
        (mem_interior_orthantProperCone_of_pos hx) (mem_interior_orthantProperCone_of_pos hy)
    have hpt : ∀ t ∈ Set.Icc (0 : ℝ) 1,
        B.localNorm (γ.val t) (γ.deriv t) ≤ 2 * (1 + 3 * ν_s) * M := by
      intro t ht
      have hthm7 := (B.localNorm_theorem7 (γ.val t) (γ.deriv t) (γ.pos_on t ht)).2
      have hmink : orthantMinkowskiNorm (γ.val t) (γ.deriv t) ≤ M := by
        simp only [orthantMinkowskiNorm, hn, ↓reduceDIte]
        apply Finset.sup'_le
        intro i _
        have hpos_i : 0 < γ.val t i := γ.pos_on t ht i
        have hratio : |γ.deriv t i| / γ.val t i = |Real.log (y i / x i)| := by
          have hder : γ.deriv t i = γ.val t i * Real.log (y i / x i) := rfl
          rw [hder, abs_mul, abs_of_pos hpos_i, mul_div_cancel_left₀ _ hpos_i.ne']
        rw [hratio]
        exact abs_log_ratio_le_hilbert hn hx hy hnorm i
      exact hthm7.trans (mul_le_mul_of_nonneg_left hmink (by linarith [B.hν_nonneg]))
    have hint_le : (∫ t in (0 : ℝ)..1, B.localNorm (γ.val t) (γ.deriv t)) ≤
        ∫ _t in (0 : ℝ)..1, (2 * (1 + 3 * ν_s) * M) :=
      intervalIntegral.integral_mono_on (by norm_num) hint (continuous_const.intervalIntegrable 0 1)
        hpt
    have hconst_int : (∫ _t in (0 : ℝ)..1, (2 * (1 + 3 * ν_s) * M)) =
        2 * (1 + 3 * ν_s) * M := by
      simp
    have hn_ge_one : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    have hcoeff : 0 ≤ 2 * (1 + 3 * ν_s) := by linarith [B.hν_nonneg]
    have hscale : 2 * (1 + 3 * ν_s) * M ≤ 2 * (1 + 3 * ν_s) * (n : ℝ) * M := by
      calc
        2 * (1 + 3 * ν_s) * M = (2 * (1 + 3 * ν_s) * M) * 1 := by ring
        _ ≤ (2 * (1 + 3 * ν_s) * M) * (n : ℝ) :=
            mul_le_mul_of_nonneg_left hn_ge_one (mul_nonneg hcoeff hM_nn)
        _ = 2 * (1 + 3 * ν_s) * (n : ℝ) * M := by ring
    exact hdist_le.trans (hint_le.trans (hconst_int.le.trans hscale))
  · have hn0 : n = 0 := Nat.eq_zero_of_not_pos hn
    subst hn0
    let γ := logGeodesicCurve hx hy
    have hbdd : BddBelow { L : ℝ | ∃ c : OrthantC1Curve 0 x y,
        L = ∫ t in (0 : ℝ)..1, B.localNorm (c.val t) (c.deriv t) } := by
      refine ⟨0, ?_⟩
      rintro L ⟨c, rfl⟩
      exact intervalIntegral.integral_nonneg (by norm_num) fun t _ => B.localNorm_nonneg _ _
    have hdist_le : B.dist x y ≤ ∫ t in (0 : ℝ)..1, B.localNorm (γ.val t) (γ.deriv t) :=
      csInf_le hbdd ⟨γ, rfl⟩
    have hzero : ∀ t ∈ Set.Icc (0 : ℝ) 1, B.localNorm (γ.val t) (γ.deriv t) = 0 := by
      intro t ht
      have hthm7 := (B.localNorm_theorem7 (γ.val t) (γ.deriv t) (γ.pos_on t ht)).2
      have hmink : orthantMinkowskiNorm (γ.val t) (γ.deriv t) = 0 := by
        simp [orthantMinkowskiNorm]
      rw [hmink, mul_zero] at hthm7
      exact le_antisymm hthm7 (B.localNorm_nonneg _ _)
    have hint0 : (∫ t in (0 : ℝ)..1, B.localNorm (γ.val t) (γ.deriv t)) =
        ∫ _t in (0 : ℝ)..1, (0 : ℝ) := by
      refine intervalIntegral.integral_congr fun t ht => ?_
      rw [Set.uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)] at ht
      exact hzero t ht
    rw [hint0, intervalIntegral.integral_zero] at hdist_le
    simpa using hdist_le

/-- Cross-section corollary of `Dikin2` Lemma 3 on the probability simplex slice `∑ x_i = ∑ y_i`. -/
theorem dikin2_lemma3_orthant_simplex {n : ℕ} (hn : 0 < n) {ν_s : ℝ}
    (B : OrthantBarrierLocalMetric n ν_s)
    {x y : Fin n → ℝ} (hx : ∀ i, 0 < x i) (hy : ∀ i, 0 < y i)
    (hsum : ∑ i : Fin n, x i = ∑ i : Fin n, y i) :
    B.dist x y ≤ 2 * (1 + 3 * ν_s) * (n : ℝ) * hilbertOrderDistance (orthantProperCone n) x y :=
  dikin2_lemma3_orthant B hx hy (sum_eq_imp_upperGauge_ge_one hn hx hy hsum)

end InfoGeometry.Convex.NemirovskiConicDualityDikin

end noncomputable section
