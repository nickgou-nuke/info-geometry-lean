/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import InfoGeometry.Canonical.YangMillsRunningGapBridge
import InfoGeometry.Canonical.BalabanRGAsymptoticFreedomGapBridge
import InfoGeometry.Millennium.YangMillsMassGapAudit
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Data.Matrix.Basic
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Yang–Mills Asymptotic Freedom, Balaban Colimit Collapse, & Mellin SL(2, ℝ) Audit

Audits and corrects overclaims in Area 2 against the existing modules
`YangMillsRunningGapBridge`, `BalabanRGAsymptoticFreedomGapBridge`, and
`YangMillsMassGapAudit`:

1. **Flavor-Dependent 1-Loop / 2-Loop `SU(N_c)` Beta Function & Banks–Zaks Window:**
   - Exact Caswell–Jones coefficients `b0YM_nf` and `b1YM_nf` for `SU(N_c)` with `N_f` Dirac
     flavors (agreeing with `b0YM` at `N_f = 0`).
   - Counterexamples to universal 2-loop negativity: `SU(3), N_f = 17` loses asymptotic freedom
     (`b0YM_nf 3 17 < 0`), `SU(3), N_f = 12` has `b0 > 0` yet `b1 < 0` with a Banks–Zaks zero
     `gStarSq = -b0 / b1 > 0` above which `beta2LoopYM > 0`, and `ymCouplingSq` hits an IR
     Landau pole at `t = -(2 * b0 * g0Sq)⁻¹`.
   - Exact 2-loop UV negativity characterization `beta2LoopYM_neg_exact_iff`.

2. **Balaban Inductive Gap Collapse, Rayleigh Complement, & Dimensional Transmutation:**
   - Counterexample `balaban_geometric_collapse_counterexample`: `c_k = 1/2` satisfies every
     hypothesis of `balaban_inductive_gap_lower_bound` (`Δ_n > 0` for all `n`), yet `Δ_n → 0`.
   - Counterexample `isometric_rayleigh_complement_zero_mode_counterexample`: `ι` satisfies
     `isometric_rayleigh_gap_transport` with `Δ = 1`, yet `Op₂` has a zero mode on `(range ι)⊥`.
   - `dimensional_transmutation_beyond_all_orders`: `g²^{-p} * exp(-c / g²) → 0` as `g² → 0⁺`.
   - Positive theorems `uniform_colimit_gap_of_noncontractive`,
     `uniform_colimit_gap_of_bounded_product`, and `fullspace_gap_of_orthogonal_decomposition`.

3. **Mellin `SL(2, ℝ)` Diagonal Scaling Group:**
   - `mellinScaleMat u = !![u, 0; 0, u⁻¹]` forms an `SL(2, ℝ)` subgroup (`det = 1`,
     group multiplication) that fails to commute with upper-triangular shear.
-/

noncomputable section

namespace InfoGeometry.Canonical.YangMillsAsymptoticGapAudit

open Real Filter _root_.Topology
open InfoGeometry.Canonical.YangMillsRunningGapBridge
open InfoGeometry.Canonical.BalabanRGAsymptoticFreedomGapBridge

/-! ## 1. Flavor-Dependent 1-Loop / 2-Loop Beta Function & Banks–Zaks Audit -/

/-- Caswell–Jones 1-loop `SU(N_c)` β-function coefficient with `N_f` Dirac fermions:
    `b₀(N_c, N_f) = (11 N_c - 2 N_f) / (3 (4π)²)`. -/
def b0YM_nf (Nc Nf : ℕ) : ℝ :=
  (11 * (Nc : ℝ) - 2 * (Nf : ℝ)) / (3 * (4 * Real.pi) ^ 2)

/-- Caswell–Jones 2-loop `SU(N_c)` β-function coefficient with `N_f` Dirac fermions:
    `b₁(N_c, N_f) = (34 N_c³ - (10 N_c² + 3 (N_c² - 1)) N_f) / (3 N_c (4π)⁴)`. -/
def b1YM_nf (Nc Nf : ℕ) : ℝ :=
  (34 * (Nc : ℝ) ^ 3 - (10 * (Nc : ℝ) ^ 2 + 3 * ((Nc : ℝ) ^ 2 - 1)) * (Nf : ℝ)) /
    (3 * (Nc : ℝ) * (4 * Real.pi) ^ 4)

theorem b0YM_nf_zero_flavors (Nc : ℕ) :
    b0YM_nf Nc 0 = b0YM Nc := by
  unfold b0YM_nf b0YM
  simp

private lemma denom_b0_pos : 0 < 3 * (4 * Real.pi) ^ 2 := by
  have hpi : 0 < Real.pi := Real.pi_pos
  positivity

private lemma denom_b1_pos {Nc : ℕ} (hNc : 1 ≤ Nc) :
    0 < 3 * (Nc : ℝ) * (4 * Real.pi) ^ 4 := by
  have hNc_pos : (0 : ℝ) < (Nc : ℝ) := Nat.cast_pos.mpr hNc
  have hpi : 0 < Real.pi := Real.pi_pos
  positivity

/-- Exact 1-loop asymptotic-freedom threshold: `b₀(N_c, N_f) > 0 ↔ 2 N_f < 11 N_c`. -/
theorem b0YM_nf_pos_iff (Nc Nf : ℕ) :
    0 < b0YM_nf Nc Nf ↔ 2 * Nf < 11 * Nc := by
  unfold b0YM_nf
  rw [div_pos_iff_of_pos_right denom_b0_pos, sub_pos]
  exact_mod_cast Iff.rfl

/-- Exact 2-loop positivity threshold for `N_c ≥ 1`:
    `0 ≤ b₁(N_c, N_f) ↔ N_f * (13 N_c² - 3) ≤ 34 N_c³`. -/
theorem b1YM_nf_nonneg_iff {Nc Nf : ℕ} (hNc : 1 ≤ Nc) :
    0 ≤ b1YM_nf Nc Nf ↔ Nf * (13 * Nc ^ 2 - 3) ≤ 34 * Nc ^ 3 := by
  unfold b1YM_nf
  rw [div_nonneg_iff]
  have hden : 0 < 3 * (Nc : ℝ) * (4 * Real.pi) ^ 4 := denom_b1_pos hNc
  have hle_three : 3 ≤ 13 * Nc ^ 2 := by
    have h1 : 1 ≤ Nc ^ 2 := Nat.one_le_pow 2 Nc hNc
    omega
  have hcast : ((Nf * (13 * Nc ^ 2 - 3) : ℕ) : ℝ) =
      (10 * (Nc : ℝ) ^ 2 + 3 * ((Nc : ℝ) ^ 2 - 1)) * (Nf : ℝ) := by
    push_cast [hle_three]
    ring
  constructor
  · rintro (⟨hnum, _⟩ | ⟨hnum, hden_le⟩)
    · have hreal : (10 * (Nc : ℝ) ^ 2 + 3 * ((Nc : ℝ) ^ 2 - 1)) * (Nf : ℝ) ≤
          34 * (Nc : ℝ) ^ 3 := sub_nonneg.mp hnum
      rw [← hcast] at hreal
      exact_mod_cast hreal
    · exact absurd hden_le (not_le_of_gt hden)
  · intro hnat
    left
    refine ⟨sub_nonneg.mpr ?_, hden.le⟩
    rw [← hcast]
    exact_mod_cast hnat

/-- Counterexample to universal `SU(N)` asymptotic freedom: `SU(3)` with `N_f = 17` has `b₀ < 0`. -/
theorem su3_nf17_loses_asymptotic_freedom :
    b0YM_nf 3 17 < 0 := by
  unfold b0YM_nf
  rw [div_neg_iff]
  right
  refine ⟨?_, denom_b0_pos⟩
  norm_num

/-- Counterexample to unconditional `beta2LoopYM < 0`:
    for `SU(3)` with `N_f = 12` (the Banks–Zaks window), `b₀ > 0` yet `b₁ < 0`,
    so `beta2LoopYM` vanishes at the IR fixed point `g_*² = -b₀ / b₁ > 0` and becomes
    strictly positive for `g² > g_*²`. -/
theorem su3_nf12_banks_zaks_counterexample :
    let b0 := b0YM_nf 3 12
    let b1 := b1YM_nf 3 12
    let gStarSq := -b0 / b1
    0 < b0 ∧ b1 < 0 ∧ 0 < gStarSq ∧
      beta2LoopYM gStarSq b0 b1 = 0 ∧
      ∀ gSq : ℝ, gStarSq < gSq → 0 < beta2LoopYM gSq b0 b1 := by
  intro b0 b1 gStarSq
  have hb0 : 0 < b0 := (b0YM_nf_pos_iff 3 12).mpr (by norm_num)
  have hb1 : b1 < 0 := by
    by_contra h
    have hnonneg : 0 ≤ b1 := le_of_not_gt h
    have hnat := (b1YM_nf_nonneg_iff (Nc := 3) (Nf := 12) (by omega)).mp hnonneg
    norm_num at hnat
  have hgStar : 0 < gStarSq := by
    dsimp [gStarSq]
    exact div_pos_of_neg_of_neg (neg_lt_zero.mpr hb0) hb1
  have hzero : beta2LoopYM gStarSq b0 b1 = 0 := by
    unfold beta2LoopYM
    dsimp [gStarSq]
    have hb1_ne : b1 ≠ 0 := hb1.ne
    field_simp [hb1_ne]
    ring
  refine ⟨hb0, hb1, hgStar, hzero, ?_⟩
  intro gSq hg
  unfold beta2LoopYM
  have hsum : b0 + b1 * gSq < 0 := by
    have hmul : b1 * gSq < b1 * gStarSq := mul_lt_mul_of_neg_left hg hb1
    have hcancel : b1 * gStarSq = -b0 := by
      dsimp [gStarSq]
      have hb1_ne : b1 ≠ 0 := hb1.ne
      field_simp [hb1_ne]
    linarith
  have hg_pos : 0 < gSq := hgStar.trans hg
  have hfactor : -2 * b0 * gSq ^ 2 - 2 * b1 * gSq ^ 3 = -2 * gSq ^ 2 * (b0 + b1 * gSq) := by ring
  rw [hfactor]
  have hsq : 0 < 2 * gSq ^ 2 := by positivity
  nlinarith

/-- IR Landau pole obstruction for the 1-loop running coupling `ymCouplingSq`:
    at `t_pole = -(2 * b₀ * g₀²)⁻¹`, the RG denominator vanishes identically,
    and for `t < t_pole` the formula turns strictly negative (unphysical regime). -/
theorem ymCouplingSq_ir_landau_pole {g0Sq b0 : ℝ} (hg : 0 < g0Sq) (hb : 0 < b0) :
    let tPole := -(2 * b0 * g0Sq)⁻¹
    1 + 2 * b0 * g0Sq * tPole = 0 ∧
      ∀ t : ℝ, t < tPole → ymCouplingSq g0Sq b0 t < 0 := by
  intro tPole
  have h2bg : 0 < 2 * b0 * g0Sq := mul_pos (mul_pos two_pos hb) hg
  have hden0 : 1 + 2 * b0 * g0Sq * tPole = 0 := by
    dsimp [tPole]
    have hne : 2 * b0 * g0Sq ≠ 0 := h2bg.ne'
    field_simp [hne]
    ring
  refine ⟨hden0, ?_⟩
  intro t ht
  unfold ymCouplingSq
  have hden_neg : 1 + 2 * b0 * g0Sq * t < 0 := by
    have hlt : 2 * b0 * g0Sq * t < 2 * b0 * g0Sq * tPole := mul_lt_mul_of_pos_left ht h2bg
    linarith
  exact div_neg_of_pos_of_neg hg hden_neg

/-- Exact characterization of the 2-loop UV negativity domain for `g² > 0` and `b₀ > 0`:
    `beta2LoopYM gSq b0 b1 < 0 ↔ 0 ≤ b1 ∨ gSq < -b0 / b1`. -/
theorem beta2LoopYM_neg_exact_iff {gSq b0 b1 : ℝ} (hg : 0 < gSq) (hb0 : 0 < b0) :
    beta2LoopYM gSq b0 b1 < 0 ↔ 0 ≤ b1 ∨ gSq < -b0 / b1 := by
  rcases le_or_gt 0 b1 with hb1 | hb1
  · constructor
    · intro _; exact Or.inl hb1
    · intro _; exact beta2LoopYM_neg hg hb0 hb1
  · have hnot : ¬ (0 ≤ b1) := not_le_of_gt hb1
    rw [or_iff_right hnot]
    unfold beta2LoopYM
    have hfactor : -2 * b0 * gSq ^ 2 - 2 * b1 * gSq ^ 3 = -2 * gSq ^ 2 * (b0 + b1 * gSq) := by ring
    rw [hfactor]
    have hsq : 0 < 2 * gSq ^ 2 := by positivity
    constructor
    · intro hneg
      have hpos : 0 < b0 + b1 * gSq := by nlinarith
      have hgt : -b0 < b1 * gSq := by linarith
      exact (lt_div_iff_of_neg hb1).mpr (by linarith)
    · intro hlt
      have hgt : b1 * gSq > -b0 := by
        have := (lt_div_iff_of_neg hb1).mp hlt
        linarith
      have hpos : 0 < b0 + b1 * gSq := by linarith
      nlinarith

/-! ## 2. Balaban Colimit Collapse, Rayleigh Complement, & Dimensional Transmutation -/

/-- Counterexample showing `balaban_inductive_gap_lower_bound` does NOT yield a uniform
    colimit mass gap when contraction factors `c_k < 1`: with `c_k = 1/2` and `Δ_n = (1/2)^n`,
    every stage satisfies `Δ_n > 0`, yet `Δ_n → 0` and no uniform `δ > 0` exists. -/
theorem balaban_geometric_collapse_counterexample :
    let Δ : ℕ → ℝ := fun n => ((1 : ℝ) / 2) ^ n
    let c : ℕ → ℝ := fun _ => (1 : ℝ) / 2
    (0 < Δ 0 ∧ (∀ k : ℕ, 0 < c k) ∧ (∀ k : ℕ, c k * Δ k ≤ Δ (k + 1)) ∧
      (∀ n : ℕ, (∏ k ∈ Finset.range n, c k) * Δ 0 ≤ Δ n ∧
        0 < (∏ k ∈ Finset.range n, c k) * Δ 0) ∧
      (∀ n : ℕ, 0 < Δ n)) ∧
      (∀ ε : ℝ, 0 < ε → ∃ n : ℕ, Δ n < ε) ∧
      ¬ ∃ δ : ℝ, 0 < δ ∧ ∀ n : ℕ, δ ≤ Δ n := by
  intro Δ c
  have hΔ0 : 0 < Δ 0 := by dsimp [Δ]; norm_num
  have hc_pos : ∀ k : ℕ, 0 < c k := fun _ => by dsimp [c]; norm_num
  have hstep : ∀ k : ℕ, c k * Δ k ≤ Δ (k + 1) := by
    intro k
    dsimp [Δ, c]
    rw [pow_succ']
  have hbalaban := balaban_inductive_gap_lower_bound Δ c hΔ0 hc_pos hstep
  have hpos : ∀ n : ℕ, 0 < Δ n := fun n => by dsimp [Δ]; positivity
  have hvanish : ∀ ε : ℝ, 0 < ε → ∃ n : ℕ, Δ n < ε := by
    intro ε hε
    obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one hε (by norm_num : (1 : ℝ) / 2 < 1)
    exact ⟨n, hn⟩
  refine ⟨⟨hΔ0, hc_pos, hstep, hbalaban, hpos⟩, hvanish, ?_⟩
  rintro ⟨δ, hδ, hlow⟩
  obtain ⟨n, hn⟩ := hvanish δ hδ
  exact (not_le_of_gt hn) (hlow n)

private def embedFirstCoordLM : ℝ →ₗ[ℝ] EuclideanSpace ℝ (Fin 2) where
  toFun x := (EuclideanSpace.equiv (Fin 2) ℝ).symm ![x, 0]
  map_add' x y := by
    apply (EuclideanSpace.equiv (Fin 2) ℝ).injective
    ext i
    fin_cases i <;> simp
  map_smul' r x := by
    apply (EuclideanSpace.equiv (Fin 2) ℝ).injective
    ext i
    fin_cases i <;> simp

private def embedFirstCoordLI : ℝ →ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 2) where
  toLinearMap := embedFirstCoordLM
  norm_map' x := by
    have hsq : ‖embedFirstCoordLM x‖ ^ 2 = ‖x‖ ^ 2 := by
      rw [EuclideanSpace.real_norm_sq_eq]
      simp [embedFirstCoordLM, Fin.sum_univ_two]
    have h1 : 0 ≤ ‖embedFirstCoordLM x‖ := norm_nonneg _
    have h2 : 0 ≤ ‖x‖ := norm_nonneg _
    nlinarith

private def projFirstCoordLM : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2) where
  toFun v := (EuclideanSpace.equiv (Fin 2) ℝ).symm ![v 0, 0]
  map_add' u v := by
    apply (EuclideanSpace.equiv (Fin 2) ℝ).injective
    ext i
    fin_cases i <;> simp
  map_smul' r v := by
    apply (EuclideanSpace.equiv (Fin 2) ℝ).injective
    ext i
    fin_cases i <;> simp

/-- Counterexample showing `isometric_rayleigh_gap_transport` bounds ONLY `range ι`:
    `embedFirstCoordLI : ℝ →ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 2)` satisfies the Rayleigh transport
    hypotheses with `Δ = 1` and `Op₂ = diag(1, 0)`, yet `e₁ ≠ 0` is a massless zero mode of `Op₂`. -/
theorem isometric_rayleigh_complement_zero_mode_counterexample :
    ∃ (ι : ℝ →ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 2))
      (Op₁ : ℝ →ₗ[ℝ] ℝ)
      (Op₂ : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2)),
      (∀ ψ : ℝ, (1 : ℝ) * ‖ψ‖ ^ 2 ≤ inner ℝ ψ (Op₁ ψ)) ∧
      (∀ ψ : ℝ, inner ℝ ψ (Op₁ ψ) ≤ inner ℝ (ι ψ) (Op₂ (ι ψ))) ∧
      ∃ v : EuclideanSpace ℝ (Fin 2), v ≠ 0 ∧ inner ℝ v (Op₂ v) = 0 := by
  refine ⟨embedFirstCoordLI, LinearMap.id, projFirstCoordLM, ?_, ?_, ?_⟩
  · intro ψ
    simp only [LinearMap.id_apply, one_mul, RCLike.inner_apply, conj_trivial,
      Real.norm_eq_abs, sq_abs]
    linarith [mul_self_nonneg ψ]
  · intro ψ
    simp only [LinearMap.id_apply, RCLike.inner_apply, conj_trivial]
    rw [PiLp.inner_apply]
    simp [Fin.sum_univ_two, embedFirstCoordLI, embedFirstCoordLM, projFirstCoordLM]
    exact le_of_eq (sq ψ).symm
  · refine ⟨(EuclideanSpace.equiv (Fin 2) ℝ).symm ![0, 1], ?_, ?_⟩
    · intro hzero
      have hcoord : ((EuclideanSpace.equiv (Fin 2) ℝ).symm ![0, (1 : ℝ)]) 1 = (0 : ℝ) := by
        rw [hzero]
        rfl
      simp at hcoord
    · rw [PiLp.inner_apply]
      simp [Fin.sum_univ_two, projFirstCoordLM]

/-- Non-analyticity of dimensional transmutation: for `c > 0`, `exp(-c / g²)` vanishes
    faster than every negative power `(g²)^{-p}` (`p : ℕ`) as `g² → 0⁺`.
    Thus perturbative asymptotic freedom alone cannot detect a non-perturbative mass gap. -/
theorem dimensional_transmutation_beyond_all_orders {c : ℝ} (hc : 0 < c) (p : ℕ) :
    Tendsto (fun gSq : ℝ => gSq ^ (-(p : ℤ)) * Real.exp (-c / gSq)) (𝓝[>] 0) (𝓝 0) := by
  have hinv : Tendsto (fun gSq : ℝ => gSq⁻¹) (𝓝[>] 0) atTop := tendsto_inv_nhdsGT_zero
  have harg : Tendsto (fun gSq : ℝ => c / gSq) (𝓝[>] 0) atTop := by
    have hmul : Tendsto (fun gSq : ℝ => c * gSq⁻¹) (𝓝[>] 0) atTop :=
      hinv.const_mul_atTop hc
    simpa [div_eq_mul_inv] using hmul
  have hexp : Tendsto (fun gSq : ℝ => (c / gSq) ^ p * Real.exp (-(c / gSq))) (𝓝[>] 0) (𝓝 0) :=
    (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero p).comp harg
  have hscaled : Tendsto
      (fun gSq : ℝ => (c ^ p)⁻¹ * ((c / gSq) ^ p * Real.exp (-(c / gSq))))
      (𝓝[>] 0) (𝓝 0) := by
    simpa using hexp.const_mul (c ^ p)⁻¹
  refine hscaled.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with gSq hgSq
  have hc_ne : c ≠ 0 := hc.ne'
  have hg_ne : gSq ≠ 0 := ne_of_gt hgSq
  rw [zpow_neg, zpow_natCast, div_pow, neg_div]
  field_simp [hc_ne, hg_ne]

/-- **Positive Uniform Colimit Gap (Non-Contractive RG):**
    If `Δ 0 > 0` and every RG step is non-contractive (`1 ≤ c k`), then `Δ 0` persists
    uniformly across all finite stages `n : ℕ`. -/
theorem uniform_colimit_gap_of_noncontractive
    (Δ c : ℕ → ℝ)
    (hΔ0 : 0 < Δ 0)
    (hc_ge : ∀ k : ℕ, 1 ≤ c k)
    (hstep : ∀ k : ℕ, c k * Δ k ≤ Δ (k + 1))
    (n : ℕ) :
    Δ 0 ≤ Δ n := by
  have hc_pos : ∀ k : ℕ, 0 < c k := fun k => lt_of_lt_of_le zero_lt_one (hc_ge k)
  have hbound := (balaban_inductive_gap_lower_bound Δ c hΔ0 hc_pos hstep n).1
  have hprod_ge : ∀ m : ℕ, 1 ≤ ∏ k ∈ Finset.range m, c k := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      rw [Finset.prod_range_succ]
      calc
        1 = 1 * 1 := by norm_num
        _ ≤ (∏ k ∈ Finset.range m, c k) * c m :=
          mul_le_mul ih (hc_ge m) zero_le_one (le_trans zero_le_one ih)
  calc
    Δ 0 = 1 * Δ 0 := (one_mul _).symm
    _ ≤ (∏ k ∈ Finset.range n, c k) * Δ 0 := mul_le_mul_of_nonneg_right (hprod_ge n) hΔ0.le
    _ ≤ Δ n := hbound

/-- **Positive Uniform Colimit Gap (Bounded Product):**
    If the finite-stage RG product `(∏_{k < n} c_k) * Δ_0` is uniformly bounded below by `δ_inf`,
    then `δ_inf ≤ Δ_n` for every stage `n : ℕ`. -/
theorem uniform_colimit_gap_of_bounded_product
    (Δ c : ℕ → ℝ) (δ_inf : ℝ)
    (hΔ0 : 0 < Δ 0)
    (hc_pos : ∀ k : ℕ, 0 < c k)
    (hstep : ∀ k : ℕ, c k * Δ k ≤ Δ (k + 1))
    (hprod : ∀ n : ℕ, δ_inf ≤ (∏ k ∈ Finset.range n, c k) * Δ 0)
    (n : ℕ) :
    δ_inf ≤ Δ n :=
  (hprod n).trans (balaban_inductive_gap_lower_bound Δ c hΔ0 hc_pos hstep n).1

/-- **Full-Space Isometric Gap Transport:**
    If `Op₂` satisfies the pulled-back Rayleigh gap `Δ₁` on `range ι`, has coercive lower bound
    `Δ₂` on `(range ι)⊥`, cross-terms between `range ι` and `(range ι)⊥` vanish, and every
    vector decomposes orthogonally, then `min Δ₁ Δ₂` bounds `Op₂` on all of `H₂`. -/
theorem fullspace_gap_of_orthogonal_decomposition
    {H₁ H₂ : Type*} [NormedAddCommGroup H₁] [InnerProductSpace ℝ H₁]
    [NormedAddCommGroup H₂] [InnerProductSpace ℝ H₂]
    (ι : H₁ →ₗᵢ[ℝ] H₂) (Op₁ : H₁ →ₗ[ℝ] H₁) (Op₂ : H₂ →ₗ[ℝ] H₂)
    (Δ₁ Δ₂ : ℝ)
    (hGap₁ : ∀ ψ : H₁, Δ₁ * ‖ψ‖ ^ 2 ≤ inner ℝ ψ (Op₁ ψ))
    (hIntertwine : ∀ ψ : H₁, inner ℝ ψ (Op₁ ψ) ≤ inner ℝ (ι ψ) (Op₂ (ι ψ)))
    (hGapOrth : ∀ w : H₂, (∀ ϕ : H₁, inner ℝ (ι ϕ) w = 0) →
      Δ₂ * ‖w‖ ^ 2 ≤ inner ℝ w (Op₂ w))
    (hCrossZero : ∀ (ψ : H₁) (w : H₂), inner ℝ (ι ψ) w = 0 →
      inner ℝ (ι ψ) (Op₂ w) = 0 ∧ inner ℝ w (Op₂ (ι ψ)) = 0)
    (hDecomp : ∀ v : H₂, ∃ (ψ : H₁) (w : H₂),
      v = ι ψ + w ∧ ∀ ϕ : H₁, inner ℝ (ι ϕ) w = 0)
    (v : H₂) :
    min Δ₁ Δ₂ * ‖v‖ ^ 2 ≤ inner ℝ v (Op₂ v) := by
  obtain ⟨ψ, w, rfl, hw_orth⟩ := hDecomp v
  have hwψ : inner ℝ (ι ψ) w = 0 := hw_orth ψ
  have hcross := hCrossZero ψ w hwψ
  have hnorm_sq : ‖ι ψ + w‖ ^ 2 = ‖ι ψ‖ ^ 2 + ‖w‖ ^ 2 := by
    rw [norm_add_sq_real, hwψ]
    ring
  have hinner_split :
      inner ℝ (ι ψ + w) (Op₂ (ι ψ + w)) =
        inner ℝ (ι ψ) (Op₂ (ι ψ)) + inner ℝ w (Op₂ w) := by
    rw [map_add, inner_add_left, inner_add_right, inner_add_right, hcross.1, hcross.2]
    ring
  have h1 : Δ₁ * ‖ι ψ‖ ^ 2 ≤ inner ℝ (ι ψ) (Op₂ (ι ψ)) :=
    isometric_rayleigh_gap_transport ι Op₁ Op₂ Δ₁ hGap₁ hIntertwine ψ
  have h2 : Δ₂ * ‖w‖ ^ 2 ≤ inner ℝ w (Op₂ w) := hGapOrth w hw_orth
  have hm1 : min Δ₁ Δ₂ * ‖ι ψ‖ ^ 2 ≤ Δ₁ * ‖ι ψ‖ ^ 2 :=
    mul_le_mul_of_nonneg_right (min_le_left _ _) (sq_nonneg _)
  have hm2 : min Δ₁ Δ₂ * ‖w‖ ^ 2 ≤ Δ₂ * ‖w‖ ^ 2 :=
    mul_le_mul_of_nonneg_right (min_le_right _ _) (sq_nonneg _)
  rw [hnorm_sq, hinner_split]
  linarith

/-! ## 3. Mellin `SL(2, ℝ)` Diagonal Scaling Group -/

/-- Hyperbolic Mellin RG scaling matrix `D(u) = diag(u, u⁻¹)` in `M₂(ℝ)`. -/
def mellinScaleMat (u : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![u, 0; 0, u⁻¹]

theorem mellinScaleMat_one :
    mellinScaleMat 1 = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [mellinScaleMat]

theorem mellinScaleMat_mul (u v : ℝ) :
    mellinScaleMat u * mellinScaleMat v = mellinScaleMat (u * v) := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [mellinScaleMat, Matrix.mul_apply, mul_inv, mul_comm]

theorem mellinScaleMat_det {u : ℝ} (hu : u ≠ 0) :
    (mellinScaleMat u).det = 1 := by
  rw [Matrix.det_fin_two]
  simp only [mellinScaleMat, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_fin_one]
  simpa [mul_zero, sub_zero] using mellin_rg_scaling_area_invariant hu

theorem mellinScaleMat_inv {u : ℝ} (hu : u ≠ 0) :
    mellinScaleMat u * mellinScaleMat u⁻¹ = 1 := by
  rw [mellinScaleMat_mul, mul_inv_cancel₀ hu, mellinScaleMat_one]

/-- `mellinScaleMat 2` fails to commute with the upper-triangular shear `!![1, 1; 0, 1]`. -/
theorem mellinScaleMat_noncomm_with_shear :
    let D : Matrix (Fin 2) (Fin 2) ℝ := mellinScaleMat 2
    let S : Matrix (Fin 2) (Fin 2) ℝ := !![(1 : ℝ), 1; 0, 1]
    D * S ≠ S * D := by
  intro D S hcomm
  have h01 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℝ => M 0 1) hcomm
  simp [D, S, mellinScaleMat, Matrix.mul_apply, Fin.sum_univ_two] at h01
  norm_num at h01

/-- Explicit `Matrix (Fin 2) (Fin 2) ℝ` noncommutativity witness for OpenGauss T16. -/
theorem mat2_real_noncommutative_witness :
    ∃ A B : Matrix (Fin 2) (Fin 2) ℝ, A * B ≠ B * A :=
  ⟨mellinScaleMat 2, !![(1 : ℝ), 1; 0, 1], mellinScaleMat_noncomm_with_shear⟩

end InfoGeometry.Canonical.YangMillsAsymptoticGapAudit
