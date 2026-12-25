/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/

import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

namespace InfoGeometry.Nuclear.MirrorIsospinTransitionAsymmetry

/-!
# General Algebraic Mirror Isospin Mixing, Multipole Mixing & IVGMR Sum Rules

Parameter-free formalization over `ℝ` (complementary to
`InfoGeometry.Nuclear.MirrorIsospinBreakingDrazinE1Bridge`) replacing legacy
hardcoded-rational mirror and isospin-mixing scripts (`SarkarTwoLevelIsospinMixing`,
`BisoiForbiddenE1Mixing`, `FarneaGe64IsospinMixing`, `A47KIsospinMixing`, `A67MirrorE1`,
`BizzetiA67IVGMR`, `BizzetiMirrorE1IVGMRFull`) with universal algebraic theorems:

1. **`TwoLevelHermitianIsospinMixing`**:
   - Trace and determinant invariants, level-repulsion gap identity, Pythagorean
     coupling-gap law, coupling ceiling, and exact two-state mixing probability
     inversion `p(1 - p) = (V_c / ΔE)²`.

2. **`MultipoleMixingRatioAndForbiddenE1`**:
   - Exact partition `δ² / (1 + δ²) + 1 / (1 + δ²) = 1`, strict monotonicity,
     exact `δ` inversion, and `(2J + 1)` spin-factor cancellation in mirror ratios.

3. **`MirrorIVGMRPerturbationAndSumRules`**:
   - Parallelogram separation of isovector and isoscalar amplitudes `M₁, M₀`,
     square-root rate inversion, exact IVGMR deviation law `1 - R = 4η / (1 + η)²`,
     sign-flip inversion, and strict antitonicity across `(-1, 1)`.
-/

section TwoLevelHermitianIsospinMixing

/-- Reconstructed diagonal matrix element `H₁₁` of a mixed two-level isospin doublet. -/
def unperturbedH11 (E₁ E₂ b₂ : ℝ) : ℝ :=
  (1 - b₂) * E₁ + b₂ * E₂

/-- Reconstructed diagonal matrix element `H₂₂` of a mixed two-level isospin doublet. -/
def unperturbedH22 (E₁ E₂ b₂ : ℝ) : ℝ :=
  b₂ * E₁ + (1 - b₂) * E₂

/-- Squared off-diagonal Coulomb mixing matrix element `|V_c|² = b² (1 - b²) (E₂ - E₁)²`. -/
def mixingCouplingSq (E₁ E₂ b₂ : ℝ) : ℝ :=
  b₂ * (1 - b₂) * (E₂ - E₁) ^ 2

/-- Trace invariance of two-state Hermitian isospin mixing for arbitrary `(E₁, E₂, b₂)`. -/
theorem twoLevel_trace_invariant (E₁ E₂ b₂ : ℝ) :
    unperturbedH11 E₁ E₂ b₂ + unperturbedH22 E₁ E₂ b₂ = E₁ + E₂ := by
  unfold unperturbedH11 unperturbedH22
  ring

/-- Determinant invariance `H₁₁ H₂₂ - |V_c|² = E₁ E₂` under two-level unitary mixing. -/
theorem twoLevel_det_invariant (E₁ E₂ b₂ : ℝ) :
    unperturbedH11 E₁ E₂ b₂ * unperturbedH22 E₁ E₂ b₂ - mixingCouplingSq E₁ E₂ b₂ = E₁ * E₂ := by
  unfold unperturbedH11 unperturbedH22 mixingCouplingSq
  ring

/-- Exact relation between unperturbed splitting `H₂₂ - H₁₁` and observed splitting `E₂ - E₁`. -/
theorem twoLevel_unperturbed_gap_eq (E₁ E₂ b₂ : ℝ) :
    unperturbedH22 E₁ E₂ b₂ - unperturbedH11 E₁ E₂ b₂ = (1 - 2 * b₂) * (E₂ - E₁) := by
  unfold unperturbedH11 unperturbedH22
  ring

/-- Pythagorean secular law `(H₂₂ - H₁₁)² + 4 |V_c|² = (E₂ - E₁)²`. -/
theorem twoLevel_gap_pythagorean (E₁ E₂ b₂ : ℝ) :
    (unperturbedH22 E₁ E₂ b₂ - unperturbedH11 E₁ E₂ b₂) ^ 2 + 4 * mixingCouplingSq E₁ E₂ b₂ =
      (E₂ - E₁) ^ 2 := by
  unfold unperturbedH11 unperturbedH22 mixingCouplingSq
  ring

/-- Strict level repulsion `|H₂₂ - H₁₁| < E₂ - E₁` whenever `0 < b₂ < 1` and `E₁ < E₂`. -/
theorem twoLevel_level_repulsion {E₁ E₂ b₂ : ℝ} (hE : E₁ < E₂) (hb0 : 0 < b₂) (hb1 : b₂ < 1) :
    |unperturbedH22 E₁ E₂ b₂ - unperturbedH11 E₁ E₂ b₂| < E₂ - E₁ := by
  rw [twoLevel_unperturbed_gap_eq, abs_mul, abs_of_pos (sub_pos.mpr hE)]
  have h_abs : |1 - 2 * b₂| < 1 := abs_lt.mpr ⟨by linarith [hb1], by linarith [hb0]⟩
  calc
    |1 - 2 * b₂| * (E₂ - E₁) < 1 * (E₂ - E₁) := mul_lt_mul_of_pos_right h_abs (sub_pos.mpr hE)
    _ = E₂ - E₁ := one_mul (E₂ - E₁)

/-- Universal upper bound `4 |V_c|² ≤ (E₂ - E₁)²` for all mixing parameters. -/
theorem twoLevel_coupling_le_half_gap (E₁ E₂ b₂ : ℝ) :
    4 * mixingCouplingSq E₁ E₂ b₂ ≤ (E₂ - E₁) ^ 2 := by
  have h := twoLevel_gap_pythagorean E₁ E₂ b₂
  nlinarith [sq_nonneg (unperturbedH22 E₁ E₂ b₂ - unperturbedH11 E₁ E₂ b₂), h]

/-- Two-state isospin-mixing probability `p = (1 - √(1 - (2 V_c / ΔE)²)) / 2`. -/
noncomputable def twoStateMixingProb (V_c ΔE : ℝ) : ℝ :=
  (1 - Real.sqrt (1 - (2 * V_c / ΔE) ^ 2)) / 2

/-- Exact two-state secular identity `p(1 - p) = (V_c / ΔE)²`. -/
theorem twoStateMixingProb_product_identity {V_c ΔE : ℝ}
    (hΔ : ΔE ≠ 0) (hle : (2 * V_c / ΔE) ^ 2 ≤ 1) :
    twoStateMixingProb V_c ΔE * (1 - twoStateMixingProb V_c ΔE) = (V_c / ΔE) ^ 2 := by
  have hnonneg : 0 ≤ 1 - (2 * V_c / ΔE) ^ 2 := sub_nonneg.mpr hle
  have hsq : Real.sqrt (1 - (2 * V_c / ΔE) ^ 2) ^ 2 = 1 - (2 * V_c / ΔE) ^ 2 :=
    Real.sq_sqrt hnonneg
  unfold twoStateMixingProb
  have hprod :
      ((1 - Real.sqrt (1 - (2 * V_c / ΔE) ^ 2)) / 2) *
          (1 - (1 - Real.sqrt (1 - (2 * V_c / ΔE) ^ 2)) / 2) =
        (1 - Real.sqrt (1 - (2 * V_c / ΔE) ^ 2) ^ 2) / 4 := by
    ring
  rw [hprod, hsq]
  field_simp [hΔ]
  all_goals ring

/-- Universal physical branch bounds `0 ≤ p < 1/2` whenever `(2 V_c / ΔE)² < 1`. -/
theorem twoStateMixingProb_bounds {V_c ΔE : ℝ} (hlt : (2 * V_c / ΔE) ^ 2 < 1) :
    0 ≤ twoStateMixingProb V_c ΔE ∧ twoStateMixingProb V_c ΔE < 1 / 2 := by
  have hpos : 0 < 1 - (2 * V_c / ΔE) ^ 2 := sub_pos.mpr hlt
  have hs_pos : 0 < Real.sqrt (1 - (2 * V_c / ΔE) ^ 2) := Real.sqrt_pos.mpr hpos
  have hs_nonneg : 0 ≤ Real.sqrt (1 - (2 * V_c / ΔE) ^ 2) := hs_pos.le
  have hs_sq : Real.sqrt (1 - (2 * V_c / ΔE) ^ 2) ^ 2 = 1 - (2 * V_c / ΔE) ^ 2 :=
    Real.sq_sqrt hpos.le
  have hs_le : Real.sqrt (1 - (2 * V_c / ΔE) ^ 2) ≤ 1 := by
    by_contra hnot
    have hgt : 1 < Real.sqrt (1 - (2 * V_c / ΔE) ^ 2) := lt_of_not_ge hnot
    nlinarith [hs_nonneg, hs_sq, sq_nonneg (2 * V_c / ΔE), hgt]
  unfold twoStateMixingProb
  constructor <;> linarith [hs_pos, hs_le]

/-- Exact reconstruction of the unperturbed splitting `(1 - 2p) ΔE = √(ΔE² - 4 V_c²)`. -/
theorem twoStateMixingProb_reconstructs_unperturbed_gap {V_c ΔE : ℝ}
    (hΔ : 0 < ΔE) (hle : (2 * V_c / ΔE) ^ 2 ≤ 1) :
    (1 - 2 * twoStateMixingProb V_c ΔE) * ΔE = Real.sqrt (ΔE ^ 2 - 4 * V_c ^ 2) := by
  unfold twoStateMixingProb
  have h1 :
      (1 - 2 * ((1 - Real.sqrt (1 - (2 * V_c / ΔE) ^ 2)) / 2)) * ΔE =
        Real.sqrt (1 - (2 * V_c / ΔE) ^ 2) * ΔE := by
    ring
  have h2 : ΔE ^ 2 - 4 * V_c ^ 2 = (1 - (2 * V_c / ΔE) ^ 2) * ΔE ^ 2 := by
    field_simp [hΔ.ne']
    all_goals ring
  rw [h1, h2, Real.sqrt_mul (sub_nonneg.mpr hle), Real.sqrt_sq hΔ.le]

end TwoLevelHermitianIsospinMixing

section MultipoleMixingRatioAndForbiddenE1

/-- Higher-multipole intensity fraction `δ² / (1 + δ²)` (e.g. `E2` content in `E2/M1`). -/
noncomputable def multipoleHigherFraction (δ : ℝ) : ℝ :=
  δ ^ 2 / (1 + δ ^ 2)

/-- Lower-multipole intensity fraction `1 / (1 + δ²)` (e.g. `M1` content in `E2/M1`). -/
noncomputable def multipoleLowerFraction (δ : ℝ) : ℝ :=
  1 / (1 + δ ^ 2)

/-- Conservation of total transition intensity across mixed multipolarities. -/
theorem multipoleFraction_sum_eq_one (δ : ℝ) :
    multipoleHigherFraction δ + multipoleLowerFraction δ = 1 := by
  have hpos : 0 < 1 + δ ^ 2 := by positivity
  unfold multipoleHigherFraction multipoleLowerFraction
  rw [← add_div, add_comm (δ ^ 2) 1, div_self hpos.ne']

/-- Universal intensity fraction bounds `0 ≤ δ² / (1 + δ²) < 1`. -/
theorem multipoleHigherFraction_bounds (δ : ℝ) :
    0 ≤ multipoleHigherFraction δ ∧ multipoleHigherFraction δ < 1 := by
  have hpos : 0 < 1 + δ ^ 2 := by positivity
  unfold multipoleHigherFraction
  refine ⟨div_nonneg (sq_nonneg δ) hpos.le, ?_⟩
  rw [div_lt_one hpos]
  linarith [sq_nonneg δ]

/-- Strict monotonicity of the higher-multipole fraction on `0 ≤ δ₁ < δ₂`. -/
theorem multipoleHigherFraction_strictMono_nonneg {δ₁ δ₂ : ℝ} (h1 : 0 ≤ δ₁) (hlt : δ₁ < δ₂) :
    multipoleHigherFraction δ₁ < multipoleHigherFraction δ₂ := by
  have hp1 : 0 < 1 + δ₁ ^ 2 := by positivity
  have hp2 : 0 < 1 + δ₂ ^ 2 := by positivity
  have hsq : δ₁ ^ 2 < δ₂ ^ 2 := by nlinarith [h1, hlt]
  rw [← sub_pos]
  have hsub :
      multipoleHigherFraction δ₂ - multipoleHigherFraction δ₁ =
        (δ₂ ^ 2 - δ₁ ^ 2) / ((1 + δ₁ ^ 2) * (1 + δ₂ ^ 2)) := by
    unfold multipoleHigherFraction
    field_simp [hp1.ne', hp2.ne']
    ring
  rw [hsub]
  exact div_pos (sub_pos.mpr hsq) (mul_pos hp1 hp2)

/-- Exact recovery of nonnegative mixing ratio `δ` from its multipole intensity fraction. -/
theorem multipoleMixingRatio_recovery {δ : ℝ} (hδ : 0 ≤ δ) :
    Real.sqrt (multipoleHigherFraction δ / (1 - multipoleHigherFraction δ)) = δ := by
  have hpos : 0 < 1 + δ ^ 2 := by positivity
  have hrat : multipoleHigherFraction δ / (1 - multipoleHigherFraction δ) = δ ^ 2 := by
    unfold multipoleHigherFraction
    field_simp [hpos.ne']
    all_goals ring
  rw [hrat, Real.sqrt_sq hδ]

/-- Cancellation of the initial-state `(2J + 1)` statistical factor in analog mirror ratios. -/
theorem spinFactor_cancels_in_mirror_ratio {J M_minus M_plus : ℝ} (hJ : 2 * J + 1 ≠ 0) :
    (M_minus ^ 2 / (2 * J + 1)) / (M_plus ^ 2 / (2 * J + 1)) = M_minus ^ 2 / M_plus ^ 2 := by
  by_cases hMp : M_plus = 0
  · subst hMp
    simp
  · field_simp [hJ, hMp]
    all_goals ring

end MultipoleMixingRatioAndForbiddenE1

section MirrorIVGMRPerturbationAndSumRules

/-- Parallelogram sum rules isolating `M₁² + M₀²` and interference `M₁ M₀` from mirror rates. -/
theorem mirror_parallelogram_sum_rule (M₁ M₀ : ℝ) :
    ((M₁ + M₀) ^ 2 + (M₁ - M₀) ^ 2) / 2 = M₁ ^ 2 + M₀ ^ 2 ∧
      ((M₁ + M₀) ^ 2 - (M₁ - M₀) ^ 2) / 4 = M₁ * M₀ := by
  constructor <;> ring

/-- Exact reconstruction of individual `(M₁, M₀)` amplitudes from square roots of mirror rates. -/
theorem mirror_amplitudes_from_sqrt_rates {M₁ M₀ : ℝ} (hM0 : 0 ≤ M₀) (hle : M₀ ≤ M₁) :
    (Real.sqrt ((M₁ + M₀) ^ 2) + Real.sqrt ((M₁ - M₀) ^ 2)) / 2 = M₁ ∧
      (Real.sqrt ((M₁ + M₀) ^ 2) - Real.sqrt ((M₁ - M₀) ^ 2)) / 2 = M₀ := by
  have hsum : 0 ≤ M₁ + M₀ := by linarith [hM0, hle]
  have hdiff : 0 ≤ M₁ - M₀ := sub_nonneg.mpr hle
  rw [Real.sqrt_sq hsum, Real.sqrt_sq hdiff]
  constructor <;> ring

/-- IVGMR perturbative mirror strength ratio `R(η) = ((1 - η) / (1 + η))²`. -/
noncomputable def ivgmrMirrorRatio (η : ℝ) : ℝ :=
  ((1 - η) / (1 + η)) ^ 2

/-- Exact IVGMR mirror deviation `1 - R(η) = 4 η / (1 + η)²`. -/
theorem ivgmrMirrorRatio_deviation_exact {η : ℝ} (hη : 1 + η ≠ 0) :
    1 - ivgmrMirrorRatio η = 4 * η / (1 + η) ^ 2 := by
  unfold ivgmrMirrorRatio
  field_simp [hη]
  all_goals ring

/-- Conjugation inversion symmetry `R(-η) = R(η)⁻¹` under mirror-pair exchange. -/
theorem ivgmrMirrorRatio_inv_neg {η : ℝ} (h1 : 1 + η ≠ 0) (h2 : 1 - η ≠ 0) :
    ivgmrMirrorRatio (-η) = (ivgmrMirrorRatio η)⁻¹ := by
  unfold ivgmrMirrorRatio
  rw [sub_neg_eq_add, ← sub_eq_add_neg]
  field_simp [h1, h2]
  all_goals ring

/-- Strict antitonicity of the IVGMR mirror ratio across the non-singular interval `(-1, 1)`. -/
theorem ivgmrMirrorRatio_strictAnti {η₁ η₂ : ℝ} (h1 : -1 < η₁) (hlt : η₁ < η₂) (h2 : η₂ < 1) :
    ivgmrMirrorRatio η₂ < ivgmrMirrorRatio η₁ := by
  have hp1 : 0 < 1 + η₁ := by linarith [h1]
  have hp2 : 0 < 1 + η₂ := by linarith [h1, hlt]
  have hm1 : 0 < 1 - η₁ := by linarith [hlt, h2]
  have hm2 : 0 < 1 - η₂ := by linarith [h2]
  have hr2 : 0 ≤ (1 - η₂) / (1 + η₂) := div_nonneg hm2.le hp2.le
  have hdiff_frac :
      (1 - η₁) / (1 + η₁) - (1 - η₂) / (1 + η₂) =
        (2 * (η₂ - η₁)) / ((1 + η₁) * (1 + η₂)) := by
    field_simp [hp1.ne', hp2.ne']
    ring
  have hlt_frac : (1 - η₂) / (1 + η₂) < (1 - η₁) / (1 + η₁) := by
    rw [← sub_pos, hdiff_frac]
    exact div_pos (by linarith [hlt]) (mul_pos hp1 hp2)
  have hpos_sum : 0 < (1 - η₁) / (1 + η₁) + (1 - η₂) / (1 + η₂) := by
    linarith [hr2, hlt_frac]
  unfold ivgmrMirrorRatio
  nlinarith [hlt_frac, hpos_sum, hm1]

/--
**Detectability of Isospin Symmetry Breaking:**
If the induced isoscalar amplitude `M₀` and isovector amplitude `M₁` are both non-zero,
the difference in `B(E1)` transition strengths `(M₁ + M₀)^2 - (M₁ - M₀)^2` between
mirror partners is strictly non-zero.
-/
theorem mirror_asymmetry_strictly_non_zero
    {R : Type*} [CommRing R] [IsDomain R] [CharZero R]
    (M₁ M₀ : R) (hM1 : M₁ ≠ 0) (hM0 : M₀ ≠ 0) :
    (M₁ + M₀) ^ 2 - (M₁ - M₀) ^ 2 ≠ 0 := by
  have h : (M₁ + M₀) ^ 2 - (M₁ - M₀) ^ 2 = 4 * M₁ * M₀ := by ring
  rw [h]
  have h4 : (4 : R) ≠ 0 := by norm_num
  exact mul_ne_zero (mul_ne_zero h4 hM1) hM0

end MirrorIVGMRPerturbationAndSumRules

end InfoGeometry.Nuclear.MirrorIsospinTransitionAsymmetry
