/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import InfoGeometry.Projective.GeneralHilbertConeMetric
import InfoGeometry.Erlangen.BirkhoffHilbertConeMetric
import InfoGeometry.Erlangen.ThompsonSymmetricConeMetric
import InfoGeometry.PureMath.SelfConcordantConeContraction
import InfoGeometry.Analysis.LogDetSelfConcordantBarrier
import InfoGeometry.Convex.NemirovskiConicDualityDikin
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

set_option autoImplicit false

/-!
# Dikin–Birkhoff–Thompson Symmetric-Cone Contraction Bridge

Non-duplicating pure-mathematics complement to:
- `InfoGeometry.Erlangen.BirkhoffHilbertConeMetric` (`birkhoffHilbertMetric`,
  `birkhoff_contraction_theorem`),
- `InfoGeometry.Erlangen.ThompsonSymmetricConeMetric` (`SymmMatrix`, `symmPSDCone`,
  `invSqrtMat`, `thompsonMetric`, `koufany_symmetric_cone_metrics`),
- `InfoGeometry.PureMath.SelfConcordantConeContraction` (`symm_psd_cone_dikin_birkhoff_bound`),
- `InfoGeometry.Analysis.LogDetSelfConcordantBarrier` (`hessianQuad`),
- `InfoGeometry.Convex.NemirovskiConicDualityDikin` (`realInvSqrt`, `dikin_hessianQuad_sandwich`).

Establishes:
1. **General `ProperCone ℝ E` Two-Sided Order-Sandwich Metric Bounds**:
   From `(1 - r) • P ≤_C Q ≤_C (1 + r) • P` (`0 ≤ r < 1`) on `interior C`, derives sharp
   `upperGauge`, `thompsonMetric ≤ -Real.log (1 - r)`, and
   `birkhoffHilbertMetric ≤ (1 / 2) * Real.log ((1 + r) / (1 - r))` bounds.
2. **`thompsonMetric` Corollary on `symmPSDCone n` + `realInvSqrt`/`invSqrtMat` Bridge**:
   Identifies `realInvSqrt B = invSqrtMat B` and combines `symm_psd_cone_dikin_birkhoff_bound`
   with `dikin_hessianQuad_sandwich` to yield simultaneous `birkhoffHilbertMetric`,
   `thompsonMetric`, and `hessianQuad` regularity from the Dikin ball condition.
3. **Noncommutative `symmPSDCone 2` Kraus Contraction Witness**:
   Constructs `krausMap2 (X) = A₁ * X * A₁ᵀ + A₂ * X * A₂ᵀ` with non-commuting full-rank
   matrices `A₁ = !![2, 0; 0, 1]` and `A₂ = !![0, -1; 1, 0]` (`A₁ * A₂ ≠ A₂ * A₁`), proves
   the uniform Loewner trace sandwich `(1/2) * Tr(X) • 1 ≤ krausMap2 X ≤ 4 * Tr(X) • 1` on
   `symmPSDCone 2`, deduces finite projective diameter `Real.log 8`, and invokes
   `BirkhoffHilbertConeMetric.birkhoff_contraction_theorem` to certify strict `7 / 9 < 1`
   contraction on `symmPSDCone 2`.
-/

noncomputable section

namespace InfoGeometry.PureMath.DikinBirkhoffSymmetricConeBridge

open Matrix Set
open scoped MatrixOrder Matrix.Norms.L2Operator
open InfoGeometry.Projective.GeneralHilbertConeMetric
open InfoGeometry.Erlangen.BirkhoffHilbertConeMetric
open InfoGeometry.Erlangen.ThompsonSymmetricConeMetric
open InfoGeometry.PureMath.SelfConcordantConeContraction
open InfoGeometry.Analysis.SelfConcordant
open InfoGeometry.Convex.NemirovskiConicDualityDikin

/-! ## Section 1: General `ProperCone ℝ E` Two-Sided Order-Sandwich Metric Bounds -/

section ProperConeSandwich

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Upper gauge bounds from a two-sided order sandwich `(1 - r) • P ≤_C Q ≤_C (1 + r) • P`
with `0 ≤ r < 1`. -/
theorem upperGauge_le_of_coneLE_sandwich (C : ProperCone ℝ E)
    {P Q : E} {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1)
    (hlo : coneLE C ((1 - r) • P) Q) (hhi : coneLE C Q ((1 + r) • P)) :
    upperGauge C Q P ≤ 1 + r ∧ upperGauge C P Q ≤ (1 - r)⁻¹ := by
  have h1pr : 0 ≤ 1 + r := add_nonneg zero_le_one hr0
  have h1mr : 0 < 1 - r := sub_pos.mpr hr1
  refine ⟨upperGauge_le_of_feasible C Q P ⟨h1pr, hhi⟩, ?_⟩
  apply upperGauge_le_of_feasible C P Q
  refine ⟨(inv_pos.mpr h1mr).le, ?_⟩
  change (1 - r)⁻¹ • Q - P ∈ C
  have hscaled := C.smul_mem hlo (inv_pos.mpr h1mr).le
  have hrew : (1 - r)⁻¹ • (Q - (1 - r) • P) = (1 - r)⁻¹ • Q - P := by
    rw [smul_sub, smul_smul, inv_mul_cancel₀ h1mr.ne', one_smul]
  rwa [hrew] at hscaled

/-- General `ProperCone` two-sided sandwich bounds for `upperGauge`, `thompsonMetric`, and
`birkhoffHilbertMetric`. -/
theorem properCone_sandwich_metric_bounds (C : ProperCone ℝ E)
    (hC : C.toPointedCone.toConvexCone.Salient) [Nontrivial E]
    {P Q : E} (hP : P ∈ interior (C : Set E)) (hQ : Q ∈ interior (C : Set E))
    {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1)
    (hlo : coneLE C ((1 - r) • P) Q) (hhi : coneLE C Q ((1 + r) • P)) :
    upperGauge C Q P ≤ 1 + r ∧
      upperGauge C P Q ≤ (1 - r)⁻¹ ∧
      thompsonMetric C Q P ≤ -Real.log (1 - r) ∧
      birkhoffHilbertMetric C Q P ≤ (1 / 2 : ℝ) * Real.log ((1 + r) / (1 - r)) := by
  obtain ⟨hM1, hM2⟩ := upperGauge_le_of_coneLE_sandwich C hr0 hr1 hlo hhi
  have hM1_pos : 0 < upperGauge C Q P := upperGauge_pos_of_mem_interior C hC hQ hP
  have hM2_pos : 0 < upperGauge C P Q := upperGauge_pos_of_mem_interior C hC hP hQ
  have h1mr : 0 < 1 - r := sub_pos.mpr hr1
  have h1pr : 0 < 1 + r := by linarith
  have h1pr_le_inv : 1 + r ≤ (1 - r)⁻¹ := by
    rw [← one_div]
    refine (le_div_iff₀ h1mr).mpr ?_
    nlinarith [sq_nonneg r]
  have hlog_M1 : Real.log (upperGauge C Q P) ≤ -Real.log (1 - r) := by
    calc
      Real.log (upperGauge C Q P) ≤ Real.log (1 + r) := Real.log_le_log hM1_pos hM1
      _ ≤ Real.log ((1 - r)⁻¹) := Real.log_le_log h1pr h1pr_le_inv
      _ = -Real.log (1 - r) := Real.log_inv (1 - r)
  have hlog_M2 : Real.log (upperGauge C P Q) ≤ -Real.log (1 - r) := by
    calc
      Real.log (upperGauge C P Q) ≤ Real.log ((1 - r)⁻¹) := Real.log_le_log hM2_pos hM2
      _ = -Real.log (1 - r) := Real.log_inv (1 - r)
  have hprod : upperGauge C Q P * upperGauge C P Q ≤ (1 + r) / (1 - r) := by
    rw [div_eq_mul_inv]
    exact mul_le_mul hM1 hM2 hM2_pos.le h1pr.le
  have hbh : birkhoffHilbertMetric C Q P ≤ (1 / 2 : ℝ) * Real.log ((1 + r) / (1 - r)) := by
    rw [birkhoffHilbertMetric_eq_half_hilbertOrderDistance, hilbertOrderDistance]
    exact mul_le_mul_of_nonneg_left
      (Real.log_le_log (mul_pos hM1_pos hM2_pos) hprod) (by norm_num)
  exact ⟨hM1, hM2, max_le hlog_M1 hlog_M2, hbh⟩

end ProperConeSandwich

/-! ## Section 2: `thompsonMetric` on `symmPSDCone n` + `realInvSqrt` / `invSqrtMat` Bridge -/

section SymmetricConeDikinThompson

/-- Definitional bridge identifying `NemirovskiConicDualityDikin.realInvSqrt` and
`ThompsonSymmetricConeMetric.invSqrtMat`. -/
theorem realInvSqrt_eq_invSqrtMat {n : ℕ} (B : Matrix (Fin n) (Fin n) ℝ) :
    realInvSqrt B = invSqrtMat B := rfl

/-- Definitional bridge between `normalizedSymmMat` and `realInvSqrt B * H * realInvSqrt B`. -/
theorem normalizedSymmMat_eq_realInvSqrt_conj {n : ℕ} (B H : Matrix (Fin n) (Fin n) ℝ) :
    normalizedSymmMat B H = realInvSqrt B * H * realInvSqrt B := rfl

/-- **Unified Dikin–Birkhoff–Thompson–Hessian Bound on `symmPSDCone n`**:
Reuses `SelfConcordantConeContraction.symm_psd_cone_dikin_birkhoff_bound` and
`NemirovskiConicDualityDikin.dikin_hessianQuad_sandwich` without duplicating either proof,
adding the `thompsonMetric (symmPSDCone n) ⟨A, hA⟩ ⟨B, hB_symm⟩ ≤ -Real.log (1 - r)` bound. -/
theorem symm_psd_cone_dikin_thompson_and_hessian_bounds {n : ℕ}
    {A B : Matrix (Fin n) (Fin n) ℝ}
    (hA : A.IsSymm) (hB : B.PosDef) (hB_symm : B.IsSymm)
    {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1)
    (hdikin : ‖normalizedSymmMat B (A - B)‖ ≤ r) :
    A.PosDef ∧
      birkhoffHilbertMetric (symmPSDCone n) ⟨A, hA⟩ ⟨B, hB_symm⟩ ≤
        (1 / 2 : ℝ) * Real.log ((1 + r) / (1 - r)) ∧
      thompsonMetric (symmPSDCone n) ⟨A, hA⟩ ⟨B, hB_symm⟩ ≤ -Real.log (1 - r) ∧
      (∀ H : Matrix (Fin n) (Fin n) ℝ, H.IsSymm →
        (1 - r) ^ 2 * hessianQuad B⁻¹ H ≤ hessianQuad A⁻¹ H ∧
          hessianQuad A⁻¹ H ≤ (1 - r)⁻¹ ^ 2 * hessianQuad B⁻¹ H) := by
  obtain ⟨hA_pd, hlo, hhi, hbh⟩ :=
    symm_psd_cone_dikin_birkhoff_bound hA hB hB_symm hr0 hr1 hdikin
  have h1mr : 0 < 1 - r := sub_pos.mpr hr1
  have hlog_nn : 0 ≤ -Real.log (1 - r) := by
    rw [neg_nonneg]
    exact Real.log_nonpos h1mr.le (by linarith)
  have hth : thompsonMetric (symmPSDCone n) ⟨A, hA⟩ ⟨B, hB_symm⟩ ≤ -Real.log (1 - r) := by
    rcases eq_or_ne n 0 with rfl | hn_ne
    · have hEq : (⟨A, hA⟩ : SymmMatrix 0) = ⟨B, hB_symm⟩ := by
        apply Subtype.ext; ext i; exact Fin.elim0 i
      rw [hEq, thompsonMetric]
      have h0_nn : 0 ≤ upperGauge (symmPSDCone 0) ⟨B, hB_symm⟩ ⟨B, hB_symm⟩ :=
        upperGauge_nonneg_of_mem_interior _
          ((posDef_iff_mem_interior_symmPSDCone hB_symm).mp hB)
      have h0_le : upperGauge (symmPSDCone 0) ⟨B, hB_symm⟩ ⟨B, hB_symm⟩ ≤ 0 :=
        upperGauge_le_of_feasible _ _ _ ⟨le_rfl, by
          change (0 : ℝ) • (⟨B, hB_symm⟩ : SymmMatrix 0) - ⟨B, hB_symm⟩ ∈ symmPSDCone 0
          have hz : (-(⟨B, hB_symm⟩ : SymmMatrix 0)) = 0 := by
            apply Subtype.ext; ext i; exact Fin.elim0 i
          rw [zero_smul, zero_sub, hz]
          exact (symmPSDCone 0).zero_mem⟩
      have h0 : upperGauge (symmPSDCone 0) ⟨B, hB_symm⟩ ⟨B, hB_symm⟩ = 0 :=
        le_antisymm h0_le h0_nn
      simpa [h0] using hlog_nn
    · have hn : 0 < n := Nat.pos_of_ne_zero hn_ne
      have _ : Nontrivial (SymmMatrix n) := symmMatrix_nontrivial hn
      have hA_int := (posDef_iff_mem_interior_symmPSDCone hA).mp hA_pd
      have hB_int := (posDef_iff_mem_interior_symmPSDCone hB_symm).mp hB
      exact (properCone_sandwich_metric_bounds (symmPSDCone n) (symmPSDCone_salient n)
        hB_int hA_int hr0 hr1 hlo hhi).2.2.1
  have hhess : ∀ H : Matrix (Fin n) (Fin n) ℝ, H.IsSymm →
      (1 - r) ^ 2 * hessianQuad B⁻¹ H ≤ hessianQuad A⁻¹ H ∧
        hessianQuad A⁻¹ H ≤ (1 - r)⁻¹ ^ 2 * hessianQuad B⁻¹ H := by
    intro H hH
    rw [normalizedSymmMat_eq_realInvSqrt_conj] at hdikin
    exact dikin_hessianQuad_sandwich hB hA hH hdikin hr1
  exact ⟨hA_pd, hbh, hth, hhess⟩

end SymmetricConeDikinThompson

/-! ## Section 3: Noncommutative `symmPSDCone 2` Kraus Contraction Witness -/

section KrausContractionWitness

/-- First Kraus operator `A₁ = !![2, 0; 0, 1]`. -/
def krausA1 : Matrix (Fin 2) (Fin 2) ℝ := !![2, 0; 0, 1]

/-- Second Kraus operator `A₂ = !![0, -1; 1, 0]` (90° rotation, full rank, non-commuting with `A₁`). -/
def krausA2 : Matrix (Fin 2) (Fin 2) ℝ := !![0, -1; 1, 0]

/-- Noncommutativity witness on `Matrix (Fin 2) (Fin 2) ℝ`: `A₁ * A₂ ≠ A₂ * A₁`. -/
theorem krausA1_mul_krausA2_ne : krausA1 * krausA2 ≠ krausA2 * krausA1 := by
  intro h
  have h01 := congrFun (congrFun h 0) 1
  simp [krausA1, krausA2, Matrix.mul_apply, Fin.sum_univ_two] at h01

private lemma kraus_conj_isSymm (A : Matrix (Fin 2) (Fin 2) ℝ)
    {X : Matrix (Fin 2) (Fin 2) ℝ} (hX : X.IsSymm) :
    (A * X * Aᵀ).IsSymm := by
  rw [Matrix.IsSymm, Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose,
    hX.eq, Matrix.mul_assoc]

/-- Positive linear Kraus superoperator `T(X) = A₁ X A₁ᵀ + A₂ X A₂ᵀ` on `SymmMatrix 2`. -/
def krausMap2 : SymmMatrix 2 →ₗ[ℝ] SymmMatrix 2 where
  toFun X := ⟨krausA1 * X.1 * krausA1ᵀ + krausA2 * X.1 * krausA2ᵀ,
    (kraus_conj_isSymm krausA1 X.2).add (kraus_conj_isSymm krausA2 X.2)⟩
  map_add' X Y := by
    apply Subtype.ext
    change krausA1 * (X.1 + Y.1) * krausA1ᵀ + krausA2 * (X.1 + Y.1) * krausA2ᵀ =
      (krausA1 * X.1 * krausA1ᵀ + krausA2 * X.1 * krausA2ᵀ) +
      (krausA1 * Y.1 * krausA1ᵀ + krausA2 * Y.1 * krausA2ᵀ)
    simp only [Matrix.mul_add, Matrix.add_mul]
    abel
  map_smul' c X := by
    apply Subtype.ext
    change krausA1 * (c • X.1) * krausA1ᵀ + krausA2 * (c • X.1) * krausA2ᵀ =
      c • (krausA1 * X.1 * krausA1ᵀ + krausA2 * X.1 * krausA2ᵀ)
    simp only [Matrix.mul_smul, Matrix.smul_mul, smul_add]

private lemma symm2_quad_expand (X : SymmMatrix 2) (v : Fin 2 → ℝ) :
    v ⬝ᵥ X.1 *ᵥ v =
      (v 0) ^ 2 * X.1 0 0 + 2 * v 0 * v 1 * X.1 0 1 + (v 1) ^ 2 * X.1 1 1 := by
  have h01 : X.1 1 0 = X.1 0 1 := by
    have h := congrFun (congrFun X.2 0) 1
    simpa [Matrix.transpose_apply] using h
  simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_two, h01]
  ring

private lemma krausMap2_quad_expand (X : SymmMatrix 2) (v : Fin 2 → ℝ) :
    v ⬝ᵥ (krausMap2 X).1 *ᵥ v =
      (4 * (v 0) ^ 2 + (v 1) ^ 2) * X.1 0 0 +
      2 * v 0 * v 1 * X.1 0 1 +
      ((v 0) ^ 2 + (v 1) ^ 2) * X.1 1 1 := by
  have h01 : X.1 1 0 = X.1 0 1 := by
    have h := congrFun (congrFun X.2 0) 1
    simpa [Matrix.transpose_apply] using h
  simp only [krausMap2, LinearMap.coe_mk, AddHom.coe_mk, Matrix.add_mulVec, dotProduct_add]
  simp only [krausA1, krausA2, dotProduct, Matrix.mulVec, Matrix.transpose_apply,
    Fin.sum_univ_two, Matrix.mul_apply, Matrix.of_apply, Matrix.cons_val',
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, h01]
  ring

private lemma symm2_psd_diag_nonneg {X : SymmMatrix 2} (hX : X ∈ symmPSDCone 2) :
    0 ≤ X.1 0 0 ∧ 0 ≤ X.1 1 1 := by
  have hq : ∀ v : Fin 2 → ℝ, 0 ≤ v ⬝ᵥ X.1 *ᵥ v := fun v => by
    simpa [star_trivial] using hX.dotProduct_mulVec_nonneg v
  constructor
  · have h0 := hq ![1, 0]
    rw [symm2_quad_expand] at h0
    simpa using h0
  · have h1 := hq ![0, 1]
    rw [symm2_quad_expand] at h1
    simpa using h1

private lemma symm2_psd_trace_pos {X : SymmMatrix 2} (hX : X ∈ symmPSDCone 2) (hne : X ≠ 0) :
    0 < Matrix.trace X.1 := by
  obtain ⟨h00, h11⟩ := symm2_psd_diag_nonneg hX
  have htr : Matrix.trace X.1 = X.1 0 0 + X.1 1 1 := by
    simp [Matrix.trace, Matrix.diag, Fin.sum_univ_two]
  rw [htr]
  by_contra hle
  have hz0 : X.1 0 0 = 0 := by linarith
  have hz1 : X.1 1 1 = 0 := by linarith
  have hq : ∀ v : Fin 2 → ℝ, 0 ≤ v ⬝ᵥ X.1 *ᵥ v := fun v => by
    simpa [star_trivial] using hX.dotProduct_mulVec_nonneg v
  have hq_pos := hq ![1, X.1 0 1]
  have hq_neg := hq ![1, -X.1 0 1]
  rw [symm2_quad_expand, hz0, hz1] at hq_pos hq_neg
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
    one_pow, mul_zero, add_zero, zero_add, mul_one, mul_neg] at hq_pos hq_neg
  have hx01_sq_le : 2 * (X.1 0 1) ^ 2 ≤ 0 := by linarith
  have hx01 : X.1 0 1 = 0 := by
    have : (X.1 0 1) ^ 2 = 0 := le_antisymm (by linarith) (sq_nonneg _)
    exact sq_eq_zero_iff.mp this
  have hx10 : X.1 1 0 = 0 := by
    have h := congrFun (congrFun X.2 0) 1
    simpa [Matrix.transpose_apply, hx01] using h
  apply hne
  apply Subtype.ext
  ext i j
  fin_cases i <;> fin_cases j <;> simp [hz0, hz1, hx01, hx10]

/-- **Uniform Loewner Trace Sandwich for `krausMap2`**:
For every `X ∈ symmPSDCone 2`,
`((1 / 2) * Tr(X)) • I ≤_{symmPSDCone 2} krausMap2 X ≤_{symmPSDCone 2} (4 * Tr(X)) • I`. -/
theorem krausMap2_loewner_trace_sandwich {X : SymmMatrix 2} (hX : X ∈ symmPSDCone 2) :
    coneLE (symmPSDCone 2) (((1 / 2 : ℝ) * Matrix.trace X.1) • ⟨1, Matrix.isSymm_one⟩)
        (krausMap2 X) ∧
      coneLE (symmPSDCone 2) (krausMap2 X)
        ((4 * Matrix.trace X.1) • ⟨1, Matrix.isSymm_one⟩) := by
  obtain ⟨h00, h11⟩ := symm2_psd_diag_nonneg hX
  have hq : ∀ v : Fin 2 → ℝ, 0 ≤ v ⬝ᵥ X.1 *ᵥ v := fun v => by
    simpa [star_trivial] using hX.dotProduct_mulVec_nonneg v
  have htr : Matrix.trace X.1 = X.1 0 0 + X.1 1 1 := by
    simp [Matrix.trace, Matrix.diag, Fin.sum_univ_two]
  constructor
  · rw [coneLE_symmPSDCone_iff]
    intro v
    have hw1 : 0 ≤ ![2 * v 0, v 1] ⬝ᵥ X.1 *ᵥ ![2 * v 0, v 1] := hq ![2 * v 0, v 1]
    rw [symm2_quad_expand] at hw1
    have hdiff :
        v ⬝ᵥ ((krausMap2 X).1 - ((1 / 2 : ℝ) * Matrix.trace X.1) • (1 : Matrix (Fin 2) (Fin 2) ℝ)) *ᵥ v =
          (1 / 2 : ℝ) * (4 * (v 0) ^ 2 * X.1 0 0 + 4 * v 0 * v 1 * X.1 0 1 + (v 1) ^ 2 * X.1 1 1) +
          ((3 / 2 : ℝ) * (v 0) ^ 2 + (1 / 2 : ℝ) * (v 1) ^ 2) * X.1 0 0 +
          ((1 / 2 : ℝ) * (v 0) ^ 2) * X.1 1 1 := by
      simp only [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec,
        dotProduct_sub, dotProduct_smul, smul_eq_mul, krausMap2_quad_expand, htr]
      simp only [dotProduct, Fin.sum_univ_two]
      ring
    change 0 ≤ v ⬝ᵥ ((krausMap2 X).1 -
      ((1 / 2 : ℝ) * Matrix.trace X.1) • (1 : Matrix (Fin 2) (Fin 2) ℝ)) *ᵥ v
    rw [hdiff]
    have ht1 : 0 ≤ (1 / 2 : ℝ) * (4 * (v 0) ^ 2 * X.1 0 0 + 4 * v 0 * v 1 * X.1 0 1 +
        (v 1) ^ 2 * X.1 1 1) := by
      have hsq : 4 * (v 0) ^ 2 * X.1 0 0 + 4 * v 0 * v 1 * X.1 0 1 + (v 1) ^ 2 * X.1 1 1 =
          (![2 * v 0, v 1] 0) ^ 2 * X.1 0 0 + 2 * (![2 * v 0, v 1] 0) * (![2 * v 0, v 1] 1) * X.1 0 1 +
            (![2 * v 0, v 1] 1) ^ 2 * X.1 1 1 := by
        simp; ring
      rw [hsq]
      exact mul_nonneg (by norm_num) hw1
    have ht2 : 0 ≤ ((3 / 2 : ℝ) * (v 0) ^ 2 + (1 / 2 : ℝ) * (v 1) ^ 2) * X.1 0 0 :=
      mul_nonneg (by positivity) h00
    have ht3 : 0 ≤ ((1 / 2 : ℝ) * (v 0) ^ 2) * X.1 1 1 :=
      mul_nonneg (by positivity) h11
    linarith
  · rw [coneLE_symmPSDCone_iff]
    intro v
    have hw2 : 0 ≤ ![v 1, -(v 0)] ⬝ᵥ X.1 *ᵥ ![v 1, -(v 0)] := hq ![v 1, -(v 0)]
    rw [symm2_quad_expand] at hw2
    have hdiff :
        v ⬝ᵥ ((4 * Matrix.trace X.1) • (1 : Matrix (Fin 2) (Fin 2) ℝ) - (krausMap2 X).1) *ᵥ v =
          ((v 1) ^ 2 * X.1 0 0 - 2 * v 0 * v 1 * X.1 0 1 + (v 0) ^ 2 * X.1 1 1) +
          2 * (v 1) ^ 2 * X.1 0 0 + 2 * (v 0) ^ 2 * X.1 1 1 + 3 * (v 1) ^ 2 * X.1 1 1 := by
      simp only [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec,
        dotProduct_sub, dotProduct_smul, smul_eq_mul, krausMap2_quad_expand, htr]
      simp only [dotProduct, Fin.sum_univ_two]
      ring
    change 0 ≤ v ⬝ᵥ ((4 * Matrix.trace X.1) • (1 : Matrix (Fin 2) (Fin 2) ℝ) -
      (krausMap2 X).1) *ᵥ v
    rw [hdiff]
    have ht1 : 0 ≤ (v 1) ^ 2 * X.1 0 0 - 2 * v 0 * v 1 * X.1 0 1 + (v 0) ^ 2 * X.1 1 1 := by
      have hsq : (v 1) ^ 2 * X.1 0 0 - 2 * v 0 * v 1 * X.1 0 1 + (v 0) ^ 2 * X.1 1 1 =
          (![v 1, -(v 0)] 0) ^ 2 * X.1 0 0 +
            2 * (![v 1, -(v 0)] 0) * (![v 1, -(v 0)] 1) * X.1 0 1 +
            (![v 1, -(v 0)] 1) ^ 2 * X.1 1 1 := by
        simp; ring
      rw [hsq]
      exact hw2
    have ht2 : 0 ≤ 2 * (v 1) ^ 2 * X.1 0 0 := mul_nonneg (by positivity) h00
    have ht3 : 0 ≤ 2 * (v 0) ^ 2 * X.1 1 1 := mul_nonneg (by positivity) h11
    have ht4 : 0 ≤ 3 * (v 1) ^ 2 * X.1 1 1 := mul_nonneg (by positivity) h11
    linarith

/-- For every nonzero `X ∈ symmPSDCone 2`, `krausMap2 X` lies in `interior (symmPSDCone 2)`. -/
theorem krausMap2_mem_interior {X : SymmMatrix 2} (hX : X ∈ symmPSDCone 2) (hne : X ≠ 0) :
    krausMap2 X ∈ interior (symmPSDCone 2 : Set (SymmMatrix 2)) := by
  have htr_pos : 0 < Matrix.trace X.1 := symm2_psd_trace_pos hX hne
  have hc_pos : 0 < (1 / 2 : ℝ) * Matrix.trace X.1 := by positivity
  have hI_int : (⟨1, Matrix.isSymm_one⟩ : SymmMatrix 2) ∈ interior (symmPSDCone 2 : Set (SymmMatrix 2)) :=
    (posDef_iff_mem_interior_symmPSDCone Matrix.isSymm_one).mp Matrix.PosDef.one
  have hcI_int : (((1 / 2 : ℝ) * Matrix.trace X.1) • (⟨1, Matrix.isSymm_one⟩ : SymmMatrix 2)) ∈
      interior (symmPSDCone 2 : Set (SymmMatrix 2)) :=
    smul_mem_interior_of_pos (symmPSDCone 2) hc_pos hI_int
  have hdiff : krausMap2 X - ((1 / 2 : ℝ) * Matrix.trace X.1) • ⟨1, Matrix.isSymm_one⟩ ∈
      symmPSDCone 2 := (krausMap2_loewner_trace_sandwich hX).1
  have hrew : krausMap2 X =
      ((1 / 2 : ℝ) * Matrix.trace X.1) • ⟨1, Matrix.isSymm_one⟩ +
        (krausMap2 X - ((1 / 2 : ℝ) * Matrix.trace X.1) • ⟨1, Matrix.isSymm_one⟩) := by
    abel
  rw [hrew]
  exact add_mem_interior_of_mem_interior_of_mem (symmPSDCone 2) hcI_int hdiff

/-- Projective diameter bound `birkhoffHilbertMetric (symmPSDCone 2) (krausMap2 U) (krausMap2 V) ≤ Real.log 8`
on `symmPSDCone 2 \ {0}`. -/
theorem krausMap2_proj_diam_le_log_eight {U V : SymmMatrix 2}
    (hU : U ∈ symmPSDCone 2) (hU_ne : U ≠ 0)
    (hV : V ∈ symmPSDCone 2) (hV_ne : V ≠ 0) :
    birkhoffHilbertMetric (symmPSDCone 2) (krausMap2 U) (krausMap2 V) ≤ Real.log 8 := by
  let I : SymmMatrix 2 := ⟨1, Matrix.isSymm_one⟩
  let u : ℝ := (1 / 2 : ℝ) * Matrix.trace U.1
  let v : ℝ := (1 / 2 : ℝ) * Matrix.trace V.1
  have hu_pos : 0 < u := by dsimp [u]; have := symm2_psd_trace_pos hU hU_ne; positivity
  have hv_pos : 0 < v := by dsimp [v]; have := symm2_psd_trace_pos hV hV_ne; positivity
  have hTU_lo : coneLE (symmPSDCone 2) (u • I) (krausMap2 U) :=
    (krausMap2_loewner_trace_sandwich hU).1
  have hTU_hi : coneLE (symmPSDCone 2) (krausMap2 U) ((8 * u) • I) := by
    have h8u : 8 * u = 4 * Matrix.trace U.1 := by dsimp [u]; ring
    rw [h8u]
    exact (krausMap2_loewner_trace_sandwich hU).2
  have hTV_lo : coneLE (symmPSDCone 2) (v • I) (krausMap2 V) :=
    (krausMap2_loewner_trace_sandwich hV).1
  have hTV_hi : coneLE (symmPSDCone 2) (krausMap2 V) ((8 * v) • I) := by
    have h8v : 8 * v = 4 * Matrix.trace V.1 := by dsimp [v]; ring
    rw [h8v]
    exact (krausMap2_loewner_trace_sandwich hV).2
  have h_le_UV : coneLE (symmPSDCone 2) (krausMap2 U) ((8 * u / v) • krausMap2 V) := by
    have h8u_nn : 0 ≤ 8 * u / v := by positivity
    have h1 : coneLE (symmPSDCone 2) ((8 * u) • I) ((8 * u / v) • krausMap2 V) := by
      change (8 * u / v) • krausMap2 V - (8 * u) • I ∈ symmPSDCone 2
      have hsc := (symmPSDCone 2).smul_mem hTV_lo h8u_nn
      have hrew : (8 * u / v) • (krausMap2 V - v • I) = (8 * u / v) • krausMap2 V - (8 * u) • I := by
        rw [smul_sub, smul_smul]
        congr 1
        field_simp [hv_pos.ne']
      rwa [hrew] at hsc
    exact coneLE_trans (symmPSDCone 2) hTU_hi h1
  have h_le_VU : coneLE (symmPSDCone 2) (krausMap2 V) ((8 * v / u) • krausMap2 U) := by
    have h8v_nn : 0 ≤ 8 * v / u := by positivity
    have h1 : coneLE (symmPSDCone 2) ((8 * v) • I) ((8 * v / u) • krausMap2 U) := by
      change (8 * v / u) • krausMap2 U - (8 * v) • I ∈ symmPSDCone 2
      have hsc := (symmPSDCone 2).smul_mem hTU_lo h8v_nn
      have hrew : (8 * v / u) • (krausMap2 U - u • I) = (8 * v / u) • krausMap2 U - (8 * v) • I := by
        rw [smul_sub, smul_smul]
        congr 1
        field_simp [hu_pos.ne']
      rwa [hrew] at hsc
    exact coneLE_trans (symmPSDCone 2) hTV_hi h1
  have hM1 : upperGauge (symmPSDCone 2) (krausMap2 U) (krausMap2 V) ≤ 8 * u / v :=
    upperGauge_le_of_feasible _ _ _ ⟨by positivity, h_le_UV⟩
  have hM2 : upperGauge (symmPSDCone 2) (krausMap2 V) (krausMap2 U) ≤ 8 * v / u :=
    upperGauge_le_of_feasible _ _ _ ⟨by positivity, h_le_VU⟩
  have _ : Nontrivial (SymmMatrix 2) := symmMatrix_nontrivial (by norm_num)
  have hTU_int := krausMap2_mem_interior hU hU_ne
  have hTV_int := krausMap2_mem_interior hV hV_ne
  have hM1_pos : 0 < upperGauge (symmPSDCone 2) (krausMap2 U) (krausMap2 V) :=
    upperGauge_pos_of_mem_interior _ (symmPSDCone_salient 2) hTU_int hTV_int
  have hM2_pos : 0 < upperGauge (symmPSDCone 2) (krausMap2 V) (krausMap2 U) :=
    upperGauge_pos_of_mem_interior _ (symmPSDCone_salient 2) hTV_int hTU_int
  have hprod : upperGauge (symmPSDCone 2) (krausMap2 U) (krausMap2 V) *
      upperGauge (symmPSDCone 2) (krausMap2 V) (krausMap2 U) ≤ (8 : ℝ) ^ 2 := by
    have hmul := mul_le_mul hM1 hM2 hM2_pos.le (by positivity)
    have hid : (8 * u / v) * (8 * v / u) = (8 : ℝ) ^ 2 := by
      field_simp [hu_pos.ne', hv_pos.ne']
    exact hmul.trans_eq hid
  rw [birkhoffHilbertMetric_eq_half_hilbertOrderDistance, hilbertOrderDistance]
  have hlog := Real.log_le_log (mul_pos hM1_pos hM2_pos) hprod
  rw [Real.log_pow] at hlog
  push_cast at hlog
  linarith

theorem tanh_half_log_eight_eq :
    Real.tanh (Real.log 8 / 2) = (7 / 9 : ℝ) := by
  rw [tanh_half_eq_exp_ratio, Real.exp_log (by norm_num)]
  norm_num

/-- **Strict Noncommutative Kraus Contraction on `symmPSDCone 2`**:
Invokes `BirkhoffHilbertConeMetric.birkhoff_contraction_theorem` to certify that the
non-commuting Kraus map `krausMap2` strictly contracts `birkhoffHilbertMetric (symmPSDCone 2)`
with contraction factor `Real.tanh (Real.log 8 / 2) = 7 / 9 < 1`. -/
theorem krausMap2_birkhoff_contraction
    {X Y : SymmMatrix 2}
    (hX : X ∈ interior (symmPSDCone 2 : Set (SymmMatrix 2)))
    (hY : Y ∈ interior (symmPSDCone 2 : Set (SymmMatrix 2))) :
    birkhoffHilbertMetric (symmPSDCone 2) (krausMap2 X) (krausMap2 Y) ≤
      (7 / 9 : ℝ) * birkhoffHilbertMetric (symmPSDCone 2) X Y ∧
      krausA1 * krausA2 ≠ krausA2 * krausA1 := by
  have _ : Nontrivial (SymmMatrix 2) := symmMatrix_nontrivial (by norm_num)
  have hΔ : 0 ≤ Real.log 8 := Real.log_nonneg (by norm_num)
  have hcontr := birkhoff_contraction_theorem (symmPSDCone 2) (symmPSDCone 2)
    (symmPSDCone_salient 2) (symmPSDCone_salient 2) krausMap2
    (fun _ hw hne => krausMap2_mem_interior hw hne) hΔ
    (fun _ _ hu hu_ne hv hv_ne => krausMap2_proj_diam_le_log_eight hu hu_ne hv hv_ne)
    hX hY
  rw [tanh_half_log_eight_eq] at hcontr
  exact ⟨hcontr, krausA1_mul_krausA2_ne⟩

end KrausContractionWitness

end InfoGeometry.PureMath.DikinBirkhoffSymmetricConeBridge
