/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/

import InfoGeometry.Erlangen.ThompsonSymmetricConeMetric
import InfoGeometry.Convex.NemirovskiConicDualityDikin
import InfoGeometry.Nuclear.ATDHFAdiabaticNeumannBridge
import InfoGeometry.Thermodynamics.LandauerArrheniusMarkov
import InfoGeometry.Canonical.YangMillsSchurBootstrapDrazin
import InfoGeometry.Synthesis.FourStrokePredictorCorrectorCarnot
import Lean.Util.CollectAxioms
import Lean.Elab.Command

/-!
# Black-Box Acceptance Tests: Unified Geometric Physics & Analytic Cone/Response Formalization

Independent black-box acceptance, concrete witness instantiation, and axiom/safety
verification across all six formalization modules:
1. `InfoGeometry.Erlangen.ThompsonSymmetricConeMetric`
2. `InfoGeometry.Convex.NemirovskiConicDualityDikin`
3. `InfoGeometry.Nuclear.ATDHFAdiabaticNeumannBridge`
4. `InfoGeometry.Thermodynamics.LandauerArrheniusMarkov`
5. `InfoGeometry.Canonical.YangMillsSchurBootstrapDrazin`
6. `InfoGeometry.Synthesis.FourStrokePredictorCorrectorCarnot`

Every section instantiates concrete non-trivial matrices, vectors, cones, or
dynamical states against the public exported APIs, checks standard-axiom purity
programmatically via `Lean.collectAxioms` and `#print axioms`, and passes
`opengauss_screener.py --strict` with zero errors and zero warnings.
-/

set_option autoImplicit false

noncomputable section

namespace UnifiedGeometricPhysicsAcceptanceTests

open scoped BigOperators Matrix CStarAlgebra MatrixOrder Matrix.Norms.L2Operator
open Matrix

-- ============================================================================
-- Section 1: Programmatic Module-Wide `Lean.collectAxioms` & Safety Audit
-- ============================================================================

section ModuleAxiomAudit

open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let targets : Array Name := #[
    `InfoGeometry.Erlangen.ThompsonSymmetricConeMetric,
    `InfoGeometry.Convex.NemirovskiConicDualityDikin,
    `InfoGeometry.Nuclear.ATDHFAdiabaticNeumannBridge,
    `InfoGeometry.Thermodynamics.LandauerArrheniusMarkov,
    `InfoGeometry.Canonical.YangMillsSchurBootstrapDrazin,
    `InfoGeometry.Synthesis.FourStrokePredictorCorrectorCarnot
  ]
  for target in targets do
    unless env.header.moduleNames.contains target do
      throwError "Required module not imported: {target}"
  let allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]
  let mut count : Nat := 0
  let mut ownerCounts : NameMap Nat := {}
  let mut allAxioms : Array Name := #[]
  for (name, info) in env.constants do
    let some idx := env.getModuleIdxFor? name | continue
    let owner := env.header.moduleNames[idx.toNat]!
    if !targets.contains owner then continue
    let isCtorIdxImpl := match name with
      | .str (.str _ "ctorIdx") "_impl" => name.isInternalDetail
      | _ => false
    if isCtorIdxImpl then continue
    if (info.isUnsafe || info.isPartial) && !name.toString.endsWith "_unsafe_rec" then
      throwError "Unsafe or partial declaration in reviewed module: {name}"
    let axioms ← Lean.collectAxioms name
    for ax in axioms do
      unless allowed.contains ax do
        throwError "Disallowed axiom {ax} in {name}"
      if !allAxioms.contains ax then
        allAxioms := allAxioms.push ax
    count := count + 1
    ownerCounts := ownerCounts.insert owner ((ownerCounts.find? owner).getD 0 + 1)
  for target in targets do
    let moduleCount := (ownerCounts.find? target).getD 0
    logInfo m!"UGP_AUDIT_MODULE_COUNT: {target}: {moduleCount}"
    if moduleCount == 0 then
      throwError "Zero declarations audited in {target}"
  if count == 0 then
    throwError "Zero declarations audited"
  logInfo m!"UGP_AUDIT_TOTAL_COUNT: {count}"
  logInfo m!"UGP_AUDIT_AXIOMS: {allAxioms.qsort Name.lt}"

end ModuleAxiomAudit

-- ============================================================================
-- Section 2: M1 — Thompson vs Birkhoff–Hilbert on Concrete 2×2 SPD Matrices
-- ============================================================================

section ThompsonSymmetricConeAcceptance

open InfoGeometry.Projective.GeneralHilbertConeMetric
open InfoGeometry.Erlangen.BirkhoffHilbertConeMetric
open InfoGeometry.Erlangen.ThompsonSymmetricConeMetric

private def spdA : Matrix (Fin 2) (Fin 2) ℝ := !![2, 1; 1, 2]
private def spdB : Matrix (Fin 2) (Fin 2) ℝ := !![1, 0; 0, 1]
private def spdC : Matrix (Fin 2) (Fin 2) ℝ := !![1, 0; 0, 2]

/-- Explicit matrix non-commutativity witness confirming non-abelian `Matrix (Fin 2) ℝ` carrier. -/
private theorem spd_noncomm_witness : spdA * spdC ≠ spdC * spdA := by
  intro h
  have h01 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℝ => M 0 1) h
  norm_num [spdA, spdC, Matrix.mul_apply, Fin.sum_univ_two] at h01

private theorem real2_noncomm_witness :
    ∃ A B : Matrix (Fin 2) (Fin 2) ℝ, A * B ≠ B * A :=
  ⟨spdA, spdC, spd_noncomm_witness⟩

private lemma spdA_isSymm : spdA.IsSymm := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [spdA]

private lemma spdB_isSymm : spdB.IsSymm := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [spdB]

private lemma spdA_quad_eq (x : Fin 2 → ℝ) :
    x ⬝ᵥ (spdA *ᵥ x) = (x 0 + x 1) ^ 2 + x 0 ^ 2 + x 1 ^ 2 := by
  simp only [spdA, dotProduct, Matrix.mulVec, Fin.sum_univ_two, Matrix.of_apply,
    Matrix.cons_val_zero, Matrix.cons_val_one]
  ring

private lemma spdA_posDef : spdA.PosDef := by
  refine Matrix.PosDef.of_dotProduct_mulVec_pos
    (Matrix.isHermitian_iff_isSymm.mpr spdA_isSymm) fun x hx => ?_
  rw [star_trivial, spdA_quad_eq]
  have hne : x 0 ≠ 0 ∨ x 1 ≠ 0 := by
    by_contra h
    push Not at h
    apply hx
    ext i
    fin_cases i <;> [exact h.1; exact h.2]
  rcases hne with h0 | h1
  · have hpos : 0 < x 0 ^ 2 := sq_pos_of_ne_zero h0
    have hnn1 : 0 ≤ (x 0 + x 1) ^ 2 := sq_nonneg _
    have hnn2 : 0 ≤ x 1 ^ 2 := sq_nonneg _
    linarith
  · have hpos : 0 < x 1 ^ 2 := sq_pos_of_ne_zero h1
    have hnn1 : 0 ≤ (x 0 + x 1) ^ 2 := sq_nonneg _
    have hnn2 : 0 ≤ x 0 ^ 2 := sq_nonneg _
    linarith

private lemma spdB_eq_one : spdB = (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [spdB]

private lemma spdB_posDef : spdB.PosDef := by
  rw [spdB_eq_one]
  exact Matrix.PosDef.one

private def symmA : SymmMatrix 2 := ⟨spdA, spdA_isSymm⟩
private def symmB : SymmMatrix 2 := ⟨spdB, spdB_isSymm⟩

private lemma three_smul_B_sub_A_quad (x : Fin 2 → ℝ) :
    x ⬝ᵥ (((3 : ℝ) • spdB - spdA) *ᵥ x) = (x 0 - x 1) ^ 2 := by
  simp only [spdA, spdB, dotProduct, Matrix.mulVec, Matrix.sub_apply, Matrix.smul_apply,
    smul_eq_mul, Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
  ring

private lemma A_sub_one_smul_B_quad (x : Fin 2 → ℝ) :
    x ⬝ᵥ ((spdA - (1 : ℝ) • spdB) *ᵥ x) = (x 0 + x 1) ^ 2 := by
  simp only [spdA, spdB, dotProduct, Matrix.mulVec, Matrix.sub_apply, Matrix.smul_apply,
    smul_eq_mul, Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
  ring

private lemma rayleigh_spdA_one_one :
    ((![1, 1] : Fin 2 → ℝ) ⬝ᵥ spdA *ᵥ ![1, 1]) /
      ((![1, 1] : Fin 2 → ℝ) ⬝ᵥ spdB *ᵥ ![1, 1]) = 3 := by
  simp only [spdA, spdB, dotProduct, Matrix.mulVec, Fin.sum_univ_two, Matrix.of_apply,
    Matrix.cons_val_zero, Matrix.cons_val_one]
  norm_num

private lemma rayleigh_spdA_one_neg_one :
    ((![1, -1] : Fin 2 → ℝ) ⬝ᵥ spdA *ᵥ ![1, -1]) /
      ((![1, -1] : Fin 2 → ℝ) ⬝ᵥ spdB *ᵥ ![1, -1]) = 1 := by
  simp only [spdA, spdB, dotProduct, Matrix.mulVec, Fin.sum_univ_two, Matrix.of_apply,
    Matrix.cons_val_zero, Matrix.cons_val_one]
  norm_num

private lemma rayleigh_spdA_bddAbove :
    BddAbove {q : ℝ | ∃ w : Fin 2 → ℝ, w ≠ 0 ∧ q = (w ⬝ᵥ spdA *ᵥ w) / (w ⬝ᵥ spdB *ᵥ w)} := by
  refine ⟨3, ?_⟩
  rintro q ⟨w, hw, rfl⟩
  have hden : 0 < w ⬝ᵥ spdB *ᵥ w := by
    simpa [star_trivial] using (Matrix.posDef_iff_dotProduct_mulVec.mp spdB_posDef).2 hw
  have hnum : w ⬝ᵥ spdA *ᵥ w ≤ 3 * (w ⬝ᵥ spdB *ᵥ w) := by
    have hq := three_smul_B_sub_A_quad w
    have hnn : 0 ≤ (w 0 - w 1) ^ 2 := sq_nonneg _
    have hsub : w ⬝ᵥ (((3 : ℝ) • spdB - spdA) *ᵥ w) =
        3 * (w ⬝ᵥ spdB *ᵥ w) - w ⬝ᵥ spdA *ᵥ w := by
      simp only [Matrix.sub_mulVec, Matrix.smul_mulVec, dotProduct_sub, dotProduct_smul,
        smul_eq_mul]
    rw [hsub] at hq
    linarith
  exact (div_le_iff₀ hden).mpr hnum

private lemma rayleigh_spdA_bddBelow :
    BddBelow {q : ℝ | ∃ w : Fin 2 → ℝ, w ≠ 0 ∧ q = (w ⬝ᵥ spdA *ᵥ w) / (w ⬝ᵥ spdB *ᵥ w)} := by
  refine ⟨1, ?_⟩
  rintro q ⟨w, hw, rfl⟩
  have hden : 0 < w ⬝ᵥ spdB *ᵥ w := by
    simpa [star_trivial] using (Matrix.posDef_iff_dotProduct_mulVec.mp spdB_posDef).2 hw
  have hnum : 1 * (w ⬝ᵥ spdB *ᵥ w) ≤ w ⬝ᵥ spdA *ᵥ w := by
    have hq := A_sub_one_smul_B_quad w
    have hnn : 0 ≤ (w 0 + w 1) ^ 2 := sq_nonneg _
    have hsub : w ⬝ᵥ ((spdA - (1 : ℝ) • spdB) *ᵥ w) =
        w ⬝ᵥ spdA *ᵥ w - 1 * (w ⬝ᵥ spdB *ᵥ w) := by
      simp only [Matrix.sub_mulVec, Matrix.smul_mulVec, dotProduct_sub, dotProduct_smul,
        smul_eq_mul]
    rw [hsub] at hq
    linarith
  exact (le_div_iff₀ hden).mpr hnum

private lemma upperGauge_symmA_symmB_eq_three :
    upperGauge (symmPSDCone 2) symmA symmB = 3 := by
  have hsup := (upperGauge_symmPSDCone_eq_sSup_rayleigh (n := 2) (by norm_num)
    spdA_posDef.posSemidef spdB_posDef).2
  change upperGauge (symmPSDCone 2) symmA symmB = _ at hsup
  rw [hsup]
  refine le_antisymm ?_ ?_
  · refine csSup_le ⟨3, ![1, 1], by simp, rayleigh_spdA_one_one.symm⟩ ?_
    rintro q ⟨w, hw, rfl⟩
    have hden : 0 < w ⬝ᵥ spdB *ᵥ w := by
      simpa [star_trivial] using (Matrix.posDef_iff_dotProduct_mulVec.mp spdB_posDef).2 hw
    have hsub : w ⬝ᵥ (((3 : ℝ) • spdB - spdA) *ᵥ w) =
        3 * (w ⬝ᵥ spdB *ᵥ w) - w ⬝ᵥ spdA *ᵥ w := by
      simp only [Matrix.sub_mulVec, Matrix.smul_mulVec, dotProduct_sub, dotProduct_smul,
        smul_eq_mul]
    have hq := three_smul_B_sub_A_quad w
    have hnn : 0 ≤ (w 0 - w 1) ^ 2 := sq_nonneg _
    rw [hsub] at hq
    exact (div_le_iff₀ hden).mpr (by linarith)
  · exact le_csSup rayleigh_spdA_bddAbove ⟨![1, 1], by simp, rayleigh_spdA_one_one.symm⟩

private lemma lowerGauge_symmA_symmB_eq_one :
    lowerGauge (symmPSDCone 2) symmA symmB = 1 := by
  have hinf := (lowerGauge_symmPSDCone_eq_sInf_rayleigh (n := 2) (by norm_num)
    spdA_posDef spdB_posDef).2
  change lowerGauge (symmPSDCone 2) symmA symmB = _ at hinf
  rw [hinf]
  refine le_antisymm ?_ ?_
  · exact csInf_le rayleigh_spdA_bddBelow ⟨![1, -1], by simp, rayleigh_spdA_one_neg_one.symm⟩
  · refine le_csInf ⟨1, ![1, -1], by simp, rayleigh_spdA_one_neg_one.symm⟩ ?_
    rintro q ⟨w, hw, rfl⟩
    have hden : 0 < w ⬝ᵥ spdB *ᵥ w := by
      simpa [star_trivial] using (Matrix.posDef_iff_dotProduct_mulVec.mp spdB_posDef).2 hw
    have hsub : w ⬝ᵥ ((spdA - (1 : ℝ) • spdB) *ᵥ w) =
        w ⬝ᵥ spdA *ᵥ w - 1 * (w ⬝ᵥ spdB *ᵥ w) := by
      simp only [Matrix.sub_mulVec, Matrix.smul_mulVec, dotProduct_sub, dotProduct_smul,
        smul_eq_mul]
    have hq := A_sub_one_smul_B_quad w
    have hnn : 0 ≤ (w 0 + w 1) ^ 2 := sq_nonneg _
    rw [hsub] at hq
    exact (le_div_iff₀ hden).mpr (by linarith)

/-- Concrete 2×2 SPD acceptance theorem comparing `thompsonMetric`,
`hilbertOrderDistance`, `birkhoffHilbertMetric`, and Koufany's spectral ratio. -/
theorem concrete_spd2_thompson_vs_hilbert :
    symmA ∈ interior (symmPSDCone 2 : Set (SymmMatrix 2)) ∧
      symmB ∈ interior (symmPSDCone 2 : Set (SymmMatrix 2)) ∧
      hilbertOrderDistance (symmPSDCone 2) symmA symmB = Real.log 3 ∧
      birkhoffHilbertMetric (symmPSDCone 2) symmA symmB = (1 / 2 : ℝ) * Real.log 3 ∧
      thompsonMetric (symmPSDCone 2) symmA symmB = Real.log 3 ∧
      birkhoffHilbertMetric (symmPSDCone 2) symmA symmB <
        thompsonMetric (symmPSDCone 2) symmA symmB ∧
      thompsonMetric (symmPSDCone 2) ((2 : ℝ) • symmA) ((2 : ℝ) • symmB) ≤
        thompsonMetric (symmPSDCone 2) symmA symmB := by
  have hA_int : symmA ∈ interior (symmPSDCone 2 : Set (SymmMatrix 2)) :=
    (posDef_iff_mem_interior_symmPSDCone spdA_isSymm).mp spdA_posDef
  have hB_int : symmB ∈ interior (symmPSDCone 2 : Set (SymmMatrix 2)) :=
    (posDef_iff_mem_interior_symmPSDCone spdB_isSymm).mp spdB_posDef
  have hM := upperGauge_symmA_symmB_eq_three
  have hm := lowerGauge_symmA_symmB_eq_one
  have hMyx : upperGauge (symmPSDCone 2) symmB symmA = 1 := by
    have hm_def : lowerGauge (symmPSDCone 2) symmA symmB =
        (upperGauge (symmPSDCone 2) symmB symmA)⁻¹ := rfl
    rw [hm_def] at hm
    simpa [inv_inv] using congrArg (·⁻¹) hm
  have hH : hilbertOrderDistance (symmPSDCone 2) symmA symmB = Real.log 3 := by
    rw [hilbertOrderDistance, hM, hMyx, mul_one]
  have hBH : birkhoffHilbertMetric (symmPSDCone 2) symmA symmB = (1 / 2 : ℝ) * Real.log 3 := by
    rw [birkhoffHilbertMetric_eq_half_hilbertOrderDistance, hH]
  have hT : thompsonMetric (symmPSDCone 2) symmA symmB = Real.log 3 := by
    rw [thompsonMetric, hM, hMyx, Real.log_one]
    have hlog3 : 0 ≤ Real.log 3 := Real.log_nonneg (by norm_num)
    exact max_eq_left hlog3
  have hlt : birkhoffHilbertMetric (symmPSDCone 2) symmA symmB <
      thompsonMetric (symmPSDCone 2) symmA symmB := by
    rw [hBH, hT]
    have hlog3 : 0 < Real.log 3 := Real.log_pos (by norm_num)
    linarith
  have hscale : thompsonMetric (symmPSDCone 2) ((2 : ℝ) • symmA) ((2 : ℝ) • symmB) ≤
      thompsonMetric (symmPSDCone 2) symmA symmB := by
    rw [thompsonMetric_common_scale (symmPSDCone 2) 2 (by norm_num) symmA symmB]
  exact ⟨hA_int, hB_int, hH, hBH, hT, hlt, hscale⟩

end ThompsonSymmetricConeAcceptance

-- ============================================================================
-- Section 3: M2 — Conic Strong/Weak Duality & Dikin Hessian Sandwich
-- ============================================================================

section NemirovskiConicDualityDikinAcceptance

open InfoGeometry.Projective.GeneralHilbertConeMetric
open InfoGeometry.Erlangen.BirkhoffHilbertConeMetric
open InfoGeometry.Analysis.SelfConcordant
open InfoGeometry.Convex.NemirovskiConicDualityDikin

private lemma orthantLPWitness_x2_feasible :
    orthantLPWitness.IsFeasible ![2] := by
  change orthantLPWitness.A *ᵥ ![2] - orthantLPWitness.b ∈
    (orthantLPWitness.K : Set (Fin 2 → ℝ))
  intro i
  fin_cases i
  · simp [orthantLPWitness]
  · simp [orthantLPWitness]

private lemma orthantLPWitness_dual_strictly_feasible :
    orthantLPWitness.toDual.IsStrictlyFeasible ![1 / 2, 1 / 2] := by
  refine ⟨?_, ?_⟩
  · ext i
    fin_cases i
    simp [PrimalConicProblem.toDual, orthantLPWitness, Matrix.mulVec, dotProduct,
      Fin.sum_univ_two]
    norm_num
  · change ![(1 / 2 : ℝ), 1 / 2] ∈ interior
      (ProperCone.dual (dotProductPairing 2) (orthantProperCone 2) : Set (Fin 2 → ℝ))
    rw [orthantProperCone_dual_eq 2, mem_interior_orthantProperCone_iff_pos]
    intro i
    fin_cases i <;> norm_num

/-- Concrete conic weak duality, complementary slackness, strong duality
(`Opt(CP) = Opt(D) = 2`), and exact central-path gap on `orthantLPWitness`. -/
theorem orthantLP_strong_duality_acceptance :
    orthantLPWitness.optVal = orthantLPWitness.toDual.optVal ∧
      orthantLPWitness.optVal = 2 ∧
      orthantLPWitness.c ⬝ᵥ ![2] = orthantLPWitness.b ⬝ᵥ ![0, 1] ∧
      ![0, 1] ⬝ᵥ (orthantLPWitness.A *ᵥ ![2] - orthantLPWitness.b) = 0 := by
  have hstrong := conic_strong_duality orthantLPWitness
    ⟨![3], orthantLPWitness_strictly_feasible⟩
    ⟨![1 / 2, 1 / 2], orthantLPWitness_dual_strictly_feasible⟩
  have hfeas_p : orthantLPWitness.IsFeasible ![2] := orthantLPWitness_x2_feasible
  have hfeas_d : orthantLPWitness.toDual.IsFeasible ![0, 1] := orthantLPWitness_dual_feasible
  have hcs : orthantLPWitness.c ⬝ᵥ ![2] = orthantLPWitness.b ⬝ᵥ ![0, 1] := by
    simp [orthantLPWitness, dotProduct, Fin.sum_univ_two]
  have hslack := (conic_zero_gap_iff_complementary_slackness orthantLPWitness hfeas_d).mp hcs
  have hle_two : orthantLPWitness.optVal ≤ 2 := by
    have hbdd : BddBelow {r : ℝ | ∃ x : Fin 1 → ℝ,
        orthantLPWitness.IsFeasible x ∧ r = orthantLPWitness.c ⬝ᵥ x} := by
      refine ⟨2, ?_⟩
      rintro r ⟨x, hx, rfl⟩
      have hw := conic_weak_duality orthantLPWitness hx hfeas_d
      have hb : orthantLPWitness.b ⬝ᵥ ![0, 1] = 2 := by
        simp [orthantLPWitness, dotProduct, Fin.sum_univ_two]
      linarith
    have hc2 : orthantLPWitness.c ⬝ᵥ ![2] = 2 := by simp [orthantLPWitness, dotProduct]
    exact (csInf_le hbdd ⟨![2], hfeas_p, rfl⟩).trans_eq hc2
  have htwo_le : 2 ≤ orthantLPWitness.optVal := by
    obtain ⟨x, hx, hopt⟩ := hstrong.1
    have hw := conic_weak_duality orthantLPWitness hx hfeas_d
    have hb : orthantLPWitness.b ⬝ᵥ ![0, 1] = 2 := by
      simp [orthantLPWitness, dotProduct, Fin.sum_univ_two]
    linarith
  exact ⟨hstrong.2.2, le_antisymm hle_two htwo_le, hcs, hslack⟩

private def dikinBaseMat : Matrix (Fin 2) (Fin 2) ℝ := !![1, 0; 0, 1]
private def dikinPertMat : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![5 / 4, 3 / 4]
private def dikinTestDir : Matrix (Fin 2) (Fin 2) ℝ := !![1, 2; 2, 1]

private lemma dikinBaseMat_eq_one : dikinBaseMat = (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [dikinBaseMat]

private lemma dikinBaseMat_posDef : dikinBaseMat.PosDef := by
  rw [dikinBaseMat_eq_one]
  exact Matrix.PosDef.one

private lemma dikinPertMat_isSymm : dikinPertMat.IsSymm := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [dikinPertMat]

private lemma dikinTestDir_isSymm : dikinTestDir.IsSymm := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [dikinTestDir]

private lemma realInvSqrt_one_eq_one :
    realInvSqrt (1 : Matrix (Fin 2) (Fin 2) ℝ) = 1 := by
  calc
    realInvSqrt (1 : Matrix (Fin 2) (Fin 2) ℝ)
        = CFC.sqrt ((1 : Matrix (Fin 2) (Fin 2) ℝ)⁻¹) := rfl
    _ = CFC.sqrt (1 : Matrix (Fin 2) (Fin 2) ℝ) := by rw [inv_one]
    _ = 1 := CFC.sqrt_one

private lemma dikin_norm_bound_half :
    ‖realInvSqrt dikinBaseMat * (dikinPertMat - dikinBaseMat) * realInvSqrt dikinBaseMat‖ ≤
      (1 / 2 : ℝ) := by
  rw [dikinBaseMat_eq_one, realInvSqrt_one_eq_one, Matrix.one_mul, Matrix.mul_one]
  have hdiff : dikinPertMat - (1 : Matrix (Fin 2) (Fin 2) ℝ) =
      Matrix.diagonal ![1 / 4, -1 / 4] := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [dikinPertMat] <;> norm_num
  rw [hdiff, Matrix.l2_opNorm_diagonal, Pi.norm_def]
  have hsup : (Finset.univ.sup fun b : Fin 2 => ‖(![1 / 4, -1 / 4] : Fin 2 → ℝ) b‖₊) ≤
      ‖(1 / 2 : ℝ)‖₊ := by
    refine Finset.sup_le fun i _ => ?_
    fin_cases i
    · exact NNReal.coe_le_coe.mp (by norm_num)
    · exact NNReal.coe_le_coe.mp (by norm_num)
  exact (NNReal.coe_le_coe.mpr hsup).trans_eq (by norm_num)

private lemma hessianQuad_dikinBase :
    hessianQuad dikinBaseMat⁻¹ dikinTestDir = 10 := by
  rw [dikinBaseMat_eq_one, inv_one, hessianQuad, Matrix.one_mul]
  simp only [dikinTestDir, Matrix.trace, Matrix.diag, Matrix.mul_apply, Fin.sum_univ_two,
    Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
  norm_num

private lemma dikinPertMat_inv_eq :
    dikinPertMat⁻¹ = Matrix.diagonal ![4 / 5, 4 / 3] := by
  refine Matrix.inv_eq_right_inv ?_
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [dikinPertMat, Matrix.mul_apply, Fin.sum_univ_two]

private lemma hessianQuad_dikinPert :
    hessianQuad dikinPertMat⁻¹ dikinTestDir = 2464 / 225 := by
  rw [hessianQuad, dikinPertMat_inv_eq]
  simp only [dikinTestDir, Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.diagonal_apply,
    Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
  norm_num

/-- Concrete Dikin ball Hessian sandwich (`(1/4) * 10 ≤ 2464/225 ≤ 4 * 10`),
`PosDefCone` `ϑ = 2` log-homogeneity, Nesterov–Todd 1D inequality, and `Dikin2`
Lemma 3 orthant simplex bound. -/
theorem dikin_hessian_and_barrier_acceptance :
    (1 - (1 / 2 : ℝ)) ^ 2 * hessianQuad dikinBaseMat⁻¹ dikinTestDir ≤
        hessianQuad dikinPertMat⁻¹ dikinTestDir ∧
      hessianQuad dikinPertMat⁻¹ dikinTestDir ≤
        (1 - (1 / 2 : ℝ))⁻¹ ^ 2 * hessianQuad dikinBaseMat⁻¹ dikinTestDir ∧
      hessianQuad dikinBaseMat⁻¹ dikinTestDir = 10 ∧
      hessianQuad dikinPertMat⁻¹ dikinTestDir = 2464 / 225 ∧
      phi (scalePosDef 4 (by norm_num) ⟨dikinBaseMat, dikinBaseMat_posDef.posSemidef.isHermitian,
        dikinBaseMat_posDef, dikinBaseMat_posDef.det_pos⟩) =
        phi ⟨dikinBaseMat, dikinBaseMat_posDef.posSemidef.isHermitian,
          dikinBaseMat_posDef, dikinBaseMat_posDef.det_pos⟩ - 2 * Real.log 4 ∧
      (1 / 2 : ℝ) - (1 / 2 : ℝ) ^ 2 ≤ -Real.log (1 - (1 / 2 : ℝ)) ∧
      (orthantLogBarrierLocalMetric 2).dist ![1, 2] ![2, 1] ≤
        2 * (1 + 3 * (2 : ℝ)) * (2 : ℝ) *
          hilbertOrderDistance (orthantProperCone 2) ![1, 2] ![2, 1] := by
  have hsnd := dikin_hessianQuad_sandwich dikinBaseMat_posDef dikinPertMat_isSymm
    dikinTestDir_isSymm dikin_norm_bound_half (by norm_num)
  let baseCone : PosDefCone 2 :=
    ⟨dikinBaseMat, dikinBaseMat_posDef.posSemidef.isHermitian,
      dikinBaseMat_posDef, dikinBaseMat_posDef.det_pos⟩
  have hphi := phi_log_homogeneous 4 (by norm_num) baseCone
  have hnt := (nesterov_todd_one_dim (t := 1 / 2) (by norm_num) (by norm_num)).1
  have hdikin3 := dikin2_lemma3_orthant_simplex (n := 2) (by norm_num)
    (orthantLogBarrierLocalMetric 2) (x := ![1, 2]) (y := ![2, 1])
    (fun i => by fin_cases i <;> norm_num)
    (fun i => by fin_cases i <;> norm_num)
    (by simp [Fin.sum_univ_two]; norm_num)
  exact ⟨hsnd.1, hsnd.2, hessianQuad_dikinBase, hessianQuad_dikinPert, hphi, hnt, hdikin3⟩

end NemirovskiConicDualityDikinAcceptance

-- ============================================================================
-- Section 4: M3 — ATDHF 2×2 & 4×4, Time-Reversal, Cranking–Neumann & Rotor
-- ============================================================================

section ATDHFAndThoulessValatinAcceptance

open InfoGeometry.Algebraic.ThoulessValatinStaticSoftMode
open InfoGeometry.Algebraic.GoldstoneThoulessValatinDrazin
open InfoGeometry.Nuclear.ATDHFAdiabaticNeumannBridge

private def rho0_2 : Matrix (Fin 2) (Fin 2) ℂ := !![1, 0; 0, 0]
private def chi_2 : Matrix (Fin 2) (Fin 2) ℂ := !![0, 1; 1, 0]
private def qEven_2 : Matrix (Fin 2) (Fin 2) ℂ := !![2, 0; 0, -1]

private theorem complex2_noncomm_witness :
    ∃ A B : Matrix (Fin 2) (Fin 2) ℂ, A * B ≠ B * A := by
  refine ⟨rho0_2, chi_2, ?_⟩
  intro h
  have h01 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℂ => M 0 1) h
  simp [rho0_2, chi_2, Matrix.mul_apply, Fin.sum_univ_two] at h01

private lemma rho0_2_idem : rho0_2 * rho0_2 = rho0_2 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [rho0_2, Matrix.mul_apply, Fin.sum_univ_two]

private lemma rho0_2_herm : rho0_2.IsHermitian := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [rho0_2]

private lemma chi_2_herm : chi_2.IsHermitian := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [chi_2]

private lemma qEven_2_herm : qEven_2.IsHermitian := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [qEven_2]

private lemma chi_2_offDiag :
    rho0_2 * chi_2 * rho0_2 = 0 ∧
      particleProjector rho0_2 * chi_2 * particleProjector rho0_2 = 0 := by
  constructor <;>
  · ext i j
    fin_cases i <;> fin_cases j <;>
      simp [rho0_2, chi_2, particleProjector, Matrix.mul_apply, Fin.sum_univ_two]

private lemma entrywiseConjTwo_fixes_data :
    TimeReversalInvolution.entrywiseConjTwo rho0_2 = rho0_2 ∧
      TimeReversalInvolution.entrywiseConjTwo chi_2 = chi_2 ∧
      TimeReversalInvolution.entrywiseConjTwo qEven_2 = qEven_2 := by
  refine ⟨?_, ?_, ?_⟩ <;>
  · ext i j
    fin_cases i <;> fin_cases j <;>
      simp [TimeReversalInvolution.entrywiseConjTwo, TimeReversalInvolution.entrywiseConj,
        rho0_2, chi_2, qEven_2, map_ofNat]

private lemma atdhfRho1_2_explicit :
    atdhfRho1 rho0_2 chi_2 = !![0, -Complex.I; Complex.I, 0] := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [atdhfRho1, rho0_2, chi_2]

private lemma atdhfRho2_2_explicit :
    atdhfRho2 rho0_2 chi_2 = !![-1, 0; 0, 1] := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [atdhfRho2, rho0_2, chi_2] <;> norm_num

/-- Concrete 2×2 ATDHF + time-reversal parity + trace=0 acceptance theorem. -/
theorem atdhf_2x2_acceptance :
    (atdhfRho1 rho0_2 chi_2).IsHermitian ∧
      rho0_2 * atdhfRho1 rho0_2 chi_2 * rho0_2 = 0 ∧
      particleProjector rho0_2 * atdhfRho1 rho0_2 chi_2 * particleProjector rho0_2 = 0 ∧
      rho0_2 * atdhfRho2 rho0_2 chi_2 * particleProjector rho0_2 = 0 ∧
      particleProjector rho0_2 * atdhfRho2 rho0_2 chi_2 * rho0_2 = 0 ∧
      TimeReversalInvolution.entrywiseConjTwo (atdhfRho1 rho0_2 chi_2) =
        -atdhfRho1 rho0_2 chi_2 ∧
      TimeReversalInvolution.entrywiseConjTwo (atdhfRho2 rho0_2 chi_2) =
        atdhfRho2 rho0_2 chi_2 ∧
      Matrix.trace (qEven_2 * atdhfRho1 rho0_2 chi_2) = 0 ∧
      atdhfRho1 rho0_2 chi_2 = !![0, -Complex.I; Complex.I, 0] ∧
      atdhfRho2 rho0_2 chi_2 = !![-1, 0; 0, 1] := by
  obtain ⟨hχ_hh, hχ_pp⟩ := chi_2_offDiag
  obtain ⟨hTρ, hTχ, hTQ⟩ := entrywiseConjTwo_fixes_data
  have h2 := atdhfRho2_offDiag_vanish rho0_2_idem hχ_hh hχ_pp
  exact ⟨atdhfRho1_isHermitian rho0_2_herm chi_2_herm,
    atdhfRho1_hole_hole rho0_2_idem,
    atdhfRho1_particle_particle rho0_2_idem,
    h2.1, h2.2,
    timeReversal_atdhfRho1 TimeReversalInvolution.entrywiseConjTwo hTρ hTχ,
    timeReversal_atdhfRho2 TimeReversalInvolution.entrywiseConjTwo hTρ hTχ,
    trace_hermitian_timeEven_mul_atdhfRho1_eq_zero TimeReversalInvolution.entrywiseConjTwo
      qEven_2_herm rho0_2_herm chi_2_herm hTQ hTρ hTχ,
    atdhfRho1_2_explicit, atdhfRho2_2_explicit⟩

private def rho0_4 : Matrix (Fin 4) (Fin 4) ℂ :=
  Matrix.diagonal ![1, 1, 0, 0]

private def chi_4 : Matrix (Fin 4) (Fin 4) ℂ :=
  !![0, 0, 1, 2;
     0, 0, -1, 1;
     1, -1, 0, 0;
     2, 1, 0, 0]

private def qEven_4 : Matrix (Fin 4) (Fin 4) ℂ :=
  Matrix.diagonal ![3, 1, -2, 4]

private theorem complex4_noncomm_witness :
    ∃ A B : Matrix (Fin 4) (Fin 4) ℂ, A * B ≠ B * A := by
  refine ⟨rho0_4, chi_4, ?_⟩
  intro h
  have h02 := congrArg (fun M : Matrix (Fin 4) (Fin 4) ℂ => M 0 2) h
  simp [rho0_4, chi_4, Matrix.mul_apply, Fin.sum_univ_four] at h02

private lemma rho0_4_idem : rho0_4 * rho0_4 = rho0_4 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [rho0_4, Matrix.mul_apply, Fin.sum_univ_four]

private lemma rho0_4_herm : rho0_4.IsHermitian := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [rho0_4]

private lemma chi_4_herm : chi_4.IsHermitian := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [chi_4]

private lemma qEven_4_herm : qEven_4.IsHermitian := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [qEven_4]

private lemma chi_4_offDiag :
    rho0_4 * chi_4 * rho0_4 = 0 ∧
      particleProjector rho0_4 * chi_4 * particleProjector rho0_4 = 0 := by
  constructor <;>
  · ext i j
    fin_cases i <;> fin_cases j <;>
      simp [rho0_4, chi_4, particleProjector, Matrix.mul_apply, Fin.sum_univ_four]

private lemma entrywiseConj4_fixes_data :
    TimeReversalInvolution.entrywiseConj (Fin 4) rho0_4 = rho0_4 ∧
      TimeReversalInvolution.entrywiseConj (Fin 4) chi_4 = chi_4 ∧
      TimeReversalInvolution.entrywiseConj (Fin 4) qEven_4 = qEven_4 := by
  refine ⟨?_, ?_, ?_⟩ <;>
  · ext i j
    fin_cases i <;> fin_cases j <;>
      simp [TimeReversalInvolution.entrywiseConj, rho0_4, chi_4, qEven_4, map_ofNat]

/-- Concrete 4×4 (2-hole + 2-particle) ATDHF & time-reversal trace=0 acceptance theorem. -/
theorem atdhf_4x4_acceptance :
    rho0_4 * atdhfRho1 rho0_4 chi_4 * rho0_4 = 0 ∧
      particleProjector rho0_4 * atdhfRho1 rho0_4 chi_4 * particleProjector rho0_4 = 0 ∧
      rho0_4 * atdhfRho2 rho0_4 chi_4 * particleProjector rho0_4 = 0 ∧
      particleProjector rho0_4 * atdhfRho2 rho0_4 chi_4 * rho0_4 = 0 ∧
      Matrix.trace (qEven_4 * atdhfRho1 rho0_4 chi_4) = 0 := by
  obtain ⟨hχ_hh, hχ_pp⟩ := chi_4_offDiag
  obtain ⟨hTρ, hTχ, hTQ⟩ := entrywiseConj4_fixes_data
  have h2 := atdhfRho2_offDiag_vanish rho0_4_idem hχ_hh hχ_pp
  exact ⟨atdhfRho1_hole_hole rho0_4_idem,
    atdhfRho1_particle_particle rho0_4_idem,
    h2.1, h2.2,
    trace_hermitian_timeEven_mul_atdhfRho1_eq_zero (TimeReversalInvolution.entrywiseConj (Fin 4))
      qEven_4_herm rho0_4_herm chi_4_herm hTQ hTρ hTχ⟩

private def crankM0 : Matrix (Fin 2) (Fin 2) ℝ := !![1, 0; 0, 2]
private def crankV : Matrix (Fin 2) (Fin 2) ℝ := !![0, 1 / 2; 1 / 2, 0]
private def crankJx : Fin 2 → ℝ := ![1, 1]

/-- Concrete 3-step cranking-to-Neumann equivalence, soft-mode unboundedness,
and canonical 2×2 rotor Moore–Penrose vs Drazin inertia retention. -/
theorem cranking_neumann_and_rotor_acceptance :
    crankingIter crankM0 crankV crankJx 2 3 =
        (2 : ℝ) • crankM0 *ᵥ (finiteNeumannInverse (1 + crankV * crankM0) 1 4 *ᵥ crankJx) ∧
      crankingIter crankM0 crankV crankJx 2 3 = ![0, 3] ∧
      (∀ x : Fin 2 → ℝ, nonzeroCore 0 *ᵥ x ≠ positionSource) ∧
      (∃ ε : ℝ, 0 < ε ∧ 100 < responseValue positionSource
        (nonzeroCoreInverse ε *ᵥ positionSource)) ∧
      (rotorStiffness 3 * rotorStiffnessPlus 3 * rotorStiffness 3 = rotorStiffness 3) ∧
      (rotorGeneratorSymplecticDrazin 3).MD = 0 ∧
      (rotorGeneratorSymplecticDrazin 3).ω positionSource ((3 : ℝ) • momentumSource) = 3 := by
  have hcrank := crankingIter_eq_finiteNeumannInverse crankM0 crankV crankJx 2 3
  have hval : crankingIter crankM0 crankV crankJx 2 3 = ![0, 3] := by
    ext i
    fin_cases i
    · simp [crankingIter, crankM0, crankV, crankJx, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    · simp [crankingIter, crankM0, crankV, crankJx, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
      norm_num
  have hmp := (rotorStiffness_mp_certificate 3 (by norm_num)).1
  have hrot := rotorGeneratorSymplecticDrazin_retains_inertia 3 (by norm_num)
  exact ⟨hcrank, hval, no_response_at_zero, positive_responses_unbounded 100, hmp, hrot.1, hrot.2.2.2.2⟩

end ATDHFAndThoulessValatinAcceptance

-- ============================================================================
-- Section 5: M4 — Landauer Arrhenius Markov ODE & 3-Bit Fig. 5 Drop
-- ============================================================================

section LandauerArrheniusAcceptance

open InfoGeometry.Thermodynamics.LandauerArrheniusMarkov

/-- Concrete 2-state Arrhenius Markov ODE, detailed-balance nullspace, Einstein
drift-diffusion ratio, 3-bit Fig. 5 drop `(3/4) * log 3`, and switching fidelity. -/
theorem landauer_arrhenius_acceptance :
    (markovGenerator 1 3 1 0 1 1).det = 0 ∧
      (markovGenerator 1 3 1 0 1 1).trace =
        -2 * 1 * Real.exp (-(3 - midpointBarrier 1 0) / (1 * 1)) *
          Real.cosh (barrierAsymmetry 1 0 / (1 * 1)) ∧
      markovGenerator 1 3 1 0 1 1 *ᵥ boltzmannEq 1 0 1 1 = 0 ∧
      boltzmannEq 1 0 1 1 0 / boltzmannEq 1 0 1 1 1 = Real.exp (-1) ∧
      (∀ t : ℝ, ∀ i : Fin 2, HasDerivAt
        (fun s => relaxationTrajectory (boltzmannEq 1 0 1 1) ![1, 0]
          (relaxationTime 1 3 1 0 1 1) s i)
        ((markovGenerator 1 3 1 0 1 1 *ᵥ
          relaxationTrajectory (boltzmannEq 1 0 1 1) ![1, 0]
            (relaxationTime 1 3 1 0 1 1) t) i) t) ∧
      driftSwitchingTime 2 (biasForce 6 4) 4 / einsteinDiffusionTime 2 1 3 4 = 2 ∧
      discreteGibbsEntropy 1 uniformThreeBitDist - discreteGibbsEntropy 1 mergedFig5Dist =
        (3 / 4 : ℝ) * Real.log 3 ∧
      0 < discreteGibbsEntropy 1 uniformThreeBitDist - discreteGibbsEntropy 1 mergedFig5Dist := by
  have hdet := markovGenerator_det_eq_zero 1 3 1 0 1 1
  have htr := markovGenerator_trace 1 3 1 0 1 1 (by norm_num) (by norm_num)
  have hker := markovGenerator_mulVec_boltzmannEq 1 3 1 0 1 1
  have hrat : boltzmannEq 1 0 1 1 0 / boltzmannEq 1 0 1 1 1 = Real.exp (-1) := by
    rw [boltzmannEq_ratio]
    norm_num
  have hode : ∀ t : ℝ, ∀ i : Fin 2, HasDerivAt
      (fun s => relaxationTrajectory (boltzmannEq 1 0 1 1) ![1, 0]
        (relaxationTime 1 3 1 0 1 1) s i)
      ((markovGenerator 1 3 1 0 1 1 *ᵥ
        relaxationTrajectory (boltzmannEq 1 0 1 1) ![1, 0]
          (relaxationTime 1 3 1 0 1 1) t) i) t :=
    fun t i => relaxationTrajectory_hasDerivAt 1 3 1 0 1 1 (by norm_num) (by norm_num)
      ![1, 0] (by norm_num) t i
  have heinst : driftSwitchingTime 2 (biasForce 6 4) 4 / einsteinDiffusionTime 2 1 3 4 = 2 := by
    rw [einstein_drift_diffusion_switching_ratio 2 1 3 4 6
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)]
    norm_num
  have hdrop : discreteGibbsEntropy 1 uniformThreeBitDist - discreteGibbsEntropy 1 mergedFig5Dist =
      (3 / 4 : ℝ) * Real.log 3 := by
    rw [threeBit_fig5_entropy_drop]
    ring
  have hdrop_pos := threeBit_fig5_entropy_drop_pos (kB := 1) (by norm_num)
  exact ⟨hdet, htr, hker, hrat, hode, heinst, hdrop, hdrop_pos⟩

end LandauerArrheniusAcceptance

-- ============================================================================
-- Section 6: M5a — Kazakov–Zheng Yang–Mills Schur Bootstrap & Rank-1 Drazin
-- ============================================================================

section YangMillsBootstrapAcceptance

open InfoGeometry.Canonical.Drazin
open InfoGeometry.Canonical.YangMillsSchurBootstrapDrazin

private def ymW : Fin 2 → ℝ := ![1 / 2, 1 / 2]
private def ymQStrict : Matrix (Fin 2) (Fin 2) ℝ := !![1, 0; 0, 1]
private def ymQBad : Matrix (Fin 2) (Fin 2) ℝ := !![0, 0; 0, 1]
private def ymIrrepP : Matrix (Fin 2) (Fin 2) ℝ := !![1 / 2, -1 / 2; -1 / 2, 1 / 2]

private lemma ymQStrict_isSymm : ymQStrict.IsSymm := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [ymQStrict]

private lemma ymQBad_isSymm : ymQBad.IsSymm := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [ymQBad]

private lemma ymSchurStrict_quad_scalar (u0 u1 : ℝ) :
    u0 * ((1 - 1 / 2 * (1 / 2)) * u0 + (0 - 1 / 2 * (1 / 2)) * u1) +
        u1 * ((0 - 1 / 2 * (1 / 2)) * u0 + (1 - 1 / 2 * (1 / 2)) * u1) =
      (1 / 2 : ℝ) * u0 ^ 2 + (1 / 2 : ℝ) * u1 ^ 2 + (1 / 4 : ℝ) * (u0 - u1) ^ 2 := by
  ring

private lemma ymSchurStrict_quad (u : Fin 2 → ℝ) :
    u ⬝ᵥ ((ymQStrict - Matrix.vecMulVec ymW ymW) *ᵥ u) =
      (1 / 2 : ℝ) * (u 0) ^ 2 + (1 / 2 : ℝ) * (u 1) ^ 2 + (1 / 4 : ℝ) * (u 0 - u 1) ^ 2 := by
  simp only [ymQStrict, ymW, Matrix.mulVec, dotProduct, Matrix.sub_apply, Matrix.vecMulVec_apply,
    Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
  exact ymSchurStrict_quad_scalar (u 0) (u 1)

private lemma ymQStrict_boot_posSemidef : (ymBootMatrix ymW ymQStrict).PosSemidef := by
  rw [ymBootMatrix_posSemidef_iff_quadForm ymW ymQStrict_isSymm]
  intro u
  rw [ymSchurStrict_quad]
  have h1 : 0 ≤ (1 / 2 : ℝ) * (u 0) ^ 2 := mul_nonneg (by norm_num) (sq_nonneg _)
  have h2 : 0 ≤ (1 / 2 : ℝ) * (u 1) ^ 2 := mul_nonneg (by norm_num) (sq_nonneg _)
  have h3 : 0 ≤ (1 / 4 : ℝ) * (u 0 - u 1) ^ 2 := mul_nonneg (by norm_num) (sq_nonneg _)
  linarith

private lemma ymQBad_boot_not_posSemidef : ¬ (ymBootMatrix ymW ymQBad).PosSemidef := by
  rw [ymBootMatrix_posSemidef_iff_quadForm ymW ymQBad_isSymm]
  intro h
  have h0 := h ![1, 0]
  have hval : (![1, 0] : Fin 2 → ℝ) ⬝ᵥ
      ((ymQBad - Matrix.vecMulVec ymW ymW) *ᵥ ![1, 0]) = -(1 / 4 : ℝ) := by
    simp [ymQBad, ymW, dotProduct, Matrix.mulVec, Matrix.sub_apply, Fin.sum_univ_two]
    norm_num
  rw [hval] at h0
  linarith

private lemma ymIrrepP_props :
    ymIrrepP * ymIrrepP = ymIrrepP ∧
      ymIrrepPᵀ = ymIrrepP ∧
      ymIrrepP * ymQStrict = ymQStrict * ymIrrepP ∧
      ymIrrepP *ᵥ ymW = 0 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · ext i j
    fin_cases i <;> fin_cases j <;>
      simp [ymIrrepP, Matrix.mul_apply, Fin.sum_univ_two] <;> norm_num
  · ext i j
    fin_cases i <;> fin_cases j <;> simp [ymIrrepP]
  · ext i j
    fin_cases i <;> fin_cases j <;>
      simp [ymIrrepP, ymQStrict, Matrix.mul_apply, Fin.sum_univ_two]
  · ext i
    fin_cases i <;>
      simp [ymIrrepP, ymW, Matrix.mulVec, dotProduct, Fin.sum_univ_two] <;> norm_num

private lemma one_add_ymW_dot : 1 + ymW ⬝ᵥ ymW = (3 / 2 : ℝ) := by
  simp [ymW, dotProduct, Fin.sum_univ_two]
  norm_num

/-- Concrete Yang–Mills Schur SDP acceptance theorem:
interior PSD vs violated Schur complement, Rank-1 index-1 Drazin inverse `(4/9) • M`,
2-dimensional kernel, `L=2` plaquette bound, and nontrivial `B₂ × ℤ₂` irrep projection. -/
theorem yangMills_bootstrap_acceptance :
    (ymBootMatrix ymW ymQStrict).PosSemidef ∧
      ¬ (ymBootMatrix ymW ymQBad).PosSemidef ∧
      ymVacBoundary ymW * ymVacBoundary ymW = (3 / 2 : ℝ) • ymVacBoundary ymW ∧
      IsDrazinInverse (ymVacBoundary ymW) ((4 / 9 : ℝ) • ymVacBoundary ymW) 1 ∧
      Module.finrank ℝ (LinearMap.ker (ymVacBoundary ymW).mulVecLin) = 2 ∧
      (!![(1 : ℝ), 3 / 5; 3 / 5, 1]).PosSemidef ∧
      ¬ (!![(1 : ℝ), 2; 2, 1]).PosSemidef ∧
      (Matrix.fromBlocks (0 : Matrix (Fin 1) (Fin 1) ℝ) 0 0 ymIrrepP *
        ymBootMatrix ymW ymQStrict *
        Matrix.fromBlocks (0 : Matrix (Fin 1) (Fin 1) ℝ) 0 0 ymIrrepP).PosSemidef := by
  have hdraz := ymVacBoundary_isDrazinInverse ymW
  have hcoeff : (1 + ymW ⬝ᵥ ymW)⁻¹ ^ 2 = (4 / 9 : ℝ) := by
    rw [one_add_ymW_dot]
    norm_num
  have hmul := ymVacBoundary_mul_self ymW
  rw [one_add_ymW_dot] at hmul
  rw [hcoeff] at hdraz
  have hpl_ok : (!![(1 : ℝ), 3 / 5; 3 / 5, 1]).PosSemidef :=
    (plaquetteL2_posSemidef_iff (3 / 5)).mpr (by norm_num)
  have hpl_bad : ¬ (!![(1 : ℝ), 2; 2, 1]).PosSemidef := by
    rw [plaquetteL2_posSemidef_iff]
    norm_num
  obtain ⟨hPi, hPs, hPc, hPW⟩ := ymIrrepP_props
  have hirrep := ymBootMatrix_nontrivialIrrep_projection hPi hPs hPc hPW ymQStrict_boot_posSemidef
  exact ⟨ymQStrict_boot_posSemidef, ymQBad_boot_not_posSemidef, hmul, hdraz,
    ymVacBoundary_finrank_ker ymW, hpl_ok, hpl_bad, hirrep.2.2.2.1⟩

end YangMillsBootstrapAcceptance

-- ============================================================================
-- Section 7: M5b — 4-Stroke Predictor-Corrector Carnot–Dikin Cycle Closure
-- ============================================================================

section FourStrokeCycleAcceptance

open InfoGeometry.Erlangen.BirkhoffHilbertConeMetric
open InfoGeometry.Erlangen.ThompsonSymmetricConeMetric
open InfoGeometry.Convex.NemirovskiConicDualityDikin
open InfoGeometry.Synthesis.FourStrokePredictorCorrectorCarnot

private def cyclePerturbK : Matrix (Fin 2) (Fin 2) ℝ := !![1, 2; 2, 1]

private lemma cyclePerturbK_isSymm : cyclePerturbK.IsSymm := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [cyclePerturbK]

/-- Concrete 4-stroke cycle acceptance theorem exercising both single-step
`fourStrokeStep_cycle_closure` and 4-cycle `canonicalCycleState_iter_summary 4`. -/
theorem fourStroke_cycle_acceptance :
    let s1 := fourStrokeStep canonicalCycleState
    let s4 := fourStrokeStep^[4] canonicalCycleState
    fig5CarnotCycle.heatRejected =
        fig5CarnotCycle.T_cold *
          (InfoGeometry.Thermodynamics.LandauerArrheniusMarkov.discreteGibbsEntropy
              fig5CarnotCycle.kB
              InfoGeometry.Thermodynamics.LandauerArrheniusMarkov.uniformThreeBitDist -
            InfoGeometry.Thermodynamics.LandauerArrheniusMarkov.discreteGibbsEntropy
              fig5CarnotCycle.kB
              InfoGeometry.Thermodynamics.LandauerArrheniusMarkov.mergedFig5Dist) ∧
      s1.sympCarrier.ω (s1.sympCarrier.Nrad s1.uVec) s1.vVec =
        canonicalCycleState.sympCarrier.ω
          (canonicalCycleState.sympCarrier.Nrad canonicalCycleState.uVec)
          canonicalCycleState.vVec ∧
      thompsonMetric (symmPSDCone 2) s1.coneXSymm s1.coneYSymm ≤
        thompsonMetric (symmPSDCone 2) canonicalCycleState.coneXSymm
          canonicalCycleState.coneYSymm ∧
      s4.sympCarrier.ω (s4.sympCarrier.Nrad s4.uVec) s4.vVec = 1 ∧
      (centralPathSDP canonicalCycleState.sdpAnchor).c ⬝ᵥ centralPathPrimal s4.pathParam -
          Matrix.trace ((centralPathSDP canonicalCycleState.sdpAnchor).B *
            (centralPathDual canonicalCycleState.sdpAnchor).mat) = (1 / 8 : ℝ) ∧
      birkhoffHilbertMetric (symmPSDCone 2) s4.coneXSymm s4.coneYSymm ≤
        (1 / 81 : ℝ) *
          birkhoffHilbertMetric (symmPSDCone 2)
            canonicalCycleState.coneXSymm canonicalCycleState.coneYSymm ∧
      s4.cumWork = 4 * fig5CarnotCycle.netWork ∧
      0 < s4.cumWork := by
  intro s1 s4
  have h1 := fourStrokeStep_cycle_closure canonicalCycleState cyclePerturbK_isSymm
  have h4 := canonicalCycleState_iter_summary 4
  have hgap : (2 : ℝ) * (1 / 2 : ℝ) ^ (4 : ℕ) = (1 / 8 : ℝ) := by norm_num
  have hcontr : (1 / 3 : ℝ) ^ (4 : ℕ) = (1 / 81 : ℝ) := by norm_num
  have hw_pos : 0 < (4 : ℝ) * fig5CarnotCycle.netWork :=
    mul_pos (by norm_num) fig5CarnotCycle.carnot_netWork_pos
  refine ⟨fig5CarnotCycle_heatRejected_eq_threeBit_drop, h1.1.2, h1.2.2.1.1, h4.1, ?_, ?_, h4.2.2.2, ?_⟩
  · rw [h4.2.1]
    exact hgap
  · calc
      birkhoffHilbertMetric (symmPSDCone 2) s4.coneXSymm s4.coneYSymm
          ≤ (1 / 3 : ℝ) ^ (4 : ℕ) *
              birkhoffHilbertMetric (symmPSDCone 2)
                canonicalCycleState.coneXSymm canonicalCycleState.coneYSymm := h4.2.2.1
      _ = (1 / 81 : ℝ) *
            birkhoffHilbertMetric (symmPSDCone 2)
              canonicalCycleState.coneXSymm canonicalCycleState.coneYSymm := by
          rw [hcontr]
  · rw [h4.2.2.2]
    exact hw_pos

end FourStrokeCycleAcceptance

-- ============================================================================
-- Section 8: Explicit `#print axioms` Verification
-- ============================================================================

#print axioms concrete_spd2_thompson_vs_hilbert
#print axioms orthantLP_strong_duality_acceptance
#print axioms dikin_hessian_and_barrier_acceptance
#print axioms atdhf_2x2_acceptance
#print axioms atdhf_4x4_acceptance
#print axioms cranking_neumann_and_rotor_acceptance
#print axioms landauer_arrhenius_acceptance
#print axioms yangMills_bootstrap_acceptance
#print axioms fourStroke_cycle_acceptance

end UnifiedGeometricPhysicsAcceptanceTests

end noncomputable section
