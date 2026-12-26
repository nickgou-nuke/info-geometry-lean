/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/

import InfoGeometry.Thermodynamics.SouriauWeylEntropodynamics
import InfoGeometry.Physics.CoarseGrainedSouriauWeylBridge
import InfoGeometry.Synthesis.UnifiedPQSKUmbrella
import InfoGeometry.Canonical.QuillenBKMDeterminantMetric
import InfoGeometry.Canonical.BerezinianAnomalyCocycle
import InfoGeometry.Canonical.OneillMetricReduction
import InfoGeometry.Canonical.OneillPeirceCurvature
import InfoGeometry.Canonical.JaynesLegendreDuality
import InfoGeometry.Canonical.ArtinBraidSpectralSheets
import Lean.Util.CollectAxioms
import Lean.Elab.Command
import Mathlib.Basic.Real.Basic
import Mathlib.Basic.Complex.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Black-Box Acceptance Tests: Unified `(P, Q, S, K_ρ)` Umbrella & Souriau–Weyl Entropodynamics

Independent black-box acceptance and regression suite covering:
1. Programmatic `Lean.collectAxioms` and safety audit across:
   - `InfoGeometry.Thermodynamics.SouriauWeylEntropodynamics`
   - `InfoGeometry.Physics.CoarseGrainedSouriauWeylBridge`
   - `InfoGeometry.Synthesis.UnifiedPQSKUmbrella`
2. Trap T16 non-commutativity witnesses over `ℝ` and `ℂ`.
3. R1 concrete acceptance checks invoking `unified_PQSK_master_theorem` on all five
   concrete `StratifiedPQSKUmbrella` instances, non-trivial rank jumps across strata,
   and non-zero O'Neill / Grassmann curvature witnesses.
4. R2 concrete acceptance checks covering Weyl center gauge invariance, Gibbs–Duhem
   contact condition, real and complex three-way entropodynamic orthogonality and
   constructive decomposition, Weyl–Berezinian conformal anomaly (unbalanced, balanced
   cancellation, chiral shift), coarse-grained orbit fibration bridges, diagonal
   pinching compatibility, and the non-uniform `2 × 2` witness.
5. Explicit `#print axioms` verification on exported R1/R2 main theorems.
-/

set_option autoImplicit false

noncomputable section

namespace UnifiedPQSKAndSouriauWeylTests

open Matrix
open scoped BigOperators Matrix

-- ============================================================================
-- Section 1: Programmatic Module-Wide `Lean.collectAxioms` & Safety Audit
-- ============================================================================

section ModuleAxiomAudit

open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let targets : Array Name := #[
    `InfoGeometry.Thermodynamics.SouriauWeylEntropodynamics,
    `InfoGeometry.Physics.CoarseGrainedSouriauWeylBridge,
    `InfoGeometry.Synthesis.UnifiedPQSKUmbrella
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
      throwError "Unsafe or partial declaration in audited module: {name}"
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
    logInfo m!"PQSK_SOURIAU_AUDIT_MODULE_COUNT: {target}: {moduleCount}"
    if moduleCount == 0 then
      throwError "Zero declarations audited in {target}"
  if count == 0 then
    throwError "Zero declarations audited"
  logInfo m!"PQSK_SOURIAU_AUDIT_TOTAL_COUNT: {count}"
  logInfo m!"PQSK_SOURIAU_AUDIT_AXIOMS: {allAxioms.qsort Name.lt}"

end ModuleAxiomAudit

-- ============================================================================
-- Section 2: Trap T16 Non-Commutativity Witnesses (`ℝ` and `ℂ`)
-- ============================================================================

section TrapT16Witnesses

theorem t16_souriau_weyl_real_2x2 :
    ∃ A B : Matrix (Fin 2) (Fin 2) ℝ, A * B ≠ B * A :=
  InfoGeometry.Thermodynamics.SouriauWeylEntropodynamics.souriauWeyl_matrix2_noncomm_witness

theorem t16_coarse_grained_bridge_real_2x2 :
    ∃ A B : Matrix (Fin 2) (Fin 2) ℝ, A * B ≠ B * A :=
  InfoGeometry.Physics.CoarseGrainedSouriauWeylBridge.souriauWeylBridge_noncomm_witness

theorem t16_oneill_complex_2x2 :
    ∃ A B : Matrix (Fin 2) (Fin 2) ℂ, A * B ≠ B * A :=
  InfoGeometry.Canonical.ONeillPeirceSubmersion.matrix2_complex_noncomm_witness

end TrapT16Witnesses

-- ============================================================================
-- Section 3: R1 Concrete Acceptance Checks (`UnifiedPQSKUmbrella`)
-- ============================================================================

section R1Acceptance

open InfoGeometry.Synthesis.UnifiedPQSKUmbrella
open InfoGeometry.Canonical.EquivariantSpectralJetBundleChernWeil
open InfoGeometry.Canonical.ONeillPeirceSubmersion
open InfoGeometry.Physics.SpectralJetRankWallExample

private theorem negId_invol {V : Type*} [AddCommGroup V] [Module ℝ V] :
    (-LinearMap.id : V →ₗ[ℝ] V).comp (-LinearMap.id) = LinearMap.id := by
  ext v
  simp

/-- Invoke `unified_PQSK_master_theorem` on all five concrete `StratifiedPQSKUmbrella`
instances (`pauliONeillPQSKUmbrella`, `coarseGrainedONeillPQSKUmbrella`,
`modularSolderingPQSKUmbrella`, `chiralHodgeDrazinPQSKUmbrella`,
`cantorTreePQSKUmbrella 2 (by omega)`). -/
theorem r1_all_five_umbrella_master_acceptance :
    (pauliONeillPQSKUmbrella.P ≠ 0 ∧ pauliONeillPQSKUmbrella.Q ≠ 0 ∧
      pauliONeillPQSKUmbrella.family.W pauliONeillPQSKUmbrella.basePoint ∈
        LinearMap.range pauliONeillPQSKUmbrella.S ∧
      (∀ X : Matrix (Fin 2) (Fin 2) ℂ,
        pauliONeillPQSKUmbrella.K_rho X X =
          pauliONeillPQSKUmbrella.K_rho (pauliONeillPQSKUmbrella.coarseProj X)
            (pauliONeillPQSKUmbrella.coarseProj X) +
          pauliONeillPQSKUmbrella.K_rho (pauliONeillPQSKUmbrella.toUnifiedPQSKUmbrella.vertical X)
            (pauliONeillPQSKUmbrella.toUnifiedPQSKUmbrella.vertical X)) ∧
      (∀ r (x : pauliONeillPQSKUmbrella.family.stratum r),
        Module.finrank ℝ (LinearMap.range (synthesis (K := ℝ)
          (pauliONeillPQSKUmbrella.family.W x.val) (pauliONeillPQSKUmbrella.family.N x.val))) = r)) ∧
    (coarseGrainedONeillPQSKUmbrella.P ≠ 0 ∧ coarseGrainedONeillPQSKUmbrella.Q ≠ 0 ∧
      coarseGrainedONeillPQSKUmbrella.family.W coarseGrainedONeillPQSKUmbrella.basePoint ∈
        LinearMap.range coarseGrainedONeillPQSKUmbrella.S ∧
      LinearMap.ker coarseGrainedONeillPQSKUmbrella.S ≤
        LinearMap.ker (coarseGrainedONeillPQSKUmbrella.coarseProj.comp
          coarseGrainedONeillPQSKUmbrella.S) ∧
      (∀ r s, r ≠ s → Disjoint (coarseGrainedONeillPQSKUmbrella.family.stratum r)
        (coarseGrainedONeillPQSKUmbrella.family.stratum s))) ∧
    (modularSolderingPQSKUmbrella.P ≠ 0 ∧ modularSolderingPQSKUmbrella.Q ≠ 0 ∧
      modularSolderingPQSKUmbrella.family.W modularSolderingPQSKUmbrella.basePoint ∈
        LinearMap.range modularSolderingPQSKUmbrella.S ∧
      ¬ (∀ v : Fin 2 → ℝ, 0 ≤ modularSolderingPQSKUmbrella.K_rho
        (modularSolderingPQSKUmbrella.S v)
        (modularSolderingPQSKUmbrella.S ((-LinearMap.id : (Fin 2 → ℝ) →ₗ[ℝ] (Fin 2 → ℝ)) v))) ∧
      (∀ q : (Fin 2 → ℝ) ⧸ LinearMap.ker modularSolderingPQSKUmbrella.S, q ≠ 0 →
        0 < InfoGeometry.Canonical.SynthesisQuotientGeometry.quotientMetric
          modularSolderingPQSKUmbrella.K_rho modularSolderingPQSKUmbrella.S q q)) ∧
    (chiralHodgeDrazinPQSKUmbrella.P ≠ 0 ∧ chiralHodgeDrazinPQSKUmbrella.Q ≠ 0 ∧
      chiralHodgeDrazinPQSKUmbrella.family.W chiralHodgeDrazinPQSKUmbrella.basePoint ∈
        LinearMap.range chiralHodgeDrazinPQSKUmbrella.S ∧
      chiralHodgeDrazinPQSKUmbrella.family.degeneracy chiralHodgeDrazinPQSKUmbrella.family.k =
        Set.univ ∧
      (∀ X Y : Matrix (Fin 5) (Fin 5) ℝ,
        InfoGeometry.Canonical.ProjectorChernWeilBianchi.curvature chiralHodgeDrazinPQSKUmbrella.P
          (X * chiralHodgeDrazinPQSKUmbrella.P - chiralHodgeDrazinPQSKUmbrella.P * X)
          (Y * chiralHodgeDrazinPQSKUmbrella.P - chiralHodgeDrazinPQSKUmbrella.P * Y) =
          chiralHodgeDrazinPQSKUmbrella.P * Y * chiralHodgeDrazinPQSKUmbrella.Q * X *
            chiralHodgeDrazinPQSKUmbrella.P -
          chiralHodgeDrazinPQSKUmbrella.P * X * chiralHodgeDrazinPQSKUmbrella.Q * Y *
            chiralHodgeDrazinPQSKUmbrella.P)) ∧
    ((cantorTreePQSKUmbrella 2 (by omega)).P ≠ 0 ∧
      (cantorTreePQSKUmbrella 2 (by omega)).Q ≠ 0 ∧
      (cantorTreePQSKUmbrella 2 (by omega)).family.W
          (cantorTreePQSKUmbrella 2 (by omega)).basePoint ∈
        LinearMap.range (cantorTreePQSKUmbrella 2 (by omega)).S ∧
      (⋃ r : ℕ, (cantorTreePQSKUmbrella 2 (by omega)).family.stratum r = Set.univ) ∧
      (∀ r (x : (cantorTreePQSKUmbrella 2 (by omega)).family.stratum r),
        ExactOrder ((cantorTreePQSKUmbrella 2 (by omega)).family.W x.val)
          ((cantorTreePQSKUmbrella 2 (by omega)).family.N x.val) r)) := by
  have m1 := unified_PQSK_master_theorem pauliONeillPQSKUmbrella LinearMap.id rfl
  have m2 := unified_PQSK_master_theorem coarseGrainedONeillPQSKUmbrella LinearMap.id rfl
  have m3 := unified_PQSK_master_theorem modularSolderingPQSKUmbrella
    (-LinearMap.id) negId_invol
  have m4 := unified_PQSK_master_theorem chiralHodgeDrazinPQSKUmbrella LinearMap.id rfl
  have m5 := unified_PQSK_master_theorem (cantorTreePQSKUmbrella 2 (by omega)) LinearMap.id rfl
  have hnotWeil : ¬ (∀ v : Fin 2 → ℝ, 0 ≤ modularSolderingPQSKUmbrella.K_rho
      (modularSolderingPQSKUmbrella.S v)
      (modularSolderingPQSKUmbrella.S ((-LinearMap.id : (Fin 2 → ℝ) →ₗ[ℝ] (Fin 2 → ℝ)) v))) := by
    intro hpos
    obtain ⟨v0, hv0⟩ := modularSolderingPQSKUmbrella.family_coupling
    have htriv := (m3.1.2.2.2).mp hpos v0
    simp only [LinearMap.neg_apply, LinearMap.id_apply, map_neg] at htriv
    have h2 : (2 : ℝ) • modularSolderingPQSKUmbrella.S v0 = 0 := by
      calc
        (2 : ℝ) • modularSolderingPQSKUmbrella.S v0
            = modularSolderingPQSKUmbrella.S v0 + modularSolderingPQSKUmbrella.S v0 := two_smul ℝ _
        _ = (-modularSolderingPQSKUmbrella.S v0) + modularSolderingPQSKUmbrella.S v0 := by
              rw [htriv]
        _ = 0 := neg_add_cancel _
    have h0 : modularSolderingPQSKUmbrella.S v0 = 0 :=
      (smul_eq_zero.mp h2).resolve_left (by norm_num)
    rw [hv0] at h0
    exact modularSolderingPQSKUmbrella.non_trivial_radical.1 h0
  exact
    ⟨⟨pauliONeillPQSKUmbrella.non_trivial_split.1,
      pauliONeillPQSKUmbrella.non_trivial_split.2,
      pauliONeillPQSKUmbrella.family_coupling,
      m1.2.1.2.2.1, m1.2.2.2.2.2.2.2.2⟩,
    ⟨coarseGrainedONeillPQSKUmbrella.non_trivial_split.1,
      coarseGrainedONeillPQSKUmbrella.non_trivial_split.2,
      coarseGrainedONeillPQSKUmbrella.family_coupling,
      m2.2.1.2.2.2.2, m2.2.2.2.2.2.1⟩,
    ⟨modularSolderingPQSKUmbrella.non_trivial_split.1,
      modularSolderingPQSKUmbrella.non_trivial_split.2,
      modularSolderingPQSKUmbrella.family_coupling,
      hnotWeil, m3.1.2.2.1⟩,
    ⟨chiralHodgeDrazinPQSKUmbrella.non_trivial_split.1,
      chiralHodgeDrazinPQSKUmbrella.non_trivial_split.2,
      chiralHodgeDrazinPQSKUmbrella.family_coupling,
      m4.2.2.2.2.1, m4.2.2.1.2.2.1⟩,
    ⟨(cantorTreePQSKUmbrella 2 (by omega)).non_trivial_split.1,
      (cantorTreePQSKUmbrella 2 (by omega)).non_trivial_split.2,
      (cantorTreePQSKUmbrella 2 (by omega)).family_coupling,
      m5.2.2.2.2.2.2.1, m5.2.2.2.2.2.2.2.1⟩⟩

/-- Concrete rank-wall jumps across strata and non-zero O'Neill / Grassmann curvature
for all stratified witnesses. -/
theorem r1_rank_jumps_and_curvature_acceptance :
    (Module.finrank ℝ (LinearMap.range (synthesis (K := ℝ)
      (pauliONeillPQSKUmbrella.family.W 0) (pauliONeillPQSKUmbrella.family.N 0))) = 1 ∧
     Module.finrank ℝ (LinearMap.range (synthesis (K := ℝ)
      (pauliONeillPQSKUmbrella.family.W 1) (pauliONeillPQSKUmbrella.family.N 1))) = 2) ∧
    (coarseGrainedONeillJetFamily.length 0 = 2 ∧
     coarseGrainedONeillJetFamily.length 1 = 3) ∧
    (Module.finrank ℝ (LinearMap.range (synthesis (K := ℝ)
      (wallFamily.W 0) (wallFamily.N 0))) = 1 ∧
     Module.finrank ℝ (LinearMap.range (synthesis (K := ℝ)
      (wallFamily.W 1) (wallFamily.N 1))) = 3) ∧
    (Module.finrank ℝ (LinearMap.range (synthesis (K := ℝ)
      ((cantorTreePQSKUmbrella 2 (by omega)).family.W 0)
      ((cantorTreePQSKUmbrella 2 (by omega)).family.N 0))) = 1 ∧
     Module.finrank ℝ (LinearMap.range (synthesis (K := ℝ)
      ((cantorTreePQSKUmbrella 2 (by omega)).family.W 1)
      ((cantorTreePQSKUmbrella 2 (by omega)).family.N 1))) = 3) ∧
    (let X : Matrix (Fin 2) (Fin 2) ℂ := !![0, 1; 1, 0]
     let Y : Matrix (Fin 2) (Fin 2) ℂ := !![0, -Complex.I; Complex.I, 0]
     let A := pauliONeillSplit.oneillATensor X Y
     let F := pauliONeillSplit.grassmannCurvature X Y
     A ≠ 0 ∧ F ≠ 0 ∧ Matrix.trace (Aᴴ * A) = 4 ∧ Matrix.trace (Fᴴ * F) = 4) := by
  have hp0 := pauliONeill_wall_rank 0
  have hp1 := pauliONeill_wall_rank 1
  simp only [↓reduceIte] at hp0
  simp only [one_ne_zero, ↓reduceIte] at hp1
  have hcg0 := coarseGrainedONeill_wall_length 0
  have hcg1 := coarseGrainedONeill_wall_length 1
  simp only [↓reduceIte] at hcg0
  simp only [one_ne_zero, ↓reduceIte] at hcg1
  have hch0 := wall_rank 0
  have hch1 := wall_rank 1
  simp only [↓reduceIte] at hch0
  simp only [one_ne_zero, ↓reduceIte] at hch1
  have hct0 := cantorTree_wall_rank 2 (by omega) 0
  have hct1 := cantorTree_wall_rank 2 (by omega) 1
  simp only [↓reduceIte] at hct0
  simp only [one_ne_zero, ↓reduceIte] at hct1
  have hcurv := oneill_pauli_witness_norms
  dsimp only at hcurv
  exact ⟨⟨hp0, hp1⟩, ⟨hcg0, hcg1⟩, ⟨hch0, hch1⟩, ⟨hct0, hct1⟩, hcurv⟩

end R1Acceptance

-- ============================================================================
-- Section 4: R2 Concrete Acceptance Checks (Souriau–Weyl & Coarse-Grained Bridge)
-- ============================================================================

section R2Acceptance

open KuboMoriBogoliubov
open InfoGeometry.Canonical.FiniteTomitaKuboMori
open InfoGeometry.Canonical.HermitianBKMSynthesis
open InfoGeometry.Thermodynamics.SouriauWeylEntropodynamics
open InfoGeometry.Physics.CoarseGrainedSouriauWeylBridge

/-- Concrete Weyl center gauge invariance and Gibbs–Duhem contact condition
on a non-uniform `2 × 2` faithful density state and non-diagonal Hamiltonian. -/
theorem r2_weyl_center_gauge_and_contact_acceptance :
    let rho := InfoGeometry.Physics.CoarseGrainedSouriauWeylBridge.nonUniformDensity2
    let H : Matrix (Fin 2) (Fin 2) ℝ := !![1, 2; 3, 5]
    weylCenter rho.densityMatrix (H + (7 : ℝ) • 1) = weylCenter rho.densityMatrix H ∧
    Matrix.trace (rho.densityMatrix * weylCenter rho.densityMatrix H) = 0 ∧
    kuboPair rho.eigenvalues 1 (weylCenter rho.densityMatrix H) = 0 ∧
    weylCenter rho.densityMatrix H = !![-3, 2; 3, 1] := by
  intro rho H
  have htr : Matrix.trace rho.densityMatrix = 1 := trace_densityMatrix_eq_one rho
  have hinv := weylCenter_gauge_invariant rho.densityMatrix H htr 7
  have hgd := trace_mul_weylCenter_eq_zero rho.densityMatrix H htr
  have hkubo := kuboPair_one_weylCenter_eq_zero rho H
  have hexpl : weylCenter rho.densityMatrix H = !![-3, 2; 3, 1] := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [weylCenter, Matrix.trace, Fin.sum_univ_two, FaithfulDensityState.densityMatrix,
        Matrix.diagonal_mul, rho, InfoGeometry.Physics.CoarseGrainedSouriauWeylBridge.nonUniformDensity2,
        H] <;> norm_num
  exact ⟨hinv, hgd, hkubo, hexpl⟩

/-- Concrete real and complex three-way entropodynamic orthogonality plus
constructive three-way decomposition on `nonUniformDensity2`. -/
theorem r2_three_way_foliation_real_and_complex_acceptance :
    let rho := InfoGeometry.Physics.CoarseGrainedSouriauWeylBridge.nonUniformDensity2
    let A : Matrix (Fin 2) (Fin 2) ℝ := !![0, 1; -1, 0]
    let L_iso : Matrix (Fin 2) (Fin 2) ℝ := !![3, 0; 0, -1]
    let AC : Matrix (Fin 2) (Fin 2) ℂ := !![0, Complex.I; 1, 0]
    let L_isoC : Matrix (Fin 2) (Fin 2) ℂ := !![3, 0; 0, -1]
    (densityMetricEntropo rho (A * rho.densityMatrix - rho.densityMatrix * A)
        (kuboResponseOp rho L_iso) = 0 ∧
      densityMetricEntropo rho (A * rho.densityMatrix - rho.densityMatrix * A)
        (kuboResponseOp rho ((2 : ℝ) • 1)) = 0 ∧
      densityMetricEntropo rho (kuboResponseOp rho L_iso)
        (kuboResponseOp rho ((2 : ℝ) • 1)) = 0) ∧
    (∃ A' L_cent : Matrix (Fin 2) (Fin 2) ℝ,
      let L_iso' := weylCenter rho.densityMatrix L_cent
      let δρ : Matrix (Fin 2) (Fin 2) ℝ := !![1, 1; 0, 2]
      Commute rho.densityMatrix L_iso' ∧
      Matrix.trace (rho.densityMatrix * L_iso') = 0 ∧
      δρ = (A' * rho.densityMatrix - rho.densityMatrix * A') +
        kuboResponseOp rho L_iso' +
        kuboResponseOp rho ((Matrix.trace δρ) • (1 : Matrix (Fin 2) (Fin 2) ℝ))) ∧
    (densityMetricC rho ((-Complex.I) • (AC * densityMatC rho - densityMatC rho * AC))
        (kuboResponseC rho L_isoC) = 0 ∧
      densityMetricC rho ((-Complex.I) • (AC * densityMatC rho - densityMatC rho * AC))
        (kuboResponseC rho (((2 : ℂ) + Complex.I) • 1)) = 0 ∧
      densityMetricC rho (kuboResponseC rho L_isoC)
        (kuboResponseC rho (((2 : ℂ) + Complex.I) • 1)) = 0 ∧
      hermitianBKM rho ((-Complex.I) • (AC * densityMatC rho - densityMatC rho * AC))
        L_isoC = 0) := by
  intro rho A L_iso AC L_isoC
  have hcommR : Commute rho.densityMatrix L_iso := by
    rw [commute_iff_eq]
    ext i j
    (fin_cases i <;> fin_cases j <;>
      simp [FaithfulDensityState.densityMatrix, rho,
        InfoGeometry.Physics.CoarseGrainedSouriauWeylBridge.nonUniformDensity2, L_iso]);
      norm_num
  have hisoR : Matrix.trace (rho.densityMatrix * L_iso) = 0 := by
    norm_num [Matrix.trace, Fin.sum_univ_two, FaithfulDensityState.densityMatrix, rho,
      InfoGeometry.Physics.CoarseGrainedSouriauWeylBridge.nonUniformDensity2, L_iso]
  have hreal := entropodynamic_three_way_orthogonality rho A L_iso 2 hcommR hisoR
  dsimp only at hreal
  obtain ⟨A', L_cent, hcomm', hiso', hdec', _⟩ :=
    entropodynamic_three_way_decomposition rho !![1, 1; 0, 2]
  have hcommC : Commute (densityMatC rho) L_isoC := by
    rw [commute_iff_eq]
    ext i j
    (fin_cases i <;> fin_cases j <;>
      simp [densityMatC, rho,
        InfoGeometry.Physics.CoarseGrainedSouriauWeylBridge.nonUniformDensity2, L_isoC]);
      norm_num
  have hisoC : Matrix.trace (densityMatC rho * L_isoC) = 0 := by
    simp [Matrix.trace, Fin.sum_univ_two, densityMatC, rho,
      InfoGeometry.Physics.CoarseGrainedSouriauWeylBridge.nonUniformDensity2, L_isoC]
    norm_num
  have hcx := entropodynamic_three_way_orthogonality_complex rho AC L_isoC (2 + Complex.I)
    hcommC hisoC
  dsimp only at hcx
  exact ⟨⟨hreal.1, hreal.2.1, hreal.2.2.1⟩,
    ⟨A', L_cent, hcomm', hiso', hdec'⟩,
    ⟨hcx.1, hcx.2.1, hcx.2.2.1, hcx.2.2.2.1⟩⟩

/-- Concrete Weyl–Berezinian conformal anomaly acceptance:
unbalanced `Fin 2 ⊕ Fin 1` anomaly witness, balanced `Fin 2 ⊕ Fin 2` SUSY
cancellation, and chiral axial Weyl-shift scaling by `exp(-β * c * Str(Γ))`. -/
theorem r2_weyl_berezinian_conformal_anomaly_acceptance :
    (∃ (H_P : Matrix (Fin 2) (Fin 2) ℝ) (H_M : Matrix (Fin 1) (Fin 1) ℝ),
      gradedBerezinianExp ((-1 : ℝ) • (H_P + (1 : ℝ) • 1))
          ((-1 : ℝ) • (H_M + (1 : ℝ) • 1)) =
        Real.exp (-1) * gradedBerezinianExp ((-1 : ℝ) • H_P) ((-1 : ℝ) • H_M) ∧
      gradedBerezinianExp ((-1 : ℝ) • (H_P + (1 : ℝ) • 1))
          ((-1 : ℝ) • (H_M + (1 : ℝ) • 1)) ≠
        gradedBerezinianExp ((-1 : ℝ) • H_P) ((-1 : ℝ) • H_M)) ∧
    (let H_P : Matrix (Fin 2) (Fin 2) ℝ := !![1, 2; 0, 3]
     let H_M : Matrix (Fin 2) (Fin 2) ℝ := !![2, -1; 1, 4]
     gradedBerezinianExp ((-2 : ℝ) • (H_P + (5 : ℝ) • 1))
         ((-2 : ℝ) • (H_M + (5 : ℝ) • 1)) =
       gradedBerezinianExp ((-2 : ℝ) • H_P) ((-2 : ℝ) • H_M)) ∧
    (let H_P : Matrix (Fin 2) (Fin 2) ℝ := !![1, 1; 0, 2]
     let H_M : Matrix (Fin 1) (Fin 1) ℝ := !![3]
     gradedBerezinianExp ((-2 : ℝ) • (H_P + (1 : ℝ) • 1))
         ((-2 : ℝ) • (H_M - (1 : ℝ) • 1)) =
       Real.exp (-6) * gradedBerezinianExp ((-2 : ℝ) • H_P) ((-2 : ℝ) • H_M)) := by
  obtain ⟨H_P, H_M, hanom, _, hne⟩ := weyl_berezinian_unbalanced_witness
  have hbal := weyl_berezinian_anomaly_vanishes_of_balanced
    (!![1, 2; 0, 3] : Matrix (Fin 2) (Fin 2) ℝ) !![2, -1; 1, 4] 2 5
  have hchi := chiral_weyl_shift_berezinian_anomaly
    (!![1, 1; 0, 2] : Matrix (Fin 2) (Fin 2) ℝ) !![3] 2 1
  have hstr : gradedSuperTrace (gradedGamma (Fin 2) (Fin 1)) = 3 := by
    rw [gradedSuperTrace_gamma_eq_card_add]
    norm_num
  rw [hstr] at hchi
  have hnum : (-2 : ℝ) * 1 * 3 = -6 := by norm_num
  rw [hnum] at hchi
  exact ⟨⟨H_P, H_M, hanom, hne⟩, hbal, hchi⟩

/-- Concrete acceptance for `CoarseGrainedSouriauWeylBridge`:
real and complex orbit fibration foliations, traceless collapse `L_dil = 0`,
diagonal pinching commutation with `weylCenter`, iso-entropic monotonicity,
and the full `2 × 2` witness `coarseGrained_souriau_weyl_2x2_witness`. -/
theorem r2_coarse_grained_bridge_acceptance :
    let rho := InfoGeometry.Physics.CoarseGrainedSouriauWeylBridge.nonUniformDensity2
    let δρ_traceless : Matrix (Fin 2) (Fin 2) ℝ := !![1, 1; 0, -1]
    let δρC_traceless : Matrix (Fin 2) (Fin 2) ℂ := !![1, Complex.I; 2, -1]
    (let L_tot := InfoGeometry.Canonical.CoarseGrainedOrbitFibration.inverseResponse rho
        (InfoGeometry.Canonical.CoarseGrainedOrbitFibration.centralizerPart
          rho.eigenvalues δρ_traceless)
     let c := Matrix.trace (rho.densityMatrix * L_tot)
     c = 0 ∧ (c • (1 : Matrix (Fin 2) (Fin 2) ℝ)) = 0) ∧
    (let ρC := InfoGeometry.Physics.CoarseGrainedOrbitFibration.densityMatC rho
     let L_totC := InfoGeometry.Physics.CoarseGrainedOrbitFibration.bkmGradientC rho δρC_traceless
     let cC := Matrix.trace (ρC * L_totC)
     cC = 0 ∧ (cC • (1 : Matrix (Fin 2) (Fin 2) ℂ)) = 0) ∧
    InfoGeometry.Physics.CoarseGrainedOrbitFibration.diagonalPinchLinear (Fin 2)
        (weylCenter rho.densityMatrix !![1, 2; 3, 5]) =
      weylCenter rho.densityMatrix
        (InfoGeometry.Physics.CoarseGrainedOrbitFibration.diagonalPinchLinear (Fin 2) !![1, 2; 3, 5]) ∧
    (let F : Fin 2 → Matrix (Fin 2) (Fin 2) ℝ := ![ !![1, 2; 3, 4], !![0, 1; 1, 2] ]
     let P := InfoGeometry.Physics.CoarseGrainedOrbitFibration.CoarseGrainingMap.diagonalPinch
       rho.eigenvalues rho.p_pos
     let F_iso : Fin 2 → Matrix (Fin 2) (Fin 2) ℝ := fun i => weylCenter rho.densityMatrix (F i)
     let F_coarse : Fin 2 → Matrix (Fin 2) (Fin 2) ℝ := fun i => P.proj (F_iso i)
     InfoGeometry.Physics.ModularSynthesisSoldering.bkmPullbackMetric rho.eigenvalues F_coarse
         ![1, -1] ![1, -1] ≤
       InfoGeometry.Physics.ModularSynthesisSoldering.bkmPullbackMetric rho.eigenvalues F_iso
         ![1, -1] ![1, -1]) ∧
    (let δρ : Matrix (Fin 2) (Fin 2) ℝ := !![1, 1; 0, 2]
     let A := InfoGeometry.Canonical.CoarseGrainedOrbitFibration.orbitGenerator rho.eigenvalues δρ
     let L_tot := InfoGeometry.Canonical.CoarseGrainedOrbitFibration.inverseResponse rho
       (InfoGeometry.Canonical.CoarseGrainedOrbitFibration.centralizerPart rho.eigenvalues δρ)
     let L_iso := weylCenter rho.densityMatrix L_tot
     let c := Matrix.trace (rho.densityMatrix * L_tot)
     let L_dil : Matrix (Fin 2) (Fin 2) ℝ := c • (1 : Matrix (Fin 2) (Fin 2) ℝ)
     let V_orb := A * rho.densityMatrix - rho.densityMatrix * A
     let V_iso := InfoGeometry.Canonical.CoarseGrainedOrbitFibration.kuboResponse rho L_iso
     let V_dil := InfoGeometry.Canonical.CoarseGrainedOrbitFibration.kuboResponse rho L_dil
     V_orb ≠ 0 ∧ V_iso ≠ 0 ∧ V_dil ≠ 0 ∧ δρ = V_orb + V_iso + V_dil) := by
  intro rho δρ_traceless δρC_traceless
  have hfolR := coarseGrained_entropodynamic_foliation rho δρ_traceless
  dsimp only at hfolR
  have htrR : Matrix.trace δρ_traceless = 0 := by
    norm_num [Matrix.trace, Fin.sum_univ_two, δρ_traceless]
  have hcR : Matrix.trace (rho.densityMatrix *
      InfoGeometry.Canonical.CoarseGrainedOrbitFibration.inverseResponse rho
        (InfoGeometry.Canonical.CoarseGrainedOrbitFibration.centralizerPart
          rho.eigenvalues δρ_traceless)) = 0 :=
    hfolR.2.2.2.2.2.2.2.2.2.1.trans htrR
  have hfolC := complex_orbit_fibration_entropodynamic_foliation rho δρC_traceless
  dsimp only at hfolC
  have htrC : Matrix.trace δρC_traceless = 0 := by
    simp [Matrix.trace, Fin.sum_univ_two, δρC_traceless]
  have hcC : Matrix.trace (InfoGeometry.Physics.CoarseGrainedOrbitFibration.densityMatC rho *
      InfoGeometry.Physics.CoarseGrainedOrbitFibration.bkmGradientC rho δρC_traceless) = 0 :=
    hfolC.2.2.2.2.1.trans htrC
  have hpinch := diagonalPinch_commutes_weylCenter rho !![1, 2; 3, 5]
  have hmono := coarseGraining_preserves_isoentropic_monotone rho
    ![ !![1, 2; 3, 4], !![0, 1; 1, 2] ] ![1, -1]
  dsimp only at hmono
  have hwit := coarseGrained_souriau_weyl_2x2_witness
  dsimp only at hwit
  exact ⟨⟨hcR, hfolR.2.2.2.2.2.2.2.2.2.2 htrR⟩,
    ⟨hcC, hfolC.2.2.2.2.2.1 htrC⟩,
    hpinch,
    hmono.2.2.2.1,
    ⟨hwit.1, hwit.2.1, hwit.2.2.1, hwit.2.2.2.2.2.2.1⟩⟩

end R2Acceptance

-- ============================================================================
-- Section 4B: Black-Box Acceptance Checks for R1.2, R2 (O'Neill–Peirce), & R3
-- ============================================================================

section R12R2R3Acceptance

open InfoGeometry.Canonical.BerezinianAnomalyCocycle
open InfoGeometry.Canonical.OneillMetricReduction
open InfoGeometry.Canonical.OneillPeirceCurvature
open InfoGeometry.Thermodynamics.SouriauWeylEntropodynamics
open InfoGeometry.Physics.CoarseGrainedSouriauWeylBridge
open InfoGeometry.Physics (witnessK5)

/-- Black-box R1.2 acceptance: Majorana/Pin `r = 3` (`witnessK5 ℝ`) anomaly cocycle
`-exp(-β c) * (det U₊ / det U₋) ≠ 1` contrasted with anomaly-free `r = 2` witness. -/
theorem r12_majorana_pin_and_r2_contrast_acceptance (β c : ℝ) :
    ((witnessK5 ℝ).k = 3 ∧
      Matrix.trace ((witnessK5 ℝ).Γ * (witnessK5 ℝ).Q) = 1 ∧
      berezinianAnomalyCocycle (witnessK5 ℝ).k (-1) = -1 ∧
      weylPinBerezinianCocycle (witnessK5 ℝ).k (-1)
          (-β * c * Matrix.trace ((witnessK5 ℝ).Γ * (witnessK5 ℝ).Q)) =
        -Real.exp (-β * c) ∧
      ((((-1 : ℝ) * Real.exp (-β * c)) • majoranaBraidPlus3).det /
          (((-1 : ℝ) * Real.exp (-β * c)) • majoranaBraidMinus3).det) =
        -Real.exp (-β * c) * (majoranaBraidPlus3.det / majoranaBraidMinus3.det) ∧
      -Real.exp (-β * c) * (majoranaBraidPlus3.det / majoranaBraidMinus3.det) ≠ 1) ∧
    ((gradedEvenDim 2 = 1 ∧ gradedOddDim 2 = 1) ∧
      berezinianAnomalyCocycle 2 (-1) = 1 ∧
      weylPinBerezinianCocycle 2 (-1) (-β * c) = 1 ∧
      ((((-1 : ℝ) * Real.exp (-β * c)) • anomalyFreeBraidPlus2).det /
          (((-1 : ℝ) * Real.exp (-β * c)) • anomalyFreeBraidMinus2).det) = 1) :=
  ⟨witnessK5_majorana_pin_anomaly_cocycle β c, witness_r2_anomaly_free β c⟩

/-- Black-box R2 acceptance: O'Neill–Peirce horizontal Gauss, vertical/horizontal Codazzi,
mixed Ricci, and the non-flat vertical fiber witness on `solvableReduction`. -/
theorem r2_oneill_gauss_codazzi_ricci_acceptance :
    let R := solvableReduction
    let B := solvableBilin
    let e0 := SolvableFiberLie.e0
    let e1 := SolvableFiberLie.e1
    let e2 := SolvableFiberLie.e2
    (B (R.horizontalCurvature e0 e0 e0) e0 =
      B (R.fullCurvature e0 e0 e0) e0 - 2 * B (R.A e0 e0) (R.A e0 e0) +
        B (R.A e0 e0) (R.A e0 e0) - B (R.A e0 e0) (R.A e0 e0)) ∧
    (B (R.fullCurvature e1 e2 e2) e0 =
      B (R.covDeriv e1 R.T e2 e2 - R.covDeriv e2 R.T e1 e2) e0) ∧
    (B (R.fullCurvature e0 e0 e0) e1 =
      -B (R.covDeriv e0 R.A_op e0 e0) e1 - B (R.A e0 e0) (R.T e1 e0) +
        B (R.A e0 e0) (R.T e1 e0) + B (R.A e0 e0) (R.T e1 e0)) ∧
    (B (R.fullCurvature e0 e2 e0) e2 =
      B (R.covDeriv e0 R.T e2 e0 - R.covDeriv e2 R.A_op e0 e0) e2 -
        B (R.A_op e0 e2) (R.A_op e0 e2) + B (R.T e2 e0) (R.T e2 e0)) ∧
    (R.T e2 e2 = e0 ∧ R.T e2 e2 ≠ 0 ∧
      R.verticalCurvature e1 e2 e2 = -e1 ∧ R.verticalCurvature e1 e2 e2 ≠ 0 ∧
      B (R.verticalCurvature e1 e2 e2) e1 = -1 ∧
      B (R.fullCurvature e1 e2 e2) e0 = -1 ∧
      B (R.fullCurvature e0 e2 e0) e2 = 1) := by
  intro R B e0 e1 e2
  let C := solvableCoarseGraining
  have he0 : C.P e0 = e0 := by
    ext i
    fin_cases i <;> rfl
  have he1 : C.P e1 = 0 := by
    ext i
    fin_cases i <;> rfl
  have he2 : C.P e2 = 0 := by
    ext i
    fin_cases i <;> rfl
  have hw := solvableFiber_nonflat_witness
  refine ⟨Reduction.oneill_gauss_horizontal_full R e0 e0 e0 e0 he0 he0 he0 he0,
    Reduction.oneill_codazzi_vertical R e1 e2 e2 e0 he1 he2 he2 he0,
    Reduction.oneill_codazzi_horizontal R e0 e0 e0 e1 he0 he0 he0 he1,
    Reduction.oneill_ricci R e0 e0 e2 e2 he0 he0 he2 he2,
    hw.1, hw.2.1, hw.2.2.2.1, hw.2.2.2.2.1, hw.2.2.2.2.2.1, hw.2.2.2.2.2.2.1,
    hw.2.2.2.2.2.2.2⟩

/-- Black-box R3 acceptance: Jaynes modular generator centering, iso-entropic foliation
match on `nonUniformDensity2`, `EntropodynamicStateFrame` dilatation correspondence, and
3-sheet Artin braid word Berezinian anomaly cocycle. -/
theorem r3_jaynes_souriau_braid_acceptance :
    let rho := nonUniformDensity2
    let 𝒪 := jaynesObservableZ2
    let β := jaynesBeta2
    let E := witnessJaynesSouriauFrame2
    let b : ℝ := (1 / 2 : ℝ) * Real.log 3
    let Y : Matrix (Fin 2) (Fin 2) ℝ := !![1, 1; 0, -1]
    let Y_iso : Matrix (Fin 2) (Fin 2) ℝ := !![0, 1; 1, 0]
    (Matrix.trace (rho.densityMatrix *
        weylCenter rho.densityMatrix
          (InfoGeometry.Canonical.JaynesLegendreDuality.modularGenerator 𝒪 β)) = 0) ∧
    (jaynesRadialDilatation rho 𝒪 β Y_iso = 0) ∧
    (∃ A L_centralizer : Matrix (Fin 2) (Fin 2) ℝ,
      let V_orb := A * rho.densityMatrix - rho.densityMatrix * A
      let V_iso := kuboResponseOp rho (weylCenter rho.densityMatrix L_centralizer)
      let K_jaynes := kuboResponseOp rho (jaynesRadialScore rho.densityMatrix 𝒪 β)
      let γ_jaynes := jaynesRadialDilatation rho 𝒪 β V_iso
      let V_iso_perp := V_iso - γ_jaynes • K_jaynes
      jaynesExpectationVariation 𝒪 V_orb 0 = 0 ∧
      ∑ a : Fin 1, β a * jaynesExpectationVariation 𝒪 V_iso_perp a = 0 ∧
      densityMetricEntropo rho V_iso_perp K_jaynes = 0 ∧
      (γ_jaynes = 0 ↔ ∑ a : Fin 1, β a * jaynesExpectationVariation 𝒪 V_iso a = 0)) ∧
    (E.dilCoeff Y = 8 / (3 * b) ∧ E.dilCoeff Y_iso = 0 ∧
      E.isoEntropicHorizontal Y_iso = Y_iso) ∧
    (let ρ3 : Matrix (Fin 2 × Fin 2 × Fin 2) (Fin 2 × Fin 2 × Fin 2) ℂ := (1 / 8 : ℂ) • 1
     let hzc : star ((-1 : ℝ) : ℂ) * ((-1 : ℝ) : ℂ) = 1 := by simp
     let B_neg := InfoGeometry.Canonical.ArtinBraidSpectralSheets.threeSheetArtinBraid
       (m := Fin 2) ((-1 : ℝ) : ℂ) hzc
     let B_1 := InfoGeometry.Canonical.ArtinBraidSpectralSheets.threeSheetArtinBraid
       (m := Fin 2) 1 (by simp)
     InfoGeometry.Canonical.ArtinBraidSpectralSheets.closedBraidPartitionFn ρ3
         (B_neg.σ 0 * B_neg.σ 1 * B_neg.σ 0) =
       (berezinianAnomalyCocycle 3 (-1) : ℂ) *
         InfoGeometry.Canonical.ArtinBraidSpectralSheets.closedBraidPartitionFn ρ3
           (B_1.σ 0 * B_1.σ 1 * B_1.σ 0)) := by
  intro rho 𝒪 β E b Y Y_iso
  have hw := nonUniformDensity2_jaynes_souriau_witness
  dsimp only at hw
  have hZ : InfoGeometry.Canonical.JaynesLegendreDuality.jaynesPartitionFn 𝒪 β ≠ 0 := by
    intro h0
    have h1 := trace_densityMatrix_eq_one rho
    rw [nonUniformDensity2_eq_jaynesGibbsState] at h1
    change InfoGeometry.Canonical.JaynesLegendreDuality.jaynesPartitionFn
      jaynesObservableZ2 jaynesBeta2 = 0 at h0
    simp [InfoGeometry.Canonical.JaynesLegendreDuality.jaynesGibbsState, h0] at h1
  have hweyl := weylCenter_modularGenerator_eq 𝒪 β hZ
  dsimp only at hweyl
  rw [← nonUniformDensity2_eq_jaynesGibbsState] at hweyl
  have h𝒪_symm : ∀ a : Fin 1, (𝒪 a)ᵀ = 𝒪 a := by
    intro a
    fin_cases a
    ext i j
    fin_cases i <;> fin_cases j <;> simp [𝒪, jaynesObservableZ2]
  have hχ :
      densityMetricEntropo rho
        (kuboResponseOp rho (jaynesRadialScore rho.densityMatrix 𝒪 β))
        (kuboResponseOp rho (jaynesRadialScore rho.densityMatrix 𝒪 β)) ≠ 0 := by
    have hscore : jaynesRadialScore rho.densityMatrix 𝒪 β = E.L_dil := hw.2.2.1.symm
    have hK : kuboResponseOp rho E.L_dil = E.K_dil := by
      ext i j
      fin_cases i <;> fin_cases j <;>
        simp [kuboResponseOp, KuboMoriBogoliubov.FaithfulDensityState.bkmWeight,
          rho, nonUniformDensity2, E, witnessJaynesSouriauFrame2] <;> ring
    have hLT : E.L_dilᵀ = E.L_dil := by
      ext i j
      fin_cases i <;> fin_cases j <;> simp [E, witnessJaynesSouriauFrame2]
    rw [hscore, densityMetricEntropo_response, hK,
      ← Matrix.trace_transpose (E.K_dilᵀ * E.L_dil),
      Matrix.transpose_mul, Matrix.transpose_transpose, hLT]
    exact E.dil_susceptibility_ne_zero
  have hfol := jaynes_entropodynamic_foliation_match rho 𝒪 β
    nonUniformDensity2_eq_jaynesGibbsState h𝒪_symm !![1, 1; 0, 2] hχ
  obtain ⟨A, L_cent, hfol_rest⟩ := hfol
  dsimp only at hfol_rest
  have hYiso_tr : Matrix.trace Y_iso = 0 := hw.2.2.2.2.2.2.2.2.2.1
  have hYiso_zero : jaynesRadialDilatation rho 𝒪 β Y_iso = 0 := by
    rw [jaynesRadialDilatation_eq_zero_iff_isoEntropic rho 𝒪 β Y_iso
      nonUniformDensity2_eq_jaynesGibbsState hYiso_tr hχ]
    simp [jaynesExpectationVariation, Y_iso, 𝒪, jaynesObservableZ2,
      Matrix.trace, Fin.sum_univ_two, Matrix.vecMul_diagonal]
  have hbraid := closedBraidPartitionFn_threeSheet_braidWord_cocycle
    ((1 / 8 : ℂ) • (1 : Matrix (Fin 2 × Fin 2 × Fin 2) (Fin 2 × Fin 2 × Fin 2) ℂ))
    (-1) (by norm_num)
  have hcomm0 : Commute rho.densityMatrix (𝒪 0) := by
    rw [commute_iff_eq]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [rho, nonUniformDensity2, KuboMoriBogoliubov.FaithfulDensityState.densityMatrix,
        𝒪, jaynesObservableZ2]
  exact ⟨hweyl.2.2, hYiso_zero,
    ⟨A, L_cent, hfol_rest.2.2.2.2.2.2.2.2.2.2.2.2.2.1 0 hcomm0,
      hfol_rest.2.2.2.2.2.2.2.1, hfol_rest.2.2.2.2.2.2.2.2.1,
      hfol_rest.2.2.2.2.2.2.2.2.2.2.2.2.1⟩,
    ⟨hw.2.2.2.2.2.1, hw.2.2.2.2.2.2.2.2.2.2.1, hw.2.2.2.2.2.2.2.2.2.2.2⟩,
    hbraid.1⟩

end R12R2R3Acceptance

-- ============================================================================
-- Section 5: Explicit `#print axioms` Checks Across Key Exported Theorems
-- ============================================================================

section AxiomPrints

#print axioms InfoGeometry.Synthesis.UnifiedPQSKUmbrella.unified_PQSK_master_theorem
#print axioms InfoGeometry.Synthesis.UnifiedPQSKUmbrella.pauliONeill_wall_rank
#print axioms InfoGeometry.Synthesis.UnifiedPQSKUmbrella.coarseGrainedONeill_wall_length
#print axioms InfoGeometry.Synthesis.UnifiedPQSKUmbrella.modularSolderingPQSK_bridge
#print axioms InfoGeometry.Synthesis.UnifiedPQSKUmbrella.chiralHodgeDrazinPQSK_bridge
#print axioms InfoGeometry.Synthesis.UnifiedPQSKUmbrella.cantorTree_wall_rank

#print axioms InfoGeometry.Thermodynamics.SouriauWeylEntropodynamics.weylCenter_gauge_invariant
#print axioms InfoGeometry.Thermodynamics.SouriauWeylEntropodynamics.trace_mul_weylCenter_eq_zero
#print axioms InfoGeometry.Thermodynamics.SouriauWeylEntropodynamics.entropodynamic_three_way_orthogonality
#print axioms InfoGeometry.Thermodynamics.SouriauWeylEntropodynamics.entropodynamic_three_way_decomposition
#print axioms InfoGeometry.Thermodynamics.SouriauWeylEntropodynamics.entropodynamic_three_way_orthogonality_complex
#print axioms InfoGeometry.Thermodynamics.SouriauWeylEntropodynamics.weyl_berezinian_conformal_anomaly
#print axioms InfoGeometry.Thermodynamics.SouriauWeylEntropodynamics.weyl_berezinian_anomaly_vanishes_of_balanced
#print axioms InfoGeometry.Thermodynamics.SouriauWeylEntropodynamics.chiral_weyl_shift_berezinian_anomaly
#print axioms InfoGeometry.Thermodynamics.SouriauWeylEntropodynamics.weyl_berezinian_unbalanced_witness

#print axioms InfoGeometry.Physics.CoarseGrainedSouriauWeylBridge.coarseGrained_entropodynamic_foliation
#print axioms InfoGeometry.Physics.CoarseGrainedSouriauWeylBridge.complex_orbit_fibration_entropodynamic_foliation
#print axioms InfoGeometry.Physics.CoarseGrainedSouriauWeylBridge.diagonalPinch_commutes_weylCenter
#print axioms InfoGeometry.Physics.CoarseGrainedSouriauWeylBridge.coarseGraining_preserves_isoentropic_monotone
#print axioms InfoGeometry.Physics.CoarseGrainedSouriauWeylBridge.coarseGrained_souriau_weyl_2x2_witness

#print axioms r1_all_five_umbrella_master_acceptance
#print axioms r1_rank_jumps_and_curvature_acceptance
#print axioms r2_weyl_center_gauge_and_contact_acceptance
#print axioms r2_three_way_foliation_real_and_complex_acceptance
#print axioms r2_weyl_berezinian_conformal_anomaly_acceptance
#print axioms r2_coarse_grained_bridge_acceptance

#print axioms r12_majorana_pin_and_r2_contrast_acceptance
#print axioms r2_oneill_gauss_codazzi_ricci_acceptance
#print axioms r3_jaynes_souriau_braid_acceptance

#print axioms InfoGeometry.Canonical.BerezinianAnomalyCocycle.witnessK5_majorana_pin_anomaly_cocycle
#print axioms InfoGeometry.Canonical.BerezinianAnomalyCocycle.witness_r2_anomaly_free
#print axioms InfoGeometry.Canonical.OneillMetricReduction.Reduction.oneill_gauss_horizontal_full
#print axioms InfoGeometry.Canonical.OneillMetricReduction.Reduction.oneill_codazzi_vertical
#print axioms InfoGeometry.Canonical.OneillMetricReduction.Reduction.oneill_codazzi_horizontal
#print axioms InfoGeometry.Canonical.OneillMetricReduction.Reduction.oneill_ricci
#print axioms InfoGeometry.Canonical.OneillMetricReduction.solvableFiber_nonflat_witness
#print axioms InfoGeometry.Thermodynamics.SouriauWeylEntropodynamics.weylCenter_modularGenerator_eq
#print axioms InfoGeometry.Thermodynamics.SouriauWeylEntropodynamics.jaynesRadialDilatation_eq_zero_iff_isoEntropic
#print axioms InfoGeometry.Thermodynamics.SouriauWeylEntropodynamics.jaynes_entropodynamic_foliation_match
#print axioms InfoGeometry.Physics.CoarseGrainedSouriauWeylBridge.entropodynamicStateFrame_jaynes_dilCoeff_eq
#print axioms InfoGeometry.Physics.CoarseGrainedSouriauWeylBridge.nonUniformDensity2_jaynes_souriau_witness
#print axioms InfoGeometry.Canonical.BerezinianAnomalyCocycle.closedBraidPartitionFn_threeSheet_braidWord_cocycle

end AxiomPrints

end UnifiedPQSKAndSouriauWeylTests
