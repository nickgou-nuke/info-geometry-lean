/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import InfoGeometry.Canonical.SouriauOneillGaussCodazziRicciBridge
import InfoGeometry.Physics.WarpedOneillGaussCodazziRicciExample
import Lean.Util.CollectAxioms
import Lean.Elab.Command
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-!
# Black-Box Acceptance & Axiom-Audit Tests: Souriau–O'Neill–Peirce Gauss–Codazzi–Ricci

Independent acceptance and regression suite for Milestone M2 verifying:
1. Programmatic `Lean.collectAxioms` and safety (`isUnsafe`/`isPartial`) audit over
   `SouriauOneillGaussCodazziRicciBridge`, `WarpedOneillGaussCodazziRicciExample`,
   `OneillMetricReduction`, and `OneillPeirceCurvature`.
2. Trap T16 non-commutativity checks on `Matrix (Fin 2) (Fin 2) ℝ` and
   `Matrix (Fin 4) (Fin 4) ℝ`.
3. Black-box acceptance probes exercising:
   - `souriau_bkm_gauss_horizontal_full`, `souriau_bkm_gauss_vertical_full`,
     `souriau_bkm_codazzi_vertical`, `souriau_bkm_codazzi_horizontal`, `souriau_bkm_ricci`,
   - `solvableBKMReduction_T_ne_zero` and `solvableBKMReduction_gcr_witness` (`Fin 6` BKM
     realization with `T ≠ 0`),
   - `warped_horizontal_A_nonvanishing`, `warped_vertical_T_and_gcr_nonvanishing`, and
     `warped_simultaneous_A_and_T_witness` (`WarpedHeisenbergLie` with `A ≠ 0 ∧ T ≠ 0`),
   - Algebraic curvature symmetries (`fullCurvature_skew_12`, `fullCurvature_skew_34`,
     `fullCurvature_pair_symm`, `oneill_codazzi_mixed_horiz_vert`,
     `oneill_codazzi_mixed_vert_horiz`, `verticalGrassmann_compression_defect`).
4. Explicit `#print axioms` checks for all exported M2 theorems.
-/

set_option autoImplicit false

noncomputable section

namespace OneillPeirceGaussCodazziRicciTests

open InfoGeometry.Canonical.CoarseGrainedOrbitFibration
open InfoGeometry.Canonical.OneillMetricReduction
open InfoGeometry.Canonical.OneillPeirceCurvature
open InfoGeometry.Canonical.SouriauBKMPeirceReduction
open InfoGeometry.Canonical.SouriauOneillGaussCodazziRicciBridge
open InfoGeometry.Physics.WarpedOneillGaussCodazziRicciExample

-- ============================================================================
-- Section 1: Programmatic Module-Wide `Lean.collectAxioms` & Safety Audit
-- ============================================================================

section ModuleAxiomAudit

open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let targets : Array Name := #[
    `InfoGeometry.Canonical.SouriauOneillGaussCodazziRicciBridge,
    `InfoGeometry.Physics.WarpedOneillGaussCodazziRicciExample,
    `InfoGeometry.Canonical.OneillMetricReduction,
    `InfoGeometry.Canonical.OneillPeirceCurvature
  ]
  for target in targets do
    unless env.header.moduleNames.contains target do
      throwError "Required module not imported: {target}"
  let allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]
  let mut totalCount : Nat := 0
  let mut counts : Array Nat := Array.replicate targets.size 0
  let mut allAxioms : Array Name := #[]
  for (name, info) in env.constants do
    let some idx := env.getModuleIdxFor? name | continue
    let owner := env.header.moduleNames[idx.toNat]!
    let some targetIdx := targets.idxOf? owner | continue
    let isCompilerCtorIdxImpl := !info.isAxiom && match name with
      | .str (.str _ "ctorIdx") "_impl" => name.isInternalDetail
      | _ => false
    let isUnsafeRec := !info.isAxiom && name.isInternalDetail && name.toString.endsWith "_unsafe_rec"
    if isCompilerCtorIdxImpl || isUnsafeRec then continue
    if info.isUnsafe || info.isPartial then
      throwError "Unsafe or partial declaration in audited module {owner}: {name}"
    let axioms ← Lean.collectAxioms name
    for ax in axioms do
      unless allowed.contains ax do
        throwError "Disallowed axiom {ax} in {owner}:{name}"
      if !allAxioms.contains ax then
        allAxioms := allAxioms.push ax
    counts := counts.modify targetIdx (· + 1)
    totalCount := totalCount + 1
  for i in [:targets.size] do
    let c := counts[i]!
    if c == 0 then
      throwError "Zero declarations audited in {targets[i]!}"
    logInfo m!"M2_AUDITED_MODULE_COUNT {targets[i]!}: {c}"
  logInfo m!"ONEILL_PEIRCE_GCR_TOTAL_AUDIT_COUNT: {totalCount}"
  logInfo m!"ONEILL_PEIRCE_GCR_AUDIT_AXIOMS: {allAxioms.qsort Name.lt}"

end ModuleAxiomAudit

-- ============================================================================
-- Section 2: Trap T16 Non-Commutativity Witnesses
-- ============================================================================

section TrapT16Witnesses

theorem t16_noncomm_2x2_real :
    ∃ A B : Matrix (Fin 2) (Fin 2) ℝ, A * B ≠ B * A :=
  souriauOneill_matrix2_noncomm_witness

theorem t16_noncomm_4x4_real :
    ∃ A B : Matrix (Fin 4) (Fin 4) ℝ, A * B ≠ B * A :=
  warped_matrix4_noncomm_witness

end TrapT16Witnesses

-- ============================================================================
-- Section 3: Acceptance Probes for Souriau-BKM GCR & Warped Heisenberg Model
-- ============================================================================

section AcceptanceProbes

/-- Direct black-box exercise of all five `souriau_bkm_*` equations on `solvableBKMReduction`
over `uniformRho6` and `solvableBKMScore`. -/
theorem probe_souriau_bkm_five_gcr_equations :
    (susceptibility uniformRho6
        (solvableBKMScore (solvableBKMReduction.horizontalCurvature
          SolvableFiberLie.e0 SolvableFiberLie.e0 SolvableFiberLie.e0))
        (solvableBKMScore SolvableFiberLie.e0) =
      susceptibility uniformRho6
        (solvableBKMScore (solvableBKMReduction.fullCurvature
          SolvableFiberLie.e0 SolvableFiberLie.e0 SolvableFiberLie.e0))
        (solvableBKMScore SolvableFiberLie.e0) -
        2 * susceptibility uniformRho6
          (solvableBKMScore (secondFundamental solvableBKMReduction
            SolvableFiberLie.e0 SolvableFiberLie.e0))
          (solvableBKMScore (secondFundamental solvableBKMReduction
            SolvableFiberLie.e0 SolvableFiberLie.e0)) +
        susceptibility uniformRho6
          (solvableBKMScore (grassmannCurvature solvableBKMReduction
            SolvableFiberLie.e0 SolvableFiberLie.e0 SolvableFiberLie.e0))
          (solvableBKMScore SolvableFiberLie.e0)) ∧
    (susceptibility uniformRho6
        (solvableBKMScore (solvableBKMReduction.verticalCurvature
          SolvableFiberLie.e1 SolvableFiberLie.e2 SolvableFiberLie.e2))
        (solvableBKMScore SolvableFiberLie.e1) =
      susceptibility uniformRho6
        (solvableBKMScore (solvableBKMReduction.fullCurvature
          SolvableFiberLie.e1 SolvableFiberLie.e2 SolvableFiberLie.e2))
        (solvableBKMScore SolvableFiberLie.e1) +
        susceptibility uniformRho6
          (solvableBKMScore (verticalGrassmannCurvature solvableBKMReduction
            SolvableFiberLie.e1 SolvableFiberLie.e2 SolvableFiberLie.e2))
          (solvableBKMScore SolvableFiberLie.e1)) ∧
    (susceptibility uniformRho6
        (solvableBKMScore (solvableBKMReduction.fullCurvature
          SolvableFiberLie.e1 SolvableFiberLie.e2 SolvableFiberLie.e2))
        (solvableBKMScore SolvableFiberLie.e0) =
      susceptibility uniformRho6
        (solvableBKMScore (solvableBKMReduction.covDeriv SolvableFiberLie.e1
          (fun a b => verticalShapeOperator solvableBKMReduction a b)
          SolvableFiberLie.e2 SolvableFiberLie.e2 -
          solvableBKMReduction.covDeriv SolvableFiberLie.e2
            (fun a b => verticalShapeOperator solvableBKMReduction a b)
            SolvableFiberLie.e1 SolvableFiberLie.e2))
        (solvableBKMScore SolvableFiberLie.e0)) ∧
    (susceptibility uniformRho6
        (solvableBKMScore (solvableBKMReduction.fullCurvature
          SolvableFiberLie.e0 SolvableFiberLie.e0 SolvableFiberLie.e0))
        (solvableBKMScore SolvableFiberLie.e1) =
      -susceptibility uniformRho6
          (solvableBKMScore (solvableBKMReduction.covDeriv SolvableFiberLie.e0
            (fun a b => fullATensorOp solvableBKMReduction a b)
            SolvableFiberLie.e0 SolvableFiberLie.e0))
          (solvableBKMScore SolvableFiberLie.e1) -
        susceptibility uniformRho6
          (solvableBKMScore (secondFundamental solvableBKMReduction
            SolvableFiberLie.e0 SolvableFiberLie.e0))
          (solvableBKMScore (verticalShapeOperator solvableBKMReduction
            SolvableFiberLie.e1 SolvableFiberLie.e0)) +
        susceptibility uniformRho6
          (solvableBKMScore (secondFundamental solvableBKMReduction
            SolvableFiberLie.e0 SolvableFiberLie.e0))
          (solvableBKMScore (verticalShapeOperator solvableBKMReduction
            SolvableFiberLie.e1 SolvableFiberLie.e0)) +
        susceptibility uniformRho6
          (solvableBKMScore (secondFundamental solvableBKMReduction
            SolvableFiberLie.e0 SolvableFiberLie.e0))
          (solvableBKMScore (verticalShapeOperator solvableBKMReduction
            SolvableFiberLie.e1 SolvableFiberLie.e0))) ∧
    (susceptibility uniformRho6
        (solvableBKMScore (solvableBKMReduction.fullCurvature
          SolvableFiberLie.e0 SolvableFiberLie.e2 SolvableFiberLie.e0))
        (solvableBKMScore SolvableFiberLie.e2) =
      susceptibility uniformRho6
        (solvableBKMScore (solvableBKMReduction.covDeriv SolvableFiberLie.e0
          (fun a b => verticalShapeOperator solvableBKMReduction a b)
          SolvableFiberLie.e2 SolvableFiberLie.e0 -
          solvableBKMReduction.covDeriv SolvableFiberLie.e2
            (fun a b => fullATensorOp solvableBKMReduction a b)
            SolvableFiberLie.e0 SolvableFiberLie.e0))
        (solvableBKMScore SolvableFiberLie.e2) -
        susceptibility uniformRho6
          (solvableBKMScore (fullATensorOp solvableBKMReduction
            SolvableFiberLie.e0 SolvableFiberLie.e2))
          (solvableBKMScore (fullATensorOp solvableBKMReduction
            SolvableFiberLie.e0 SolvableFiberLie.e2)) +
        susceptibility uniformRho6
          (solvableBKMScore (verticalShapeOperator solvableBKMReduction
            SolvableFiberLie.e2 SolvableFiberLie.e0))
          (solvableBKMScore (verticalShapeOperator solvableBKMReduction
            SolvableFiberLie.e2 SolvableFiberLie.e0))) := by
  have he0 : solvableBKMCoarseGraining.P SolvableFiberLie.e0 = SolvableFiberLie.e0 := by
    ext i; fin_cases i <;> rfl
  have he1 : solvableBKMCoarseGraining.P SolvableFiberLie.e1 = 0 := by
    ext i; fin_cases i <;> rfl
  have he2 : solvableBKMCoarseGraining.P SolvableFiberLie.e2 = 0 := by
    ext i; fin_cases i <;> rfl
  exact ⟨
    souriau_bkm_gauss_horizontal_full uniformRho6 solvableBKMScore
      solvableBKMCoarseGraining solvableBKMReduction
      SolvableFiberLie.e0 SolvableFiberLie.e0 SolvableFiberLie.e0 SolvableFiberLie.e0
      he0 he0 he0 he0,
    souriau_bkm_gauss_vertical_full uniformRho6 solvableBKMScore
      solvableBKMCoarseGraining solvableBKMReduction
      SolvableFiberLie.e1 SolvableFiberLie.e2 SolvableFiberLie.e2 SolvableFiberLie.e1
      he1 he2 he2 he1,
    souriau_bkm_codazzi_vertical uniformRho6 solvableBKMScore
      solvableBKMCoarseGraining solvableBKMReduction
      SolvableFiberLie.e1 SolvableFiberLie.e2 SolvableFiberLie.e2 SolvableFiberLie.e0
      he1 he2 he2 he0,
    souriau_bkm_codazzi_horizontal uniformRho6 solvableBKMScore
      solvableBKMCoarseGraining solvableBKMReduction
      SolvableFiberLie.e0 SolvableFiberLie.e0 SolvableFiberLie.e0 SolvableFiberLie.e1
      he0 he0 he0 he1,
    souriau_bkm_ricci uniformRho6 solvableBKMScore
      solvableBKMCoarseGraining solvableBKMReduction
      SolvableFiberLie.e0 SolvableFiberLie.e0 SolvableFiberLie.e2 SolvableFiberLie.e2
      he0 he0 he2 he2⟩

/-- Black-box check of `solvableBKMReduction_T_ne_zero` and `solvableBKMReduction_gcr_witness`. -/
theorem probe_solvable_bkm_nonflat_witness :
    solvableBKMReduction.T ≠ 0 ∧
    solvableBKMReduction.T SolvableFiberLie.e2 SolvableFiberLie.e2 = SolvableFiberLie.e0 ∧
    susceptibility uniformRho6
      (solvableBKMScore (solvableBKMReduction.verticalCurvature SolvableFiberLie.e1
        SolvableFiberLie.e2 SolvableFiberLie.e2))
      (solvableBKMScore SolvableFiberLie.e1) = -1 := by
  have hg := solvableBKMReduction_gcr_witness
  exact ⟨solvableBKMReduction_T_ne_zero, hg.1, hg.2.2.1⟩

/-- Black-box check of `WarpedHeisenbergLie` simultaneous `A ≠ 0` and `T ≠ 0` witness,
factor-3 horizontal Gauss defect (`3/4 ≠ 0`), vertical Codazzi (`-1/2 ≠ 0`), and
mixed Ricci (`1 ≠ 0`). -/
theorem probe_warped_heisenberg_simultaneous_witness :
    warpedReduction.A WarpedHeisenbergLie.e0 WarpedHeisenbergLie.e1 ≠ 0 ∧
    warpedReduction.T WarpedHeisenbergLie.e3 WarpedHeisenbergLie.e3 ≠ 0 ∧
    warpedBilin
        (grassmannCurvature warpedReduction WarpedHeisenbergLie.e0
          WarpedHeisenbergLie.e1 WarpedHeisenbergLie.e1)
        WarpedHeisenbergLie.e0 = 1 / 4 ∧
    warpedBilin
        (warpedReduction.fullCurvature WarpedHeisenbergLie.e2
          WarpedHeisenbergLie.e3 WarpedHeisenbergLie.e3)
        WarpedHeisenbergLie.e1 = -(1 / 2) ∧
    warpedBilin
        (warpedReduction.fullCurvature WarpedHeisenbergLie.e0
          WarpedHeisenbergLie.e3 WarpedHeisenbergLie.e0)
        WarpedHeisenbergLie.e3 = 1 := by
  have hA := warped_horizontal_A_nonvanishing
  have hT := warped_vertical_T_and_gcr_nonvanishing
  have hsim := warped_simultaneous_A_and_T_witness
  exact ⟨hsim.1, hsim.2.1, hA.2.2.1, hT.2.2.2.2.2.2.2.1, hT.2.2.2.2.2.2.2.2.2.1⟩

/-- Black-box check of algebraic curvature symmetries and mixed Codazzi pairings
instantiated on `warpedReduction`. -/
theorem probe_algebraic_curvature_symmetries_and_mixed_codazzi :
    (warpedReduction.fullCurvature WarpedHeisenbergLie.e0 WarpedHeisenbergLie.e1
        WarpedHeisenbergLie.e2 =
      -warpedReduction.fullCurvature WarpedHeisenbergLie.e1 WarpedHeisenbergLie.e0
        WarpedHeisenbergLie.e2) ∧
    (warpedBilin
        (warpedReduction.fullCurvature WarpedHeisenbergLie.e0 WarpedHeisenbergLie.e1
          WarpedHeisenbergLie.e2)
        WarpedHeisenbergLie.e3 =
      -warpedBilin
        (warpedReduction.fullCurvature WarpedHeisenbergLie.e0 WarpedHeisenbergLie.e1
          WarpedHeisenbergLie.e3)
        WarpedHeisenbergLie.e2) ∧
    (warpedBilin
        (warpedReduction.fullCurvature WarpedHeisenbergLie.e0 WarpedHeisenbergLie.e1
          WarpedHeisenbergLie.e2)
        WarpedHeisenbergLie.e3 =
      warpedBilin
        (warpedReduction.fullCurvature WarpedHeisenbergLie.e2 WarpedHeisenbergLie.e3
          WarpedHeisenbergLie.e0)
        WarpedHeisenbergLie.e1) ∧
    (warpedBilin
        (warpedReduction.fullCurvature WarpedHeisenbergLie.e2 WarpedHeisenbergLie.e0
          WarpedHeisenbergLie.e1)
        WarpedHeisenbergLie.e0 =
      warpedBilin
          (warpedReduction.covDeriv WarpedHeisenbergLie.e0 warpedReduction.A_op
            WarpedHeisenbergLie.e1 WarpedHeisenbergLie.e0)
          WarpedHeisenbergLie.e2 +
        warpedBilin
          (warpedReduction.A WarpedHeisenbergLie.e1 WarpedHeisenbergLie.e0)
          (warpedReduction.T WarpedHeisenbergLie.e2 WarpedHeisenbergLie.e0) -
        warpedBilin
          (warpedReduction.A WarpedHeisenbergLie.e0 WarpedHeisenbergLie.e0)
          (warpedReduction.T WarpedHeisenbergLie.e2 WarpedHeisenbergLie.e1) -
        warpedBilin
          (warpedReduction.A WarpedHeisenbergLie.e0 WarpedHeisenbergLie.e1)
          (warpedReduction.T WarpedHeisenbergLie.e2 WarpedHeisenbergLie.e0)) ∧
    (warpedBilin
        (warpedReduction.fullCurvature WarpedHeisenbergLie.e2 WarpedHeisenbergLie.e3
          WarpedHeisenbergLie.e0)
        WarpedHeisenbergLie.e1 =
      warpedBilin
          (warpedReduction.covDeriv WarpedHeisenbergLie.e0 warpedReduction.T
            WarpedHeisenbergLie.e2 WarpedHeisenbergLie.e1 -
            warpedReduction.covDeriv WarpedHeisenbergLie.e2 warpedReduction.A_op
              WarpedHeisenbergLie.e0 WarpedHeisenbergLie.e1)
          WarpedHeisenbergLie.e3 -
        warpedBilin
          (warpedReduction.covDeriv WarpedHeisenbergLie.e1 warpedReduction.T
            WarpedHeisenbergLie.e2 WarpedHeisenbergLie.e0 -
            warpedReduction.covDeriv WarpedHeisenbergLie.e2 warpedReduction.A_op
              WarpedHeisenbergLie.e1 WarpedHeisenbergLie.e0)
          WarpedHeisenbergLie.e3 -
        warpedBilin
          (warpedReduction.A_op WarpedHeisenbergLie.e0 WarpedHeisenbergLie.e2)
          (warpedReduction.A_op WarpedHeisenbergLie.e1 WarpedHeisenbergLie.e3) +
        warpedBilin
          (warpedReduction.A_op WarpedHeisenbergLie.e1 WarpedHeisenbergLie.e2)
          (warpedReduction.A_op WarpedHeisenbergLie.e0 WarpedHeisenbergLie.e3) +
        warpedBilin
          (warpedReduction.T WarpedHeisenbergLie.e2 WarpedHeisenbergLie.e0)
          (warpedReduction.T WarpedHeisenbergLie.e3 WarpedHeisenbergLie.e1) -
        warpedBilin
          (warpedReduction.T WarpedHeisenbergLie.e2 WarpedHeisenbergLie.e1)
          (warpedReduction.T WarpedHeisenbergLie.e3 WarpedHeisenbergLie.e0)) := by
  have he0 : warpedCoarseGraining.P WarpedHeisenbergLie.e0 = WarpedHeisenbergLie.e0 := by
    ext i; fin_cases i <;> rfl
  have he1 : warpedCoarseGraining.P WarpedHeisenbergLie.e1 = WarpedHeisenbergLie.e1 := by
    ext i; fin_cases i <;> rfl
  have he2 : warpedCoarseGraining.P WarpedHeisenbergLie.e2 = 0 := by
    ext i; fin_cases i <;> rfl
  have he3 : warpedCoarseGraining.P WarpedHeisenbergLie.e3 = 0 := by
    ext i; fin_cases i <;> rfl
  exact ⟨
    fullCurvature_skew_12 warpedReduction _ _ _,
    fullCurvature_skew_34 warpedReduction _ _ _ _,
    fullCurvature_pair_symm warpedReduction _ _ _ _,
    oneill_codazzi_mixed_horiz_vert warpedReduction _ _ _ _ he2 he0 he1 he0,
    oneill_codazzi_mixed_vert_horiz warpedReduction _ _ _ _ he2 he3 he0 he1⟩

/-- Vertical Peirce compression defect equals the complementary projection commutator defect. -/
theorem probe_verticalGrassmann_compression_defect :
    verticalGrassmannCurvature warpedReduction WarpedHeisenbergLie.e2 WarpedHeisenbergLie.e3 =
      InfoGeometry.Canonical.SynthesisProjectorCurvature.comm
        ((1 - warpedCoarseGraining.P) * warpedReduction.D WarpedHeisenbergLie.e2 *
          (1 - warpedCoarseGraining.P))
        ((1 - warpedCoarseGraining.P) * warpedReduction.D WarpedHeisenbergLie.e3 *
          (1 - warpedCoarseGraining.P)) -
      (1 - warpedCoarseGraining.P) *
        InfoGeometry.Canonical.SynthesisProjectorCurvature.comm
          (warpedReduction.D WarpedHeisenbergLie.e2)
          (warpedReduction.D WarpedHeisenbergLie.e3) *
        (1 - warpedCoarseGraining.P) :=
  verticalGrassmann_compression_defect warpedReduction
    WarpedHeisenbergLie.e2 WarpedHeisenbergLie.e3

end AcceptanceProbes

-- ============================================================================
-- Section 4: Explicit `#print axioms` Checks for All Exported M2 Theorems
-- ============================================================================

section AxiomPrints

#print axioms InfoGeometry.Canonical.SouriauOneillGaussCodazziRicciBridge.fullCurvature_skew_12
#print axioms InfoGeometry.Canonical.SouriauOneillGaussCodazziRicciBridge.fullCurvature_skew_34
#print axioms InfoGeometry.Canonical.SouriauOneillGaussCodazziRicciBridge.fullCurvature_pair_symm
#print axioms InfoGeometry.Canonical.SouriauOneillGaussCodazziRicciBridge.oneill_codazzi_mixed_horiz_vert
#print axioms InfoGeometry.Canonical.SouriauOneillGaussCodazziRicciBridge.oneill_codazzi_mixed_vert_horiz
#print axioms InfoGeometry.Canonical.SouriauOneillGaussCodazziRicciBridge.verticalGrassmann_compression_defect
#print axioms InfoGeometry.Canonical.SouriauOneillGaussCodazziRicciBridge.souriau_bkm_gauss_horizontal_full
#print axioms InfoGeometry.Canonical.SouriauOneillGaussCodazziRicciBridge.souriau_bkm_gauss_vertical_full
#print axioms InfoGeometry.Canonical.SouriauOneillGaussCodazziRicciBridge.souriau_bkm_gauss_vertical_sectional
#print axioms InfoGeometry.Canonical.SouriauOneillGaussCodazziRicciBridge.souriau_bkm_codazzi_vertical
#print axioms InfoGeometry.Canonical.SouriauOneillGaussCodazziRicciBridge.souriau_bkm_codazzi_horizontal
#print axioms InfoGeometry.Canonical.SouriauOneillGaussCodazziRicciBridge.souriau_bkm_ricci
#print axioms InfoGeometry.Canonical.SouriauOneillGaussCodazziRicciBridge.meanScore_solvableBKMScore
#print axioms InfoGeometry.Canonical.SouriauOneillGaussCodazziRicciBridge.pullback_susceptibility_solvableBKMScore
#print axioms InfoGeometry.Canonical.SouriauOneillGaussCodazziRicciBridge.solvableBKMReduction_T_ne_zero
#print axioms InfoGeometry.Canonical.SouriauOneillGaussCodazziRicciBridge.solvableBKMReduction_gcr_witness
#print axioms InfoGeometry.Canonical.SouriauOneillGaussCodazziRicciBridge.souriauOneill_matrix2_noncomm_witness
#print axioms InfoGeometry.Physics.WarpedOneillGaussCodazziRicciExample.WarpedHeisenbergLie.bracket_relations
#print axioms InfoGeometry.Physics.WarpedOneillGaussCodazziRicciExample.warped_horizontal_A_nonvanishing
#print axioms InfoGeometry.Physics.WarpedOneillGaussCodazziRicciExample.warped_vertical_T_and_gcr_nonvanishing
#print axioms InfoGeometry.Physics.WarpedOneillGaussCodazziRicciExample.warped_simultaneous_A_and_T_witness
#print axioms InfoGeometry.Physics.WarpedOneillGaussCodazziRicciExample.warped_matrix2_noncomm_witness
#print axioms InfoGeometry.Physics.WarpedOneillGaussCodazziRicciExample.warped_matrix4_noncomm_witness
#print axioms t16_noncomm_2x2_real
#print axioms t16_noncomm_4x4_real
#print axioms probe_souriau_bkm_five_gcr_equations
#print axioms probe_solvable_bkm_nonflat_witness
#print axioms probe_warped_heisenberg_simultaneous_witness
#print axioms probe_algebraic_curvature_symmetries_and_mixed_codazzi
#print axioms probe_verticalGrassmann_compression_defect

end AxiomPrints

end OneillPeirceGaussCodazziRicciTests

end
