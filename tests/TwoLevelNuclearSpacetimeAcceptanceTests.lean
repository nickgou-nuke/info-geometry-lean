/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import InfoGeometry.Nuclear.TwoLevelLevel1NuclearCCWZ
import InfoGeometry.PureMath.TwoLevelLevel2SpacetimeHfbBridge
import InfoGeometry.Synthesis.TwoLevelNuclearSpacetimeSynthesis
import Lean.Util.CollectAxioms
import Lean.Elab.Command
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-!
# Two-Level G/H Nuclear Spacetime & HFB Grassmannian Acceptance & Axiom Audit

Black-box acceptance tests, concrete non-vacuous witnesses, and programmatic
`Lean.collectAxioms` / `#print axioms` verification across all 3 Lean modules:
1. `InfoGeometry.Nuclear.TwoLevelLevel1NuclearCCWZ`
2. `InfoGeometry.PureMath.TwoLevelLevel2SpacetimeHfbBridge`
3. `InfoGeometry.Synthesis.TwoLevelNuclearSpacetimeSynthesis`
-/

set_option autoImplicit false

namespace TwoLevelNuclearSpacetimeAcceptanceTests

open scoped BigOperators Matrix
open Lean Elab Command
open InfoGeometry.Canonical.Drazin
open InfoGeometry.Algebraic.GoldstoneThoulessValatinDrazin
open InfoGeometry.Synthesis.GoldstoneThoulessValatinBakamjianBridge
open InfoGeometry.Nuclear.NuclearRegimeStabilizerHierarchy
open InfoGeometry.Synthesis.StabilizerFreeConstantSeparation
open InfoGeometry.Nuclear.TwoLevelLevel1NuclearCCWZ
open InfoGeometry.Projective.KleinQuadricPlucker
open InfoGeometry.Projective.KleinQuadricPlucker.Plucker6
open InfoGeometry.Twistor.PenroseIncidence
open InfoGeometry.Twistor.TwoTwistorPlucker
open InfoGeometry.Twistor.InfinityTwistor
open InfoGeometry.Twistor.PluckerInfinityChart
open InfoGeometry.Quantum.PauliSoldering
open InfoGeometry.PureMath.TwistorPluckerSolderingChartBridge
open InfoGeometry.Physics.HfbOrthogonalGrassmannian
open InfoGeometry.Physics.ChiralTiltedAxisCranking
open InfoGeometry.PureMath.TwoLevelLevel2SpacetimeHfbBridge
open InfoGeometry.Synthesis.TwoLevelNuclearSpacetimeSynthesis

-- ============================================================================
-- Section 1: Programmatic Module-Wide `Lean.collectAxioms` & Safety Audit
-- ============================================================================

run_cmd do
  let env ← getEnv
  let targets : Array Name := #[
    `InfoGeometry.Nuclear.TwoLevelLevel1NuclearCCWZ,
    `InfoGeometry.PureMath.TwoLevelLevel2SpacetimeHfbBridge,
    `InfoGeometry.Synthesis.TwoLevelNuclearSpacetimeSynthesis
  ]
  for target in targets do
    unless env.header.moduleNames.contains target do
      throwError "Target module not imported: {target}"

  let allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]
  let mut ownerCounts : NameMap Nat := {}
  let mut totalDecls : Nat := 0
  let mut disallowedAxiomCount : Nat := 0
  let mut unsafeCount : Nat := 0
  let mut allAxioms : Array Name := #[]
  let mut errors : Array String := #[]

  for (name, info) in env.constants do
    let some idx := env.getModuleIdxFor? name | continue
    let owner := env.header.moduleNames[idx.toNat]!
    if !targets.contains owner then continue
    let isCompilerCtorIdxImpl := !info.isAxiom && match name with
      | .str (.str _ "ctorIdx") "_impl" => name.isInternalDetail
      | _ => false
    if isCompilerCtorIdxImpl then continue
    let isUnsafeRec := !info.isAxiom && name.isInternalDetail && name.toString.endsWith "_unsafe_rec"
    if isUnsafeRec then continue
    if info.isUnsafe || info.isPartial then
      unsafeCount := unsafeCount + 1
      errors := errors.push s!"Unsafe or partial declaration in {owner}: {name}"
    let axioms ← Lean.collectAxioms name
    for ax in axioms do
      unless allowed.contains ax do
        disallowedAxiomCount := disallowedAxiomCount + 1
        errors := errors.push s!"Disallowed axiom {ax} in {name}"
      if !allAxioms.contains ax then
        allAxioms := allAxioms.push ax
    totalDecls := totalDecls + 1
    ownerCounts := ownerCounts.insert owner ((ownerCounts.find? owner).getD 0 + 1)

  for target in targets do
    let mc := (ownerCounts.find? target).getD 0
    if mc == 0 then
      errors := errors.push s!"Zero declarations audited in {target}"
    logInfo m!"AUDIT_MODULE|{target}|{mc}"

  let requiredDecls : Array (Name × Name) := #[
    (`InfoGeometry.Nuclear.TwoLevelLevel1NuclearCCWZ,
      `InfoGeometry.Nuclear.TwoLevelLevel1NuclearCCWZ.broken_generator_conservation),
    (`InfoGeometry.Nuclear.TwoLevelLevel1NuclearCCWZ,
      `InfoGeometry.Nuclear.TwoLevelLevel1NuclearCCWZ.meanFieldConfig_broken_generator_conservation),
    (`InfoGeometry.Nuclear.TwoLevelLevel1NuclearCCWZ,
      `InfoGeometry.Nuclear.TwoLevelLevel1NuclearCCWZ.coset_manifold_decomposition),
    (`InfoGeometry.Nuclear.TwoLevelLevel1NuclearCCWZ,
      `InfoGeometry.Nuclear.TwoLevelLevel1NuclearCCWZ.cm_qrad_drazin_mode),
    (`InfoGeometry.Nuclear.TwoLevelLevel1NuclearCCWZ,
      `InfoGeometry.Nuclear.TwoLevelLevel1NuclearCCWZ.H_crank4_comm_Rz_iff),
    (`InfoGeometry.Nuclear.TwoLevelLevel1NuclearCCWZ,
      `InfoGeometry.Nuclear.TwoLevelLevel1NuclearCCWZ.K_nambu4_comm_Rz_iff),
    (`InfoGeometry.PureMath.TwoLevelLevel2SpacetimeHfbBridge,
      `InfoGeometry.PureMath.TwoLevelLevel2SpacetimeHfbBridge.p23_eq_half_infinity_contraction),
    (`InfoGeometry.PureMath.TwoLevelLevel2SpacetimeHfbBridge,
      `InfoGeometry.PureMath.TwoLevelLevel2SpacetimeHfbBridge.gr24_finite_chart_pauli_minkowski_bridge),
    (`InfoGeometry.PureMath.TwoLevelLevel2SpacetimeHfbBridge,
      `InfoGeometry.PureMath.TwoLevelLevel2SpacetimeHfbBridge.su22_infinitesimal_iff),
    (`InfoGeometry.PureMath.TwoLevelLevel2SpacetimeHfbBridge,
      `InfoGeometry.PureMath.TwoLevelLevel2SpacetimeHfbBridge.su22_five_grading),
    (`InfoGeometry.PureMath.TwoLevelLevel2SpacetimeHfbBridge,
      `InfoGeometry.PureMath.TwoLevelLevel2SpacetimeHfbBridge.realOnVacuumStabilizer),
    (`InfoGeometry.PureMath.TwoLevelLevel2SpacetimeHfbBridge,
      `InfoGeometry.PureMath.TwoLevelLevel2SpacetimeHfbBridge.complexUnVacuumStabilizer),
    (`InfoGeometry.PureMath.TwoLevelLevel2SpacetimeHfbBridge,
      `InfoGeometry.PureMath.TwoLevelLevel2SpacetimeHfbBridge.isComplexHfbProjector_thouless),
    (`InfoGeometry.PureMath.TwoLevelLevel2SpacetimeHfbBridge,
      `InfoGeometry.PureMath.TwoLevelLevel2SpacetimeHfbBridge.thouless_exterior_cartan_quadric_and_onishi_pfaffian),
    (`InfoGeometry.Synthesis.TwoLevelNuclearSpacetimeSynthesis,
      `InfoGeometry.Synthesis.TwoLevelNuclearSpacetimeSynthesis.two_level_nuclear_spacetime_unified_theorem),
    (`InfoGeometry.Synthesis.TwoLevelNuclearSpacetimeSynthesis,
      `InfoGeometry.Synthesis.TwoLevelNuclearSpacetimeSynthesis.two_level_nl3_tmr_strict_separation)
  ]

  for (expectedOwner, decl) in requiredDecls do
    match env.getModuleIdxFor? decl with
    | none => errors := errors.push s!"Missing required declaration: {decl}"
    | some idx =>
      let owner := env.header.moduleNames[idx.toNat]!
      if owner != expectedOwner then
        errors := errors.push s!"Declaration {decl} owned by {owner}, expected {expectedOwner}"

  let allAxiomsSorted := allAxioms.qsort Name.lt
  logInfo m!"AUDIT_SUMMARY|total={totalDecls}|disallowed={disallowedAxiomCount}|unsafe={unsafeCount}|axioms={allAxiomsSorted}"
  unless errors.isEmpty do
    throwError (String.intercalate "\n" errors.toList)

-- ============================================================================
-- Section 2: Level 1 Concrete Acceptance Checks (All 6 Regimes, Drazin, Souriau)
-- ============================================================================

section Level1Acceptance

example : continuousStabilizerDim .doublyMagicSpherical = 5 ∧
    brokenContinuousCount .doublyMagicSpherical = 3 ∧
    continuousStabilizerDim .semiMagicSuperfluid = 4 ∧
    brokenContinuousCount .semiMagicSuperfluid = 4 ∧
    continuousStabilizerDim .axialDeformed = 1 ∧
    brokenContinuousCount .axialDeformed = 7 ∧
    continuousStabilizerDim .triaxialStatic = 0 ∧
    brokenContinuousCount .triaxialStatic = 8 ∧
    continuousStabilizerDim .zAxisCranked = 0 ∧
    brokenContinuousCount .zAxisCranked = 8 ∧
    continuousStabilizerDim .tiltedChiralCranked = 0 ∧
    brokenContinuousCount .tiltedChiralCranked = 8 := by
  refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

example (r : NuclearRegimeId) : continuousStabilizerDim r + brokenContinuousCount r = 8 :=
  broken_generator_conservation r

example : dimHCont ⟨1, 1, 2, 0, 0, 0, 0, false⟩ = 4 ∧
    dimQRadModes ⟨1, 1, 2, 0, 0, 0, 0, false⟩ = 4 ∧
    dimHCont ⟨1, 1, 2, 0, 0, 0, 0, false⟩ +
      dimQRadModes ⟨1, 1, 2, 0, 0, 0, 0, false⟩ = 8 := by
  refine ⟨?_, ?_,
    meanFieldConfig_broken_generator_conservation ⟨1, 1, 2, 0, 0, 0, 0, false⟩⟩ <;>
  · simp [dimHCont, dimQRadModes]

example : dimHCont ⟨1.0, 1.1, 2.0, 0, 0, 0, 0.35, true⟩ = 1 ∧
    dimQRadModes ⟨1.0, 1.1, 2.0, 0, 0, 0, 0.35, true⟩ = 7 ∧
    dimHCont ⟨1.0, 1.1, 2.0, 0, 0, 0, 0.35, true⟩ +
      dimQRadModes ⟨1.0, 1.1, 2.0, 0, 0, 0, 0.35, true⟩ = 8 ∧
    dimHCont ⟨0, 0, 0, 0, 0, 0, 0.35, true⟩ = 3 ∧
    dimQRadModes ⟨0, 0, 0, 0, 0, 0, 0.35, true⟩ = 5 := by
  refine ⟨?_, ?_,
    meanFieldConfig_broken_generator_conservation ⟨1.0, 1.1, 2.0, 0, 0, 0, 0.35, true⟩,
    ?_, ?_⟩
  · simp [dimHCont]; norm_num
  · simp [dimQRadModes]; norm_num
  · simp [dimHCont]; norm_num
  · simp [dimQRadModes]; norm_num

example : cmCollectiveMass 64 nl3TmrConstants = 64 * nl3TmrConstants.mN :=
  cmCollectiveMass_eq 64 nl3TmrConstants

example :
    let κ := (cmCollectiveMass 64 nl3TmrConstants)⁻¹
    tvGoldstoneBlock κ * tvGoldstoneBlock κ = 0 ∧
    IsDrazinInverse (tvGoldstoneBlock κ) 0 2 ∧
    IsDrazinInverse.complementaryProjection (tvGoldstoneBlock κ) 0 = 1 := by
  have h := cm_qrad_drazin_mode 64 (by norm_num) nl3TmrConstants
  exact ⟨h.1, h.2.1, h.2.2.2.1⟩

example :
    let eps := rmfSingleParticleEps nl3TmrConstants
    K_nambu4 eps 1.2 0 0 0.35 * R_zMat4 = R_zMat4 * K_nambu4 eps 1.2 0 0 0.35 ∧
    K_nambu4 eps 1.2 0.2 0.15 0.35 * R_zMat4 ≠ R_zMat4 * K_nambu4 eps 1.2 0.2 0.15 0.35 :=
  K_nambu4_z_cranked_vs_tilted_witness nl3TmrConstants 1.2 0.35 0.2 0.15 (Or.inl (by norm_num))

example : (∃ A B : Matrix (Fin 2) (Fin 2) ℝ, A * B ≠ B * A) ∧
    (∃ A B : Matrix (Fin 4) (Fin 4) ℝ, A * B ≠ B * A) :=
  ⟨level1_mat2_real_noncomm_witness, level1_mat4_real_noncomm_witness⟩

end Level1Acceptance

-- ============================================================================
-- Section 3: Level 2 Concrete Acceptance Checks (Gr(2,4), su(2,2), HFB, Onishi)
-- ============================================================================

section Level2Acceptance

private noncomputable def samplePointX : Matrix (Fin 2) (Fin 2) ℂ :=
  solder (realFourVectorToComplex (3, 3 / 2, -2, 3 / 4))

private noncomputable def sampleZ1 : Twistor4 :=
  (samplePointX *ᵥ ![1, 0], ![1, 0])

private noncomputable def sampleZ2 : Twistor4 :=
  (samplePointX *ᵥ ![0, 1], ![0, 1])

private lemma sampleZ_p23_eq_one :
    bivectorInfinityContraction (skewBivectorOfPair sampleZ1 sampleZ2) = 1 := by
  rw [← (p23_eq_half_infinity_contraction sampleZ1 sampleZ2).1]
  simp [sampleZ1, sampleZ2, twistorPairPlucker, twistorProjectiveVector, pluckerLine]

private lemma sampleZ_chart_hermitian :
    (chartMatrix (twistorPairPlucker sampleZ1 sampleZ2))ᴴ =
      chartMatrix (twistorPairPlucker sampleZ1 sampleZ2) := by
  have hcm : chartMatrix (twistorPairPlucker sampleZ1 sampleZ2) = samplePointX := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [chartMatrix, sampleZ1, sampleZ2, twistorPairPlucker,
        twistorProjectiveVector, pluckerLine]
  rw [hcm]
  exact solder_hermitian 3 (3 / 2) (-2) (3 / 4)

example :
    kleinQ (twistorPairPlucker sampleZ1 sampleZ2) = 0 ∧
    (twistorPairPlucker sampleZ1 sampleZ2).p23 ≠ 0 ∧
    (bruhatExpUpper4 (chartMatrix (twistorPairPlucker sampleZ1 sampleZ2)))ᴴ * twistorMetric4 *
      bruhatExpUpper4 (chartMatrix (twistorPairPlucker sampleZ1 sampleZ2)) = twistorMetric4 := by
  have h := gr24_finite_chart_pauli_minkowski_bridge sampleZ1 sampleZ2
    (by rw [sampleZ_p23_eq_one]; norm_num) sampleZ_chart_hermitian
  exact ⟨h.1, h.2.1, h.2.2.2.2⟩

-- Infinity-divisor witness: linearly dependent spinors yield p23 = 0
example :
    let Z1_inf : Twistor4 := (![1, 2], ![1, 0])
    let Z2_inf : Twistor4 := (![-1, 3], ![2, 0])
    bivectorInfinityContraction (skewBivectorOfPair Z1_inf Z2_inf) = 0 := by
  intro Z1_inf Z2_inf
  rw [← (p23_eq_half_infinity_contraction Z1_inf Z2_inf).1]
  simp [Z1_inf, Z2_inf, twistorPairPlucker, twistorProjectiveVector, pluckerLine]

-- Concrete su(2,2) 5-grading check
example (μ : Fin 4) :
    su22GradingH * palatiniSolderingBasis μ - palatiniSolderingBasis μ * su22GradingH =
      (2 : ℂ) • palatiniSolderingBasis μ ∧
    (palatiniSolderingBasis μ)ᴴ * twistorMetric4 +
      twistorMetric4 * palatiniSolderingBasis μ = 0 := by
  have h := su22_five_grading 0 0 0 0 0 0 (3, 3 / 2, -2, 3 / 4)
  exact ⟨h.2.1 μ, h.2.2.2.2.2.2.2.1 μ⟩

-- Concrete non-trivial O(4) reflection and U(4) unitary stabilizers
private def reflO4 : Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.diagonal ![1, -1, 1, 1]

private lemma reflO4_orth : reflO4 * reflO4ᵀ = 1 ∧ reflO4ᵀ * reflO4 = 1 := by
  constructor <;> ext i j <;> fin_cases i <;> fin_cases j <;>
    simp [reflO4, Matrix.mul_apply, Fin.sum_univ_four]

private noncomputable def diagU4 : Matrix (Fin 4) (Fin 4) ℂ :=
  Matrix.diagonal ![Complex.I, 1, -Complex.I, 1]

private lemma diagU4_unitary : diagU4 * diagU4ᴴ = 1 ∧ diagU4ᴴ * diagU4 = 1 := by
  constructor <;> ext i j <;> fin_cases i <;> fin_cases j <;>
    simp [diagU4, Matrix.mul_apply, Fin.sum_univ_four]

-- Non-zero 4×4 skew matrix Z_nz (pfaff4 Z_nz = 2 ≠ 0) testing Cartan quadric & Onishi outer square
private def skewZ4 : Matrix (Fin 4) (Fin 4) ℝ :=
  !![0, 1, 0, 0;
     -1, 0, 0, 0;
     0, 0, 0, 2;
     0, 0, -2, 0]

private lemma skewZ4_skew : skewZ4ᵀ = -skewZ4 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [skewZ4]

example :
    thoulessExteriorEven4 skewZ4 ∈ evenSubalgebra4 ∧
    pfaff4 skewZ4 = 2 ∧
    fockInner4 (thoulessExteriorEven4 skewZ4) (thoulessExteriorEven4 skewZ4) = 10 ∧
    (1 + skewZ4ᵀ * skewZ4).det = 100 ∧
    (1 + skewZ4ᵀ * skewZ4).det =
      (fockInner4 (thoulessExteriorEven4 skewZ4) (thoulessExteriorEven4 skewZ4)) ^ 2 := by
  have h := thouless_exterior_cartan_quadric_and_onishi_pfaffian skewZ4 skewZ4_skew
  have hpf : pfaff4 skewZ4 = 2 := by norm_num [pfaff4, skewZ4]
  have hfock : fockInner4 (thoulessExteriorEven4 skewZ4) (thoulessExteriorEven4 skewZ4) = 10 := by
    rw [(fockState4_thoulessExteriorEven4 skewZ4).2.2.2.2.2.2.2.2, hpf]
    norm_num [skewZ4]
  have hdet : (1 + skewZ4ᵀ * skewZ4).det = 100 := by
    rw [h.2.2.2, hfock]
    norm_num
  exact ⟨h.1, hpf, hfock, hdet, h.2.2.2⟩

-- Full unified two-level theorem & NL3+TMR separation concrete instantiation
example :
    (continuousStabilizerDim .triaxialStatic + brokenContinuousCount .triaxialStatic = 8 ∧
      IsHfbProjector (thoulessProjector (0 : Matrix (Fin 4) (Fin 4) ℝ) 1) ∧
      IsComplexHfbProjector (complexThoulessProjector (0 : Matrix (Fin 4) (Fin 4) ℂ) 1) ∧
      realOnDiagEmbed reflO4 * Matrix.fromBlocks (0 : Matrix (Fin 4) (Fin 4) ℝ) 0 0 1 *
        (realOnDiagEmbed reflO4)ᵀ = Matrix.fromBlocks 0 0 0 1 ∧
      complexUnDiagEmbed diagU4 * complexHfbVacuum 4 * (complexUnDiagEmbed diagU4)ᴴ =
        complexHfbVacuum 4) := by
  have hU := two_level_nuclear_spacetime_unified_theorem
    .triaxialStatic 64 (by norm_num) nl3TmrConstants 1.0 0.0 0.0 0.0
    sampleZ1 sampleZ2 (3, 3 / 2, -2, 3 / 4) (1, 0, 0, 0)
    0 0 1 1 0
    reflO4 0 1 reflO4_orth.1 reflO4_orth.2
    (by simp) (by simp) (by simp) (by simp)
    diagU4 0 1 diagU4_unitary.1 diagU4_unitary.2
    (by simp) (by simp) (by simp) (by simp)
  exact ⟨hU.1.1, hU.2.2.2.2.2.1, hU.2.2.2.2.2.2.2.1,
    hU.2.2.2.2.2.2.1, hU.2.2.2.2.2.2.2.2.1⟩

example :
    nl3TmrConstants ≠ altPositiveConstants ∧
    (extractTwoLevelModelStructure .triaxialStatic nl3TmrConstants
        (3, 3 / 2, -2, 3 / 4) 0 1 0 1 =
      extractTwoLevelModelStructure .triaxialStatic altPositiveConstants
        (3, 3 / 2, -2, 3 / 4) 0 1 0 1) ∧
    cmCollectiveMass 64 nl3TmrConstants ≠ cmCollectiveMass 64 altPositiveConstants := by
  have hsep := two_level_nl3_tmr_strict_separation 64 (by norm_num) 1.0 0.2 0.15 0.35
    (3, 3 / 2, -2, 3 / 4) 0 1 0 1
  exact ⟨hsep.1, hsep.2.2.2.1 .triaxialStatic nl3TmrConstants altPositiveConstants,
    (hsep.2.2.2.2 .triaxialStatic).1⟩

end Level2Acceptance

-- ============================================================================
-- Section 4: Flagship `#print axioms` Checks
-- ============================================================================

#print axioms InfoGeometry.Nuclear.TwoLevelLevel1NuclearCCWZ.broken_generator_conservation
#print axioms InfoGeometry.Nuclear.TwoLevelLevel1NuclearCCWZ.meanFieldConfig_broken_generator_conservation
#print axioms InfoGeometry.Nuclear.TwoLevelLevel1NuclearCCWZ.coset_manifold_decomposition
#print axioms InfoGeometry.Nuclear.TwoLevelLevel1NuclearCCWZ.cm_qrad_drazin_mode
#print axioms InfoGeometry.Nuclear.TwoLevelLevel1NuclearCCWZ.H_crank4_comm_Rz_iff
#print axioms InfoGeometry.Nuclear.TwoLevelLevel1NuclearCCWZ.K_nambu4_comm_Rz_iff
#print axioms InfoGeometry.PureMath.TwoLevelLevel2SpacetimeHfbBridge.p23_eq_half_infinity_contraction
#print axioms InfoGeometry.PureMath.TwoLevelLevel2SpacetimeHfbBridge.gr24_finite_chart_pauli_minkowski_bridge
#print axioms InfoGeometry.PureMath.TwoLevelLevel2SpacetimeHfbBridge.su22_infinitesimal_iff
#print axioms InfoGeometry.PureMath.TwoLevelLevel2SpacetimeHfbBridge.su22_five_grading
#print axioms InfoGeometry.PureMath.TwoLevelLevel2SpacetimeHfbBridge.realOnVacuumStabilizer
#print axioms InfoGeometry.PureMath.TwoLevelLevel2SpacetimeHfbBridge.complexUnVacuumStabilizer
#print axioms InfoGeometry.PureMath.TwoLevelLevel2SpacetimeHfbBridge.isComplexHfbProjector_thouless
#print axioms InfoGeometry.PureMath.TwoLevelLevel2SpacetimeHfbBridge.thouless_exterior_cartan_quadric_and_onishi_pfaffian
#print axioms InfoGeometry.Synthesis.TwoLevelNuclearSpacetimeSynthesis.two_level_nuclear_spacetime_unified_theorem
#print axioms InfoGeometry.Synthesis.TwoLevelNuclearSpacetimeSynthesis.two_level_nl3_tmr_strict_separation

end TwoLevelNuclearSpacetimeAcceptanceTests
