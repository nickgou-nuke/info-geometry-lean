/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import InfoGeometry.Synthesis.StabilizerSpacetimeFieldSelection
import InfoGeometry.Synthesis.StabilizerInternalOrbitSelection
import InfoGeometry.Nuclear.NuclearRegimeStabilizerHierarchy
import InfoGeometry.Synthesis.StabilizerFreeConstantSeparation
import Lean.Util.CollectAxioms
import Lean.Elab.Command

/-!
# Black-Box Acceptance & Kernel-Audit Tests: Stabilizer Selection (`H ⊂ G`)

Independent black-box acceptance checks, concrete operator/matrix instantiations, and
programmatic `Lean.collectAxioms` + `#print axioms` verification across all four new modules:
- `InfoGeometry.Synthesis.StabilizerSpacetimeFieldSelection`
- `InfoGeometry.Synthesis.StabilizerInternalOrbitSelection`
- `InfoGeometry.Nuclear.NuclearRegimeStabilizerHierarchy`
- `InfoGeometry.Synthesis.StabilizerFreeConstantSeparation`

Covers:
1. Programmatic `Lean.collectAxioms` audit (`> 0` declarations per module, 0 unsafe/partial,
   axioms `⊆ [propext, Classical.choice, Quot.sound]`) + `#print axioms` on capstone theorems.
2. R1 acceptance: massive Wigner `SU(2)` spin-0/1/2/1 Casimirs, Hermiticity, `su(2)` brackets,
   `effectiveSpin_spec`; massless `E(2)` helicity + gauge redundancy; `g_{2(2)}` parabolic `p_1`
   rank-2 square-zero translations vs `heis5`; `Cl(5,5)_C`/`Spin(10)` `S(U(3)_c × U(2)_L)`
   Witt split `W = W_c ⊕ W_w`, `16_+` charges, `C_2(su(3)_c) ∈ {0, 4/3}`, 5-anomaly cancellation;
   and `g_{2(2)}` norm orbits `N(x) ∈ {+1, -1, 0}`.
3. R2 acceptance: all six `ge64-model` nuclear regimes, Drazin `Q_rad` zero modes and inertias,
   `[H_z, R_z] = 0` vs `[H_tilt, R_z] ≠ 0`, active `(V_x, V_y, V_z)`, and Souriau `β`
   stabilizer `H_β`, `H_MF ∩ H_β`, `bkmMetric_psd`, and `charge_covariance_psd`.
4. R3 acceptance: `buildMeanFieldSystem d nl3TmrConstants` vs `altPositiveConstants`, distinct
   Walecka potentials with identical `StabilizerDeterminedStructure` across all 6 regimes,
   `ccwz_coset_couplings_invariant_under_stabilizer`, and `erlangen_stabilizer_selection_grand_theorem`.
5. Explicit T16 matrix non-commutativity witnesses across matrix carriers used in this file.
-/

set_option autoImplicit false

noncomputable section

namespace StabilizerSelectionSynthesisTests

open scoped BigOperators Matrix
open InfoGeometry.PureMath.WignerLittleGroupProjection
open InfoGeometry.PureMath.SplitG22WignerLittleGroups
open InfoGeometry.PureMath.GradedKillingRadicalPairing
open InfoGeometry.PureMath.G22OrbitsAndAssociativePlanes
open InfoGeometry.PureMath.G22CartanAndFiveGrading
open InfoGeometry.PureMath.Clifford55Clifford64BitwordAnomaly
open InfoGeometry.PureMath.Clifford55Split32PureSpinor
open InfoGeometry.Algebraic.GoldstoneThoulessValatinDrazin
open InfoGeometry.Canonical.OperatorPauliLubanskiLift
open InfoGeometry.Canonical.OperatorPauliLubanskiMassiveWigner
open InfoGeometry.Canonical.SouriauMassieuHessianBridge
open InfoGeometry.Nuclear.DiracWaleckaMeanFieldCarrier
open InfoGeometry.Nuclear.RelativisticNambuPeirceKreinRHB
open InfoGeometry.Nuclear.TriaxialPRMRealD2Bridge
open InfoGeometry.Physics.ChiralTiltedAxisCranking
open InfoGeometry.Thermodynamics.SouriauNuclearThermodynamicsKernel
open InfoGeometry.Synthesis.ErlangenNuclearSpacetimeBridge
open InfoGeometry.Clifford.DiracPauliGamma
open InfoGeometry.Synthesis.StabilizerSpacetimeFieldSelection
open InfoGeometry.Synthesis.StabilizerInternalOrbitSelection
open InfoGeometry.Nuclear.NuclearRegimeStabilizerHierarchy
open InfoGeometry.Synthesis.StabilizerFreeConstantSeparation
open InfoGeometry.Optics.CircularPolarizationSuperconnectionBridge
open InfoGeometry.Exceptional.SplitOctonionG2FiveGrading
open InfoGeometry.PureMath.Osp132Pin55EmbeddingBridge

-- ============================================================================
-- Section 1: Programmatic Module-Wide `Lean.collectAxioms` & Safety Audit
-- ============================================================================

section ModuleAxiomAudit

open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let targets : Array Name := #[
    `InfoGeometry.Synthesis.StabilizerSpacetimeFieldSelection,
    `InfoGeometry.Synthesis.StabilizerInternalOrbitSelection,
    `InfoGeometry.Nuclear.NuclearRegimeStabilizerHierarchy,
    `InfoGeometry.Synthesis.StabilizerFreeConstantSeparation
  ]
  for target in targets do
    unless env.header.moduleNames.contains target do
      throwError "Required module not imported: {target}"
  let allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]
  let mut totalDecls : Nat := 0
  let mut ownerCounts : NameMap Nat := {}
  let mut allAxioms : Array Name := #[]
  for (name, info) in env.constants do
    let some idx := env.getModuleIdxFor? name | continue
    let owner := env.header.moduleNames[idx.toNat]!
    if !targets.contains owner then continue
    let isCtorIdxImpl := !info.isAxiom && match name with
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
    totalDecls := totalDecls + 1
    ownerCounts := ownerCounts.insert owner ((ownerCounts.find? owner).getD 0 + 1)
  for target in targets do
    let c := (ownerCounts.find? target).getD 0
    if c == 0 then
      throwError "Zero declarations audited in module: {target}"
    IO.println s!"AUDIT_MODULE|{target}|{c}"
  if totalDecls == 0 then
    throwError "Zero declarations audited across target modules"
  logInfo m!"STABILIZER_SELECTION_AUDIT_COUNT: {totalDecls}"
  logInfo m!"STABILIZER_SELECTION_AUDIT_AXIOMS: {allAxioms.qsort Name.lt}"

#print axioms InfoGeometry.Synthesis.StabilizerSpacetimeFieldSelection.massive_wigner_little_group_unification
#print axioms InfoGeometry.Synthesis.StabilizerSpacetimeFieldSelection.massless_gauge_redundancy
#print axioms InfoGeometry.Synthesis.StabilizerSpacetimeFieldSelection.g22_parabolic_p1_vs_heisenberg_separation
#print axioms InfoGeometry.Synthesis.StabilizerInternalOrbitSelection.witt_split_stabilizer_conservation
#print axioms InfoGeometry.Synthesis.StabilizerInternalOrbitSelection.sixteen_plus_charge_and_casimir_selection
#print axioms InfoGeometry.Synthesis.StabilizerInternalOrbitSelection.g22_orbit_stabilizer_selection
#print axioms InfoGeometry.Nuclear.NuclearRegimeStabilizerHierarchy.regime_stabilizer_strict_chain
#print axioms InfoGeometry.Nuclear.NuclearRegimeStabilizerHierarchy.six_nuclear_regimes_verified
#print axioms InfoGeometry.Nuclear.NuclearRegimeStabilizerHierarchy.souriau_beta_stabilizer_classification
#print axioms InfoGeometry.Nuclear.NuclearRegimeStabilizerHierarchy.joint_stabilizer_table_all_regimes
#print axioms InfoGeometry.Nuclear.NuclearRegimeStabilizerHierarchy.souriau_symmetry_adapted_block_theorem
#print axioms InfoGeometry.Synthesis.StabilizerFreeConstantSeparation.extract_build_eq_predicted
#print axioms InfoGeometry.Synthesis.StabilizerFreeConstantSeparation.stabilizer_fixes_structure_for_any_scalar_constants
#print axioms InfoGeometry.Synthesis.StabilizerFreeConstantSeparation.scalar_constants_independent_of_stabilizer
#print axioms InfoGeometry.Synthesis.StabilizerFreeConstantSeparation.ccwz_coset_couplings_invariant_under_stabilizer
#print axioms InfoGeometry.Synthesis.StabilizerFreeConstantSeparation.erlangen_stabilizer_selection_grand_theorem

end ModuleAxiomAudit

-- ============================================================================
-- Section 2: T16 Matrix Non-Commutativity Witnesses for Test Carriers
-- ============================================================================

section MatrixNoncommWitnesses

theorem test_mat2_real_noncomm :
    ∃ A B : Matrix (Fin 2) (Fin 2) ℝ, A * B ≠ B * A :=
  InfoGeometry.PureMath.WignerLittleGroupProjection.mat2_real_noncomm

theorem test_mat2_complex_noncomm :
    ∃ A B : Matrix (Fin 2) (Fin 2) ℂ, A * B ≠ B * A :=
  InfoGeometry.PureMath.WignerLittleGroupProjection.mat2_complex_noncomm

theorem test_mat3_real_noncomm :
    ∃ A B : Matrix (Fin 3) (Fin 3) ℝ, A * B ≠ B * A :=
  InfoGeometry.PureMath.WignerLittleGroupProjection.mat3_real_noncomm

theorem test_mat3_complex_noncomm :
    ∃ A B : Matrix (Fin 3) (Fin 3) ℂ, A * B ≠ B * A :=
  ⟨spin1Spatial 0, spin1Spatial 1, spin1_spatial_noncomm⟩

theorem test_mat4_real_noncomm :
    ∃ A B : Matrix (Fin 4) (Fin 4) ℝ, A * B ≠ B * A :=
  InfoGeometry.PureMath.WignerLittleGroupProjection.mat4_real_noncomm

theorem test_mat4_complex_noncomm :
    ∃ A B : Matrix (Fin 4) (Fin 4) ℂ, A * B ≠ B * A :=
  matrix4_complex_noncomm_witness

theorem test_mat5_int_noncomm :
    ∃ A B : Matrix (Fin 5) (Fin 5) ℤ, A * B ≠ B * A :=
  InfoGeometry.PureMath.GradedKillingRadicalPairing.mat5_int_noncomm

theorem test_mat5_complex_noncomm :
    ∃ A B : Matrix (Fin 5) (Fin 5) ℂ, A * B ≠ B * A :=
  internal_orbit_matrix_noncomm_witnesses.2.1

theorem test_mat7_int_noncomm :
    ∃ A B : Matrix (Fin 7) (Fin 7) ℤ, A * B ≠ B * A :=
  mat7_noncomm

theorem test_mat7_rat_noncomm :
    ∃ A B : Matrix (Fin 7) (Fin 7) ℚ, A * B ≠ B * A :=
  mat7_rat_noncomm

theorem test_mat32_real_noncomm :
    ∃ A B : Matrix (Fin (2 * 16)) (Fin (2 * 16)) ℝ, A * B ≠ B * A :=
  ⟨InfoGeometry.PureMath.Osp132Pin55EmbeddingBridge.witnessA32,
    InfoGeometry.PureMath.Osp132Pin55EmbeddingBridge.witnessB32,
    InfoGeometry.PureMath.Osp132Pin55EmbeddingBridge.mat32_real_noncomm⟩

end MatrixNoncommWitnesses

-- ============================================================================
-- Section 3: R1 Black-Box Acceptance Tests (Wigner & Internal Stabilizers)
-- ============================================================================

section R1Acceptance

private def testAbelianE2Vec1 : ParamBracketVec 0 := ⟨![1, 0, 0]⟩
private def testAbelianE2Vec2 : ParamBracketVec 0 := ⟨![0, 1, 0]⟩

private lemma test_abelian_e2_vec1_mem : testAbelianE2Vec1 ∈ abelianPlaneIdeal := by
  simp [abelianPlaneIdeal, testAbelianE2Vec1]

private lemma test_abelian_e2_vec2_mem : testAbelianE2Vec2 ∈ abelianPlaneIdeal := by
  simp [abelianPlaneIdeal, testAbelianE2Vec2]

private lemma spin_half_spatial_hermitian (i : Fin 3) :
    (spinSpatial i)ᴴ = spinSpatial i := by
  fin_cases i <;>
    ext a b <;> fin_cases a <;> fin_cases b <;>
    simp [spinSpatial,
      InfoGeometry.Canonical.OperatorZornSpinCasimirLift.spinX,
      InfoGeometry.Canonical.OperatorZornSpinCasimirLift.spinY,
      InfoGeometry.Canonical.OperatorZornSpinCasimirLift.spinZ,
      InfoGeometry.Quantum.PauliSoldering.σ1,
      InfoGeometry.Quantum.PauliSoldering.σ2,
      InfoGeometry.Quantum.PauliSoldering.σ3,
      Matrix.conjTranspose_apply]

/-- R1a massive Wigner `SU(2)` acceptance: spin-0 (`σ`), spin-1/2 (`p, n`), spin-1 (`ω, ρ`)
    Hermiticity, `su(2)` brackets, Casimirs (`0`, `-3/4 m²`, `-2 m²`), and `effectiveSpin_spec`. -/
theorem r1a_massive_wigner_su2_acceptance (m : ℝ) :
    ((∀ i : Fin 3, (spin0Spatial i)ᴴ = spin0Spatial i) ∧
      (∀ i : Fin 3, (spinSpatial i)ᴴ = spinSpatial i) ∧
      (∀ i : Fin 3, (spin1Spatial i)ᴴ = spin1Spatial i)) ∧
    ((∀ i j : Fin 3,
        massiveWSpin0 (m : ℂ) i * massiveWSpin0 (m : ℂ) j -
          massiveWSpin0 (m : ℂ) j * massiveWSpin0 (m : ℂ) i =
        (Complex.I * (m : ℂ)) •
          (∑ k : Fin 3, epsilon3 i j k • massiveWSpin0 (m : ℂ) k)) ∧
      (∀ i j : Fin 3,
        massiveW (m : ℂ) i * massiveW (m : ℂ) j -
          massiveW (m : ℂ) j * massiveW (m : ℂ) i =
        (Complex.I * (m : ℂ)) •
          (∑ k : Fin 3, epsilon3 i j k • massiveW (m : ℂ) k)) ∧
      (∀ i j : Fin 3,
        massiveWSpin1 (m : ℂ) i * massiveWSpin1 (m : ℂ) j -
          massiveWSpin1 (m : ℂ) j * massiveWSpin1 (m : ℂ) i =
        (Complex.I * (m : ℂ)) •
          (∑ k : Fin 3, epsilon3 i j k • massiveWSpin1 (m : ℂ) k))) ∧
    (massiveWSpin0Sq (m : ℂ) = (0 : ℂ) • (1 : Matrix (Fin 1) (Fin 1) ℂ) ∧
      pauliLubanskiSq (massiveRestMomentum (m : ℂ)) =
        (-(3 / 4 : ℂ) * (m : ℂ) ^ 2) • (1 : InfoGeometry.Algebra.FiniteSpin.Mat2C) ∧
      massiveWSpin1Sq (m : ℂ) =
        (-(2 : ℂ) * (m : ℂ) ^ 2) • (1 : Matrix (Fin 3) (Fin 3) ℂ)) ∧
    (massiveFieldDim .sigmaScalar = 1 ∧
      massiveFieldDim .diracNucleon = 2 ∧
      massiveFieldDim .vectorMeson = 3) ∧
    (∀ f : MassiveMesonNucleonField,
      effectiveSpin (massiveFieldCasimirCoeff f) = massiveFieldSpin f ∧
        (∀ s : ℝ, 0 ≤ s → s * (s + 1) = massiveFieldCasimirCoeff f →
          s = massiveFieldSpin f)) ∧
    (Nonempty (ParamBracketVec 1 ≃ₗ⁅ℝ⁆ LieAlgebra.Orthogonal.so (Fin 3) ℝ)) := by
  have huni := massive_wigner_little_group_unification m 0.3 0.7 1.1 1 one_ne_zero
  exact ⟨⟨spin0_spatial_hermitian, spin_half_spatial_hermitian, spin1_spatial_hermitian⟩,
    ⟨massive_w_spin0_su2 (m : ℂ), massive_pauliLubanski_su2 (m : ℂ),
      massive_w_spin1_su2 (m : ℂ)⟩,
    ⟨massive_w_spin0_sq (m : ℂ), massive_pauliLubanski_sq (m : ℂ),
      massive_w_spin1_sq (m : ℂ)⟩,
    ⟨rfl, rfl, rfl⟩,
    massive_field_effective_spin_unique,
    huni.1⟩

/-- R1a massless `E(2)` helicity + gauge redundancy and `g_{2(2)}` parabolic `p_1`
    rank-2 square-zero translations vs `heis5` contact parabolic acceptance. -/
theorem r1a_massless_e2_and_p1_parabolic_acceptance (E t₁ t₂ : ℂ)
    (C L M N : Matrix (Fin 2) (Fin 2) ℝ) :
    (Nonempty (ParamBracketVec 0 ≃ₗ⁅ℝ⁆
        AbelianPlane2 ⋊⁅rotActionOnPlane⁆ LieAlgebra.Orthogonal.so (Fin 2) ℝ) ∧
      ⁅testAbelianE2Vec1, testAbelianE2Vec2⁆ = 0 ∧
      (Matrix.fromBlocks (0 : Matrix (Fin 2) (Fin 2) ℝ) (0 : Matrix (Fin 2) (Fin 2) ℝ) C
        (0 : Matrix (Fin 2) (Fin 2) ℝ) *
        Matrix.fromBlocks L (0 : Matrix (Fin 2) (Fin 2) ℝ) M N).trace = 0 ∧
      killingMat euc2Ad = Matrix.diagonal ![-2, 0, 0] ∧
      massCasimir (nullZMomentum E) = 0 ∧
      pauliLubanskiSq (nullZMomentum E) = 0 ∧
      nullZGaugeShiftL E t₁ t₂ * circularPlus = 0 ∧
      nullZGaugeShiftR E t₁ t₂ * circularMinus = 0 ∧
      pauliLubanskiComponent (nullZMomentum E) 0 * circularPlus =
        ((2 : ℂ)⁻¹ * momentumComponent (nullZMomentum E) 0) • circularPlus ∧
      rightPauliLubanskiComponent (nullZMomentum E) 0 * circularMinus =
        (-(2 : ℂ)⁻¹ * momentumComponent (nullZMomentum E) 0) • circularMinus) ∧
    (euc2Gen 1 * euc2Gen 1 = 0 ∧
      euc2Gen 2 * euc2Gen 2 = 0 ∧
      euc2Gen 1 * euc2Gen 2 = 0 ∧
      euc2Gen 2 * euc2Gen 1 = 0 ∧
      (toMat7Q (euc2Gen 1)).rank = 2 ∧
      (toMat7Q (euc2Gen 2)).rank = 2 ∧
      (∀ a : Fin 3, euc2Gen a *ᵥ e1SubE4 = 0) ∧
      (n5Ad 3 = 0 ∧ n5Ad 4 = 0 ∧ n5Ad 0 * n5Ad 1 ≠ 0) ∧
      Module.finrank ℝ (LinearMap.ker (evProjMap imNull0)) = 9 ∧
      Module.finrank ℝ (LinearMap.range (evProjMap imNull0)) = 5 ∧
      (¬ ∃ (R T₁ T₂ : Der),
        R ∈ gradeSpace 0 ∧
        T₁ ∈ gradeSpace 1 ⊔ gradeSpace 2 ∧
        T₂ ∈ gradeSpace 1 ⊔ gradeSpace 2 ∧
        LinearIndependent ℝ ![T₁, T₂] ∧
        ⁅R, T₁⁆ = T₂ ∧ ⁅R, T₂⁆ = -T₁ ∧ ⁅T₁, T₂⁆ = 0)) := by
  rcases massless_gauge_redundancy E t₁ t₂ ![1, 0, 0] ![0, 1, 0]
    testAbelianE2Vec1 testAbelianE2Vec2 test_abelian_e2_vec1_mem test_abelian_e2_vec2_mem
    C L M N with
    ⟨hsemi, hab, _, htr0, hk, ⟨hmc, hplsq⟩, ⟨hgl, hgr, _⟩, hhel⟩
  rcases g22_parabolic_p1_vs_heisenberg_separation with
    ⟨⟨hker, hrng, _⟩, ⟨hn5_3, hn5_4, hn5_ne, _⟩, ⟨_, _, hsq, hrk, he1, _⟩, ⟨_, _, hnogo⟩⟩
  exact ⟨⟨hsemi, hab, htr0, hk, hmc, hplsq, hgl, hgr, (hhel 0).1, (hhel 0).2⟩,
    ⟨hsq.1, hsq.2.1, hsq.2.2.1, hsq.2.2.2, hrk.1, hrk.2, he1,
      ⟨hn5_3, hn5_4, hn5_ne⟩, hker, hrng, hnogo⟩⟩

private def testSu3Mat : Matrix (Fin 3) (Fin 3) ℂ :=
  !![Complex.I, 0, 0; 0, -Complex.I, 0; 0, 0, 0]

private def testSu2Mat : Matrix (Fin 2) (Fin 2) ℂ :=
  !![0, 1; -1, 0]

private def testSmGen :
    InfoGeometry.Orthogonal.O55WittLeviAndCompactSubalgebras.suLieSubalgebra 3 ×
      InfoGeometry.Orthogonal.O55WittLeviAndCompactSubalgebras.suLieSubalgebra 2 × ℝ :=
  (⟨testSu3Mat,
      by
        refine ⟨?_, ?_⟩
        · ext i j; fin_cases i <;> fin_cases j <;> simp [testSu3Mat, Matrix.conjTranspose_apply]
        · simp [testSu3Mat, Matrix.trace, Fin.sum_univ_three]⟩,
    ⟨testSu2Mat,
      by
        refine ⟨?_, ?_⟩
        · ext i j; fin_cases i <;> fin_cases j <;> simp [testSu2Mat, Matrix.conjTranspose_apply]
        · simp [testSu2Mat, Matrix.trace, Fin.sum_univ_two]⟩,
    1)

/-- R1b internal stabilizer acceptance: `S(U(3)_c × U(2)_L)` Witt split `W = W_c ⊕ W_w`,
    `16_+` charges, `C_2(su(3)_c) ∈ {0, 4/3}`, 5-anomaly cancellation, and `g_{2(2)}` norm orbits. -/
theorem r1b_internal_stabilizer_and_g2_orbits_acceptance :
    (smInternalSpinorRep testSmGen * wittColorNumberC =
        wittColorNumberC * smInternalSpinorRep testSmGen ∧
      smInternalSpinorRep testSmGen * wittWeakNumberC =
        wittWeakNumberC * smInternalSpinorRep testSmGen ∧
      smInternalSpinorRep testSmGen * pPlusC = pPlusC * smInternalSpinorRep testSmGen ∧
      smInternalSpinorRep testSmGen * hyperOpC = hyperOpC * smInternalSpinorRep testSmGen ∧
      smInternalSpinorRep testSmGen * sector11C = sector11C * smInternalSpinorRep testSmGen) ∧
    (pPlusC.trace = 16 ∧
      sector00C.trace = 1 ∧ sector20C.trace = 3 ∧ sector11C.trace = 6 ∧
      sector02C.trace = 1 ∧ sector31C.trace = 2 ∧ sector22C.trace = 3) ∧
    (hyperOpC * sector00C = 0 ∧
      hyperOpC * sector20C = (-(2 / 3 : ℂ)) • sector20C ∧
      hyperOpC * sector11C = (1 / 6 : ℂ) • sector11C ∧
      hyperOpC * sector02C = (1 : ℂ) • sector02C ∧
      hyperOpC * sector31C = (-(1 / 2 : ℂ)) • sector31C ∧
      hyperOpC * sector22C = (1 / 3 : ℂ) • sector22C) ∧
    (emChargeOpC * (sector11C * isoPlusC) = (2 / 3 : ℂ) • (sector11C * isoPlusC) ∧
      emChargeOpC * (sector11C * isoMinusC) = (-(1 / 3 : ℂ)) • (sector11C * isoMinusC) ∧
      emChargeOpC * (sector31C * isoMinusC) = (-(1 : ℂ)) • (sector31C * isoMinusC)) ∧
    (colorSU3CasimirC * sector00C = 0 ∧
      colorSU3CasimirC * sector02C = 0 ∧
      colorSU3CasimirC * sector31C = 0 ∧
      colorSU3CasimirC * sector20C = (4 / 3 : ℂ) • sector20C ∧
      colorSU3CasimirC * sector11C = (4 / 3 : ℂ) • sector11C ∧
      colorSU3CasimirC * sector22C = (4 / 3 : ℂ) • sector22C) ∧
    ((pPlusC * hyperOpC).trace = 0 ∧
      (pPlusC * (hyperOpC * hyperOpC * hyperOpC)).trace = 0 ∧
      ((sector20C + sector11C + sector22C) * hyperOpC).trace = 0 ∧
      ((sector11C + sector31C) * hyperOpC).trace = 0 ∧
      ∑ s ∈ evenBitwords, block3Cubic s = 0) ∧
    (Nonempty (stabDer imE1.1 ≃ₗ⁅ℝ⁆ su21Subalgebra) ∧
      splitG2StabilizerDim .posNorm = 8 ∧
      Nonempty (stabDer imE4.1 ≃ₗ⁅ℝ⁆ Sl3) ∧
      splitG2StabilizerDim .negNorm = 8 ∧
      Module.finrank ℝ (LinearMap.ker (evProjMap imNull0)) = 9 ∧
      splitG2StabilizerDim .nullRay = 9 ∧
      (∀ k : SplitG2OrbitKind, splitG2StabilizerDim k + splitG2OrbitCodim k = 14)) := by
  have hw := witt_split_stabilizer_conservation testSmGen
  have h16 := sixteen_plus_charge_and_casimir_selection
  have hg2 := g22_orbit_stabilizer_selection
  refine ⟨⟨hw.1, hw.2.1, hw.2.2.2.2.2.2.2.2.1, hw.2.2.2.2.2.2.2.2.2.2.2, hw.2.2.2.2.1⟩,
    ⟨h16.2.1.2.2.2.2.2.2, h16.2.1.1, h16.2.1.2.1, h16.2.1.2.2.1,
      h16.2.1.2.2.2.1, h16.2.1.2.2.2.2.1, h16.2.1.2.2.2.2.2.1⟩,
    ⟨?_, h16.2.2.1.2.1, h16.2.2.1.2.2.1, h16.2.2.1.2.2.2.1,
      h16.2.2.1.2.2.2.2.1, h16.2.2.1.2.2.2.2.2⟩,
    ⟨h16.2.2.2.1.2.2.1, h16.2.2.2.1.2.2.2.1, h16.2.2.2.1.2.2.2.2.2.2.1⟩,
    h16.2.2.2.2.2.1,
    h16.2.2.2.2.2.2,
    ⟨hg2.2.1.2.1, rfl, hg2.2.2.1.2.1, rfl, hg2.2.2.2.1.2.2.1, rfl, hg2.2.2.2.2⟩⟩
  simpa using h16.2.2.1.1

end R1Acceptance

-- ============================================================================
-- Section 4: R2 Black-Box Acceptance Tests (6 Nuclear Regimes & Souriau H_β)
-- ============================================================================

section R2Acceptance

private def testNuclearEnsemble : NuclearEnsemble (Fin 2) where
  charge
    | 0 => ⟨0, 0, 0, 1, 32, 32⟩
    | 1 => ⟨2.5, 0, 0, 2, 32, 34⟩
  logMultiplicity
    | 0 => 0
    | 1 => 0.4

private def testBkmKSpec : Fin 2 → ℝ := ![0, 1]

private def testBkmW : Fin 2 → Fin 2 → ℝ := ![![1, 0.2], ![0.2, 1]]

private lemma test_bkm_w_nonneg (i j : Fin 2) : 0 ≤ testBkmW i j := by
  fin_cases i <;> fin_cases j <;> norm_num [testBkmW]

private def testBkmObs : Fin 2 → Fin 2 → Fin 2 → ℝ
  | 0 => ![![1, 0], ![0, -1]]
  | 1 => ![![0, 1], ![1, 0]]

/-- R2 nuclear stabilizer hierarchy acceptance across all 6 `ge64-model` regimes:
    stabilizer counts `(8, 7, 4, 3, 2, 1)`, Goldstone counts `(3, 4, 7, 8, 8, 8)`,
    `Q_rad` zero modes & Thouless–Valatin inertias, `[H_z, R_z] = 0` vs `[H_tilt, R_z] ≠ 0`,
    active `(V_x, V_y, V_z)`, Souriau `H_β`, `H_MF ∩ H_β`, `bkmMetric_psd`, and
    `charge_covariance_psd`. -/
theorem r2_six_regimes_and_souriau_acceptance :
    (survivingGeneratorCount .doublyMagicSpherical = 8 ∧
      survivingGeneratorCount .semiMagicSuperfluid = 7 ∧
      survivingGeneratorCount .axialDeformed = 4 ∧
      survivingGeneratorCount .triaxialStatic = 3 ∧
      survivingGeneratorCount .zAxisCranked = 2 ∧
      survivingGeneratorCount .tiltedChiralCranked = 1) ∧
    (brokenContinuousCount .doublyMagicSpherical = 3 ∧
      brokenContinuousCount .semiMagicSuperfluid = 4 ∧
      brokenContinuousCount .axialDeformed = 7 ∧
      brokenContinuousCount .triaxialStatic = 8 ∧
      brokenContinuousCount .zAxisCranked = 8 ∧
      brokenContinuousCount .tiltedChiralCranked = 8) ∧
    (∀ r : NuclearRegimeId, ∀ k : Fin 9, k.val < brokenContinuousCount r →
      let S := (canonicalRegimeSpec r).symplecticOperator
      let q := goldstoneBasisVec k
      let u := crankingPartnerVec (canonicalDrazinB r) k
      S.M q = 0 ∧ S.M u = q ∧ S.Qrad q = q ∧ S.Qrad u = u ∧
      0 < S.ω q u) ∧
    ((canonicalRegimeSpec .doublyMagicSpherical).deltaP = 0 ∧
      (canonicalRegimeSpec .doublyMagicSpherical).deltaN = 0 ∧
      (canonicalRegimeSpec .semiMagicSuperfluid).deltaP = 0 ∧
      (canonicalRegimeSpec .semiMagicSuperfluid).deltaN ≠ 0 ∧
      (canonicalRegimeSpec .axialDeformed).rotationalInertias 0 =
        (canonicalRegimeSpec .axialDeformed).rotationalInertias 1 ∧
      (canonicalRegimeSpec .axialDeformed).rotationalInertias 2 = 0 ∧
      0 < (canonicalRegimeSpec .triaxialStatic).rotationalInertias 0 ∧
      0 < (canonicalRegimeSpec .triaxialStatic).rotationalInertias 1 ∧
      0 < (canonicalRegimeSpec .triaxialStatic).rotationalInertias 2) ∧
    ((canonicalRegimeSpec .zAxisCranked).potential.vectorSpace 0 = 0 ∧
      (canonicalRegimeSpec .zAxisCranked).potential.vectorSpace 1 = 0 ∧
      (canonicalRegimeSpec .zAxisCranked).potential.vectorSpace 2 ≠ 0 ∧
      tiltedRouthian (canonicalRegimeSpec .zAxisCranked).hfbBase pauliSpin2
          (canonicalRegimeSpec .zAxisCranked).omega * sigRzNambu4 =
        sigRzNambu4 * tiltedRouthian (canonicalRegimeSpec .zAxisCranked).hfbBase pauliSpin2
          (canonicalRegimeSpec .zAxisCranked).omega ∧
      (canonicalRegimeSpec .tiltedChiralCranked).potential.vectorSpace 0 ≠ 0 ∧
      (canonicalRegimeSpec .tiltedChiralCranked).potential.vectorSpace 1 ≠ 0 ∧
      (canonicalRegimeSpec .tiltedChiralCranked).potential.vectorSpace 2 ≠ 0 ∧
      tiltedRouthian (canonicalRegimeSpec .tiltedChiralCranked).hfbBase pauliSpin2
          (canonicalRegimeSpec .tiltedChiralCranked).omega * sigRzNambu4 ≠
        sigRzNambu4 * tiltedRouthian (canonicalRegimeSpec .tiltedChiralCranked).hfbBase pauliSpin2
          (canonicalRegimeSpec .tiltedChiralCranked).omega) ∧
    ((∀ g, jointStabilizer .zAxisCranked (canonicalThermalControls .zAxisCranked) g ↔
        g = .parityP ∨ g = .sigRz) ∧
      (∀ g, jointStabilizer .tiltedChiralCranked
          (canonicalThermalControls .tiltedChiralCranked) g ↔ g = .parityP) ∧
      (0 ≤ ∑ p : Fin 2, ∑ q : Fin 2,
          (![1, -2] : Fin 2 → ℝ) p * bkmMetric testBkmW testBkmObs p q * (![1, -2] : Fin 2 → ℝ) q) ∧
      (let t := canonicalThermalControls .zAxisCranked
       let spec := ensembleToTwoChargeSpectrum testNuclearEnsemble t
       let θp := t.beta * t.muProton
       let θn := t.beta * t.muNeutron
       0 ≤ (1 : ℝ) ^ 2 * gibbsVar spec θp θn spec.charge1 +
           2 * (1 : ℝ) * (-1 : ℝ) * gibbsCov spec θp θn spec.charge1 spec.charge2 +
           (-1 : ℝ) ^ 2 * gibbsVar spec θp θn spec.charge2)) := by
  have hsix := six_nuclear_regimes_verified
  have hj := joint_stabilizer_table_all_regimes
  have hgold : ∀ r : NuclearRegimeId, ∀ k : Fin 9, k.val < brokenContinuousCount r →
      let S := (canonicalRegimeSpec r).symplecticOperator
      let q := goldstoneBasisVec k
      let u := crankingPartnerVec (canonicalDrazinB r) k
      S.M q = 0 ∧ S.M u = q ∧ S.Qrad q = q ∧ S.Qrad u = u ∧ 0 < S.ω q u := by
    intro r k hk
    have ha : canonicalDrazinA r k = 0 := by simp [canonicalDrazinA, hk]
    have hg := block_symplectic_drazin_goldstone_partner
      (canonicalDrazinA r) (canonicalDrazinB r) (canonical_drazin_b_ne_zero r) k ha
    have hpos : 0 < (canonicalDrazinB r k)⁻¹ := by
      rw [inv_pos]
      unfold canonicalDrazinB
      simp only [hk, ↓reduceIte]
      cases r <;> fin_cases k <;> norm_num
    exact ⟨hg.1, hg.2.1, hg.2.2.1, hg.2.2.2.2.2.1, by simpa [canonicalRegimeSpec, hg.2.2.2.2.2.2.2.2] using hpos⟩
  have hsym := souriau_symmetry_adapted_block_theorem testBkmKSpec testBkmW testBkmObs
    test_bkm_w_nonneg ![1, -2] testNuclearEnsemble (canonicalThermalControls .zAxisCranked)
    ![1, 0, 0, 0, 0, 0] 1 (-1) .zAxisCranked
  exact ⟨regime_stabilizer_counts,
    ⟨regime_goldstone_mode_counts.1.1, regime_goldstone_mode_counts.2.1.1,
      regime_goldstone_mode_counts.2.2.1.1, regime_goldstone_mode_counts.2.2.2.1.1,
      regime_goldstone_mode_counts.2.2.2.2.1.1, regime_goldstone_mode_counts.2.2.2.2.2.1⟩,
    hgold,
    ⟨hsix.1.2.1, hsix.1.2.2.1, hsix.2.1.2.1, hsix.2.1.2.2.1,
      hsix.2.2.1.2.2.1, hsix.2.2.1.2.2.2.2.1,
      hsix.2.2.2.1.2.2.2.1, hsix.2.2.2.1.2.2.2.2.1, hsix.2.2.2.1.2.2.2.2.2⟩,
    ⟨hsix.2.2.2.2.1.2.2.2.1, hsix.2.2.2.2.1.2.2.2.2.1, hsix.2.2.2.2.1.2.2.2.2.2.1,
      hsix.2.2.2.2.1.2.2.2.2.2.2.2,
      hsix.2.2.2.2.2.2.2.1, hsix.2.2.2.2.2.2.2.2.1, hsix.2.2.2.2.2.2.2.2.2.1,
      hsix.2.2.2.2.2.2.2.2.2.2.2⟩,
    ⟨hj.2.2.2.2.1, hj.2.2.2.2.2, hsym.1.1, hsym.2.1.2.1⟩⟩

end R2Acceptance

-- ============================================================================
-- Section 5: R3 Black-Box Acceptance Tests (Constant Separation & Grand Capstone)
-- ============================================================================

section R3Acceptance

private def testProjIdem : Matrix (Fin 2) (Fin 2) ℝ := !![1, 0; 0, 0]
private def testCoreMd : Matrix (Fin 2) (Fin 2) ℝ := !![2, 0; 0, 0]
private def testVielbeinF : Matrix (Fin 2) (Fin 2) ℝ := !![3, 0; 0, 5]
private def testVielbeinG : Matrix (Fin 2) (Fin 2) ℝ := !![7, 0; 0, 11]

private lemma test_proj_idem_sq : testProjIdem * testProjIdem = testProjIdem := by
  ext i j; fin_cases i <;> fin_cases j <;> norm_num [testProjIdem, Matrix.mul_apply]

private lemma test_proj_mul_core : testProjIdem * testCoreMd = testCoreMd := by
  ext i j; fin_cases i <;> fin_cases j <;> norm_num [testProjIdem, testCoreMd, Matrix.mul_apply]

private lemma test_core_mul_proj : testCoreMd * testProjIdem = testCoreMd := by
  ext i j; fin_cases i <;> fin_cases j <;> norm_num [testProjIdem, testCoreMd, Matrix.mul_apply]

private lemma test_vielbein_comm : testVielbeinF * testProjIdem = testProjIdem * testVielbeinF := by
  ext i j; fin_cases i <;> fin_cases j <;> norm_num [testVielbeinF, testProjIdem, Matrix.mul_apply]

private lemma test_hfb_uv_id_col :
    (1 : Matrix (Fin 2) (Fin 2) ℝ).transpose * 1 + (0 : Matrix (Fin 2) (Fin 2) ℝ).transpose * 0 =
      1 := by
  simp

private lemma test_hfb_uv_id_row :
    (1 : Matrix (Fin 2) (Fin 2) ℝ) * (1 : Matrix (Fin 2) (Fin 2) ℝ).transpose +
      (0 : Matrix (Fin 2) (Fin 2) ℝ) * 0 = 1 := by
  simp

private lemma test_hfb_v_det_pos :
    0 < ((1 : Matrix (Fin 2) (Fin 2) ℝ) - 0 * (0 : Matrix (Fin 2) (Fin 2) ℝ).transpose).det := by
  norm_num

/-- R3 constant separation acceptance: `buildMeanFieldSystem d nl3TmrConstants` vs
    `buildMeanFieldSystem d altPositiveConstants` across all 6 nuclear regimes,
    concrete CCWZ invariance, and concrete `erlangen_stabilizer_selection_grand_theorem`. -/
theorem r3_constant_separation_and_grand_theorem_acceptance (r : NuclearRegimeId) :
    let d := canonicalSelectionDatum r
    let s₁ := buildMeanFieldSystem d nl3TmrConstants
    let s₂ := buildMeanFieldSystem d altPositiveConstants
    (nl3TmrConstants ≠ altPositiveConstants ∧
      s₁.potential ≠ s₂.potential ∧
      waleckaHamiltonian s₁.potential 0 ≠ waleckaHamiltonian s₂.potential 0 ∧
      extractStabilizerStructure s₁ = extractStabilizerStructure s₂ ∧
      extractStabilizerStructure s₁ = predictedStabilizerStructure d) ∧
    (s₁.nambuPeirceProjectors = s₂.nambuPeirceProjectors ∧
      s₁.symplecticQrpa.Pcore = s₂.symplecticQrpa.Pcore ∧
      s₁.symplecticQrpa.Qrad = s₂.symplecticQrpa.Qrad ∧
      s₁.internalHyperOp = s₂.internalHyperOp ∧
      s₁.internalColorCasimir = s₂.internalColorCasimir) ∧
    ((∀ x y, ccwzCosetCoupling s₁.symplecticQrpa nl3TmrConstants (s₁.symplecticQrpa.Pcore x) y = 0 ∧
        s₁.symplecticQrpa.ω (s₁.symplecticQrpa.Pcore x) (s₁.symplecticQrpa.Qrad y) = 0) ∧
      ((testCoreMd * testVielbeinF) * ((1 - testProjIdem) * testVielbeinG) = 0)) ∧
    ((extractStabilizerStructure (buildMeanFieldSystem (canonicalSelectionDatum .zAxisCranked)
        nl3TmrConstants)).allowedChannels.sigRzBlockDecoupled = true ∧
      (extractStabilizerStructure (buildMeanFieldSystem (canonicalSelectionDatum .tiltedChiralCranked)
        nl3TmrConstants)).allowedChannels.sigRzBlockDecoupled = false ∧
      (extractStabilizerStructure (buildMeanFieldSystem (canonicalSelectionDatum .doublyMagicSpherical)
        nl3TmrConstants)).qRadModeCount = 3 ∧
      (extractStabilizerStructure (buildMeanFieldSystem (canonicalSelectionDatum .semiMagicSuperfluid)
        nl3TmrConstants)).qRadModeCount = 4 ∧
      (extractStabilizerStructure (buildMeanFieldSystem (canonicalSelectionDatum .axialDeformed)
        nl3TmrConstants)).qRadModeCount = 7 ∧
      (extractStabilizerStructure (buildMeanFieldSystem (canonicalSelectionDatum .triaxialStatic)
        nl3TmrConstants)).qRadModeCount = 8) := by
  intro d s₁ s₂
  have hind := scalar_constants_independent_of_stabilizer
  have hfix := stabilizer_fixes_structure_for_any_scalar_constants d nl3TmrConstants
    altPositiveConstants
  have hccwz := ccwz_coset_couplings_invariant_under_stabilizer d nl3TmrConstants
    (LinearEquiv.refl ℝ (Fin 9 × Fin 2 → ℝ)) (fun _ => rfl) (fun _ _ => rfl)
    testProjIdem testCoreMd testVielbeinF testVielbeinG
    test_proj_idem_sq test_proj_mul_core test_core_mul_proj test_vielbein_comm
    testSmGen
  have hex_z : extractStabilizerStructure
      (buildMeanFieldSystem (canonicalSelectionDatum .zAxisCranked) nl3TmrConstants) =
      predictedStabilizerStructure (canonicalSelectionDatum .zAxisCranked) :=
    extract_build_eq_predicted (canonicalSelectionDatum .zAxisCranked) nl3TmrConstants
  have hex_t : extractStabilizerStructure
      (buildMeanFieldSystem (canonicalSelectionDatum .tiltedChiralCranked) nl3TmrConstants) =
      predictedStabilizerStructure (canonicalSelectionDatum .tiltedChiralCranked) :=
    extract_build_eq_predicted (canonicalSelectionDatum .tiltedChiralCranked) nl3TmrConstants
  have hex_0 : extractStabilizerStructure
      (buildMeanFieldSystem (canonicalSelectionDatum .doublyMagicSpherical) nl3TmrConstants) =
      predictedStabilizerStructure (canonicalSelectionDatum .doublyMagicSpherical) :=
    extract_build_eq_predicted (canonicalSelectionDatum .doublyMagicSpherical) nl3TmrConstants
  have hex_1 : extractStabilizerStructure
      (buildMeanFieldSystem (canonicalSelectionDatum .semiMagicSuperfluid) nl3TmrConstants) =
      predictedStabilizerStructure (canonicalSelectionDatum .semiMagicSuperfluid) :=
    extract_build_eq_predicted (canonicalSelectionDatum .semiMagicSuperfluid) nl3TmrConstants
  have hex_2 : extractStabilizerStructure
      (buildMeanFieldSystem (canonicalSelectionDatum .axialDeformed) nl3TmrConstants) =
      predictedStabilizerStructure (canonicalSelectionDatum .axialDeformed) :=
    extract_build_eq_predicted (canonicalSelectionDatum .axialDeformed) nl3TmrConstants
  have hex_3 : extractStabilizerStructure
      (buildMeanFieldSystem (canonicalSelectionDatum .triaxialStatic) nl3TmrConstants) =
      predictedStabilizerStructure (canonicalSelectionDatum .triaxialStatic) :=
    extract_build_eq_predicted (canonicalSelectionDatum .triaxialStatic) nl3TmrConstants
  refine ⟨⟨hind.1, (hind.2.2.2 r).1, (hind.2.2.2 r).2.1, (hind.2.2.2 r).2.2,
      extract_build_eq_predicted d nl3TmrConstants⟩,
    ⟨hfix.2.1, hfix.2.2.2.2.2.1.1, hfix.2.2.2.2.2.1.2.1, hfix.2.2.2.2.2.2.1.1,
      hfix.2.2.2.2.2.2.1.2.1⟩,
    ⟨fun x y => ⟨(hccwz.1 x y).1, (hccwz.1 x y).2.2.1⟩, hccwz.2.2.2.1.1⟩,
    ⟨?_, ?_, ?_, ?_, ?_, ?_⟩⟩
  · rw [hex_z]
    simp [predictedStabilizerStructure, sigRzBroken, canonicalSelectionDatum,
      canonicalThermalControls, canonicalOmega, brokenGenerators, survivingGenerators]
  · rw [hex_t]
    simp [predictedStabilizerStructure, sigRzBroken, canonicalSelectionDatum,
      canonicalThermalControls, canonicalOmega, brokenGenerators, survivingGenerators]
  · rw [hex_0]; decide
  · rw [hex_1]; decide
  · rw [hex_2]; decide
  · rw [hex_3]; decide

/-- Concrete instantiation of the unified `erlangen_stabilizer_selection_grand_theorem`. -/
theorem r3_grand_capstone_instantiation_acceptance
    (C L M N : Matrix (Fin 2) (Fin 2) ℝ) (q1 q2 q3 : Fin (2 * 16) → ℝ) :
    (extractStabilizerStructure
        (buildMeanFieldSystem (canonicalSelectionDatum .triaxialStatic) nl3TmrConstants) =
      extractStabilizerStructure
        (buildMeanFieldSystem (canonicalSelectionDatum .triaxialStatic) altPositiveConstants)) ∧
    pPlusC.trace = 16 ∧
    (toMat7Q (euc2Gen 1)).rank = 2 ∧
    killingMat euc2Ad = Matrix.diagonal ![-2, 0, 0] ∧
    (Matrix.fromBlocks (0 : Matrix (Fin 2) (Fin 2) ℝ) (0 : Matrix (Fin 2) (Fin 2) ℝ) C
      (0 : Matrix (Fin 2) (Fin 2) ℝ) *
      Matrix.fromBlocks L (0 : Matrix (Fin 2) (Fin 2) ℝ) M N).trace = 0 ∧
    ((ospOddOdd q1 q2).mulVec q3 + (ospOddOdd q2 q3).mulVec q1 +
      (ospOddOdd q3 q1).mulVec q2 = 0) := by
  rcases erlangen_stabilizer_selection_grand_theorem.{0}
    939 0.3 0.7 1.1 1 10 0.5 (-0.5) one_ne_zero ![1, 0, 0] ![0, 1, 0]
    testAbelianE2Vec1 testAbelianE2Vec2 test_abelian_e2_vec1_mem test_abelian_e2_vec2_mem
    C L M N q1 q2 q3 1 1 0
    test_hfb_uv_id_col test_hfb_uv_id_row (Matrix.one_mul 1) (Matrix.one_mul 1)
    test_hfb_v_det_pos (canonicalSelectionDatum .triaxialStatic)
    nl3TmrConstants altPositiveConstants with
    ⟨_, ⟨_, _, hk, _⟩, ⟨_, hrk1, _⟩, ⟨⟨hp16, _⟩, _⟩, _, ⟨hex, _⟩,
      ⟨_, hjac, _, _, _, htr0, _⟩⟩
  exact ⟨hex, hp16, hrk1, hk, htr0, hjac⟩

end R3Acceptance

end StabilizerSelectionSynthesisTests
