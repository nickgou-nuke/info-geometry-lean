/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/

import InfoGeometry.Lie.SplitOctonionDerivationKreinBridge
import InfoGeometry.Clifford.DiracCl13KreinCayleyCPT
import InfoGeometry.Nuclear.DiracWaleckaMeanFieldCarrier
import InfoGeometry.Synthesis.NambuKreinGrade0ParaKahlerBridge
import Lean.Util.CollectAxioms
import Lean.Elab.Command

/-!
# Acceptance & Axiom-Audit Test Suite: Four-Carrier Layer Alignment (`C0 -> C1 -> C2 -> C3`)

Black-box acceptance and axiom-audit suite across the four aligned carrier layers:
- **Section 0**: Programmatic `Lean.collectAxioms` audit across every declaration in all 4 modules
  (`InfoGeometry.Lie.SplitOctonionDerivationKreinBridge`,
  `InfoGeometry.Clifford.DiracCl13KreinCayleyCPT`,
  `InfoGeometry.Nuclear.DiracWaleckaMeanFieldCarrier`,
  `InfoGeometry.Synthesis.NambuKreinGrade0ParaKahlerBridge`), verifying strictly
  `[propext, Classical.choice, Quot.sound]`, zero `sorryAx`, and zero unsafe/partial declarations.
- **Section 1 (R1: `C0 -> C1`)**: `derivationToSplit44` Lie-bracket preservation, `so(4,4)`
  skew-symmetry, 14-dim faithfulness, `zornNormFun_eq_eta44_sq`, `leftMulSplit44` Clifford
  compatibility, and negative non-associativity boundary witnesses.
- **Section 2 (R2: `C1`)**: `cl13DiracHom` (`CliffordAlgebra.lift` to `gamma μ`),
  `diracAdjoint`, `gamma5` laws, `lorentzGenerator`, generic & concrete rational Cayley rotor
  `S = (1 - B)(1 + B)⁻¹` at `B = (1/4) γ⁰ γ³ + (1/5) γ¹ γ²`, and discrete `P, C, T_lin`.
- **Section 3 (R3: `C1 -> C2`)**: Concrete `DiracWaleckaPotential` with nonzero `V_vec`,
  `M* = M + S`, `H_DW† = H_DW`, `covariantWaleckaPotential_diracAdjoint`, unconditional
  `gamma0 * covariantWaleckaPotential p = waleckaHamiltonian p 0`, real-valued bilinears
  `ρ_s, ρ_v ≥ 0, j`, exact `waleckaHamiltonian_expectation`, and `RMFCouplingBoundarySpec`.
- **Section 4 (R4: `C2 -> C3`)**: Concrete `NambuKreinRHBCarrier 8` from `DiracWaleckaPotential`
  with nonzero `V_vec` and nonzero pairing `Δ`, `K² = 1`, `Kᵀ = K`, `η² = 1`, `ηᵀ = η`,
  `η K η = -K`, `[K, H_mf] = 0`, `{K, H_pair} = 0`, grade-0 embedding in `SplitPeirceFrame` &
  `TripotentFrame`, `ParaKahlerTriple (2 * n)`, `FiveGradedSouriauParaQGTBridge` Souriau
  witnesses, and `C0 ↛ C2` boundary confirmation.
- **Section 5**: OpenGauss T16 non-commutativity witnesses across every matrix carrier
  (`Fin 2`, `Fin 4` `DiracMatrix`, `Fin 8`, `NambuKreinRHBCarrier`, `GLThreeSector`) and
  `#print axioms` checks on headline theorems.
-/

set_option autoImplicit false

namespace FourCarrierLayerAlignmentAcceptanceTests

open scoped BigOperators Matrix
open Matrix

-- ============================================================================
-- Section 0: Module-Wide Axiom & Safety Audit Across All 4 Modules
-- ============================================================================

section ModuleAxiomAudit

open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let targets : Array Name := #[
    `InfoGeometry.Lie.SplitOctonionDerivationKreinBridge,
    `InfoGeometry.Clifford.DiracCl13KreinCayleyCPT,
    `InfoGeometry.Nuclear.DiracWaleckaMeanFieldCarrier,
    `InfoGeometry.Synthesis.NambuKreinGrade0ParaKahlerBridge
  ]
  for target in targets do
    unless env.header.moduleNames.contains target do
      throwError "Required module not imported: {target}"
  let allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]
  let mut totalCount : Nat := 0
  let mut allAxioms : Array Name := #[]
  for (name, info) in env.constants do
    let some idx := env.getModuleIdxFor? name | continue
    let owner := env.header.moduleNames[idx.toNat]!
    if !targets.contains owner then continue
    let isCtorIdxImpl := match name with
      | .str (.str _ "ctorIdx") "_impl" => name.isInternalDetail
      | _ => false
    if isCtorIdxImpl then continue
    if info.isUnsafe || info.isPartial then
      throwError "Unsafe or partial declaration detected: {name}"
    let axioms ← Lean.collectAxioms name
    for ax in axioms do
      unless allowed.contains ax do
        throwError "Disallowed axiom {ax} in {name}"
      if !allAxioms.contains ax then
        allAxioms := allAxioms.push ax
    totalCount := totalCount + 1
  if totalCount == 0 then
    throwError "Zero declarations audited across the 4 target modules"
  logInfo m!"FOUR_CARRIER_AUDIT_COUNT: {totalCount}"
  logInfo m!"FOUR_CARRIER_AUDIT_AXIOMS: {allAxioms.qsort Name.lt}"

end ModuleAxiomAudit

-- ============================================================================
-- Section 1: R1 (`C0 -> C1`) — Split-Octonion Derivations & Krein `so(4,4)`
-- ============================================================================

section R1Acceptance

attribute [local instance 100] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

open InfoGeometry.Lie.SplitOctonionDerivationKreinBridge
open InfoGeometry.Lie.CanonicalZornDerivation
open InfoGeometry.Lie.CanonicalZornDerivationDimension
open InfoGeometry.Lie.CanonicalZornCartanAdjointRootDecomposition
open InfoGeometry.Lie.CanonicalZornG2NativeMatrixExport
open InfoGeometry.Lie.SplitOctonionImaginaryAction
open InfoGeometry.Canonical.ZornClifford
open InfoGeometry.Canonical.ZornPolarizationMetricBridge

-- 1.1 Split (4,4) Krein form and exact diagonalization of `zornNormFun`
example : eta44 * eta44 = 1 ∧ eta44ᵀ = eta44 :=
  ⟨eta44_sq, eta44_transpose⟩

example (X : CanonicalZorn) :
    zornNormFun X = ∑ i : Fin 8, eta44 i i * (zornSplit44Equiv X i) ^ 2 :=
  zornNormFun_eq_eta44_sq X

example (X Y : CanonicalZorn) :
    dotProduct (zornSplit44Equiv X) (eta44 *ᵥ zornSplit44Equiv Y) =
      (1 / 2 : ℝ) * QuadraticMap.polar (zornNorm (R := ℝ)) X Y ∧
    dotProduct (zornSplit44Equiv X) (eta44 *ᵥ zornSplit44Equiv Y) =
      polarPair (canonicalToZornCoord X) (canonicalToZornCoord Y) :=
  ⟨zornSplit44_dotProduct_eta44 X Y, zornSplit44_dotProduct_eta44_eq_polarPair X Y⟩

-- 1.2 Lie-bracket preservation, `so(4,4)` skew-symmetry, and 14-dimensional faithfulness
noncomputable example : canonicalZornDerivations →ₗ⁅ℝ⁆ Matrix (Fin 8) (Fin 8) ℝ :=
  derivationToSplit44LieHom

example (D E : canonicalZornDerivations) :
    derivationToSplit44 ⁅D, E⁆ =
      derivationToSplit44 D * derivationToSplit44 E -
        derivationToSplit44 E * derivationToSplit44 D :=
  derivationToSplit44_map_lie D E

example (D : canonicalZornDerivations) :
    (derivationToSplit44 D)ᵀ * eta44 + eta44 * (derivationToSplit44 D) = 0 ∧
    D.1 1 = 0 ∧
    Matrix.trace (derivationToSplit44 D) = 0 ∧
    LinearMap.trace ℝ CanonicalZorn D.1 = 0 :=
  ⟨derivationToSplit44_eta44_skew D, derivation_kills_one D,
   derivationToSplit44_trace_zero D, derivation_trace_zero D⟩

example :
    Function.Injective derivationToSplit44 ∧
    Module.finrank ℝ canonicalZornDerivations = 14 ∧
    Module.finrank ℝ (LinearMap.range derivationToSplit44LieHom.toLinearMap) = 14 :=
  ⟨derivationToSplit44_injective, finrank_canonicalZornDerivations,
   finrank_derivationToSplit44_range⟩

example (i : Fin 14) :
    derivationToSplit44 (rootDerivationBasis i) =
      zornSplit44Basis.toMatrix InfoGeometry.Lie.SplitOctonionEllClosedFlow.diagCircularBasis *
        nativeParameterMatrix i *
        InfoGeometry.Lie.SplitOctonionEllClosedFlow.diagCircularBasis.toMatrix zornSplit44Basis :=
  derivationToSplit44_rootDerivationBasis i

-- 1.3 `leftMulSplit44` Clifford compatibility & negative non-associativity boundary
example (X : Imaginary) (Z : CanonicalZorn) :
    splitOctonionLeftCliffordSplit44 (CliffordAlgebra.ι leftCliffordQuadratic X) =
      leftMulSplit44 X.1 ∧
    leftMulSplit44 Z * leftMulSplit44 Z = leftMulSplit44 (Z * Z) ∧
    leftMulSplit44 Z * leftMulSplit44 (zornConj Z) =
      zornNormFun Z • (1 : Matrix (Fin 8) (Fin 8) ℝ) :=
  ⟨splitOctonionLeftCliffordSplit44_ι X, leftMulSplit44_square Z,
   leftMulSplit44_mul_conj Z⟩

example :
    (∃ X Y Z : CanonicalZorn, (X * Y) * Z ≠ X * (Y * Z)) ∧
    (∃ X Y : CanonicalZorn, leftMulSplit44 (X * Y) ≠ leftMulSplit44 X * leftMulSplit44 Y) ∧
    (¬ ∃ φ : CanonicalZorn → Matrix (Fin 8) (Fin 8) ℝ,
      Function.Injective φ ∧ (∀ X Y, φ (X * Y) = φ X * φ Y)) :=
  ⟨canonicalZorn_associator_witness, leftMulSplit44_not_multiplicative,
   splitOctonion_no_associative_alg_embedding⟩

end R1Acceptance

-- ============================================================================
-- Section 2: R2 (`C1`) — `Cl(1,3)` Dirac Homomorphism, Cayley Rotor, & `P, C, T_lin`
-- ============================================================================

section R2Acceptance

open InfoGeometry.Clifford.DiracPauliGamma
open InfoGeometry.Canonical.DiracPauliCl13Bridge
open InfoGeometry.Twistor.CayleyMinkowskiCartanDomain
open InfoGeometry.Clifford.DiracCl13KreinCayleyCPT

-- 2.1 `cl13DiracHom` (`CliffordAlgebra.lift`) & Krein/chiral identities
noncomputable example : CliffordAlgebra minkowskiQuadForm →ₐ[ℂ] DiracMatrix :=
  cl13DiracHom

example (μ ν : Fin 4) :
    cl13DiracHom (CliffordAlgebra.ι minkowskiQuadForm (Pi.single μ (1 : ℂ))) = gamma μ ∧
    diracAdjoint gamma0 (gamma μ) = gamma μ ∧
    gamma5 * gamma5 = 1 ∧
    diracAdjoint gamma0 gamma5 = -gamma5 ∧
    gamma5 * gamma μ + gamma μ * gamma5 = 0 ∧
    diracAdjoint gamma0 (lorentzGenerator μ ν) = lorentzGenerator μ ν ∧
    Commute (lorentzGenerator μ ν) gamma5 :=
  ⟨cl13DiracHom_ι_single μ, diracAdjoint_gamma μ, gamma5_sq, diracAdjoint_gamma5,
   gamma5_anticomm_gamma μ, lorentzGenerator_diracAdjoint μ ν,
   lorentzGenerator_comm_gamma5 μ ν⟩

example :
    cl13DiracHom (CliffordAlgebra.ι minkowskiQuadForm (Pi.single 0 (1 : ℂ))) =
      diracPauliCl13.gamma0 ∧
    cl13DiracHom (CliffordAlgebra.ι minkowskiQuadForm (Pi.single 1 (1 : ℂ))) =
      diracPauliCl13.gamma1 ∧
    cl13DiracHom (CliffordAlgebra.ι minkowskiQuadForm (Pi.single 2 (1 : ℂ))) =
      diracPauliCl13.gamma2 ∧
    cl13DiracHom (CliffordAlgebra.ι minkowskiQuadForm (Pi.single 3 (1 : ℂ))) =
      diracPauliCl13.gamma3 :=
  cl13DiracHom_diracPauliCl13

-- 2.2 Generic and concrete rational Cayley-Hestenes Lorentz rotor
example (B : DiracMatrix) (hB : diracAdjoint gamma0 B = -B)
    (h5 : Commute B gamma5) (hU : IsUnit (1 + B)) :
    let S := cayleyRotor B
    diracAdjoint gamma0 S * S = 1 ∧
    S * diracAdjoint gamma0 S = 1 ∧
    star S * gamma0 * S = gamma0 ∧
    S * gamma0 * star S = gamma0 ∧
    Commute S gamma5 :=
  ⟨(cayleyRotor_diracKreinUnitary B hB hU).1,
   (cayleyRotor_diracKreinUnitary B hB hU).2.1,
   (cayleyRotor_diracKreinUnitary B hB hU).2.2.1,
   (cayleyRotor_diracKreinUnitary B hB hU).2.2.2,
   cayleyRotor_comm_gamma5 B h5 hU⟩

example :
    sampleRationalBivector =
      ((1 : ℂ) / 4) • (gamma0 * gamma3) + ((1 : ℂ) / 5) • (gamma1 * gamma2) ∧
    sampleRationalRotor = cayleyRotor sampleRationalBivector ∧
    diracAdjoint gamma0 sampleRationalRotor * sampleRationalRotor = 1 ∧
    sampleRationalRotor * diracAdjoint gamma0 sampleRationalRotor = 1 ∧
    star sampleRationalRotor * gamma0 * sampleRationalRotor = gamma0 ∧
    sampleRationalRotor * gamma0 * star sampleRationalRotor = gamma0 ∧
    Commute sampleRationalRotor gamma5 :=
  ⟨rfl, rfl,
   sampleRationalRotor_diracKreinUnitary.1,
   sampleRationalRotor_diracKreinUnitary.2.1,
   sampleRationalRotor_diracKreinUnitary.2.2.1,
   sampleRationalRotor_diracKreinUnitary.2.2.2,
   sampleRationalRotor_comm_gamma5⟩

-- 2.3 Discrete `P, C, T_lin` laws
example (μ : Fin 4) (i : Fin 3) :
    parityP * parityP = 1 ∧
    diracAdjoint gamma0 parityP = parityP ∧
    parityP * gamma0 * parityP = gamma0 ∧
    parityP * gamma i.succ * parityP = -gamma i.succ ∧
    chargeConjC * chargeConjC = -1 ∧
    star chargeConjC * gamma0 * chargeConjC = -gamma0 ∧
    chargeConjC * (gamma μ)ᵀ * (-chargeConjC) = -gamma μ ∧
    timeRevLinearT * timeRevLinearT = 1 ∧
    timeRevLinearT * (timeRevLinearT.map star) = -1 ∧
    star timeRevLinearT * gamma0 * timeRevLinearT = gamma0 ∧
    timeRevLinearT * (gamma0.map star) * timeRevLinearT = gamma0 ∧
    timeRevLinearT * ((gamma i.succ).map star) * timeRevLinearT = -gamma i.succ :=
  ⟨parityP_sq, parityP_diracAdjoint, parityP_conj_gamma0, parityP_conj_gamma_spatial i,
   chargeConjC_sq, chargeConjC_krein_flip, chargeConjC_conj_gamma_transpose μ,
   timeRevLinearT_sq, timeRevLinearT_kramers, timeRevLinearT_krein_preserve,
   timeRevLinearT_conj_gamma0, timeRevLinearT_conj_gamma_spatial i⟩

end R2Acceptance

-- ============================================================================
-- Section 3: R3 (`C1 -> C2`) — Dirac-Walecka Potential, Bilinears, & Boundary
-- ============================================================================

section R3Acceptance

open InfoGeometry.Clifford.DiracPauliGamma
open InfoGeometry.Twistor.CayleyMinkowskiCartanDomain
open InfoGeometry.Synthesis.HadronicRHBZornCategoricalAlignment
open InfoGeometry.Nuclear.DiracWaleckaMeanFieldCarrier

private def testWaleckaPotential : DiracWaleckaPotential where
  bareMass := 939
  scalarPotential := -350
  vectorTime := 280
  vectorSpace := ![12, -7, 25]

private def testMomentum : Fin 3 → ℝ := ![3, -4, 5]

-- 3.1 Concrete `DiracWaleckaPotential` with nonzero `V_vec`
example :
    testWaleckaPotential.vectorSpace ≠ 0 ∧
    testWaleckaPotential.effectiveMass =
      testWaleckaPotential.bareMass + testWaleckaPotential.scalarPotential ∧
    testWaleckaPotential.effectiveMass = 589 ∧
    star (waleckaHamiltonian testWaleckaPotential testMomentum) =
      waleckaHamiltonian testWaleckaPotential testMomentum ∧
    diracAdjoint gamma0 (covariantWaleckaPotential testWaleckaPotential) =
      covariantWaleckaPotential testWaleckaPotential ∧
    gamma0 * covariantWaleckaPotential testWaleckaPotential =
      waleckaHamiltonian testWaleckaPotential 0 := by
  refine ⟨?_, rfl, ?_, waleckaHamiltonian_hermitian _ _,
    covariantWaleckaPotential_diracAdjoint _, gamma0_mul_covariantWaleckaPotential _⟩
  · intro h
    have h0 := congrFun h 0
    simp [testWaleckaPotential] at h0
  · simp [DiracWaleckaPotential.effectiveMass, testWaleckaPotential]
    norm_num

-- Also verify reduction to `hadronicDiracOperator` when `V_vec = 0`
example (p : DiracWaleckaPotential) (hV : p.vectorSpace = 0) :
    gamma0 * covariantWaleckaPotential p = hadronicDiracOperator (toHadronicMeanFieldDatum p) :=
  gamma0_mul_covariantWaleckaPotential_eq_hadronicDiracOperator p hV

-- 3.2 Real-valued Dirac-conjugate bilinears and exact expectation pairing
example (ψ : DiracSpinor) (i : Fin 3) :
    (scalarBilinear ψ).im = 0 ∧
    (scalarDensity ψ : ℂ) = scalarBilinear ψ ∧
    (vectorBilinear 0 ψ).im = 0 ∧
    0 ≤ vectorDensity ψ ∧
    (vectorDensity ψ : ℂ) = vectorBilinear 0 ψ ∧
    (vectorBilinear i.succ ψ).im = 0 ∧
    (spatialCurrent ψ i : ℂ) = vectorBilinear i.succ ψ ∧
    (star ψ ⬝ᵥ (waleckaHamiltonian testWaleckaPotential testMomentum *ᵥ ψ)).re =
      (∑ j : Fin 3, testMomentum j * spatialCurrent ψ j) +
        testWaleckaPotential.effectiveMass * scalarDensity ψ +
        testWaleckaPotential.vectorTime * vectorDensity ψ -
        ∑ j : Fin 3, testWaleckaPotential.vectorSpace j * spatialCurrent ψ j :=
  ⟨scalarBilinear_im ψ, scalarDensity_coe ψ, vectorBilinear_zero_im ψ,
   vectorDensity_nonneg ψ, vectorDensity_coe ψ, vectorBilinear_succ_im ψ i,
   spatialCurrent_coe ψ i,
   waleckaHamiltonian_expectation testWaleckaPotential testMomentum ψ⟩

-- 3.3 `RMFCouplingBoundarySpec` boundary witnesses
example :
    waleckaRMFBoundarySpec.usesAssociativeCl13Carrier ∧
    ¬ waleckaRMFBoundarySpec.claimsG2DerivationOfNL3Couplings ∧
    ¬ waleckaRMFBoundarySpec.identifiesMassiveMesonsWithG2Gauge :=
  ⟨walecka_carrier_associative, walecka_no_NL3_from_G2_claimed,
   walecka_no_G2_gauge_identification⟩

example : RMFCouplingBoundarySpec.claimsG2DerivationOfNL3Couplings waleckaRMFBoundarySpec = False :=
  rfl

end R3Acceptance

-- ============================================================================
-- Section 4: R4 (`C2 -> C3`) — Nambu–Krein, Grade-0 Super-Grassmannian, Para-Kähler, Souriau
-- ============================================================================

section R4Acceptance

open InfoGeometry.Clifford.DiracPauliGamma
open InfoGeometry.Nuclear.DiracWaleckaMeanFieldCarrier
open InfoGeometry.Categorical.FiveGradedSuperalgebraCategory
open InfoGeometry.Algebra.FiveGradedSplit55TripotentAndSuperPoincare
open InfoGeometry.Synthesis.FiveGradedTemplateIntegration
open InfoGeometry.Synthesis.MixedHessianParaKahlerBridge
open InfoGeometry.Synthesis.FiveGradedPart2Invariants
open InfoGeometry.Synthesis.SouriauPotentialMetricKKSFlowCompatibility
open InfoGeometry.Synthesis.FiveGradedSouriauParaQGTBridge
open InfoGeometry.Quantization.ParaKahlerSuperGrassmannianKilling
open InfoGeometry.Canonical.ParaKahlerMaurerCartanQGT
open InfoGeometry.OperatorAlgebra.RealPhaseObservableBracket
open InfoGeometry.OperatorAlgebra.RealPhaseInnerDerivation
open InfoGeometry.Thermo
open InfoGeometry.Thermo.RealMatrixGibbs
open InfoGeometry.Synthesis.NambuKreinGrade0ParaKahlerBridge

private def testDelta8 : Matrix (Fin 8) (Fin 8) ℝ :=
  diracRealI8

private def testWaleckaCarrier : NambuKreinRHBCarrier 8 :=
  waleckaNambuKreinCarrier sampleWaleckaPotential ![1, 2, 3] testDelta8

private lemma testDelta8_ne_zero : testDelta8 ≠ 0 := by
  intro h
  have hI : Complex.I • (1 : DiracMatrix) = (0 : DiracMatrix) := by
    apply diracToReal8_injective
    rw [map_zero]
    exact h
  have h00 := congrArg (fun M : DiracMatrix => M 0 0) hI
  simp at h00

-- 4.1 Concrete `NambuKreinRHBCarrier 8` from nonzero `V_vec` Walecka potential + nonzero `Δ`
example :
    sampleWaleckaPotential.vectorSpace ≠ 0 ∧
    testDelta8 ≠ 0 ∧
    testWaleckaCarrier.K * testWaleckaCarrier.K = 1 ∧
    testWaleckaCarrier.Kᵀ = testWaleckaCarrier.K ∧
    testWaleckaCarrier.η * testWaleckaCarrier.η = 1 ∧
    testWaleckaCarrier.ηᵀ = testWaleckaCarrier.η ∧
    testWaleckaCarrier.η * testWaleckaCarrier.K * testWaleckaCarrier.η = -testWaleckaCarrier.K ∧
    testWaleckaCarrier.K * testWaleckaCarrier.H_mf =
      testWaleckaCarrier.H_mf * testWaleckaCarrier.K ∧
    testWaleckaCarrier.K * testWaleckaCarrier.H_pair +
      testWaleckaCarrier.H_pair * testWaleckaCarrier.K = 0 ∧
    IsSelfAdjoint testWaleckaCarrier.H_mf := by
  refine ⟨?_, testDelta8_ne_zero, testWaleckaCarrier.K_sq, testWaleckaCarrier.K_symm,
    testWaleckaCarrier.η_sq, testWaleckaCarrier.η_symm, testWaleckaCarrier.η_conj_K,
    testWaleckaCarrier.K_comm_H_mf, testWaleckaCarrier.K_anticomm_H_pair,
    (waleckaNambuKreinCarrier_relations sampleWaleckaPotential ![1, 2, 3] testDelta8).1⟩
  intro h
  have h0 := congrFun h 0
  simp [sampleWaleckaPotential] at h0

-- 4.2 Grade-0 embedding in `SplitPeirceFrame` & `TripotentFrame` (`gradeP2..gradeM2` annihilation)
example (pPlus pMinus : ℕ) :
    Function.Injective (nambuToThreeSector (n := 8) pPlus pMinus) ∧
    (threeSectorFrame pPlus (8 + 8) pMinus ℝ).grade0
      (nambuToThreeSector pPlus pMinus testWaleckaCarrier.H_mf) =
      nambuToThreeSector pPlus pMinus testWaleckaCarrier.H_mf ∧
    (threeSectorFrame pPlus (8 + 8) pMinus ℝ).gradeP2
      (nambuToThreeSector pPlus pMinus testWaleckaCarrier.H_mf) = 0 ∧
    (threeSectorFrame pPlus (8 + 8) pMinus ℝ).gradeP1
      (nambuToThreeSector pPlus pMinus testWaleckaCarrier.H_mf) = 0 ∧
    (threeSectorFrame pPlus (8 + 8) pMinus ℝ).gradeM1
      (nambuToThreeSector pPlus pMinus testWaleckaCarrier.H_mf) = 0 ∧
    (threeSectorFrame pPlus (8 + 8) pMinus ℝ).gradeM2
      (nambuToThreeSector pPlus pMinus testWaleckaCarrier.H_mf) = 0 :=
  ⟨nambuToThreeSector_injective pPlus pMinus,
   nambuToThreeSector_grade0 pPlus pMinus testWaleckaCarrier.H_mf,
   (nambuToThreeSector_annihilated_non_grade0 pPlus pMinus testWaleckaCarrier.H_mf).1,
   (nambuToThreeSector_annihilated_non_grade0 pPlus pMinus testWaleckaCarrier.H_mf).2.1,
   (nambuToThreeSector_annihilated_non_grade0 pPlus pMinus testWaleckaCarrier.H_mf).2.2.1,
   (nambuToThreeSector_annihilated_non_grade0 pPlus pMinus testWaleckaCarrier.H_mf).2.2.2.1⟩

example (pPlus pMinus : ℕ) :
    let TF := splitPeirceFrameEquivTripotentFrame (GLThreeSector pPlus (8 + 8) pMinus ℝ)
      (threeSectorFrame pPlus (8 + 8) pMinus ℝ)
    TF.grade0 (nambuToThreeSector pPlus pMinus testWaleckaCarrier.H_pair) =
      nambuToThreeSector pPlus pMinus testWaleckaCarrier.H_pair ∧
    TF.gradeP2 (nambuToThreeSector pPlus pMinus testWaleckaCarrier.H_pair) = 0 ∧
    TF.gradeP1 (nambuToThreeSector pPlus pMinus testWaleckaCarrier.H_pair) = 0 ∧
    TF.gradeM1 (nambuToThreeSector pPlus pMinus testWaleckaCarrier.H_pair) = 0 ∧
    TF.gradeM2 (nambuToThreeSector pPlus pMinus testWaleckaCarrier.H_pair) = 0 :=
  nambuToThreeSector_tripotent_grade0 pPlus pMinus testWaleckaCarrier.H_pair

example (pPlus pMinus : ℕ) :
    let embed := nambuToThreeSector (n := 8) pPlus pMinus
    embed testWaleckaCarrier.K * embed testWaleckaCarrier.K =
      sectorP0 pPlus (8 + 8) pMinus ℝ ∧
    embed testWaleckaCarrier.η * embed testWaleckaCarrier.η =
      sectorP0 pPlus (8 + 8) pMinus ℝ ∧
    embed testWaleckaCarrier.η * embed testWaleckaCarrier.K * embed testWaleckaCarrier.η =
      -embed testWaleckaCarrier.K ∧
    embed testWaleckaCarrier.K * embed testWaleckaCarrier.H_mf =
      embed testWaleckaCarrier.H_mf * embed testWaleckaCarrier.K ∧
    embed testWaleckaCarrier.K * embed testWaleckaCarrier.H_pair +
      embed testWaleckaCarrier.H_pair * embed testWaleckaCarrier.K = 0 ∧
    Commute (embed testWaleckaCarrier.H_mf) (Gamma5 pPlus (8 + 8) pMinus ℝ) :=
  nambuToThreeSector_preserves_carrier pPlus pMinus testWaleckaCarrier

-- 4.3 `ParaKahlerTriple (2 * n)` and `FiveGradedSouriauParaQGTBridge` Souriau witnesses
example : ParaKahlerTriple (2 * 8) :=
  nambuParaKahlerTriple testWaleckaCarrier

example :
    nambuParaKahlerTriple testWaleckaCarrier = flatLegendreParaKahlerTriple 8 := by
  dsimp only [testWaleckaCarrier, waleckaNambuKreinCarrier]
  exact nambuParaKahlerTriple_mkCanonical_eq
    (waleckaRealMeanField sampleWaleckaPotential ![1, 2, 3]) testDelta8

example :
    waleckaNambuFiveGradedGibbsObj 1 1 sampleWaleckaPotential ![1, 2, 3] testDelta8 =
      nambuFiveGradedGibbsObj 1 1 testWaleckaCarrier
        (mkCanonicalNambuKrein_H_mf_isSelfAdjoint
          (waleckaRealMeanField_transpose sampleWaleckaPotential ![1, 2, 3]))
        waleckaNambuJ waleckaNambuJ_star
        (waleckaNambuJ_comm_H_mf sampleWaleckaPotential ![1, 2, 3] testDelta8) :=
  rfl

example
    (A H : observables
      (fiveGradedToSouriauParaQGT.obj
        (nambuFiveGradedGibbsObj 1 1 testWaleckaCarrier
          (mkCanonicalNambuKrein_H_mf_isSelfAdjoint
            (waleckaRealMeanField_transpose sampleWaleckaPotential ![1, 2, 3]))
          waleckaNambuJ waleckaNambuJ_star
          (waleckaNambuJ_comm_H_mf sampleWaleckaPotential ![1, 2, 3] testDelta8))).J) :
    let X := fiveGradedToSouriauParaQGT.obj
      (nambuFiveGradedGibbsObj 1 1 testWaleckaCarrier
        (mkCanonicalNambuKrein_H_mf_isSelfAdjoint
          (waleckaRealMeanField_transpose sampleWaleckaPotential ![1, 2, 3]))
        waleckaNambuJ waleckaNambuJ_star
        (waleckaNambuJ_comm_H_mf sampleWaleckaPotential ![1, 2, 3] testDelta8))
    (∀ B : Matrix X.ι X.ι ℝ,
      matrixKKS X.noetherFunctional X.modSurprisal B = 0) ∧
    ((paraQGT X.paraDatum (solder A)
      (solder (surprisalObservable X.K X.J X.hK X.hJK))).ep = 0) :=
  let h := nambuFiveGradedGibbsObj_modularSurprisal_paraQGT_vanishing 1 1 testWaleckaCarrier
    (mkCanonicalNambuKrein_H_mf_isSelfAdjoint
      (waleckaRealMeanField_transpose sampleWaleckaPotential ![1, 2, 3]))
    waleckaNambuJ waleckaNambuJ_star
    (waleckaNambuJ_comm_H_mf sampleWaleckaPotential ![1, 2, 3] testDelta8)
    A H
  ⟨h.1, h.2.1⟩

example :
    let G := nambuFiveGradedGibbsObj 1 1 testWaleckaCarrier
      (mkCanonicalNambuKrein_H_mf_isSelfAdjoint
        (waleckaRealMeanField_transpose sampleWaleckaPotential ![1, 2, 3]))
      waleckaNambuJ waleckaNambuJ_star
      (waleckaNambuJ_comm_H_mf sampleWaleckaPotential ![1, 2, 3] testDelta8)
    Matrix.det sl41CartanGramMatrix ≠ 0 ∧
    (∀ A B : GLThreeSector G.pPlus G.pZero G.pMinus ℝ,
      supertraceThreeSector
        ((threeSectorFrame G.pPlus G.pZero G.pMinus ℝ).gradeP2 A *
         (threeSectorFrame G.pPlus G.pZero G.pMinus ℝ).gradeP2 B) = 0) :=
  let h := nambuFiveGradedGibbsObj_supertrace_g0_vs_gp2_split_compat 1 1 testWaleckaCarrier
    (mkCanonicalNambuKrein_H_mf_isSelfAdjoint
      (waleckaRealMeanField_transpose sampleWaleckaPotential ![1, 2, 3]))
    waleckaNambuJ waleckaNambuJ_star
    (waleckaNambuJ_comm_H_mf sampleWaleckaPotential ![1, 2, 3] testDelta8)
  ⟨h.1.2.2, fun A B => (h.2.1 A B).1⟩

example :
    (∃ A B : observables canonicalNambuGibbsWitness.J,
      RealMatrixGibbs.gibbsSouriauForm
        canonicalNambuGibbsWitness.K canonicalNambuGibbsWitness.J
        canonicalNambuGibbsWitness.hJ A B ≠ 0) ∧
    (∃ A B : observables waleckaNambuGibbsWitness.J,
      RealMatrixGibbs.gibbsSouriauForm
        waleckaNambuGibbsWitness.K waleckaNambuGibbsWitness.J
        waleckaNambuGibbsWitness.hJ A B ≠ 0) :=
  ⟨canonicalNambuGibbsWitness_souriau_nondegenerate,
   waleckaNambuGibbsWitness_souriau_nondegenerate⟩

-- 4.4 `C0 ↛ C2` boundary confirmation
example :
    ¬ fourCarrierArchitectureBoundary.claimsDirectC0ToC2Arrow ∧
    ¬ fourCarrierArchitectureBoundary.claimsNambuPairingFromZornG2 ∧
    ¬ fourCarrierArchitectureBoundary.conflatesNambuKreinWithGradeP2 ∧
    fourCarrierArchitectureBoundary.c0ZornNonAssociative ∧
    fourCarrierArchitectureBoundary.c1CliffordDiracAssociative ∧
    fourCarrierArchitectureBoundary.c2WaleckaNambuAssociative ∧
    fourCarrierArchitectureBoundary.c3SuperGrassmannianGrade0Aligned :=
  ⟨no_direct_C0_to_C2_arrow, no_nambu_pairing_from_Zorn_G2, no_nambu_gradeP2_conflation,
   fourCarrier_layered_architecture_verified.1,
   fourCarrier_layered_architecture_verified.2.1,
   fourCarrier_layered_architecture_verified.2.2.1,
   fourCarrier_layered_architecture_verified.2.2.2⟩

end R4Acceptance

-- ============================================================================
-- Section 5: OpenGauss T16 Non-Commutativity Witnesses & `#print axioms`
-- ============================================================================

section NoncommAndAxioms

open InfoGeometry.Lie.SplitOctonionDerivationKreinBridge
open InfoGeometry.Clifford.DiracPauliGamma
open InfoGeometry.Clifford.DiracCl13KreinCayleyCPT
open InfoGeometry.Nuclear.DiracWaleckaMeanFieldCarrier
open InfoGeometry.Categorical.FiveGradedSuperalgebraCategory
open InfoGeometry.Synthesis.NambuKreinGrade0ParaKahlerBridge

/-- Combined OpenGauss T16 non-commutativity check across every matrix carrier:
    `Fin 2`, `Fin 4` (`DiracMatrix`), `Fin 8` (both Zorn `(4,4)` and `diracToReal8`),
    `NambuKreinRHBCarrier`, and `GLThreeSector`. -/
theorem fourCarrier_all_matrix_carriers_noncommutative :
    (∃ A B : Matrix (Fin 2) (Fin 2) ℝ, A * B ≠ B * A) ∧
    (∃ A B : DiracMatrix, A * B ≠ B * A) ∧
    (∃ A B : Matrix (Fin 8) (Fin 8) ℝ, A * B ≠ B * A) ∧
    (∃ A B : Matrix (Fin 8) (Fin 8) ℝ, A * B ≠ B * A) ∧
    ((mkCanonicalNambuKrein (0 : Matrix (Fin 8) (Fin 8) ℝ) 0).η *
        (mkCanonicalNambuKrein (0 : Matrix (Fin 8) (Fin 8) ℝ) 0).K ≠
      (mkCanonicalNambuKrein (0 : Matrix (Fin 8) (Fin 8) ℝ) 0).K *
        (mkCanonicalNambuKrein (0 : Matrix (Fin 8) (Fin 8) ℝ) 0).η) ∧
    (∃ A B : GLThreeSector 1 (8 + 8) 1 ℝ, A * B ≠ B * A) :=
  ⟨matrix_fin2_real_noncommutative,
   diracMatrix_noncommutative,
   InfoGeometry.Lie.SplitOctonionDerivationKreinBridge.matrix_fin8_real_noncommutative,
   InfoGeometry.Synthesis.NambuKreinGrade0ParaKahlerBridge.matrix_fin8_real_noncommutative,
   nambuKrein_η_K_noncommutative (0 : Matrix (Fin 8) (Fin 8) ℝ) 0,
   glThreeSector_real_noncommutative 1 1 (n := 8)⟩

-- M1: SplitOctonionDerivationKreinBridge
#print axioms InfoGeometry.Lie.SplitOctonionDerivationKreinBridge.zornNormFun_eq_eta44_sq
#print axioms InfoGeometry.Lie.SplitOctonionDerivationKreinBridge.derivationToSplit44_map_lie
#print axioms InfoGeometry.Lie.SplitOctonionDerivationKreinBridge.derivationToSplit44_injective
#print axioms InfoGeometry.Lie.SplitOctonionDerivationKreinBridge.derivationToSplit44_eta44_skew
#print axioms InfoGeometry.Lie.SplitOctonionDerivationKreinBridge.finrank_derivationToSplit44_range
#print axioms InfoGeometry.Lie.SplitOctonionDerivationKreinBridge.splitOctonionLeftCliffordSplit44_ι
#print axioms InfoGeometry.Lie.SplitOctonionDerivationKreinBridge.canonicalZorn_associator_witness
#print axioms InfoGeometry.Lie.SplitOctonionDerivationKreinBridge.leftMulSplit44_not_multiplicative
#print axioms InfoGeometry.Lie.SplitOctonionDerivationKreinBridge.splitOctonion_no_associative_alg_embedding

-- M2: DiracCl13KreinCayleyCPT
#print axioms InfoGeometry.Clifford.DiracCl13KreinCayleyCPT.cl13DiracHom_ι_single
#print axioms InfoGeometry.Clifford.DiracCl13KreinCayleyCPT.diracAdjoint_gamma
#print axioms InfoGeometry.Clifford.DiracCl13KreinCayleyCPT.diracAdjoint_gamma5
#print axioms InfoGeometry.Clifford.DiracCl13KreinCayleyCPT.lorentzGenerator_diracAdjoint
#print axioms InfoGeometry.Clifford.DiracCl13KreinCayleyCPT.lorentzGenerator_comm_gamma5
#print axioms InfoGeometry.Clifford.DiracCl13KreinCayleyCPT.cayleyRotor_diracKreinUnitary
#print axioms InfoGeometry.Clifford.DiracCl13KreinCayleyCPT.cayleyRotor_comm_gamma5
#print axioms InfoGeometry.Clifford.DiracCl13KreinCayleyCPT.sampleRationalRotor_diracKreinUnitary
#print axioms InfoGeometry.Clifford.DiracCl13KreinCayleyCPT.chargeConjC_krein_flip
#print axioms InfoGeometry.Clifford.DiracCl13KreinCayleyCPT.timeRevLinearT_kramers

-- M3: DiracWaleckaMeanFieldCarrier
#print axioms InfoGeometry.Nuclear.DiracWaleckaMeanFieldCarrier.waleckaHamiltonian_hermitian
#print axioms InfoGeometry.Nuclear.DiracWaleckaMeanFieldCarrier.covariantWaleckaPotential_diracAdjoint
#print axioms InfoGeometry.Nuclear.DiracWaleckaMeanFieldCarrier.gamma0_mul_covariantWaleckaPotential
#print axioms InfoGeometry.Nuclear.DiracWaleckaMeanFieldCarrier.vectorDensity_nonneg
#print axioms InfoGeometry.Nuclear.DiracWaleckaMeanFieldCarrier.waleckaHamiltonian_expectation
#print axioms InfoGeometry.Nuclear.DiracWaleckaMeanFieldCarrier.walecka_no_NL3_from_G2_claimed

-- M4: NambuKreinGrade0ParaKahlerBridge
#print axioms InfoGeometry.Synthesis.NambuKreinGrade0ParaKahlerBridge.waleckaNambuKreinCarrier_relations
#print axioms InfoGeometry.Synthesis.NambuKreinGrade0ParaKahlerBridge.nambuToThreeSector_injective
#print axioms InfoGeometry.Synthesis.NambuKreinGrade0ParaKahlerBridge.nambuToThreeSector_grade0
#print axioms InfoGeometry.Synthesis.NambuKreinGrade0ParaKahlerBridge.nambuToThreeSector_tripotent_grade0
#print axioms InfoGeometry.Synthesis.NambuKreinGrade0ParaKahlerBridge.nambuToThreeSector_preserves_carrier
#print axioms InfoGeometry.Synthesis.NambuKreinGrade0ParaKahlerBridge.nambuParaKahlerTriple_mkCanonical_eq
#print axioms InfoGeometry.Synthesis.NambuKreinGrade0ParaKahlerBridge.nambuFiveGradedGibbsObj_modularSurprisal_paraQGT_vanishing
#print axioms InfoGeometry.Synthesis.NambuKreinGrade0ParaKahlerBridge.canonicalNambuGibbsWitness_souriau_nondegenerate
#print axioms InfoGeometry.Synthesis.NambuKreinGrade0ParaKahlerBridge.waleckaNambuGibbsWitness_souriau_nondegenerate
#print axioms InfoGeometry.Synthesis.NambuKreinGrade0ParaKahlerBridge.no_direct_C0_to_C2_arrow
#print axioms FourCarrierLayerAlignmentAcceptanceTests.fourCarrier_all_matrix_carriers_noncommutative

end NoncommAndAxioms

end FourCarrierLayerAlignmentAcceptanceTests
