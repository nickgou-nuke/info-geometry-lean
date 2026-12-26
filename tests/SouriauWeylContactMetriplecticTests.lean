/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import InfoGeometry.Canonical.SouriauWeylContactMetriplectic
import InfoGeometry.Physics.SouriauWeylContactMetriplecticWitness
import Lean.Util.CollectAxioms
import Lean.Elab.Command
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-!
# Black-Box Acceptance & Axiom-Audit Tests: Souriau–Weyl–Contact–Metriplectic Entropodynamics

Independent acceptance and regression suite for Milestone M3 verifying:
1. Programmatic `Lean.collectAxioms` and safety (`isUnsafe`/`isPartial`) audit over
   `SouriauWeylContactMetriplectic`, `SouriauWeylContactMetriplecticWitness`,
   `SouriauWeylEntropodynamics`, and `EntropodynamicThreeWaySplit`.
2. Trap T16 non-commutativity witnesses over `Matrix (Fin 2) (Fin 2) ℝ` and
   `Matrix (Fin 3) (Fin 3) ℝ`.
3. Black-box acceptance probes exercising:
   - `souriauWeylMetriplecticSystem`, `souriauPoisson_modularScore_casimir`,
     `kuboMetricBracket_H_casimir`, `souriauWeylMetriplectic_entropy_production_of_iso`,
   - `dynamical_three_way_metriplectic_decomposition`,
   - `contactForm_reeb`, `contact_splitting`, `weylCenter_mem_ker_contactForm`,
     `weylShift_mem_ker_contactForm`,
   - `fin2_nonequilibrium_metriplectic_witness`, `fin2_equilibrium_vanishing_witness`,
     `fin2_contact_nonvanishing_witness`, `fin3_nonequilibrium_metriplectic_witness`,
     `fin3_dynamical_three_way_witness`,
   - `Inhabited (SouriauWeylContactMetriplecticData (Fin 1))`.
4. Explicit `#print axioms` checks for all key exported M3 theorems.
-/

set_option autoImplicit false

noncomputable section

namespace SouriauWeylContactMetriplecticTests

open KuboMoriBogoliubov
open InfoGeometry.Canonical
open InfoGeometry.Canonical.CoarseGrainedOrbitFibration
open InfoGeometry.Canonical.SouriauBKMPeirceReduction
open InfoGeometry.Canonical.SouriauWeylEntropodynamics
open InfoGeometry.Canonical.EntropodynamicThreeWaySplit
open InfoGeometry.Canonical.SouriauWeylContactMetriplectic
open InfoGeometry.Physics.SouriauWeylContactMetriplecticWitness

-- ============================================================================
-- Section 1: Programmatic Module-Wide `Lean.collectAxioms` & Safety Audit
-- ============================================================================

section ModuleAxiomAudit

open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let targets : Array Name := #[
    `InfoGeometry.Canonical.SouriauWeylContactMetriplectic,
    `InfoGeometry.Physics.SouriauWeylContactMetriplecticWitness,
    `InfoGeometry.Canonical.SouriauWeylEntropodynamics,
    `InfoGeometry.Canonical.EntropodynamicThreeWaySplit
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
    logInfo m!"M3_AUDITED_MODULE_COUNT {targets[i]!}: {c}"
  logInfo m!"SOURIAU_WEYL_CONTACT_METRIPLECTIC_TOTAL_AUDIT_COUNT: {totalCount}"
  logInfo m!"SOURIAU_WEYL_CONTACT_METRIPLECTIC_AUDIT_AXIOMS: {allAxioms.qsort Name.lt}"

end ModuleAxiomAudit

-- ============================================================================
-- Section 2: Trap T16 Non-Commutativity Witnesses
-- ============================================================================

section TrapT16Witnesses

theorem t16_noncomm_2x2_real :
    ∃ A B : Matrix (Fin 2) (Fin 2) ℝ, A * B ≠ B * A :=
  souriauWeylContactMetriplectic_matrix2_noncomm_witness

theorem t16_noncomm_3x3_real :
    ∃ A B : Matrix (Fin 3) (Fin 3) ℝ, A * B ≠ B * A :=
  witness_matrix3_noncomm

end TrapT16Witnesses

-- ============================================================================
-- Section 3: Acceptance Probes for Metriplectic, Dynamical Split & Contact
-- ============================================================================

section AcceptanceProbes

/-- Black-box check of `souriauWeylMetriplecticSystem` laws, Casimir degeneracies,
Weyl invariance, and iso-entropic entropy production on `rho2` and `H2`. -/
theorem probe_metriplectic_structure_and_casimirs (F : Matrix (Fin 2) (Fin 2) ℝ)
    (cH cF cG : ℝ) :
    let sys := souriauWeylMetriplecticSystem rho2 H2 1 (by norm_num)
    sys.poisson (modularScore rho2) F = 0 ∧
    sys.metric H2 F = 0 ∧
    sys.poisson H2 H2 + sys.metric H2 (modularScore rho2) = 0 ∧
    souriauPoisson rho2 (modularScore rho2) F = 0 ∧
    kuboMetricBracket rho2 H2 1 H2 F = 0 ∧
    kuboMetricBracket rho2 (H2 + cH • (1 : Matrix (Fin 2) (Fin 2) ℝ)) 1
        (F + cF • (1 : Matrix (Fin 2) (Fin 2) ℝ))
        (H2 + cG • (1 : Matrix (Fin 2) (Fin 2) ℝ)) =
      kuboMetricBracket rho2 H2 1 F H2 ∧
    (sys.poisson (modularScore rho2) H2 + sys.metric (modularScore rho2) (modularScore rho2) =
      1 * densityMetric rho2 (entropyGradient rho2) (entropyGradient rho2) ∧
      0 < sys.poisson (modularScore rho2) H2 +
        sys.metric (modularScore rho2) (modularScore rho2)) := by
  dsimp only
  let sys := souriauWeylMetriplecticSystem rho2 H2 1 (by norm_num)
  have hiso := souriauWeylMetriplectic_entropy_production_of_iso rho2 H2 1 (by norm_num)
    H2_meanScore_rho2 H2_iso_rho2
  have hne : rho2.eigenvalues 0 ≠ rho2.eigenvalues 1 := by
    simp [rho2]
    norm_num
  refine ⟨souriauPoisson_modularScore_casimir rho2 F,
    kuboMetricBracket_H_casimir rho2 H2 1 F,
    sys.energy_conservation,
    souriauPoisson_modularScore_casimir rho2 F,
    kuboMetricBracket_H_casimir rho2 H2 1 F,
    kuboMetricBracket_weyl_invariant rho2 H2 F H2 1 cH cF cG,
    hiso.1, hiso.2.2.mpr ⟨by norm_num, 0, 1, hne⟩⟩

/-- Black-box check of `dynamical_three_way_metriplectic_decomposition` on `rho3` and
`ρ_dot := E01_3 + E10_3 + entropyGradient rho3`. -/
theorem probe_dynamical_three_way_decomposition :
    let ρ_dot := E01_3 + E10_3 + entropyGradient rho3
    let A := orbitGenerator rho3.eigenvalues ρ_dot
    let L_iso := inverseResponse rho3 (isoPart rho3 ρ_dot)
    let γ := radialCoefficient rho3 ρ_dot
    let Ξ_ρ := entropyGradient rho3
    ρ_dot = (A * rho3.densityMatrix - rho3.densityMatrix * A) +
        kuboResponse rho3 L_iso + γ • Ξ_ρ ∧
      densityMetric rho3 (A * rho3.densityMatrix - rho3.densityMatrix * A)
        (kuboResponse rho3 L_iso) = 0 ∧
      densityMetric rho3 (A * rho3.densityMatrix - rho3.densityMatrix * A)
        (γ • Ξ_ρ) = 0 ∧
      densityMetric rho3 (kuboResponse rho3 L_iso) (γ • Ξ_ρ) = 0 ∧
      entropyDifferential rho3 ρ_dot = γ * densityMetric rho3 Ξ_ρ Ξ_ρ ∧
      0 < entropyDifferential rho3 ρ_dot := by
  have hw := fin3_dynamical_three_way_witness
  have htr : Matrix.trace (E01_3 + E10_3 + entropyGradient rho3) = 0 := hw.1
  have hdec := dynamical_three_way_metriplectic_decomposition rho3
    (E01_3 + E10_3 + entropyGradient rho3) htr
  exact ⟨hdec.1, hdec.2.2.2.2.1, hdec.2.2.2.2.2.1, hdec.2.2.2.2.2.2.1,
    hdec.2.2.2.2.2.2.2.1, hw.2.2.2⟩

/-- Black-box check of thermodynamic contact geometry (`contactForm_reeb`,
`contactDifferential_reeb_left`, `contactDifferential_reeb_right`, `contact_splitting`,
`weylCenter_mem_ker_contactForm`, `weylShift_mem_ker_contactForm`). -/
theorem probe_thermodynamic_contact_geometry
    (v : ThermodynamicContactSpace (Fin 2)) (H : Matrix (Fin 2) (Fin 2) ℝ) (c : ℝ) :
    contactForm rho2.densityMatrix (reebVector (n := Fin 2)) = 1 ∧
    contactDifferential rho2 reebVector v = 0 ∧
    contactDifferential rho2 v reebVector = 0 ∧
    (v = horizPart rho2.densityMatrix v +
        contactForm rho2.densityMatrix v • reebVector ∧
      contactForm rho2.densityMatrix (horizPart rho2.densityMatrix v) = 0) ∧
    contactForm rho2.densityMatrix (0, weylCenter rho2.densityMatrix H) = 0 ∧
    contactForm rho2.densityMatrix (c, c • (1 : Matrix (Fin 2) (Fin 2) ℝ)) = 0 := by
  have hsplit := contact_splitting rho2.densityMatrix v
  have htr2 : Matrix.trace rho2.densityMatrix = 1 := by
    simp [FaithfulDensityState.densityMatrix, rho2, Fin.sum_univ_two]
    norm_num
  exact ⟨contactForm_reeb rho2.densityMatrix,
    contactDifferential_reeb_left rho2 v,
    contactDifferential_reeb_right rho2 v,
    hsplit,
    weylCenter_mem_ker_contactForm rho2.densityMatrix H htr2,
    weylShift_mem_ker_contactForm rho2.densityMatrix htr2 c⟩

/-- Black-box check of all `Fin 2` and `Fin 3` witnesses and `Inhabited` instance (Trap T17). -/
theorem probe_finite_witnesses_and_inhabited
    (H ρ_dot : Matrix (Fin 2) (Fin 2) ℝ) :
    (H2 * F2 ≠ F2 * H2 ∧
      0 < (souriauWeylMetriplecticSystem rho2 H2 1 (by norm_num)).poisson (modularScore rho2) H2 +
        (souriauWeylMetriplecticSystem rho2 H2 1 (by norm_num)).metric
          (modularScore rho2) (modularScore rho2)) ∧
    (entropyGradient rho2Eq = 0 ∧
      (souriauWeylMetriplecticSystem rho2Eq H 1 (by norm_num)).poisson (modularScore rho2Eq) H +
        (souriauWeylMetriplecticSystem rho2Eq H 1 (by norm_num)).metric
          (modularScore rho2Eq) (modularScore rho2Eq) = 0 ∧
      radialPart rho2Eq ρ_dot = 0) ∧
    (contactForm rho2.densityMatrix (0, E01_2) = 0 ∧
      contactDifferential rho2 (0, E01_2) (0, E10_2) ≠ 0) ∧
    (H3 * F3 ≠ F3 * H3 ∧
      0 < (souriauWeylMetriplecticSystem rho3 H3 1 (by norm_num)).poisson (modularScore rho3) H3 +
        (souriauWeylMetriplecticSystem rho3 H3 1 (by norm_num)).metric
          (modularScore rho3) (modularScore rho3) ∧
      0 < entropyDifferential rho3 (E01_3 + E10_3 + entropyGradient rho3)) ∧
    ((default : SouriauWeylContactMetriplecticData (Fin 1)).metriplecticSystem.poisson
        (default : SouriauWeylContactMetriplecticData (Fin 1)).H
        (default : SouriauWeylContactMetriplecticData (Fin 1)).H +
      (default : SouriauWeylContactMetriplecticData (Fin 1)).metriplecticSystem.metric
        (default : SouriauWeylContactMetriplecticData (Fin 1)).H
        (modularScore (default : SouriauWeylContactMetriplecticData (Fin 1)).rho) = 0 ∧
      (default : SouriauWeylContactMetriplecticData (Fin 1)).alpha
        (reebVector (n := Fin 1)) = 1) := by
  have w2 := fin2_nonequilibrium_metriplectic_witness 1 (by norm_num)
  have w2eq := fin2_equilibrium_vanishing_witness H ρ_dot 1 (by norm_num)
  have w2c := fin2_contact_nonvanishing_witness
  have w3 := fin3_nonequilibrium_metriplectic_witness 1 (by norm_num)
  have w3dyn := fin3_dynamical_three_way_witness
  let d : SouriauWeylContactMetriplecticData (Fin 1) := default
  refine ⟨⟨w2.1, w2.2.2.2⟩, w2eq, ⟨w2c.1, w2c.2.2.2.1⟩, ⟨w3.1, w3.2.2.2, w3dyn.2.2.2⟩,
    d.metriplecticSystem.energy_conservation, contactForm_reeb d.rho.densityMatrix⟩

end AcceptanceProbes

-- ============================================================================
-- Section 4: Explicit `#print axioms` Checks for Key Exported M3 Theorems
-- ============================================================================

section AxiomPrints

#print axioms InfoGeometry.Canonical.SouriauWeylContactMetriplectic.souriauPoisson_skew
#print axioms InfoGeometry.Canonical.SouriauWeylContactMetriplectic.souriauPoisson_self
#print axioms InfoGeometry.Canonical.SouriauWeylContactMetriplectic.souriauPoisson_modularScore_casimir
#print axioms InfoGeometry.Canonical.SouriauWeylContactMetriplectic.souriauPoisson_weylCenter_invariant
#print axioms InfoGeometry.Canonical.SouriauWeylContactMetriplectic.kuboMetricBracket_symm
#print axioms InfoGeometry.Canonical.SouriauWeylContactMetriplectic.kuboMetricBracket_H_casimir
#print axioms InfoGeometry.Canonical.SouriauWeylContactMetriplectic.kuboMetricBracket_nonneg
#print axioms InfoGeometry.Canonical.SouriauWeylContactMetriplectic.kuboMetricBracket_weyl_invariant
#print axioms InfoGeometry.Canonical.SouriauWeylContactMetriplectic.souriauWeylMetriplecticSystem
#print axioms InfoGeometry.Canonical.SouriauWeylContactMetriplectic.souriauWeylMetriplectic_energy_conservation
#print axioms InfoGeometry.Canonical.SouriauWeylContactMetriplectic.souriauWeylMetriplectic_entropy_production
#print axioms InfoGeometry.Canonical.SouriauWeylContactMetriplectic.souriauWeylMetriplectic_entropy_production_of_iso
#print axioms InfoGeometry.Canonical.SouriauWeylContactMetriplectic.dynamical_three_way_metriplectic_decomposition
#print axioms InfoGeometry.Canonical.SouriauWeylContactMetriplectic.dynamical_entropy_matches_metriplectic_of_iso
#print axioms InfoGeometry.Canonical.SouriauWeylContactMetriplectic.contactForm_reeb
#print axioms InfoGeometry.Canonical.SouriauWeylContactMetriplectic.contactDifferential_reeb_left
#print axioms InfoGeometry.Canonical.SouriauWeylContactMetriplectic.contactDifferential_reeb_right
#print axioms InfoGeometry.Canonical.SouriauWeylContactMetriplectic.contact_splitting
#print axioms InfoGeometry.Canonical.SouriauWeylContactMetriplectic.weylCenter_mem_ker_contactForm
#print axioms InfoGeometry.Canonical.SouriauWeylContactMetriplectic.weylShift_mem_ker_contactForm
#print axioms InfoGeometry.Canonical.SouriauWeylContactMetriplectic.souriauWeylContactMetriplectic_matrix2_noncomm_witness
#print axioms InfoGeometry.Physics.SouriauWeylContactMetriplecticWitness.fin2_nonequilibrium_metriplectic_witness
#print axioms InfoGeometry.Physics.SouriauWeylContactMetriplecticWitness.fin2_equilibrium_vanishing_witness
#print axioms InfoGeometry.Physics.SouriauWeylContactMetriplecticWitness.fin2_contact_nonvanishing_witness
#print axioms InfoGeometry.Physics.SouriauWeylContactMetriplecticWitness.fin3_nonequilibrium_metriplectic_witness
#print axioms InfoGeometry.Physics.SouriauWeylContactMetriplecticWitness.fin3_contact_nonvanishing_witness
#print axioms InfoGeometry.Physics.SouriauWeylContactMetriplecticWitness.fin3_dynamical_three_way_witness
#print axioms InfoGeometry.Physics.SouriauWeylContactMetriplecticWitness.witness_matrix2_noncomm
#print axioms InfoGeometry.Physics.SouriauWeylContactMetriplecticWitness.witness_matrix3_noncomm
#print axioms t16_noncomm_2x2_real
#print axioms t16_noncomm_3x3_real
#print axioms probe_metriplectic_structure_and_casimirs
#print axioms probe_dynamical_three_way_decomposition
#print axioms probe_thermodynamic_contact_geometry
#print axioms probe_finite_witnesses_and_inhabited

end AxiomPrints

end SouriauWeylContactMetriplecticTests

end
