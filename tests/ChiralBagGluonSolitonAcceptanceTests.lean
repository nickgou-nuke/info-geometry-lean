/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import InfoGeometry.Canonical.ChiralBag2SCColorBreaking
import InfoGeometry.Canonical.ChiralBagMeissnerBirefringence
import InfoGeometry.Canonical.ChiralBagGluonSolitonSynthesis
import Lean.Util.CollectAxioms
import Lean.Elab.Command
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-!
# Chiral Bag / 2SC Gluon-Liquid Soliton Acceptance Tests & Axiom Audit

Black-box acceptance tests, concrete non-vacuous numerical/algebraic witnesses,
and programmatic `Lean.collectAxioms` / `#print axioms` verification across:
1. `InfoGeometry.Canonical.ChiralBag2SCColorBreaking` (M1)
2. `InfoGeometry.Canonical.ChiralBagMeissnerBirefringence` (M2)
3. `InfoGeometry.Canonical.ChiralBagGluonSolitonSynthesis` (M3)
-/

set_option autoImplicit false

noncomputable section

namespace ChiralBagGluonSolitonAcceptanceTests

open scoped BigOperators Matrix
open Lean Elab Command
open InfoGeometry.Algebra
open InfoGeometry.Algebra.GellMann
open InfoGeometry.Algebra.StructureConstants
open InfoGeometry.Physics.GellMannSU3
open InfoGeometry.Analysis.SelfConcordant
open InfoGeometry.OperatorAlgebra.PeirceSpine
open InfoGeometry.Canonical.ChiralBag2SCColorBreaking
open InfoGeometry.Canonical.ChiralBagMeissnerBirefringence
open InfoGeometry.Canonical.ChiralBagGluonSolitonSynthesis

attribute [local instance 100] LieRing.ofAssociativeRing

-- ============================================================================
-- Section 1: Programmatic Module-Wide `Lean.collectAxioms` & Safety Audit
-- ============================================================================

run_cmd do
  let env ← getEnv
  let targets : Array Name := #[
    `InfoGeometry.Canonical.ChiralBag2SCColorBreaking,
    `InfoGeometry.Canonical.ChiralBagMeissnerBirefringence,
    `InfoGeometry.Canonical.ChiralBagGluonSolitonSynthesis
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
    let isUnsafeRec := !info.isAxiom && name.isInternalDetail &&
      name.toString.endsWith "_unsafe_rec"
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

  let m1 := `InfoGeometry.Canonical.ChiralBag2SCColorBreaking
  let m2 := `InfoGeometry.Canonical.ChiralBagMeissnerBirefringence
  let m3 := `InfoGeometry.Canonical.ChiralBagGluonSolitonSynthesis
  let requiredDecls : Array (Name × Name) := #[
    (m1, m1 ++ `gell_mann1_gell_mann2_noncomm),
    (m1, m1 ++ `su3_matrix_noncomm_witness),
    (m1, m1 ++ `diquark_action_eps3_eq_zero_iff_mul_vec_color3_vec),
    (m1, m1 ++ `gell_mann_annihilates_diquark_iff),
    (m1, m1 ++ `gell_mann_breaks_diquark_iff),
    (m1, m1 ++ `su2_color_stabilizer_eq_span),
    (m1, m1 ++ `two_sc_three_plus_five_split),
    (m1, m1 ++ `gluon_mass_sq_entry_diag_spectrum),
    (m1, m1 ++ `gluon_mass_sq_trace_eq_casimir),
    (m1, m1 ++ `su2_unbroken_commutator_witness),
    (m1, m1 ++ `octonion_color3_diquark_anchor),
    (m2, m2 ++ `mat3_real_noncomm_witness),
    (m2, m2 ++ `cavity_pos_def_cone_det),
    (m2, m2 ++ `log_det_barrier_tendsto_at_top_as_det_zero),
    (m2, m2 ++ `cavity_barrier_blowup_as_normal_permeability_zero),
    (m2, m2 ++ `tangential_flux_proj_idempotent_and_expels_normal),
    (m2, m2 ++ `normal_flux_expulsion_from_bounded_energy),
    (m2, m2 ++ `chiral_bag_peirce_vortex_cut),
    (m2, m2 ++ `mat2_complex_noncomm_witness),
    (m2, m2 ++ `dispersion_matrix_helicity_eigenvalues),
    (m2, m2 ++ `dispersion_matrix_det_eq_prod),
    (m2, m2 ++ `birefringent_splitting_eq),
    (m2, m2 ++ `birefringent_splitting_ne_zero),
    (m2, m2 ++ `distinct_phase_velocities_sq),
    (m2, m2 ++ `distinct_phase_velocities),
    (m2, m2 ++ `helical_instability_window_massless),
    (m2, m2 ++ `helical_instability_discriminant_iff),
    (m2, m2 ++ `helical_instability_window_massive),
    (m2, m2 ++ `meissner_mass_stabilizes_chiral_instability),
    (m3, m3 ++ `ChiralBagEpistemicStage.causal_edge_acyclic),
    (m3, m3 ++ `ChiralBagEpistemicStage.non_perturbative_path_integral_not_closed),
    (m3, m3 ++ `chiral_bag_regime_strict_separation),
    (m3, m3 ++ `chiral_bag_2sc_gluon_soliton_unified_theorem)
  ]

  for (expectedOwner, decl) in requiredDecls do
    match env.getModuleIdxFor? decl with
    | none => errors := errors.push s!"Missing required declaration: {decl}"
    | some idx =>
      let owner := env.header.moduleNames[idx.toNat]!
      if owner != expectedOwner then
        errors := errors.push s!"Declaration {decl} owned by {owner}, expected {expectedOwner}"

  let allAxiomsSorted := allAxioms.qsort Name.lt
  logInfo (m!"AUDIT_SUMMARY|total={totalDecls}|disallowed={disallowedAxiomCount}|" ++
    m!"unsafe={unsafeCount}|axioms={allAxiomsSorted}")
  unless errors.isEmpty do
    throwError (String.intercalate "\n" errors.toList)

-- ============================================================================
-- Section 2: Trap T16 Non-Commutativity Witnesses
-- ============================================================================

section TrapT16Witnesses

theorem t16_su3_mat3_complex :
    ∃ A B : Matrix (Fin 3) (Fin 3) ℂ, A * B ≠ B * A :=
  su3_matrix_noncomm_witness

theorem t16_mat3_real :
    (∃ A B : Matrix (Fin 3) (Fin 3) ℝ, A * B ≠ B * A) ∧
      normalFluxProj * cavityShear3 ≠ cavityShear3 * normalFluxProj :=
  mat3_real_noncomm_witness

theorem t16_mat2_complex :
    (∃ A B : Matrix (Fin 2) (Fin 2) ℂ, A * B ≠ B * A) ∧
      sigma1Mat * sigma2Mat ≠ sigma2Mat * sigma1Mat :=
  mat2_complex_noncomm_witness

end TrapT16Witnesses

-- ============================================================================
-- Section 3: R2 / M1 2SC Color Breaking & Non-Abelian Gluon Acceptance Checks
-- ============================================================================

section R2ColorBreakingAcceptance

example :
    (diquarkAction (gellMann 0).val diquarkEps3 = 0 ∧ gellMann 0 ∈ su2ColorStabilizer) ∧
    (diquarkAction (gellMann 1).val diquarkEps3 = 0 ∧ gellMann 1 ∈ su2ColorStabilizer) ∧
    (diquarkAction (gellMann 2).val diquarkEps3 = 0 ∧ gellMann 2 ∈ su2ColorStabilizer) := by
  refine ⟨⟨(gell_mann_annihilates_diquark_iff 0).1.mpr (by decide),
      (gell_mann_annihilates_diquark_iff 0).2.mpr (by decide)⟩,
    ⟨(gell_mann_annihilates_diquark_iff 1).1.mpr (by decide),
      (gell_mann_annihilates_diquark_iff 1).2.mpr (by decide)⟩,
    ⟨(gell_mann_annihilates_diquark_iff 2).1.mpr (by decide),
      (gell_mann_annihilates_diquark_iff 2).2.mpr (by decide)⟩⟩

example :
    diquarkAction (gellMann 3).val diquarkEps3 ≠ 0 ∧
    diquarkAction (gellMann 4).val diquarkEps3 ≠ 0 ∧
    diquarkAction (gellMann 5).val diquarkEps3 ≠ 0 ∧
    diquarkAction (gellMann 6).val diquarkEps3 ≠ 0 ∧
    diquarkAction (gellMann 7).val diquarkEps3 ≠ 0 := by
  refine ⟨(gell_mann_breaks_diquark_iff 3).mpr (by decide),
    (gell_mann_breaks_diquark_iff 4).mpr (by decide),
    (gell_mann_breaks_diquark_iff 5).mpr (by decide),
    (gell_mann_breaks_diquark_iff 6).mpr (by decide),
    (gell_mann_breaks_diquark_iff 7).mpr (by decide)⟩

example :
    ⁅gellMann1, gellMann2⁆ = (2 : ℝ) • gellMann3 ∧
    ⁅gellMann1, gellMann2⁆ ≠ 0 ∧
    StructureConstants.f 0 1 2 = 2 ∧
    StructureConstants.f 0 1 2 ≠ 0 ∧
    gl1 * gl2 - gl2 * gl1 = (2 * Complex.I) • gl3 := by
  have h := su2_unbroken_commutator_witness
  exact ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.2.2⟩

example :
    unbrokenIndices.card = 3 ∧
    brokenIndices.card = 5 ∧
    Module.finrank ℝ su2ColorStabilizer = 3 ∧
    gluonMassSqEntry 0 0 = 0 ∧
    gluonMassSqEntry 1 1 = 0 ∧
    gluonMassSqEntry 2 2 = 0 ∧
    gluonMassSqEntry 3 3 = 1 ∧
    gluonMassSqEntry 4 4 = 1 ∧
    gluonMassSqEntry 5 5 = 1 ∧
    gluonMassSqEntry 6 6 = 1 ∧
    gluonMassSqEntry 7 7 = (4 / 3 : ℝ) ∧
    (∑ a : Fin 8, gluonMassSqEntry a a) = (16 / 3 : ℝ) := by
  have hs := two_sc_three_plus_five_split
  refine ⟨hs.1, hs.2.1, su2_color_stabilizer_eq_span.2.2, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    gluon_mass_sq_trace_eq_casimir.1⟩
  · simpa [unbrokenIndices] using (gluon_mass_sq_entry_diag_spectrum 0 0).1
  · simpa [unbrokenIndices] using (gluon_mass_sq_entry_diag_spectrum 1 1).1
  · simpa [unbrokenIndices] using (gluon_mass_sq_entry_diag_spectrum 2 2).1
  · simpa [unbrokenIndices] using (gluon_mass_sq_entry_diag_spectrum 3 3).1
  · simpa [unbrokenIndices] using (gluon_mass_sq_entry_diag_spectrum 4 4).1
  · simpa [unbrokenIndices] using (gluon_mass_sq_entry_diag_spectrum 5 5).1
  · simpa [unbrokenIndices] using (gluon_mass_sq_entry_diag_spectrum 6 6).1
  · simpa [unbrokenIndices] using (gluon_mass_sq_entry_diag_spectrum 7 7).1

end R2ColorBreakingAcceptance

-- ============================================================================
-- Section 4: R3.1 / M2 Cavity Log-Det Boundary & Flux Expulsion Acceptance
-- ============================================================================

section R3CavityAcceptance

private def sampleCavityCone : PosDefCone 3 :=
  cavityPosDefCone (1 / 10) 1 (by norm_num) (by norm_num)

private def sampleFluxB : Fin 3 → ℝ :=
  ![5, 3, -4]

private def sampleTangentialB : Fin 3 → ℝ :=
  ![0, 3, -4]

example :
    sampleCavityCone.mat.det = 1 / 10 ∧
    (∀ B : Fin 3 → ℝ, radialNormalVec ⬝ᵥ (tangentialFluxProj.mulVec B) = 0) ∧
    radialNormalVec ⬝ᵥ (tangentialFluxProj.mulVec sampleFluxB) = 0 ∧
    tangentialFluxProj.mulVec sampleFluxB = ![0, 3, -4] := by
  refine ⟨?_, tangential_flux_proj_idempotent_and_expels_normal.2.2,
    tangential_flux_proj_idempotent_and_expels_normal.2.2 sampleFluxB, ?_⟩
  · have hdet := cavity_pos_def_cone_det (1 / 10) 1 (by norm_num) (by norm_num)
    change (cavityPosDefCone (1 / 10) 1 (by norm_num) (by norm_num)).mat.det = 1 / 10
    rw [hdet]
    norm_num
  · ext i
    fin_cases i <;>
      simp [sampleFluxB, tangentialFluxProj, normalFluxProj, Matrix.mulVec, dotProduct,
        Fin.sum_univ_three]

example :
    radialNormalVec ⬝ᵥ sampleTangentialB = 0 ∧
    sampleTangentialB 0 = 0 ∧
    tangentialFluxProj.mulVec sampleTangentialB = sampleTangentialB := by
  refine normal_flux_expulsion_from_bounded_energy 1 (by norm_num) sampleTangentialB ?_
  refine ⟨25, ?_⟩
  intro epsR _
  simp [cavityFieldEnergy, sampleTangentialB]
  norm_num

end R3CavityAcceptance

-- ============================================================================
-- Section 5: R3.2 / M2 Helicity Dispersion, Birefringence & Instability Windows
-- ============================================================================

section R3BirefringenceAcceptance

example :
    omegaMinusSq 1 0 2 = -1 ∧
    omegaMinusSq 1 0 2 < 0 ∧
    (0 < (1 : ℝ) ∧ (1 : ℝ) < 2) := by
  have hw : omegaMinusSq 1 0 2 = -1 := by
    unfold omegaMinusSq omegaSq
    norm_num
  have hlt : omegaMinusSq 1 0 2 < 0 := by rw [hw]; norm_num
  exact ⟨hw, hlt, (helical_instability_window_massless 1 2 (by norm_num)).mp hlt⟩

example :
    omegaPlusSq 1 2 2 = 7 ∧
    omegaMinusSq 1 2 2 = 3 ∧
    0 ≤ omegaPlusSq 1 2 2 ∧
    0 ≤ omegaMinusSq 1 2 2 := by
  have hp : omegaPlusSq 1 2 2 = 7 := by unfold omegaPlusSq omegaSq; norm_num
  have hm : omegaMinusSq 1 2 2 = 3 := by unfold omegaMinusSq omegaSq; norm_num
  have hstab := meissner_mass_stabilizes_chiral_instability 1 2 2 (by norm_num)
  exact ⟨hp, hm, hstab.1, hstab.2⟩

example :
    omegaPlusSq 1 2 1 = 6 ∧
    omegaMinusSq 1 2 1 = 4 ∧
    (dispersionMatrix 1 2 1).det = (24 : ℂ) ∧
    omegaPlusSq 1 2 1 - omegaMinusSq 1 2 1 = 2 ∧
    Real.sqrt (omegaPlusSq 1 2 1) / 1 ≠ Real.sqrt (omegaMinusSq 1 2 1) / 1 ∧
    Real.sqrt 6 ≠ (2 : ℝ) := by
  have hp : omegaPlusSq 1 2 1 = 6 := by unfold omegaPlusSq omegaSq; norm_num
  have hm : omegaMinusSq 1 2 1 = 4 := by unfold omegaMinusSq omegaSq; norm_num
  have hdet : (dispersionMatrix 1 2 1).det = (24 : ℂ) := by
    rw [dispersion_matrix_det_eq_prod, hp, hm]
    norm_num
  have hsplit : omegaPlusSq 1 2 1 - omegaMinusSq 1 2 1 = 2 := by
    rw [birefringent_splitting_eq]
    norm_num
  have hvel := distinct_phase_velocities_sqrt_branch 1 2 1
    (by norm_num) (by norm_num) (by rw [hp]; norm_num) (by rw [hm]; norm_num)
  have hvp : (1 * Real.sqrt 6) ^ 2 = omegaPlusSq 1 2 1 := by
    rw [hp, one_mul, Real.sq_sqrt (by norm_num)]
  have hvm : (1 * (2 : ℝ)) ^ 2 = omegaMinusSq 1 2 1 := by
    rw [hm]
    norm_num
  have hne : Real.sqrt 6 ≠ (2 : ℝ) :=
    distinct_phase_velocities 1 2 1 (Real.sqrt 6) 2 (by norm_num) (by norm_num) hvp hvm
  exact ⟨hp, hm, hdet, hsplit, hvel, hne⟩

end R3BirefringenceAcceptance

-- ============================================================================
-- Section 6: M3 Epistemic Boundary, Strict Separation & Unified Synthesis
-- ============================================================================

section M3EpistemicAcceptance

#eval ChiralBagEpistemicStage.isKernelClosed .algebraicSU3To2SCColorBreaking
#eval ChiralBagEpistemicStage.isKernelClosed .cavityLogDetMeissnerBoundary
#eval ChiralBagEpistemicStage.isKernelClosed .effectiveChernSimonsBirefringence
#eval ChiralBagEpistemicStage.isKernelClosed .nonPerturbativeQCDPathIntegralDebt

example :
    ChiralBagEpistemicStage.isKernelClosed .nonPerturbativeQCDPathIntegralDebt = false ∧
    ChiralBagEpistemicStage.isKernelClosed .algebraicSU3To2SCColorBreaking = true ∧
    ChiralBagEpistemicStage.isKernelClosed .cavityLogDetMeissnerBoundary = true ∧
    ChiralBagEpistemicStage.isKernelClosed .effectiveChernSimonsBirefringence = true ∧
    ¬ Relation.TransGen ChiralBagEpistemicStage.causalEdge
        .nonPerturbativeQCDPathIntegralDebt .nonPerturbativeQCDPathIntegralDebt :=
  ⟨ChiralBagEpistemicStage.non_perturbative_path_integral_not_closed.1,
    ChiralBagEpistemicStage.non_perturbative_path_integral_not_closed.2.1,
    ChiralBagEpistemicStage.non_perturbative_path_integral_not_closed.2.2.1,
    ChiralBagEpistemicStage.non_perturbative_path_integral_not_closed.2.2.2,
    ChiralBagEpistemicStage.causal_edge_acyclic .nonPerturbativeQCDPathIntegralDebt⟩

example :
    omegaMinusSq (3 / 2) canonicalChiralBagSolitonParameters.mg
      canonicalChiralBagSolitonParameters.kappa < 0 ∧
    (∀ k : ℝ, 0 ≤ omegaMinusSq k stabilizedChiralBagSolitonParameters.mg
      stabilizedChiralBagSolitonParameters.kappa) ∧
    Module.finrank ℝ su2ColorStabilizer = 3 := by
  have hsep := chiral_bag_regime_strict_separation
  refine ⟨?_, fun k => (hsep.2.1 k).2, hsep.2.2.1⟩
  unfold canonicalChiralBagSolitonParameters omegaMinusSq omegaSq
  norm_num

example :
    ChiralBagEpistemicStage.isKernelClosed .nonPerturbativeQCDPathIntegralDebt = false ∧
    Module.finrank ℝ su2ColorStabilizer = 3 ∧
    StructureConstants.f 0 1 2 = 2 ∧
    (cavityPosDefCone canonicalChiralBagSolitonParameters.epsR
      canonicalChiralBagSolitonParameters.epsT
      canonicalChiralBagSolitonParameters.hR
      canonicalChiralBagSolitonParameters.hT).mat.det = 1 ∧
    omegaPlusSq 1 canonicalChiralBagSolitonParameters.mg
      canonicalChiralBagSolitonParameters.kappa -
      omegaMinusSq 1 canonicalChiralBagSolitonParameters.mg
      canonicalChiralBagSolitonParameters.kappa = 6 := by
  have hU := chiral_bag_2sc_gluon_soliton_unified_theorem
    canonicalChiralBagSolitonParameters 1 (by norm_num) sampleTangentialB
    ⟨25, fun epsR _ => by
      simp [cavityFieldEnergy, sampleTangentialB, canonicalChiralBagSolitonParameters]
      norm_num⟩
  refine ⟨hU.1.2, hU.2.1.2.1, hU.2.2.1.2.2.1, ?_, ?_⟩
  · simpa [canonicalChiralBagSolitonParameters] using hU.2.2.2.1.1
  · have hsplit := hU.2.2.2.2.2.2.1
    unfold canonicalChiralBagSolitonParameters at hsplit ⊢
    linarith

end M3EpistemicAcceptance

-- ============================================================================
-- Section 7: Flagship `#print axioms` Checks (M1, M2, M3)
-- ============================================================================

#print axioms gell_mann1_gell_mann2_noncomm
#print axioms su3_matrix_noncomm_witness
#print axioms diquark_action_eps3_eq_zero_iff_mul_vec_color3_vec
#print axioms gell_mann_annihilates_diquark_iff
#print axioms gell_mann_breaks_diquark_iff
#print axioms su2_color_stabilizer_eq_span
#print axioms two_sc_three_plus_five_split
#print axioms gluon_mass_sq_entry_diag_spectrum
#print axioms gluon_mass_sq_trace_eq_casimir
#print axioms su2_unbroken_commutator_witness
#print axioms octonion_color3_diquark_anchor

#print axioms mat3_real_noncomm_witness
#print axioms cavity_pos_def_cone_det
#print axioms log_det_barrier_tendsto_at_top_as_det_zero
#print axioms cavity_barrier_blowup_as_normal_permeability_zero
#print axioms tangential_flux_proj_idempotent_and_expels_normal
#print axioms normal_flux_expulsion_from_bounded_energy
#print axioms chiral_bag_peirce_vortex_cut
#print axioms mat2_complex_noncomm_witness
#print axioms dispersion_matrix_helicity_eigenvalues
#print axioms dispersion_matrix_det_eq_prod
#print axioms birefringent_splitting_eq
#print axioms birefringent_splitting_ne_zero
#print axioms distinct_phase_velocities_sq
#print axioms distinct_phase_velocities
#print axioms helical_instability_window_massless
#print axioms helical_instability_discriminant_iff
#print axioms helical_instability_window_massive
#print axioms meissner_mass_stabilizes_chiral_instability

#print axioms ChiralBagEpistemicStage.causal_edge_acyclic
#print axioms ChiralBagEpistemicStage.non_perturbative_path_integral_not_closed
#print axioms chiral_bag_regime_strict_separation
#print axioms chiral_bag_2sc_gluon_soliton_unified_theorem

end ChiralBagGluonSolitonAcceptanceTests

end noncomputable section
