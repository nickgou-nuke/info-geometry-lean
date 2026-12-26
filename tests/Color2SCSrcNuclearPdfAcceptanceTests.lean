/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/

import InfoGeometry.Physics.ColorSuperconductivity2SC
import InfoGeometry.Nuclear.SRCNuclearPDF
import InfoGeometry.Synthesis.Color2SCAndSRCNuclearBridge
import Lean.Util.CollectAxioms
import Lean.Elab.Command
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Black-Box Acceptance Tests: `ColorSuperconductivity2SC`, `SRCNuclearPDF`, and `Color2SCAndSRCNuclearBridge`

Independent black-box acceptance suite verifying:
1. Programmatic `Lean.collectAxioms` and safety audit across ALL declarations in
   `InfoGeometry.Physics.ColorSuperconductivity2SC`, `InfoGeometry.Nuclear.SRCNuclearPDF`,
   and `InfoGeometry.Synthesis.Color2SCAndSRCNuclearBridge`, confirming zero
   `unsafe`/`partial` declarations and all axioms strictly within
   `[propext, Classical.choice, Quot.sound]`.
2. Trap T16 non-commutativity witnesses on `Matrix (Fin 2) (Fin 2) ℂ` and `Matrix (Fin 3) (Fin 3) ℂ`.
3. Black-box behavioral checks across:
   - R1 (`ColorSuperconductivity2SC`): SU(2) stabilizer & diquark invariance, `fermiDirac_antitone`,
     `thermalTerm_tendsto_zeroTemp`, `zeroTemp_color12_independent_of_muI`,
     `color12Integrand_hasDerivAt_gap`, positive-sign `isospinDensityIntegrand_hasDerivAt`,
     `isospinDensityIntegrand_nonneg`, `mixedPhase_exact_volume_fraction`, Landau coexistence/gap/jump,
     and `NJLGluonMeissnerBridge` instantiated with concrete nonzero `su3` elements.
   - R2 (`SRCNuclearPDF`): `src_unpaired_isospin_excess`, gluon/parton momentum fractions,
     `nuclear_gluonMomentumFraction_eq`, `sumRule_gluon_quark_balance`,
     `gluonRatio_isoscalar_linear_in_C`, `bjorkenW2_gt_iff` across all three regimes
     (`-(Wmin^2 - MN^2) < Q2 < 0`, `Q2 = 0`, `0 < Q2`), `nCTEQAdep_tendsto_asymptotic`,
     and corrected `gaussianSmearingKernel` normalization + Gaussian integral `= 1`.
   - R3 (`Color2SCAndSRCNuclearBridge`): `witnessColor2SCAndSRCState_asymmetry` and
     `pnSRC_and_mixedPhase_coexistence`.
4. Explicit `#print axioms` checks on key updated and headline declarations.
-/

set_option autoImplicit false

noncomputable section

namespace Color2SCSrcNuclearPdfAcceptanceTests

open Filter Matrix MeasureTheory
open scoped Topology

-- ============================================================================
-- Section 1: Programmatic Module-Wide `Lean.collectAxioms` & Safety Audit
-- ============================================================================

section ModuleAxiomAudit

open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let targets : Array Name :=
    #[ `InfoGeometry.Physics.ColorSuperconductivity2SC
     , `InfoGeometry.Nuclear.SRCNuclearPDF
     , `InfoGeometry.Synthesis.Color2SCAndSRCNuclearBridge
     ]
  for target in targets do
    unless env.header.moduleNames.contains target do
      throwError "Required module not imported: {target}"
  let requiredDecls : Array Name :=
    #[ `ColorSuperconductivity2SC.su3_stabilizes_color3_iff_su2
     , `ColorSuperconductivity2SC.su2_preserves_diquarkTensor
     , `ColorSuperconductivity2SC.fermiDirac_antitone
     , `ColorSuperconductivity2SC.thermalTerm_tendsto_zeroTemp
     , `ColorSuperconductivity2SC.zeroTemp_color12_independent_of_muI
     , `ColorSuperconductivity2SC.color12Integrand_hasDerivAt_gap
     , `ColorSuperconductivity2SC.isospinDensityIntegrand
     , `ColorSuperconductivity2SC.isospinDensityIntegrand_hasDerivAt
     , `ColorSuperconductivity2SC.isospinDensityIntegrand_nonneg
     , `ColorSuperconductivity2SC.mixedPhase_exact_volume_fraction
     , `ColorSuperconductivity2SC.landau_first_order_coexistence
     , `ColorSuperconductivity2SC.landau_first_order_gap_exists
     , `ColorSuperconductivity2SC.landau_tricritical_jump_vanishes
     , `ColorSuperconductivity2SC.njl_normal_phase_zero_meissner_mass
     , `ColorSuperconductivity2SC.njl_2sc_unbroken_su2_massless
     , `ColorSuperconductivity2SC.njl_2sc_broken_five_massive
     , `SRCNuclearPDF.src_unpaired_isospin_excess
     , `SRCNuclearPDF.gluonMomentumFraction
     , `SRCNuclearPDF.partonMomentumFraction
     , `SRCNuclearPDF.nuclear_gluonMomentumFraction_eq
     , `SRCNuclearPDF.sumRule_gluon_quark_balance
     , `SRCNuclearPDF.gluonRatio_isoscalar_linear_in_C
     , `SRCNuclearPDF.bjorkenW2_gt_iff
     , `SRCNuclearPDF.nCTEQAdep_tendsto_asymptotic
     , `SRCNuclearPDF.gaussianSmearingKernel
     , `SRCNuclearPDF.gaussianSmearingKernel_pos
     , `SRCNuclearPDF.gaussianSmearingKernel_integral_eq_one
     , `InfoGeometry.Synthesis.Color2SCAndSRCNuclearBridge.witnessColor2SCAndSRCState_asymmetry
     , `InfoGeometry.Synthesis.Color2SCAndSRCNuclearBridge.pnSRC_and_mixedPhase_coexistence
     ]
  for decl in requiredDecls do
    unless env.contains decl do
      throwError "Required declaration missing from environment: {decl}"
  let allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]
  let mut count : Nat := 0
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
  if count == 0 then
    throwError "Zero declarations audited in target modules"
  logInfo m!"COLOR2SC_SRCNUCLEAR_AUDIT_COUNT: {count}"
  logInfo m!"COLOR2SC_SRCNUCLEAR_AUDIT_AXIOMS: {allAxioms.qsort Name.lt}"

end ModuleAxiomAudit

-- ============================================================================
-- Section 2: Trap T16 Non-Commutativity Witnesses
-- ============================================================================

section TrapT16Witnesses

theorem t16_mat2_complex : ∃ A B : Matrix (Fin 2) (Fin 2) ℂ, A * B ≠ B * A :=
  ColorSuperconductivity2SC.mat2C_noncomm_witness

theorem t16_mat3_complex : ∃ A B : Matrix (Fin 3) (Fin 3) ℂ, A * B ≠ B * A :=
  ColorSuperconductivity2SC.mat3C_noncomm_witness

theorem t16_bridge_su3_complex : ∃ A B : Matrix (Fin 3) (Fin 3) ℂ, A * B ≠ B * A :=
  InfoGeometry.Synthesis.Color2SCAndSRCNuclearBridge.bridge_su3_noncomm_witness

end TrapT16Witnesses

-- ============================================================================
-- Section 3: R1 Acceptance Checks (`ColorSuperconductivity2SC`)
-- ============================================================================

section R1Acceptance

open ColorSuperconductivity2SC

private def rot90Mat2 : Matrix (Fin 2) (Fin 2) ℂ :=
  !![0, -1; 1, 0]

private def rot90SU2 : Matrix.specialUnitaryGroup (Fin 2) ℂ :=
  ⟨rot90Mat2, by
    rw [Matrix.mem_specialUnitaryGroup_iff]
    refine ⟨?_, ?_⟩
    · rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose]
      ext i j
      fin_cases i <;> fin_cases j <;>
        simp [rot90Mat2, Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_two]
    · rw [Matrix.det_fin_two]
      norm_num [rot90Mat2]⟩

theorem r1_su2_stabilizer_and_diquark_acceptance :
    (∀ U : Matrix.specialUnitaryGroup (Fin 3) ℂ,
      U.1 *ᵥ color3Preferred = color3Preferred ↔
        ∃ V : Matrix.specialUnitaryGroup (Fin 2) ℂ, su2Embed V = U) ∧
    ((su2Embed rot90SU2).1 *ᵥ color3Preferred = color3Preferred) ∧
    (∑ c : Fin 3, ∑ d : Fin 3,
      (su2Embed rot90SU2).1 0 c * (su2Embed rot90SU2).1 1 d *
        diquarkOrderTensor (1 + Complex.I) 0 1 c d =
      diquarkOrderTensor (1 + Complex.I) 0 1 0 1) :=
  ⟨su3_stabilizes_color3_iff_su2,
   (su3_stabilizes_color3_iff_su2 (su2Embed rot90SU2)).mpr ⟨rot90SU2, rfl⟩,
   su2_preserves_diquarkTensor rot90SU2 (1 + Complex.I) 0 1 0 1⟩

theorem r1_thermo_and_zero_temp_acceptance :
    fermiDirac 1 2 ≤ fermiDirac 1 (-1) ∧
    Filter.Tendsto (fun T => thermalTerm T 2 3)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds (1 : ℝ)) ∧
    Filter.Tendsto (fun T => thermalTerm T 3 2)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds (0 : ℝ)) ∧
    zeroTempColor12Potential 1 1 2 3 5 = zeroTempColor12Potential 1 1 2 0 5 ∧
    HasDerivAt (fun d => color12Integrand 1 2 1 1 d) (2 * sdeKernel 1 2 1 1 2) 2 := by
  refine ⟨fermiDirac_antitone one_pos (by norm_num), ?_, ?_, ?_, ?_⟩
  · convert thermalTerm_tendsto_zeroTemp (E := 2) (by norm_num) 3
    norm_num
  · convert thermalTerm_tendsto_zeroTemp (E := 3) (by norm_num) 2
    norm_num
  · exact zeroTemp_color12_independent_of_muI 1 1 2 3 5 (by norm_num)
  · exact color12Integrand_hasDerivAt_gap one_ne_zero 2 1 1 (by norm_num)

theorem r1_isospin_density_positive_sign_acceptance (T μB μI q Δ : ℝ)
    (hT : 0 < T) (hμ : 0 ≤ μI) :
    HasDerivAt (fun m => 2 * color3Integrand T μB m q + 4 * color12Integrand T μB m q Δ)
      (isospinDensityIntegrand T μB μI q Δ) μI ∧
    isospinDensityIntegrand T μB μI q Δ =
      (q ^ 2 / (2 * Real.pi ^ 2)) *
        (2 * ((fermiDirac T (gaplessEnergy (-1) q μB - μI) -
              fermiDirac T (gaplessEnergy (-1) q μB + μI)) +
            (fermiDirac T (gaplessEnergy 1 q μB - μI) -
              fermiDirac T (gaplessEnergy 1 q μB + μI))) +
          4 * ((fermiDirac T (gapfulEnergy (-1) q μB Δ - μI) -
              fermiDirac T (gapfulEnergy (-1) q μB Δ + μI)) +
            (fermiDirac T (gapfulEnergy 1 q μB Δ - μI) -
              fermiDirac T (gapfulEnergy 1 q μB Δ + μI)))) ∧
    0 ≤ isospinDensityIntegrand T μB μI q Δ ∧
    0 ≤ isospinDensityIntegrand 1 2 1 1 2 :=
  ⟨isospinDensityIntegrand_hasDerivAt hT.ne' μB μI q Δ, rfl,
   isospinDensityIntegrand_nonneg hT μB hμ q Δ,
   isospinDensityIntegrand_nonneg one_pos 2 zero_le_one 1 2⟩

theorem r1_mixed_phase_and_landau_acceptance :
    (∃! χ : ℝ, 0 ≤ χ ∧ χ ≤ 1 ∧
      ((1 - χ) * (-1) + χ * 1) / ((1 - χ) * 1 + χ * 1) = 0) ∧
    (landauPotential 1 4 (-4) 1 (Real.sqrt 2) = 1 ∧
      2 * Real.sqrt 2 * (4 + 2 * (-4) * (Real.sqrt 2) ^ 2 + 3 * 1 * (Real.sqrt 2) ^ 4) = 0) ∧
    (∃ Δ : ℝ, Δ ≠ 0 ∧
      landauPotential 0 ((-4 : ℝ) ^ 2 / (4 * 1)) (-4) 1 Δ = 0 ∧
      2 * Δ * (((-4 : ℝ) ^ 2 / (4 * 1)) + 2 * (-4) * Δ ^ 2 + 3 * 1 * Δ ^ 4) = 0) ∧
    Filter.Tendsto (fun a₄ => Real.sqrt (-a₄ / (2 * 1)))
      (nhdsWithin 0 (Set.Iio 0)) (nhds 0) := by
  refine ⟨mixedPhase_exact_volume_fraction one_pos one_pos (by norm_num) (by norm_num) (by norm_num),
    ?_, landau_first_order_gap_exists (V₀ := 0) (by norm_num) one_pos,
    landau_tricritical_jump_vanishes 1⟩
  have hsqrt : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
  refine (landau_first_order_coexistence (V₀ := 1) (a₂ := 4) (a₄ := -4) (a₆ := 1)
    one_pos hsqrt).mpr ⟨by norm_num, ?_⟩
  rw [Real.sq_sqrt (by norm_num)]
  norm_num

private def su2WitnessMat : Matrix (Fin 3) (Fin 3) ℂ :=
  !![0, 1, 0; -1, 0, 0; 0, 0, 0]

private def su2WitnessInSu3 : su3 :=
  ⟨su2WitnessMat, by
    refine ⟨?_, ?_⟩
    · ext i j
      fin_cases i <;> fin_cases j <;> simp [su2WitnessMat, Matrix.conjTranspose_apply]
    · rw [Matrix.trace_fin_three]
      simp [su2WitnessMat]⟩

private lemma su2WitnessInSu3_ne_zero : su2WitnessInSu3 ≠ 0 := by
  intro h
  have h01 := congrArg (fun X : su3 => X.1 0 1) h
  norm_num [su2WitnessInSu3, su2WitnessMat] at h01

private lemma su2WitnessInSu3_mem : su2WitnessInSu3 ∈ su2InSu3 :=
  ⟨rfl, rfl, rfl⟩

private def su2DiagWitnessMat : Matrix (Fin 3) (Fin 3) ℂ :=
  !![Complex.I, 0, 0; 0, -Complex.I, 0; 0, 0, 0]

private def su2DiagWitnessInSu3 : su3 :=
  ⟨su2DiagWitnessMat, by
    refine ⟨?_, ?_⟩
    · ext i j
      fin_cases i <;> fin_cases j <;> simp [su2DiagWitnessMat, Matrix.conjTranspose_apply]
    · rw [Matrix.trace_fin_three]
      simp [su2DiagWitnessMat]⟩

private lemma su2DiagWitnessInSu3_ne_zero : su2DiagWitnessInSu3 ≠ 0 := by
  intro h
  have h00 := congrArg (fun X : su3 => X.1 0 0) h
  simp [su2DiagWitnessInSu3, su2DiagWitnessMat] at h00

private lemma su2DiagWitnessInSu3_mem : su2DiagWitnessInSu3 ∈ su2InSu3 :=
  ⟨rfl, rfl, rfl⟩

private def brokenFiveWitnessMat : Matrix (Fin 3) (Fin 3) ℂ :=
  !![0, 0, 1; 0, 0, 0; -1, 0, 0]

private def brokenFiveWitnessInSu3 : su3 :=
  ⟨brokenFiveWitnessMat, by
    refine ⟨?_, ?_⟩
    · ext i j
      fin_cases i <;> fin_cases j <;> simp [brokenFiveWitnessMat, Matrix.conjTranspose_apply]
    · rw [Matrix.trace_fin_three]
      simp [brokenFiveWitnessMat]⟩

private lemma brokenFiveWitnessInSu3_ne_zero : brokenFiveWitnessInSu3 ≠ 0 := by
  intro h
  have h02 := congrArg (fun X : su3 => X.1 0 2) h
  norm_num [brokenFiveWitnessInSu3, brokenFiveWitnessMat] at h02

private lemma brokenFiveWitnessInSu3_mem : brokenFiveWitnessInSu3 ∈ brokenFiveInSu3 :=
  ⟨rfl, rfl, rfl⟩

private def broken12WitnessMat : Matrix (Fin 3) (Fin 3) ℂ :=
  !![0, 0, 0; 0, 0, 1; 0, -1, 0]

private def broken12WitnessInSu3 : su3 :=
  ⟨broken12WitnessMat, by
    refine ⟨?_, ?_⟩
    · ext i j
      fin_cases i <;> fin_cases j <;> simp [broken12WitnessMat, Matrix.conjTranspose_apply]
    · rw [Matrix.trace_fin_three]
      simp [broken12WitnessMat]⟩

private lemma broken12WitnessInSu3_ne_zero : broken12WitnessInSu3 ≠ 0 := by
  intro h
  have h12 := congrArg (fun X : su3 => X.1 1 2) h
  norm_num [broken12WitnessInSu3, broken12WitnessMat] at h12

private lemma broken12WitnessInSu3_mem : broken12WitnessInSu3 ∈ brokenFiveInSu3 :=
  ⟨rfl, rfl, rfl⟩

private def brokenDiagWitnessMat : Matrix (Fin 3) (Fin 3) ℂ :=
  !![Complex.I, 0, 0; 0, Complex.I, 0; 0, 0, -2 * Complex.I]

private def brokenDiagWitnessInSu3 : su3 :=
  ⟨brokenDiagWitnessMat, by
    refine ⟨?_, ?_⟩
    · ext i j
      fin_cases i <;> fin_cases j <;>
        simp [brokenDiagWitnessMat, Matrix.conjTranspose_apply]
    · rw [Matrix.trace_fin_three]
      simp [brokenDiagWitnessMat]
      ring⟩

private lemma brokenDiagWitnessInSu3_ne_zero : brokenDiagWitnessInSu3 ≠ 0 := by
  intro h
  have h00 := congrArg (fun X : su3 => X.1 0 0) h
  simp [brokenDiagWitnessInSu3, brokenDiagWitnessMat] at h00

private lemma brokenDiagWitnessInSu3_mem : brokenDiagWitnessInSu3 ∈ brokenFiveInSu3 :=
  ⟨rfl, rfl, rfl⟩

theorem r1_njl_gluon_meissner_bridge_acceptance :
    su2WitnessInSu3 ≠ 0 ∧
    su2DiagWitnessInSu3 ≠ 0 ∧
    brokenFiveWitnessInSu3 ≠ 0 ∧
    broken12WitnessInSu3 ≠ 0 ∧
    brokenDiagWitnessInSu3 ≠ 0 ∧
    njlCooperMeissnerMassSq 1 0 su2WitnessInSu3 = 0 ∧
    njlCooperMeissnerMassSq 1 0 brokenFiveWitnessInSu3 = 0 ∧
    njlCooperMeissnerMassSq 1 2 su2WitnessInSu3 = 0 ∧
    njlCooperMeissnerMassSq 1 2 su2DiagWitnessInSu3 = 0 ∧
    0 < njlCooperMeissnerMassSq 1 2 brokenFiveWitnessInSu3 ∧
    0 < njlCooperMeissnerMassSq 1 2 broken12WitnessInSu3 ∧
    0 < njlCooperMeissnerMassSq 1 2 brokenDiagWitnessInSu3 :=
  ⟨su2WitnessInSu3_ne_zero,
   su2DiagWitnessInSu3_ne_zero,
   brokenFiveWitnessInSu3_ne_zero,
   broken12WitnessInSu3_ne_zero,
   brokenDiagWitnessInSu3_ne_zero,
   njl_normal_phase_zero_meissner_mass su2WitnessInSu3,
   njl_normal_phase_zero_meissner_mass brokenFiveWitnessInSu3,
   njl_2sc_unbroken_su2_massless 2 su2WitnessInSu3_mem,
   njl_2sc_unbroken_su2_massless 2 su2DiagWitnessInSu3_mem,
   njl_2sc_broken_five_massive one_ne_zero (by norm_num)
     brokenFiveWitnessInSu3_mem brokenFiveWitnessInSu3_ne_zero,
   njl_2sc_broken_five_massive one_ne_zero (by norm_num)
     broken12WitnessInSu3_mem broken12WitnessInSu3_ne_zero,
   njl_2sc_broken_five_massive one_ne_zero (by norm_num)
     brokenDiagWitnessInSu3_mem brokenDiagWitnessInSu3_ne_zero⟩

end R1Acceptance

-- ============================================================================
-- Section 4: R2 Acceptance Checks (`SRCNuclearPDF`)
-- ============================================================================

section R2Acceptance

open SRCNuclearPDF

private def pb208PairCounts : SRCPairCounts where
  Z := 82
  N := 126
  Npp := 0
  Nnn := 0
  Npn := 20
  hZ := by norm_num
  hN := by norm_num

private def toyConstPDF (w : PartonFlavor → ℝ) : PartonFlavor → ℝ → ℝ :=
  fun i _ => w i

private lemma toyConstPDF_integrable (w : PartonFlavor → ℝ) :
    IntegrablePDF (toyConstPDF w) :=
  { int_f := fun _ => intervalIntegrable_const
    int_xf := fun _ => (continuous_id.mul continuous_const).intervalIntegrable 0 1 }

private lemma toyConstPDF_partonMomentumFraction (w : PartonFlavor → ℝ) (i : PartonFlavor) :
    partonMomentumFraction (toyConstPDF w) i = w i / 2 := by
  unfold partonMomentumFraction toyConstPDF
  have hfun : (fun x : ℝ => x * w i) = fun x : ℝ => w i * x := by funext x; ring
  rw [hfun, intervalIntegral.integral_const_mul, integral_id]
  ring

private def uniformWeights : PartonFlavor → ℝ := fun _ => 2 / 7

private def gluonEnhancedWeights : PartonFlavor → ℝ
  | 0 => 0
  | 6 => 4 / 7
  | _ => 2 / 7

private lemma uniformWeights_momentumSumRule :
    MomentumSumRule (toyConstPDF uniformWeights) := by
  unfold MomentumSumRule
  have hterm : ∀ i : PartonFlavor,
      (∫ x in (0 : ℝ)..1, x * toyConstPDF uniformWeights i x) = (1 / 7 : ℝ) := by
    intro i
    change partonMomentumFraction (toyConstPDF uniformWeights) i = 1 / 7
    rw [toyConstPDF_partonMomentumFraction]
    norm_num [uniformWeights]
  simp_rw [hterm]
  norm_num

private lemma gluonEnhancedWeights_momentumSumRule :
    MomentumSumRule (toyConstPDF gluonEnhancedWeights) := by
  unfold MomentumSumRule
  simp_rw [show ∀ i : PartonFlavor,
      (∫ x in (0 : ℝ)..1, x * toyConstPDF gluonEnhancedWeights i x) =
        partonMomentumFraction (toyConstPDF gluonEnhancedWeights) i from fun _ => rfl,
    toyConstPDF_partonMomentumFraction]
  norm_num [Fin.sum_univ_seven, gluonEnhancedWeights]

private def toyPolyPDF (w : PartonFlavor → ℝ) : PartonFlavor → ℝ → ℝ :=
  fun i x => w i * (1 - x) ^ 2

private lemma toyPolyPDF_integrable (w : PartonFlavor → ℝ) :
    IntegrablePDF (toyPolyPDF w) :=
  { int_f := fun _ =>
      (continuous_const.mul ((continuous_const.sub continuous_id).pow 2)).intervalIntegrable 0 1
    int_xf := fun _ =>
      (continuous_id.mul
        (continuous_const.mul ((continuous_const.sub continuous_id).pow 2))).intervalIntegrable 0 1 }

private lemma toyPolyPDF_partonMomentumFraction (w : PartonFlavor → ℝ) (i : PartonFlavor) :
    partonMomentumFraction (toyPolyPDF w) i = w i / 12 := by
  unfold partonMomentumFraction toyPolyPDF
  have hfun : (fun x : ℝ => x * (w i * (1 - x) ^ 2)) =
      fun x : ℝ => w i * (x - 2 * x ^ 2 + x ^ 3) := by
    funext x; ring
  have h1 : IntervalIntegrable (fun x : ℝ => x) volume 0 1 := continuous_id.intervalIntegrable 0 1
  have h2 : IntervalIntegrable (fun x : ℝ => 2 * x ^ 2) volume 0 1 :=
    (continuous_const.mul (continuous_id.pow 2)).intervalIntegrable 0 1
  have h3 : IntervalIntegrable (fun x : ℝ => x ^ 3) volume 0 1 :=
    (continuous_id.pow 3).intervalIntegrable 0 1
  rw [hfun, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_add (h1.sub h2) h3,
    intervalIntegral.integral_sub h1 h2,
    intervalIntegral.integral_const_mul,
    integral_id, integral_pow, integral_pow]
  norm_num
  ring

theorem r2_src_isospin_and_gluon_acceptance :
    (pb208PairCounts.N * (1 - pb208PairCounts.Cn) -
        pb208PairCounts.Z * (1 - pb208PairCounts.Cp) = 44) ∧
    (gluonMomentumFraction (toyConstPDF uniformWeights) = 1 / 7 ∧
      partonMomentumFraction (toyConstPDF uniformWeights) uFlavor = 1 / 7) ∧
    (gluonMomentumFraction
          (phenomenologicalSRCNuclearPDF 6 6 12 (1 / 5) (1 / 5)
            (toyConstPDF uniformWeights) (toyConstPDF gluonEnhancedWeights)
            (toyConstPDF uniformWeights) (toyConstPDF gluonEnhancedWeights)) -
        ((6 / 12 : ℝ) * gluonMomentumFraction (toyConstPDF uniformWeights) +
          (6 / 12 : ℝ) * gluonMomentumFraction (toyConstPDF uniformWeights)) =
      (6 / 12 : ℝ) * (1 / 5 : ℝ) *
        ((gluonMomentumFraction (toyConstPDF gluonEnhancedWeights) -
            gluonMomentumFraction (toyConstPDF uniformWeights)) +
          (gluonMomentumFraction (toyConstPDF gluonEnhancedWeights) -
            gluonMomentumFraction (toyConstPDF uniformWeights)))) ∧
    (gluonMomentumFraction (toyPolyPDF uniformWeights) = 1 / 42 ∧
      gluonMomentumFraction (toyPolyPDF gluonEnhancedWeights) = 1 / 21 ∧
      gluonMomentumFraction
          (phenomenologicalSRCNuclearPDF 82 126 208 (20 / 82) (20 / 126)
            (toyPolyPDF uniformWeights) (toyPolyPDF gluonEnhancedWeights)
            (toyPolyPDF uniformWeights) (toyPolyPDF gluonEnhancedWeights)) -
        ((82 / 208 : ℝ) * gluonMomentumFraction (toyPolyPDF uniformWeights) +
          (126 / 208 : ℝ) * gluonMomentumFraction (toyPolyPDF uniformWeights)) =
      (82 / 208 : ℝ) * (20 / 82 : ℝ) *
        ((gluonMomentumFraction (toyPolyPDF gluonEnhancedWeights) -
            gluonMomentumFraction (toyPolyPDF uniformWeights)) +
          (gluonMomentumFraction (toyPolyPDF gluonEnhancedWeights) -
            gluonMomentumFraction (toyPolyPDF uniformWeights)))) ∧
    ((gluonMomentumFraction (toyConstPDF gluonEnhancedWeights) -
        gluonMomentumFraction (toyConstPDF uniformWeights)) +
      ∑ i ∈ Finset.univ.erase gFlavor,
        (partonMomentumFraction (toyConstPDF gluonEnhancedWeights) i -
          partonMomentumFraction (toyConstPDF uniformWeights) i) = 0) ∧
    (let Z := (12 : ℝ) / 2
     let N := (12 : ℝ) / 2
     let fgA := phenomenologicalSRCNuclearPDF Z N 12 (1 / 5) (1 / 5)
       (toyConstPDF uniformWeights) (toyConstPDF gluonEnhancedWeights)
       (toyConstPDF uniformWeights) (toyConstPDF gluonEnhancedWeights) gFlavor (1 / 2)
     let fgN := (1 / 2 : ℝ) *
       (toyConstPDF uniformWeights gFlavor (1 / 2) + toyConstPDF uniformWeights gFlavor (1 / 2))
     let fgSRC := (1 / 2 : ℝ) *
       (toyConstPDF gluonEnhancedWeights gFlavor (1 / 2) +
         toyConstPDF gluonEnhancedWeights gFlavor (1 / 2))
     fgA / fgN = 1 + (1 / 5 : ℝ) * (fgSRC / fgN - 1)) := by
  refine ⟨?_, ⟨?_, ?_⟩, ?_, ⟨?_, ?_, ?_⟩, ?_, ?_⟩
  · rw [src_unpaired_isospin_excess pb208PairCounts rfl rfl]
    norm_num [pb208PairCounts]
  · change partonMomentumFraction (toyConstPDF uniformWeights) gFlavor = 1 / 7
    rw [toyConstPDF_partonMomentumFraction]
    norm_num [uniformWeights]
  · rw [toyConstPDF_partonMomentumFraction]
    norm_num [uniformWeights]
  · exact nuclear_gluonMomentumFraction_eq (by norm_num) (by norm_num)
      (toyConstPDF_integrable uniformWeights) (toyConstPDF_integrable gluonEnhancedWeights)
      (toyConstPDF_integrable uniformWeights) (toyConstPDF_integrable gluonEnhancedWeights)
  · change partonMomentumFraction (toyPolyPDF uniformWeights) gFlavor = 1 / 42
    rw [toyPolyPDF_partonMomentumFraction]
    norm_num [uniformWeights]
  · change partonMomentumFraction (toyPolyPDF gluonEnhancedWeights) gFlavor = 1 / 21
    rw [toyPolyPDF_partonMomentumFraction]
    norm_num [gluonEnhancedWeights, gFlavor]
  · exact nuclear_gluonMomentumFraction_eq (by norm_num) (by norm_num)
      (toyPolyPDF_integrable uniformWeights) (toyPolyPDF_integrable gluonEnhancedWeights)
      (toyPolyPDF_integrable uniformWeights) (toyPolyPDF_integrable gluonEnhancedWeights)
  · exact sumRule_gluon_quark_balance gluonEnhancedWeights_momentumSumRule
      uniformWeights_momentumSumRule
  · exact gluonRatio_isoscalar_linear_in_C (A := 12) (CA := 1 / 5) (by norm_num)
      (toyConstPDF uniformWeights) (toyConstPDF gluonEnhancedWeights)
      (toyConstPDF uniformWeights) (toyConstPDF gluonEnhancedWeights) (1 / 2)
      (by norm_num [toyConstPDF, uniformWeights])

theorem r2_bjorkenW2_three_regimes_acceptance :
    -- Regime 1: -(Wmin ^ 2 - MN ^ 2) < Q2 < 0  (here MN = 1, Wmin = 2, Q2 = -1)
    ((∀ x : ℝ, 0 < x →
        ((2 : ℝ) ^ 2 < bjorkenW2 (-1) x 1 ↔ x < (-1 : ℝ) / (-1 + ((2 : ℝ) ^ 2 - 1 ^ 2)))) ∧
      ¬ ((2 : ℝ) ^ 2 < bjorkenW2 (-1) (1 / 2) 1)) ∧
    -- Regime 2: Q2 = 0
    ((∀ x : ℝ, 0 < x →
        ((2 : ℝ) ^ 2 < bjorkenW2 0 x 1 ↔ x < (0 : ℝ) / (0 + ((2 : ℝ) ^ 2 - 1 ^ 2)))) ∧
      ¬ ((2 : ℝ) ^ 2 < bjorkenW2 0 (1 / 2) 1)) ∧
    -- Regime 3: 0 < Q2  (here Q2 = 3)
    ((∀ x : ℝ, 0 < x →
        ((2 : ℝ) ^ 2 < bjorkenW2 3 x 1 ↔ x < (3 : ℝ) / (3 + ((2 : ℝ) ^ 2 - 1 ^ 2)))) ∧
      (2 : ℝ) ^ 2 < bjorkenW2 3 (1 / 4) 1) := by
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  · intro x hx
    exact bjorkenW2_gt_iff hx (by norm_num) (by norm_num)
  · rw [bjorkenW2_gt_iff (Q2 := -1) (x := 1 / 2) (MN := 1) (Wmin := 2)
      (by norm_num) (by norm_num) (by norm_num)]
    norm_num
  · intro x hx
    exact bjorkenW2_gt_iff hx (by norm_num) (by norm_num)
  · rw [bjorkenW2_gt_iff (Q2 := 0) (x := 1 / 2) (MN := 1) (Wmin := 2)
      (by norm_num) (by norm_num) (by norm_num)]
    norm_num
  · intro x hx
    exact bjorkenW2_gt_iff hx (by norm_num) (by norm_num)
  · rw [bjorkenW2_gt_iff (Q2 := 3) (x := 1 / 4) (MN := 1) (Wmin := 2)
      (by norm_num) (by norm_num) (by norm_num)]
    norm_num

theorem r2_ncteq_and_gaussian_smearing_acceptance :
    Filter.Tendsto (fun A : ℝ => nCTEQAdep 1 2 (1 / 2) A) Filter.atTop (nhds 3) ∧
    (∀ ΔA δA y : ℝ, gaussianSmearingKernel ΔA δA y =
      (1 / (Real.sqrt (2 * Real.pi) * ΔA)) *
        Real.exp (-((y - (1 - δA)) ^ 2) / (2 * ΔA ^ 2))) ∧
    gaussianSmearingKernel 1 0 1 = 1 / Real.sqrt (2 * Real.pi) ∧
    0 < gaussianSmearingKernel 1 0 1 ∧
    ∫ y : ℝ, gaussianSmearingKernel 1 0 y = 1 ∧
    gaussianSmearingKernel 2 (3 / 10) (7 / 10) = 1 / (Real.sqrt (2 * Real.pi) * 2) ∧
    gaussianSmearingKernel 2 (3 / 10) (7 / 10) ≠ 1 / Real.sqrt (2 * Real.pi * 2) ∧
    ∫ y : ℝ, gaussianSmearingKernel 2 (3 / 10) y = 1 := by
  refine ⟨?_, fun _ _ _ => rfl, ?_, gaussianSmearingKernel_pos one_pos 0 1,
    gaussianSmearingKernel_integral_eq_one one_pos 0, ?_, ?_,
    gaussianSmearingKernel_integral_eq_one (by norm_num) (3 / 10)⟩
  · simpa [show (1 : ℝ) + 2 = 3 by norm_num] using
      nCTEQAdep_tendsto_asymptotic 1 2 (bk := 1 / 2) (by norm_num)
  · simp [gaussianSmearingKernel]
  · have harg : (7 / 10 : ℝ) - (1 - 3 / 10) = 0 := by norm_num
    simp [gaussianSmearingKernel, harg]
  · have harg : (7 / 10 : ℝ) - (1 - 3 / 10) = 0 := by norm_num
    have hval : gaussianSmearingKernel 2 (3 / 10) (7 / 10) = 1 / (Real.sqrt (2 * Real.pi) * 2) := by
      simp [gaussianSmearingKernel, harg]
    rw [hval]
    intro heq
    have hden : Real.sqrt (2 * Real.pi) * 2 = Real.sqrt (2 * Real.pi * 2) := by
      have hinv := congrArg (fun t : ℝ => t⁻¹) heq
      simpa [one_div] using hinv
    have hsq := congrArg (fun t : ℝ => t ^ 2) hden
    have hpi : 0 ≤ 2 * Real.pi := by positivity
    have hpi2 : 0 ≤ 2 * Real.pi * 2 := by positivity
    rw [mul_pow, Real.sq_sqrt hpi, Real.sq_sqrt hpi2] at hsq
    linarith [Real.pi_pos]

end R2Acceptance

-- ============================================================================
-- Section 5: R3 Acceptance Checks (`Color2SCAndSRCNuclearBridge`)
-- ============================================================================

section R3Acceptance

open InfoGeometry.Synthesis.Color2SCAndSRCNuclearBridge
open InfoGeometry.Nuclear.NuclearPDFShortRangeCorrelations

private def pb208SRCWeights : SRCWeights where
  Cp := 20 / 82
  Cn := 20 / 126

private def toyConstPDFNuc (c : ℝ) :
    InfoGeometry.Nuclear.NuclearPDFShortRangeCorrelations.PartonFlavor → ℝ → ℝ :=
  fun _ _ => c

theorem r3_bridge_acceptance :
    witnessColor2SCAndSRCState.nI / witnessColor2SCAndSRCState.nB =
      nuclearIsospinAsymmetry lead208Config ∧
    (srcNPDF lead208Config pb208SRCWeights
        (toyConstPDFNuc 1) (toyConstPDFNuc 2) .u (1 / 2) =
      freeNucleusPDF lead208Config (toyConstPDFNuc 1) .u (1 / 2) +
        (lead208Config.Z / lead208Config.A) * pb208SRCWeights.Cp *
          ((toyConstPDFNuc 2 .u (1 / 2) + neutronPDF (toyConstPDFNuc 2) .u (1 / 2)) -
            (toyConstPDFNuc 1 .u (1 / 2) + neutronPDF (toyConstPDFNuc 1) .u (1 / 2))) ∧
      ∃! χ : ℝ, 0 ≤ χ ∧ χ ≤ 1 ∧
        ((1 - χ) * (-1) + χ * 1) / ((1 - χ) * 1 + χ * 1) =
          nuclearIsospinAsymmetry lead208Config) := by
  have hpn : IsPnDominant lead208Config pb208SRCWeights := by
    norm_num [IsPnDominant, lead208Config, pb208SRCWeights]
  exact ⟨witnessColor2SCAndSRCState_asymmetry,
    pnSRC_and_mixedPhase_coexistence lead208Config pb208SRCWeights
      (toyConstPDFNuc 1) (toyConstPDFNuc 2) .u (1 / 2) hpn
      (nBS := 1) (nIS := -1) (nBN := 1) (nIN := 1)
      one_pos one_pos (by norm_num)
      (by norm_num [lead208Config, nuclearIsospinAsymmetry, NucleusConfig.A])
      (by norm_num [lead208Config, nuclearIsospinAsymmetry, NucleusConfig.A])⟩

end R3Acceptance

-- ============================================================================
-- Section 6: Explicit `#print axioms` Checks on Key Updated Declarations
-- ============================================================================

section AxiomPrints

#print axioms ColorSuperconductivity2SC.su3_stabilizes_color3_iff_su2
#print axioms ColorSuperconductivity2SC.su2_preserves_diquarkTensor
#print axioms ColorSuperconductivity2SC.fermiDirac_antitone
#print axioms ColorSuperconductivity2SC.thermalTerm_tendsto_zeroTemp
#print axioms ColorSuperconductivity2SC.zeroTemp_color12_independent_of_muI
#print axioms ColorSuperconductivity2SC.color12Integrand_hasDerivAt_gap
#print axioms ColorSuperconductivity2SC.isospinDensityIntegrand_hasDerivAt
#print axioms ColorSuperconductivity2SC.isospinDensityIntegrand_nonneg
#print axioms ColorSuperconductivity2SC.mixedPhase_exact_volume_fraction
#print axioms ColorSuperconductivity2SC.landau_first_order_coexistence
#print axioms ColorSuperconductivity2SC.landau_first_order_gap_exists
#print axioms ColorSuperconductivity2SC.landau_tricritical_jump_vanishes
#print axioms ColorSuperconductivity2SC.njl_normal_phase_zero_meissner_mass
#print axioms ColorSuperconductivity2SC.njl_2sc_unbroken_su2_massless
#print axioms ColorSuperconductivity2SC.njl_2sc_broken_five_massive

#print axioms SRCNuclearPDF.src_unpaired_isospin_excess
#print axioms SRCNuclearPDF.nuclear_gluonMomentumFraction_eq
#print axioms SRCNuclearPDF.sumRule_gluon_quark_balance
#print axioms SRCNuclearPDF.gluonRatio_isoscalar_linear_in_C
#print axioms SRCNuclearPDF.bjorkenW2_gt_iff
#print axioms SRCNuclearPDF.nCTEQAdep_tendsto_asymptotic
#print axioms SRCNuclearPDF.gaussianSmearingKernel_pos
#print axioms SRCNuclearPDF.gaussianSmearingKernel_integral_eq_one

#print axioms InfoGeometry.Synthesis.Color2SCAndSRCNuclearBridge.witnessColor2SCAndSRCState_asymmetry
#print axioms InfoGeometry.Synthesis.Color2SCAndSRCNuclearBridge.pnSRC_and_mixedPhase_coexistence

#print axioms r1_su2_stabilizer_and_diquark_acceptance
#print axioms r1_thermo_and_zero_temp_acceptance
#print axioms r1_isospin_density_positive_sign_acceptance
#print axioms r1_mixed_phase_and_landau_acceptance
#print axioms r1_njl_gluon_meissner_bridge_acceptance
#print axioms r2_src_isospin_and_gluon_acceptance
#print axioms r2_bjorkenW2_three_regimes_acceptance
#print axioms r2_ncteq_and_gaussian_smearing_acceptance
#print axioms r3_bridge_acceptance

end AxiomPrints

end Color2SCSrcNuclearPdfAcceptanceTests

end
