/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import InfoGeometry.Nuclear.LittleGroupWignerInternalBridge
import InfoGeometry.Nuclear.LittleGroupNuclearRegimesCCWZ
import Lean.Util.CollectAxioms

/-!
# Black-Box Acceptance & Transitive Axiom Audit for Little-Group & Stabilizer Selection

Covers Milestones 1–3 (`R1`–`R3`):
- `InfoGeometry.Nuclear.LittleGroupWignerInternalBridge` (`R1`: massive `SU(2)`, massless `E(2)`
  in `so(3,1)` and `g_{2(2)}` `p₁` / `Z(n₅)`, `Cl(5,5)_ℂ` / `Spin(10)` `16_+` under
  `S(U(3)_c × U(2)_L)`, and `Der(𝕆') = g_{2(2)}` norm orbits),
- `InfoGeometry.Nuclear.LittleGroupNuclearRegimesCCWZ` (`R2` & `R3`: all 6 `ge64-model` nuclear
  regimes, `broken_generator_conservation`, `Q_rad` Drazin inertias, Souriau `H_β` `4 × 4`
  signature/time-reversal/Nambu–Krein block theorems, and CCWZ structure vs `NL3+TMR` numbers).

Permitted foundational axioms are strictly subsets of `{propext, Classical.choice, Quot.sound}`
with zero `sorryAx` or custom axioms, zero `unsafe`/`partial`, and explicit Trap T16
noncommutativity witnesses.
-/

set_option autoImplicit false

/-! ## 1. Transitive Programmatic Axiom Audit Over All Declarations in Both Modules -/

open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let allowed : Array Name := #[``propext, ``Classical.choice, ``Quot.sound]
  let prefixes : Array String := #[
    "InfoGeometry.Nuclear.LittleGroupWignerInternalBridge.",
    "InfoGeometry.Nuclear.LittleGroupNuclearRegimesCCWZ."
  ]
  let mut totalCount : Nat := 0
  let mut totalTheoremCount : Nat := 0
  for pfx in prefixes do
    let privPfx := "_private." ++ pfx
    let mut count : Nat := 0
    let mut theoremCount : Nat := 0
    let names := env.constants.fold (init := #[]) fun acc name info =>
      let s := name.toString
      if s.startsWith pfx || s.startsWith privPfx then
        acc.push (name, info)
      else acc
    for (name, info) in names.qsort (fun a b => Name.quickLt a.1 b.1) do
      let isCompilerCtorIdxImpl := match name with
        | .str (.str _ "ctorIdx") "_impl" => name.isInternalDetail
        | _ => false
      if isCompilerCtorIdxImpl then continue
      if info.isUnsafe || info.isPartial then
        throwError "Unsafe or partial declaration in {pfx}: {name}"
      let axioms ← collectAxioms name
      for axiomName in axioms do
        unless allowed.contains axiomName do
          throwError "Unapproved axiom dependency: {name}: {axiomName}"
      count := count + 1
      match info with
      | .thmInfo _ => theoremCount := theoremCount + 1
      | _ => pure ()
    if count == 0 then
      throwError "Axiom audit selected no declarations for {pfx}"
    totalCount := totalCount + count
    totalTheoremCount := totalTheoremCount + theoremCount
    logInfo m!"PASS {pfx}: {count} declarations, {theoremCount} theorem constants; only standard Lean axioms."
  logInfo m!"PASS TOTAL: {totalCount} declarations, {totalTheoremCount} theorem constants; only standard Lean axioms."

/-! ## 2. Explicit `#print axioms` Audit on All Major Exported Definitions & Theorems -/

section AxiomPrints

open InfoGeometry.Nuclear.LittleGroupWignerInternalBridge
open InfoGeometry.Nuclear.LittleGroupNuclearRegimesCCWZ

-- Module 1: LittleGroupWignerInternalBridge (R1)
#print axioms wignerSpinSectorOf
#print axioms smMultipletSpecOf
#print axioms internalOrbitSpecOf
#print axioms spin0S
#print axioms spin0Casimir
#print axioms spin0_comm
#print axioms spin0_casimir_eq
#print axioms spinHalfSx
#print axioms spinHalfSy
#print axioms spinHalfSz
#print axioms spinHalfCasimir
#print axioms spinHalf_comm_xy
#print axioms spinHalf_comm_yz
#print axioms spinHalf_comm_zx
#print axioms spinHalf_noncomm_xy
#print axioms spinHalf_casimir_eq
#print axioms spin1Casimir
#print axioms spin1_casimir_eq
#print axioms massive_covariant_pauli_lubanski_casimirs
#print axioms massive_wigner_casimir_and_dim_separation
#print axioms minkowskiEta4
#print axioms pNull4
#print axioms pNull4_lightlike_nonzero
#print axioms e2_Rz4
#print axioms e2_T14
#print axioms e2_T24
#print axioms e2_Rz4_mem_littleGroup
#print axioms e2_T14_mem_littleGroup
#print axioms e2_T24_mem_littleGroup
#print axioms e2_4_bracket_Rz_T1
#print axioms e2_4_bracket_Rz_T2
#print axioms e2_4_bracket_T1_T2
#print axioms e2_4_noncomm_Rz_T1
#print axioms e2_4_linearIndependent
#print axioms finrank_e2_4_span
#print axioms e2_4_gauge_shift_action
#print axioms weyl_helicity_plus_minus_half
#print axioms so3_to_e2_contraction_bridge
#print axioms g22CompactJ
#print axioms g22CenterT1
#print axioms g22CenterT2
#print axioms g22CompactJ_mem_p1
#print axioms g22CenterT1_mem_p1
#print axioms g22CenterT2_mem_p1
#print axioms g22E2_bracket_J_T1
#print axioms g22E2_bracket_J_T2
#print axioms g22E2_bracket_T1_T2
#print axioms wignerE2_g22
#print axioms wignerE2_g22_le_p1
#print axioms wignerE2G22Basis
#print axioms finrank_wignerE2_g22
#print axioms killingForm_wignerE2_g22_matrix
#print axioms toImEnd
#print axioms centerN5_g22
#print axioms centerN5_g22_toImEnd_sq_zero
#print axioms centerN5_g22_toImEnd_drazin_zero
#print axioms centerN5_g22_toImEnd_rank_two
#print axioms aDag
#print axioms aAnn
#print axioms car_aDag_aDag
#print axioms car_aAnn_aAnn
#print axioms car_aDag_aAnn
#print axioms fock5_noncomm_witness
#print axioms gammaPlus55
#print axioms gammaMinus55
#print axioms cl55_fock5_clifford_relations
#print axioms nOp
#print axioms E_c
#print axioms E_w
#print axioms N_c
#print axioms N_w
#print axioms hyperchargeOp
#print axioms E_c_comm_E_w
#print axioms E_c_comm_Y
#print axioms E_w_comm_Y
#print axioms parityOp
#print axioms chiralPlusProj
#print axioms parityOp_sq
#print axioms chiralPlusProj_idem
#print axioms evenWords5
#print axioms evenWords5_card
#print axioms chiralPlusProj_fockBasis
#print axioms hyperchargeOp_fockBasis
#print axioms casimirSU3
#print axioms casimirSU3_eq_poly_N_c
#print axioms casimirSU3_comm_E_c
#print axioms casimirSU3_fockBasis
#print axioms smMultipletWords
#print axioms smMultipletWords_card
#print axioms smMultipletWords_hypercharge_and_casimir
#print axioms evenWords5_smMultiplet_partition
#print axioms sm_16plus_five_anomaly_cancellations
#print axioms spin10_sm_stabilizer_summary
#print axioms nullVecIm_nonzero_and_null
#print axioms finrank_stabVec_null
#print axioms derO'_noncomm_witness
#print axioms g22_norm_orbit_stabilizer_trichotomy

-- Module 2: LittleGroupNuclearRegimesCCWZ (R2 & R3)
#print axioms nl3TmrParams
#print axioms nl3TmrParams_valid
#print axioms epsEff
#print axioms waleckaPotentialOfParams
#print axioms waleckaPotentialOfParams_effectiveMass
#print axioms regimeConfig
#print axioms keepsU1p
#print axioms keepsU1n
#print axioms keepsSO3
#print axioms keepsSO2z
#print axioms keepsD2
#print axioms keepsZ2Mirror
#print axioms keepsParity
#print axioms keepsTimeReversal
#print axioms keepsSigRz
#print axioms rotContDim
#print axioms pairContDim
#print axioms transContDim
#print axioms dim_H_cont
#print axioms broken_trans
#print axioms broken_pair
#print axioms broken_rot
#print axioms dim_Qrad_modes
#print axioms symmetryStatusOf
#print axioms broken_generator_conservation
#print axioms regime_doublyMagicSpherical_status
#print axioms regime_semiMagicSuperfluid_status
#print axioms regime_axialDeformed_status
#print axioms regime_triaxialStatic_status
#print axioms regime_zAxisCranked_status
#print axioms regime_tiltedChiralCranked_status
#print axioms qradGoldstoneMode
#print axioms qradGoldstoneMode_drazin_and_inertia
#print axioms cmDipoleQradMode
#print axioms neutronPairingQradMode
#print axioms protonPairingQradMode
#print axioms rotGoldstoneQradTriple
#print axioms triaxialStatic_three_rotational_inertias
#print axioms qradGoldstoneMode_noncomm_symplectic
#print axioms blockTV_mat3_noncomm_witness
#print axioms SouriauNuclearBeta.angVel
#print axioms SouriauNuclearBeta.toVec6
#print axioms souriauNuclearExponent
#print axioms souriauNuclearBeta_thermodynamics
#print axioms rzActVec
#print axioms rzActVec_involutive
#print axioms rz_invariance_iff
#print axioms V_of_Omega
#print axioms V_of_Omega_equivariant
#print axioms rz_equivariant_response_vanishes_xy
#print axioms R_zMat4
#print axioms P_sigPlus4
#print axioms P_sigMinus4
#print axioms K_metric4
#print axioms T_rev4
#print axioms signature_projectors_and_involutions
#print axioms H_crank4
#print axioms K_nambu4
#print axioms H_crank4_transpose
#print axioms H_crank4_comm_Rz_iff
#print axioms H_crank4_signature_decouples_iff
#print axioms z_cranked_signature_decouples
#print axioms tilted_chiral_couples_signature_and_time_odd
#print axioms crank4_mat4_noncomm_exists
#print axioms crank4_noncomm_witnesses
#print axioms goldstoneChannelsOfStatus
#print axioms allowedCCWZInvariantsOfStatus
#print axioms ccwzModelStructure
#print axioms ccwzStructureOfModel
#print axioms ccwz_structure_independent_of_nl3_numbers
#print axioms nl3_constants_preserves_H_invariance

end AxiomPrints

/-! ## 3. Black-Box Acceptance & Regression Assertions Across R1–R3 -/

namespace LittleGroupStabilizerSelectionAuditTests

open Matrix
open InfoGeometry.Canonical.KleinianWittBornNullIncidence (octNorm)
open InfoGeometry.Canonical.Drazin (IsDrazinInverse)
open InfoGeometry.Canonical.MoorePenroseDrazin (drazinCore drazinNilp)
open InfoGeometry.Lie.SplitOctonionCDDerivations (DerO' octBasis finrank_derO')
open InfoGeometry.Lie.SplitOctonionCDOrbitsAndStabilizers
  (stabVec_e1 stabVec_e4 stabLine_null finrank_stabVec_e1 finrank_stabVec_e4 finrank_stabLine_null)
open InfoGeometry.Nuclear.DiracWaleckaMeanFieldCarrier (effectiveMass)
open InfoGeometry.Nuclear.WignerSouriauContractionBridge (so3Lx so3Ly)
open InfoGeometry.Synthesis.GoldstoneThoulessValatinBakamjianBridge
  (tvGoldstoneQ tvSymplectic2)
open InfoGeometry.Nuclear.LittleGroupWignerInternalBridge
open InfoGeometry.Nuclear.LittleGroupNuclearRegimesCCWZ

/-! ### R1 Regression Assertions -/

-- Massive SU(2): Casimir {0, 3/4, 2} and dimensions {1, 2, 3}, plus Trap T16 noncommutativity
example :
    (wignerSpinSectorOf .sigmaSpin0).casimirValue = 0 ∧
    (wignerSpinSectorOf .nucleonSpinHalf).casimirValue = 3 / 4 ∧
    (wignerSpinSectorOf .omegaRhoSpin1).casimirValue = 2 ∧
    (wignerSpinSectorOf .sigmaSpin0).multipletDim = 1 ∧
    (wignerSpinSectorOf .nucleonSpinHalf).multipletDim = 2 ∧
    (wignerSpinSectorOf .omegaRhoSpin1).multipletDim = 3 ∧
    (wignerSpinSectorOf .photonGluonMassless).hasGaugeRedundancy = true := by
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

example :
    spin0Casimir = (0 : ℂ) • (1 : Matrix (Fin 1) (Fin 1) ℂ) ∧
    spinHalfCasimir = (3 / 4 : ℂ) • (1 : InfoGeometry.Algebra.FiniteSpin.Mat2C) ∧
    spin1Casimir = (2 : ℂ) • (1 : InfoGeometry.Algebra.FiniteSpin.Mat3C) ∧
    spinHalfSx * spinHalfSy ≠ spinHalfSy * spinHalfSx ∧
    so3Lx * so3Ly ≠ so3Ly * so3Lx :=
  ⟨spin0_casimir_eq, spinHalf_casimir_eq, spin1_casimir_eq,
    spinHalf_noncomm_xy, massive_wigner_casimir_and_dim_separation.2.2.2.2.2.2.2.2.2.2⟩

-- Massless E(2) in so(3,1): 4×4 realization, brackets, dim = 3, gauge shift, and Weyl helicity
example :
    IsMasslessLittleGroupGen4 e2_Rz4 ∧
    IsMasslessLittleGroupGen4 e2_T14 ∧
    IsMasslessLittleGroupGen4 e2_T24 ∧
    e2_Rz4 * e2_T14 - e2_T14 * e2_Rz4 = e2_T24 ∧
    e2_Rz4 * e2_T24 - e2_T24 * e2_Rz4 = -e2_T14 ∧
    e2_T14 * e2_T24 - e2_T24 * e2_T14 = 0 ∧
    e2_Rz4 * e2_T14 ≠ e2_T14 * e2_Rz4 ∧
    Module.finrank ℝ (Submodule.span ℝ ({e2_Rz4, e2_T14, e2_T24} : Set InfoGeometry.Algebra.FiniteSpin.Mat4R)) = 3 :=
  ⟨e2_Rz4_mem_littleGroup, e2_T14_mem_littleGroup, e2_T24_mem_littleGroup,
    e2_4_bracket_Rz_T1, e2_4_bracket_Rz_T2, e2_4_bracket_T1_T2,
    e2_4_noncomm_Rz_T1, finrank_e2_4_span⟩

example (a b c₁ c₂ : ℝ) :
    (a • e2_T14 + b • e2_T24).mulVec (c₁ • epsPol1 + c₂ • epsPol2) =
      (a * c₁ + b * c₂) • pNull4 :=
  e2_4_gauge_shift_action a b c₁ c₂

example :
    spinHalfSz.mulVec ![1, 0] = (1 / 2 : ℂ) • ![1, 0] ∧
    spinHalfSz.mulVec ![0, 1] = (-1 / 2 : ℂ) • ![0, 1] :=
  ⟨weyl_helicity_plus_minus_half.1, weyl_helicity_plus_minus_half.2.1⟩

-- g_{2(2)} parabolic p₁ & Z(n₅): Killing form diag(-2,0,0), rank = 2 square-zero Z(n₅), and Der(𝕆') noncommutativity
example :
    wignerE2_g22 ≤ stabLine_null ∧
    Module.finrank ℝ wignerE2_g22 = 3 ∧
    Matrix.of (fun i j : Fin 3 =>
      killingForm ℝ wignerE2_g22 (wignerE2G22Basis i) (wignerE2G22Basis j)) =
      Matrix.diagonal ![-2, 0, 0] ∧
    g22CompactJ.1 * g22CenterT1.1 ≠ g22CenterT1.1 * g22CompactJ.1 :=
  ⟨wignerE2_g22_le_p1, finrank_wignerE2_g22, killingForm_wignerE2_g22_matrix, derO'_noncomm_witness⟩

example {T : DerO'} (hT : T ∈ centerN5_g22) (hT0 : T ≠ 0) :
    toImEnd T * toImEnd T = 0 ∧
    IsDrazinInverse (toImEnd T) 0 2 ∧
    Module.finrank ℝ (LinearMap.range (toImEnd T)) = 2 :=
  ⟨centerN5_g22_toImEnd_sq_zero hT,
    (centerN5_g22_toImEnd_drazin_zero hT).1,
    centerN5_g22_toImEnd_rank_two hT hT0⟩

-- Cl(5,5)_ℂ / Spin(10) 16_+ under S(U(3)_c × U(2)_L): (1,3,6,1,2,3), C₂ ∈ {0, 4/3}, 5 anomalies, Fock5 noncommutativity
example :
    aDag 0 * aAnn 0 ≠ aAnn 0 * aDag 0 ∧
    (smMultipletWords .s0_singlet).card = 1 ∧
    (smMultipletWords .bab_antidown).card = 3 ∧
    (smMultipletWords .baa_quarkDoublet).card = 6 ∧
    (smMultipletWords .b45_positron).card = 1 ∧
    (smMultipletWords .va_leptonDoublet).card = 2 ∧
    (smMultipletWords .vc_upAntiquark).card = 3 ∧
    evenWords5.card = 16 ∧
    (evenWords5.filter (fun w => wordNc w = 0 ∨ wordNc w = 3)).card = 4 ∧
    (evenWords5.filter (fun w => wordNc w = 1 ∨ wordNc w = 2)).card = 12 :=
  ⟨fock5_noncomm_witness,
    evenWords5_smMultiplet_partition.1,
    evenWords5_smMultiplet_partition.2.1,
    evenWords5_smMultiplet_partition.2.2.1,
    evenWords5_smMultiplet_partition.2.2.2.1,
    evenWords5_smMultiplet_partition.2.2.2.2.1,
    evenWords5_smMultiplet_partition.2.2.2.2.2.1,
    evenWords5_card,
    evenWords5_smMultiplet_partition.2.2.2.2.2.2.2.1,
    evenWords5_smMultiplet_partition.2.2.2.2.2.2.2.2⟩

example :
    (smMultipletSpecOf .s0_singlet).casimirSU3 = 0 ∧
    (smMultipletSpecOf .bab_antidown).casimirSU3 = 4 / 3 ∧
    (smMultipletSpecOf .baa_quarkDoublet).casimirSU3 = 4 / 3 ∧
    (smMultipletSpecOf .b45_positron).casimirSU3 = 0 ∧
    (smMultipletSpecOf .va_leptonDoublet).casimirSU3 = 0 ∧
    (smMultipletSpecOf .vc_upAntiquark).casimirSU3 = 4 / 3 :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

example :
    (∑ w ∈ evenWords5, wordHyperchargeQ w) = 0 ∧
    (∑ w ∈ evenWords5, wordHyperchargeQ w ^ 3) = 0 ∧
    (∑ w ∈ evenWords5.filter (fun w => wordNc w = 1 ∨ wordNc w = 2), wordHyperchargeQ w) = 0 ∧
    (∑ w ∈ evenWords5.filter (fun w => wordNw w = 1), wordHyperchargeQ w) = 0 ∧
    ((evenWords5.filter (fun w => wordNc w = 1)).card : ℤ) -
      ((evenWords5.filter (fun w => wordNc w = 2)).card : ℤ) = 0 :=
  sm_16plus_five_anomaly_cancellations

-- g_{2(2)} norm-orbit stabilizer dimensions (8, 8, 8, 9)
example :
    Module.finrank ℝ DerO' = 14 ∧
    (internalOrbitSpecOf .g22PositiveNorm).stabilizerDim = 8 ∧
    (internalOrbitSpecOf .g22NegativeNorm).stabilizerDim = 8 ∧
    (internalOrbitSpecOf .g22NullVector).stabilizerDim = 8 ∧
    (internalOrbitSpecOf .g22NullLineP1).stabilizerDim = 9 ∧
    octNorm (octBasis 1) = 1 ∧
    octNorm (octBasis 4) = -1 ∧
    octNorm (octBasis 1 + octBasis 4) = 0 ∧
    Module.finrank ℝ stabVec_e1 = 8 ∧
    Module.finrank ℝ stabVec_e4 = 8 ∧
    Module.finrank ℝ stabLine_null = 9 :=
  ⟨finrank_derO', rfl, rfl, rfl, rfl,
    g22_norm_orbit_stabilizer_trichotomy.2.1.1,
    g22_norm_orbit_stabilizer_trichotomy.2.2.1.1,
    g22_norm_orbit_stabilizer_trichotomy.2.2.2.1,
    finrank_stabVec_e1, finrank_stabVec_e4, finrank_stabLine_null⟩

/-! ### R2 Regression Assertions -/

-- Universal broken-generator conservation dim_H_cont + dim_Qrad_modes = 8
example (cfg : MeanFieldConfig) :
    dim_H_cont cfg + dim_Qrad_modes cfg = 8 :=
  broken_generator_conservation cfg

-- All 6 nuclear regimes: derived H_MF & dim_H_cont + dim_Qrad_modes = 8
example :
    (symmetryStatusOf (regimeConfig .doublyMagicSpherical)).dim_H_cont = 5 ∧
    (symmetryStatusOf (regimeConfig .doublyMagicSpherical)).dim_Qrad_modes = 3 ∧
    (symmetryStatusOf (regimeConfig .semiMagicSuperfluid)).dim_H_cont = 4 ∧
    (symmetryStatusOf (regimeConfig .semiMagicSuperfluid)).dim_Qrad_modes = 4 ∧
    (symmetryStatusOf (regimeConfig .axialDeformed)).dim_H_cont = 1 ∧
    (symmetryStatusOf (regimeConfig .axialDeformed)).dim_Qrad_modes = 7 ∧
    (symmetryStatusOf (regimeConfig .triaxialStatic)).dim_H_cont = 0 ∧
    (symmetryStatusOf (regimeConfig .triaxialStatic)).dim_Qrad_modes = 8 ∧
    (symmetryStatusOf (regimeConfig .zAxisCranked)).dim_H_cont = 0 ∧
    (symmetryStatusOf (regimeConfig .zAxisCranked)).dim_Qrad_modes = 8 ∧
    (symmetryStatusOf (regimeConfig .tiltedChiralCranked)).dim_H_cont = 0 ∧
    (symmetryStatusOf (regimeConfig .tiltedChiralCranked)).dim_Qrad_modes = 8 := by
  rw [regime_doublyMagicSpherical_status, regime_semiMagicSuperfluid_status,
    regime_axialDeformed_status, regime_triaxialStatic_status,
    regime_zAxisCranked_status, regime_tiltedChiralCranked_status]
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

-- Distinguish discrete stabilizer flags across all 6 regimes
example :
    (symmetryStatusOf (regimeConfig .doublyMagicSpherical)).keepsSO3 = true ∧
    (symmetryStatusOf (regimeConfig .semiMagicSuperfluid)).keepsU1n = false ∧
    (symmetryStatusOf (regimeConfig .axialDeformed)).keepsSO2z = true ∧
    (symmetryStatusOf (regimeConfig .triaxialStatic)).keepsD2 = true ∧
    (symmetryStatusOf (regimeConfig .zAxisCranked)).keepsTimeReversal = false ∧
    (symmetryStatusOf (regimeConfig .zAxisCranked)).keepsSigRz = true ∧
    (symmetryStatusOf (regimeConfig .tiltedChiralCranked)).keepsSigRz = false := by
  rw [regime_doublyMagicSpherical_status, regime_semiMagicSuperfluid_status,
    regime_axialDeformed_status, regime_triaxialStatic_status,
    regime_zAxisCranked_status, regime_tiltedChiralCranked_status]
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

-- Triaxial static: 3 rotational Q_rad modes with independent inertias (I_x, I_y, I_z)
example (I_x I_y I_z : ℝ) (hIx : I_x ≠ 0) (hIy : I_y ≠ 0) (hIz : I_z ≠ 0) :
    broken_rot (regimeConfig .triaxialStatic) = 3 ∧
    (∀ k : Fin 3,
      let N := rotGoldstoneQradTriple I_x I_y I_z k
      N * N = 0 ∧ IsDrazinInverse N 0 2 ∧ drazinNilp N 0 = N ∧ drazinCore N 0 = 0 ∧ N ≠ 0) ∧
    dotProduct (Matrix.mulVec (rotGoldstoneQradTriple I_x I_y I_z 0) tvGoldstoneQ)
      (Matrix.mulVec tvSymplectic2 tvGoldstoneQ) = I_x⁻¹ ∧
    dotProduct (Matrix.mulVec (rotGoldstoneQradTriple I_x I_y I_z 1) tvGoldstoneQ)
      (Matrix.mulVec tvSymplectic2 tvGoldstoneQ) = I_y⁻¹ ∧
    dotProduct (Matrix.mulVec (rotGoldstoneQradTriple I_x I_y I_z 2) tvGoldstoneQ)
      (Matrix.mulVec tvSymplectic2 tvGoldstoneQ) = I_z⁻¹ := by
  have h := triaxialStatic_three_rotational_inertias 64 nl3TmrParams 1.5 I_x I_y I_z 1 1
    (mul_one 1) hIx hIy hIz
  exact ⟨h.1, h.2.1, h.2.2.2.2.1, h.2.2.2.2.2.1, h.2.2.2.2.2.2.1⟩

-- z-axis cranking: R_z-invariant Ω = ![0,0,0.4] drives V_x = V_y = 0, decouples signature, breaks T
example :
    let Ω : Fin 3 → ℝ := ![0, 0, 0.4]
    let V := V_of_Omega 1.0 Ω
    let H := H_crank4 nl3TmrParams (regimeConfig .zAxisCranked) (V 0) (V 1) (V 2)
    rzActVec Ω = Ω ∧
    V 0 = 0 ∧ V 1 = 0 ∧ V 2 ≠ 0 ∧
    comm4 H R_zMat4 = 0 ∧
    P_sigPlus4 * H * P_sigMinus4 = 0 ∧
    P_sigMinus4 * H * P_sigPlus4 = 0 ∧
    comm4 H T_rev4 ≠ 0 := by
  have hΩ_rz : rzActVec (![0, 0, 0.4] : Fin 3 → ℝ) = ![0, 0, 0.4] :=
    (rz_invariance_iff _).mpr ⟨rfl, rfl⟩
  have hΩz : (![0, 0, 0.4] : Fin 3 → ℝ) 2 ≠ 0 := by norm_num
  have hc : (1.0 : ℝ) ≠ 0 := by norm_num
  have hz := z_cranked_signature_decouples nl3TmrParams ![0, 0, 0.4] 1.0 1.0 hΩ_rz hΩz hc hc
  exact ⟨hΩ_rz, hz.2.1.1, hz.2.1.2.1, hz.2.1.2.2, hz.2.2.1, hz.2.2.2.1, hz.2.2.2.2.1, hz.2.2.2.2.2⟩

-- Tilted / chiral cranking: V_x = 0.2, V_y = 0.15 couples signature blocks and Nambu-Krein matrix
example :
    let cfg := regimeConfig .tiltedChiralCranked
    let H := H_crank4 nl3TmrParams cfg 0.2 0.15 0.35
    let K := K_nambu4 nl3TmrParams cfg 0.2 0.15 0.35
    let W := waleckaPotentialOfParams nl3TmrParams 0.15 0.16 (-0.02) 0.2 0.15 0.35
    comm4 H R_zMat4 ≠ 0 ∧
    P_sigPlus4 * H * P_sigMinus4 ≠ 0 ∧
    comm4 K R_zMat4 ≠ 0 ∧
    W.vectorSpace = ![0.2, 0.15, 0.35] :=
  tilted_chiral_couples_signature_and_time_odd nl3TmrParams 0.15 0.16 (-0.02) 0.2 0.15 0.35
    (Or.inl (by norm_num))

-- Trap T16 noncommutativity witnesses on Q_rad (2×2), TV (3×3), and cranked RHB/Nambu-Krein (4×4)
example :
    (∃ A B : Matrix (Fin 2) (Fin 2) ℝ, A * B ≠ B * A) ∧
    (∃ A B : Matrix (Fin 3) (Fin 3) ℝ, A * B ≠ B * A) ∧
    (H_crank4 nl3TmrParams (regimeConfig .tiltedChiralCranked) 1 0 0.5 * R_zMat4 ≠
      R_zMat4 * H_crank4 nl3TmrParams (regimeConfig .tiltedChiralCranked) 1 0 0.5) ∧
    (H_crank4 nl3TmrParams (regimeConfig .zAxisCranked) 0 0 0.5 * T_rev4 ≠
      T_rev4 * H_crank4 nl3TmrParams (regimeConfig .zAxisCranked) 0 0 0.5) ∧
    (K_nambu4 nl3TmrParams (regimeConfig .tiltedChiralCranked) 1 0 0.5 * R_zMat4 ≠
      R_zMat4 * K_nambu4 nl3TmrParams (regimeConfig .tiltedChiralCranked) 1 0 0.5) :=
  ⟨qradGoldstoneMode_noncomm_symplectic, blockTV_mat3_noncomm_witness,
    crank4_noncomm_witnesses.1, crank4_noncomm_witnesses.2.1, crank4_noncomm_witnesses.2.2⟩

/-! ### R3 Regression Assertions: CCWZ Structure vs NL3+TMR Numbers -/

private def nl3AltParams : NL3TMRParameters where
  M_N := 938.0
  m_σ := 508.194
  m_ω := 782.501
  m_ρ := 763.0
  g_σ := 9.5
  g_ω := 12.868
  g_ρ := 4.474
  G_pair := 650.0
  g₂ := -10.431
  g₃ := -28.885
  a_TMR := 0.644

-- Varying M_N, g_σ, G_pair changes effectiveMass and H_crank4 while keeping CCWZModelStructure identical
-- across all 6 regimes and preserving R_z commutation & signature block decoupling.
example (reg : NuclearRegime) :
    ccwzStructureOfModel reg nl3TmrParams = ccwzStructureOfModel reg nl3AltParams ∧
    effectiveMass (waleckaPotentialOfParams nl3TmrParams 0.15 0.16 (-0.02) 0 0 0.4) ≠
      effectiveMass (waleckaPotentialOfParams nl3AltParams 0.15 0.16 (-0.02) 0 0 0.4) := by
  have hMass :
      nl3TmrParams.M_N - (nl3TmrParams.g_σ ^ 2 / nl3TmrParams.m_σ ^ 2) * (0.15 : ℝ) ≠
      nl3AltParams.M_N - (nl3AltParams.g_σ ^ 2 / nl3AltParams.m_σ ^ 2) * (0.15 : ℝ) := by
    simp [nl3TmrParams, nl3AltParams]
    norm_num
  have hSep :=
    ccwz_structure_independent_of_nl3_numbers reg nl3TmrParams nl3AltParams
      0.15 0.16 (-0.02) 0 0 0.4 hMass
  exact ⟨hSep.1, hSep.2.2.2.2.1⟩

example (V_z : ℝ) :
    (H_crank4 nl3TmrParams (regimeConfig .zAxisCranked) 0 0 V_z) 0 0 ≠
      (H_crank4 nl3AltParams (regimeConfig .zAxisCranked) 0 0 V_z) 0 0 ∧
    comm4 (H_crank4 nl3AltParams (regimeConfig .zAxisCranked) 0 0 V_z) R_zMat4 = 0 ∧
    P_sigPlus4 * H_crank4 nl3AltParams (regimeConfig .zAxisCranked) 0 0 V_z * P_sigMinus4 = 0 ∧
    P_sigMinus4 * H_crank4 nl3AltParams (regimeConfig .zAxisCranked) 0 0 V_z * P_sigPlus4 = 0 := by
  have hEps : epsEff nl3TmrParams ≠ epsEff nl3AltParams := by
    simp [epsEff, nl3TmrParams, nl3AltParams]
    norm_num
  have hInv := nl3_constants_preserves_H_invariance nl3TmrParams nl3AltParams V_z hEps
  have hAlt := hInv.2 nl3AltParams
  exact ⟨hInv.1, hAlt.1, hAlt.2.1, hAlt.2.2⟩

end LittleGroupStabilizerSelectionAuditTests
