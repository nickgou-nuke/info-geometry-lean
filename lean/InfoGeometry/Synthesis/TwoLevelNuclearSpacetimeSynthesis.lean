/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import InfoGeometry.Nuclear.TwoLevelLevel1NuclearCCWZ
import InfoGeometry.PureMath.TwoLevelLevel2SpacetimeHfbBridge
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

set_option autoImplicit false

/-!
# Two-Level Nuclear–Spacetime `G/H` Synthesis & `NL3+TMR` Separation

Composes Level 1 (`TwoLevelLevel1NuclearCCWZ`) and Level 2 (`TwoLevelLevel2SpacetimeHfbBridge`)
into a single unified formalization:

1. **`TwoLevelModelStructure`**:
   Bundles the symmetry-determined Level 1 nuclear CCWZ Goldstone manifold data
   (`NuclearRegimeId`, `dim_H_cont`, `dim_Qrad`, `CosetFactorDecomposition`, `H_β` decoupling)
   with the symmetry-determined Level 2 spacetime & HFB Grassmannian data (`Gr(2,4)` chart
   `graphPlucker (solder x)`, `g_{+2}` Palatini soldering, real `IsHfbProjector`, complex
   `IsComplexHfbProjector`, and `thoulessExteriorEven4 ∈ Λ^even(ℝ⁴)`).
2. **`two_level_nuclear_spacetime_unified_theorem`**:
   Simultaneously certifies all Level 1 and Level 2 identities across all 6 `ge64-model`
   regimes, Drazin `N² = 0` (`M_CM = A * M_N`), `H_crank4` / `K_nambu4` signature commutation,
   `p₂₃ = ½ ∑ I_{αβ} X^{αβ}`, `su(2,2)` 5-grading, both `O(n)` and `U(n)` HFB vacuum
   stabilizers & Thouless charts, Cartan pure-spinor quadrics, and the Onishi Pfaffian identity.
3. **`two_level_nl3_tmr_strict_separation`**:
   Proves `TwoLevelModelStructure` is identically invariant under arbitrary changes of
   `RMFScalarConstants` (`nl3TmrConstants ≠ altPositiveConstants`), while `M_CM`,
   `DiracWaleckaPotential`, and `K_nambu4` genuinely vary with the phenomenological couplings.
-/

noncomputable section

namespace InfoGeometry.Synthesis.TwoLevelNuclearSpacetimeSynthesis

open scoped BigOperators Matrix
open InfoGeometry.Canonical.Drazin
open InfoGeometry.Algebraic.GoldstoneThoulessValatinDrazin
open InfoGeometry.Synthesis.GoldstoneThoulessValatinBakamjianBridge
open InfoGeometry.Nuclear.DiracWaleckaMeanFieldCarrier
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

/-! ## Section 1: Explicit Trap T16 Non-Commutativity Witnesses -/

theorem synthesis_mat_noncomm_witnesses :
    (∃ A B : Matrix (Fin 2) (Fin 2) ℝ, A * B ≠ B * A) ∧
    (∃ A B : Matrix (Fin 4) (Fin 4) ℝ, A * B ≠ B * A) ∧
    (∃ A B : Matrix (Fin 2) (Fin 2) ℂ, A * B ≠ B * A) ∧
    (∃ A B : Matrix (Fin 4) (Fin 4) ℂ, A * B ≠ B * A) ∧
    (∃ A B : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℂ, A * B ≠ B * A) :=
  ⟨level1_mat2_real_noncomm_witness,
    level1_mat4_real_noncomm_witness,
    level2_mat2_complex_noncomm,
    level2_mat4_complex_noncomm,
    level2_mat2sum2_complex_noncomm⟩

/-! ## Section 2: `TwoLevelModelStructure` (Symmetry-Determined `G/H` Bundle) -/

/-- Symmetry-determined two-level homogeneous-space structure bundling Level 1
    (`G_sym / H_MF`, `H_β`) and Level 2 (`SU(2,2)/P = Gr(2,4)`, `g_{+2}`, `SO(2N)/U(N)`). -/
structure TwoLevelModelStructure where
  regime : NuclearRegimeId
  dimHCont : ℕ
  dimQRad : ℕ
  goldstoneChannels : CosetFactorDecomposition
  stabilizerStructure : StabilizerDeterminedStructure
  hBetaDecoupled : Bool
  spacetimeChart : Matrix (Fin 2) (Fin 2) ℂ
  pluckerPoint : Plucker6 ℂ
  palatiniSoldering : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℂ
  hfbRealProjector : Matrix (Fin 4 ⊕ Fin 4) (Fin 4 ⊕ Fin 4) ℝ
  hfbComplexProjector : Matrix (Fin 4 ⊕ Fin 4) (Fin 4 ⊕ Fin 4) ℂ
  thoulessExterior : Ext4

instance : Inhabited TwoLevelModelStructure :=
  ⟨{ regime := .doublyMagicSpherical
     dimHCont := continuousStabilizerDim .doublyMagicSpherical
     dimQRad := brokenContinuousCount .doublyMagicSpherical
     goldstoneChannels := canonicalCosetDecomposition .doublyMagicSpherical
     stabilizerStructure := predictedStabilizerStructure (canonicalSelectionDatum .doublyMagicSpherical)
     hBetaDecoupled := true
     spacetimeChart := solder (realFourVectorToComplex (1, 0, 0, 0))
     pluckerPoint := graphPlucker (solder (realFourVectorToComplex (1, 0, 0, 0)))
     palatiniSoldering := su22Block 0 (solder (realFourVectorToComplex (1, 0, 0, 0))) 0 0
     hfbRealProjector := thoulessProjector 0 1
     hfbComplexProjector := complexThoulessProjector 0 1
     thoulessExterior := thoulessExteriorEven4 0 }⟩

/-- Extracts the symmetry-determined `TwoLevelModelStructure` from a realized Level 1
    `MeanFieldSystem` (at constants `c`) and Level 2 spacetime / HFB data. -/
def extractTwoLevelModelStructure
    (r : NuclearRegimeId) (c : RMFScalarConstants) (x : ℝ × ℝ × ℝ × ℝ)
    (Z_real U_real : Matrix (Fin 4) (Fin 4) ℝ)
    (Z_c U2_c : Matrix (Fin 4) (Fin 4) ℂ) : TwoLevelModelStructure :=
  let sys := buildMeanFieldSystem (canonicalSelectionDatum r) c
  let st := extractStabilizerStructure sys
  let X := solder (realFourVectorToComplex x)
  { regime := r
    dimHCont := continuousStabilizerDim r
    dimQRad := st.qRadModeCount
    goldstoneChannels := canonicalCosetDecomposition r
    stabilizerStructure := st
    hBetaDecoupled := st.allowedChannels.sigRzBlockDecoupled
    spacetimeChart := X
    pluckerPoint := graphPlucker X
    palatiniSoldering := su22Block 0 X 0 0
    hfbRealProjector := thoulessProjector Z_real U_real
    hfbComplexProjector := complexThoulessProjector Z_c U2_c
    thoulessExterior := thoulessExteriorEven4 Z_real }

/-! ## Section 3: Unified Two-Level Theorem & Strict `NL3+TMR` Separation -/

/-- **`two_level_nuclear_spacetime_unified_theorem`**:
    simultaneously certifies every Level 1 and Level 2 mathematical claim across all 6
    `ge64-model` nuclear regimes, Drazin `N² = 0`, `M_CM = A * M_N`, `H_crank4`/`K_nambu4`,
    `Gr(2,4)` `p₂₃ = ½ ∑ I_{αβ} X^{αβ}` & Pauli soldering, `su(2,2)` 5-grading `e_μ ∈ g_{+2}`,
    real `O(4)` & complex `U(4)` HFB vacuum stabilizers / Thouless charts, Cartan pure-spinor
    quadric, and exact Onishi Pfaffian identity with the outer square. -/
theorem two_level_nuclear_spacetime_unified_theorem
    (r : NuclearRegimeId) (A : ℕ) (hA : 0 < A) (c : RMFScalarConstants)
    (del Vx Vy Vz : ℝ)
    (Z₁ Z₂ : Twistor4) (x y : ℝ × ℝ × ℝ × ℝ)
    (ωL ωR e₁ e₂ f : Matrix (Fin 2) (Fin 2) ℂ)
    (U_on Z_real U_real : Matrix (Fin 4) (Fin 4) ℝ)
    (hUon1 : U_on * U_onᵀ = 1) (hUon2 : U_onᵀ * U_on = 1)
    (hZ_skew : Z_realᵀ = -Z_real) (hU_symm : U_realᵀ = U_real)
    (hU_inv : U_real * U_real * (1 + Z_realᵀ * Z_real) = 1)
    (hZU_comm : Z_real * (U_real * U_real) = (U_real * U_real) * Z_real)
    (U_un Z_c U2_c : Matrix (Fin 4) (Fin 4) ℂ)
    (hUun1 : U_un * U_unᴴ = 1) (hUun2 : U_unᴴ * U_un = 1)
    (hZc_skew : Z_cᵀ = -Z_c) (hU2_herm : U2_cᴴ = U2_c)
    (hU2_left : U2_c * (1 + Z_cᴴ * Z_c) = 1)
    (hU2_right : (1 + Z_cᴴ * Z_c) * U2_c = 1) :
    -- Level 1: 8D G_sym conservation, coset factors, CM Drazin mode, and 4×4 K_nambu4
    (continuousStabilizerDim r + brokenContinuousCount r = 8 ∧
      (canonicalCosetDecomposition r).contStabilizerDim +
        (canonicalCosetDecomposition r).totalGoldstoneDim = 8) ∧
    (cmCollectiveMass A c = (A : ℝ) * c.mN ∧
      tvGoldstoneBlock ((cmCollectiveMass A c)⁻¹) *
        tvGoldstoneBlock ((cmCollectiveMass A c)⁻¹) = 0) ∧
    (((H_crank4 (rmfSingleParticleEps c) del Vx Vy Vz * R_zMat4 =
        R_zMat4 * H_crank4 (rmfSingleParticleEps c) del Vx Vy Vz) ↔ (Vx = 0 ∧ Vy = 0)) ∧
      ((K_nambu4 (rmfSingleParticleEps c) del Vx Vy Vz * R_zMat4 =
        R_zMat4 * K_nambu4 (rmfSingleParticleEps c) del Vx Vy Vz) ↔ (Vx = 0 ∧ Vy = 0))) ∧
    -- Level 2: Gr(2,4) p23 = ½ I·X, Minkowski Pauli signature, su(2,2) 5-grading
    ((twistorPairPlucker Z₁ Z₂).p23 = bivectorInfinityContraction (skewBivectorOfPair Z₁ Z₂) ∧
      normalizedInterval (graphPlucker (solder (realFourVectorToComplex x)))
        (graphPlucker (solder (realFourVectorToComplex y))) =
        minkowskiSq4 (subVec4 (realFourVectorToComplex x) (realFourVectorToComplex y)) ∧
      (bruhatExpUpper4 (solder (realFourVectorToComplex x)))ᴴ * twistorMetric4 *
        bruhatExpUpper4 (solder (realFourVectorToComplex x)) = twistorMetric4) ∧
    ((∀ μ : Fin 4,
        su22GradingH * palatiniSolderingBasis μ - palatiniSolderingBasis μ * su22GradingH =
          (2 : ℂ) • palatiniSolderingBasis μ) ∧
      (su22Block 0 e₁ 0 0 * su22Block 0 e₂ 0 0 -
        su22Block 0 e₂ 0 0 * su22Block 0 e₁ 0 0 = 0) ∧
      (su22Block ωL 0 0 ωR * su22Block 0 e₁ 0 0 -
        su22Block 0 e₁ 0 0 * su22Block ωL 0 0 ωR =
          su22Block 0 (ωL * e₁ - e₁ * ωR) 0 0) ∧
      (su22Block 0 0 f 0 * su22Block 0 e₁ 0 0 -
        su22Block 0 e₁ 0 0 * su22Block 0 0 f 0 =
          su22Block (-(e₁ * f)) 0 0 (f * e₁)) ∧
      ((su22Block 0 (solder (realFourVectorToComplex x)) 0 0)ᴴ * twistorMetric4 +
        twistorMetric4 * su22Block 0 (solder (realFourVectorToComplex x)) 0 0 = 0)) ∧
    -- Level 2: Real O(4) & Complex U(4) HFB Grassmannian + Λ^even Cartan quadric & Onishi Pf²
    (IsHfbProjector (thoulessProjector Z_real U_real) ∧
      realOnDiagEmbed U_on * Matrix.fromBlocks (0 : Matrix (Fin 4) (Fin 4) ℝ) 0 0 1 *
        (realOnDiagEmbed U_on)ᵀ = Matrix.fromBlocks 0 0 0 1 ∧
      IsComplexHfbProjector (complexThoulessProjector Z_c U2_c) ∧
      complexUnDiagEmbed U_un * complexHfbVacuum 4 * (complexUnDiagEmbed U_un)ᴴ =
        complexHfbVacuum 4 ∧
      thoulessExteriorEven4 Z_real ∈ evenSubalgebra4 ∧
      (1 + Z_realᵀ * Z_real).det =
        (fockInner4 (thoulessExteriorEven4 Z_real) (thoulessExteriorEven4 Z_real)) ^ 2) := by
  have hL1_cons := broken_generator_conservation r
  have hL1_coset := coset_manifold_decomposition r
  have hL1_cm := cm_qrad_drazin_mode A hA c
  have hL2_gr := su22_five_grading ωL ωR e₁ e₁ e₂ f x
  have hL2_on := realOnVacuumStabilizer U_on hUon1 hUon2
  have hL2_un := complexUnVacuumStabilizer U_un hUun1 hUun2
  have hL2_ext := thouless_exterior_cartan_quadric_and_onishi_pfaffian Z_real hZ_skew
  refine ⟨⟨hL1_cons, hL1_coset.2.2.1⟩,
    ⟨cmCollectiveMass_eq A c, hL1_cm.1⟩,
    ⟨H_crank4_comm_Rz_iff (rmfSingleParticleEps c) del Vx Vy Vz,
      K_nambu4_comm_Rz_iff (rmfSingleParticleEps c) del Vx Vy Vz⟩,
    ⟨(p23_eq_half_infinity_contraction Z₁ Z₂).1,
      (pauli_plucker_interval_eq_minkowski_sq (realFourVectorToComplex x)
        (realFourVectorToComplex y)).2,
      bruhat_exp_upper4_real_pauli_preserves_twistor_metric x.1 x.2.1 x.2.2.1 x.2.2.2⟩,
    ⟨hL2_gr.2.1, hL2_gr.2.2.2.2.1, hL2_gr.2.2.2.2.2.1, hL2_gr.2.2.2.2.2.2.1,
      hL2_gr.2.2.2.2.2.2.2.2⟩,
    ⟨isHfbProjector_thouless Z_real U_real hZ_skew hU_symm hU_inv hZU_comm,
      hL2_on.2.2.2.1,
      isComplexHfbProjector_thouless Z_c U2_c hZc_skew hU2_herm hU2_left hU2_right,
      hL2_un.2.2.2.1,
      hL2_ext.1,
      hL2_ext.2.2.2⟩⟩

/-- **`two_level_nl3_tmr_strict_separation`**:
    proves that for all 6 nuclear regimes `r`, all Level 2 coordinates `(x, Z_real, U_real, Z_c, U2_c)`,
    and any two RMF parameter sets `c₁, c₂ : RMFScalarConstants`:
    1. `extractTwoLevelModelStructure` is identically invariant (`s₁ = s₂`),
    2. `nl3TmrConstants ≠ altPositiveConstants` while `waleckaRMFBoundarySpec` disclaims any
       derivation of NL3 couplings or massive meson identification from `G₂`,
    3. Phenomenological observables `M_CM`, `realizedWaleckaPotential`, `rmfSingleParticleEps`,
       and `K_nambu4` genuinely vary between `nl3TmrConstants` and `altPositiveConstants`. -/
theorem two_level_nl3_tmr_strict_separation
    (A : ℕ) (hA : 0 < A) (del Vx Vy Vz : ℝ)
    (x : ℝ × ℝ × ℝ × ℝ)
    (Z_real U_real : Matrix (Fin 4) (Fin 4) ℝ)
    (Z_c U2_c : Matrix (Fin 4) (Fin 4) ℂ) :
    nl3TmrConstants ≠ altPositiveConstants ∧
    ¬ waleckaRMFBoundarySpec.claimsG2DerivationOfNL3Couplings ∧
    ¬ waleckaRMFBoundarySpec.identifiesMassiveMesonsWithG2Gauge ∧
    (∀ (r : NuclearRegimeId) (c₁ c₂ : RMFScalarConstants),
      extractTwoLevelModelStructure r c₁ x Z_real U_real Z_c U2_c =
        extractTwoLevelModelStructure r c₂ x Z_real U_real Z_c U2_c) ∧
    (∀ r : NuclearRegimeId,
      let d := canonicalSelectionDatum r
      cmCollectiveMass A nl3TmrConstants ≠ cmCollectiveMass A altPositiveConstants ∧
      realizedWaleckaPotential d nl3TmrConstants ≠ realizedWaleckaPotential d altPositiveConstants ∧
      rmfSingleParticleEps nl3TmrConstants ≠ rmfSingleParticleEps altPositiveConstants ∧
      K_nambu4 (rmfSingleParticleEps nl3TmrConstants) del Vx Vy Vz ≠
        K_nambu4 (rmfSingleParticleEps altPositiveConstants) del Vx Vy Vz) := by
  have hinv : ∀ (r : NuclearRegimeId) (c₁ c₂ : RMFScalarConstants),
      extractTwoLevelModelStructure r c₁ x Z_real U_real Z_c U2_c =
        extractTwoLevelModelStructure r c₂ x Z_real U_real Z_c U2_c := by
    intro r c₁ c₂
    dsimp [extractTwoLevelModelStructure]
    have hst1 := extract_build_eq_predicted (canonicalSelectionDatum r) c₁
    have hst2 := extract_build_eq_predicted (canonicalSelectionDatum r) c₂
    simp only [hst1, hst2]
  have hcm : cmCollectiveMass A nl3TmrConstants ≠ cmCollectiveMass A altPositiveConstants := by
    intro h
    have hA_ne : (A : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hA)
    have hm := mul_left_cancel₀ hA_ne h
    norm_num [nl3TmrConstants, altPositiveConstants] at hm
  have heps : rmfSingleParticleEps nl3TmrConstants ≠ rmfSingleParticleEps altPositiveConstants := by
    norm_num [rmfSingleParticleEps, nl3TmrConstants, altPositiveConstants]
  have hk : K_nambu4 (rmfSingleParticleEps nl3TmrConstants) del Vx Vy Vz ≠
      K_nambu4 (rmfSingleParticleEps altPositiveConstants) del Vx Vy Vz := by
    intro h
    have h00 := congrArg (fun M : Matrix (Fin 4) (Fin 4) ℝ => M 0 0) h
    simp [K_nambu4, K_metric4, H_crank4, Matrix.mul_apply, Fin.sum_univ_four] at h00
    exact heps h00
  refine ⟨nl3_tmr_constants_ne_alt_positive_constants,
    walecka_no_NL3_from_G2_claimed, walecka_no_G2_gauge_identification, hinv, fun r => ?_⟩
  have hpot := (scalar_constants_independent_of_stabilizer.2.2.2 r).1
  exact ⟨hcm, hpot, heps, hk⟩

end InfoGeometry.Synthesis.TwoLevelNuclearSpacetimeSynthesis
