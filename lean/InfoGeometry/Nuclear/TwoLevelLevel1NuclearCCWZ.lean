/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import InfoGeometry.Nuclear.NuclearRegimeStabilizerHierarchy
import InfoGeometry.Synthesis.StabilizerFreeConstantSeparation
import InfoGeometry.Synthesis.GoldstoneThoulessValatinBakamjianBridge
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NoncommRing
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

set_option autoImplicit false

/-!
# Level 1: Collective Nuclear CCWZ Goldstone Manifold `G_sym / H_MF`

Bridges `NuclearRegimeStabilizerHierarchy`, `GoldstoneThoulessValatinDrazin`,
`GoldstoneThoulessValatinBakamjianBridge`, `DiracWaleckaMeanFieldCarrier`, and
`StabilizerFreeConstantSeparation` without duplicating existing declarations:

1. **8D Continuous Ambient Symmetry `G_sym = ISO(3) × U(1)_p × U(1)_n` and
   `broken_generator_conservation`**:
   Restricts `survivingGenerators` to the 8 continuous generators
   `(P_x, P_y, P_z, J_x, J_y, J_z, N_p, N_n)` with dimensions `(5, 4, 1, 0, 0, 0)`
   and proves `continuousStabilizerDim r + brokenContinuousCount r = 8` for all 6
   `ge64-model` regimes, plus the predicate-based `MeanFieldConfig` version
   `dimHCont cfg + dimQRadModes cfg = 8`.
2. **`coset_manifold_decomposition`**:
   Certifies the CCWZ coset factors `ℝ³ ⊂ ISO(3)/SO(3)`, `SO(3)/H_rot` (`{0}`, `S²`,
   or `SO(3)`), and `U(1)_p × U(1)_n` (`S¹_p × S¹_n`), along with Souriau `H_β`
   joint stabilizers and positive triaxial inertias `(I_x, I_y, I_z)`.
3. **Center-of-Mass Thouless–Valatin Mass `M_CM = A * M_N` & Drazin Radical `Q_rad`**:
   Realizes `κ = (A * c.mN)⁻¹` in both `tvGoldstoneBlock κ` (`N² = 0`, `IsDrazinInverse N 0 2`,
   `Q_rad = 1`, `P_core = 0`) and `mkBlockSymplecticDrazin` (`SymplecticIndex2Drazin`).
4. **4×4 `(Nambu 2) ⊗ (Signature 2)` Cranking & Signature Operators (`H_crank4`, `K_nambu4`)**:
   Proves the bidirectional signature-commutation equivalences
   `[H_crank4, R_z] = 0 ↔ P_+ H_crank4 P_- = 0 ∧ P_- H_crank4 P_+ = 0 ↔ V_x = 0 ∧ V_y = 0`
   and `[K_nambu4, R_z] = 0 ↔ V_x = 0 ∧ V_y = 0`, plus explicit `zAxisCranked` vs
   `tiltedChiralCranked` witnesses.
-/

noncomputable section

namespace InfoGeometry.Nuclear.TwoLevelLevel1NuclearCCWZ

open scoped BigOperators Matrix
open InfoGeometry.Canonical.Drazin
open InfoGeometry.Algebraic.GoldstoneThoulessValatinDrazin
open InfoGeometry.Synthesis.GoldstoneThoulessValatinBakamjianBridge
open InfoGeometry.Nuclear.DiracWaleckaMeanFieldCarrier
open InfoGeometry.Nuclear.TriaxialPRMRealD2Bridge
open InfoGeometry.Nuclear.NuclearRegimeStabilizerHierarchy
open InfoGeometry.Synthesis.StabilizerFreeConstantSeparation

/-! ## Section 1: Explicit Trap T16 Non-Commutativity Witnesses -/

/-- Re-exported T16 non-commutativity witness for `Matrix (Fin 2) (Fin 2) ℝ`. -/
theorem level1_mat2_real_noncomm_witness :
    ∃ A B : Matrix (Fin 2) (Fin 2) ℝ, A * B ≠ B * A :=
  matrix2_real_noncomm_witness

/-- Re-exported T16 non-commutativity witness for `Matrix (Fin 4) (Fin 4) ℝ`. -/
theorem level1_mat4_real_noncomm_witness :
    ∃ A B : Matrix (Fin 4) (Fin 4) ℝ, A * B ≠ B * A :=
  matrix4_real_noncomm_witness

/-! ## Section 2: 8D Continuous `G_sym` & `broken_generator_conservation` -/

/-- The 8 continuous generators of `G_sym = ISO(3) × U(1)_p × U(1)_n`:
    `(P_x, P_y, P_z, J_x, J_y, J_z, N_p, N_n)`. -/
def continuousAmbientGenerators : List AmbientGenerator :=
  allAmbientGenerators.filter isContinuousGenerator

/-- Exact count of surviving continuous stabilizer generators `dim H_cont` in `H_MF ∩ G_sym`. -/
def continuousStabilizerDim (r : NuclearRegimeId) : ℕ :=
  (continuousAmbientGenerators.filter (survivingGenerators r)).length

/-- Exact count of continuous translational Goldstone modes `(P_x, P_y, P_z)` in `Q_rad`. -/
def brokenTranslationalCount (r : NuclearRegimeId) : ℕ :=
  ([AmbientGenerator.px, .py, .pz].filter (brokenGenerators r)).length

theorem continuous_stabilizer_dim_table :
    continuousStabilizerDim .doublyMagicSpherical = 5 ∧
    continuousStabilizerDim .semiMagicSuperfluid = 4 ∧
    continuousStabilizerDim .axialDeformed = 1 ∧
    continuousStabilizerDim .triaxialStatic = 0 ∧
    continuousStabilizerDim .zAxisCranked = 0 ∧
    continuousStabilizerDim .tiltedChiralCranked = 0 := by
  decide

/-- **`broken_generator_conservation` (6-Regime Theorem)**:
    for every `ge64-model` nuclear regime `r`, the continuous unbroken subgroup
    dimension `dim H_cont` and continuous Drazin radical dimension `dim Q_rad`
    sum identically to `dim G_sym = 8`. -/
theorem broken_generator_conservation (r : NuclearRegimeId) :
    continuousStabilizerDim r + brokenContinuousCount r = 8 := by
  cases r <;> decide

/-- Explicit mean-field order-parameter configuration `(Δ_p, Δ_n, Q_20, Q_22, Ω, transLocalized)`. -/
structure MeanFieldConfig where
  deltaP : ℝ
  deltaN : ℝ
  q20 : ℝ
  q22 : ℝ
  omegaX : ℝ
  omegaY : ℝ
  omegaZ : ℝ
  transLocalized : Bool := true

instance : Inhabited MeanFieldConfig :=
  ⟨⟨0, 0, 0, 0, 0, 0, 0, true⟩⟩

/-- Canonical `MeanFieldConfig` representing each of the six `ge64-model` regimes. -/
def canonicalConfigOfRegime : NuclearRegimeId → MeanFieldConfig
  | .doublyMagicSpherical => ⟨0, 0, 0, 0, 0, 0, 0, true⟩
  | .semiMagicSuperfluid => ⟨0, 1.2, 0, 0, 0, 0, 0, true⟩
  | .axialDeformed => ⟨1.0, 1.1, 1.5, 0, 0, 0, 0, true⟩
  | .triaxialStatic => ⟨1.0, 1.1, 1.5, 0.4, 0, 0, 0, true⟩
  | .zAxisCranked => ⟨0.9, 1.0, 1.5, 0.4, 0, 0, 0.25, true⟩
  | .tiltedChiralCranked => ⟨0.85, 0.95, 1.5, 0.4, 0.18, 0.12, 0.25, true⟩

/-- Unbroken continuous subgroup dimension `dim H_cont(cfg)` of `ISO(3) × U(1)_p × U(1)_n`. -/
def dimHCont (cfg : MeanFieldConfig) : ℕ :=
  open Classical in
  let hTrans := if cfg.transLocalized then 0 else 3
  let hRot :=
    if cfg.q20 = 0 ∧ cfg.q22 = 0 ∧ cfg.omegaX = 0 ∧ cfg.omegaY = 0 ∧ cfg.omegaZ = 0 then 3
    else if cfg.q22 = 0 ∧ cfg.omegaX = 0 ∧ cfg.omegaY = 0 then 1
    else 0
  let hPair := (if cfg.deltaP = 0 then 1 else 0) + (if cfg.deltaN = 0 then 1 else 0)
  hTrans + hRot + hPair

/-- Broken continuous Goldstone mode dimension `dim Q_rad(cfg)` entering `Q_rad`. -/
def dimQRadModes (cfg : MeanFieldConfig) : ℕ :=
  open Classical in
  let bTrans := if cfg.transLocalized then 3 else 0
  let bRot :=
    if cfg.q20 = 0 ∧ cfg.q22 = 0 ∧ cfg.omegaX = 0 ∧ cfg.omegaY = 0 ∧ cfg.omegaZ = 0 then 0
    else if cfg.q22 = 0 ∧ cfg.omegaX = 0 ∧ cfg.omegaY = 0 then 2
    else 3
  let bPair := (if cfg.deltaP = 0 then 0 else 1) + (if cfg.deltaN = 0 then 0 else 1)
  bTrans + bRot + bPair

/-- Predicate-based `broken_generator_conservation` for any `MeanFieldConfig`. -/
theorem meanFieldConfig_broken_generator_conservation (cfg : MeanFieldConfig) :
    dimHCont cfg + dimQRadModes cfg = 8 := by
  dsimp [dimHCont, dimQRadModes]
  cases cfg.transLocalized <;> split_ifs <;> omega

/-- Exact agreement between `MeanFieldConfig` dimensions and `NuclearRegimeId` dimensions
    across all 6 canonical regimes. -/
theorem canonical_config_matches_regime_dims (r : NuclearRegimeId) :
    dimHCont (canonicalConfigOfRegime r) = continuousStabilizerDim r ∧
    dimQRadModes (canonicalConfigOfRegime r) = brokenContinuousCount r := by
  cases r <;>
    simp [canonicalConfigOfRegime, dimHCont, dimQRadModes,
      continuousStabilizerDim, brokenContinuousCount, continuousAmbientGenerators,
      allAmbientGenerators, isContinuousGenerator, survivingGenerators,
      brokenContinuousGenerators, brokenGenerators] <;>
    norm_num

/-! ## Section 3: Coset Manifold Decomposition & Souriau `H_β` Compatibility -/

/-- Rotational factor geometry `SO(3) / H_rot` in the CCWZ Goldstone manifold. -/
inductive RotCosetKind
  | trivialPoint
  | sphereS2
  | fullSO3
  deriving DecidableEq, Repr

instance : Inhabited RotCosetKind := ⟨.trivialPoint⟩

/-- Explicit coset-factor decomposition of `G_sym / H_MF,cont` into
    translations (`ℝ³ ⊂ ISO(3)/SO(3)`), rotations (`SO(3)/H_rot`), and
    pairing gauges (`U(1)_p × U(1)_n`). -/
structure CosetFactorDecomposition where
  regime : NuclearRegimeId
  transDim : ℕ
  rotCosetKind : RotCosetKind
  rotCosetDim : ℕ
  protonGaugeBroken : Bool
  neutronGaugeBroken : Bool
  pairCosetDim : ℕ
  totalGoldstoneDim : ℕ
  contStabilizerDim : ℕ
  deriving DecidableEq, Repr

instance : Inhabited CosetFactorDecomposition :=
  ⟨{ regime := .doublyMagicSpherical
     transDim := 3
     rotCosetKind := .trivialPoint
     rotCosetDim := 0
     protonGaugeBroken := false
     neutronGaugeBroken := false
     pairCosetDim := 0
     totalGoldstoneDim := 3
     contStabilizerDim := 5 }⟩

/-- Canonical coset-factor decomposition for each nuclear regime. -/
def canonicalCosetDecomposition (r : NuclearRegimeId) : CosetFactorDecomposition :=
  let bRot := brokenRotationalCount r
  let rotKind :=
    match bRot with
    | 0 => RotCosetKind.trivialPoint
    | 2 => RotCosetKind.sphereS2
    | _ => RotCosetKind.fullSO3
  let pBrk := brokenGenerators r .numP
  let nBrk := brokenGenerators r .numN
  let bPair := brokenPairingCount r
  let bTrans := brokenTranslationalCount r
  { regime := r
    transDim := bTrans
    rotCosetKind := rotKind
    rotCosetDim := bRot
    protonGaugeBroken := pBrk
    neutronGaugeBroken := nBrk
    pairCosetDim := bPair
    totalGoldstoneDim := bTrans + bRot + bPair
    contStabilizerDim := continuousStabilizerDim r }

/-- **`coset_manifold_decomposition`**:
    certifies for all 6 regimes that `G_sym / H_MF,cont` decomposes cleanly into
    - `ℝ³ ⊂ ISO(3)/SO(3)` (3 CM modes),
    - `SO(3)/H_rot` (`{pt}` dim 0 for spherical, `S²` dim 2 for `axialDeformed`, `SO(3)` dim 3 for
      `triaxialStatic`, `zAxisCranked`, `tiltedChiralCranked`),
    - `S¹_p × S¹_n` (`U(1)_p × U(1)_n` broken factors, dim `0, 1, 2`),
    summing to `brokenContinuousCount r`, conserved with `continuousStabilizerDim r` (`= 8`),
    paired with the Souriau `H_β` stabilizer classification and positive triaxial inertias. -/
theorem coset_manifold_decomposition (r : NuclearRegimeId) :
    let d := canonicalCosetDecomposition r
    d.transDim = 3 ∧
    d.totalGoldstoneDim = brokenContinuousCount r ∧
    d.contStabilizerDim + d.totalGoldstoneDim = 8 ∧
    (match r with
      | .doublyMagicSpherical =>
          d.rotCosetKind = .trivialPoint ∧ d.rotCosetDim = 0 ∧
          d.protonGaugeBroken = false ∧ d.neutronGaugeBroken = false ∧ d.pairCosetDim = 0
      | .semiMagicSuperfluid =>
          d.rotCosetKind = .trivialPoint ∧ d.rotCosetDim = 0 ∧
          d.protonGaugeBroken = false ∧ d.neutronGaugeBroken = true ∧ d.pairCosetDim = 1
      | .axialDeformed =>
          d.rotCosetKind = .sphereS2 ∧ d.rotCosetDim = 2 ∧
          d.protonGaugeBroken = true ∧ d.neutronGaugeBroken = true ∧ d.pairCosetDim = 2 ∧
          (canonicalRegimeSpec .axialDeformed).rotationalInertias 0 =
            (canonicalRegimeSpec .axialDeformed).rotationalInertias 1 ∧
          0 < (canonicalRegimeSpec .axialDeformed).rotationalInertias 0 ∧
          (canonicalRegimeSpec .axialDeformed).rotationalInertias 2 = 0
      | .triaxialStatic =>
          d.rotCosetKind = .fullSO3 ∧ d.rotCosetDim = 3 ∧
          d.protonGaugeBroken = true ∧ d.neutronGaugeBroken = true ∧ d.pairCosetDim = 2 ∧
          0 < (canonicalRegimeSpec .triaxialStatic).rotationalInertias 0 ∧
          0 < (canonicalRegimeSpec .triaxialStatic).rotationalInertias 1 ∧
          0 < (canonicalRegimeSpec .triaxialStatic).rotationalInertias 2
      | .zAxisCranked =>
          d.rotCosetKind = .fullSO3 ∧ d.rotCosetDim = 3 ∧
          d.protonGaugeBroken = true ∧ d.neutronGaugeBroken = true ∧ d.pairCosetDim = 2 ∧
          (∀ g, jointStabilizer .zAxisCranked (canonicalThermalControls .zAxisCranked) g ↔
            g = .parityP ∨ g = .sigRz)
      | .tiltedChiralCranked =>
          d.rotCosetKind = .fullSO3 ∧ d.rotCosetDim = 3 ∧
          d.protonGaugeBroken = true ∧ d.neutronGaugeBroken = true ∧ d.pairCosetDim = 2 ∧
          (∀ g, jointStabilizer .tiltedChiralCranked
            (canonicalThermalControls .tiltedChiralCranked) g ↔ g = .parityP)) := by
  have hsix := six_nuclear_regimes_verified
  have hjnt := joint_stabilizer_table_all_regimes
  cases r
  · exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  · exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  · exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
      hsix.2.2.1.2.2.1, hsix.2.2.1.2.2.2.1, hsix.2.2.1.2.2.2.2.1⟩
  · exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
      hsix.2.2.2.1.2.2.2.1, hsix.2.2.2.1.2.2.2.2.1, hsix.2.2.2.1.2.2.2.2.2⟩
  · exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, hjnt.2.2.2.2.1⟩
  · exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, hjnt.2.2.2.2.2⟩

/-! ## Section 4: Center-of-Mass Mass `M_CM = A * M_N` & Drazin Radical `Q_rad` -/

/-- Exact Thouless–Valatin center-of-mass collective mass `M_CM = A * M_N`. -/
def cmCollectiveMass (A : ℕ) (c : RMFScalarConstants) : ℝ :=
  (A : ℝ) * c.mN

theorem cmCollectiveMass_eq (A : ℕ) (c : RMFScalarConstants) :
    cmCollectiveMass A c = (A : ℝ) * c.mN := rfl

theorem cmCollectiveMass_pos (A : ℕ) (hA : 0 < A) (c : RMFScalarConstants) :
    0 < cmCollectiveMass A c :=
  mul_pos (Nat.cast_pos.mpr hA) c.hMNPos

/-- **`cm_qrad_drazin_mode`**:
    realizes the center-of-mass Goldstone mode `(P_CM, Q_CM)` inside both
    - the canonical 2×2 Drazin radical block `N = tvGoldstoneBlock ((A * c.mN)⁻¹)`
      (`N² = 0`, `IsDrazinInverse N 0 2`, `P_core = 0`, `Q_rad = 1`, `ω(N q, q) = (A * c.mN)⁻¹`), and
    - the `SymplecticIndex2Drazin` 1-block carrier `mkBlockSymplecticDrazin`, recovering
      `S.M q = 0`, `S.M u = q`, `S.Qrad u = u`, `S.Nrad u = q`, and `S.ω q u = A * c.mN`. -/
theorem cm_qrad_drazin_mode (A : ℕ) (hA : 0 < A) (c : RMFScalarConstants) :
    let κ := (cmCollectiveMass A c)⁻¹
    let N := tvGoldstoneBlock κ
    let b1 : Fin 1 → ℝ := fun _ => κ
    let hb1 : ∀ j : Fin 1, b1 j ≠ 0 := fun _ =>
      inv_ne_zero (ne_of_gt (cmCollectiveMass_pos A hA c))
    let S := mkBlockSymplecticDrazin (fun _ => 0) b1 hb1
    N * N = 0 ∧
    IsDrazinInverse N 0 2 ∧
    IsDrazinInverse.projection N 0 = 0 ∧
    IsDrazinInverse.complementaryProjection N 0 = 1 ∧
    N *ᵥ tvGoldstoneP = 0 ∧
    N *ᵥ tvGoldstoneQ = κ • tvGoldstoneP ∧
    dotProduct (N *ᵥ tvGoldstoneQ) (tvSymplectic2 *ᵥ tvGoldstoneQ) = κ ∧
    (S.M (goldstoneBasisVec 0) = 0 ∧
      S.M (crankingPartnerVec b1 0) = goldstoneBasisVec 0 ∧
      S.Qrad (crankingPartnerVec b1 0) = crankingPartnerVec b1 0 ∧
      S.Nrad (crankingPartnerVec b1 0) = goldstoneBasisVec 0 ∧
      S.ω (goldstoneBasisVec 0) (crankingPartnerVec b1 0) = cmCollectiveMass A c) := by
  intro κ N b1 hb1 S
  have hgtv := block_symplectic_drazin_goldstone_partner (fun _ => 0) b1 hb1 0 rfl
  have hω_eq : S.ω (goldstoneBasisVec 0) (crankingPartnerVec b1 0) = cmCollectiveMass A c := by
    have hinv : (b1 0)⁻¹ = cmCollectiveMass A c := by
      dsimp [b1, κ]
      exact inv_inv (cmCollectiveMass A c)
    exact hgtv.2.2.2.2.2.2.2.2.trans hinv
  exact ⟨tvGoldstoneBlock_sq_zero κ,
    tvGoldstoneBlock_drazin_zero κ,
    tvGoldstoneBlock_core_zero κ,
    tvGoldstoneBlock_radical_projector_one κ,
    (tvGoldstoneBlock_actions κ).1,
    (tvGoldstoneBlock_actions κ).2,
    tvGoldstoneBlock_extract_inverse_inertia κ,
    ⟨hgtv.1, hgtv.2.1, hgtv.2.2.2.2.2.1, hgtv.2.2.2.2.2.2.2.1, hω_eq⟩⟩

/-! ## Section 5: 4×4 Nambu–Signature Operators `H_crank4` & `K_nambu4` -/

/-- Real 4×4 `(Nambu 2) ⊗ (Signature 2)` signature involution `R_z = diag(1, -1, 1, -1)`. -/
def R_zMat4 : Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.diagonal ![1, -1, 1, -1]

/-- Real 4×4 Nambu metric `K = diag(1, 1, -1, -1)`. -/
def K_metric4 : Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.diagonal ![1, 1, -1, -1]

/-- Signature projectors `P_+ = (1 + R_z)/2` and `P_- = (1 - R_z)/2` on `Fin 4`. -/
def P_plusMat4 : Matrix (Fin 4) (Fin 4) ℝ :=
  (1 / 2 : ℝ) • (1 + R_zMat4)

def P_minusMat4 : Matrix (Fin 4) (Fin 4) ℝ :=
  (1 / 2 : ℝ) • (1 - R_zMat4)

/-- Phenomenological RMF single-particle offset
    `ε(c) = M_N - (g_σ / m_σ)² + (g_ω / m_ω)² + (g_ρ / m_ρ)²`. -/
def rmfSingleParticleEps (c : RMFScalarConstants) : ℝ :=
  c.mN - (c.gSigma / c.mSigma) ^ 2 + (c.gOmega / c.mOmega) ^ 2 + (c.gRho / c.mRho) ^ 2

/-- Real 4×4 `(Nambu 2) ⊗ (Signature 2)` cranked HFB Hamiltonian `H_crank4(ε, Δ, V_x, V_y, V_z)`. -/
def H_crank4 (eps del Vx Vy Vz : ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  !![eps + Vz, Vx, del, Vy;
     Vx, eps - Vz, -Vy, del;
     del, -Vy, -(eps + Vz), Vx;
     Vy, del, Vx, -(eps - Vz)]

/-- Real 4×4 Nambu–Krein generator `K_nambu4 = K · H_crank4`. -/
def K_nambu4 (eps del Vx Vy Vz : ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  K_metric4 * H_crank4 eps del Vx Vy Vz

theorem R_zMat4_sq : R_zMat4 * R_zMat4 = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [R_zMat4, Matrix.mul_apply, Fin.sum_univ_four]

theorem K_metric4_sq : K_metric4 * K_metric4 = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [K_metric4, Matrix.mul_apply, Fin.sum_univ_four]

theorem K_metric4_comm_R_zMat4 : K_metric4 * R_zMat4 = R_zMat4 * K_metric4 := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [K_metric4, R_zMat4, Matrix.mul_apply, Fin.sum_univ_four]

theorem H_crank4_symm (eps del Vx Vy Vz : ℝ) :
    (H_crank4 eps del Vx Vy Vz)ᵀ = H_crank4 eps del Vx Vy Vz := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [H_crank4]

theorem P_plus_minus_Mat4_explicit :
    P_plusMat4 = Matrix.diagonal ![1, 0, 1, 0] ∧
    P_minusMat4 = Matrix.diagonal ![0, 1, 0, 1] := by
  constructor <;> ext i j <;> fin_cases i <;> fin_cases j <;>
    simp [P_plusMat4, P_minusMat4, R_zMat4] <;> norm_num

/-- Bidirectional signature-decoupling theorem for `H_crank4`:
    `[H_crank4, R_z] = 0 ↔ V_x = 0 ∧ V_y = 0`, and equivalently both cross-signature
    Peirce corners `P_+ H_crank4 P_-` and `P_- H_crank4 P_+` vanish. -/
theorem H_crank4_comm_Rz_iff (eps del Vx Vy Vz : ℝ) :
    (H_crank4 eps del Vx Vy Vz * R_zMat4 = R_zMat4 * H_crank4 eps del Vx Vy Vz) ↔
      (Vx = 0 ∧ Vy = 0) := by
  constructor
  · intro hcomm
    have h01 := congrArg (fun M : Matrix (Fin 4) (Fin 4) ℝ => M 0 1) hcomm
    have h03 := congrArg (fun M : Matrix (Fin 4) (Fin 4) ℝ => M 0 3) hcomm
    simp [H_crank4, R_zMat4, Matrix.mul_apply, Fin.sum_univ_four] at h01 h03
    exact ⟨eq_zero_of_neg_eq h01, eq_zero_of_neg_eq h03⟩
  · rintro ⟨hx, hy⟩
    subst hx; subst hy
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [H_crank4, R_zMat4, Matrix.mul_apply, Fin.sum_univ_four]

theorem H_crank4_peirce_offdiag_zero_iff (eps del Vx Vy Vz : ℝ) :
    (P_plusMat4 * H_crank4 eps del Vx Vy Vz * P_minusMat4 = 0 ∧
      P_minusMat4 * H_crank4 eps del Vx Vy Vz * P_plusMat4 = 0) ↔
      (Vx = 0 ∧ Vy = 0) := by
  obtain ⟨hP, hM⟩ := P_plus_minus_Mat4_explicit
  rw [hP, hM]
  constructor
  · rintro ⟨hpm, _⟩
    have h01 := congrArg (fun M : Matrix (Fin 4) (Fin 4) ℝ => M 0 1) hpm
    have h03 := congrArg (fun M : Matrix (Fin 4) (Fin 4) ℝ => M 0 3) hpm
    simp [H_crank4, Matrix.mul_apply, Fin.sum_univ_four] at h01 h03
    exact ⟨h01, h03⟩
  · rintro ⟨hx, hy⟩
    subst hx; subst hy
    constructor <;> ext i j <;> fin_cases i <;> fin_cases j <;>
      simp [H_crank4, Matrix.mul_apply, Fin.sum_univ_four]

/-- Bidirectional signature-decoupling theorem for the Nambu–Krein generator `K_nambu4`:
    `[K_nambu4, R_z] = 0 ↔ V_x = 0 ∧ V_y = 0`. -/
theorem K_nambu4_comm_Rz_iff (eps del Vx Vy Vz : ℝ) :
    (K_nambu4 eps del Vx Vy Vz * R_zMat4 = R_zMat4 * K_nambu4 eps del Vx Vy Vz) ↔
      (Vx = 0 ∧ Vy = 0) := by
  constructor
  · intro hcomm
    have h01 := congrArg (fun M : Matrix (Fin 4) (Fin 4) ℝ => M 0 1) hcomm
    have h03 := congrArg (fun M : Matrix (Fin 4) (Fin 4) ℝ => M 0 3) hcomm
    simp [K_nambu4, K_metric4, H_crank4, R_zMat4, Matrix.mul_apply, Fin.sum_univ_four] at h01 h03
    exact ⟨eq_zero_of_neg_eq h01, eq_zero_of_neg_eq h03⟩
  · rintro ⟨hx, hy⟩
    subst hx; subst hy
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [K_nambu4, K_metric4, H_crank4, R_zMat4, Matrix.mul_apply, Fin.sum_univ_four]

/-- Explicit `zAxisCranked` vs `tiltedChiralCranked` witness on `K_nambu4` with `RMFScalarConstants`. -/
theorem K_nambu4_z_cranked_vs_tilted_witness (c : RMFScalarConstants) (del Vz : ℝ)
    (Vx Vy : ℝ) (hTilt : Vx ≠ 0 ∨ Vy ≠ 0) :
    let eps := rmfSingleParticleEps c
    K_nambu4 eps del 0 0 Vz * R_zMat4 = R_zMat4 * K_nambu4 eps del 0 0 Vz ∧
    K_nambu4 eps del Vx Vy Vz * R_zMat4 ≠ R_zMat4 * K_nambu4 eps del Vx Vy Vz := by
  intro eps
  refine ⟨(K_nambu4_comm_Rz_iff eps del 0 0 Vz).2 ⟨rfl, rfl⟩, fun h => ?_⟩
  have hxy := (K_nambu4_comm_Rz_iff eps del Vx Vy Vz).1 h
  exact hTilt.elim (fun hx => hx hxy.1) (fun hy => hy hxy.2)

end InfoGeometry.Nuclear.TwoLevelLevel1NuclearCCWZ
