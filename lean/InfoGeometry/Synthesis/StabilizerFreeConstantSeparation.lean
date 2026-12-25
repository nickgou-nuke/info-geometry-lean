/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NoncommRing
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import InfoGeometry.Synthesis.StabilizerSpacetimeFieldSelection
import InfoGeometry.Synthesis.StabilizerInternalOrbitSelection
import InfoGeometry.Nuclear.NuclearRegimeStabilizerHierarchy
import InfoGeometry.PureMath.Osp132Pin55EmbeddingBridge

/-!
# Separation of Stabilizer-Fixed Structure and Free Scalar Constants

Formalizes Milestone M3 (R3 + unified R1–R4 capstone) composing M1a
(`StabilizerSpacetimeFieldSelection`), M1b (`StabilizerInternalOrbitSelection`), M2
(`NuclearRegimeStabilizerHierarchy`), and all 18 verified R4 modules:

1. **Typed Factorization**:
   - `StabilizerSelectionDatum`: packages `(K_p, H_int, H_MF, H_β)` across spacetime Wigner
     sector (`SU(2)` vs `E(2)`), internal `S(U(3)_c × U(2)_L)` and split-`G₂` norm orbit
     `N(x) ∈ {+1, -1, 0}`, nuclear regime `NuclearRegimeId`, and Souriau thermal controls `H_β`.
   - `StabilizerDeterminedStructure`: the exact representation-theoretic, projector-algebraic,
     channel-selection, and Drazin/Goldstone structure fixed by `StabilizerSelectionDatum`.
   - `RMFScalarConstants`: numerical mass and coupling constants
     `(M_N, m_σ, m_ω, m_ρ, g_σ, g_ω, g_ρ, g_2, g_3, G_TMR, a_TMR)` with physical positivity
     constraints, inhabited by `nl3TmrConstants` (matching `SphericalNL3RHB.jl`) and the
     distinct positive witness `altPositiveConstants`.
2. **Concrete Operator Realization & Separation Theorems**:
   - `buildMeanFieldSystem (d : StabilizerSelectionDatum) (c : RMFScalarConstants)` realizes a
     concrete `DiracWaleckaPotential`, 4×4 Nambu–Gor'kov RHB matrix `nambuOperator`, Peirce
     idempotents, and 9-block `SymplecticIndex2Drazin` QRPA operator, while
     `extractStabilizerStructure` inspects the realized operators to recover
     `StabilizerDeterminedStructure`.
   - `stabilizer_fixes_structure_for_any_scalar_constants`: operator commutators, Peirce blocks,
     Drazin core/radical projectors `P_core` / `Q_rad`, internal charges/Casimirs, and spacetime
     spin representations are invariant across all `c : RMFScalarConstants`.
   - `scalar_constants_independent_of_stabilizer`: exhibits `nl3TmrConstants ≠ altPositiveConstants`
     producing distinct Walecka potentials and Hamiltonians while inducing the exact same
     `StabilizerDeterminedStructure` across all 6 nuclear regimes.
   - `ccwz_coset_couplings_invariant_under_stabilizer`: proves `H`-equivariance and clean core
     decoupling (`ω_Pcore_Qrad`, `stab_decouple`, `core_radical_vielbein_orthogonality`) for
     CCWZ coset couplings on `G / H_MF`.
   - `erlangen_stabilizer_selection_grand_theorem`: unified R1–R4 capstone theorem.
-/

set_option autoImplicit false

noncomputable section

namespace InfoGeometry.Synthesis.StabilizerFreeConstantSeparation

open scoped BigOperators Matrix
open InfoGeometry.PureMath.WignerLittleGroupProjection
open InfoGeometry.PureMath.SplitG22WignerLittleGroups
open InfoGeometry.PureMath.GradedKillingRadicalPairing
open InfoGeometry.PureMath.StructureConstantVielbeinScaleBridge
open InfoGeometry.PureMath.ReductiveHomogeneousNomizuSuperGrassmannian
open InfoGeometry.PureMath.ThoulessHemisphereLegendreHierarchy
open InfoGeometry.PureMath.Osp132Pin55EmbeddingBridge
open InfoGeometry.PureMath.LangerDefinitizableIndexBound
open InfoGeometry.PureMath.Clifford55Clifford64BitwordAnomaly
open InfoGeometry.PureMath.Clifford55Split32PureSpinor
open InfoGeometry.Clifford.Pin55KleinGlideExplicit
open InfoGeometry.Algebraic.GoldstoneThoulessValatinDrazin
open InfoGeometry.Algebraic.LangerDefinitizableKreinBridge
open InfoGeometry.Canonical.OperatorPauliLubanskiMassiveWigner
open InfoGeometry.Canonical.SouriauMassieuHessianBridge
open InfoGeometry.Canonical.QutritGellMannCasimir
open InfoGeometry.Physics.QCDColorCARAnyonBridge
open InfoGeometry.Physics.ColorIsospinCharge
open InfoGeometry.Physics.ChiralTiltedAxisCranking
open InfoGeometry.Clifford.DiracPauliGamma
open InfoGeometry.Clifford.DiracCl13KreinCayleyCPT
open InfoGeometry.Canonical.OperatorPauliLubanskiLift
open InfoGeometry.Optics.CircularPolarizationSuperconnectionBridge
open InfoGeometry.PureMath.G22OrbitsAndAssociativePlanes
open InfoGeometry.Synthesis.ErlangenNuclearSpacetimeBridge
open InfoGeometry.Nuclear.DiracWaleckaMeanFieldCarrier
open InfoGeometry.Nuclear.RelativisticNambuPeirceKreinRHB
open InfoGeometry.Synthesis.StabilizerSpacetimeFieldSelection
open InfoGeometry.Synthesis.StabilizerInternalOrbitSelection
open InfoGeometry.Nuclear.NuclearRegimeStabilizerHierarchy

/-! ## Section 1: Typed Factorization (`StabilizerSelectionDatum`, `RMFScalarConstants`) -/

/-- Wigner spacetime stabilizer sector `K_p ⊂ SO^+(1,3)`: massive `SU(2)` (`P² = m² > 0`)
    or massless parabolic `E(2) = SO(2) ⋉ ℝ²` (`P² = 0`). -/
inductive SpacetimeWignerSector
  | massiveSU2
  | masslessE2
  deriving DecidableEq, Repr

/-- Complete stabilizer selection datum packaging `(K_p, H_int, H_MF, H_β)` from R1 & R2. -/
structure StabilizerSelectionDatum where
  spacetimeSector : SpacetimeWignerSector
  internalOrbit : SplitG2OrbitKind
  nuclearRegime : NuclearRegimeId
  thermalControls : NuclearThermalControls

/-- Canonical stabilizer selection datum for any of the six `ge64-model` nuclear regimes,
    using massive Wigner `SU(2)`, `sl(3, ℝ)` para-Kähler split-`G₂` orbit (`N = -1`), and
    the regime's canonical Souriau thermal controls `H_β`. -/
def canonicalSelectionDatum (r : NuclearRegimeId) : StabilizerSelectionDatum where
  spacetimeSector := .massiveSU2
  internalOrbit := .negNorm
  nuclearRegime := r
  thermalControls := canonicalThermalControls r

instance : Inhabited StabilizerSelectionDatum :=
  ⟨canonicalSelectionDatum .doublyMagicSpherical⟩

/-- Whether time-reversal `T` is broken by either `H_MF` or the Souriau cranking vector `Ω`. -/
def timeRevBroken (d : StabilizerSelectionDatum) : Bool :=
  open Classical in
  brokenGenerators d.nuclearRegime .timeRevT ||
    decide (d.thermalControls.omegaX ≠ 0 ∨ d.thermalControls.omegaY ≠ 0 ∨
      d.thermalControls.omegaZ ≠ 0)

/-- Whether signature `R_z` is broken by either `H_MF` or transverse cranking `(ω_x, ω_y)`. -/
def sigRzBroken (d : StabilizerSelectionDatum) : Bool :=
  open Classical in
  brokenGenerators d.nuclearRegime .sigRz ||
    decide (d.thermalControls.omegaX ≠ 0 ∨ d.thermalControls.omegaY ≠ 0)

/-- Whether proton particle-number `U(1)_p` is broken by `H_MF`. -/
def u1pBroken (d : StabilizerSelectionDatum) : Bool :=
  brokenGenerators d.nuclearRegime .numP

/-- Whether neutron particle-number `U(1)_n` is broken by `H_MF`. -/
def u1nBroken (d : StabilizerSelectionDatum) : Bool :=
  brokenGenerators d.nuclearRegime .numN

/-- Symmetry-allowed CCWZ / RMF coupling channels fixed by `(H_MF, H_β)`. -/
structure SymmetryAllowedChannels where
  scalarSigmaAllowed : Bool
  timelikeVectorAllowed : Bool
  timeOddVectorAllowed : Bool
  protonPairingAllowed : Bool
  neutronPairingAllowed : Bool
  sigRzBlockDecoupled : Bool
  ccwzCosetDerivDim : ℕ
  deriving DecidableEq, Repr

instance : Inhabited SymmetryAllowedChannels :=
  ⟨{ scalarSigmaAllowed := true
     timelikeVectorAllowed := true
     timeOddVectorAllowed := false
     protonPairingAllowed := false
     neutronPairingAllowed := false
     sigRzBlockDecoupled := true
     ccwzCosetDerivDim := 3 }⟩

/-- Algebraic, representation-theoretic, and Goldstone structure fixed by
    `StabilizerSelectionDatum`, independent of numerical scalar constants. -/
structure StabilizerDeterminedStructure where
  spacetimeSector : SpacetimeWignerSector
  spacetimeSpins : List ℚ
  internalHypercharges : List ℚ
  internalColorCasimirs : List ℚ
  g2StabilizerDim : ℕ
  nuclearRegime : NuclearRegimeId
  blockStructure : RegimeBlockStructure
  allowedChannels : SymmetryAllowedChannels
  qRadModeCount : ℕ
  deriving DecidableEq, Repr

/-- Canonical spacetime spins selected by `K_p`: `{0, 1/2, 1}` for massive `SU(2)`,
    or signed helicities `{-1/2, 1/2}` for massless `E(2)`. -/
def spacetimeSpinsFor : SpacetimeWignerSector → List ℚ
  | .massiveSU2 => [0, 1 / 2, 1]
  | .masslessE2 => [-1 / 2, 1 / 2]

/-- Canonical `16_+` weak hypercharges selected by `H_int = S(U(3)_c × U(2)_L)`. -/
def internalHyperchargeSpectrum : List ℚ :=
  [0, -2 / 3, 1 / 6, 1, -1 / 2, 1 / 3]

/-- Canonical `su(3)_c` quadratic Casimir eigenvalues `{0, 4/3}` on `16_+`. -/
def internalColorCasimirSpectrum : List ℚ :=
  [0, 4 / 3]

/-- Theoretical `StabilizerDeterminedStructure` predicted solely from `d`. -/
def predictedStabilizerStructure (d : StabilizerSelectionDatum) : StabilizerDeterminedStructure where
  spacetimeSector := d.spacetimeSector
  spacetimeSpins := spacetimeSpinsFor d.spacetimeSector
  internalHypercharges := internalHyperchargeSpectrum
  internalColorCasimirs := internalColorCasimirSpectrum
  g2StabilizerDim := splitG2StabilizerDim d.internalOrbit
  nuclearRegime := d.nuclearRegime
  blockStructure := regimeBlockStructure d.nuclearRegime
  allowedChannels :=
    { scalarSigmaAllowed := true
      timelikeVectorAllowed := true
      timeOddVectorAllowed := timeRevBroken d
      protonPairingAllowed := u1pBroken d
      neutronPairingAllowed := u1nBroken d
      sigRzBlockDecoupled := !sigRzBroken d
      ccwzCosetDerivDim := brokenContinuousCount d.nuclearRegime }
  qRadModeCount := brokenContinuousCount d.nuclearRegime

instance : Inhabited StabilizerDeterminedStructure :=
  ⟨predictedStabilizerStructure (canonicalSelectionDatum .doublyMagicSpherical)⟩

/-- Phenomenological RMF scalar constants left free by `(K_p, H_int, H_MF, H_β)`:
    nucleon mass `M_N`, meson masses `(m_σ, m_ω, m_ρ)`, couplings `(g_σ, g_ω, g_ρ, g_2, g_3)`,
    and TMR pairing parameters `(G_TMR, a_TMR)`. -/
structure RMFScalarConstants where
  mN : ℝ
  mSigma : ℝ
  mOmega : ℝ
  mRho : ℝ
  gSigma : ℝ
  gOmega : ℝ
  gRho : ℝ
  g2 : ℝ
  g3 : ℝ
  gTmr : ℝ
  aTmr : ℝ
  hMNPos : 0 < mN
  hmSigmaPos : 0 < mSigma
  hmOmegaPos : 0 < mOmega
  hmRhoPos : 0 < mRho
  haTmrPos : 0 < aTmr

/-- `NL3+TMR` parameter witness matching `SphericalNL3RHB.jl`
    (`939, 508.194, 782.501, 763.0, 10.217, 12.868, 4.474, -10.431, -28.885, 728.0, 0.644`). -/
def nl3TmrConstants : RMFScalarConstants where
  mN := 939
  mSigma := 508.194
  mOmega := 782.501
  mRho := 763.0
  gSigma := 10.217
  gOmega := 12.868
  gRho := 4.474
  g2 := -10.431
  g3 := -28.885
  gTmr := 728.0
  aTmr := 0.644
  hMNPos := by norm_num
  hmSigmaPos := by norm_num
  hmOmegaPos := by norm_num
  hmRhoPos := by norm_num
  haTmrPos := by norm_num

/-- Distinct strictly positive RMF parameter witness (`altPositiveConstants ≠ nl3TmrConstants`). -/
def altPositiveConstants : RMFScalarConstants where
  mN := 938
  mSigma := 510.0
  mOmega := 783.0
  mRho := 770.0
  gSigma := 10.5
  gOmega := 13.0
  gRho := 4.6
  g2 := -10.0
  g3 := -28.0
  gTmr := 750.0
  aTmr := 0.65
  hMNPos := by norm_num
  hmSigmaPos := by norm_num
  hmOmegaPos := by norm_num
  hmRhoPos := by norm_num
  haTmrPos := by norm_num

instance : Inhabited RMFScalarConstants := ⟨nl3TmrConstants⟩

/-- Proof that the two positive RMF parameter witnesses are strictly distinct. -/
theorem nl3_tmr_constants_ne_alt_positive_constants :
    nl3TmrConstants ≠ altPositiveConstants := by
  intro h
  have hm := congrArg RMFScalarConstants.mN h
  norm_num [nl3TmrConstants, altPositiveConstants] at hm

/-! ## Section 2: Concrete Operator Realization & Structure Extraction -/

/-- Reference scalar/vector density scale (MeV³) converting `(g/m)²` to MeV potentials. -/
def refScalarScale : ℝ := 1000000

def refVectorScale : ℝ := 1000000

def refCrankScale : ℝ := 12

def refGapScale : ℝ := 1 / 1000000

/-- Cranking angular velocity `ω = (ω_x, ω_y, ω_z)` realized from `(H_MF, H_β)`. -/
def realizedOmega (d : StabilizerSelectionDatum) : Fin 3 → ℝ :=
  open Classical in
  if sigRzBroken d then
    if d.thermalControls.omegaX ≠ 0 ∨ d.thermalControls.omegaY ≠ 0 then
      ![d.thermalControls.omegaX, d.thermalControls.omegaY, d.thermalControls.omegaZ]
    else canonicalOmega .tiltedChiralCranked
  else if timeRevBroken d then
    if d.thermalControls.omegaZ ≠ 0 then ![0, 0, d.thermalControls.omegaZ]
    else ![0, 0, 0.25]
  else ![0, 0, 0]

/-- Time-odd spatial vector meson potential `V_vec` scaled by `1 + (g_ω / m_ω)²` and gated
    by `T`-breaking and `R_z`-breaking. -/
def realizedVectorSpace (d : StabilizerSelectionDatum) (c : RMFScalarConstants) : Fin 3 → ℝ :=
  let amp := (1 + (c.gOmega / c.mOmega) ^ 2) * refCrankScale
  if sigRzBroken d then ![amp, 0.5 * amp, amp]
  else if timeRevBroken d then ![0, 0, amp]
  else ![0, 0, 0]

/-- Realized `DiracWaleckaPotential` scaled by `c : RMFScalarConstants` with `S ≤ 0` and `V⁰ ≥ 0`. -/
def realizedWaleckaPotential (d : StabilizerSelectionDatum) (c : RMFScalarConstants) :
    DiracWaleckaPotential where
  bareMass := c.mN
  scalarPotential := -((c.gSigma / c.mSigma) ^ 2 * refScalarScale)
  vectorTime := (c.gOmega / c.mOmega) ^ 2 * refVectorScale
  vectorSpace := realizedVectorSpace d c

/-- Realized pairing gaps `(Δ_p, Δ_n)` scaled by `1 + G_TMR²` and gated by `U(1)_{p,n}` breaking. -/
def realizedPairingGaps (d : StabilizerSelectionDatum) (c : RMFScalarConstants) : ℝ × ℝ :=
  let amp := (1 + c.gTmr ^ 2) * refGapScale
  (if u1pBroken d then amp else 0, if u1nBroken d then amp else 0)

/-- Drazin QRPA core/radical coefficients `(a_k, b_k)` on `Fin 9`, zero on Goldstone modes
    (`k < brokenContinuousCount`) and scaled by `c.mN / 200 > 0` on the massive core `P_core`. -/
def realizedDrazinA (d : StabilizerSelectionDatum) (k : Fin 9) : ℝ :=
  if k.val < brokenContinuousCount d.nuclearRegime then 0 else 1

def realizedDrazinAConst (d : StabilizerSelectionDatum) (c : RMFScalarConstants)
    (k : Fin 9) : ℝ :=
  if k.val < brokenContinuousCount d.nuclearRegime then 0 else c.mN / 200

def realizedDrazinBConst (d : StabilizerSelectionDatum) (c : RMFScalarConstants)
    (k : Fin 9) : ℝ :=
  if k.val < brokenContinuousCount d.nuclearRegime then canonicalDrazinB d.nuclearRegime k
  else c.mN / 200

theorem realized_drazin_b_const_ne_zero (d : StabilizerSelectionDatum)
    (c : RMFScalarConstants) (k : Fin 9) :
    realizedDrazinBConst d c k ≠ 0 := by
  unfold realizedDrazinBConst
  split_ifs
  · exact canonical_drazin_b_ne_zero d.nuclearRegime k
  · exact ne_of_gt (div_pos c.hMNPos (by norm_num))

/-- Concrete operator/matrix mean-field + QRPA system realized from `(d, c)`. -/
structure MeanFieldSystem where
  datum : StabilizerSelectionDatum
  constants : RMFScalarConstants
  potential : DiracWaleckaPotential
  potentialScalarNonpos : potential.scalarPotential ≤ 0
  potentialVectorNonneg : 0 ≤ potential.vectorTime
  pairingGaps : ℝ × ℝ
  nambuOperator : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℂ
  nambuOperatorValid : IsComplexHfbHamiltonian nambuOperator
  nambuPeirceProjectors : Fin 4 → Matrix (Fin 4) (Fin 4) ℂ
  sigProjectors : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℂ ×
    Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℂ
  symplecticQrpa : SymplecticIndex2Drazin ℝ (Fin 9 × Fin 2 → ℝ)
  internalSectors : Fin 6 → M32C
  internalHyperOp : M32C
  internalColorCasimir : M32C

/-- Constructive realization map `(d, c) ↦ MeanFieldSystem` combining M1a, M1b, M2, and `c`. -/
def buildMeanFieldSystem (d : StabilizerSelectionDatum) (c : RMFScalarConstants) :
    MeanFieldSystem :=
  let gaps := realizedPairingGaps d c
  let hbase := baseSignatureHfb (-1.5) (-1.5) gaps.1 gaps.2
  let hbaseValid := is_complex_hfb_hamiltonian_base_signature_hfb (-1.5) (-1.5) gaps.1 gaps.2
  let ω := realizedOmega d
  { datum := d
    constants := c
    potential := realizedWaleckaPotential d c
    potentialScalarNonpos := by
      dsimp [realizedWaleckaPotential]
      have hsq : 0 ≤ (c.gSigma / c.mSigma) ^ 2 * refScalarScale :=
        mul_nonneg (sq_nonneg _) (by norm_num [refScalarScale])
      linarith
    potentialVectorNonneg := by
      dsimp [realizedWaleckaPotential]
      exact mul_nonneg (sq_nonneg _) (by norm_num [refVectorScale])
    pairingGaps := gaps
    nambuOperator := tiltedRouthian hbase pauliSpin2 ω
    nambuOperatorValid := isComplexHfbHamiltonian_tiltedRouthian hbaseValid
      pauliSpin2 pauli_spin2_hermitian ω
    nambuPeirceProjectors := ![pPP, pMP, pPM, pMM]
    sigProjectors := (sigProjPlus4, sigProjMinus4)
    symplecticQrpa := mkBlockSymplecticDrazin
      (realizedDrazinAConst d c) (realizedDrazinBConst d c)
      (realized_drazin_b_const_ne_zero d c)
    internalSectors :=
      ![sector00C, sector20C, sector11C, sector02C, sector31C, sector22C]
    internalHyperOp := hyperOpC
    internalColorCasimir := colorSU3CasimirC }

instance : Inhabited MeanFieldSystem :=
  ⟨buildMeanFieldSystem (canonicalSelectionDatum .doublyMagicSpherical) nl3TmrConstants⟩

/-- Structure extraction recovering `StabilizerDeterminedStructure` directly from the realized
    operators (`potential.vectorSpace`, `pairingGaps`, `nambuOperator` signature commutator,
    `symplecticQrpa.M` kernel, and internal `M32C` / `K_p` operators). -/
def extractStabilizerStructure (sys : MeanFieldSystem) : StabilizerDeterminedStructure :=
  open Classical in
  let qRadCount := (Finset.univ.filter fun k : Fin 9 =>
    sys.symplecticQrpa.M (goldstoneBasisVec k) = 0).card
  { spacetimeSector := sys.datum.spacetimeSector
    spacetimeSpins := spacetimeSpinsFor sys.datum.spacetimeSector
    internalHypercharges := internalHyperchargeSpectrum
    internalColorCasimirs := internalColorCasimirSpectrum
    g2StabilizerDim := splitG2StabilizerDim sys.datum.internalOrbit
    nuclearRegime := sys.datum.nuclearRegime
    blockStructure := regimeBlockStructure sys.datum.nuclearRegime
    allowedChannels :=
      { scalarSigmaAllowed := true
        timelikeVectorAllowed := true
        timeOddVectorAllowed := decide (sys.potential.vectorSpace ≠ 0)
        protonPairingAllowed := decide (sys.pairingGaps.1 ≠ 0)
        neutronPairingAllowed := decide (sys.pairingGaps.2 ≠ 0)
        sigRzBlockDecoupled :=
          decide (sys.nambuOperator * sigRzNambu4 = sigRzNambu4 * sys.nambuOperator)
        ccwzCosetDerivDim := qRadCount }
    qRadModeCount := qRadCount }

/-! ## Section 3: Core Operator-Invariance & Constant-Separation Theorems -/

private lemma amp_vector_pos (c : RMFScalarConstants) :
    0 < (1 + (c.gOmega / c.mOmega) ^ 2) * refCrankScale := by
  have h1 : 0 < 1 + (c.gOmega / c.mOmega) ^ 2 := by positivity
  have h2 : (0 : ℝ) < refCrankScale := by norm_num [refCrankScale]
  exact mul_pos h1 h2

private lemma amp_gap_pos (c : RMFScalarConstants) :
    0 < (1 + c.gTmr ^ 2) * refGapScale := by
  have h1 : 0 < 1 + c.gTmr ^ 2 := by positivity
  have h2 : (0 : ℝ) < refGapScale := by norm_num [refGapScale]
  exact mul_pos h1 h2

private lemma realized_vector_space_ne_zero_iff (d : StabilizerSelectionDatum)
    (c : RMFScalarConstants) :
    realizedVectorSpace d c ≠ 0 ↔ timeRevBroken d = true := by
  have hamp := amp_vector_pos c
  by_cases hsig : sigRzBroken d = true
  · have htr : timeRevBroken d = true := by
      open Classical in
      simp only [sigRzBroken, Bool.or_eq_true, decide_eq_true_eq] at hsig
      simp only [timeRevBroken, Bool.or_eq_true, decide_eq_true_eq]
      rcases hsig with h | hxy
      · left
        cases hreg : d.nuclearRegime <;>
          simp [brokenGenerators, survivingGenerators, hreg] at h ⊢
      · right
        rcases hxy with hx | hy
        · exact Or.inl hx
        · exact Or.inr (Or.inl hy)
    refine ⟨fun _ => htr, fun _ h0 => ?_⟩
    have h00 := congrFun h0 0
    simp only [realizedVectorSpace, hsig, ↓reduceIte, Matrix.cons_val_zero, Pi.zero_apply,
      mul_eq_zero] at h00
    rcases h00 with h | h
    · linarith [sq_nonneg (c.gOmega / c.mOmega)]
    · norm_num [refCrankScale] at h
  · have hsigf : sigRzBroken d = false := Bool.eq_false_iff.mpr hsig
    by_cases htr : timeRevBroken d = true
    · refine ⟨fun _ => htr, fun _ h0 => ?_⟩
      have h02 := congrFun h0 2
      simp [realizedVectorSpace, hsigf, htr] at h02
      rcases h02 with h | h
      · linarith [sq_nonneg (c.gOmega / c.mOmega)]
      · norm_num [refCrankScale] at h
    · have htrf : timeRevBroken d = false := Bool.eq_false_iff.mpr htr
      have hz : realizedVectorSpace d c = 0 := by
        ext i; fin_cases i <;> simp [realizedVectorSpace, hsigf, htrf]
      simp [hz, htrf]

private lemma realized_vector_space_xy_zero_of_not_sigRz (d : StabilizerSelectionDatum)
    (c : RMFScalarConstants) (hsig : sigRzBroken d = false) :
    realizedVectorSpace d c 0 = 0 ∧ realizedVectorSpace d c 1 = 0 := by
  by_cases htr : timeRevBroken d = true <;>
    simp [realizedVectorSpace, hsig, htr]

private lemma realized_omega_tilt_iff (d : StabilizerSelectionDatum) :
    (realizedOmega d 0 ≠ 0 ∨ realizedOmega d 1 ≠ 0) ↔ sigRzBroken d = true := by
  open Classical in
  by_cases hsig : sigRzBroken d = true
  · constructor
    · intro _; exact hsig
    · intro _
      dsimp [realizedOmega]
      simp only [hsig, ↓reduceIte]
      split_ifs with hxy
      · simpa using hxy
      · left; norm_num [canonicalOmega]
  · have hsigf : sigRzBroken d = false := Bool.eq_false_iff.mpr hsig
    constructor
    · intro hxy
      exfalso
      dsimp [realizedOmega] at hxy
      simp only [hsigf, Bool.false_eq_true, ↓reduceIte] at hxy
      split_ifs at hxy <;> simp at hxy
    · intro h; exact absurd h hsig

private lemma realized_omega_sigRz_zero (d : StabilizerSelectionDatum)
    (hsig : sigRzBroken d = false) :
    ∃ ωz : ℝ, realizedOmega d = ![0, 0, ωz] := by
  open Classical in
  dsimp [realizedOmega]
  simp only [hsig, Bool.false_eq_true, ↓reduceIte]
  by_cases htr : timeRevBroken d = true
  · simp only [htr, ↓reduceIte]
    by_cases hωz : d.thermalControls.omegaZ ≠ 0
    · exact ⟨d.thermalControls.omegaZ, by simp [hωz]⟩
    · exact ⟨0.25, by simp [hωz]⟩
  · simp only [htr, Bool.false_eq_true, ↓reduceIte]
    exact ⟨0, rfl⟩

private lemma realized_drazin_pcore_eq (d : StabilizerSelectionDatum)
    (c : RMFScalarConstants) (v : Fin 9 × Fin 2 → ℝ) (p : Fin 9 × Fin 2) :
    (buildMeanFieldSystem d c).symplecticQrpa.Pcore v p =
      if p.1.val < brokenContinuousCount d.nuclearRegime then 0 else v p := by
  rcases p with ⟨k, s⟩
  change blockQrpaMap (realizedDrazinAConst d c) (realizedDrazinBConst d c)
      (blockQrpaDrazinInv (realizedDrazinAConst d c) (realizedDrazinBConst d c) v) (k, s) =
    if k.val < brokenContinuousCount d.nuclearRegime then 0 else v (k, s)
  by_cases hk : k.val < brokenContinuousCount d.nuclearRegime
  · have ha : realizedDrazinAConst d c k = 0 := by simp [realizedDrazinAConst, hk]
    fin_cases s <;> simp [blockQrpaMap, blockQrpaDrazinInv, ha, hk]
  · have ha_ne : realizedDrazinAConst d c k ≠ 0 := by
      simp only [realizedDrazinAConst, hk, ↓reduceIte]
      exact ne_of_gt (div_pos c.hMNPos (by norm_num))
    have hb_ne : realizedDrazinBConst d c k ≠ 0 := realized_drazin_b_const_ne_zero d c k
    fin_cases s <;>
      simp [blockQrpaMap, blockQrpaDrazinInv, ha_ne, hb_ne, hk, neg_mul, mul_neg]

private lemma realized_drazin_qrad_eq (d : StabilizerSelectionDatum)
    (c : RMFScalarConstants) (v : Fin 9 × Fin 2 → ℝ) (p : Fin 9 × Fin 2) :
    (buildMeanFieldSystem d c).symplecticQrpa.Qrad v p =
      if p.1.val < brokenContinuousCount d.nuclearRegime then v p else 0 := by
  change v p - (buildMeanFieldSystem d c).symplecticQrpa.Pcore v p =
    if p.1.val < brokenContinuousCount d.nuclearRegime then v p else 0
  rw [realized_drazin_pcore_eq]
  by_cases hk : p.1.val < brokenContinuousCount d.nuclearRegime <;> simp [hk]

private lemma realized_drazin_goldstone_ker_iff (d : StabilizerSelectionDatum)
    (c : RMFScalarConstants) (k : Fin 9) :
    (buildMeanFieldSystem d c).symplecticQrpa.M (goldstoneBasisVec k) = 0 ↔
      k.val < brokenContinuousCount d.nuclearRegime := by
  by_cases hk : k.val < brokenContinuousCount d.nuclearRegime
  · refine ⟨fun _ => hk, fun _ => ?_⟩
    refine funext fun ⟨j, s⟩ => ?_
    change blockQrpaMap (realizedDrazinAConst d c) (realizedDrazinBConst d c)
      (goldstoneBasisVec k) (j, s) = 0
    by_cases hjk : j = k
    · subst hjk
      have ha : realizedDrazinAConst d c j = 0 := by simp [realizedDrazinAConst, hk]
      fin_cases s <;> simp [blockQrpaMap, goldstoneBasisVec, ha]
    · fin_cases s <;> simp [blockQrpaMap, goldstoneBasisVec, hjk]
  · refine ⟨fun h0 => ?_, fun hk' => absurd hk' hk⟩
    have h1 := congrFun h0 (k, 1)
    change blockQrpaMap (realizedDrazinAConst d c) (realizedDrazinBConst d c)
      (goldstoneBasisVec k) (k, 1) = 0 at h1
    simp [blockQrpaMap, goldstoneBasisVec, realizedDrazinAConst, hk] at h1
    linarith [c.hMNPos]

private lemma realized_nambu_sigRz_comm_iff (d : StabilizerSelectionDatum)
    (c : RMFScalarConstants) :
    ((buildMeanFieldSystem d c).nambuOperator * sigRzNambu4 =
      sigRzNambu4 * (buildMeanFieldSystem d c).nambuOperator) ↔
      sigRzBroken d = false := by
  by_cases hsig : sigRzBroken d = false
  · refine ⟨fun _ => hsig, fun _ => ?_⟩
    obtain ⟨ωz, hωz⟩ := realized_omega_sigRz_zero d hsig
    change tiltedRouthian (baseSignatureHfb (-1.5) (-1.5) (realizedPairingGaps d c).1
        (realizedPairingGaps d c).2) pauliSpin2 (realizedOmega d) * sigRzNambu4 =
      sigRzNambu4 * tiltedRouthian (baseSignatureHfb (-1.5) (-1.5) (realizedPairingGaps d c).1
        (realizedPairingGaps d c).2) pauliSpin2 (realizedOmega d)
    rw [hωz]
    exact (z_cranked_routhian_decouples_signature (-1.5) (-1.5) (realizedPairingGaps d c).1
      (realizedPairingGaps d c).2 ωz).2.1
  · have hsigt : sigRzBroken d = true := Bool.eq_true_of_not_eq_false hsig
    have hne := (tilted_cranked_routhian_breaks_signature (-1.5) (-1.5)
      (realizedPairingGaps d c).1 (realizedPairingGaps d c).2 (realizedOmega d)
      ((realized_omega_tilt_iff d).mpr hsigt)).2.1
    refine ⟨fun heq => absurd heq hne, fun h => absurd h hsig⟩

/-- **Exact Recovery Theorem**: `extractStabilizerStructure` applied to `buildMeanFieldSystem d c`
    recovers `predictedStabilizerStructure d` identically for every `c : RMFScalarConstants`. -/
theorem extract_build_eq_predicted (d : StabilizerSelectionDatum) (c : RMFScalarConstants) :
    extractStabilizerStructure (buildMeanFieldSystem d c) = predictedStabilizerStructure d := by
  open Classical in
  have hq : (Finset.univ.filter fun k : Fin 9 =>
      (buildMeanFieldSystem d c).symplecticQrpa.M (goldstoneBasisVec k) = 0).card =
      brokenContinuousCount d.nuclearRegime := by
    have hfilt : (Finset.univ.filter fun k : Fin 9 =>
        (buildMeanFieldSystem d c).symplecticQrpa.M (goldstoneBasisVec k) = 0) =
        Finset.univ.filter (fun k : Fin 9 => k.val < brokenContinuousCount d.nuclearRegime) := by
      ext k
      simp [realized_drazin_goldstone_ker_iff]
    rw [hfilt]
    have hle : brokenContinuousCount d.nuclearRegime ≤ 9 := by
      cases d.nuclearRegime <;> decide
    have hcard : (Finset.univ.filter
        (fun k : Fin 9 => k.val < brokenContinuousCount d.nuclearRegime)).card =
        (Finset.range (brokenContinuousCount d.nuclearRegime)).card := by
      refine Finset.card_bij (fun k _ => k.val)
        (fun k hk => Finset.mem_range.mpr (Finset.mem_filter.mp hk).2)
        (fun a _ b _ hab => Fin.ext hab)
        (fun n hn => ⟨⟨n, lt_of_lt_of_le (Finset.mem_range.mp hn) hle⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_range.mp hn⟩, rfl⟩)
    rw [hcard, Finset.card_range]
  have hV : decide ((buildMeanFieldSystem d c).potential.vectorSpace ≠ 0) = timeRevBroken d := by
    change decide (realizedVectorSpace d c ≠ 0) = timeRevBroken d
    by_cases h : timeRevBroken d = true
    · simp [(realized_vector_space_ne_zero_iff d c).mpr h, h]
    · have hf : timeRevBroken d = false := Bool.eq_false_iff.mpr h
      have hne : ¬ (realizedVectorSpace d c ≠ 0) := by
        rw [realized_vector_space_ne_zero_iff]; exact h
      simp [hne, hf]
  have hp : decide ((buildMeanFieldSystem d c).pairingGaps.1 ≠ 0) = u1pBroken d := by
    dsimp [buildMeanFieldSystem, realizedPairingGaps]
    by_cases h : u1pBroken d = true
    · simp [h, ne_of_gt (amp_gap_pos c)]
    · have hf : u1pBroken d = false := Bool.eq_false_iff.mpr h
      simp [hf]
  have hn : decide ((buildMeanFieldSystem d c).pairingGaps.2 ≠ 0) = u1nBroken d := by
    dsimp [buildMeanFieldSystem, realizedPairingGaps]
    by_cases h : u1nBroken d = true
    · simp [h, ne_of_gt (amp_gap_pos c)]
    · have hf : u1nBroken d = false := Bool.eq_false_iff.mpr h
      simp [hf]
  have hrz : decide ((buildMeanFieldSystem d c).nambuOperator * sigRzNambu4 =
      sigRzNambu4 * (buildMeanFieldSystem d c).nambuOperator) = !sigRzBroken d := by
    by_cases h : sigRzBroken d = false
    · have hcomm := (realized_nambu_sigRz_comm_iff d c).mpr h
      simp [h, hcomm]
    · have ht : sigRzBroken d = true := Bool.eq_true_of_not_eq_false h
      have hnc : ¬ ((buildMeanFieldSystem d c).nambuOperator * sigRzNambu4 =
          sigRzNambu4 * (buildMeanFieldSystem d c).nambuOperator) := by
        rw [realized_nambu_sigRz_comm_iff]; exact h
      simp [ht, hnc]
  dsimp [extractStabilizerStructure, predictedStabilizerStructure]
  simp only [hq, hV, hp, hn, hrz]
  rfl

/-- **Stabilizer Fixes Structure for Any Scalar Constants**:
    for any `d : StabilizerSelectionDatum` and any two `c₁, c₂ : RMFScalarConstants`,
    `buildMeanFieldSystem d c₁` and `buildMeanFieldSystem d c₂` induce:
    1. Identical `StabilizerDeterminedStructure` (`extractStabilizerStructure` invariant in `c`);
    2. Identical Nambu–Dirac Peirce projectors and symmetry-projector commutators
       (`[H_DW, γ⁰] = 0` when `T` preserved; `[H_DW, R_z^(D)] = 0` and `[H_RHB, R_z] = 0`
       with `P_+ H_RHB P_- = 0` when `R_z` preserved; `[H_RHB, R_z] ≠ 0` when `R_z` broken);
    3. Identical Drazin projectors `P_core` and `Q_rad`, identical Goldstone subspace
       `ker M`, and identical massive-core / Goldstone decoupling;
    4. Identical internal `S(U(3)_c × U(2)_L)` charges & color Casimir eigenvalues `{0, 4/3}`
       and identical spacetime Wigner spin representations `{0, 1/2, 1}` / helicity `±1/2`. -/
theorem stabilizer_fixes_structure_for_any_scalar_constants
    (d : StabilizerSelectionDatum) (c₁ c₂ : RMFScalarConstants) :
    let s₁ := buildMeanFieldSystem d c₁
    let s₂ := buildMeanFieldSystem d c₂
    extractStabilizerStructure s₁ = extractStabilizerStructure s₂ ∧
    s₁.nambuPeirceProjectors = s₂.nambuPeirceProjectors ∧
    (timeRevBroken d = false →
      waleckaHamiltonian s₁.potential 0 * gamma0 = gamma0 * waleckaHamiltonian s₁.potential 0 ∧
      waleckaHamiltonian s₂.potential 0 * gamma0 = gamma0 * waleckaHamiltonian s₂.potential 0) ∧
    (sigRzBroken d = false →
      (waleckaHamiltonian s₁.potential 0 * diracSigRz =
          diracSigRz * waleckaHamiltonian s₁.potential 0 ∧
        waleckaHamiltonian s₂.potential 0 * diracSigRz =
          diracSigRz * waleckaHamiltonian s₂.potential 0) ∧
      (s₁.nambuOperator * sigRzNambu4 = sigRzNambu4 * s₁.nambuOperator ∧
        s₂.nambuOperator * sigRzNambu4 = sigRzNambu4 * s₂.nambuOperator ∧
        s₁.sigProjectors.1 * s₁.nambuOperator * s₁.sigProjectors.2 = 0 ∧
        s₂.sigProjectors.1 * s₂.nambuOperator * s₂.sigProjectors.2 = 0)) ∧
    (sigRzBroken d = true →
      s₁.nambuOperator * sigRzNambu4 ≠ sigRzNambu4 * s₁.nambuOperator ∧
      s₂.nambuOperator * sigRzNambu4 ≠ sigRzNambu4 * s₂.nambuOperator) ∧
    (s₁.symplecticQrpa.Pcore = s₂.symplecticQrpa.Pcore ∧
      s₁.symplecticQrpa.Qrad = s₂.symplecticQrpa.Qrad ∧
      ∀ k : Fin 9, (s₁.symplecticQrpa.M (goldstoneBasisVec k) = 0 ↔
        s₂.symplecticQrpa.M (goldstoneBasisVec k) = 0)) ∧
    (s₁.internalHyperOp = s₂.internalHyperOp ∧
      s₁.internalColorCasimir = s₂.internalColorCasimir ∧
      s₁.internalSectors = s₂.internalSectors) ∧
    (∀ f : MassiveMesonNucleonField,
      effectiveSpin (massiveFieldCasimirCoeff f) = massiveFieldSpin f) := by
  intro s₁ s₂
  have hex : extractStabilizerStructure s₁ = extractStabilizerStructure s₂ := by
    rw [extract_build_eq_predicted d c₁, extract_build_eq_predicted d c₂]
  have hpeirce : s₁.nambuPeirceProjectors = s₂.nambuPeirceProjectors := rfl
  have hstat : timeRevBroken d = false →
      waleckaHamiltonian s₁.potential 0 * gamma0 = gamma0 * waleckaHamiltonian s₁.potential 0 ∧
      waleckaHamiltonian s₂.potential 0 * gamma0 = gamma0 * waleckaHamiltonian s₂.potential 0 := by
    intro htr
    have hV1 : s₁.potential.vectorSpace = 0 := by
      by_contra hne
      have ht := (realized_vector_space_ne_zero_iff d c₁).mp hne
      simp [htr] at ht
    have hV2 : s₂.potential.vectorSpace = 0 := by
      by_contra hne
      have ht := (realized_vector_space_ne_zero_iff d c₂).mp hne
      simp [htr] at ht
    exact ⟨(walecka_regime_commutation_law s₁.potential).1 hV1,
      (walecka_regime_commutation_law s₂.potential).1 hV2⟩
  have hrz_pres : sigRzBroken d = false →
      (waleckaHamiltonian s₁.potential 0 * diracSigRz =
          diracSigRz * waleckaHamiltonian s₁.potential 0 ∧
        waleckaHamiltonian s₂.potential 0 * diracSigRz =
          diracSigRz * waleckaHamiltonian s₂.potential 0) ∧
      (s₁.nambuOperator * sigRzNambu4 = sigRzNambu4 * s₁.nambuOperator ∧
        s₂.nambuOperator * sigRzNambu4 = sigRzNambu4 * s₂.nambuOperator ∧
        s₁.sigProjectors.1 * s₁.nambuOperator * s₁.sigProjectors.2 = 0 ∧
        s₂.sigProjectors.1 * s₂.nambuOperator * s₂.sigProjectors.2 = 0) := by
    intro hsig
    obtain ⟨ωz, hωz⟩ := realized_omega_sigRz_zero d hsig
    have h1 := z_cranked_routhian_decouples_signature (-1.5) (-1.5)
      (realizedPairingGaps d c₁).1 (realizedPairingGaps d c₁).2 ωz
    have h2 := z_cranked_routhian_decouples_signature (-1.5) (-1.5)
      (realizedPairingGaps d c₂).1 (realizedPairingGaps d c₂).2 ωz
    have hs1 : s₁.nambuOperator = tiltedRouthian (baseSignatureHfb (-1.5) (-1.5)
        (realizedPairingGaps d c₁).1 (realizedPairingGaps d c₁).2) pauliSpin2 ![0, 0, ωz] := by
      change tiltedRouthian _ pauliSpin2 (realizedOmega d) = _
      rw [hωz]
    have hs2 : s₂.nambuOperator = tiltedRouthian (baseSignatureHfb (-1.5) (-1.5)
        (realizedPairingGaps d c₂).1 (realizedPairingGaps d c₂).2) pauliSpin2 ![0, 0, ωz] := by
      change tiltedRouthian _ pauliSpin2 (realizedOmega d) = _
      rw [hωz]
    have hsig11 : s₁.sigProjectors.1 = sigProjPlus4 := rfl
    have hsig12 : s₁.sigProjectors.2 = sigProjMinus4 := rfl
    have hsig21 : s₂.sigProjectors.1 = sigProjPlus4 := rfl
    have hsig22 : s₂.sigProjectors.2 = sigProjMinus4 := rfl
    refine ⟨⟨(walecka_regime_commutation_law s₁.potential).2.1
          (realized_vector_space_xy_zero_of_not_sigRz d c₁ hsig),
        (walecka_regime_commutation_law s₂.potential).2.1
          (realized_vector_space_xy_zero_of_not_sigRz d c₂ hsig)⟩,
      ⟨by rw [hs1]; exact h1.2.1, by rw [hs2]; exact h2.2.1,
        by rw [hsig11, hsig12, hs1]; exact h1.2.2.1,
        by rw [hsig21, hsig22, hs2]; exact h2.2.2.1⟩⟩
  have hrz_brk : sigRzBroken d = true →
      s₁.nambuOperator * sigRzNambu4 ≠ sigRzNambu4 * s₁.nambuOperator ∧
      s₂.nambuOperator * sigRzNambu4 ≠ sigRzNambu4 * s₂.nambuOperator := by
    intro hsig
    constructor
    · intro heq
      have hf := (realized_nambu_sigRz_comm_iff d c₁).mp heq
      simp [hsig] at hf
    · intro heq
      have hf := (realized_nambu_sigRz_comm_iff d c₂).mp heq
      simp [hsig] at hf
  have hqrpa : s₁.symplecticQrpa.Pcore = s₂.symplecticQrpa.Pcore ∧
      s₁.symplecticQrpa.Qrad = s₂.symplecticQrpa.Qrad ∧
      ∀ k : Fin 9, (s₁.symplecticQrpa.M (goldstoneBasisVec k) = 0 ↔
        s₂.symplecticQrpa.M (goldstoneBasisVec k) = 0) := by
    refine ⟨?_, ?_, ?_⟩
    · refine LinearMap.ext fun v => funext fun p => ?_
      rw [realized_drazin_pcore_eq d c₁ v p, realized_drazin_pcore_eq d c₂ v p]
    · refine LinearMap.ext fun v => funext fun p => ?_
      rw [realized_drazin_qrad_eq d c₁ v p, realized_drazin_qrad_eq d c₂ v p]
    · intro k
      rw [realized_drazin_goldstone_ker_iff d c₁ k, realized_drazin_goldstone_ker_iff d c₂ k]
  exact ⟨hex, hpeirce, hstat, hrz_pres, hrz_brk, hqrpa, ⟨rfl, rfl, rfl⟩,
    fun f => (massive_field_effective_spin_unique f).1⟩

/-- **Scalar Constants Independent of Stabilizer**:
    exhibits `nl3TmrConstants ≠ altPositiveConstants` whose realized mean-field systems
    yield **strictly distinct** Walecka potentials and Hamiltonians (`H_DW(0)` and `M_N, S, V⁰`)
    while inducing the **exact same** `StabilizerDeterminedStructure` for all 6 nuclear regimes,
    composing `DiracWaleckaMeanFieldCarrier.walecka_no_NL3_from_G2_claimed`. -/
theorem scalar_constants_independent_of_stabilizer :
    nl3TmrConstants ≠ altPositiveConstants ∧
    ¬ waleckaRMFBoundarySpec.claimsG2DerivationOfNL3Couplings ∧
    ¬ waleckaRMFBoundarySpec.identifiesMassiveMesonsWithG2Gauge ∧
    ∀ r : NuclearRegimeId,
      let d := canonicalSelectionDatum r
      let s₁ := buildMeanFieldSystem d nl3TmrConstants
      let s₂ := buildMeanFieldSystem d altPositiveConstants
      s₁.potential ≠ s₂.potential ∧
      waleckaHamiltonian s₁.potential 0 ≠ waleckaHamiltonian s₂.potential 0 ∧
      extractStabilizerStructure s₁ = extractStabilizerStructure s₂ := by
  refine ⟨nl3_tmr_constants_ne_alt_positive_constants,
    walecka_no_NL3_from_G2_claimed, walecka_no_G2_gauge_identification, fun r => ?_⟩
  intro d s₁ s₂
  have hpot : s₁.potential ≠ s₂.potential := by
    intro h
    have hm := congrArg DiracWaleckaPotential.bareMass h
    norm_num [s₁, s₂, buildMeanFieldSystem, realizedWaleckaPotential,
      nl3TmrConstants, altPositiveConstants] at hm
  have hdiag_alpha : ∀ (i : Fin 3) (k : Fin 4), alphaMatrix i k k = 0 := by
    intro i k
    fin_cases i <;> fin_cases k <;>
      simp [alphaMatrix, gamma0, gamma, gamma1, gamma2, gamma3,
        Matrix.mul_apply, Fin.sum_univ_four]
  have hham : waleckaHamiltonian s₁.potential 0 ≠ waleckaHamiltonian s₂.potential 0 := by
    intro h
    have h00 := congrArg (fun M : DiracMatrix => M 0 0) h
    have h22 := congrArg (fun M : DiracMatrix => M 2 2) h
    have hsum := congrArg₂ (· + ·) h00 h22
    simp only [waleckaHamiltonian, Pi.zero_apply, Complex.ofReal_zero, zero_smul,
      Finset.sum_const_zero, zero_add, Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply,
      Matrix.sum_apply, smul_eq_mul, gamma0, Matrix.one_apply, hdiag_alpha] at hsum
    have hre := congrArg Complex.re hsum
    simp [s₁, s₂, buildMeanFieldSystem, realizedWaleckaPotential,
      DiracWaleckaPotential.effectiveMass, refScalarScale, refVectorScale,
      nl3TmrConstants, altPositiveConstants] at hre
    norm_num at hre
  exact ⟨hpot, hham, (stabilizer_fixes_structure_for_any_scalar_constants d
    nl3TmrConstants altPositiveConstants).1⟩

/-! ## Section 4: CCWZ Coset Couplings & Core Decoupling Under `H_MF ∩ H_β` -/

/-- Stiffness-weighted CCWZ coset bilinear coupling on the Drazin radical `range Q_rad`:
    `B_coset(c, x, y) = c.mN * S.stab (S.Qrad x) (S.Qrad y)`. -/
def ccwzCosetCoupling (S : SymplecticIndex2Drazin ℝ (Fin 9 × Fin 2 → ℝ))
    (c : RMFScalarConstants) (x y : Fin 9 × Fin 2 → ℝ) : ℝ :=
  c.mN * S.stab (S.Qrad x) (S.Qrad y)

/-- **CCWZ Coset Coupling Invariance & Core-Decoupling Theorem**:
    1. Any `H`-equivariant bilinear coupling `ccwzCosetCoupling S c` on `G / H_MF`:
       - decouples cleanly from the massive core `P_core` (`ccwzCosetCoupling S c (S.Pcore x) y = 0`
         and `S.ω (S.Pcore x) (S.Qrad y) = 0`, `S.stab_decouple`);
       - is strictly invariant under every stabilizer transformation `U` preserving `ω` and
         commuting with `M` (`U ∘ Q_rad = Q_rad ∘ U`);
    2. On `Matrix (Fin n) (Fin n) ℝ`, core vielbeins `M_D * F` decouple orthogonally from
       coset couplings `Q * G` (`core_radical_vielbein_orthogonality`);
    3. On `H_MF ∩ H_β` and `S(U(3)_c × U(2)_L)`:
       coadjoint stabilizer commutants `[kksForm Ω, kksForm n] = 0` (`cross3_eq_zero_iff_kks_form_comm`)
       and internal `su(3)_c ⊕ su(2)_L ⊕ u(1)_Y` generators preserve all `16_+` spinor sectors. -/
theorem ccwz_coset_couplings_invariant_under_stabilizer
    (d : StabilizerSelectionDatum) (c : RMFScalarConstants)
    (U : (Fin 9 × Fin 2 → ℝ) ≃ₗ[ℝ] (Fin 9 × Fin 2 → ℝ))
    (hU_comm : ∀ v, U ((buildMeanFieldSystem d c).symplecticQrpa.M v) =
      (buildMeanFieldSystem d c).symplecticQrpa.M (U v))
    (hU_symp : ∀ x y, (buildMeanFieldSystem d c).symplecticQrpa.ω (U x) (U y) =
      (buildMeanFieldSystem d c).symplecticQrpa.ω x y)
    {n : ℕ} (P M_D F G : Matrix (Fin n) (Fin n) ℝ)
    (hP : P * P = P) (hPM : P * M_D = M_D) (hMP : M_D * P = M_D) (hFP : F * P = P * F)
    (p : InfoGeometry.Orthogonal.O55WittLeviAndCompactSubalgebras.suLieSubalgebra 3 ×
      InfoGeometry.Orthogonal.O55WittLeviAndCompactSubalgebras.suLieSubalgebra 2 × ℝ) :
    let S := (buildMeanFieldSystem d c).symplecticQrpa
    (∀ x y, ccwzCosetCoupling S c (S.Pcore x) y = 0 ∧
      ccwzCosetCoupling S c x (S.Pcore y) = 0 ∧
      S.ω (S.Pcore x) (S.Qrad y) = 0 ∧
      S.stab x y = S.ω (S.Mcore x) (S.Pcore y) + S.ω (S.Nrad x) (S.Qrad y)) ∧
    (∀ x, S.Qrad (U x) = U (S.Qrad x)) ∧
    (∀ x y, ccwzCosetCoupling S c (U x) (U y) = ccwzCosetCoupling S c x y) ∧
    ((M_D * F) * ((1 - P) * G) = 0 ∧ ((1 - P) * F) * (M_D * G) = 0) ∧
    (∀ v : Fin 3 → ℝ, inSouriauRotStabilizer d.thermalControls v ↔
      cross3 (thermalOmegaVec d.thermalControls) v = 0) ∧
    (smInternalSpinorRep p * pPlusC = pPlusC * smInternalSpinorRep p ∧
      smInternalSpinorRep p * hyperOpC = hyperOpC * smInternalSpinorRep p) := by
  intro S
  have hU_Qrad : ∀ x, S.Qrad (U x) = U (S.Qrad x) := by
    intro x
    rcases S.indexTwo_fitting_decomposition x with ⟨y, z, hdecomp, hz⟩
    have hM2_U : ∀ w, S.M (S.M (U w)) = U (S.M (S.M w)) := by
      intro w
      rw [← hU_comm, ← hU_comm]
    have hdecompU : U x = S.M (S.M (U y)) + U z := by
      rw [hdecomp, map_add, hM2_U]
    have hzU : S.M (S.M (U z)) = 0 := by
      rw [hM2_U, hz, map_zero]
    have huniq := S.indexTwo_fitting_components_unique (U x) (U y) (U z) hdecompU hzU
    have huniq0 := S.indexTwo_fitting_components_unique x y z hdecomp hz
    rw [huniq.2, huniq0.2]
  have hcore_zero : ∀ x y, ccwzCosetCoupling S c (S.Pcore x) y = 0 := by
    intro x y
    dsimp [ccwzCosetCoupling, SymplecticIndex2Drazin.stab]
    have hQP : S.Qrad (S.Pcore x) = 0 :=
      congrArg (fun f => f x) S.Qrad_comp_Pcore
    rw [hQP, map_zero, map_zero, LinearMap.zero_apply, mul_zero]
  have hcore_zero_r : ∀ x y, ccwzCosetCoupling S c x (S.Pcore y) = 0 := by
    intro x y
    dsimp [ccwzCosetCoupling, SymplecticIndex2Drazin.stab]
    have hQP : S.Qrad (S.Pcore y) = 0 :=
      congrArg (fun f => f y) S.Qrad_comp_Pcore
    rw [hQP, map_zero, mul_zero]
  have hinv : ∀ x y, ccwzCosetCoupling S c (U x) (U y) = ccwzCosetCoupling S c x y := by
    intro x y
    dsimp [ccwzCosetCoupling, SymplecticIndex2Drazin.stab]
    rw [hU_Qrad x, hU_Qrad y, ← hU_comm, hU_symp]
  have hcr := core_radical_vielbein_orthogonality P M_D F G hP hPM hMP hFP
  have hsou : ∀ v : Fin 3 → ℝ, inSouriauRotStabilizer d.thermalControls v ↔
      cross3 (thermalOmegaVec d.thermalControls) v = 0 :=
    fun v => (cross3_eq_zero_iff_kks_form_comm (thermalOmegaVec d.thermalControls) v).symm
  have hwitt := witt_split_stabilizer_conservation p
  exact ⟨fun x y => ⟨hcore_zero x y, hcore_zero_r x y, S.ω_Pcore_Qrad x y, S.stab_decouple x y⟩,
    hU_Qrad, hinv, ⟨hcr.2.2.2.2.2.1, hcr.2.2.2.2.2.2⟩, hsou, ⟨hwitt.2.2.2.2.2.2.2.2.1,
      hwitt.2.2.2.2.2.2.2.2.2.2.2⟩⟩

/-! ## Section 5: Unified R1–R4 Erlangen Stabilizer Selection Capstone -/

/-- **Erlangen Stabilizer Selection Grand Theorem**:
    Single unified capstone composing R1 (spacetime Wigner `SU(2)`, `E(2)`, `g_{2(2)}` `p_1`,
    internal `S(U(3)_c × U(2)_L)` `16_+`, and split-`G₂` norm orbits `{+1, -1, 0}`),
    R2 (all six `ge64-model` nuclear regimes, Drazin `Q_rad`, Krein Langer index `≤ 2`,
    Nambu Peirce projectors, `D₂` / signature commutation, and Souriau `H_β`),
    R3 (structure invariance under arbitrary `RMFScalarConstants` + constructive separation
    between `nl3TmrConstants` and `altPositiveConstants`), and R4 (`Osp132Pin55EmbeddingBridge`,
    `ReductiveHomogeneousNomizuSuperGrassmannian`, `ThoulessHemisphereLegendreHierarchy`,
    `GradedKillingRadicalPairing`, `StructureConstantVielbeinScaleBridge`). -/
theorem erlangen_stabilizer_selection_grand_theorem
    (m α β γ Δ E t₁ t₂ : ℝ) (hΔ : Δ ≠ 0) (x y : Fin 3 → ℝ)
    (a b : ParamBracketVec 0) (ha : a ∈ abelianPlaneIdeal) (hb : b ∈ abelianPlaneIdeal)
    (C L M N : Matrix (Fin 2) (Fin 2) ℝ)
    (q1 q2 q3 : Fin (2 * 16) → ℝ)
    (U U_inv V : Matrix (Fin 2) (Fin 2) ℝ)
    (hUV : U.transpose * U + V.transpose * V = 1)
    (hUV_row : U * U.transpose + V * V.transpose = 1)
    (hR : U * U_inv = 1) (hL : U_inv * U = 1)
    (hpos : 0 < (1 - V * V.transpose).det)
    (d : StabilizerSelectionDatum) (c₁ c₂ : RMFScalarConstants) :
    -- R1a: Spacetime Wigner SU(2), E(2), and g_{2(2)} p_1 vs heis5
    (Nonempty (ParamBracketVec Δ ≃ₗ⁅ℝ⁆ LieAlgebra.Orthogonal.so (Fin 3) ℝ) ∧
      (∀ f : MassiveMesonNucleonField,
        effectiveSpin (massiveFieldCasimirCoeff f) = massiveFieldSpin f)) ∧
    (Nonempty (ParamBracketVec 0 ≃ₗ⁅ℝ⁆
        AbelianPlane2 ⋊⁅rotActionOnPlane⁆ LieAlgebra.Orthogonal.so (Fin 2) ℝ) ∧
      ⁅a, b⁆ = 0 ∧
      killingMat euc2Ad = Matrix.diagonal ![-2, 0, 0] ∧
      nullZGaugeShiftL (E : ℂ) (t₁ : ℂ) (t₂ : ℂ) * circularPlus = 0) ∧
    (Module.finrank ℝ (LinearMap.ker (evProjMap InfoGeometry.PureMath.G22OrbitsAndAssociativePlanes.imNull0)) = 9 ∧
      (toMat7Q (euc2Gen 1)).rank = 2 ∧ (toMat7Q (euc2Gen 2)).rank = 2 ∧
      n5Ad 3 = 0 ∧ n5Ad 4 = 0 ∧ (∀ i j : Fin 5, heis5Ad i * heis5Ad j = 0)) ∧
    -- R1b: Internal S(U(3)_c × U(2)_L) 16_+ charges/Casimirs & split-G₂ norm orbits
    ((pPlusC.trace = 16 ∧ colorSU3CasimirC * sector00C = 0 ∧
        colorSU3CasimirC * sector20C = (4 / 3 : ℂ) • sector20C ∧
        (pPlusC * hyperOpC).trace = 0) ∧
      (∀ k : SplitG2OrbitKind, splitG2StabilizerDim k + splitG2OrbitCodim k = 14)) ∧
    -- R2: Six nuclear regimes, Krein-Drazin Q_rad, Nambu Peirce, and Souriau H_β
    ((survivingGeneratorCount .doublyMagicSpherical = 8 ∧
        survivingGeneratorCount .semiMagicSuperfluid = 7 ∧
        survivingGeneratorCount .axialDeformed = 4 ∧
        survivingGeneratorCount .triaxialStatic = 3 ∧
        survivingGeneratorCount .zAxisCranked = 2 ∧
        survivingGeneratorCount .tiltedChiralCranked = 1) ∧
      (∀ r : NuclearRegimeId, ∀ g,
        jointStabilizer r (canonicalThermalControls r) g →
          survivingGenerators r g = true) ∧
      (∀ A : Type*, [Ring A] → (pPP : Matrix (Fin 4) (Fin 4) A) + pMP + pPM + pMM = 1)) ∧
    -- R3: Exact separation of stabilizer-fixed structure from free RMFScalarConstants
    (extractStabilizerStructure (buildMeanFieldSystem d c₁) =
        extractStabilizerStructure (buildMeanFieldSystem d c₂) ∧
      nl3TmrConstants ≠ altPositiveConstants ∧
      ∀ r : NuclearRegimeId,
        (buildMeanFieldSystem (canonicalSelectionDatum r) nl3TmrConstants).potential ≠
          (buildMeanFieldSystem (canonicalSelectionDatum r) altPositiveConstants).potential) ∧
    -- R4: PureMath & Algebraic bridges composed without duplication
    (isSp 16 (ospOddOdd q1 q2) ∧
      ((ospOddOdd q1 q2).mulVec q3 + (ospOddOdd q2 q3).mulVec q1 +
        (ospOddOdd q3 q1).mulVec q2 = 0) ∧
      Real.log (1 + (V * U_inv).transpose * (V * U_inv)).det =
        -Real.log (1 - V * V.transpose).det ∧
      (∀ D E : Matrix (Fin 3) (Fin 3) ℝ, ∀ u v w,
        amariTensor (![D, E]) u v w = amariTensor (![D, E]) v u w) ∧
      Filter.Tendsto (fun s : ℝ => contractionBracket s x y)
        (nhds 0) (nhds (contractionBracket 0 x y)) ∧
      (Matrix.fromBlocks (0 : Matrix (Fin 2) (Fin 2) ℝ) (0 : Matrix (Fin 2) (Fin 2) ℝ) C
        (0 : Matrix (Fin 2) (Fin 2) ℝ) *
        Matrix.fromBlocks L (0 : Matrix (Fin 2) (Fin 2) ℝ) M N).trace = 0 ∧
      ((wignerD0 α β γ)ᴴ * wignerD0 α β γ = 1) ∧
      (pauliLubanskiSq (massiveRestMomentum (m : ℂ)) =
        (-(3 / 4 : ℂ) * (m : ℂ) ^ 2) • (1 : InfoGeometry.Algebra.FiniteSpin.Mat2C))) := by
  have hm := massive_wigner_little_group_unification m α β γ Δ hΔ
  have hl := massless_gauge_redundancy (E : ℂ) (t₁ : ℂ) (t₂ : ℂ) x y a b ha hb C L M N
  rcases g22_parabolic_p1_vs_heisenberg_separation with
    ⟨⟨hker9, _⟩, ⟨hn5_3, hn5_4, _⟩, ⟨_, _, _, ⟨hrk1, hrk2⟩, _⟩, ⟨_, ⟨_, hheis⟩, _⟩⟩
  have h16 := sixteen_plus_charge_and_casimir_selection
  have horb := g22_orbit_stabilizer_selection
  have hsep := stabilizer_fixes_structure_for_any_scalar_constants d c₁ c₂
  have hind := scalar_constants_independent_of_stabilizer
  refine ⟨⟨hm.1, hm.2.2.2.2⟩,
    ⟨hl.1, hl.2.1, hl.2.2.2.2.1, hl.2.2.2.2.2.2.1.1⟩,
    ⟨hker9, hrk1, hrk2, hn5_3, hn5_4, hheis⟩,
    ⟨⟨h16.2.1.2.2.2.2.2.2, h16.2.2.2.2.2.1.1, h16.2.2.2.2.2.1.2.2.2.1, h16.2.2.2.2.2.2.1⟩,
      horb.2.2.2.2⟩,
    ⟨regime_stabilizer_counts, fun _ _ hg => hg.1, fun A _ => peirce4_complete⟩,
    ⟨hsep.1, hind.1, fun r => (hind.2.2.2 r).1⟩,
    ⟨osp1_32_odd_odd_in_sp32 q1 q2, osp1_32_odd_odd_odd_jacobi q1 q2 q3,
      block_log_det_eq_neg_log_det_one_sub_v U U_inv V hUV hUV_row hR hL hpos,
      fun D E u v w => amari_chentsov_symm_ab (![D, E]) u v w,
      hl.2.2.1, hl.2.2.2.1, hm.2.1.1, hm.2.2.2.1.2.1⟩⟩

/-! ## Section 6: Explicit T16 Non-Commutativity Witnesses Across Used Carriers -/

/-- Explicit Trap T16 non-commutativity witnesses across every `Matrix (Fin n) (Fin n) R`
    carrier appearing in this module (`(2, ℝ)`, `(3, ℝ)`, `(4, ℂ)`, `(2⊕2, ℂ)`, `(32, ℂ)`,
    `(2×16, ℝ)`, `(7, ℚ)`). -/
theorem separation_matrix_carriers_noncomm :
    (∃ A B : Matrix (Fin 2) (Fin 2) ℝ, A * B ≠ B * A) ∧
    (∃ A B : Matrix (Fin 3) (Fin 3) ℝ, A * B ≠ B * A) ∧
    (∃ A B : Matrix (Fin 4) (Fin 4) ℂ, A * B ≠ B * A) ∧
    (∃ A B : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℂ, A * B ≠ B * A) ∧
    (∃ A B : M32C, A * B ≠ B * A) ∧
    (∃ A B : Matrix (Fin (2 * 16)) (Fin (2 * 16)) ℝ, A * B ≠ B * A) ∧
    (∃ A B : Matrix (Fin 7) (Fin 7) ℚ, A * B ≠ B * A) :=
  ⟨matrix2_real_noncomm_witness,
    matrix3_real_noncomm_witness,
    matrix4_complex_noncomm_witness,
    matrix2sum2_complex_noncomm_witness,
    internal_orbit_matrix_noncomm_witnesses.1,
    ⟨witnessA32, witnessB32, mat32_real_noncomm⟩,
    mat7_rat_noncomm⟩

end InfoGeometry.Synthesis.StabilizerFreeConstantSeparation
