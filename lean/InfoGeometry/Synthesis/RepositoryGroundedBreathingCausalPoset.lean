/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import Mathlib.Basic.Real.Basic
import Mathlib.Order.Hom.Basic
import InfoGeometry.Clifford.SouriauLoxodromicCelestialBridge
import InfoGeometry.Clifford.LogCFTDeRhamApexMonodromyBridge
import InfoGeometry.Geometry.RealMinkowskiCausalOrder
import InfoGeometry.Twistor.RealPuncturedCelestialCone
import InfoGeometry.Thermo.GenericMetriplecticFlow
import InfoGeometry.Thermodynamics.SouriauFoliation
import InfoGeometry.Topology.CausalConePosetBridge
import InfoGeometry.Canonical.RedLineCausalConeMonodromy
import InfoGeometry.Canonical.CanonicalZornModularAAVBridge
import InfoGeometry.Projective.KleinQuadricPlucker
import InfoGeometry.Canonical.CanonicalZornPalatiniCurvature
import InfoGeometry.Canonical.RyuTakayanagiEntanglementBridge
import InfoGeometry.Canonical.SpectroscopyPoissonCoolingAmariBridge
import InfoGeometry.Synthesis.SplitTwistorNullRayLoxodromicSynthesis
import InfoGeometry.Canonical.ArchetypeCausalPoset
import InfoGeometry.Canonical.BreathingConeApexReadout
import InfoGeometry.Canonical.EntropicPDHGLambertWBridge
import InfoGeometry.Thermo.RealMatrixGibbsOrbit
import InfoGeometry.Canonical.NullConeP0HorizonIntertwiningBridge
import InfoGeometry.Projective.KleinQuadricMonodromy
import InfoGeometry.Synthesis.DyadicReadoutBreathingObstruction
import InfoGeometry.Arithmetic.ActualRiemannZetaVonMangoldtBridge
import InfoGeometry.Arithmetic.MangoldtFunctionalMobiusParityBridge
import InfoGeometry.Arithmetic.MobiusMertensRHEquivalence
import InfoGeometry.Arithmetic.MertensMellinRiemannHypothesis
import InfoGeometry.Arithmetic.RiemannHypothesisHalfPlaneReduction
import InfoGeometry.Arithmetic.PrimeZeroWaveAmplitude
import InfoGeometry.Dynamics.ActualZetaSouriauFlowBridge
import InfoGeometry.Canonical.FutureNullJacobsonBridge
import InfoGeometry.Quantum.NullGeneratorPolynomialCCR

/-!
# Source-grounded causal dependency poset for selected mathematical lanes

This is a finite poset of selected repository theorem corridors.  Each direct
edge carries the exact theorem used as its evidence.  Disconnected branches
remain incomparable.  In particular, names such as "celestial sphere",
"breathing dynamics", and "renormalization" do not create edges by analogy.

The audited source scope is the imported owners above, including the selected
prime-wave/RH corridor. This is not an exhaustive repository archetype census.
No edge identifies the explicit-formula data packet or abstract wave envelope
with the RH routes, and no edge identifies the finite matrix shear with
four-dimensional lightcone winding.

## Null-cone gravity: literature lanes and proof boundary

The established programs are represented here only by the owner-level pieces
actually present in this checkout. `FutureNullJacobsonBridge` feeds future-null
quadratic data into the finite `Fin 4` Jacobson proportionality theorem. The
causal-set relation in `RealMinkowskiCausalOrder` is continuum Minkowski
kinematics; it does not construct a locally finite event set, cardinality
volume, or a discrete gravitational action. The finite RT owners supply
entropy/area bookkeeping, not Jacobson entanglement equilibrium or Einstein
dynamics. Twistor incidence, finite BMS charge identities, and polynomial CCR
are separate kinematic/algebraic carriers; none supplies nonlinear graviton
equations, asymptotic soft Ward identities, or a reduced gravitational
quantization. The corresponding completion targets below are isolated open
nodes, not consequences of vocabulary or literature proximity.

The linked Marrakchi--Vaes paper (arXiv:2305.14217v3, Theorem A) is a separate
operator-algebra target: for a nontrivial von Neumann algebra with separable
predual, type `III₁` is equivalent to existence of a faithful normal state
with trivial modular centralizer, and such states form a dense `Gδ`. The repo's
`Volume.ConnesCocycle` owner defines an abstract additive modular flow on a
doubled-space endomorphism algebra and its fixed-point subalgebra; it does not
construct von Neumann algebras, normal states, or a type classification.
-/

set_option autoImplicit false

namespace InfoGeometry.Synthesis.RepositoryGroundedBreathingCausalPoset

open scoped Matrix

open InfoGeometry.Clifford.SouriauLoxodromicCelestial
open InfoGeometry.Clifford.LogCFTApex
open InfoGeometry.Clifford.Coquaternion.Coquaternion
open InfoGeometry.Clifford.SolderingIsotropic
open InfoGeometry.Geometry.RealMinkowskiCausalOrder
open InfoGeometry.Canonical.RealPauliPfaffianKernel
open InfoGeometry.Twistor.RealPuncturedCelestialCone
open InfoGeometry.Twistor.Cl55MinkowskiCelestialSlice
open InfoGeometry.Canonical.RealCelestialPunctureLorentz
open InfoGeometry.Thermo.GenericMetriplecticFlow
open InfoGeometry.Thermodynamics.SouriauFoliation
open SinaiBilliards
open InfoGeometry.Canonical.RedLineCausalConeMonodromy
open InfoGeometry.Canonical.TimeAsWindingMonodromy3D
open InfoGeometry.Canonical.ZornModularAAV
open InfoGeometry.Projective.KleinQuadricPlucker
open InfoGeometry.Projective.KleinQuadricPlucker.Plucker6
open InfoGeometry.Canonical.ZornPalatiniCurvature
open InfoGeometry.Canonical.RyuTakayanagiEntanglementBridge
open InfoGeometry.Canonical.SpectroscopyPoissonCooling
open InfoGeometry.Synthesis.SplitTwistorNullRayLoxodromicSynthesis
open InfoGeometry.Arithmetic.ActualRiemannZetaVonMangoldtBridge
open InfoGeometry.Arithmetic.MangoldtFunctionalMobiusParityBridge
open InfoGeometry.Arithmetic.PrimeZeroWaveAmplitude
open InfoGeometry.Dynamics.ActualZetaSouriauFlowBridge
open InfoGeometry.Canonical.ArchetypeCausalPoset
open InfoGeometry.Canonical.NullConeP0HorizonIntertwiningBridge
open InfoGeometry.Projective.KleinQuadric.DeRhamMonodromy
open InfoGeometry.Canonical.MajoranaHorizonFiniteProjector
open InfoGeometry.MajoranaKMSState
open InfoGeometry.Canonical.LoxodromicHorizonThreeProjectorFlow
open InfoGeometry.Thermo.RealMatrixGibbsOrbit
open SouriauHilbertSchmidtOnsager
open InfoGeometry.Canonical.EntropicPDHGLambertWBridge
open InfoGeometry.Synthesis.SplitTwistorNullRayLoxodromicSynthesis
open InfoGeometry.Canonical.FutureNullJacobsonBridge
open InfoGeometry.Canonical.JacobsonMongeAmpereBridge
open InfoGeometry.Quantum.NullGeneratorPolynomialCCR
open InfoGeometry.Twistor.RealPolynomialCCR

/-! ### The four-vector breathing specialization

The source already defines the finite four-vector flow.  These lemmas record
the exact `κ = 2π`, `ω = 0` specialization and its group, metric, and screen
properties. The imported finite matrix owner also proves the converse: vectors
fixed at every breathing parameter are exactly the range of `P₀`. This remains
a four-vector statement, not an identification with an entropy leaf or a
topological quotient of the celestial sphere.
-/

theorem breathingFlow_fixes_screen (s : ℝ) (v : Fin 4 → ℝ)
    (hv : v 0 = 0 ∧ v 3 = 0) :
    (breathingCausalCone s).mulVec v = v := by
  rw [breathingCausalCone, loxodromicFlow]
  ext i
  fin_cases i <;>
    simp [P1, P2, P0, J3, Matrix.mulVec, dotProduct, Fin.sum_univ_four,
      hv.1, hv.2]

/-- Logarithmic radial coordinate, defined only for positive radii and reference radius. -/
noncomputable def radialLogCoordinate (r₀ r : ℝ) : ℝ := Real.log (r / r₀)

/-- The phase owner gives `2π i n`; its imaginary part is the time-step
coordinate `2π n`. This does not identify that discrete index with continuous
breathing time. -/
theorem apexWinding_imaginary_time_step (n : ℤ) :
    (logarithmicPhase n).im = 2 * Real.pi * n := by
  simpa [InfoGeometry.Canonical.BreathingConeApexReadout.apexWinding,
    InfoGeometry.Canonical.BreathingConeApexReadout.breathTimeStep] using
      InfoGeometry.Canonical.BreathingConeApexReadout.breathTimeStep_eq n

/-- The imaginary part of the repository's actual pole-winding value, divided
by its `2π` unit, is the integer sample parameter. This composes the existing
complex winding theorem with the explicit real normalization; it does not
identify the winding index with physical time. -/
theorem poleWinding_normalized_parameter (R : ℝ) (hR : 0 < R) (n : ℤ) :
    (poleWinding R hR n).im / (2 * Real.pi) = (n : ℝ) := by
  rw [causal_cone_apex_winding_monodromy R hR n,
    apexWinding_imaginary_time_step]
  have hpi : (2 * Real.pi : ℝ) ≠ 0 := by positivity
  field_simp [hpi]

theorem monodromy_index_succ_ordered (n : ℤ) :
    (n : WithTop ℤ) < ((n + 1 : ℤ) : WithTop ℤ) := by
  exact InfoGeometry.Canonical.BreathingConeApexReadout.monodromy_succ_lt n

/-- The transverse screen meets the Minkowski null cone only at the zero
vector: its induced quadratic form is negative definite. Hence nonzero
celestial null directions are not points of the fixed screen subspace. -/
theorem screen_null_iff_zero (v : Fin 4 → ℝ)
    (hv : v ∈ LinearMap.range (Matrix.toLin' P0)) :
    intervalSq (v 0) (v 1) (v 2) (v 3) = 0 ↔ v = 0 := by
  have hcoord := (InfoGeometry.Canonical.BreathingConeApexReadout.mem_range_P0_iff v).mp hv
  rw [intervalSq, hcoord.1, hcoord.2]
  constructor
  · intro h
    have hsum : (v 1) ^ 2 + (v 2) ^ 2 = 0 := by nlinarith
    have h1 : v 1 = 0 := by nlinarith [sq_nonneg (v 2)]
    have h2 : v 2 = 0 := by nlinarith [sq_nonneg (v 1)]
    funext i
    fin_cases i
    · exact hcoord.1
    · exact h1
    · exact h2
    · exact hcoord.2
  · intro h
    simp [h]

/-- No positive-time celestial null vector belongs to the transverse screen. -/
theorem futureNull_not_screen (v : Fin 4 → ℝ)
    (hv : FutureNull v) :
    v ∉ LinearMap.range (Matrix.toLin' P0) := by
  intro hs
  have hcoord := (InfoGeometry.Canonical.BreathingConeApexReadout.mem_range_P0_iff v).mp hs
  have htime := hv.1
  rw [hcoord.1] at htime
  exact (lt_irrefl 0 htime)

/-- Positive radial dilation is translation by `log scale` in logarithmic radius. -/
theorem radialLog_dilation_additive {r₀ r scale : ℝ}
    (hr₀ : 0 < r₀) (hr : 0 < r) (hscale : 0 < scale) :
    radialLogCoordinate r₀ (scale * r) =
      radialLogCoordinate r₀ r + Real.log scale := by
  rw [radialLogCoordinate, radialLogCoordinate]
  have hratio : (scale * r) / r₀ = scale * (r / r₀) := by ring
  rw [hratio, Real.log_mul hscale.ne' (div_pos hr hr₀).ne']
  ring

/-- Composing the repository's null-ray boost scaling with the real logarithm
gives translation by `log (ch + sh)` when the scale is positive. -/
theorem radialLog_nullRay_boost {r₀ r ch sh : ℝ}
    (hr₀ : 0 < r₀) (hr : 0 < r) (hscale : 0 < ch + sh) :
    radialLogCoordinate r₀ (ch * r + sh * r) =
      radialLogCoordinate r₀ r + Real.log (ch + sh) := by
  rw [null_ray_forward_scaling]
  exact radialLog_dilation_additive hr₀ hr hscale

/-- The selected source-backed archetypes.  `open...` constructors are explicit
debt markers: they have no evidence edges and assert no mathematical theorem. -/
def Artifact : Type := Fin 90

namespace Artifact
def rayDilation : Artifact := ⟨0, by decide⟩
def logarithmicRadius : Artifact := ⟨1, by decide⟩
def minkowskiQuadratic : Artifact := ⟨2, by decide⟩
def futureNullCone : Artifact := ⟨3, by decide⟩
def celestialProjectiveDirections : Artifact := ⟨4, by decide⟩
def positiveRayCelestialSphereEquivalence : Artifact := ⟨5, by decide⟩
def chiralQuadratic : Artifact := ⟨6, by decide⟩
def determinantNullBoundary : Artifact := ⟨7, by decide⟩
def loxodromicCasimir : Artifact := ⟨8, by decide⟩
def casimirReadoutInvariance : Artifact := ⟨9, by decide⟩
def nilpotentChiralGenerator : Artifact := ⟨10, by decide⟩
def additiveUnipotentMonodromy : Artifact := ⟨11, by decide⟩
def monodromyDeterminant : Artifact := ⟨12, by decide⟩
def apexSoldering : Artifact := ⟨13, by decide⟩
def metriplecticSystem : Artifact := ⟨14, by decide⟩
def metriplecticRateLaws : Artifact := ⟨15, by decide⟩
def constantReadoutLeafData : Artifact := ⟨16, by decide⟩
def onLeafInvariantReadout : Artifact := ⟨17, by decide⟩
def unstableConeData : Artifact := ⟨18, by decide⟩
def boundedCausalDiamond : Artifact := ⟨19, by decide⟩
def sphericalBreathingFlowOpen : Artifact := ⟨20, by decide⟩
def apexLogTimeIdentificationOpen : Artifact := ⟨21, by decide⟩
def fractalBitRetentionOpen : Artifact := ⟨22, by decide⟩
def unityCountRenormalizationOpen : Artifact := ⟨23, by decide⟩
def projectedLoxodromicWavesOpen : Artifact := ⟨24, by decide⟩
def zornModularStitch : Artifact := ⟨25, by decide⟩
def kleinQuadricPlucker : Artifact := ⟨26, by decide⟩
def palatiniCoupling : Artifact := ⟨27, by decide⟩
def ryuTakayanagiLoom : Artifact := ⟨28, by decide⟩
def spectroscopyCooling : Artifact := ⟨29, by decide⟩
def renormalizationPosetUnverified : Artifact := ⟨30, by decide⟩
def splitTwistorLoxodromic : Artifact := ⟨31, by decide⟩
def canonicalBreathingFlow : Artifact := ⟨32, by decide⟩
def allDirectionFutureRayTransport : Artifact := ⟨33, by decide⟩
def breathingFutureNullPolarAction : Artifact := ⟨34, by decide⟩
def breathingCelestialFixedPoints : Artifact := ⟨35, by decide⟩
def breathingFixedScreen : Artifact := ⟨36, by decide⟩
def breathingRadialLog : Artifact := ⟨37, by decide⟩
def breathingRadialShearRepresentation : Artifact := ⟨38, by decide⟩
def finiteGibbsFunctional : Artifact := ⟨39, by decide⟩
def finiteGibbsStabilizer : Artifact := ⟨40, by decide⟩
def radialMixOrbitSeparation : Artifact := ⟨41, by decide⟩
def componentwiseDyadicReadout : Artifact := ⟨42, by decide⟩
def fixedResolutionBreathingObstruction : Artifact := ⟨43, by decide⟩
def dyadicPrefixRetention : Artifact := ⟨44, by decide⟩
def apexLogMonodromy : Artifact := ⟨45, by decide⟩
def quantizedBreathingTimeStep : Artifact := ⟨46, by decide⟩
def normalizedApexBreathingRestriction : Artifact := ⟨47, by decide⟩
def screenBitTruncation : Artifact := ⟨48, by decide⟩
def screenTruncationIntertwining : Artifact := ⟨49, by decide⟩
def globalBreathingReadoutErrorBound : Artifact := ⟨50, by decide⟩
def monodromyIntegerIndex : Artifact := ⟨51, by decide⟩
def monodromyTopElement : Artifact := ⟨52, by decide⟩
def splitTwistorNullConePreservation : Artifact := ⟨53, by decide⟩
def entropicProxStationarity : Artifact := ⟨54, by decide⟩
def lambertWCharacterization : Artifact := ⟨55, by decide⟩
def uniquePositiveEntropicProxSolution : Artifact := ⟨56, by decide⟩
def primePowerVonMangoldtWeights : Artifact := ⟨57, by decide⟩
def vonMangoldtDirichletSeries : Artifact := ⟨58, by decide⟩
def zetaLogDerivative : Artifact := ⟨59, by decide⟩
def mertensSquareRootCancellation : Artifact := ⟨60, by decide⟩
def rightHalfPlaneNonvanishing : Artifact := ⟨61, by decide⟩
def riemannHypothesis : Artifact := ⟨62, by decide⟩
def explicitFormulaData : Artifact := ⟨63, by decide⟩
def primeWaveEnvelopeContract : Artifact := ⟨64, by decide⟩
def actualZetaZeroHeightCutoff : Artifact := ⟨65, by decide⟩
def complexPowerTerm : Artifact := ⟨66, by decide⟩
def zeroPowerTermAmplitude : Artifact := ⟨67, by decide⟩
def zeroPowerTermPhase : Artifact := ⟨68, by decide⟩
def finiteZeroSumAmplitudeEnvelope : Artifact := ⟨69, by decide⟩
def conditionalActualFiniteZeroWaveExpansion : Artifact := ⟨70, by decide⟩
def finitePrimePowerWavePotential : Artifact := ⟨71, by decide⟩
def finitePrimePowerWaveGradientField : Artifact := ⟨72, by decide⟩
def finitePrimePowerWaveMetriplecticSystem : Artifact := ⟨73, by decide⟩
def zetaScalarPotential : Artifact := ⟨74, by decide⟩
def zetaPotentialSystem : Artifact := ⟨75, by decide⟩
def actualZetaScalarGradientFlow : Artifact := ⟨76, by decide⟩
def potentialSystemEntropyRate : Artifact := ⟨77, by decide⟩
def futureNullQuadraticAgreement : Artifact := ⟨78, by decide⟩
def jacobsonNullConeProportionality : Artifact := ⟨79, by decide⟩
def futureNullPolynomialCCR : Artifact := ⟨80, by decide⟩
def futureNullCCRRayRescaling : Artifact := ⟨81, by decide⟩
def polynomialCCRRepresentation : Artifact := ⟨82, by decide⟩
def spatialPositionConstraintCommutation : Artifact := ⟨83, by decide⟩
def spatialPositionConstraintKernel : Artifact := ⟨84, by decide⟩
def causalSetOrderNumberVolumeOpen : Artifact := ⟨85, by decide⟩
def entanglementEquilibriumEinsteinOpen : Artifact := ⟨86, by decide⟩
def twistorNonlinearGravityOpen : Artifact := ⟨87, by decide⟩
def celestialSoftWardIdentityOpen : Artifact := ⟨88, by decide⟩
def typeIII1ErgodicStateClassificationOpen : Artifact := ⟨89, by decide⟩
end Artifact

instance : Inhabited Artifact := ⟨Artifact.rayDilation⟩
instance : DecidableEq Artifact := inferInstanceAs (DecidableEq (Fin 90))

/-- Carrier tags prove that disconnected mathematical lanes remain
incomparable. They classify these selected nodes only, not every repository
archetype declaration. -/
def Lane : Type := Fin 16

namespace Lane
def causalCone : Lane := ⟨0, by decide⟩
def redLine : Lane := ⟨1, by decide⟩
def apexShear : Lane := ⟨2, by decide⟩
def metriplectic : Lane := ⟨3, by decide⟩
def souriauLeaf : Lane := ⟨4, by decide⟩
def sinaiCausal : Lane := ⟨5, by decide⟩
def openDebt : Lane := ⟨6, by decide⟩
def zornPairing : Lane := ⟨7, by decide⟩
def projectivePalatini : Lane := ⟨8, by decide⟩
def holographicEntropy : Lane := ⟨9, by decide⟩
def spectroscopy : Lane := ⟨10, by decide⟩
def splitSignatureTwistor : Lane := ⟨11, by decide⟩
def finiteStateOrbit : Lane := ⟨12, by decide⟩
def finiteResolutionReadout : Lane := ⟨13, by decide⟩
def entropicProx : Lane := ⟨14, by decide⟩
def primeArithmetic : Lane := ⟨15, by decide⟩
end Lane

instance : DecidableEq Lane := inferInstanceAs (DecidableEq (Fin 16))

def lane (a : Artifact) : Lane :=
  match a.1 with
  | 0 => Lane.causalCone
  | 1 => Lane.causalCone
  | 2 => Lane.causalCone
  | 3 => Lane.causalCone
  | 4 => Lane.causalCone
  | 5 => Lane.causalCone
  | 6 => Lane.redLine
  | 7 => Lane.redLine
  | 8 => Lane.causalCone
  | 9 => Lane.causalCone
  | 10 => Lane.apexShear
  | 11 => Lane.apexShear
  | 12 => Lane.apexShear
  | 13 => Lane.apexShear
  | 14 => Lane.metriplectic
  | 15 => Lane.metriplectic
  | 16 => Lane.souriauLeaf
  | 17 => Lane.souriauLeaf
  | 18 => Lane.sinaiCausal
  | 19 => Lane.sinaiCausal
  | 20 => Lane.openDebt
  | 21 => Lane.openDebt
  | 22 => Lane.openDebt
  | 23 => Lane.openDebt
  | 24 => Lane.openDebt
  | 25 => Lane.zornPairing
  | 26 => Lane.projectivePalatini
  | 27 => Lane.projectivePalatini
  | 28 => Lane.holographicEntropy
  | 29 => Lane.spectroscopy
  | 30 => Lane.openDebt
  | 31 => Lane.splitSignatureTwistor
  | 32 => Lane.causalCone
  | 33 => Lane.causalCone
  | 34 => Lane.causalCone
  | 35 => Lane.causalCone
  | 36 => Lane.causalCone
  | 37 => Lane.causalCone
  | 38 => Lane.causalCone
  | 39 => Lane.finiteStateOrbit
  | 40 => Lane.finiteStateOrbit
  | 41 => Lane.finiteStateOrbit
  | 42 => Lane.finiteResolutionReadout
  | 43 => Lane.finiteResolutionReadout
  | 44 => Lane.causalCone
  | 45 => Lane.redLine
  | 46 => Lane.redLine
  | 47 => Lane.redLine
  | 48 => Lane.causalCone
  | 49 => Lane.causalCone
  | 50 => Lane.causalCone
  | 51 => Lane.redLine
  | 52 => Lane.redLine
  | 53 => Lane.splitSignatureTwistor
  | 54 => Lane.entropicProx
  | 55 => Lane.entropicProx
  | 56 => Lane.entropicProx
  | 57 => Lane.primeArithmetic
  | 58 => Lane.primeArithmetic
  | 59 => Lane.primeArithmetic
  | 60 => Lane.primeArithmetic
  | 61 => Lane.primeArithmetic
  | 62 => Lane.primeArithmetic
  | 63 => Lane.primeArithmetic
  | 64 => Lane.primeArithmetic
  | 65 => Lane.primeArithmetic
  | 66 => Lane.primeArithmetic
  | 67 => Lane.primeArithmetic
  | 68 => Lane.primeArithmetic
  | 69 => Lane.primeArithmetic
  | 70 => Lane.primeArithmetic
  | 71 => Lane.primeArithmetic
  | 72 => Lane.primeArithmetic
  | 73 => Lane.primeArithmetic
  | 74 => Lane.primeArithmetic
  | 75 => Lane.primeArithmetic
  | 76 => Lane.primeArithmetic
  | 77 => Lane.primeArithmetic
  | 78 => Lane.causalCone
  | 79 => Lane.causalCone
  | 80 => Lane.causalCone
  | 81 => Lane.causalCone
  | 82 => Lane.causalCone
  | 83 => Lane.causalCone
  | 84 => Lane.causalCone
  | 85 => Lane.openDebt
  | 86 => Lane.openDebt
  | 87 => Lane.openDebt
  | 88 => Lane.openDebt
  | 89 => Lane.openDebt
  | _ => Lane.openDebt

/-- A numeric rank witnesses acyclicity; gaps leave room for disconnected branches. -/
def height (a : Artifact) : ℕ :=
  match a.1 with
  | 0 => 0
  | 1 => 1
  | 2 => 2
  | 3 => 3
  | 4 => 4
  | 5 => 70
  | 6 => 5
  | 7 => 6
  | 8 => 7
  | 9 => 8
  | 10 => 9
  | 11 => 10
  | 12 => 11
  | 13 => 12
  | 14 => 13
  | 15 => 14
  | 16 => 15
  | 17 => 16
  | 18 => 17
  | 19 => 18
  | 20 => 19
  | 21 => 20
  | 22 => 21
  | 23 => 22
  | 24 => 23
  | 25 => 24
  | 26 => 25
  | 27 => 26
  | 28 => 27
  | 29 => 28
  | 30 => 29
  | 31 => 30
  | 32 => 31
  | 33 => 68
  | 34 => 69
  | 35 => 71
  | 36 => 32
  | 37 => 33
  | 38 => 34
  | 39 => 35
  | 40 => 36
  | 41 => 39
  | 42 => 37
  | 43 => 38
  | 44 => 51
  | 45 => 40
  | 46 => 41
  | 47 => 52
  | 48 => 42
  | 49 => 43
  | 50 => 50
  | 51 => 44
  | 52 => 45
  | 53 => 46
  | 54 => 47
  | 55 => 48
  | 56 => 49
  | 57 => 60
  | 58 => 61
  | 59 => 62
  | 60 => 63
  | 61 => 64
  | 62 => 65
  | 63 => 66
  | 64 => 67
  | 65 => 73
  | 66 => 72
  | 67 => 74
  | 68 => 75
  | 69 => 76
  | 70 => 77
  | 71 => 96
  | 72 => 97
  | 73 => 98
  | 74 => 80
  | 75 => 81
  | 76 => 82
  | 77 => 83
  | 78 => 85
  | 79 => 86
  | 80 => 87
  | 81 => 88
  | 82 => 84
  | 83 => 89
  | 84 => 90
  | 85 => 91
  | 86 => 92
  | 87 => 93
  | 88 => 94
  | 89 => 95
  | _ => 0

private def heightInv (n : ℕ) : Artifact :=
  match n with
  | 0 => Artifact.rayDilation
  | 1 => Artifact.logarithmicRadius
  | 2 => Artifact.minkowskiQuadratic
  | 3 => Artifact.futureNullCone
  | 4 => Artifact.celestialProjectiveDirections
  | 70 => Artifact.positiveRayCelestialSphereEquivalence
  | 5 => Artifact.chiralQuadratic
  | 6 => Artifact.determinantNullBoundary
  | 7 => Artifact.loxodromicCasimir
  | 8 => Artifact.casimirReadoutInvariance
  | 9 => Artifact.nilpotentChiralGenerator
  | 10 => Artifact.additiveUnipotentMonodromy
  | 11 => Artifact.monodromyDeterminant
  | 12 => Artifact.apexSoldering
  | 13 => Artifact.metriplecticSystem
  | 14 => Artifact.metriplecticRateLaws
  | 15 => Artifact.constantReadoutLeafData
  | 16 => Artifact.onLeafInvariantReadout
  | 17 => Artifact.unstableConeData
  | 18 => Artifact.boundedCausalDiamond
  | 19 => Artifact.sphericalBreathingFlowOpen
  | 20 => Artifact.apexLogTimeIdentificationOpen
  | 21 => Artifact.fractalBitRetentionOpen
  | 22 => Artifact.unityCountRenormalizationOpen
  | 23 => Artifact.projectedLoxodromicWavesOpen
  | 24 => Artifact.zornModularStitch
  | 25 => Artifact.kleinQuadricPlucker
  | 26 => Artifact.palatiniCoupling
  | 27 => Artifact.ryuTakayanagiLoom
  | 28 => Artifact.spectroscopyCooling
  | 29 => Artifact.renormalizationPosetUnverified
  | 30 => Artifact.splitTwistorLoxodromic
  | 31 => Artifact.canonicalBreathingFlow
  | 68 => Artifact.allDirectionFutureRayTransport
  | 69 => Artifact.breathingFutureNullPolarAction
  | 71 => Artifact.breathingCelestialFixedPoints
  | 32 => Artifact.breathingFixedScreen
  | 33 => Artifact.breathingRadialLog
  | 34 => Artifact.breathingRadialShearRepresentation
  | 35 => Artifact.finiteGibbsFunctional
  | 36 => Artifact.finiteGibbsStabilizer
  | 39 => Artifact.radialMixOrbitSeparation
  | 37 => Artifact.componentwiseDyadicReadout
  | 38 => Artifact.fixedResolutionBreathingObstruction
  | 51 => Artifact.dyadicPrefixRetention
  | 40 => Artifact.apexLogMonodromy
  | 41 => Artifact.quantizedBreathingTimeStep
  | 52 => Artifact.normalizedApexBreathingRestriction
  | 42 => Artifact.screenBitTruncation
  | 43 => Artifact.screenTruncationIntertwining
  | 50 => Artifact.globalBreathingReadoutErrorBound
  | 44 => Artifact.monodromyIntegerIndex
  | 45 => Artifact.monodromyTopElement
  | 46 => Artifact.splitTwistorNullConePreservation
  | 47 => Artifact.entropicProxStationarity
  | 48 => Artifact.lambertWCharacterization
  | 49 => Artifact.uniquePositiveEntropicProxSolution
  | 60 => Artifact.primePowerVonMangoldtWeights
  | 61 => Artifact.vonMangoldtDirichletSeries
  | 62 => Artifact.zetaLogDerivative
  | 63 => Artifact.mertensSquareRootCancellation
  | 64 => Artifact.rightHalfPlaneNonvanishing
  | 65 => Artifact.riemannHypothesis
  | 66 => Artifact.explicitFormulaData
  | 67 => Artifact.primeWaveEnvelopeContract
  | 73 => Artifact.actualZetaZeroHeightCutoff
  | 72 => Artifact.complexPowerTerm
  | 74 => Artifact.zeroPowerTermAmplitude
  | 75 => Artifact.zeroPowerTermPhase
  | 76 => Artifact.finiteZeroSumAmplitudeEnvelope
  | 77 => Artifact.conditionalActualFiniteZeroWaveExpansion
  | 96 => Artifact.finitePrimePowerWavePotential
  | 97 => Artifact.finitePrimePowerWaveGradientField
  | 98 => Artifact.finitePrimePowerWaveMetriplecticSystem
  | 80 => Artifact.zetaScalarPotential
  | 81 => Artifact.zetaPotentialSystem
  | 82 => Artifact.actualZetaScalarGradientFlow
  | 83 => Artifact.potentialSystemEntropyRate
  | 85 => Artifact.futureNullQuadraticAgreement
  | 86 => Artifact.jacobsonNullConeProportionality
  | 87 => Artifact.futureNullPolynomialCCR
  | 88 => Artifact.futureNullCCRRayRescaling
  | 84 => Artifact.polynomialCCRRepresentation
  | 89 => Artifact.spatialPositionConstraintCommutation
  | 90 => Artifact.spatialPositionConstraintKernel
  | 91 => Artifact.causalSetOrderNumberVolumeOpen
  | 92 => Artifact.entanglementEquilibriumEinsteinOpen
  | 93 => Artifact.twistorNonlinearGravityOpen
  | 94 => Artifact.celestialSoftWardIdentityOpen
  | 95 => Artifact.typeIII1ErgodicStateClassificationOpen
  | _ => Artifact.rayDilation

private theorem heightInv_height : ∀ a : Artifact, heightInv (height a) = a := by
  have h : ∀ a : Fin 90, (heightInv (height a)).1 = a.1 := by decide
  intro a
  exact Fin.ext (h a)

theorem height_injective : Function.Injective height := by
  intro a b h
  have ha := heightInv_height a
  have hb := heightInv_height b
  rw [← ha, ← hb, h]

/-- Source endpoint of each direct evidence edge. -/
def edgeSrc (e : Fin 55) : Artifact :=
  match e.1 with
  | 0 => Artifact.rayDilation
  | 1 => Artifact.minkowskiQuadratic
  | 2 => Artifact.futureNullCone
  | 3 => Artifact.futureNullCone
  | 4 => Artifact.chiralQuadratic
  | 5 => Artifact.loxodromicCasimir
  | 6 => Artifact.nilpotentChiralGenerator
  | 7 => Artifact.additiveUnipotentMonodromy
  | 8 => Artifact.monodromyDeterminant
  | 9 => Artifact.metriplecticSystem
  | 10 => Artifact.constantReadoutLeafData
  | 11 => Artifact.unstableConeData
  | 12 => Artifact.kleinQuadricPlucker
  | 13 => Artifact.canonicalBreathingFlow
  | 14 => Artifact.celestialProjectiveDirections
  | 15 => Artifact.canonicalBreathingFlow
  | 16 => Artifact.canonicalBreathingFlow
  | 17 => Artifact.breathingFutureNullPolarAction
  | 18 => Artifact.canonicalBreathingFlow
  | 19 => Artifact.breathingRadialLog
  | 20 => Artifact.finiteGibbsFunctional
  | 21 => Artifact.finiteGibbsFunctional
  | 22 => Artifact.apexLogMonodromy
  | 23 => Artifact.apexLogMonodromy
  | 24 => Artifact.apexLogMonodromy
  | 25 => Artifact.monodromyIntegerIndex
  | 26 => Artifact.breathingFixedScreen
  | 27 => Artifact.screenBitTruncation
  | 28 => Artifact.screenBitTruncation
  | 29 => Artifact.componentwiseDyadicReadout
  | 30 => Artifact.screenBitTruncation
  | 31 => Artifact.splitTwistorLoxodromic
  | 32 => Artifact.entropicProxStationarity
  | 33 => Artifact.entropicProxStationarity
  | 34 => Artifact.vonMangoldtDirichletSeries
  | 35 => Artifact.mertensSquareRootCancellation
  | 36 => Artifact.rightHalfPlaneNonvanishing
  | 37 => Artifact.complexPowerTerm
  | 38 => Artifact.complexPowerTerm
  | 39 => Artifact.zeroPowerTermAmplitude
  | 40 => Artifact.actualZetaZeroHeightCutoff
  | 41 => Artifact.riemannHypothesis
  | 42 => Artifact.zetaScalarPotential
  | 43 => Artifact.zetaScalarPotential
  | 44 => Artifact.finitePrimePowerWavePotential
  | 45 => Artifact.finitePrimePowerWaveGradientField
  | 46 => Artifact.zetaPotentialSystem
  | 47 => Artifact.zetaPotentialSystem
  | 48 => Artifact.futureNullCone
  | 49 => Artifact.futureNullQuadraticAgreement
  | 50 => Artifact.futureNullCone
  | 51 => Artifact.polynomialCCRRepresentation
  | 52 => Artifact.spatialPositionConstraintCommutation
  | 53 => Artifact.futureNullPolynomialCCR
  | 54 => Artifact.vonMangoldtDirichletSeries
  | _ => Artifact.rayDilation

/-- Target endpoint of each direct evidence edge. -/
def edgeTgt (e : Fin 55) : Artifact :=
  match e.1 with
  | 0 => Artifact.logarithmicRadius
  | 1 => Artifact.futureNullCone
  | 2 => Artifact.celestialProjectiveDirections
  | 3 => Artifact.positiveRayCelestialSphereEquivalence
  | 4 => Artifact.determinantNullBoundary
  | 5 => Artifact.casimirReadoutInvariance
  | 6 => Artifact.additiveUnipotentMonodromy
  | 7 => Artifact.monodromyDeterminant
  | 8 => Artifact.apexSoldering
  | 9 => Artifact.metriplecticRateLaws
  | 10 => Artifact.onLeafInvariantReadout
  | 11 => Artifact.boundedCausalDiamond
  | 12 => Artifact.palatiniCoupling
  | 13 => Artifact.breathingFixedScreen
  | 14 => Artifact.canonicalBreathingFlow
  | 15 => Artifact.allDirectionFutureRayTransport
  | 16 => Artifact.breathingFutureNullPolarAction
  | 17 => Artifact.breathingCelestialFixedPoints
  | 18 => Artifact.breathingRadialLog
  | 19 => Artifact.breathingRadialShearRepresentation
  | 20 => Artifact.finiteGibbsStabilizer
  | 21 => Artifact.radialMixOrbitSeparation
  | 22 => Artifact.quantizedBreathingTimeStep
  | 23 => Artifact.normalizedApexBreathingRestriction
  | 24 => Artifact.monodromyIntegerIndex
  | 25 => Artifact.monodromyTopElement
  | 26 => Artifact.screenBitTruncation
  | 27 => Artifact.screenTruncationIntertwining
  | 28 => Artifact.globalBreathingReadoutErrorBound
  | 29 => Artifact.fixedResolutionBreathingObstruction
  | 30 => Artifact.dyadicPrefixRetention
  | 31 => Artifact.splitTwistorNullConePreservation
  | 32 => Artifact.lambertWCharacterization
  | 33 => Artifact.uniquePositiveEntropicProxSolution
  | 34 => Artifact.zetaLogDerivative
  | 35 => Artifact.riemannHypothesis
  | 36 => Artifact.riemannHypothesis
  | 37 => Artifact.zeroPowerTermAmplitude
  | 38 => Artifact.zeroPowerTermPhase
  | 39 => Artifact.finiteZeroSumAmplitudeEnvelope
  | 40 => Artifact.finiteZeroSumAmplitudeEnvelope
  | 41 => Artifact.conditionalActualFiniteZeroWaveExpansion
  | 42 => Artifact.actualZetaScalarGradientFlow
  | 43 => Artifact.zetaPotentialSystem
  | 44 => Artifact.finitePrimePowerWaveGradientField
  | 45 => Artifact.finitePrimePowerWaveMetriplecticSystem
  | 46 => Artifact.actualZetaScalarGradientFlow
  | 47 => Artifact.potentialSystemEntropyRate
  | 48 => Artifact.futureNullQuadraticAgreement
  | 49 => Artifact.jacobsonNullConeProportionality
  | 50 => Artifact.futureNullPolynomialCCR
  | 51 => Artifact.spatialPositionConstraintCommutation
  | 52 => Artifact.spatialPositionConstraintKernel
  | 53 => Artifact.futureNullCCRRayRescaling
  | 54 => Artifact.actualZetaScalarGradientFlow
  | _ => Artifact.rayDilation

/-- Evidence predicate indexed by each direct edge slot. -/
def edgePred (e : Fin 55) : Prop :=
  match e.1 with
  | 0 => (∀ {r₀ r ch sh : ℝ}, 0 < r₀ → 0 < r → 0 < ch + sh →
        radialLogCoordinate r₀ (ch * r + sh * r) =
          radialLogCoordinate r₀ r + Real.log (ch + sh))
  | 1 => (∀ (r : ℝ) (n : EuclideanSpace ℝ (Fin 3)), ‖n‖ = 1 →
        intervalSq (futureRay r n 0) (futureRay r n 1)
          (futureRay r n 2) (futureRay r n 3) = 0)
  | 2 => (∀ u v : ℝ,
        celestialLift u v =
          futureRay (1 + u ^ 2 + v ^ 2)
            (euclideanDirection (celestialDirection u v)) ∧
          ‖euclideanDirection (celestialDirection u v)‖ = 1) ∧ (Function.Injective
        (fun p : {r : ℝ // 0 < r} × ThreePuncturedSphere =>
          futureRay p.1.1 (euclideanDirection p.2.1)))
  | 3 => (Function.Bijective
        InfoGeometry.Geometry.RealMinkowskiCausalOrder.futureCelestialRayEquivUnitSphere)
  | 4 => (∀ X : Chiral3,
        X ∈ lightconeBoundary ↔ Matrix.det (chiralMatrix X) = 0)
  | 5 => (∀ (entropy : ℝ → ℝ) (ch sh ce se : ℝ) (s : SouriauState ℝ),
        ch ^ 2 - sh ^ 2 = 1 → ce ^ 2 + se ^ 2 = 1 →
        entropy (s.loxodromicAct ch sh ce se).casimir = entropy s.casimir)
  | 6 => ((N : Matrix (Fin 2) (Fin 2) ℝ) * N = 0 ∧
        (P_L : Matrix (Fin 2) (Fin 2) ℝ) * N * P_R = N ∧
        ∀ c₁ c₂ : ℝ, monodromy c₁ * monodromy c₂ = monodromy (c₁ + c₂))
  | 7 => (∀ c : ℝ, det2 (monodromy c) = 1)
  | 8 => (∀ c : ℝ, dragSoldering c
        (0 : Matrix (Fin 2) (Fin 2) ℝ) = 0 ∧
        ∀ X : Matrix (Fin 2) (Fin 2) ℝ,
          det2 (dragSoldering c X) = det2 X)
  | 9 => (∀ {V : Type} [AddCommGroup V] [Module ℝ V]
        (S : System V), S.dH S.flow = 0 ∧ 0 ≤ S.dS S.flow)
  | 10 => (∀ {State : Type} (L : SymplecticLeaf State)
        (F : OnLeafModularFlow L) (R : LeafInvariantReadout L) (t : ℝ)
        {x : State}, x ∈ L.carrier →
          R.readout (F.flow t x) = R.readout x)
  | 11 => (∀ {τ κ α : ℝ}, 0 < τ → 0 < κ → 0 < α →
        ∀ p q : Fin 2 → ℝ,
          isBoundedInBasis τ κ (causalDiamond τ κ α p q))
  | 12 => (∀ (u v : InfoGeometry.Projective.KleinQuadricPlucker.Vec4 ℝ),
        InfoGeometry.Projective.KleinQuadricPlucker.Plucker6.kleinQ
          (InfoGeometry.Canonical.ZornPalatiniCurvature.stitch u v) = 0)
  | 13 => (∀ v : Fin 4 → ℝ,
        (∀ s : ℝ,
          (InfoGeometry.Canonical.ArchetypeCausalPoset.breathingCausalCone s).mulVec v = v) ↔
          v ∈ LinearMap.range (Matrix.toLin'
            InfoGeometry.Canonical.LoxodromicHorizonThreeProjectorFlow.P0))
  | 14 => (∀ r s : ℝ,
        (InfoGeometry.Canonical.ArchetypeCausalPoset.breathingCausalCone s).mulVec
            (InfoGeometry.Geometry.RealMinkowskiCausalOrder.futureRay r
              (InfoGeometry.Twistor.RealPuncturedCelestialCone.euclideanDirection
                InfoGeometry.Twistor.RealPuncturedCelestialCone.infinityPuncture)) =
          InfoGeometry.Geometry.RealMinkowskiCausalOrder.futureRay
            (Real.exp (2 * Real.pi * s) * r)
              (InfoGeometry.Twistor.RealPuncturedCelestialCone.euclideanDirection
                InfoGeometry.Twistor.RealPuncturedCelestialCone.infinityPuncture))
  | 15 => ((∀ (s r : ℝ) (n : EuclideanSpace ℝ (Fin 3)), ‖n‖ = 1 →
        0 < lorentzRadialFactor (breathingCausalCone s) n ∧
          (breathingCausalCone s).mulVec (futureRay r n) =
            futureRay (lorentzRadialFactor (breathingCausalCone s) n * r)
              (lorentzDirection (breathingCausalCone s) n) ∧
          ‖lorentzDirection (breathingCausalCone s) n‖ = 1) ∧
        (∀ (s₁ s₂ : ℝ) (n : EuclideanSpace ℝ (Fin 3)), ‖n‖ = 1 →
          lorentzDirection (breathingCausalCone (s₁ + s₂)) n =
            lorentzDirection (breathingCausalCone s₁)
              (lorentzDirection (breathingCausalCone s₂) n)))
  | 16 => (∃ (hpres : ∀ (s : ℝ) (v : {x : Fin 4 → ℝ // FutureNull x}),
        FutureNull ((breathingCausalCone s).mulVec v.1))
      (hfactor : ∀ (s : ℝ) (v : {x : Fin 4 → ℝ // FutureNull x}),
        0 < lorentzRadialFactor (breathingCausalCone s)
          (futureNullDirection v.1))
      (hunit : ∀ (s : ℝ) (v : {x : Fin 4 → ℝ // FutureNull x}),
        ‖lorentzDirection (breathingCausalCone s)
          (futureNullDirection v.1)‖ = 1),
      (∀ (s : ℝ) (v : {x : Fin 4 → ℝ // FutureNull x}),
        futureNullPolarEquiv
            ⟨(breathingCausalCone s).mulVec v.1, hpres s v⟩ =
          (⟨lorentzRadialFactor (breathingCausalCone s)
              (futureNullDirection v.1) * v.1 0,
            mul_pos (hfactor s v) v.2.1⟩,
            ⟨lorentzDirection (breathingCausalCone s)
                (futureNullDirection v.1), hunit s v⟩)))
  | 17 => (∀ (s : ℝ), s ≠ 0 → ∀ (n : EuclideanSpace ℝ (Fin 3)), ‖n‖ = 1 →
        (lorentzDirection (breathingCausalCone s) n = n ↔
          n = euclideanDirection infinityPuncture ∨
          n = euclideanDirection zeroPuncture))
  | 18 => (∀ {r₀ r s : ℝ}, 0 < r₀ → 0 < r →
        radialLogCoordinate r₀ (Real.exp (2 * Real.pi * s) * r) =
          radialLogCoordinate r₀ r + 2 * Real.pi * s)
  | 19 => (∀ {r₀ r : ℝ}, 0 < r₀ → 0 < r → ∀ s : ℝ,
        monodromy (radialLogCoordinate r₀
          (Real.exp (2 * Real.pi * s) * r)) =
          monodromy (radialLogCoordinate r₀ r) * monodromy (2 * Real.pi * s))
  | 20 => (∀ {n : ℕ} (U : unitary (Matrix (Fin n) (Fin n) ℝ))
        (K : Matrix (Fin n) (Fin n) ℝ),
        (∀ A : Matrix (Fin n) (Fin n) ℝ,
          InfoGeometry.Thermo.RealMatrixGibbs.expectation K
            ((U : Matrix (Fin n) (Fin n) ℝ) * A * star (U : Matrix (Fin n) (Fin n) ℝ)) =
              InfoGeometry.Thermo.RealMatrixGibbs.expectation K A) ↔
          Commute (InfoGeometry.Thermo.RealMatrixGibbs.density K)
            (U : Matrix (Fin n) (Fin n) ℝ))
  | 21 => (∀ {n : ℕ} (U : unitary (SouriauHilbertSchmidtOnsager.MatrixSpace n))
        (_hn : n ≠ 0) (r : ℝ) (ρ : SouriauHilbertSchmidtOnsager.MatrixSpace n),
        Matrix.trace ρ = 1 → ρ.transpose = ρ →
        ρ ≠ InfoGeometry.Thermo.RealDensityRadialFlow.uniformDensity n →
        0 ≤ r → r < 1 →
        InfoGeometry.Thermo.RealDensityRadialFlow.radialMix r ρ ≠
          (U : SouriauHilbertSchmidtOnsager.MatrixSpace n) * ρ *
            star (U : SouriauHilbertSchmidtOnsager.MatrixSpace n))
  | 22 => (∀ (R : ℝ) (hR : 0 < R) (n : ℤ),
        (poleWinding R hR n).im = 2 * Real.pi * n)
  | 23 => ((∀ n : ℤ,
          InfoGeometry.Canonical.BreathingConeApexReadout.normalizedBreathingParameter n =
            (n : ℝ)) ∧
        (∀ m n : ℤ,
          InfoGeometry.Canonical.ArchetypeCausalPoset.breathingCausalCone
              (InfoGeometry.Canonical.BreathingConeApexReadout.normalizedBreathingParameter
                (m + n)) =
            InfoGeometry.Canonical.ArchetypeCausalPoset.breathingCausalCone
                (InfoGeometry.Canonical.BreathingConeApexReadout.normalizedBreathingParameter m) *
              InfoGeometry.Canonical.ArchetypeCausalPoset.breathingCausalCone
                (InfoGeometry.Canonical.BreathingConeApexReadout.normalizedBreathingParameter n)))
  | 24 => (∀ (R : ℝ) (hR : 0 < R) (n : ℤ),
        poleWinding R hR n / (2 * Real.pi * Complex.I : ℂ) = (n : ℂ))
  | 25 => (∀ n : ℤ, (n : WithTop ℤ) < ⊤)
  | 26 => (∀ (k : ℕ) {v : Fin 4 → ℝ},
        v ∈ LinearMap.range (Matrix.toLin' P0) →
        InfoGeometry.Canonical.BreathingConeApexReadout.truncBitVec k v ∈
          LinearMap.range (Matrix.toLin' P0))
  | 27 => (∀ (s : ℝ) (k : ℕ) {v : Fin 4 → ℝ},
        v ∈ LinearMap.range (Matrix.toLin' P0) →
        InfoGeometry.Canonical.BreathingConeApexReadout.truncBitVec k
            ((breathingCausalCone s).mulVec v) =
          (breathingCausalCone s).mulVec
            (InfoGeometry.Canonical.BreathingConeApexReadout.truncBitVec k v))
  | 28 => (∀ (s : ℝ) (k : ℕ) (v : Fin 4 → ℝ),
        ‖InfoGeometry.Canonical.BreathingConeApexReadout.truncBitVec k
            ((breathingCausalCone s).mulVec v) -
          (breathingCausalCone s).mulVec
            (InfoGeometry.Canonical.BreathingConeApexReadout.truncBitVec k v)‖ ≤
          (1 + InfoGeometry.Canonical.BreathingConeApexReadout.matrixAbsMass
            (breathingCausalCone s)) * (1 / (2 : ℝ) ^ k))
  | 29 => (InfoGeometry.Synthesis.DyadicReadoutBreathingObstruction.dyadicTruncate4 0
        ((InfoGeometry.Canonical.ArchetypeCausalPoset.breathingCausalCone
          (Real.log 2 / (2 * Real.pi))).mulVec
          (InfoGeometry.Synthesis.DyadicReadoutBreathingObstruction.outgoingRayPoint
            (1 / 2))) ≠
        (InfoGeometry.Canonical.ArchetypeCausalPoset.breathingCausalCone
          (Real.log 2 / (2 * Real.pi))).mulVec
          (InfoGeometry.Synthesis.DyadicReadoutBreathingObstruction.dyadicTruncate4 0
            (InfoGeometry.Synthesis.DyadicReadoutBreathingObstruction.outgoingRayPoint
              (1 / 2))))
  | 30 => ((∀ (j k : ℕ), j ≤ k → ∀ v : Fin 4 → ℝ,
        InfoGeometry.Canonical.BreathingConeApexReadout.truncBitVec j
          (InfoGeometry.Canonical.BreathingConeApexReadout.truncBitVec k v) =
        InfoGeometry.Canonical.BreathingConeApexReadout.truncBitVec j v) ∧
        (∀ (j k : ℕ), j ≤ k → ∀ x : ℝ,
          InfoGeometry.Canonical.BreathingConeApexReadout.dyadicCoarseBinPrefix
            j k x =
          InfoGeometry.Canonical.BreathingConeApexReadout.dyadicBinIndex j x))
  | 31 => (∀ (b ω τ : ℝ) (x : SplitSpacetime22 ℝ),
        spacetimeNorm (loxodromicSpacetimeFlow b ω τ x) = spacetimeNorm x ∧
        (spacetimeNorm (loxodromicSpacetimeFlow b ω τ x) = 0 ↔
          spacetimeNorm x = 0))
  | 32 => (∀ {τ β d ν : ℝ}, 0 < τ → 0 < β → 0 < ν →
        InfoGeometry.Canonical.FMDPDHGStepTheorems.entropyProxEquation
            (τ / β) d ν ↔
          ((β / τ) * ν) * Real.exp ((β / τ) * ν) =
            (β / τ) * Real.exp ((β / τ) * d - 1))
  | 33 => (∀ {a : ℝ}, 0 < a → ∀ d : ℝ,
        ∃! ν : ℝ,
          InfoGeometry.Canonical.FMDPDHGStepTheorems.entropyProxEquation a d ν)
  | 34 => (∀ {s : ℂ}, 1 < s.re →
        LSeries (fun n : ℕ =>
          ((ArithmeticFunction.vonMangoldt : ArithmeticFunction ℝ) n : ℂ)) s =
          InfoGeometry.Arithmetic.ActualRiemannZetaVonMangoldtBridge.actualRiemannZetaLogDerivative s)
  | 35 => (InfoGeometry.Arithmetic.MobiusMertensRHEquivalence.MertensSquareRootCancellation →
        _root_.RiemannHypothesis)
  | 36 => (InfoGeometry.Arithmetic.RiemannHypothesisHalfPlaneReduction.ZetaRightHalfPlaneNonvanishing →
        _root_.RiemannHypothesis)
  | 37 => (∀ {x : ℝ}, 0 < x → ∀ ρ : ℂ,
        ‖(x : ℂ) ^ ρ / ρ‖ = x ^ ρ.re / ‖ρ‖)
  | 38 => (∀ {x : ℝ}, 0 < x → ∀ ρ : ℂ,
        (x : ℂ) ^ ρ =
          (x ^ ρ.re : ℝ) * Complex.exp (Complex.I * (ρ.im * Real.log x)))
  | 39 => (∀ {x : ℝ}, 0 < x → ∀ zeros : Finset ℂ,
        ‖zeros.sum (fun ρ => (x : ℂ) ^ ρ / ρ)‖ ≤
          zeros.sum (fun ρ => x ^ ρ.re / ‖ρ‖))
  | 40 => (∀ {x T : ℝ}, 0 < x →
        ∃ zeros : Finset ℂ,
          (∀ ρ ∈ zeros,
            InfoGeometry.Arithmetic.RiemannZetaZeroLocationEquivalences.IsNontrivialZetaZero ρ ∧
              |ρ.im| ≤ T) ∧
          ‖InfoGeometry.Arithmetic.ExplicitFormula.zeroSum x zeros‖ ≤
            zeros.sum (fun ρ => x ^ ρ.re / ‖ρ‖))
  | 41 => (∀ (_hRH : _root_.RiemannHypothesis) (x T : ℝ), 0 < x →
        ∃ zeros : Finset ℂ,
          (∀ ρ ∈ zeros,
            InfoGeometry.Arithmetic.RiemannZetaZeroLocationEquivalences.IsNontrivialZetaZero ρ ∧
              |ρ.im| ≤ T) ∧
          (InfoGeometry.Arithmetic.ExplicitFormula.zeroSum x zeros).re =
            zeros.sum (fun ρ =>
              x ^ (1 / 2 : ℝ) *
                ((1 / 2 * Real.cos (ρ.im * Real.log x) +
                  ρ.im * Real.sin (ρ.im * Real.log x)) /
                  (1 / 4 + ρ.im * ρ.im))))
  | 42 => (∀ {κ β : ℝ}, 1 < β →
        actualZetaPotentialGradientFlow κ β =
          actualZetaMetriplecticFlowField κ β)
  | 43 => (∀ {κ β : ℝ},
        (actualZetaPotentialSystem κ β).flow =
          actualZetaPotentialGradientFlow κ β)
  | 44 => (∀ (κ : ℝ) (cutoff : ℕ) (t : ℝ),
        InfoGeometry.Dynamics.ActualZetaSouriauFlowBridge.finitePrimeWaveVectorField
            κ cutoff t =
          -(κ ^ 2) * ∑ n ∈ Finset.Icc 2 cutoff,
            InfoGeometry.Arithmetic.SymmetricPrimeLogSpectrum.primeWeight n *
              InfoGeometry.Arithmetic.SymmetricPrimeLogSpectrum.logFrequency n *
              Real.sin (t *
                InfoGeometry.Arithmetic.SymmetricPrimeLogSpectrum.logFrequency n))
  | 45 => (∀ (κ : ℝ) (cutoff : ℕ) (t : ℝ),
        (InfoGeometry.Dynamics.ActualZetaSouriauFlowBridge.finitePrimeWavePotentialSystem
          κ cutoff t).flow =
            InfoGeometry.Dynamics.ActualZetaSouriauFlowBridge.finitePrimeWaveVectorField
              κ cutoff t)
  | 46 => (∀ {κ β : ℝ} (_hβ : 1 < β),
        (actualZetaPotentialSystem κ β).flow =
          actualZetaMetriplecticFlowField κ β)
  | 47 => (∀ (κ β : ℝ),
        0 ≤ (actualZetaPotentialSystem κ β).dS
          (actualZetaPotentialSystem κ β).flow)
  | 48 => (∀ (A B : Matrix (Fin 4) (Fin 4) ℝ),
        (∀ k : Fin 4 → ℝ,
          FutureCausal k → intervalSq (k 0) (k 1) (k 2) (k 3) = 0 →
          dotProduct k (A.mulVec k) = dotProduct k (B.mulVec k)) →
        ∀ k : Fin 4 → ℝ, minkowskiQuad k = 0 →
          dotProduct k (A.mulVec k) = dotProduct k (B.mulVec k))
  | 49 => (∀ (A B : Matrix (Fin 4) (Fin 4) ℝ), A.IsSymm → B.IsSymm →
        (∀ k : Fin 4 → ℝ, minkowskiQuad k = 0 →
          dotProduct k (A.mulVec k) = dotProduct k (B.mulVec k)) →
        A = B + (A 0 0 - B 0 0) • minkowskiMetric4)
  | 50 => (∀ (k : Coordinates (Fin 4)), FutureNull k → ∀ hbar : ℝ,
        quantize hbar (k, 0) * quantize hbar (0, normalizedTimeDual k) -
          quantize hbar (0, normalizedTimeDual k) * quantize hbar (k, 0) =
            hbar • (1 : Operator (Fin 4)))
  | 51 => (∀ (k q : Coordinates (Fin 4)), q 0 = 0 → ∀ hbar : ℝ,
        quantize hbar (0, normalizedTimeDual k) * quantize hbar (q, 0) -
          quantize hbar (q, 0) * quantize hbar (0, normalizedTimeDual k) = 0)
  | 52 => (∀ (k q : Coordinates (Fin 4)), q 0 = 0 → ∀ hbar : ℝ,
        let constraint : Operator (Fin 4) := quantize hbar (0, normalizedTimeDual k)
        let observable : Operator (Fin 4) := quantize hbar (q, 0)
        LinearMap.ker constraint ≤ Submodule.comap observable (LinearMap.ker constraint))
  | 53 => (∀ (k : Coordinates (Fin 4)), FutureNull k → ∀ (c hbar : ℝ), 0 < c →
        quantize hbar (c • k, 0) *
          quantize hbar (0, normalizedTimeDual (c • k)) -
        quantize hbar (0, normalizedTimeDual (c • k)) *
          quantize hbar (c • k, 0) = hbar • (1 : Operator (Fin 4)))
  | 54 => (∀ {κ β : ℝ}, 1 < β →
        0 ≤ actualZetaPotentialGradientFlow κ β)
  | _ => False

/-- A direct order edge is admitted only alongside its source theorem. -/
def EvidenceEdge (a b : Artifact) : Prop :=
  ∃ e : Fin 55, a = edgeSrc e ∧ b = edgeTgt e ∧ edgePred e

namespace EvidenceEdge
def ray_to_logRadius (h : ∀ {r₀ r ch sh : ℝ}, 0 < r₀ → 0 < r → 0 < ch + sh →
        radialLogCoordinate r₀ (ch * r + sh * r) =
          radialLogCoordinate r₀ r + Real.log (ch + sh)) : EvidenceEdge Artifact.rayDilation Artifact.logarithmicRadius := by
  refine ⟨(⟨0, by decide⟩ : Fin 55), rfl, rfl, ?_⟩
  exact h
def minkowski_to_futureNullCone (h : ∀ (r : ℝ) (n : EuclideanSpace ℝ (Fin 3)), ‖n‖ = 1 →
        intervalSq (futureRay r n 0) (futureRay r n 1)
          (futureRay r n 2) (futureRay r n 3) = 0) : EvidenceEdge Artifact.minkowskiQuadratic Artifact.futureNullCone := by
  refine ⟨(⟨1, by decide⟩ : Fin 55), rfl, rfl, ?_⟩
  exact h
def futureNullCone_to_celestialDirections (h : ∀ u v : ℝ,
        celestialLift u v =
          futureRay (1 + u ^ 2 + v ^ 2)
            (euclideanDirection (celestialDirection u v)) ∧
          ‖euclideanDirection (celestialDirection u v)‖ = 1) (hinj : Function.Injective
        (fun p : {r : ℝ // 0 < r} × ThreePuncturedSphere =>
          futureRay p.1.1 (euclideanDirection p.2.1))) : EvidenceEdge Artifact.futureNullCone Artifact.celestialProjectiveDirections := by
  refine ⟨(⟨2, by decide⟩ : Fin 55), rfl, rfl, ?_⟩
  exact ⟨h, hinj⟩
def futureNull_to_positiveRaySphere (h : Function.Bijective
        InfoGeometry.Geometry.RealMinkowskiCausalOrder.futureCelestialRayEquivUnitSphere) : EvidenceEdge Artifact.futureNullCone Artifact.positiveRayCelestialSphereEquivalence := by
  refine ⟨(⟨3, by decide⟩ : Fin 55), rfl, rfl, ?_⟩
  exact h
def quadratic_to_nullBoundary (h : ∀ X : Chiral3,
        X ∈ lightconeBoundary ↔ Matrix.det (chiralMatrix X) = 0) : EvidenceEdge Artifact.chiralQuadratic Artifact.determinantNullBoundary := by
  refine ⟨(⟨4, by decide⟩ : Fin 55), rfl, rfl, ?_⟩
  exact h
def loxodromic_to_souriauIsoentropy (h : ∀ (entropy : ℝ → ℝ) (ch sh ce se : ℝ) (s : SouriauState ℝ),
        ch ^ 2 - sh ^ 2 = 1 → ce ^ 2 + se ^ 2 = 1 →
        entropy (s.loxodromicAct ch sh ce se).casimir = entropy s.casimir) : EvidenceEdge Artifact.loxodromicCasimir Artifact.casimirReadoutInvariance := by
  refine ⟨(⟨5, by decide⟩ : Fin 55), rfl, rfl, ?_⟩
  exact h
def nilpotent_to_monodromy (h : (N : Matrix (Fin 2) (Fin 2) ℝ) * N = 0 ∧
        (P_L : Matrix (Fin 2) (Fin 2) ℝ) * N * P_R = N ∧
        ∀ c₁ c₂ : ℝ, monodromy c₁ * monodromy c₂ = monodromy (c₁ + c₂)) : EvidenceEdge Artifact.nilpotentChiralGenerator Artifact.additiveUnipotentMonodromy := by
  refine ⟨(⟨6, by decide⟩ : Fin 55), rfl, rfl, ?_⟩
  exact h
def monodromy_to_determinant (h : ∀ c : ℝ, det2 (monodromy c) = 1) : EvidenceEdge Artifact.additiveUnipotentMonodromy Artifact.monodromyDeterminant := by
  refine ⟨(⟨7, by decide⟩ : Fin 55), rfl, rfl, ?_⟩
  exact h
def determinant_to_solderingApex (h : ∀ c : ℝ, dragSoldering c
        (0 : Matrix (Fin 2) (Fin 2) ℝ) = 0 ∧
        ∀ X : Matrix (Fin 2) (Fin 2) ℝ,
          det2 (dragSoldering c X) = det2 X) : EvidenceEdge Artifact.monodromyDeterminant Artifact.apexSoldering := by
  refine ⟨(⟨8, by decide⟩ : Fin 55), rfl, rfl, ?_⟩
  exact h
def metriplectic_to_rates (h : ∀ {V : Type} [AddCommGroup V] [Module ℝ V]
        (S : System V), S.dH S.flow = 0 ∧ 0 ≤ S.dS S.flow) : EvidenceEdge Artifact.metriplecticSystem Artifact.metriplecticRateLaws := by
  refine ⟨(⟨9, by decide⟩ : Fin 55), rfl, rfl, ?_⟩
  exact h
def leaf_to_invariantReadout (h : ∀ {State : Type} (L : SymplecticLeaf State)
        (F : OnLeafModularFlow L) (R : LeafInvariantReadout L) (t : ℝ)
        {x : State}, x ∈ L.carrier →
          R.readout (F.flow t x) = R.readout x) : EvidenceEdge Artifact.constantReadoutLeafData Artifact.onLeafInvariantReadout := by
  refine ⟨(⟨10, by decide⟩ : Fin 55), rfl, rfl, ?_⟩
  exact h
def unstableCone_to_boundedDiamond (h : ∀ {τ κ α : ℝ}, 0 < τ → 0 < κ → 0 < α →
        ∀ p q : Fin 2 → ℝ,
          isBoundedInBasis τ κ (causalDiamond τ κ α p q)) : EvidenceEdge Artifact.unstableConeData Artifact.boundedCausalDiamond := by
  refine ⟨(⟨11, by decide⟩ : Fin 55), rfl, rfl, ?_⟩
  exact h
def plucker_to_palatini (h : ∀ (u v : InfoGeometry.Projective.KleinQuadricPlucker.Vec4 ℝ),
        InfoGeometry.Projective.KleinQuadricPlucker.Plucker6.kleinQ
          (InfoGeometry.Canonical.ZornPalatiniCurvature.stitch u v) = 0) : EvidenceEdge Artifact.kleinQuadricPlucker Artifact.palatiniCoupling := by
  refine ⟨(⟨12, by decide⟩ : Fin 55), rfl, rfl, ?_⟩
  exact h
def breathing_to_fixedScreen (h : ∀ v : Fin 4 → ℝ,
        (∀ s : ℝ,
          (InfoGeometry.Canonical.ArchetypeCausalPoset.breathingCausalCone s).mulVec v = v) ↔
          v ∈ LinearMap.range (Matrix.toLin'
            InfoGeometry.Canonical.LoxodromicHorizonThreeProjectorFlow.P0)) : EvidenceEdge Artifact.canonicalBreathingFlow Artifact.breathingFixedScreen := by
  refine ⟨(⟨13, by decide⟩ : Fin 55), rfl, rfl, ?_⟩
  exact h
def celestialNorthRay_to_breathingFlow (h : ∀ r s : ℝ,
        (InfoGeometry.Canonical.ArchetypeCausalPoset.breathingCausalCone s).mulVec
            (InfoGeometry.Geometry.RealMinkowskiCausalOrder.futureRay r
              (InfoGeometry.Twistor.RealPuncturedCelestialCone.euclideanDirection
                InfoGeometry.Twistor.RealPuncturedCelestialCone.infinityPuncture)) =
          InfoGeometry.Geometry.RealMinkowskiCausalOrder.futureRay
            (Real.exp (2 * Real.pi * s) * r)
              (InfoGeometry.Twistor.RealPuncturedCelestialCone.euclideanDirection
                InfoGeometry.Twistor.RealPuncturedCelestialCone.infinityPuncture)) : EvidenceEdge Artifact.celestialProjectiveDirections Artifact.canonicalBreathingFlow := by
  refine ⟨(⟨14, by decide⟩ : Fin 55), rfl, rfl, ?_⟩
  exact h
def breathing_to_allDirectionFutureRays (h : (∀ (s r : ℝ) (n : EuclideanSpace ℝ (Fin 3)), ‖n‖ = 1 →
        0 < lorentzRadialFactor (breathingCausalCone s) n ∧
          (breathingCausalCone s).mulVec (futureRay r n) =
            futureRay (lorentzRadialFactor (breathingCausalCone s) n * r)
              (lorentzDirection (breathingCausalCone s) n) ∧
          ‖lorentzDirection (breathingCausalCone s) n‖ = 1) ∧
        (∀ (s₁ s₂ : ℝ) (n : EuclideanSpace ℝ (Fin 3)), ‖n‖ = 1 →
          lorentzDirection (breathingCausalCone (s₁ + s₂)) n =
            lorentzDirection (breathingCausalCone s₁)
              (lorentzDirection (breathingCausalCone s₂) n))) : EvidenceEdge Artifact.canonicalBreathingFlow Artifact.allDirectionFutureRayTransport := by
  refine ⟨(⟨15, by decide⟩ : Fin 55), rfl, rfl, ?_⟩
  exact h
def breathing_to_futureNullPolarAction (hpres : ∀ (s : ℝ) (v : {x : Fin 4 → ℝ // FutureNull x}),
        FutureNull ((breathingCausalCone s).mulVec v.1)) (hfactor : ∀ (s : ℝ) (v : {x : Fin 4 → ℝ // FutureNull x}),
        0 < lorentzRadialFactor (breathingCausalCone s)
          (futureNullDirection v.1)) (hunit : ∀ (s : ℝ) (v : {x : Fin 4 → ℝ // FutureNull x}),
        ‖lorentzDirection (breathingCausalCone s)
          (futureNullDirection v.1)‖ = 1) (hpolar : ∀ (s : ℝ) (v : {x : Fin 4 → ℝ // FutureNull x}),
        futureNullPolarEquiv
            ⟨(breathingCausalCone s).mulVec v.1, hpres s v⟩ =
          (⟨lorentzRadialFactor (breathingCausalCone s)
              (futureNullDirection v.1) * v.1 0,
            mul_pos (hfactor s v) v.2.1⟩,
            ⟨lorentzDirection (breathingCausalCone s)
                (futureNullDirection v.1), hunit s v⟩)) : EvidenceEdge Artifact.canonicalBreathingFlow Artifact.breathingFutureNullPolarAction := by
  refine ⟨(⟨16, by decide⟩ : Fin 55), rfl, rfl, ?_⟩
  exact ⟨hpres, hfactor, hunit, hpolar⟩
def breathing_to_celestialFixedPoints (h : ∀ (s : ℝ), s ≠ 0 → ∀ (n : EuclideanSpace ℝ (Fin 3)), ‖n‖ = 1 →
        (lorentzDirection (breathingCausalCone s) n = n ↔
          n = euclideanDirection infinityPuncture ∨
          n = euclideanDirection zeroPuncture)) : EvidenceEdge Artifact.breathingFutureNullPolarAction Artifact.breathingCelestialFixedPoints := by
  refine ⟨(⟨17, by decide⟩ : Fin 55), rfl, rfl, ?_⟩
  exact h
def breathing_to_radialLog (h : ∀ {r₀ r s : ℝ}, 0 < r₀ → 0 < r →
        radialLogCoordinate r₀ (Real.exp (2 * Real.pi * s) * r) =
          radialLogCoordinate r₀ r + 2 * Real.pi * s) : EvidenceEdge Artifact.canonicalBreathingFlow Artifact.breathingRadialLog := by
  refine ⟨(⟨18, by decide⟩ : Fin 55), rfl, rfl, ?_⟩
  exact h
def radialLog_to_shearRepresentation (h : ∀ {r₀ r : ℝ}, 0 < r₀ → 0 < r → ∀ s : ℝ,
        monodromy (radialLogCoordinate r₀
          (Real.exp (2 * Real.pi * s) * r)) =
          monodromy (radialLogCoordinate r₀ r) * monodromy (2 * Real.pi * s)) : EvidenceEdge Artifact.breathingRadialLog Artifact.breathingRadialShearRepresentation := by
  refine ⟨(⟨19, by decide⟩ : Fin 55), rfl, rfl, ?_⟩
  exact h
def finiteGibbs_to_stabilizer (h : ∀ {n : ℕ} (U : unitary (Matrix (Fin n) (Fin n) ℝ))
        (K : Matrix (Fin n) (Fin n) ℝ),
        (∀ A : Matrix (Fin n) (Fin n) ℝ,
          InfoGeometry.Thermo.RealMatrixGibbs.expectation K
            ((U : Matrix (Fin n) (Fin n) ℝ) * A * star (U : Matrix (Fin n) (Fin n) ℝ)) =
              InfoGeometry.Thermo.RealMatrixGibbs.expectation K A) ↔
          Commute (InfoGeometry.Thermo.RealMatrixGibbs.density K)
            (U : Matrix (Fin n) (Fin n) ℝ)) : EvidenceEdge Artifact.finiteGibbsFunctional Artifact.finiteGibbsStabilizer := by
  refine ⟨(⟨20, by decide⟩ : Fin 55), rfl, rfl, ?_⟩
  exact h
def radialMix_leaves_unitaryOrbit (h : ∀ {n : ℕ} (U : unitary (SouriauHilbertSchmidtOnsager.MatrixSpace n))
        (_hn : n ≠ 0) (r : ℝ) (ρ : SouriauHilbertSchmidtOnsager.MatrixSpace n),
        Matrix.trace ρ = 1 → ρ.transpose = ρ →
        ρ ≠ InfoGeometry.Thermo.RealDensityRadialFlow.uniformDensity n →
        0 ≤ r → r < 1 →
        InfoGeometry.Thermo.RealDensityRadialFlow.radialMix r ρ ≠
          (U : SouriauHilbertSchmidtOnsager.MatrixSpace n) * ρ *
            star (U : SouriauHilbertSchmidtOnsager.MatrixSpace n)) : EvidenceEdge Artifact.finiteGibbsFunctional Artifact.radialMixOrbitSeparation := by
  refine ⟨(⟨21, by decide⟩ : Fin 55), rfl, rfl, ?_⟩
  exact h
def apexWinding_to_quantizedTime (h : ∀ (R : ℝ) (hR : 0 < R) (n : ℤ),
        (poleWinding R hR n).im = 2 * Real.pi * n) : EvidenceEdge Artifact.apexLogMonodromy Artifact.quantizedBreathingTimeStep := by
  refine ⟨(⟨22, by decide⟩ : Fin 55), rfl, rfl, ?_⟩
  exact h
def normalizedApexIndex_to_breathingRestriction (h : (∀ n : ℤ,
          InfoGeometry.Canonical.BreathingConeApexReadout.normalizedBreathingParameter n =
            (n : ℝ)) ∧
        (∀ m n : ℤ,
          InfoGeometry.Canonical.ArchetypeCausalPoset.breathingCausalCone
              (InfoGeometry.Canonical.BreathingConeApexReadout.normalizedBreathingParameter
                (m + n)) =
            InfoGeometry.Canonical.ArchetypeCausalPoset.breathingCausalCone
                (InfoGeometry.Canonical.BreathingConeApexReadout.normalizedBreathingParameter m) *
              InfoGeometry.Canonical.ArchetypeCausalPoset.breathingCausalCone
                (InfoGeometry.Canonical.BreathingConeApexReadout.normalizedBreathingParameter n))) : EvidenceEdge Artifact.apexLogMonodromy Artifact.normalizedApexBreathingRestriction := by
  refine ⟨(⟨23, by decide⟩ : Fin 55), rfl, rfl, ?_⟩
  exact h
def apexWinding_to_integerIndex (h : ∀ (R : ℝ) (hR : 0 < R) (n : ℤ),
        poleWinding R hR n / (2 * Real.pi * Complex.I : ℂ) = (n : ℂ)) : EvidenceEdge Artifact.apexLogMonodromy Artifact.monodromyIntegerIndex := by
  refine ⟨(⟨24, by decide⟩ : Fin 55), rfl, rfl, ?_⟩
  exact h
def monodromyIndex_to_top (h : ∀ n : ℤ, (n : WithTop ℤ) < ⊤) : EvidenceEdge Artifact.monodromyIntegerIndex Artifact.monodromyTopElement := by
  refine ⟨(⟨25, by decide⟩ : Fin 55), rfl, rfl, ?_⟩
  exact h
def fixedScreen_to_bitTruncation (h : ∀ (k : ℕ) {v : Fin 4 → ℝ},
        v ∈ LinearMap.range (Matrix.toLin' P0) →
        InfoGeometry.Canonical.BreathingConeApexReadout.truncBitVec k v ∈
          LinearMap.range (Matrix.toLin' P0)) : EvidenceEdge Artifact.breathingFixedScreen Artifact.screenBitTruncation := by
  refine ⟨(⟨26, by decide⟩ : Fin 55), rfl, rfl, ?_⟩
  exact h
def screenTruncation_intertwines (h : ∀ (s : ℝ) (k : ℕ) {v : Fin 4 → ℝ},
        v ∈ LinearMap.range (Matrix.toLin' P0) →
        InfoGeometry.Canonical.BreathingConeApexReadout.truncBitVec k
            ((breathingCausalCone s).mulVec v) =
          (breathingCausalCone s).mulVec
            (InfoGeometry.Canonical.BreathingConeApexReadout.truncBitVec k v)) : EvidenceEdge Artifact.screenBitTruncation Artifact.screenTruncationIntertwining := by
  refine ⟨(⟨27, by decide⟩ : Fin 55), rfl, rfl, ?_⟩
  exact h
def screenTruncation_to_globalErrorBound (h : ∀ (s : ℝ) (k : ℕ) (v : Fin 4 → ℝ),
        ‖InfoGeometry.Canonical.BreathingConeApexReadout.truncBitVec k
            ((breathingCausalCone s).mulVec v) -
          (breathingCausalCone s).mulVec
            (InfoGeometry.Canonical.BreathingConeApexReadout.truncBitVec k v)‖ ≤
          (1 + InfoGeometry.Canonical.BreathingConeApexReadout.matrixAbsMass
            (breathingCausalCone s)) * (1 / (2 : ℝ) ^ k)) : EvidenceEdge Artifact.screenBitTruncation Artifact.globalBreathingReadoutErrorBound := by
  refine ⟨(⟨28, by decide⟩ : Fin 55), rfl, rfl, ?_⟩
  exact h
def dyadicReadout_to_fixedResolutionObstruction (h : InfoGeometry.Synthesis.DyadicReadoutBreathingObstruction.dyadicTruncate4 0
        ((InfoGeometry.Canonical.ArchetypeCausalPoset.breathingCausalCone
          (Real.log 2 / (2 * Real.pi))).mulVec
          (InfoGeometry.Synthesis.DyadicReadoutBreathingObstruction.outgoingRayPoint
            (1 / 2))) ≠
        (InfoGeometry.Canonical.ArchetypeCausalPoset.breathingCausalCone
          (Real.log 2 / (2 * Real.pi))).mulVec
          (InfoGeometry.Synthesis.DyadicReadoutBreathingObstruction.dyadicTruncate4 0
            (InfoGeometry.Synthesis.DyadicReadoutBreathingObstruction.outgoingRayPoint
              (1 / 2)))) : EvidenceEdge Artifact.componentwiseDyadicReadout Artifact.fixedResolutionBreathingObstruction := by
  refine ⟨(⟨29, by decide⟩ : Fin 55), rfl, rfl, ?_⟩
  exact h
def dyadicReadout_to_prefixRetention (h : (∀ (j k : ℕ), j ≤ k → ∀ v : Fin 4 → ℝ,
        InfoGeometry.Canonical.BreathingConeApexReadout.truncBitVec j
          (InfoGeometry.Canonical.BreathingConeApexReadout.truncBitVec k v) =
        InfoGeometry.Canonical.BreathingConeApexReadout.truncBitVec j v) ∧
        (∀ (j k : ℕ), j ≤ k → ∀ x : ℝ,
          InfoGeometry.Canonical.BreathingConeApexReadout.dyadicCoarseBinPrefix
            j k x =
          InfoGeometry.Canonical.BreathingConeApexReadout.dyadicBinIndex j x)) : EvidenceEdge Artifact.screenBitTruncation Artifact.dyadicPrefixRetention := by
  refine ⟨(⟨30, by decide⟩ : Fin 55), rfl, rfl, ?_⟩
  exact h
def splitTwistor_to_nullConePreservation (h : ∀ (b ω τ : ℝ) (x : SplitSpacetime22 ℝ),
        spacetimeNorm (loxodromicSpacetimeFlow b ω τ x) = spacetimeNorm x ∧
        (spacetimeNorm (loxodromicSpacetimeFlow b ω τ x) = 0 ↔
          spacetimeNorm x = 0)) : EvidenceEdge Artifact.splitTwistorLoxodromic Artifact.splitTwistorNullConePreservation := by
  refine ⟨(⟨31, by decide⟩ : Fin 55), rfl, rfl, ?_⟩
  exact h
def entropyProx_to_lambertW_characterization (h : ∀ {τ β d ν : ℝ}, 0 < τ → 0 < β → 0 < ν →
        InfoGeometry.Canonical.FMDPDHGStepTheorems.entropyProxEquation
            (τ / β) d ν ↔
          ((β / τ) * ν) * Real.exp ((β / τ) * ν) =
            (β / τ) * Real.exp ((β / τ) * d - 1)) : EvidenceEdge Artifact.entropicProxStationarity Artifact.lambertWCharacterization := by
  refine ⟨(⟨32, by decide⟩ : Fin 55), rfl, rfl, ?_⟩
  exact h
def entropyProx_to_unique_positive_solution (h : ∀ {a : ℝ}, 0 < a → ∀ d : ℝ,
        ∃! ν : ℝ,
          InfoGeometry.Canonical.FMDPDHGStepTheorems.entropyProxEquation a d ν) : EvidenceEdge Artifact.entropicProxStationarity Artifact.uniquePositiveEntropicProxSolution := by
  refine ⟨(⟨33, by decide⟩ : Fin 55), rfl, rfl, ?_⟩
  exact h
def vonMangoldt_to_zetaLogDerivative (h : ∀ {s : ℂ}, 1 < s.re →
        LSeries (fun n : ℕ =>
          ((ArithmeticFunction.vonMangoldt : ArithmeticFunction ℝ) n : ℂ)) s =
          InfoGeometry.Arithmetic.ActualRiemannZetaVonMangoldtBridge.actualRiemannZetaLogDerivative s) : EvidenceEdge Artifact.vonMangoldtDirichletSeries Artifact.zetaLogDerivative := by
  refine ⟨(⟨34, by decide⟩ : Fin 55), rfl, rfl, ?_⟩
  exact h
def mertens_to_rh (h : InfoGeometry.Arithmetic.MobiusMertensRHEquivalence.MertensSquareRootCancellation →
        _root_.RiemannHypothesis) : EvidenceEdge Artifact.mertensSquareRootCancellation Artifact.riemannHypothesis := by
  refine ⟨(⟨35, by decide⟩ : Fin 55), rfl, rfl, ?_⟩
  exact h
def rightHalfPlane_to_rh (h : InfoGeometry.Arithmetic.RiemannHypothesisHalfPlaneReduction.ZetaRightHalfPlaneNonvanishing →
        _root_.RiemannHypothesis) : EvidenceEdge Artifact.rightHalfPlaneNonvanishing Artifact.riemannHypothesis := by
  refine ⟨(⟨36, by decide⟩ : Fin 55), rfl, rfl, ?_⟩
  exact h
def zeroPowerTerm_to_zeroPowerAmplitude (h : ∀ {x : ℝ}, 0 < x → ∀ ρ : ℂ,
        ‖(x : ℂ) ^ ρ / ρ‖ = x ^ ρ.re / ‖ρ‖) : EvidenceEdge Artifact.complexPowerTerm Artifact.zeroPowerTermAmplitude := by
  refine ⟨(⟨37, by decide⟩ : Fin 55), rfl, rfl, ?_⟩
  exact h
def zeroPowerTerm_to_zeroPowerPhase (h : ∀ {x : ℝ}, 0 < x → ∀ ρ : ℂ,
        (x : ℂ) ^ ρ =
          (x ^ ρ.re : ℝ) * Complex.exp (Complex.I * (ρ.im * Real.log x))) : EvidenceEdge Artifact.complexPowerTerm Artifact.zeroPowerTermPhase := by
  refine ⟨(⟨38, by decide⟩ : Fin 55), rfl, rfl, ?_⟩
  exact h
def zeroPowerAmplitude_to_finiteEnvelope (h : ∀ {x : ℝ}, 0 < x → ∀ zeros : Finset ℂ,
        ‖zeros.sum (fun ρ => (x : ℂ) ^ ρ / ρ)‖ ≤
          zeros.sum (fun ρ => x ^ ρ.re / ‖ρ‖)) : EvidenceEdge Artifact.zeroPowerTermAmplitude Artifact.finiteZeroSumAmplitudeEnvelope := by
  refine ⟨(⟨39, by decide⟩ : Fin 55), rfl, rfl, ?_⟩
  exact h
def actualZeroCutoff_to_finiteEnvelope (h : ∀ {x T : ℝ}, 0 < x →
        ∃ zeros : Finset ℂ,
          (∀ ρ ∈ zeros,
            InfoGeometry.Arithmetic.RiemannZetaZeroLocationEquivalences.IsNontrivialZetaZero ρ ∧
              |ρ.im| ≤ T) ∧
          ‖InfoGeometry.Arithmetic.ExplicitFormula.zeroSum x zeros‖ ≤
            zeros.sum (fun ρ => x ^ ρ.re / ‖ρ‖)) : EvidenceEdge Artifact.actualZetaZeroHeightCutoff Artifact.finiteZeroSumAmplitudeEnvelope := by
  refine ⟨(⟨40, by decide⟩ : Fin 55), rfl, rfl, ?_⟩
  exact h
def rh_to_actualFiniteZeroWaveExpansion (h : ∀ (_hRH : _root_.RiemannHypothesis) (x T : ℝ), 0 < x →
        ∃ zeros : Finset ℂ,
          (∀ ρ ∈ zeros,
            InfoGeometry.Arithmetic.RiemannZetaZeroLocationEquivalences.IsNontrivialZetaZero ρ ∧
              |ρ.im| ≤ T) ∧
          (InfoGeometry.Arithmetic.ExplicitFormula.zeroSum x zeros).re =
            zeros.sum (fun ρ =>
              x ^ (1 / 2 : ℝ) *
                ((1 / 2 * Real.cos (ρ.im * Real.log x) +
                  ρ.im * Real.sin (ρ.im * Real.log x)) /
                  (1 / 4 + ρ.im * ρ.im)))) : EvidenceEdge Artifact.riemannHypothesis Artifact.conditionalActualFiniteZeroWaveExpansion := by
  refine ⟨(⟨41, by decide⟩ : Fin 55), rfl, rfl, ?_⟩
  exact h
def potential_to_gradientFlow (h : ∀ {κ β : ℝ}, 1 < β →
        actualZetaPotentialGradientFlow κ β =
          actualZetaMetriplecticFlowField κ β) : EvidenceEdge Artifact.zetaScalarPotential Artifact.actualZetaScalarGradientFlow := by
  refine ⟨(⟨42, by decide⟩ : Fin 55), rfl, rfl, ?_⟩
  exact h
def potential_to_pointwiseSystem (h : ∀ {κ β : ℝ},
        (actualZetaPotentialSystem κ β).flow =
          actualZetaPotentialGradientFlow κ β) : EvidenceEdge Artifact.zetaScalarPotential Artifact.zetaPotentialSystem := by
  refine ⟨(⟨43, by decide⟩ : Fin 55), rfl, rfl, ?_⟩
  exact h
def finitePrimePotential_to_gradientField (h : ∀ (κ : ℝ) (cutoff : ℕ) (t : ℝ),
        InfoGeometry.Dynamics.ActualZetaSouriauFlowBridge.finitePrimeWaveVectorField
            κ cutoff t =
          -(κ ^ 2) * ∑ n ∈ Finset.Icc 2 cutoff,
            InfoGeometry.Arithmetic.SymmetricPrimeLogSpectrum.primeWeight n *
              InfoGeometry.Arithmetic.SymmetricPrimeLogSpectrum.logFrequency n *
              Real.sin (t *
                InfoGeometry.Arithmetic.SymmetricPrimeLogSpectrum.logFrequency n)) : EvidenceEdge Artifact.finitePrimePowerWavePotential Artifact.finitePrimePowerWaveGradientField := by
  refine ⟨(⟨44, by decide⟩ : Fin 55), rfl, rfl, ?_⟩
  exact h
def finitePrimeGradient_to_metriplecticSystem (h : ∀ (κ : ℝ) (cutoff : ℕ) (t : ℝ),
        (InfoGeometry.Dynamics.ActualZetaSouriauFlowBridge.finitePrimeWavePotentialSystem
          κ cutoff t).flow =
            InfoGeometry.Dynamics.ActualZetaSouriauFlowBridge.finitePrimeWaveVectorField
              κ cutoff t) : EvidenceEdge Artifact.finitePrimePowerWaveGradientField Artifact.finitePrimePowerWaveMetriplecticSystem := by
  refine ⟨(⟨45, by decide⟩ : Fin 55), rfl, rfl, ?_⟩
  exact h
def pointwiseSystem_to_gradientFlow (h : ∀ {κ β : ℝ} (_hβ : 1 < β),
        (actualZetaPotentialSystem κ β).flow =
          actualZetaMetriplecticFlowField κ β) : EvidenceEdge Artifact.zetaPotentialSystem Artifact.actualZetaScalarGradientFlow := by
  refine ⟨(⟨46, by decide⟩ : Fin 55), rfl, rfl, ?_⟩
  exact h
def pointwiseSystem_to_entropyRate (h : ∀ (κ β : ℝ),
        0 ≤ (actualZetaPotentialSystem κ β).dS
          (actualZetaPotentialSystem κ β).flow) : EvidenceEdge Artifact.zetaPotentialSystem Artifact.potentialSystemEntropyRate := by
  refine ⟨(⟨47, by decide⟩ : Fin 55), rfl, rfl, ?_⟩
  exact h
def futureNull_to_allNullAgreement (h : ∀ (A B : Matrix (Fin 4) (Fin 4) ℝ),
        (∀ k : Fin 4 → ℝ,
          FutureCausal k → intervalSq (k 0) (k 1) (k 2) (k 3) = 0 →
          dotProduct k (A.mulVec k) = dotProduct k (B.mulVec k)) →
        ∀ k : Fin 4 → ℝ, minkowskiQuad k = 0 →
          dotProduct k (A.mulVec k) = dotProduct k (B.mulVec k)) : EvidenceEdge Artifact.futureNullCone Artifact.futureNullQuadraticAgreement := by
  refine ⟨(⟨48, by decide⟩ : Fin 55), rfl, rfl, ?_⟩
  exact h
def allNullAgreement_to_jacobson (h : ∀ (A B : Matrix (Fin 4) (Fin 4) ℝ), A.IsSymm → B.IsSymm →
        (∀ k : Fin 4 → ℝ, minkowskiQuad k = 0 →
          dotProduct k (A.mulVec k) = dotProduct k (B.mulVec k)) →
        A = B + (A 0 0 - B 0 0) • minkowskiMetric4) : EvidenceEdge Artifact.futureNullQuadraticAgreement Artifact.jacobsonNullConeProportionality := by
  refine ⟨(⟨49, by decide⟩ : Fin 55), rfl, rfl, ?_⟩
  exact h
def futureNull_to_polynomialCCR (h : ∀ (k : Coordinates (Fin 4)), FutureNull k → ∀ hbar : ℝ,
        quantize hbar (k, 0) * quantize hbar (0, normalizedTimeDual k) -
          quantize hbar (0, normalizedTimeDual k) * quantize hbar (k, 0) =
            hbar • (1 : Operator (Fin 4))) : EvidenceEdge Artifact.futureNullCone Artifact.futureNullPolynomialCCR := by
  refine ⟨(⟨50, by decide⟩ : Fin 55), rfl, rfl, ?_⟩
  exact h
def polynomialCCR_to_spatialPositionCommutation (h : ∀ (k q : Coordinates (Fin 4)), q 0 = 0 → ∀ hbar : ℝ,
        quantize hbar (0, normalizedTimeDual k) * quantize hbar (q, 0) -
          quantize hbar (q, 0) * quantize hbar (0, normalizedTimeDual k) = 0) : EvidenceEdge Artifact.polynomialCCRRepresentation Artifact.spatialPositionConstraintCommutation := by
  refine ⟨(⟨51, by decide⟩ : Fin 55), rfl, rfl, ?_⟩
  exact h
def constraintCommutation_to_kernelPreservation (h : ∀ (k q : Coordinates (Fin 4)), q 0 = 0 → ∀ hbar : ℝ,
        let constraint : Operator (Fin 4) := quantize hbar (0, normalizedTimeDual k)
        let observable : Operator (Fin 4) := quantize hbar (q, 0)
        LinearMap.ker constraint ≤ Submodule.comap observable (LinearMap.ker constraint)) : EvidenceEdge Artifact.spatialPositionConstraintCommutation Artifact.spatialPositionConstraintKernel := by
  refine ⟨(⟨52, by decide⟩ : Fin 55), rfl, rfl, ?_⟩
  exact h
def futureNullCCR_to_rayRescaling (h : ∀ (k : Coordinates (Fin 4)), FutureNull k → ∀ (c hbar : ℝ), 0 < c →
        quantize hbar (c • k, 0) *
          quantize hbar (0, normalizedTimeDual (c • k)) -
        quantize hbar (0, normalizedTimeDual (c • k)) *
          quantize hbar (c • k, 0) = hbar • (1 : Operator (Fin 4))) : EvidenceEdge Artifact.futureNullPolynomialCCR Artifact.futureNullCCRRayRescaling := by
  refine ⟨(⟨53, by decide⟩ : Fin 55), rfl, rfl, ?_⟩
  exact h
def vonMangoldt_to_nonnegativeGradientFlow (h : ∀ {κ β : ℝ}, 1 < β →
        0 ≤ actualZetaPotentialGradientFlow κ β) : EvidenceEdge Artifact.vonMangoldtDirichletSeries Artifact.actualZetaScalarGradientFlow := by
  refine ⟨(⟨54, by decide⟩ : Fin 55), rfl, rfl, ?_⟩
  exact h

end EvidenceEdge

private theorem edge_height_lt_all : ∀ e : Fin 55, height (edgeSrc e) < height (edgeTgt e) := by
  decide

private theorem edge_lane_eq_all : ∀ e : Fin 55, lane (edgeSrc e) = lane (edgeTgt e) := by
  decide

theorem height_lt_of_edge {a b : Artifact} (h : EvidenceEdge a b) :
    height a < height b := by
  rcases h with ⟨e, rfl, rfl, _⟩
  exact edge_height_lt_all e

theorem lane_eq_of_edge {a b : Artifact} (h : EvidenceEdge a b) :
    lane a = lane b := by
  rcases h with ⟨e, rfl, rfl, _⟩
  exact edge_lane_eq_all e

/-- Reflexive transitive closure of theorem-backed edges. -/
def Reach : Artifact → Artifact → Prop :=
  Relation.ReflTransGen EvidenceEdge

namespace Reach
def refl (a : Artifact) : Reach a a := Relation.ReflTransGen.refl
def edge {a b : Artifact} (h : EvidenceEdge a b) : Reach a b := Relation.ReflTransGen.single h
def trans {a b c : Artifact} (hab : Reach a b) (hbc : Reach b c) : Reach a c := Relation.ReflTransGen.trans hab hbc
end Reach

theorem height_le_of_reach {a b : Artifact} (h : Reach a b) :
    height a ≤ height b := by
  induction h with
  | refl => exact le_rfl
  | tail _ hbc ih => exact le_trans ih (height_lt_of_edge hbc).le

theorem lane_eq_of_reach {a b : Artifact} (h : Reach a b) :
    lane a = lane b := by
  induction h with
  | refl => rfl
  | tail _ hbc ih => exact ih.trans (lane_eq_of_edge hbc)

instance : LE Artifact := ⟨Reach⟩

instance : PartialOrder Artifact where
  le_refl := Reach.refl
  le_trans := fun _ _ _ hab hbc => Reach.trans hab hbc
  le_antisymm := by
    intro a b hab hba
    apply height_injective
    exact Nat.le_antisymm (height_le_of_reach hab) (height_le_of_reach hba)

/-! ### Combined carrier with the genuine `WithTop ℤ` winding chain

The repository archetype graph and the discrete winding-index chain form a
single disjoint-union partial order.  `⊤` is top only in the winding component;
no cross-component relation is inserted without a proved transport.
-/

def UnifiedNode : Type := Artifact ⊕ WithTop ℤ

namespace UnifiedNode
def artifact : Artifact → UnifiedNode := Sum.inl
def windingIndex : WithTop ℤ → UnifiedNode := Sum.inr
end UnifiedNode

def unifiedLE : UnifiedNode → UnifiedNode → Prop
  | .inl a, .inl b => a ≤ b
  | .inr m, .inr n => m ≤ n
  | _, _ => False

instance : LE UnifiedNode := ⟨unifiedLE⟩

instance : PartialOrder UnifiedNode where
  le_refl := by
    intro x
    cases x with
    | inl a => exact Reach.refl a
    | inr n => exact (show n ≤ n from le_rfl)
  le_trans := by
    intro x y z hxy hyz
    cases x with
    | inl a =>
      cases y with
      | inl b =>
        cases z with
        | inl c => exact Reach.trans hxy hyz
        | inr c => cases hyz
      | inr b => cases hxy
    | inr a =>
      cases y with
      | inl b => cases hxy
      | inr b =>
        cases z with
        | inl c => cases hyz
        | inr c => exact (show a ≤ c from le_trans hxy hyz)
  le_antisymm := by
    intro x y hxy hyx
    cases x with
    | inl a =>
      cases y with
      | inl b =>
        exact congrArg UnifiedNode.artifact (le_antisymm hxy hyx)
      | inr b => cases hxy
    | inr a =>
      cases y with
      | inl b => cases hxy
      | inr b =>
        exact congrArg UnifiedNode.windingIndex (le_antisymm hxy hyx)

def artifactNode (a : Artifact) : UnifiedNode := .inl a

def windingIndexNode (n : WithTop ℤ) : UnifiedNode := .inr n

theorem unified_components_incomparable (a : Artifact) (n : WithTop ℤ) :
    ¬ artifactNode a ≤ windingIndexNode n ∧
    ¬ windingIndexNode n ≤ artifactNode a := by
  change ¬ (False : Prop) ∧ ¬ (False : Prop)
  exact ⟨id, id⟩

theorem rayDilation_precedes_logarithmicRadius :
    Artifact.rayDilation ≤ Artifact.logarithmicRadius :=
  Reach.edge (.ray_to_logRadius radialLog_nullRay_boost)

theorem minkowskiQuadratic_precedes_futureNullCone :
    Artifact.minkowskiQuadratic ≤ Artifact.futureNullCone := by
  apply Reach.edge
  exact .minkowski_to_futureNullCone (fun r n hn => futureRay_intervalSq r n hn)

theorem futureNullCone_precedes_celestialDirections :
    Artifact.futureNullCone ≤ Artifact.celestialProjectiveDirections := by
  apply Reach.edge
  exact .futureNullCone_to_celestialDirections
    (fun u v => ⟨celestialLift_eq_futureRay u v,
      euclideanDirection_norm (celestialDirection u v)⟩)
    positive_radial_parameterization_injective

/-- Positive-ray projectivization of the punctured future null cone is
equivalent to the complete Euclidean unit celestial sphere. -/
theorem futureNullCone_precedes_positiveRayCelestialSphere :
    Artifact.futureNullCone ≤ Artifact.positiveRayCelestialSphereEquivalence :=
  Reach.edge (.futureNull_to_positiveRaySphere
    InfoGeometry.Geometry.RealMinkowskiCausalOrder.futureCelestialRayEquivUnitSphere.bijective)

theorem chiralQuadratic_precedes_determinantNullBoundary :
    Artifact.chiralQuadratic ≤ Artifact.determinantNullBoundary :=
  Reach.edge (.quadratic_to_nullBoundary boundary_eq_det_zero_iff)

theorem loxodromicCasimir_precedes_casimirReadoutInvariance :
    Artifact.loxodromicCasimir ≤ Artifact.casimirReadoutInvariance :=
  Reach.edge (.loxodromic_to_souriauIsoentropy souriau_celestial_isoentropic)

theorem nilpotentGenerator_precedes_monodromy :
    Artifact.nilpotentChiralGenerator ≤ Artifact.additiveUnipotentMonodromy :=
  Reach.edge (.nilpotent_to_monodromy
    ⟨N_sq_zero, by rw [P_L_mul_N, N_mul_P_R], monodromy_mul⟩)

theorem monodromy_precedes_determinant :
    Artifact.additiveUnipotentMonodromy ≤ Artifact.monodromyDeterminant :=
  Reach.edge (.monodromy_to_determinant det2_monodromy)

theorem monodromy_precedes_apexSoldering :
    Artifact.monodromyDeterminant ≤ Artifact.apexSoldering := by
  apply Reach.edge
  exact .determinant_to_solderingApex (fun c =>
    ⟨dragSoldering_apex c, det2_dragSoldering_matrix c⟩)

theorem metriplecticSystem_precedes_rateLaws :
    Artifact.metriplecticSystem ≤ Artifact.metriplecticRateLaws := by
  apply Reach.edge
  exact .metriplectic_to_rates (fun S => ⟨S.energy_rate, S.entropy_rate_nonneg⟩)

theorem souriauLeaf_precedes_invariantReadout :
    Artifact.constantReadoutLeafData ≤ Artifact.onLeafInvariantReadout := by
  apply Reach.edge
  exact .leaf_to_invariantReadout (by
    intro State L F R t x hx
    exact R.readout_preserved_by_onLeafFlow F t hx)

theorem unstableCone_precedes_boundedDiamond :
    Artifact.unstableConeData ≤ Artifact.boundedCausalDiamond :=
  Reach.edge (.unstableCone_to_boundedDiamond
    (fun hτ hκ hα p q => causalDiamond_bounded hτ hκ hα p q))

/-! ### Source-backed archetype facts -/

/-- The Zorn modular owner identifies its cross-sheet pairing, with its actual
Zorn carrier and `Vec3` coefficient type. -/
theorem zorn_stitch_pairing (u v : Vec3) :
    kreinPairing (ePlus u) (modularJ (ePlus v)) = -vecDot u v :=
  seam_cross_overlap u v

/-- The Palatini owner's stitch is decomposable and therefore Klein-null. -/
theorem plucker_stitch_is_null
    (u v : InfoGeometry.Projective.KleinQuadricPlucker.Vec4 ℝ) :
    kleinQ (InfoGeometry.Canonical.ZornPalatiniCurvature.stitch u v) = 0 :=
  InfoGeometry.Canonical.ZornPalatiniCurvature.stitch_on_klein_quadric u v

theorem kleinQuadric_precedes_palatiniCoupling :
    Artifact.kleinQuadricPlucker ≤ Artifact.palatiniCoupling :=
  Reach.edge (.plucker_to_palatini plucker_stitch_is_null)

/-- The Palatini owner defines inverse density scaling. -/
theorem palatini_newton_scaling (G₀ ρ : ℝ) :
    InfoGeometry.Canonical.ZornPalatiniCurvature.effectiveNewtonConstant G₀ ρ =
      (1 / ρ) * G₀ :=
  InfoGeometry.Canonical.ZornPalatiniCurvature.newton_coupling_scaling G₀ ρ

/-- This RT owner uses its own fixed Newton constant; it is not identified with
the density-dependent Palatini constant above. -/
theorem ryu_takayanagi_source_formula (n : ℕ) :
    InfoGeometry.Canonical.RyuTakayanagiEntanglementBridge.subtreeEntropy n =
      InfoGeometry.Canonical.RyuTakayanagiEntanglementBridge.minimalSurfaceArea n /
        (4 * InfoGeometry.Canonical.RyuTakayanagiEntanglementBridge.effectiveNewtonConstant) :=
  InfoGeometry.Canonical.RyuTakayanagiEntanglementBridge.ryu_takayanagi_formula n

theorem spectroscopy_cooling_source_laws :
  (∀ (T₀ β₀ N : ℝ), T₀ * β₀ = 1 → 0 < N →
    effectiveTemperature T₀ N * effectivePrecision β₀ N = 1) ∧
  (∀ (g₁ cov₁ N : ℝ), 0 < N →
    fisherMetricScaling g₁ N * covarianceScaling cov₁ N = g₁ * cov₁) ∧
  (∀ (T₀ N₁ N₂ : ℝ), 0 < T₀ → 0 < N₁ → N₁ < N₂ →
    effectiveTemperature T₀ N₂ < effectiveTemperature T₀ N₁) ∧
  (∀ (N₁ N₂ : ℝ), 0 < N₁ → N₁ < N₂ →
    relativePoissonUncertainty N₂ < relativePoissonUncertainty N₁) ∧
  (∀ (D₁ c N : ℝ), sampleDeviance D₁ (c * N) = c * sampleDeviance D₁ N) :=
  spectroscopy_poisson_cooling_relations

/-- In the specified north-pole direction of the celestial sphere, the
canonical `(1,3)` breathing flow scales the future null ray by its boost
factor. This is a one-ray statement, not a claim about all split-signature
twistor trajectories. -/
theorem canonical_breathing_scales_north_null_ray (r s : ℝ) :
    (breathingCausalCone s).mulVec
        (futureRay r (euclideanDirection infinityPuncture)) =
      futureRay (Real.exp (2 * Real.pi * s) * r)
        (euclideanDirection infinityPuncture) := by
  ext i
  fin_cases i <;>
    simp [breathingCausalCone, futureRay, euclideanDirection, infinityPuncture,
      loxodromicFlow, P1, P2, P0, J3, Matrix.mulVec] <;> ring

/-- On the north null ray, a dyadic boost by `2^m` is exactly compatible with
the dyadic readout after shifting resolution by `m`. This is the scale-aware
measurement law for the actual four-vector breathing matrix. -/
theorem canonical_breathing_northRay_dyadic_readout
    (k m : ℕ) (r : ℝ) :
    InfoGeometry.Canonical.BreathingConeApexReadout.truncBit k
        (((breathingCausalCone
          ((m : ℝ) * Real.log 2 / (2 * Real.pi))).mulVec
            (futureRay r (euclideanDirection infinityPuncture))) 0) =
      (2 : ℝ) ^ m *
        InfoGeometry.Canonical.BreathingConeApexReadout.truncBit (k + m) r := by
  rw [canonical_breathing_scales_north_null_ray]
  simp only [futureRay]
  have harg : 2 * Real.pi * ((m : ℝ) * Real.log 2 / (2 * Real.pi)) =
      (m : ℝ) * Real.log 2 := by
    have hpi : (2 * Real.pi : ℝ) ≠ 0 := by positivity
    field_simp [hpi]
  have hexp : Real.exp
      (2 * Real.pi * ((m : ℝ) * Real.log 2 / (2 * Real.pi))) =
      (2 : ℝ) ^ m := by
    rw [harg, Real.exp_nat_mul,
      Real.exp_log (by norm_num : (0 : ℝ) < 2)]
  rw [hexp]
  exact InfoGeometry.Canonical.BreathingConeApexReadout.truncBit_dyadic_scale
    k m r

/-- The actual four-vector breathing boost sends every unit future null
direction to a future null ray.  The radial factor is direction-dependent;
the conclusion is the normalized-ray decomposition from the Minkowski owner,
not an assertion that the spherical direction is fixed. -/
theorem canonical_breathing_transports_unit_future_ray
    (s r : ℝ) (n : EuclideanSpace ℝ (Fin 3)) (hn : ‖n‖ = 1) :
    0 < lorentzRadialFactor (breathingCausalCone s) n ∧
      (breathingCausalCone s).mulVec (futureRay r n) =
        futureRay (lorentzRadialFactor (breathingCausalCone s) n * r)
          (lorentzDirection (breathingCausalCone s) n) ∧
      ‖lorentzDirection (breathingCausalCone s) n‖ = 1 := by
  have hnz : |n 2| ≤ 1 := by
    have hcoord := PiLp.norm_apply_le n (2 : Fin 3)
    rw [Real.norm_eq_abs, hn] at hcoord
    simpa using hcoord
  have hnz' := abs_le.mp hnz
  have hplus : 0 ≤ 1 + n 2 := by
    linarith
  have hminus : 0 ≤ 1 - n 2 := by
    linarith
  have htime :
      (breathingCausalCone s).mulVec (futureRay 1 n) 0 =
        (Real.exp (2 * Real.pi * s) * (1 + n 2) +
          Real.exp (-(2 * Real.pi * s)) * (1 - n 2)) / 2 := by
    simp [breathingCausalCone, futureRay, loxodromicFlow, P1, P2, P0, J3,
      Matrix.mulVec, dotProduct, Fin.sum_univ_four]
    ring
  have himage :
      (breathingCausalCone s).mulVec (futureRay 1 n) =
        ![((Real.exp (2 * Real.pi * s) * (1 + n 2) +
              Real.exp (-(2 * Real.pi * s)) * (1 - n 2)) / 2),
          n 0, n 1,
          ((Real.exp (2 * Real.pi * s) * (1 + n 2) -
              Real.exp (-(2 * Real.pi * s)) * (1 - n 2)) / 2)] := by
    ext i
    fin_cases i <;>
      simp [breathingCausalCone, futureRay, loxodromicFlow, P1, P2, P0, J3,
        Matrix.mulVec, dotProduct, Fin.sum_univ_four] <;> ring
  have htime_pos : 0 < (breathingCausalCone s).mulVec (futureRay 1 n) 0 := by
    rw [htime]
    by_cases hzero : 1 + n 2 = 0
    · have hother : 0 < 1 - n 2 := by linarith
      have he : 0 < Real.exp (-(2 * Real.pi * s)) := Real.exp_pos _
      positivity
    · have hother : 0 < 1 + n 2 := lt_of_le_of_ne hplus (Ne.symm hzero)
      have he : 0 < Real.exp (2 * Real.pi * s) := Real.exp_pos _
      positivity
  have hscale : lorentzRadialFactor (breathingCausalCone s) n ≠ 0 :=
    (ne_of_gt htime_pos)
  have hunit := lorentz_mulVec_futureRay_eq_futureRay_radialFactor_direction
    (breathingCausalCone s) n hscale
  have hray : futureRay r n = r • futureRay 1 n := by
    simpa using futureRay_dilation r 1 n
  have hnull : intervalSq
      ((breathingCausalCone s).mulVec (futureRay 1 n) 0)
      ((breathingCausalCone s).mulVec (futureRay 1 n) 1)
      ((breathingCausalCone s).mulVec (futureRay 1 n) 2)
      ((breathingCausalCone s).mulVec (futureRay 1 n) 3) = 0 := by
    rw [himage]
    simp [intervalSq]
    have hexp : Real.exp (2 * Real.pi * s) * Real.exp (-(2 * Real.pi * s)) = 1 := by
      rw [← Real.exp_add]
      simp
    have hnorm2 : (n 0) ^ 2 + (n 1) ^ 2 + (n 2) ^ 2 = 1 := by
      have h := spatialPart_norm_sq (futureRay 1 n)
      rw [futureRay_spatialPart] at h
      have hsq : ‖(1 : ℝ) • n‖ ^ 2 = 1 := by
        simp [hn]
      rw [hsq] at h
      simpa [futureRay, add_assoc] using h.symm
    nlinarith [hnorm2, hexp]
  have hspnorm : ‖spatialPart ((breathingCausalCone s).mulVec
      (futureRay 1 n))‖ = (breathingCausalCone s).mulVec
        (futureRay 1 n) 0 := by
    have hnormsq := intervalSq_eq_time_sq_sub_spatial_norm_sq
      ((breathingCausalCone s).mulVec (futureRay 1 n))
    rw [hnull] at hnormsq
    nlinarith [norm_nonneg (spatialPart ((breathingCausalCone s).mulVec
      (futureRay 1 n))), htime_pos]
  refine ⟨?_, ?_, ?_⟩
  · simpa [lorentzRadialFactor] using htime_pos
  · rw [hray, Matrix.mulVec_smul, hunit]
    ext i
    fin_cases i <;> simp [futureRay, Pi.smul_apply] <;> ring
  · rw [lorentzDirection, norm_smul, Real.norm_eq_abs,
      abs_of_pos (one_div_pos.mpr htime_pos), hspnorm]
    field_simp

/-- The canonical breathing boost preserves the punctured future null cone.
This is the direct carrier-level consequence of its action on unit future
null rays. -/
theorem canonical_breathing_preserves_futureNull
    (s : ℝ) {v : Fin 4 → ℝ} (hv : FutureNull v) :
    FutureNull ((breathingCausalCone s).mulVec v) := by
  have hpolar := futureNull_eq_futureRay hv
  rw [hpolar]
  obtain ⟨hfactor, hray, hunit⟩ :=
    canonical_breathing_transports_unit_future_ray s (v 0)
      (futureNullDirection v) (futureNullDirection_norm hv)
  rw [hray]
  exact ⟨mul_pos hfactor hv.1,
    futureRay_intervalSq _ _ hunit⟩

/-- In the actual positive-radius/unit-direction polar coordinates, the
breathing boost acts by its Lorentz radial factor and induced celestial map.
This identifies the action on the punctured `(1,3)` null cone, without
asserting uniform radial dilation or an entropy interpretation. -/
theorem canonical_breathing_polar_action
    (s : ℝ) (v : {x : Fin 4 → ℝ // FutureNull x}) :
    futureNullPolarEquiv
        ⟨(breathingCausalCone s).mulVec v.1,
          canonical_breathing_preserves_futureNull s v.2⟩ =
      (⟨lorentzRadialFactor (breathingCausalCone s)
            (futureNullDirection v.1) * v.1 0,
          mul_pos
            (canonical_breathing_transports_unit_future_ray s (v.1 0)
              (futureNullDirection v.1) (futureNullDirection_norm v.2)).1
            v.2.1⟩,
        ⟨lorentzDirection (breathingCausalCone s)
            (futureNullDirection v.1),
          (canonical_breathing_transports_unit_future_ray s (v.1 0)
            (futureNullDirection v.1) (futureNullDirection_norm v.2)).2.2⟩) := by
  have hdecomp : v.1 = futureRay (v.1 0) (futureNullDirection v.1) :=
    futureNull_eq_futureRay v.2
  obtain ⟨hfactor, hray, hunit⟩ :=
    canonical_breathing_transports_unit_future_ray s (v.1 0)
      (futureNullDirection v.1) (futureNullDirection_norm v.2)
  have himage : (breathingCausalCone s).mulVec v.1 =
      futureRay (lorentzRadialFactor (breathingCausalCone s)
          (futureNullDirection v.1) * v.1 0)
        (lorentzDirection (breathingCausalCone s) (futureNullDirection v.1)) := by
    calc
      (breathingCausalCone s).mulVec v.1 =
          (breathingCausalCone s).mulVec
            (futureRay (v.1 0) (futureNullDirection v.1)) :=
        congrArg ((breathingCausalCone s).mulVec) hdecomp
      _ = futureRay
          (lorentzRadialFactor (breathingCausalCone s)
            (futureNullDirection v.1) * v.1 0)
          (lorentzDirection (breathingCausalCone s) (futureNullDirection v.1)) := hray
  apply Prod.ext
  · apply Subtype.ext
    change ((breathingCausalCone s).mulVec v.1) 0 =
      lorentzRadialFactor (breathingCausalCone s)
        (futureNullDirection v.1) * v.1 0
    rw [himage]
    rfl
  · apply Subtype.ext
    change futureNullDirection ((breathingCausalCone s).mulVec v.1) =
      lorentzDirection (breathingCausalCone s) (futureNullDirection v.1)
    rw [himage]
    exact futureNullDirection_futureRay (mul_pos hfactor v.2.1) _

/-- The source-dependency graph records the proved action on the punctured
future-null polar carrier, including preservation, positive radial factor,
and the induced sphere direction. -/
theorem canonicalBreathing_precedes_futureNullPolarAction :
    Artifact.canonicalBreathingFlow ≤ Artifact.breathingFutureNullPolarAction :=
  Reach.edge (.breathing_to_futureNullPolarAction
    (fun s v => canonical_breathing_preserves_futureNull s v.2)
    (fun s v =>
      (canonical_breathing_transports_unit_future_ray s (v.1 0)
        (futureNullDirection v.1) (futureNullDirection_norm v.2)).1)
    (fun s v =>
      (canonical_breathing_transports_unit_future_ray s (v.1 0)
        (futureNullDirection v.1) (futureNullDirection_norm v.2)).2.2)
    canonical_breathing_polar_action)

/-- Normalized celestial directions obey the breathing-flow composition law.
The order reflects column-vector action: the `s₂` boost acts first, then the
`s₁` boost. -/
theorem canonical_breathing_direction_add
    (s₁ s₂ : ℝ) (n : EuclideanSpace ℝ (Fin 3)) (hn : ‖n‖ = 1) :
    lorentzDirection (breathingCausalCone (s₁ + s₂)) n =
      lorentzDirection (breathingCausalCone s₁)
        (lorentzDirection (breathingCausalCone s₂) n) := by
  have h₂ := canonical_breathing_transports_unit_future_ray s₂ 1 n hn
  have h₁ := canonical_breathing_transports_unit_future_ray s₁ 1 n hn
  have h₁' := canonical_breathing_transports_unit_future_ray s₁ 1
    (lorentzDirection (breathingCausalCone s₂) n) h₂.2.2
  have hcomp := lorentzDirection_mul (breathingCausalCone s₂)
    (breathingCausalCone s₁) n (ne_of_gt h₂.1) (ne_of_gt h₁'.1)
  simpa [InfoGeometry.Canonical.ArchetypeCausalPoset.breathingCone_add] using hcomp

/-- The unit celestial-direction carrier for the concrete `(1,3)` ray model. -/
def CelestialUnitDirection :=
  {n : EuclideanSpace ℝ (Fin 3) // ‖n‖ = 1}

/-- The normalized action induced on the unit celestial sphere by the
four-vector breathing Lorentz transformation. -/
noncomputable def breathingCelestialAction (s : ℝ) (n : CelestialUnitDirection) :
    CelestialUnitDirection :=
  ⟨lorentzDirection (breathingCausalCone s) n.1,
    (canonical_breathing_transports_unit_future_ray s 1 n.1 n.2).2.2⟩

/-- At zero flow parameter the induced sphere map is the identity. -/
theorem breathingCelestialAction_zero (n : CelestialUnitDirection) :
    breathingCelestialAction 0 n = n := by
  apply Subtype.ext
  change lorentzDirection (breathingCausalCone 0) n.1 = n.1
  have hsp : spatialPart (futureRay 1 n.1) = n.1 := by
    apply PiLp.ext
    intro i
    fin_cases i <;> simp [spatialPart, futureRay]
  rw [breathingCone_zero]
  unfold lorentzDirection
  rw [Matrix.one_mulVec, hsp]
  rw [show futureRay 1 n.1 0 = 1 by simp [futureRay]]
  simp

/-- The normalized celestial maps form a left action of additive breathing
parameters, with the rightmost transformation acting first. -/
theorem breathingCelestialAction_add (s₁ s₂ : ℝ)
    (n : CelestialUnitDirection) :
    breathingCelestialAction (s₁ + s₂) n =
      breathingCelestialAction s₁ (breathingCelestialAction s₂ n) := by
  apply Subtype.ext
  exact canonical_breathing_direction_add s₁ s₂ n.1 n.2

/-- The two axial directions are fixed by every breathing boost. -/
theorem breathingCelestialAction_fixes_axis_poles (s : ℝ) :
    breathingCelestialAction s
        ⟨euclideanDirection infinityPuncture,
          euclideanDirection_norm infinityPuncture⟩ =
      ⟨euclideanDirection infinityPuncture,
        euclideanDirection_norm infinityPuncture⟩ ∧
    breathingCelestialAction s
        ⟨euclideanDirection zeroPuncture,
          euclideanDirection_norm zeroPuncture⟩ =
      ⟨euclideanDirection zeroPuncture,
        euclideanDirection_norm zeroPuncture⟩ := by
  constructor
  · apply Subtype.ext
    have h := canonical_breathing_scales_north_null_ray 1 s
    have hsp := congrArg spatialPart h
    have ht := congrFun h 0
    change (1 / (breathingCausalCone s).mulVec
      (futureRay 1 (euclideanDirection infinityPuncture)) 0) •
        spatialPart ((breathingCausalCone s).mulVec
          (futureRay 1 (euclideanDirection infinityPuncture))) =
      euclideanDirection infinityPuncture
    rw [hsp, futureRay_spatialPart, ht]
    simp [euclideanDirection, infinityPuncture, futureRay]
  · apply Subtype.ext
    have hsouth : (breathingCausalCone s).mulVec
        (futureRay 1 (euclideanDirection zeroPuncture)) =
        futureRay (Real.exp (-(2 * Real.pi * s)) * 1)
          (euclideanDirection zeroPuncture) := by
      ext i
      fin_cases i <;>
        simp [breathingCausalCone, futureRay, euclideanDirection, zeroPuncture,
          loxodromicFlow, P1, P2, P0, J3, Matrix.mulVec] <;> ring
    have hsp := congrArg spatialPart hsouth
    have ht := congrFun hsouth 0
    change (1 / (breathingCausalCone s).mulVec
      (futureRay 1 (euclideanDirection zeroPuncture)) 0) •
        spatialPart ((breathingCausalCone s).mulVec
          (futureRay 1 (euclideanDirection zeroPuncture))) =
      euclideanDirection zeroPuncture
    rw [hsp, futureRay_spatialPart, ht]
    simp [euclideanDirection, zeroPuncture, futureRay]

/-- For a nonzero breathing parameter, the fixed points of the induced action
on the projective celestial sphere are exactly the two axial null directions.
This is the fixed-point classification of the Lorentz boost action; it does
not identify the sphere action with uniform radial scaling. -/
theorem breathingCelestialAction_fixed_iff_axis_pole (s : ℝ) (hs : s ≠ 0)
    (n : CelestialUnitDirection) :
    breathingCelestialAction s n = n ↔
      n = ⟨euclideanDirection infinityPuncture,
        euclideanDirection_norm infinityPuncture⟩ ∨
      n = ⟨euclideanDirection zeroPuncture,
        euclideanDirection_norm zeroPuncture⟩ := by
  constructor
  · intro hfix
    have hdir : lorentzDirection (breathingCausalCone s) n.1 = n.1 :=
      congrArg Subtype.val hfix
    obtain ⟨hradial, hray, _⟩ :=
      canonical_breathing_transports_unit_future_ray s 1 n.1 n.2
    have hplus := congrArg (fun x : Fin 4 → ℝ => x 0 + x 3) hray
    have hminus := congrArg (fun x : Fin 4 → ℝ => x 0 - x 3) hray
    have hplusL : (breathingCausalCone s).mulVec (futureRay 1 n.1) 0 +
        (breathingCausalCone s).mulVec (futureRay 1 n.1) 3 =
        Real.exp (2 * Real.pi * s) * (1 + n.1 2) := by
      simp [breathingCausalCone, futureRay, loxodromicFlow, P1, P2, P0, J3,
        Matrix.mulVec, dotProduct, Fin.sum_univ_four]
      ring
    have hminusL : (breathingCausalCone s).mulVec (futureRay 1 n.1) 0 -
        (breathingCausalCone s).mulVec (futureRay 1 n.1) 3 =
        Real.exp (-(2 * Real.pi * s)) * (1 - n.1 2) := by
      simp [breathingCausalCone, futureRay, loxodromicFlow, P1, P2, P0, J3,
        Matrix.mulVec, dotProduct, Fin.sum_univ_four]
      ring
    have hplusR : futureRay
        (lorentzRadialFactor (breathingCausalCone s) n.1 * 1)
        (lorentzDirection (breathingCausalCone s) n.1) 0 + futureRay
        (lorentzRadialFactor (breathingCausalCone s) n.1 * 1)
        (lorentzDirection (breathingCausalCone s) n.1) 3 =
        lorentzRadialFactor (breathingCausalCone s) n.1 * (1 + n.1 2) := by
      simp [futureRay, hdir]
      ring
    have hminusR : futureRay
        (lorentzRadialFactor (breathingCausalCone s) n.1 * 1)
        (lorentzDirection (breathingCausalCone s) n.1) 0 - futureRay
        (lorentzRadialFactor (breathingCausalCone s) n.1 * 1)
        (lorentzDirection (breathingCausalCone s) n.1) 3 =
        lorentzRadialFactor (breathingCausalCone s) n.1 * (1 - n.1 2) := by
      simp [futureRay, hdir]
      ring
    have hplus_exp : Real.exp (2 * Real.pi * s) * (1 + n.1 2) =
        lorentzRadialFactor (breathingCausalCone s) n.1 * (1 + n.1 2) := by
      rw [hplusL] at hplus
      rw [hplusR] at hplus
      exact hplus
    have hminus_exp : Real.exp (-(2 * Real.pi * s)) * (1 - n.1 2) =
        lorentzRadialFactor (breathingCausalCone s) n.1 * (1 - n.1 2) := by
      rw [hminusL] at hminus
      rw [hminusR] at hminus
      exact hminus
    have hnorm2 : (n.1 0) ^ 2 + (n.1 1) ^ 2 + (n.1 2) ^ 2 = 1 := by
      have h := spatialPart_norm_sq (futureRay 1 n.1)
      rw [futureRay_spatialPart] at h
      have hsq : ‖(1 : ℝ) • n.1‖ ^ 2 = 1 := by simp [n.2]
      rw [hsq] at h
      simpa [futureRay, add_assoc] using h.symm
    rcases eq_or_ne (n.1 2) 1 with hz | hz
    · left
      have hx0 : n.1 0 = 0 := by nlinarith [sq_nonneg (n.1 0), sq_nonneg (n.1 1)]
      have hx1 : n.1 1 = 0 := by nlinarith [sq_nonneg (n.1 0), sq_nonneg (n.1 1)]
      apply Subtype.ext
      apply PiLp.ext
      intro i
      fin_cases i <;> simp [euclideanDirection, infinityPuncture, hx0, hx1, hz]
    · have hzSouth : n.1 2 = -1 := by
        by_contra hnotSouth
        have hplus_ne : 1 + n.1 2 ≠ 0 := by
          intro heq
          apply hnotSouth
          linarith
        have hminus_ne : 1 - n.1 2 ≠ 0 := by
          intro heq
          apply hz
          linarith
        have hleft : Real.exp (2 * Real.pi * s) =
            lorentzRadialFactor (breathingCausalCone s) n.1 :=
          (mul_right_cancel₀ hplus_ne (by linarith [hplus_exp])).symm
        have hright : Real.exp (-(2 * Real.pi * s)) =
            lorentzRadialFactor (breathingCausalCone s) n.1 :=
          (mul_right_cancel₀ hminus_ne (by linarith [hminus_exp])).symm
        have heq : Real.exp (2 * Real.pi * s) = Real.exp (-(2 * Real.pi * s)) :=
          hleft.trans hright.symm
        have harg := Real.exp_injective heq
        have hpi : (2 * Real.pi : ℝ) ≠ 0 := by positivity
        have hprod : (4 * Real.pi) * s = 0 := by nlinarith
        have hs0 : s = 0 := (mul_eq_zero.mp hprod).resolve_left (by nlinarith [Real.pi_pos])
        exact hs hs0
      right
      have hx0 : n.1 0 = 0 := by nlinarith [sq_nonneg (n.1 0), sq_nonneg (n.1 1)]
      have hx1 : n.1 1 = 0 := by nlinarith [sq_nonneg (n.1 0), sq_nonneg (n.1 1)]
      apply Subtype.ext
      apply PiLp.ext
      intro i
      fin_cases i <;> simp [euclideanDirection, zeroPuncture, hx0, hx1, hzSouth]
  · rintro (hNorth | hSouth)
    · exact hNorth ▸ (breathingCelestialAction_fixes_axis_poles s).1
    · exact hSouth ▸ (breathingCelestialAction_fixes_axis_poles s).2

/-- Carrier-level version of the fixed-point classification, stated directly
for unit Euclidean directions and the existing normalized Lorentz action. -/
theorem canonicalBreathing_direction_fixed_iff_axis
    (s : ℝ) (hs : s ≠ 0) (n : EuclideanSpace ℝ (Fin 3)) (hn : ‖n‖ = 1) :
    lorentzDirection (breathingCausalCone s) n = n ↔
      n = euclideanDirection infinityPuncture ∨
      n = euclideanDirection zeroPuncture := by
  let q : CelestialUnitDirection := ⟨n, hn⟩
  constructor
  · intro h
    have hq : breathingCelestialAction s q = q := by
      apply Subtype.ext
      exact h
    have hp := (breathingCelestialAction_fixed_iff_axis_pole s hs q).1 hq
    rcases hp with hp | hp
    · left
      exact congrArg Subtype.val hp
    · right
      exact congrArg Subtype.val hp
  · rintro (hNorth | hSouth)
    · have hq : q = ⟨euclideanDirection infinityPuncture,
          euclideanDirection_norm infinityPuncture⟩ := by
        apply Subtype.ext
        exact hNorth
      have hfix := (breathingCelestialAction_fixed_iff_axis_pole s hs q).2
        (Or.inl hq)
      exact congrArg Subtype.val hfix
    · have hq : q = ⟨euclideanDirection zeroPuncture,
          euclideanDirection_norm zeroPuncture⟩ := by
        apply Subtype.ext
        exact hSouth
      have hfix := (breathingCelestialAction_fixed_iff_axis_pole s hs q).2
        (Or.inr hq)
      exact congrArg Subtype.val hfix

/-- The projective celestial action has exactly the two axial fixed points at
each nonzero boost parameter. -/
theorem canonicalBreathing_precedes_celestialFixedPoints :
    Artifact.breathingFutureNullPolarAction ≤ Artifact.breathingCelestialFixedPoints :=
  Reach.edge (.breathing_to_celestialFixedPoints
    (fun s hs n hn => canonicalBreathing_direction_fixed_iff_axis s hs n hn))

/-- Transport the normalized Lorentz action across the positive-ray quotient
equivalence. This gives an action on the projective celestial carrier itself,
not only on a chosen unit-sphere model. -/
def unitSphere_to_celestialUnitDirection
    (n : {n : EuclideanSpace ℝ (Fin 3) // ‖n‖ = 1}) : CelestialUnitDirection :=
  ⟨n.1, n.2⟩

/-- Forget the local carrier alias when returning to the generic quotient
equivalence's sphere type. -/
def celestialUnitDirection_to_unitSphere
    (n : CelestialUnitDirection) :
    {n : EuclideanSpace ℝ (Fin 3) // ‖n‖ = 1} :=
  ⟨n.1, n.2⟩

noncomputable def breathingProjectiveRayAction (s : ℝ)
    (q : Quotient InfoGeometry.Geometry.RealMinkowskiCausalOrder.futureNullPositiveRaySetoid) :
    Quotient InfoGeometry.Geometry.RealMinkowskiCausalOrder.futureNullPositiveRaySetoid :=
  InfoGeometry.Geometry.RealMinkowskiCausalOrder.futureCelestialRayEquivUnitSphere.symm
    (celestialUnitDirection_to_unitSphere
      (breathingCelestialAction s
        (unitSphere_to_celestialUnitDirection
          (InfoGeometry.Geometry.RealMinkowskiCausalOrder.futureCelestialRayEquivUnitSphere q))))

/-- The projective celestial action is the identity at zero parameter. -/
theorem breathingProjectiveRayAction_zero
    (q : Quotient InfoGeometry.Geometry.RealMinkowskiCausalOrder.futureNullPositiveRaySetoid) :
    breathingProjectiveRayAction 0 q = q := by
  unfold breathingProjectiveRayAction
  let n : CelestialUnitDirection :=
    unitSphere_to_celestialUnitDirection
      (InfoGeometry.Geometry.RealMinkowskiCausalOrder.futureCelestialRayEquivUnitSphere q)
  change InfoGeometry.Geometry.RealMinkowskiCausalOrder.futureCelestialRayEquivUnitSphere.symm
    (celestialUnitDirection_to_unitSphere (breathingCelestialAction 0 n)) = q
  rw [breathingCelestialAction_zero n]
  exact InfoGeometry.Geometry.RealMinkowskiCausalOrder.futureCelestialRayEquivUnitSphere.symm_apply_apply q

/-- The transported projective celestial maps compose according to addition of
breathing parameters. -/
theorem breathingProjectiveRayAction_add (s₁ s₂ : ℝ)
    (q : Quotient InfoGeometry.Geometry.RealMinkowskiCausalOrder.futureNullPositiveRaySetoid) :
    breathingProjectiveRayAction (s₁ + s₂) q =
      breathingProjectiveRayAction s₁ (breathingProjectiveRayAction s₂ q) := by
  unfold breathingProjectiveRayAction
  rw [InfoGeometry.Geometry.RealMinkowskiCausalOrder.futureCelestialRayEquivUnitSphere.apply_symm_apply]
  apply congrArg InfoGeometry.Geometry.RealMinkowskiCausalOrder.futureCelestialRayEquivUnitSphere.symm
  apply Subtype.ext
  exact congrArg Subtype.val (breathingCelestialAction_add s₁ s₂
    (unitSphere_to_celestialUnitDirection
      (InfoGeometry.Geometry.RealMinkowskiCausalOrder.futureCelestialRayEquivUnitSphere q)))

/-- The projective quotient action is intertwined with the normalized Lorentz
action on the unit-sphere model by the canonical ray/sphere equivalence. -/
theorem breathingProjectiveRayAction_intertwines_sphere (s : ℝ)
    (q : Quotient InfoGeometry.Geometry.RealMinkowskiCausalOrder.futureNullPositiveRaySetoid) :
    InfoGeometry.Geometry.RealMinkowskiCausalOrder.futureCelestialRayEquivUnitSphere
        (breathingProjectiveRayAction s q) =
      celestialUnitDirection_to_unitSphere
        (breathingCelestialAction s
          (unitSphere_to_celestialUnitDirection
            (InfoGeometry.Geometry.RealMinkowskiCausalOrder.futureCelestialRayEquivUnitSphere q))) := by
  simp [breathingProjectiveRayAction]

/-- The normalized integer winding readout acts on positive null rays by the
corresponding discrete breathing boost, and the sampled actions compose under
addition of winding indices. This is an algebraic representation statement;
it does not identify the winding index with physical time. -/
theorem normalizedApex_projectiveRayAction_add (m n : ℤ)
    (q : Quotient InfoGeometry.Geometry.RealMinkowskiCausalOrder.futureNullPositiveRaySetoid) :
    breathingProjectiveRayAction
        (InfoGeometry.Canonical.BreathingConeApexReadout.normalizedBreathingParameter
          (m + n)) q =
      breathingProjectiveRayAction
        (InfoGeometry.Canonical.BreathingConeApexReadout.normalizedBreathingParameter m)
        (breathingProjectiveRayAction
          (InfoGeometry.Canonical.BreathingConeApexReadout.normalizedBreathingParameter n)
          q) := by
  rw [InfoGeometry.Canonical.BreathingConeApexReadout.normalizedBreathingParameter_eq,
    InfoGeometry.Canonical.BreathingConeApexReadout.normalizedBreathingParameter_eq,
    InfoGeometry.Canonical.BreathingConeApexReadout.normalizedBreathingParameter_eq,
    Int.cast_add]
  exact breathingProjectiveRayAction_add (m : ℝ) (n : ℝ) q

/-- The actual pole-winding phase therefore selects exactly the integer-sampled
projective breathing action after the stated `2π` normalization. This is a
carrier-level algebraic bridge, not a physical winding-time theorem. -/
theorem poleWinding_projectiveRayAction (R : ℝ) (hR : 0 < R) (n : ℤ)
    (q : Quotient InfoGeometry.Geometry.RealMinkowskiCausalOrder.futureNullPositiveRaySetoid) :
    breathingProjectiveRayAction ((poleWinding R hR n).im / (2 * Real.pi)) q =
      breathingProjectiveRayAction (n : ℝ) q := by
  rw [poleWinding_normalized_parameter R hR n]

/-- The logarithmic radius of that actual breathing-flow ray advances by the
flow parameter multiplied by `2π`. -/
theorem breathing_radial_log_scale {r₀ r s : ℝ}
    (hr₀ : 0 < r₀) (hr : 0 < r) :
    radialLogCoordinate r₀ (Real.exp (2 * Real.pi * s) * r) =
      radialLogCoordinate r₀ r + 2 * Real.pi * s := by
  rw [radialLog_dilation_additive hr₀ hr (Real.exp_pos _), Real.log_exp]

/-- The continuous radial breathing parameter has an exact representation by
the repository's unipotent shear: composing two positive radial dilations
adds their logarithmic parameters, and `monodromy` represents that addition
multiplicatively. This is a representation of positive scale changes; it does
not identify them with the separate integer-valued apex winding. -/
theorem breathingRadialLog_to_shearRepresentation {r₀ r : ℝ}
    (hr₀ : 0 < r₀) (hr : 0 < r) (s : ℝ) :
    monodromy (radialLogCoordinate r₀
      (Real.exp (2 * Real.pi * s) * r)) =
      monodromy (radialLogCoordinate r₀ r) * monodromy (2 * Real.pi * s) := by
  rw [breathing_radial_log_scale hr₀ hr]
  rw [← monodromy_mul]

theorem celestialNorthRay_precedes_canonicalBreathing :
    Artifact.celestialProjectiveDirections ≤ Artifact.canonicalBreathingFlow :=
  Reach.edge (.celestialNorthRay_to_breathingFlow (fun r s =>
    canonical_breathing_scales_north_null_ray r s))

theorem canonicalBreathing_precedes_breathingRadialLog :
    Artifact.canonicalBreathingFlow ≤ Artifact.breathingRadialLog :=
  Reach.edge (.breathing_to_radialLog (fun hr₀ hr =>
    breathing_radial_log_scale hr₀ hr))

/-- Positive radial breathing is represented multiplicatively in the existing
unipotent shear carrier. This does not identify the shear parameter with an
apex winding integer. -/
theorem breathingRadialLog_precedes_shearRepresentation :
    Artifact.breathingRadialLog ≤ Artifact.breathingRadialShearRepresentation :=
  Reach.edge (.radialLog_to_shearRepresentation (fun hr₀ hr s =>
    breathingRadialLog_to_shearRepresentation hr₀ hr s))

theorem canonicalBreathing_precedes_allDirectionFutureRayTransport :
    Reach Artifact.canonicalBreathingFlow Artifact.allDirectionFutureRayTransport :=
  Reach.edge (.breathing_to_allDirectionFutureRays
    ⟨(fun s r n hn => canonical_breathing_transports_unit_future_ray s r n hn),
      (fun s₁ s₂ n hn => canonical_breathing_direction_add s₁ s₂ n hn)⟩)

theorem apexMonodromy_precedes_quantizedTimeStep :
    Artifact.apexLogMonodromy ≤ Artifact.quantizedBreathingTimeStep :=
  Reach.edge (.apexWinding_to_quantizedTime (fun R hR n => by
    rw [causal_cone_apex_winding_monodromy R hR n,
      apexWinding_imaginary_time_step]))

/-- Normalizing the integer winding readout by `2π` gives an exact discrete
subgroup of the breathing matrix group. This edge records only the algebraic
restriction map; the separate physical-time identification remains open. -/
theorem apexMonodromy_precedes_normalizedBreathingRestriction :
    Artifact.apexLogMonodromy ≤ Artifact.normalizedApexBreathingRestriction :=
  Reach.edge (.normalizedApexIndex_to_breathingRestriction
    ⟨InfoGeometry.Canonical.BreathingConeApexReadout.normalizedBreathingParameter_eq,
      InfoGeometry.Canonical.BreathingConeApexReadout.breathingCone_normalizedApexIndex_add⟩)

theorem apexMonodromy_precedes_integerIndex :
    Artifact.apexLogMonodromy ≤ Artifact.monodromyIntegerIndex :=
  Reach.edge (.apexWinding_to_integerIndex discrete_quantized_time_loop)

theorem monodromyIndex_precedes_topElement :
    Artifact.monodromyIntegerIndex ≤ Artifact.monodromyTopElement :=
  Reach.edge (.monodromyIndex_to_top (fun n => WithTop.coe_lt_top n))

theorem breathingScreen_precedes_screenTruncation :
    Artifact.breathingFixedScreen ≤ Artifact.screenBitTruncation :=
  Reach.edge (.fixedScreen_to_bitTruncation
    (fun k {_} hv =>
      InfoGeometry.Canonical.BreathingConeApexReadout.truncBitVec_mem_range_P0 k hv))

theorem screenTruncation_precedes_intertwining :
    Artifact.screenBitTruncation ≤ Artifact.screenTruncationIntertwining :=
  Reach.edge (.screenTruncation_intertwines
    (fun s k {_} hv =>
      InfoGeometry.Canonical.BreathingConeApexReadout.truncBitVec_intertwine_screen s k hv))

/-- The four-dimensional floor readout obeys an explicit all-vectors error
bound under the breathing matrix, with constant `1 + matrixAbsMass(B(s))`. -/
theorem screenTruncation_precedes_globalBreathingErrorBound :
    Artifact.screenBitTruncation ≤ Artifact.globalBreathingReadoutErrorBound :=
  Reach.edge (.screenTruncation_to_globalErrorBound (fun s k v =>
    InfoGeometry.Canonical.BreathingConeApexReadout.truncBitVec_matrix_intertwining_error
      k (breathingCausalCone s) v))

/-- Finer floor readouts retain every coarser quantized prefix. This is a
finite dyadic-bin statement, without assigning an encoding-dependent meaning
to abstract real-number MSBs. -/
theorem screenTruncation_precedes_dyadicPrefixRetention :
    Artifact.screenBitTruncation ≤ Artifact.dyadicPrefixRetention :=
  Reach.edge (.dyadicReadout_to_prefixRetention
    ⟨(fun j k hjk v =>
      InfoGeometry.Canonical.BreathingConeApexReadout.truncBitVec_prefix_retained
        j k hjk v),
      (fun j k hjk x =>
        InfoGeometry.Canonical.BreathingConeApexReadout.dyadicBinIndex_coarse_prefix
          j k hjk x)⟩)

theorem canonical_breathing_flow_precedes_fixed_screen :
    Artifact.canonicalBreathingFlow ≤ Artifact.breathingFixedScreen :=
  Reach.edge (.breathing_to_fixedScreen (fun _ => breathingCone_fixed_iff_screen))

/-- Finite real-matrix state stabilizers are identified with orthogonal
centralizers of the Gibbs density.  This lane asserts no general von Neumann
quotient or topology. -/
theorem finiteGibbs_precedes_stabilizer :
    Artifact.finiteGibbsFunctional ≤ Artifact.finiteGibbsStabilizer :=
  Reach.edge (.finiteGibbs_to_stabilizer
    (fun U K => InfoGeometry.Thermo.RealMatrixGibbsOrbit.expectation_unitary_stabilizer_iff U K))

/-- The finite radial contraction supplies an explicit orbit-separation
invariant (trace-square purity) in its own real-matrix state lane. -/
theorem finiteGibbs_radialMix_leaves_orbit :
    Artifact.finiteGibbsFunctional ≤ Artifact.radialMixOrbitSeparation :=
  Reach.edge (.radialMix_leaves_unitaryOrbit (fun U hn r ρ htr hsym hne hr₀ hr₁ =>
    InfoGeometry.Thermo.RealDensityRadialFlow.radialMix_ne_unitary_conjugate
      U hn r ρ htr hsym hne hr₀ hr₁))

/-- Componentwise dyadic truncation at a fixed resolution does not commute
with the continuous breathing flow. This counterexample does not rule out a
separately defined MSB-retention theorem with a scale-aware observation map. -/
theorem dyadicReadout_precedes_fixedResolutionObstruction :
    Artifact.componentwiseDyadicReadout ≤ Artifact.fixedResolutionBreathingObstruction :=
  Reach.edge (.dyadicReadout_to_fixedResolutionObstruction
    InfoGeometry.Synthesis.DyadicReadoutBreathingObstruction.dyadicTruncate4_not_intertwines_breathing)

/-- In the split-signature `SplitSpacetime22` carrier, the loxodromic flow
preserves its quadratic norm and hence its null cone. This branch is not
identified with the four-vector breathing flow. -/
theorem splitTwistor_preserves_null_cone (b ω τ : ℝ) (x : SplitSpacetime22 ℝ) :
    spacetimeNorm (loxodromicSpacetimeFlow b ω τ x) = spacetimeNorm x ∧
      (spacetimeNorm (loxodromicSpacetimeFlow b ω τ x) = 0 ↔
        spacetimeNorm x = 0) := by
  exact ⟨spacetimeNorm_loxodromicSpacetimeFlow b ω τ x,
    isOnNullCone_loxodromicSpacetimeFlow_iff b ω τ x⟩

theorem splitTwistor_precedes_nullConePreservation :
    Artifact.splitTwistorLoxodromic ≤ Artifact.splitTwistorNullConePreservation :=
  Reach.edge (.splitTwistor_to_nullConePreservation splitTwistor_preserves_null_cone)

/-- The scalar entropic stationarity owner supplies a unique positive solution
for each positive coefficient and real datum. This is a scalar optimization
fact, not an entropy-leaf identification with the breathing screen. -/
theorem entropicProx_has_unique_positive_solution {a : ℝ} (ha : 0 < a) (d : ℝ) :
    ∃! ν : ℝ, InfoGeometry.Canonical.FMDPDHGStepTheorems.entropyProxEquation a d ν :=
  existsUnique_entropyProxEquation ha d

theorem entropicProx_precedes_lambertWCharacterization
    {τ β d ν : ℝ} (hτ : 0 < τ) (hβ : 0 < β) (hν : 0 < ν) :
    InfoGeometry.Canonical.FMDPDHGStepTheorems.entropyProxEquation
      (τ / β) d ν ↔
      ((β / τ) * ν) * Real.exp ((β / τ) * ν) =
        (β / τ) * Real.exp ((β / τ) * d - 1) :=
  entropyProxEquation_iff_lambertW hτ hβ hν

theorem entropicProx_precedes_uniquePositiveSolution {a : ℝ} (ha : 0 < a) (d : ℝ) :
    ∃! ν : ℝ, InfoGeometry.Canonical.FMDPDHGStepTheorems.entropyProxEquation a d ν :=
  entropicProx_has_unique_positive_solution ha d

/-- Source-backed zeta route, restricted to the logarithmic-derivative identity
in its convergence half-plane. -/
theorem vonMangoldt_precedes_zetaLogDerivative :
    Artifact.vonMangoldtDirichletSeries ≤ Artifact.zetaLogDerivative :=
  Reach.edge (.vonMangoldt_to_zetaLogDerivative
    InfoGeometry.Arithmetic.ActualRiemannZetaVonMangoldtBridge.vonMangoldt_LSeries_eq_actualRiemannZetaLogDerivative)

/-- Conditional RH route: square-root Mertens cancellation remains a premise. -/
theorem mertensCancellation_precedes_RH :
    Artifact.mertensSquareRootCancellation ≤ Artifact.riemannHypothesis :=
  Reach.edge (.mertens_to_rh
    InfoGeometry.Arithmetic.MertensMellinRiemannHypothesis.riemannHypothesis_of_mertensSquareRootCancellation)

/-- Equivalent half-plane route: this does not prove its nonvanishing premise. -/
theorem rightHalfPlaneNonvanishing_precedes_RH :
    Artifact.rightHalfPlaneNonvanishing ≤ Artifact.riemannHypothesis :=
  Reach.edge (.rightHalfPlane_to_rh
    InfoGeometry.Arithmetic.RiemannHypothesisHalfPlaneReduction.riemannHypothesis_of_rightHalfPlane)

/-- The individual complex-power summand is a primitive independent of the
explicit-formula packet: its algebraic amplitude and phase identities hold
without an explicit-formula hypothesis. -/
theorem complexPowerTerm_precedes_zeroPowerTermAmplitude :
    Artifact.complexPowerTerm ≤ Artifact.zeroPowerTermAmplitude :=
  Reach.edge (.zeroPowerTerm_to_zeroPowerAmplitude
    (fun hx ρ =>
      InfoGeometry.Arithmetic.PrimeZeroWaveAmplitude.zeroSum_summand_amplitude _ hx ρ))

/-- The same finite zero-power term factors into a real growth part and a
logarithmic oscillatory phase; this does not assert an explicit formula. -/
theorem complexPowerTerm_precedes_zeroPowerTermPhase :
    Artifact.complexPowerTerm ≤ Artifact.zeroPowerTermPhase :=
  Reach.edge (.zeroPowerTerm_to_zeroPowerPhase
    (fun hx ρ =>
      InfoGeometry.Arithmetic.PrimeZeroWaveAmplitude.complex_power_phase_factorization
        _ hx ρ))

/-- A finite collection of zero terms is controlled by the sum of their
individual amplitudes. No infinite-series convergence is asserted. -/
theorem zeroPowerAmplitude_precedes_finiteZeroSumEnvelope :
    Artifact.zeroPowerTermAmplitude ≤ Artifact.finiteZeroSumAmplitudeEnvelope :=
  Reach.edge (.zeroPowerAmplitude_to_finiteEnvelope
    (fun hx zeros =>
      InfoGeometry.Arithmetic.PrimeZeroWaveAmplitude.finite_zeroSum_amplitude_bound
        _ hx zeros))

/-- The actual finite height cutoff of nontrivial zeta zeros satisfies the
finite amplitude estimate. This records neither an infinite sum nor an
explicit formula. -/
theorem actualZeroCutoff_precedes_finiteZeroSumEnvelope :
    Artifact.actualZetaZeroHeightCutoff ≤ Artifact.finiteZeroSumAmplitudeEnvelope :=
  Reach.edge (.actualZeroCutoff_to_finiteEnvelope (fun hx =>
    InfoGeometry.Arithmetic.PrimeZeroWaveAmplitude.exists_nontrivial_zeta_zero_height_cutoff_amplitude_bound
      _ _ hx))

/-- Under RH, the actual finite height cutoff has a square-root real-wave
expansion. This is a finite identity and does not reconstruct the prime
staircase. -/
theorem riemannHypothesis_precedes_actualFiniteZeroWaveExpansion :
    Artifact.riemannHypothesis ≤ Artifact.conditionalActualFiniteZeroWaveExpansion :=
  Reach.edge (.rh_to_actualFiniteZeroWaveExpansion (fun hRH x T hx =>
    InfoGeometry.Arithmetic.PrimeZeroWaveAmplitude.exists_RH_actual_zero_height_cutoff_wave_expansion
      hRH x T hx))

/-- The finite prime-power scalar potential has its explicitly calculated sine
gradient. This records the actual finite cosine sum only, with no Guinand--Weil
or zero-detector conclusion. -/
theorem finitePrimePotential_precedes_gradientField :
    Artifact.finitePrimePowerWavePotential ≤ Artifact.finitePrimePowerWaveGradientField := by
  apply Reach.edge
  refine .finitePrimePotential_to_gradientField ?_
  intro κ cutoff t
  exact InfoGeometry.Dynamics.ActualZetaSouriauFlowBridge.finitePrimeWaveVectorField_eq_sineSeries
    κ cutoff t

/-- The constructed finite-potential gradient field is the flow of its
pointwise GENERIC system. -/
theorem finitePrimeGradient_precedes_metriplecticSystem :
    Artifact.finitePrimePowerWaveGradientField ≤
      Artifact.finitePrimePowerWaveMetriplecticSystem := by
  apply Reach.edge
  refine .finitePrimeGradient_to_metriplecticSystem ?_
  intro κ cutoff t
  exact InfoGeometry.Dynamics.ActualZetaSouriauFlowBridge.finitePrimeWavePotentialSystem_flow_eq_vectorField
    κ cutoff t

/-- On the convergence half-line, differentiating the actual log-partition
potential yields the existing zeta/Souriau vector field. -/
theorem zetaScalarPotential_precedes_actualGradientFlow :
    Artifact.zetaScalarPotential ≤ Artifact.actualZetaScalarGradientFlow :=
  Reach.edge (.potential_to_gradientFlow (fun hβ =>
    actualZetaPotentialGradientFlow_eq_souriauField hβ))

/-- The potential constructs a pointwise one-dimensional generic
metriplectic system whose flow is its negative-gradient field. -/
theorem zetaScalarPotential_precedes_pointwiseSystem :
    Artifact.zetaScalarPotential ≤ Artifact.zetaPotentialSystem :=
  Reach.edge (.potential_to_pointwiseSystem
    (fun {κ β} => actualZetaPotentialSystem_flow_eq_gradientField κ β))

/-- For `β > 1`, the generated system is the actual zeta-derived gradient
flow. -/
theorem pointwiseSystem_precedes_actualGradientFlow :
    Artifact.zetaPotentialSystem ≤ Artifact.actualZetaScalarGradientFlow :=
  Reach.edge (.pointwiseSystem_to_gradientFlow (fun hβ =>
    actualZetaPotentialSystem_flow_eq_actualZetaField hβ))

/-- The pointwise GENERIC instance has nonnegative entropy production from its
constructively nonnegative square mobility. -/
theorem pointwiseSystem_precedes_entropyRate :
    Artifact.zetaPotentialSystem ≤ Artifact.potentialSystemEntropyRate :=
  Reach.edge (.pointwiseSystem_to_entropyRate (fun κ β =>
    actualZetaPotentialSystem_entropy_rate_nonneg κ β))

/-- The von Mangoldt sign controls the potential gradient in the same
convergence half-line. -/
theorem vonMangoldt_precedes_nonnegativeGradientFlow :
    Artifact.vonMangoldtDirichletSeries ≤ Artifact.actualZetaScalarGradientFlow :=
  Reach.edge (.vonMangoldt_to_nonnegativeGradientFlow (fun hβ =>
    actualZetaPotentialGradientFlow_nonnegative hβ))

/-- Future-directed null agreement extends to the full null cone for the
repository's Minkowski quadratic form. -/
theorem futureNullCone_precedes_quadraticAgreement :
    Artifact.futureNullCone ≤ Artifact.futureNullQuadraticAgreement :=
  Reach.edge (.futureNull_to_allNullAgreement (fun A B hFuture =>
    agreement_on_future_null_implies_agreement_on_all_null A B hFuture))

/-- The existing finite-dimensional Jacobson theorem applies after the
future-null data has been extended to all null vectors. The result determines
the symmetric form only up to the Minkowski metric. -/
theorem quadraticAgreement_precedes_jacobsonProportionality :
    Artifact.futureNullQuadraticAgreement ≤ Artifact.jacobsonNullConeProportionality :=
  Reach.edge (.allNullAgreement_to_jacobson (fun A B hA hB hNull =>
    jacobson_null_cone_proportionality A B hA hB hNull))

/-- A future-null generator and its normalized time dual satisfy the exact
polynomial Weyl CCR. This is kinematic quantization on a polynomial module. -/
theorem futureNullCone_precedes_polynomialCCR :
    Artifact.futureNullCone ≤ Artifact.futureNullPolynomialCCR :=
  Reach.edge (.futureNull_to_polynomialCCR (fun k hk hbar =>
    futureNull_generator_CCR k hk hbar))

/-- The null-generator CCR is invariant under positive rescaling of the
representative of the same future null ray. -/
theorem futureNullCCR_precedes_rayRescaling :
    Artifact.futureNullPolynomialCCR ≤ Artifact.futureNullCCRRayRescaling :=
  Reach.edge (.futureNullCCR_to_rayRescaling (fun k hk c hbar hc =>
    futureNull_generator_CCR_rescaling k hk c hbar hc))

/-- Coordinate-polynomial CCR implies that zero-time-component spatial
positions commute with the chosen normalized time-derivative constraint. -/
theorem polynomialCCR_precedes_spatialPositionCommutation :
    Artifact.polynomialCCRRepresentation ≤ Artifact.spatialPositionConstraintCommutation :=
  Reach.edge (.polynomialCCR_to_spatialPositionCommutation (fun k q hq hbar =>
    spatialPosition_commutes_with_generator_constraint k q hq hbar))

/-- The commutation relation gives preservation of the corresponding
constraint kernel under the existing kernel-invariance theorem. -/
theorem spatialPositionCommutation_precedes_kernelPreservation :
    Artifact.spatialPositionConstraintCommutation ≤ Artifact.spatialPositionConstraintKernel :=
  Reach.edge (.constraintCommutation_to_kernelPreservation
    (fun k q hq hbar =>
      spatialPosition_preserves_generator_constraint_kernel k q hq hbar))

/-- The four literature-level null-gravity completions have no direct
theorem-backed incoming edges in this selected source graph. The existing
finite or kinematic fragments are deliberately kept separate from these
targets. -/
theorem four_nullGravity_completions_have_no_direct_evidence_edges :
    (∀ a : Artifact, ¬ EvidenceEdge a .causalSetOrderNumberVolumeOpen) ∧
    (∀ a : Artifact, ¬ EvidenceEdge a .entanglementEquilibriumEinsteinOpen) ∧
    (∀ a : Artifact, ¬ EvidenceEdge a .twistorNonlinearGravityOpen) ∧
    (∀ a : Artifact, ¬ EvidenceEdge a .celestialSoftWardIdentityOpen) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro a ⟨e, _, ht, _⟩
    exact absurd ht.symm ((by decide : ∀ e : Fin 55, edgeTgt e ≠ .causalSetOrderNumberVolumeOpen) e)
  · intro a ⟨e, _, ht, _⟩
    exact absurd ht.symm ((by decide : ∀ e : Fin 55, edgeTgt e ≠ .entanglementEquilibriumEinsteinOpen) e)
  · intro a ⟨e, _, ht, _⟩
    exact absurd ht.symm ((by decide : ∀ e : Fin 55, edgeTgt e ≠ .twistorNonlinearGravityOpen) e)
  · intro a ⟨e, _, ht, _⟩
    exact absurd ht.symm ((by decide : ∀ e : Fin 55, edgeTgt e ≠ .celestialSoftWardIdentityOpen) e)

/-- The literature's type-`III₁` ergodic-state classification is not a direct
consequence of the repo's abstract modular-flow/cocycle owners. -/
theorem typeIII1_ergodic_state_classification_has_no_direct_evidence_edge :
    ∀ a : Artifact, ¬ EvidenceEdge a .typeIII1ErgodicStateClassificationOpen := by
  intro a ⟨e, _, ht, _⟩
  exact absurd ht.symm ((by decide : ∀ e : Fin 55, edgeTgt e ≠ .typeIII1ErgodicStateClassificationOpen) e)

/-- Distinct source lanes are incomparable in either direction. -/
theorem distinct_lanes_incomparable {a b : Artifact}
    (h : lane a ≠ lane b) : ¬ a ≤ b ∧ ¬ b ≤ a := by
  constructor
  · intro hab
    exact h (lane_eq_of_reach hab)
  · intro hba
    exact h (lane_eq_of_reach hba).symm

/-- The positive-scale shear representation is not the apex winding class:
their current carriers have no proved transport map, so this poset keeps them
incomparable. -/
theorem radialScaleShear_and_apexWinding_incomparable :
    ¬ Artifact.breathingRadialShearRepresentation ≤ Artifact.apexLogMonodromy ∧
    ¬ Artifact.apexLogMonodromy ≤ Artifact.breathingRadialShearRepresentation :=
  distinct_lanes_incomparable (by decide)

/-- The finite explicit-formula packet and abstract wave-envelope contract do
not directly establish the Riemann hypothesis. -/
theorem no_direct_primeWave_edge_to_RH :
    ¬ EvidenceEdge .explicitFormulaData .riemannHypothesis ∧
    ¬ EvidenceEdge .primeWaveEnvelopeContract .riemannHypothesis := by
  constructor
  · rintro ⟨e, hs, _, _⟩
    exact absurd hs.symm ((by decide : ∀ e : Fin 55, edgeSrc e ≠ .explicitFormulaData) e)
  · rintro ⟨e, hs, _, _⟩
    exact absurd hs.symm ((by decide : ∀ e : Fin 55, edgeSrc e ≠ .primeWaveEnvelopeContract) e)

/-- The prime-number corridor and the four-vector breathing carrier remain
incomparable: the current owners prove no transport between them. -/
theorem primeWave_and_breathing_incomparable :
    ¬ Artifact.riemannHypothesis ≤ Artifact.breathingFixedScreen ∧
    ¬ Artifact.breathingFixedScreen ≤ Artifact.riemannHypothesis :=
  distinct_lanes_incomparable (by decide)

/-- The modular-flow/screen and scalar entropic-prox branches stay
incomparable: their owners provide no map between the carriers. -/
theorem entropicProx_and_breathingScreen_incomparable :
    ¬ Artifact.uniquePositiveEntropicProxSolution ≤ Artifact.breathingFixedScreen ∧
    ¬ Artifact.breathingFixedScreen ≤ Artifact.uniquePositiveEntropicProxSolution := by
  constructor
  · intro h
    have hlanes := lane_eq_of_reach h
    have hne : lane Artifact.uniquePositiveEntropicProxSolution ≠
        lane Artifact.breathingFixedScreen := by decide
    exact hne hlanes
  · intro h
    have hlanes := lane_eq_of_reach h
    have hne : lane Artifact.breathingFixedScreen ≠
        lane Artifact.uniquePositiveEntropicProxSolution := by decide
    exact hne hlanes

/-- These source concepts remain incomparable because the audited owners prove
no transport map identifying their carriers. -/
theorem unsupported_breathing_identifications_stay_incomparable :
    (¬ Artifact.constantReadoutLeafData ≤ Artifact.breathingFixedScreen) ∧
    (¬ Artifact.additiveUnipotentMonodromy ≤ Artifact.breathingRadialLog) ∧
    (¬ Artifact.finiteGibbsStabilizer ≤ Artifact.breathingFixedScreen) ∧
    (¬ Artifact.splitTwistorLoxodromic ≤ Artifact.canonicalBreathingFlow) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact (distinct_lanes_incomparable (by decide)).1
  · exact (distinct_lanes_incomparable (by decide)).1
  · exact (distinct_lanes_incomparable (by decide)).1
  · exact (distinct_lanes_incomparable (by decide)).1

/-- Six of the seven consecutive transitions in the proposed eight-archetype
narrative chain are not reachability relations in this evidence poset. The
Plücker-to-Palatini transition is separately supported above. -/
theorem cited_eight_node_chain_missing_cross_owner_edges :
    (¬ Artifact.zornModularStitch ≤ Artifact.kleinQuadricPlucker) ∧
    (¬ Artifact.palatiniCoupling ≤ Artifact.ryuTakayanagiLoom) ∧
    (¬ Artifact.ryuTakayanagiLoom ≤ Artifact.spectroscopyCooling) ∧
    (¬ Artifact.spectroscopyCooling ≤ Artifact.renormalizationPosetUnverified) ∧
    (¬ Artifact.renormalizationPosetUnverified ≤ Artifact.splitTwistorLoxodromic) ∧
    (¬ Artifact.splitTwistorLoxodromic ≤ Artifact.canonicalBreathingFlow) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact (distinct_lanes_incomparable (by decide)).1
  · exact (distinct_lanes_incomparable (by decide)).1
  · exact (distinct_lanes_incomparable (by decide)).1
  · exact (distinct_lanes_incomparable (by decide)).1
  · exact (distinct_lanes_incomparable (by decide)).1
  · exact (distinct_lanes_incomparable (by decide)).1

/-- The open celestial/breathing debt is isolated: no direct theorem edge
connects it to the verified finite branches. -/
theorem no_direct_edge_to_breathing {a : Artifact} :
    ¬ EvidenceEdge a .sphericalBreathingFlowOpen := by
  intro ⟨e, _, ht, _⟩
  exact absurd ht.symm ((by decide : ∀ e : Fin 55, edgeTgt e ≠ .sphericalBreathingFlowOpen) e)

end InfoGeometry.Synthesis.RepositoryGroundedBreathingCausalPoset
