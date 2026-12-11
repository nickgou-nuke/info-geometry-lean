/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/

import InfoGeometry.Clifford.DaviauBertrandSpinorLorentzLift
import InfoGeometry.OperatorAlgebra.SlaterDeterminantPairing
import InfoGeometry.Physics.RealDiracGaussianMatrixElements
import InfoGeometry.Physics.RealDiracHamiltonian
import InfoGeometry.Physics.RelativisticFMDGaussianCovariance
import InfoGeometry.Physics.Candidates.RelativisticFMDForwardTube
import InfoGeometry.Physics.FMDGaussianWidth
import InfoGeometry.Physics.Candidates.HermitianPauliTubePositivityCandidate
set_option autoImplicit false

/-!
# Lorentz transport for momentum-space Dirac packets

This bridge contracts the existing checked lowered-gamma intertwiner with a
four-momentum.  It proves Lorentz transport of the finite real Dirac equation
on `Vec8R`; it does not assert that a spatial Gaussian remains Gaussian after
positive-energy projection or construct an interacting many-body FMD dynamics.
-/

noncomputable section

open scoped ComplexOrder

namespace InfoGeometry.Physics.RelativisticDiracFMDLorentzBridge

open Matrix
open MeasureTheory
open InfoGeometry.Algebra.FiniteSpin
open InfoGeometry.Clifford.DaviauRealDirac8x8
open InfoGeometry.Clifford.LochakRodichevFierzKrein
open InfoGeometry.Clifford.DaviauBertrandCl3LorentzDilation
open InfoGeometry.Clifford.DaviauBertrandSpinorLorentzLift
open InfoGeometry.Canonical.RealBicomplexTwistedTubeKrein
open InfoGeometry.Physics.HermitianPauliTubePositivityCandidate

local notation "SL2C" => Matrix.SpecialLinearGroup (Fin 2) ℂ

open InfoGeometry.Physics.RealDiracHamiltonian
open InfoGeometry.Physics.RelativisticFMDGaussianCovariance
open InfoGeometry.Analysis.RealGaussianPairIntegrals

local notation "SpatialPosition" => Fin 3 → ℝ
local notation "Event" => Fin 4 → ℝ

/-- Embed an equal-time spatial position into the `t = 0` slice of the real
four-event carrier. -/
def restSpatialEvent (x : SpatialPosition) : Event := Fin.cases 0 x

/-- Future-directed unit normal to the comoving `t = 0` hypersurface. -/
def restUnitNormal : Event := ![1, 0, 0, 0]

/-- The real covariant Dirac symbol contracted with a four-momentum. -/
def diracSlash (p : Fin 4 → ℝ) : Mat8R :=
  ∑ μ : Fin 4, p μ • gammaLowR μ

/-- Positive-shell four-momentum associated with the existing three-momentum
Hamiltonian: `(E(p), c p)`, with the nonnegative energy branch used by its
positive projector. -/
def positiveMassShellMomentum (p : Fin 3 → ℝ) (m c : ℝ) : Fin 4 → ℝ :=
  Fin.cases (energy p m c) (fun i => c * p i)

/-- The Hamiltonian's positive-energy momentum is a point on the positive
mass shell with mass parameter `m * c²`. This connects the spatial dispersion
parameterization to the covariant shell predicate used by the forward-tube
owner. -/
theorem positiveMassShellMomentum_isPositiveMassShell
    (p : Fin 3 → ℝ) (m c : ℝ) (hgap : 0 < dispersion p m c) :
    InfoGeometry.Physics.RelativisticFMDForwardTube.PositiveMassShell
      ⟨positiveMassShellMomentum p m c 0,
        positiveMassShellMomentum p m c 1,
        positiveMassShellMomentum p m c 2,
        positiveMassShellMomentum p m c 3⟩ (m * c ^ 2) := by
  change 0 < energy p m c ∧
    InfoGeometry.Physics.LorentzBoostMinkowski.minkowskiSq
      ⟨energy p m c, c * p 0, c * p 1, c * p 2⟩ =
      (m * c ^ 2) ^ 2
  constructor
  · exact energy_pos p m c hgap
  · simp only [InfoGeometry.Physics.LorentzBoostMinkowski.minkowskiSq,
      InfoGeometry.Physics.LorentzBoostMinkowski.minkowskiPair]
    have henergy := energy_sq p m c
    simp only [dispersion, Fin.sum_univ_three] at henergy
    nlinarith [henergy]

/-- The one-particle real Dirac spinor field with the covariant Gaussian
hypersurface envelope. The scalar factor is the unnormalized profile from
`RelativisticFMDGaussianCovariance`; this definition does not assert a
four-dimensional `L²` normalization. -/
def hypersurfaceGaussianSpinorField (width : ℝ) (normal center x : Event)
    (u : Vec8R) : Vec8R :=
  covariantGaussian width normal center x • u

/-- On the comoving `t = 0` slice, the covariant envelope is exactly the
repository's existing isotropic real FMD product envelope. This identifies
the new Lorentz-covariant formula with the established Gaussian basis. -/
theorem covariantGaussian_rest_eq_fmdProductEnvelope
    (width : ℝ) (center x : SpatialPosition) :
    covariantGaussian width ![1, 0, 0, 0]
        (restSpatialEvent center) (restSpatialEvent x) =
      InfoGeometry.Analysis.RealGaussianPairIntegrals.productEnvelope
        (fun _ : Fin 3 => width) center x := by
  rw [covariantGaussian_rest]
  simp only [InfoGeometry.Analysis.RealGaussianPairIntegrals.productEnvelope,
    InfoGeometry.Analysis.RealGaussianPairIntegrals.envelope, restSpatialEvent]
  rw [← Real.exp_sum]
  congr 1
  simp only [Fin.sum_univ_three]
  rw [show Fin.cases (0 : ℝ) x 1 = x 0 by rfl,
    show Fin.cases (0 : ℝ) x 2 = x 1 by rfl,
    show Fin.cases (0 : ℝ) x 3 = x 2 by rfl,
    show Fin.cases (0 : ℝ) center 1 = center 0 by rfl,
    show Fin.cases (0 : ℝ) center 2 = center 1 by rfl,
    show Fin.cases (0 : ℝ) center 3 = center 2 by rfl]
  ring

/-- The one-particle real Dirac spinor field reduces on the rest slice to the
existing FMD Gaussian packet definition. -/
theorem hypersurfaceGaussianSpinorField_rest_eq_fmdPacket
    (width : ℝ) (center x : SpatialPosition) (u : Vec8R) :
    hypersurfaceGaussianSpinorField width ![1, 0, 0, 0]
        (restSpatialEvent center) (restSpatialEvent x) u =
      InfoGeometry.Physics.RealDiracGaussianMatrixElements.packet
        (fun _ : Fin 3 => width) center u x := by
  rw [hypersurfaceGaussianSpinorField,
    covariantGaussian_rest_eq_fmdProductEnvelope]
  rfl

/-- Restriction of the scalar packet to the comoving `t = 0` hypersurface,
with its center at the origin. -/
def restHypersurfaceGaussian (width : ℝ) (x : SpatialPosition) : ℝ :=
  covariantGaussian width ![1, 0, 0, 0]
    (restSpatialEvent 0) (restSpatialEvent x)

/-- The rest-hypersurface restriction is the existing three-dimensional
product envelope, so the Gaussian integral owner applies without changing
the carrier or precision convention. -/
theorem restHypersurfaceGaussian_eq_productEnvelope
    (width : ℝ) (x : SpatialPosition) :
    restHypersurfaceGaussian width x =
      InfoGeometry.Analysis.RealGaussianPairIntegrals.productEnvelope
        (fun _ : Fin 3 => width) 0 x := by
  exact covariantGaussian_rest_eq_fmdProductEnvelope width 0 x

/-- For positive width, the squared rest-slice packet is Lebesgue integrable
on the three-dimensional spatial carrier. This is hypersurface normalizability
of the density; it makes no four-dimensional spacetime claim. -/
theorem integrable_restHypersurfaceGaussian_sq {width : ℝ}
    (hwidth : 0 < width) :
    Integrable (fun x : SpatialPosition => restHypersurfaceGaussian width x ^ 2) := by
  rw [show (fun x : SpatialPosition => restHypersurfaceGaussian width x ^ 2) =
      fun x =>
        InfoGeometry.Analysis.RealGaussianPairIntegrals.productEnvelope
            (fun _ : Fin 3 => width) 0 x *
          InfoGeometry.Analysis.RealGaussianPairIntegrals.productEnvelope
            (fun _ : Fin 3 => width) 0 x by
        funext x
        rw [restHypersurfaceGaussian_eq_productEnvelope]
        ring]
  exact InfoGeometry.Analysis.RealGaussianPairIntegrals.integrable_product_pair
    (a := fun _ : Fin 3 => width) (b := fun _ : Fin 3 => width)
    (fun _ => hwidth) (fun _ => hwidth) 0 0

/-- Exact three-dimensional mass of the squared rest-slice Gaussian. The
right side is the product of the one-dimensional overlap values from the
native Gaussian integral owner. -/
theorem integral_restHypersurfaceGaussian_sq {width : ℝ}
    (hwidth : 0 < width) :
    (∫ x : SpatialPosition, restHypersurfaceGaussian width x ^ 2) =
      InfoGeometry.Analysis.RealGaussianPairIntegrals.productOverlap
        (fun _ : Fin 3 => width) (fun _ : Fin 3 => width) 0 0 := by
  calc
    (∫ x : SpatialPosition, restHypersurfaceGaussian width x ^ 2) =
        ∫ x : SpatialPosition,
          InfoGeometry.Analysis.RealGaussianPairIntegrals.productEnvelope
              (fun _ : Fin 3 => width) 0 x *
            InfoGeometry.Analysis.RealGaussianPairIntegrals.productEnvelope
              (fun _ : Fin 3 => width) 0 x := by
      apply integral_congr_ae
      filter_upwards with x
      rw [restHypersurfaceGaussian_eq_productEnvelope]
      ring
    _ = InfoGeometry.Analysis.RealGaussianPairIntegrals.productOverlap
        (fun _ : Fin 3 => width) (fun _ : Fin 3 => width) 0 0 :=
      InfoGeometry.Analysis.RealGaussianPairIntegrals.integral_product_pair
      (a := fun _ : Fin 3 => width) (b := fun _ : Fin 3 => width)
      (fun _ => hwidth) (fun _ => hwidth) 0 0

/-- Parameterize the Lorentz-boosted rest hyperplane by boosting each point of
the original rest slice. This is a coordinate parameterization, not a claim
about a separately constructed invariant hypersurface measure. -/
def boostedRestSpatialEvent (rapidity : ℝ) (x : SpatialPosition) : Event :=
  lorentzEvent (lorentzBoostXMatrix rapidity) (restSpatialEvent x)

/-- The future-directed unit normal transported with the boosted slice. -/
def boostedRestUnitNormal (rapidity : ℝ) : Event :=
  lorentzEvent (lorentzBoostXMatrix rapidity) restUnitNormal

/-- The concrete boost preserves both unit timelikeness and the chosen future
orientation of the rest-slice normal. -/
theorem boostedRestUnitNormal_isFutureUnitTimelike (rapidity : ℝ) :
    IsFutureUnitTimelike (boostedRestUnitNormal rapidity) := by
  exact lorentzBoostXMatrix_preserves_futureUnitTimelike rapidity restUnitNormal
    restNormal_isFutureUnitTimelike

/-- Pulling the covariant Gaussian back along the boosted rest-slice
parameterization recovers the original rest profile pointwise. -/
theorem boostedRestGaussian_pullback (rapidity width : ℝ)
    (center x : SpatialPosition) :
    covariantGaussian width
        (boostedRestUnitNormal rapidity)
        (boostedRestSpatialEvent rapidity center)
        (boostedRestSpatialEvent rapidity x) =
      covariantGaussian width restUnitNormal
        (restSpatialEvent center) (restSpatialEvent x) := by
  exact covariantGaussian_boostX rapidity width restUnitNormal
    (restSpatialEvent center) (restSpatialEvent x)

/-- Restricting the covariant hypersurface Gaussian to an equal-time slice
whose unit normal lies in the time/first-space plane gives the existing FMD
contracted precision. Here `n₀² - n₁² = 1` is the unit-timelike condition,
and `n₁ / n₀` is the slice velocity in the chosen frame. The statement is
about this fixed slice; it does not assert invariance under transformations
that leave its normal fixed. -/
theorem covariantGaussian_equalTime_eq_fmdContractedPrecision
    (width n₀ n₁ : ℝ) (hn₀ : 0 < n₀)
    (hnorm : n₀ ^ 2 - n₁ ^ 2 = 1) (x : SpatialPosition) :
    covariantGaussian width ![n₀, n₁, 0, 0]
        (restSpatialEvent 0) (restSpatialEvent x) =
      Real.exp (-(1 / 2 : ℝ) *
        (x ⬝ᵥ (InfoGeometry.Physics.FMDGaussianWidth.contractedPrecision
          (width⁻¹) ![n₁ / n₀, 0, 0] *ᵥ x))) := by
  have hn₀_ne : n₀ ≠ 0 := ne_of_gt hn₀
  let β : SpatialPosition := ![n₁ / n₀, 0, 0]
  have hden : 1 - (n₁ / n₀) ^ 2 = n₀⁻¹ ^ 2 := by
    field_simp [hn₀_ne]
    nlinarith [hnorm]
  have hβ : β ⬝ᵥ β = (n₁ / n₀) ^ 2 := by
    simp [β, dotProduct, Fin.sum_univ_three, pow_two]
  have hxbeta : x ⬝ᵥ β = x 0 * (n₁ / n₀) := by
    simp [β, dotProduct, Fin.sum_univ_three]
  have hprecisionBase :
      x ⬝ᵥ (InfoGeometry.Geometry.RealGaussianWorldtube.precision β *ᵥ x) =
        x ⬝ᵥ x + (1 - β ⬝ᵥ β)⁻¹ * (x ⬝ᵥ β) ^ 2 := by
    simp only [InfoGeometry.Geometry.RealGaussianWorldtube.precision,
      Matrix.add_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec,
      Matrix.vecMulVec_mulVec, dotProduct_add, dotProduct_smul,
      smul_eq_mul, op_smul_eq_smul]
    rw [dotProduct_comm β x]
    ring
  have hcoef :
      (1 - (n₁ / n₀) ^ 2)⁻¹ * (x 0 * (n₁ / n₀)) ^ 2 = n₁ ^ 2 * x 0 ^ 2 := by
    rw [hden]
    field_simp [hn₀_ne]
  have hprecision :
      x ⬝ᵥ (InfoGeometry.Physics.FMDGaussianWidth.contractedPrecision
        (width⁻¹) β *ᵥ x) =
        width * (x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 + n₁ ^ 2 * x 0 ^ 2) := by
    rw [show InfoGeometry.Physics.FMDGaussianWidth.contractedPrecision
        (width⁻¹) β = width • InfoGeometry.Geometry.RealGaussianWorldtube.precision β by
          simp [InfoGeometry.Physics.FMDGaussianWidth.contractedPrecision]]
    rw [smul_mulVec, dotProduct_smul, hprecisionBase, hβ, hxbeta]
    simp only [dotProduct, Fin.sum_univ_three, smul_eq_mul]
    rw [hcoef]
    ring
  have hleft :
      (width / 2) * hyperplaneQuadratic ![n₀, n₁, 0, 0]
          (restSpatialEvent x - restSpatialEvent 0) =
        -(width / 2) *
          (x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 + n₁ ^ 2 * x 0 ^ 2) := by
    have hcoords : restSpatialEvent x - restSpatialEvent 0 = ![0, x 0, x 1, x 2] := by
      have hx : restSpatialEvent x = ![0, x 0, x 1, x 2] := by
        ext i
        fin_cases i
        · rfl
        · dsimp [restSpatialEvent]
          exact (show Fin.cases (0 : ℝ) x 1 = x 0 by rfl)
        · dsimp [restSpatialEvent]
          exact (show Fin.cases (0 : ℝ) x 2 = x 1 by rfl)
        · dsimp [restSpatialEvent]
          exact (show Fin.cases (0 : ℝ) x 3 = x 2 by rfl)
      have hzero : restSpatialEvent (0 : SpatialPosition) = ![0, 0, 0, 0] := by
        ext i
        fin_cases i <;> rfl
      rw [hx, hzero]
      ext i
      fin_cases i <;> simp
    rw [hcoords]
    simp [hyperplaneQuadratic, minkowskiPair]
    ring
  apply congrArg Real.exp
  rw [hleft, hprecision]
  ring

/-- The squared scalar profile has the same integral in the boosted-slice
coordinates as on the rest slice. This follows from pointwise pullback
covariance; it does not assert a four-dimensional integral or identify an
independently defined hypersurface measure. -/
theorem integral_boostedRestGaussian_sq {width : ℝ}
    (hwidth : 0 < width) (rapidity : ℝ) :
    (∫ x : SpatialPosition,
      covariantGaussian width
        (boostedRestUnitNormal rapidity)
        (boostedRestSpatialEvent rapidity 0)
        (boostedRestSpatialEvent rapidity x) ^ 2) =
      InfoGeometry.Analysis.RealGaussianPairIntegrals.productOverlap
        (fun _ : Fin 3 => width) (fun _ : Fin 3 => width) 0 0 := by
  rw [show (fun x : SpatialPosition =>
      covariantGaussian width
          (boostedRestUnitNormal rapidity)
          (boostedRestSpatialEvent rapidity 0)
          (boostedRestSpatialEvent rapidity x) ^ 2) =
      fun x : SpatialPosition => restHypersurfaceGaussian width x ^ 2 by
        funext x
        rw [boostedRestGaussian_pullback rapidity width 0 x]
        rfl]
  exact integral_restHypersurfaceGaussian_sq hwidth

/-- The `SL(2,ℂ)` Lorentz action preserves the future sheet of the unit
timelike hyperboloid. The Pauli paravector maps a future unit timelike vector
to a positive-definite Hermitian matrix; congruence by the invertible
special-linear matrix preserves positive definiteness. Thus the group action
preserves time orientation as well as the Minkowski quadratic form. -/
theorem sl2cLorentz_preserves_futureUnitTimelike
    (g : SL2C) (normal : Event) (hnormal : IsFutureUnitTimelike normal) :
    IsFutureUnitTimelike
      ((lorentzDilationMat g.1).mulVec normal) := by
  let Λ := lorentzDilationMat g.1
  have hcone : futureTimelikeVec normal := by
    change 0 < normal 0 + normal 3 ∧ 0 <
      InfoGeometry.Clifford.LochakRodichevFierzKrein.minkowskiDot normal normal
    constructor
    · have hunit := hnormal.1
      dsimp [IsUnitTimelike, minkowskiPair] at hunit
      have hfactor :
          0 < (normal 0 + normal 3) * (normal 0 - normal 3) := by
        nlinarith [sq_nonneg (normal 1), sq_nonneg (normal 2)]
      by_contra hnot
      have hnonpos : normal 0 + normal 3 ≤ 0 := le_of_not_gt hnot
      have hother : 0 < normal 0 - normal 3 := by
        linarith [hnormal.2]
      have hproduct :
          (normal 0 + normal 3) * (normal 0 - normal 3) ≤ 0 :=
        mul_nonpos_of_nonpos_of_nonneg hnonpos hother.le
      linarith
    · have hunit : minkowskiPair normal normal = 1 := hnormal.1
      have hdot :
          InfoGeometry.Clifford.LochakRodichevFierzKrein.minkowskiDot normal normal = 1 := by
        simpa [InfoGeometry.Clifford.LochakRodichevFierzKrein.minkowskiDot,
          minkowskiPair] using hunit
      rw [hdot]
      norm_num
  have hnormalPos : (paravectorMat normal).PosDef :=
    (paravectorMat_posDef_iff_futureTimelike normal).2 hcone
  have hMUnit : IsUnit g.1 := by
    rw [Matrix.isUnit_iff_isUnit_det]
    rw [g.2]
    exact isUnit_one
  have hMStarUnit : IsUnit (g.1ᴴ) := hMUnit.star
  have hMStarInjective : Function.Injective (g.1ᴴ).mulVec :=
    Matrix.mulVec_injective_of_isUnit hMStarUnit
  have hcongruence : (g.1 * paravectorMat normal * g.1ᴴ).PosDef := by
    simpa [Matrix.conjTranspose_conjTranspose] using
      hnormalPos.conjTranspose_mul_mul_same (B := g.1ᴴ) hMStarInjective
  have htransformedPos : (paravectorMat (Λ.mulVec normal)).PosDef := by
    rw [paravectorMat_lorentzDilation]
    exact hcongruence
  have htransformedCone :=
    (paravectorMat_posDef_iff_futureTimelike (Λ.mulVec normal)).1
      htransformedPos
  have htime : 0 < (Λ.mulVec normal) 0 := by
    have hplus := htransformedCone.1
    have hq : 0 < minkowskiPair (Λ.mulVec normal) (Λ.mulVec normal) := by
      simpa [futureTimelikeVec,
        InfoGeometry.Canonical.RelativisticFMD5Graded.minkEta,
        InfoGeometry.Clifford.LochakRodichevFierzKrein.minkowskiDot,
        minkowskiPair] using htransformedCone.2
    by_contra hnot
    have ht : (Λ.mulVec normal) 0 ≤ 0 := le_of_not_gt hnot
    have hleft : 0 < (Λ.mulVec normal) 3 + (Λ.mulVec normal) 0 := by
      linarith
    have hright : 0 < (Λ.mulVec normal) 3 - (Λ.mulVec normal) 0 := by
      linarith
    have hproduct := mul_pos hleft hright
    dsimp [minkowskiPair] at hq
    nlinarith [sq_nonneg ((Λ.mulVec normal) 1),
      sq_nonneg ((Λ.mulVec normal) 2)]
  refine ⟨?_, htime⟩
  · exact lorentz_preserves_unitTimelike Λ (sl2cLorentz_isLorentz g)
      normal hnormal.1

/-- The Gaussian spinor field is Lorentz covariant when the event, center,
and hypersurface normal transform together by the vector action and the
spinor transforms by the real `SL(2,ℂ)` Dirac lift. -/
theorem hypersurfaceGaussianSpinorField_sl2c
    (g : SL2C) (a : Event) (width : ℝ)
    (normal center x : Event) (hnormal : IsFutureUnitTimelike normal) (u : Vec8R) :
    hypersurfaceGaussianSpinorField width
        (lorentzEvent (lorentzDilationMat g.1) normal)
        (poincareEvent (lorentzDilationMat g.1) a center)
        (poincareEvent (lorentzDilationMat g.1) a x)
        (lorentzDilationMat8 g.1 *ᵥ u) =
      lorentzDilationMat8 g.1 *ᵥ
        hypersurfaceGaussianSpinorField width normal center x u ∧
      IsFutureUnitTimelike (lorentzEvent (lorentzDilationMat g.1) normal) := by
  constructor
  · simp only [hypersurfaceGaussianSpinorField,
      covariantGaussian_sl2c g a width normal center x,
      Matrix.mulVec_smul]
  · exact sl2cLorentz_preserves_futureUnitTimelike g normal hnormal

/-- A two-component internal isospin label whose two components carry the
same real Dirac spinor representation. Lorentz transformations act on the
Dirac factor and leave the internal index untouched. -/
local notation "SpinIsospinDoublet" => Fin 2 → Vec8R

/-- Componentwise real Dirac action on a spectator isospin doublet. -/
def sl2cSpinIsospinDoublet (g : SL2C) (u : SpinIsospinDoublet) :
    SpinIsospinDoublet :=
  fun t => lorentzDilationMat8 g.1 *ᵥ u t

/-- Gaussian-envelope covariance with a spectator isospin factor. This is
componentwise covariance, not an interacting isospin dynamics theorem. -/
theorem hypersurfaceGaussianSpinIsospinDoublet_sl2c
    (g : SL2C) (a : Event) (width : ℝ)
    (normal center x : Event) (hnormal : IsFutureUnitTimelike normal)
    (u : SpinIsospinDoublet) :
    (fun t => hypersurfaceGaussianSpinorField width
        (lorentzEvent (lorentzDilationMat g.1) normal)
        (poincareEvent (lorentzDilationMat g.1) a center)
        (poincareEvent (lorentzDilationMat g.1) a x)
        (sl2cSpinIsospinDoublet g u t)) =
      fun t => lorentzDilationMat8 g.1 *ᵥ
        hypersurfaceGaussianSpinorField width normal center x (u t) := by
  funext t
  exact (hypersurfaceGaussianSpinorField_sl2c g a width
    normal center x hnormal (u t)).1

/-- A finite occupied frame on one common hypersurface, with an independent
center for each orbital and a shared real Dirac spinor frame. The ambient
spinor dimension is the repository's real Dirac carrier `Vec8R`; this remains
a finite frame, not a continuum Slater state. -/
def hypersurfaceGaussianSpinorFrame {k : ℕ} (width : ℝ)
    (normal : Event) (centers : Fin k → Event) (x : Event)
    (U : Matrix (Fin 8) (Fin k) ℝ) : Matrix (Fin 8) (Fin k) ℝ :=
  Matrix.of fun i j => covariantGaussian width normal (centers j) x * U i j

/-- Simultaneous Lorentz transport of every packet datum and the spinor frame
acts on the occupied frame by the real Dirac spin matrix on the left. The
normal, center, event, and each frame column all use the same group element. -/
theorem hypersurfaceGaussianSpinorFrame_sl2c
    (g : SL2C) (a : Event) (width : ℝ)
    {k : ℕ} (normal : Event) (centers : Fin k → Event) (x : Event)
    (U : Matrix (Fin 8) (Fin k) ℝ) :
    hypersurfaceGaussianSpinorFrame width
        (lorentzEvent (lorentzDilationMat g.1) normal)
        (fun j => poincareEvent (lorentzDilationMat g.1) a (centers j))
        (poincareEvent (lorentzDilationMat g.1) a x)
        (lorentzDilationMat8 g.1 * U) =
      lorentzDilationMat8 g.1 * hypersurfaceGaussianSpinorFrame width normal centers x U := by
  ext i j
  simp only [hypersurfaceGaussianSpinorFrame, Matrix.of_apply, Matrix.mul_apply]
  rw [covariantGaussian_sl2c g a width normal (centers j) x]
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro l hl
  ring

/-- The finite antisymmetrized occupied blade transforms by the `k`th
exterior power of the same real Dirac spin lift. This is the algebraic Slater
product statement for a finite spinor frame; no spatial integration or
continuum determinant is asserted. -/
theorem hypersurfaceGaussianSlaterBlade_sl2c
    (g : SL2C) (a : Event) (width : ℝ)
    {k : ℕ} (normal : Event) (centers : Fin k → Event) (x : Event)
    (U : Matrix (Fin 8) (Fin k) ℝ) :
    InfoGeometry.OperatorAlgebra.SlaterDeterminantPairing.slaterBlade
        (hypersurfaceGaussianSpinorFrame width
          (lorentzEvent (lorentzDilationMat g.1) normal)
          (fun j => poincareEvent (lorentzDilationMat g.1) a (centers j))
          (poincareEvent (lorentzDilationMat g.1) a x)
          (lorentzDilationMat8 g.1 * U)) =
      exteriorPower.map k (lorentzDilationMat8 g.1).mulVecLin
        (InfoGeometry.OperatorAlgebra.SlaterDeterminantPairing.slaterBlade
          (hypersurfaceGaussianSpinorFrame width normal centers x U)) := by
  rw [hypersurfaceGaussianSpinorFrame_sl2c g a width normal centers x U]
  exact (InfoGeometry.OperatorAlgebra.SlaterDeterminantPairing.slaterBlade_map
    (lorentzDilationMat8 g.1) (hypersurfaceGaussianSpinorFrame width normal centers x U)).symm

private theorem beta_mul_alpha_eq_gamma (i : Fin 3) :
    beta * alpha i = gammaR i.succ := by
  change beta * (beta * gammaR i.succ) = gammaR i.succ
  rw [← mul_assoc, beta_sq, one_mul]

private theorem beta_mul_kinetic_eq (p : Fin 3 → ℝ) (c : ℝ) :
    beta * kinetic p c = ∑ i : Fin 3, (c * p i) • gammaR i.succ := by
  rw [kinetic, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i hi
  rw [mul_smul_comm, beta_mul_alpha_eq_gamma]

/-- The positive-energy Hamiltonian eigenspace is the positive mass-shell
kernel of the covariant Dirac symbol, with the repository's lowered-gamma
and `(+---)` convention. -/
theorem positive_mass_shell_symbol_eq (p : Fin 3 → ℝ) (m c : ℝ) :
    diracSlash (positiveMassShellMomentum p m c) -
        (m * c ^ 2) • (1 : Mat8R) =
      -(beta * (hamiltonian p m c - energy p m c • (1 : Mat8R))) := by
  have hslash :
      diracSlash (positiveMassShellMomentum p m c) =
        energy p m c • beta - beta * kinetic p c := by
    rw [diracSlash, Fin.sum_univ_succ]
    have htime : gammaLowR 0 = beta := by
      rw [gammaLowR_eq]
      simp [minkowskiMetricR, minkowskiMetricZ, beta]
    have hspace : ∀ i : Fin 3, gammaLowR i.succ = -gammaR i.succ := by
      intro i
      fin_cases i <;> rw [gammaLowR_eq] <;>
        norm_num [minkowskiMetricR, minkowskiMetricZ]
    simp only [positiveMassShellMomentum, Fin.cases_zero, Fin.cases_succ,
      htime]
    rw [show (∑ i : Fin 3, (c * p i) • gammaLowR i.succ) =
        -(∑ i : Fin 3, (c * p i) • gammaR i.succ) by
          simp_rw [hspace]
          simp]
    rw [← beta_mul_kinetic_eq]
    noncomm_ring
  rw [hslash, hamiltonian]
  simp only [Matrix.mul_sub, Matrix.mul_add, mul_smul_comm, beta_sq,
    Matrix.mul_one]
  noncomm_ring

/-- Vectors in the constructed positive-energy range satisfy the covariant
Dirac equation at the corresponding positive-shell four-momentum. -/
theorem positiveRange_solves_mass_shell (p : Fin 3 → ℝ) (m c : ℝ)
    (hgap : 0 < dispersion p m c) (u : Vec8R)
    (hu : u ∈ positiveRange p m c hgap) :
    diracSlash (positiveMassShellMomentum p m c) *ᵥ u =
      (m * c ^ 2) • u := by
  have heig := hamiltonian_mulVec_of_mem_positiveRange p m c hgap u hu
  have hres : (hamiltonian p m c - energy p m c • (1 : Mat8R)) *ᵥ u = 0 := by
    rw [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, heig]
    simp
  have hsymbol := congrArg (fun A : Mat8R => A *ᵥ u)
    (positive_mass_shell_symbol_eq p m c)
  rw [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec] at hsymbol
  have hrhs : -(beta * (hamiltonian p m c - energy p m c • (1 : Mat8R))) *ᵥ u = 0 := by
    rw [Matrix.neg_mulVec, ← Matrix.mulVec_mulVec, hres]
    simp
  rw [hrhs] at hsymbol
  exact sub_eq_zero.mp hsymbol

/-- Contracting Cartan's checked gamma intertwiner gives the exact Lorentz
transport law for the Dirac symbol.  The vector action is the inverse-spin
matrix action already fixed by `sl2c_dirac8_spinor_double_cover`. -/
theorem lorentz_covariant_dirac_slash (g : SL2C) (p : Fin 4 → ℝ) :
    lorentzDilationMat8 (g⁻¹).1 *
        (diracSlash p * lorentzDilationMat8 g.1) =
      diracSlash ((lorentzDilationMat (g⁻¹).1).mulVec p) := by
  classical
  have hγ := (sl2c_dirac8_spinor_double_cover g).2.1
  calc
    _ = ∑ μ : Fin 4, p μ •
          (lorentzDilationMat8 (g⁻¹).1 *
            (gammaLowR μ * lorentzDilationMat8 g.1)) := by
          simp [diracSlash, Matrix.sum_mul, Matrix.mul_sum]
    _ = ∑ μ : Fin 4, p μ •
          (∑ ν : Fin 4, lorentzDilationMat (g⁻¹).1 ν μ • gammaLowR ν) := by
          simp_rw [hγ]
    _ = ∑ ν : Fin 4,
          (∑ μ : Fin 4, lorentzDilationMat (g⁻¹).1 ν μ * p μ) • gammaLowR ν := by
          simp_rw [Finset.smul_sum, smul_smul]
          rw [Finset.sum_comm]
          apply Finset.sum_congr rfl
          intro ν hν
          rw [← Finset.sum_smul]
          apply congrArg (fun r : ℝ => r • gammaLowR ν)
          apply Finset.sum_congr rfl
          intro μ hμ
          rw [mul_comm]
    _ = diracSlash ((lorentzDilationMat (g⁻¹).1).mulVec p) := by
          simp [diracSlash, Matrix.mulVec, dotProduct, Fin.sum_univ_four]

/-- The massive covariant Dirac operator transports by the same spin lift;
the scalar mass term is unchanged by conjugation. -/
theorem lorentz_covariant_massive_dirac_operator (g : SL2C) (p : Fin 4 → ℝ)
    (mass : ℝ) :
    lorentzDilationMat8 (g⁻¹).1 *
        ((diracSlash p - mass • (1 : Mat8R)) * lorentzDilationMat8 g.1) =
      diracSlash ((lorentzDilationMat (g⁻¹).1).mulVec p) -
        mass • (1 : Mat8R) := by
  have hslash := lorentz_covariant_dirac_slash g p
  have hinv := (sl2c_dirac8_spinor_double_cover g).1.2
  calc
    _ = lorentzDilationMat8 (g⁻¹).1 *
          (diracSlash p * lorentzDilationMat8 g.1) -
        mass • (lorentzDilationMat8 (g⁻¹).1 * lorentzDilationMat8 g.1) := by
          rw [Matrix.sub_mul, Matrix.mul_sub]
          simp only [smul_mul_assoc, mul_smul_comm, Matrix.one_mul]
    _ = diracSlash ((lorentzDilationMat (g⁻¹).1).mulVec p) -
        mass • (1 : Mat8R) := by rw [hslash, hinv]

/-- A solution of the finite real covariant Dirac equation is carried to a
solution at the Lorentz-transformed four-momentum.  This is the kernel-level
transport needed before integrating positive-energy mass-shell amplitudes into
wave packets. -/
theorem lorentz_transport_dirac_solution (g : SL2C) (p : Fin 4 → ℝ)
    (mass : ℝ) (u : Vec8R)
    (hu : diracSlash p *ᵥ u = mass • u) :
    diracSlash ((lorentzDilationMat (g⁻¹).1).mulVec p) *ᵥ
        (lorentzDilationMat8 (g⁻¹).1 *ᵥ u) =
      mass • (lorentzDilationMat8 (g⁻¹).1 *ᵥ u) := by
  have hcov := lorentz_covariant_dirac_slash g p
  have hinv := (sl2c_dirac8_spinor_double_cover g).1.1
  have hright :
      diracSlash ((lorentzDilationMat (g⁻¹).1).mulVec p) *
          lorentzDilationMat8 (g⁻¹).1 =
        lorentzDilationMat8 (g⁻¹).1 * diracSlash p := by
    calc
      _ = (lorentzDilationMat8 (g⁻¹).1 *
          (diracSlash p * lorentzDilationMat8 g.1)) *
          lorentzDilationMat8 (g⁻¹).1 := by rw [hcov]
      _ = lorentzDilationMat8 (g⁻¹).1 * diracSlash p := by
        have hassoc :
            (lorentzDilationMat8 (g⁻¹).1 *
              (diracSlash p * lorentzDilationMat8 g.1)) *
                lorentzDilationMat8 (g⁻¹).1 =
              lorentzDilationMat8 (g⁻¹).1 *
                (diracSlash p *
                  (lorentzDilationMat8 g.1 * lorentzDilationMat8 (g⁻¹).1)) := by
          noncomm_ring
        rw [hassoc, hinv, Matrix.mul_one]
  calc
    _ = (diracSlash ((lorentzDilationMat (g⁻¹).1).mulVec p) *
        lorentzDilationMat8 (g⁻¹).1) *ᵥ u := by rw [Matrix.mulVec_mulVec]
    _ = (lorentzDilationMat8 (g⁻¹).1 * diracSlash p) *ᵥ u := by rw [hright]
    _ = lorentzDilationMat8 (g⁻¹).1 *ᵥ (diracSlash p *ᵥ u) := by
      rw [Matrix.mulVec_mulVec]
    _ = mass • (lorentzDilationMat8 (g⁻¹).1 *ᵥ u) := by
      rw [hu, Matrix.mulVec_smul]

/-- A positive-energy Hamiltonian fiber vector therefore remains a solution of
the covariant Dirac equation after the existing spin lift and Lorentz vector
action are applied. The conclusion is stated on the transformed four-momentum;
it does not assume a choice of transformed equal-time spatial slice. -/
theorem lorentz_transport_positiveRange_solution (g : SL2C)
    (p : Fin 3 → ℝ) (m c : ℝ) (hgap : 0 < dispersion p m c)
    (u : Vec8R) (hu : u ∈ positiveRange p m c hgap) :
    diracSlash ((lorentzDilationMat (g⁻¹).1).mulVec
        (positiveMassShellMomentum p m c)) *ᵥ
        (lorentzDilationMat8 (g⁻¹).1 *ᵥ u) =
      (m * c ^ 2) • (lorentzDilationMat8 (g⁻¹).1 *ᵥ u) := by
  exact lorentz_transport_dirac_solution g (positiveMassShellMomentum p m c)
    (m * c ^ 2) u (positiveRange_solves_mass_shell p m c hgap u hu)

end InfoGeometry.Physics.RelativisticDiracFMDLorentzBridge

#print axioms InfoGeometry.Physics.RelativisticDiracFMDLorentzBridge.covariantGaussian_rest_eq_fmdProductEnvelope
#print axioms InfoGeometry.Physics.RelativisticDiracFMDLorentzBridge.hypersurfaceGaussianSpinorField_rest_eq_fmdPacket
#print axioms InfoGeometry.Physics.RelativisticDiracFMDLorentzBridge.restHypersurfaceGaussian_eq_productEnvelope
#print axioms InfoGeometry.Physics.RelativisticDiracFMDLorentzBridge.integrable_restHypersurfaceGaussian_sq
#print axioms InfoGeometry.Physics.RelativisticDiracFMDLorentzBridge.integral_restHypersurfaceGaussian_sq
#print axioms InfoGeometry.Physics.RelativisticDiracFMDLorentzBridge.boostedRestGaussian_pullback
#print axioms InfoGeometry.Physics.RelativisticDiracFMDLorentzBridge.covariantGaussian_equalTime_eq_fmdContractedPrecision
#print axioms InfoGeometry.Physics.RelativisticDiracFMDLorentzBridge.boostedRestUnitNormal_isFutureUnitTimelike
#print axioms InfoGeometry.Physics.RelativisticDiracFMDLorentzBridge.integral_boostedRestGaussian_sq
#print axioms InfoGeometry.Physics.RelativisticDiracFMDLorentzBridge.sl2cLorentz_preserves_futureUnitTimelike
#print axioms InfoGeometry.Physics.RelativisticDiracFMDLorentzBridge.hypersurfaceGaussianSpinorField_sl2c
#print axioms InfoGeometry.Physics.RelativisticDiracFMDLorentzBridge.hypersurfaceGaussianSpinIsospinDoublet_sl2c
#print axioms InfoGeometry.Physics.RelativisticDiracFMDLorentzBridge.hypersurfaceGaussianSpinorFrame_sl2c
#print axioms InfoGeometry.Physics.RelativisticDiracFMDLorentzBridge.hypersurfaceGaussianSlaterBlade_sl2c
#print axioms InfoGeometry.Physics.RelativisticDiracFMDLorentzBridge.positive_mass_shell_symbol_eq
#print axioms InfoGeometry.Physics.RelativisticDiracFMDLorentzBridge.positiveRange_solves_mass_shell
#print axioms InfoGeometry.Physics.RelativisticDiracFMDLorentzBridge.positiveMassShellMomentum_isPositiveMassShell
#print axioms InfoGeometry.Physics.RelativisticDiracFMDLorentzBridge.lorentz_covariant_dirac_slash
#print axioms InfoGeometry.Physics.RelativisticDiracFMDLorentzBridge.lorentz_covariant_massive_dirac_operator
#print axioms InfoGeometry.Physics.RelativisticDiracFMDLorentzBridge.lorentz_transport_dirac_solution
#print axioms InfoGeometry.Physics.RelativisticDiracFMDLorentzBridge.lorentz_transport_positiveRange_solution
