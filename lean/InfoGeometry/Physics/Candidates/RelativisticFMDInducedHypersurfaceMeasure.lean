/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import InfoGeometry.Physics.RelativisticFMDGaussianCovariance
import InfoGeometry.Physics.RelativisticDiracFMDLorentzBridge
import Mathlib.Analysis.SpecialFunctions.Pow.Real

set_option autoImplicit false

/-!
# Induced hypersurface measure for a boosted Gaussian FMD slice

This candidate computes the first fundamental form of the concrete boosted
rest hypersurface already used by the relativistic FMD bridge.  The three
coordinate tangent vectors remain orthonormal for the induced Riemannian
metric, because the boost mixes the time and longitudinal coordinates while
preserving their Minkowski difference.  Consequently the chart's induced
volume density is exactly one, and the existing pulled-back Gaussian integral
is also the integral with respect to the induced hypersurface volume in this
specific chart.  This is a finite-dimensional calculation for the explicit
`x`-boost; it does not construct a general hypersurface measure.
-/

noncomputable section

namespace InfoGeometry.Physics.Candidates.RelativisticFMDInducedHypersurfaceMeasure

open Matrix MeasureTheory
open InfoGeometry.Physics.RelativisticFMDGaussianCovariance
open InfoGeometry.Physics.RelativisticDiracFMDLorentzBridge

local notation "SpatialPosition" => Fin 3 → ℝ
local notation "Event" => Fin 4 → ℝ
local notation "SpacetimeMatrix" => Matrix (Fin 4) (Fin 4) ℝ

/-- The `i`th coordinate tangent vector to the rest spatial slice. -/
def restSliceTangent (i : Fin 3) : Event :=
  ![0, if i = 0 then 1 else 0, if i = 1 then 1 else 0, if i = 2 then 1 else 0]

/-- The same tangent vector transported by the concrete Lorentz `x`-boost. -/
def boostedSliceTangent (rapidity : ℝ) (i : Fin 3) : Event :=
  lorentzEvent (lorentzBoostXMatrix rapidity) (restSliceTangent i)

/-- The three boosted coordinate tangents have Minkowski Gram matrix `-I₃`.
The negative sign is the spacelike signature; its negation is the positive
Riemannian metric induced on the hypersurface. -/
theorem boostedSliceTangent_minkowskiGram (rapidity : ℝ) (i j : Fin 3) :
    minkowskiPair (boostedSliceTangent rapidity i)
        (boostedSliceTangent rapidity j) = if i = j then -1 else 0 := by
  change minkowskiPair
      ((lorentzBoostXMatrix rapidity).mulVec (restSliceTangent i))
      ((lorentzBoostXMatrix rapidity).mulVec (restSliceTangent j)) = _
  calc
    _ = minkowskiPair (restSliceTangent i) (restSliceTangent j) :=
      lorentzBoostXMatrix_isLorentz rapidity _ _
    _ = _ := by
      fin_cases i <;> fin_cases j <;>
        norm_num [minkowskiPair, restSliceTangent]

/-- Coordinate matrix for the positive induced metric on the boosted slice. -/
def boostedSliceMetric (rapidity : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun i j => -minkowskiPair
    (boostedSliceTangent rapidity i) (boostedSliceTangent rapidity j)

/-- The induced metric in the transported coordinate frame is the identity. -/
theorem boostedSliceMetric_eq_one (rapidity : ℝ) :
    boostedSliceMetric rapidity = (1 : Matrix (Fin 3) (Fin 3) ℝ) := by
  ext i j
  simp only [boostedSliceMetric, Matrix.of_apply, Matrix.one_apply]
  rw [boostedSliceTangent_minkowskiGram]
  split_ifs <;> norm_num

/-- The square-root Gram determinant, which is the coordinate density of the
induced hypersurface volume form, is exactly one for this boost chart. -/
def boostedSliceVolumeDensity (rapidity : ℝ) : ℝ :=
  Real.sqrt (Matrix.det (boostedSliceMetric rapidity))

theorem boostedSliceVolumeDensity_eq_one (rapidity : ℝ) :
    boostedSliceVolumeDensity rapidity = 1 := by
  simp [boostedSliceVolumeDensity, boostedSliceMetric_eq_one]

/-- The chart's induced volume measure, defined from the Gram-determinant
density relative to Lebesgue measure on its spatial coordinates. -/
def inducedBoostedSliceMeasure (rapidity : ℝ) : Measure SpatialPosition :=
  volume.withDensity (fun _ : SpatialPosition =>
    ENNReal.ofReal (boostedSliceVolumeDensity rapidity))

/-- The transported boost coordinates have unit Gram density, so their
induced volume measure is exactly the coordinate Lebesgue measure. -/
theorem inducedBoostedSliceMeasure_eq_volume (rapidity : ℝ) :
    inducedBoostedSliceMeasure rapidity = volume := by
  rw [inducedBoostedSliceMeasure, boostedSliceVolumeDensity_eq_one]
  simp

/-- The scalar integral against the induced volume form of the boosted chart.
The measure is constructed from the square-root Gram determinant of the
actual induced metric, rather than postulated as a Lorentz-invariant measure. -/
def inducedBoostedSliceIntegral (rapidity : ℝ) (f : SpatialPosition → ℝ) : ℝ :=
  ∫ x : SpatialPosition, f x ∂ inducedBoostedSliceMeasure rapidity

/-- Integrating against the induced measure on the explicit boosted chart is
equal to the Lebesgue integral of the pullback profile. -/
theorem inducedBoostedSliceIntegral_eq_coordinateIntegral
    (rapidity : ℝ) (f : SpatialPosition → ℝ) :
    inducedBoostedSliceIntegral rapidity f = ∫ x : SpatialPosition, f x := by
  rw [inducedBoostedSliceIntegral, inducedBoostedSliceMeasure_eq_volume]

/-- The Gaussian norm on the boosted rest hypersurface, evaluated using its
induced volume form, equals the rest-slice Gaussian norm. -/
theorem induced_integral_boostedRestGaussian_sq {width : ℝ}
    (hwidth : 0 < width) (rapidity : ℝ) :
    inducedBoostedSliceIntegral rapidity
      (fun x : SpatialPosition =>
        covariantGaussian width
          (boostedRestUnitNormal rapidity)
          (boostedRestSpatialEvent rapidity 0)
          (boostedRestSpatialEvent rapidity x) ^ 2) =
      InfoGeometry.Analysis.RealGaussianPairIntegrals.productOverlap
        (fun _ : Fin 3 => width) (fun _ : Fin 3 => width) 0 0 := by
  rw [inducedBoostedSliceIntegral_eq_coordinateIntegral]
  exact integral_boostedRestGaussian_sq hwidth rapidity

/-! ## Lorentz-orbit closure of the rest-slice measure -/

/-- The `i`th coordinate tangent to the Lorentz image of the rest spatial
slice. -/
def lorentzSliceTangent (Λ : SpacetimeMatrix) (i : Fin 3) : Event :=
  lorentzEvent Λ (restSliceTangent i)

/-- Every Lorentz image of the rest slice has the same spacelike tangent Gram
matrix. This uses only preservation of the Minkowski pairing, not a choice of
time orientation. -/
theorem lorentzSliceTangent_minkowskiGram (Λ : SpacetimeMatrix)
    (hΛ : IsLorentz Λ) (i j : Fin 3) :
    minkowskiPair (lorentzSliceTangent Λ i) (lorentzSliceTangent Λ j) =
      if i = j then -1 else 0 := by
  change minkowskiPair (Λ.mulVec (restSliceTangent i))
      (Λ.mulVec (restSliceTangent j)) = _
  calc
    _ = minkowskiPair (restSliceTangent i) (restSliceTangent j) := hΛ _ _
    _ = _ := by
      fin_cases i <;> fin_cases j <;>
        norm_num [minkowskiPair, restSliceTangent]

/-- Coordinate metric on the Lorentz image of the rest slice. -/
def lorentzSliceMetric (Λ : SpacetimeMatrix) : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun i j => -minkowskiPair
    (lorentzSliceTangent Λ i) (lorentzSliceTangent Λ j)

/-- The induced Riemannian metric is the identity in the transported
coordinates for every Minkowski-pairing-preserving linear map. -/
theorem lorentzSliceMetric_eq_one (Λ : SpacetimeMatrix)
    (hΛ : IsLorentz Λ) :
    lorentzSliceMetric Λ = (1 : Matrix (Fin 3) (Fin 3) ℝ) := by
  ext i j
  simp only [lorentzSliceMetric, Matrix.of_apply, Matrix.one_apply]
  rw [lorentzSliceTangent_minkowskiGram Λ hΛ]
  split_ifs <;> norm_num

/-- Square-root Gram determinant for a general Lorentz image of the rest
slice. -/
def lorentzSliceVolumeDensity (Λ : SpacetimeMatrix) : ℝ :=
  Real.sqrt (Matrix.det (lorentzSliceMetric Λ))

theorem lorentzSliceVolumeDensity_eq_one (Λ : SpacetimeMatrix)
    (hΛ : IsLorentz Λ) :
    lorentzSliceVolumeDensity Λ = 1 := by
  simp [lorentzSliceVolumeDensity, lorentzSliceMetric_eq_one Λ hΛ]

/-- The measure induced by the Gram density on the Lorentz image of the rest
slice, expressed in the transported spatial coordinates. -/
def inducedLorentzSliceMeasure (Λ : SpacetimeMatrix) : Measure SpatialPosition :=
  volume.withDensity (fun _ : SpatialPosition =>
    ENNReal.ofReal (lorentzSliceVolumeDensity Λ))

/-- The induced measure on every Lorentz image of the rest slice equals
coordinate Lebesgue measure. -/
theorem inducedLorentzSliceMeasure_eq_volume (Λ : SpacetimeMatrix)
    (hΛ : IsLorentz Λ) :
    inducedLorentzSliceMeasure Λ = volume := by
  rw [inducedLorentzSliceMeasure, lorentzSliceVolumeDensity_eq_one Λ hΛ]
  simp

/-- Integrate a scalar profile against the induced measure on a Lorentz image
of the rest slice. -/
def inducedLorentzSliceIntegral (Λ : SpacetimeMatrix)
    (f : SpatialPosition → ℝ) : ℝ :=
  ∫ x : SpatialPosition, f x ∂ inducedLorentzSliceMeasure Λ

theorem inducedLorentzSliceIntegral_eq_coordinateIntegral
    (Λ : SpacetimeMatrix) (hΛ : IsLorentz Λ)
    (f : SpatialPosition → ℝ) :
    inducedLorentzSliceIntegral Λ f = ∫ x : SpatialPosition, f x := by
  rw [inducedLorentzSliceIntegral, inducedLorentzSliceMeasure_eq_volume Λ hΛ]

/-- Spatial coordinates transported by an arbitrary Lorentz map. -/
def lorentzRestSpatialEvent (Λ : SpacetimeMatrix) (x : SpatialPosition) : Event :=
  lorentzEvent Λ (restSpatialEvent x)

/-- Rest-slice unit normal transported by an arbitrary Lorentz map. This
definition does not assert preservation of future orientation. -/
def lorentzRestUnitNormal (Λ : SpacetimeMatrix) : Event :=
  lorentzEvent Λ restUnitNormal

/-- Pulling the covariant Gaussian back along any Lorentz image of the rest
slice recovers the rest profile pointwise. -/
theorem lorentzRestGaussian_pullback (Λ : SpacetimeMatrix)
    (hΛ : IsLorentz Λ) (width : ℝ) (center x : SpatialPosition) :
    covariantGaussian width (lorentzRestUnitNormal Λ)
        (lorentzRestSpatialEvent Λ center) (lorentzRestSpatialEvent Λ x) =
      covariantGaussian width restUnitNormal
        (restSpatialEvent center) (restSpatialEvent x) := by
  exact covariantGaussian_lorentz Λ hΛ width restUnitNormal
    (restSpatialEvent center) (restSpatialEvent x)

/-- The scalar covariant Gaussian amplitude normalized by its exact rest-slice
overlap. This normalization concerns the scalar envelope only; it does not
define a spinor phase or a positive-energy projection. -/
def normalizedLorentzRestGaussian (width : ℝ) (Λ : SpacetimeMatrix)
    (center x : SpatialPosition) : ℝ :=
  (Real.sqrt
    (InfoGeometry.Analysis.RealGaussianPairIntegrals.productOverlap
      (fun _ : Fin 3 => width) (fun _ : Fin 3 => width) center center))⁻¹ *
    covariantGaussian width (lorentzRestUnitNormal Λ)
      (lorentzRestSpatialEvent Λ center) (lorentzRestSpatialEvent Λ x)

/-- The squared FMD Gaussian has the same exact mass on every Lorentz image
of the rest slice when integrated against its induced Gram-determinant measure.
This covers Lorentz-transformed flat slices, not arbitrary curved
hypersurfaces. -/
theorem induced_integral_lorentzRestGaussian_sq {width : ℝ}
    (hwidth : 0 < width) (Λ : SpacetimeMatrix) (hΛ : IsLorentz Λ)
    (center : SpatialPosition) :
    inducedLorentzSliceIntegral Λ
      (fun x : SpatialPosition =>
        covariantGaussian width (lorentzRestUnitNormal Λ)
          (lorentzRestSpatialEvent Λ center) (lorentzRestSpatialEvent Λ x) ^ 2) =
      InfoGeometry.Analysis.RealGaussianPairIntegrals.productOverlap
        (fun _ : Fin 3 => width) (fun _ : Fin 3 => width) center center := by
  rw [inducedLorentzSliceIntegral_eq_coordinateIntegral Λ hΛ]
  calc
    (∫ x : SpatialPosition,
        covariantGaussian width (lorentzRestUnitNormal Λ)
          (lorentzRestSpatialEvent Λ center) (lorentzRestSpatialEvent Λ x) ^ 2) =
      ∫ x : SpatialPosition,
        InfoGeometry.Analysis.RealGaussianPairIntegrals.productEnvelope
          (fun _ : Fin 3 => width) center x *
        InfoGeometry.Analysis.RealGaussianPairIntegrals.productEnvelope
          (fun _ : Fin 3 => width) center x := by
        apply integral_congr_ae
        filter_upwards with x
        rw [lorentzRestGaussian_pullback Λ hΛ width center x]
        rw [show restUnitNormal = ![1, 0, 0, 0] by rfl]
        rw [covariantGaussian_rest_eq_fmdProductEnvelope]
        ring
    _ = InfoGeometry.Analysis.RealGaussianPairIntegrals.productOverlap
        (fun _ : Fin 3 => width) (fun _ : Fin 3 => width) center center :=
      InfoGeometry.Analysis.RealGaussianPairIntegrals.integral_product_pair
        (a := fun _ : Fin 3 => width) (b := fun _ : Fin 3 => width)
        (fun _ => hwidth) (fun _ => hwidth) center center

/-- Translating the Lorentz image of a rest slice by the same spacetime vector
for the Gaussian center and evaluation point preserves its exact induced mass.
The tangent Gram measure is unchanged by translation, while the Poincaré
covariance theorem identifies the translated profile pointwise with the
Lorentz-only profile. -/
theorem induced_integral_poincareLorentzRestGaussian_sq {width : ℝ}
    (hwidth : 0 < width) (Λ : SpacetimeMatrix) (hΛ : IsLorentz Λ)
    (a : Event) (center : SpatialPosition) :
    inducedLorentzSliceIntegral Λ
      (fun x : SpatialPosition =>
        covariantGaussian width (lorentzEvent Λ restUnitNormal)
          (poincareEvent Λ a (restSpatialEvent center))
          (poincareEvent Λ a (restSpatialEvent x)) ^ 2) =
      InfoGeometry.Analysis.RealGaussianPairIntegrals.productOverlap
        (fun _ : Fin 3 => width) (fun _ : Fin 3 => width) center center := by
  calc
    inducedLorentzSliceIntegral Λ
        (fun x : SpatialPosition =>
          covariantGaussian width (lorentzEvent Λ restUnitNormal)
            (poincareEvent Λ a (restSpatialEvent center))
            (poincareEvent Λ a (restSpatialEvent x)) ^ 2) =
      inducedLorentzSliceIntegral Λ
        (fun x : SpatialPosition =>
          covariantGaussian width (lorentzRestUnitNormal Λ)
            (lorentzRestSpatialEvent Λ center)
            (lorentzRestSpatialEvent Λ x) ^ 2) := by
        unfold inducedLorentzSliceIntegral
        apply integral_congr_ae
        filter_upwards with x
        calc
          _ = covariantGaussian width restUnitNormal
              (restSpatialEvent center) (restSpatialEvent x) ^ 2 :=
            congrArg (fun value : ℝ => value ^ 2)
              (covariantGaussian_poincare Λ hΛ a width restUnitNormal
                (restSpatialEvent center) (restSpatialEvent x))
          _ = covariantGaussian width (lorentzRestUnitNormal Λ)
              (lorentzRestSpatialEvent Λ center)
              (lorentzRestSpatialEvent Λ x) ^ 2 :=
            (congrArg (fun value : ℝ => value ^ 2)
              (lorentzRestGaussian_pullback Λ hΛ width center x)).symm
    _ = InfoGeometry.Analysis.RealGaussianPairIntegrals.productOverlap
        (fun _ : Fin 3 => width) (fun _ : Fin 3 => width) center center :=
      induced_integral_lorentzRestGaussian_sq hwidth Λ hΛ center

/-- The overlap-normalized scalar envelope has unit squared mass on every
Lorentz image of the rest slice, using the induced Gram-determinant measure. -/
theorem induced_integral_normalizedLorentzRestGaussian {width : ℝ}
    (hwidth : 0 < width) (Λ : SpacetimeMatrix) (hΛ : IsLorentz Λ)
    (center : SpatialPosition) :
    inducedLorentzSliceIntegral Λ
      (fun x : SpatialPosition => normalizedLorentzRestGaussian width Λ center x ^ 2) = 1 := by
  let overlap := InfoGeometry.Analysis.RealGaussianPairIntegrals.productOverlap
    (fun _ : Fin 3 => width) (fun _ : Fin 3 => width) center center
  have hoverlap : 0 < overlap := by
    dsimp [overlap]
    exact InfoGeometry.Analysis.RealGaussianPairIntegrals.productOverlap_pos
      (fun _ => hwidth) (fun _ => hwidth) center center
  calc
    inducedLorentzSliceIntegral Λ
        (fun x : SpatialPosition => normalizedLorentzRestGaussian width Λ center x ^ 2) =
      (Real.sqrt overlap)⁻¹ ^ 2 * inducedLorentzSliceIntegral Λ
        (fun x : SpatialPosition =>
          covariantGaussian width (lorentzRestUnitNormal Λ)
            (lorentzRestSpatialEvent Λ center) (lorentzRestSpatialEvent Λ x) ^ 2) := by
      unfold inducedLorentzSliceIntegral normalizedLorentzRestGaussian
      simp only [mul_pow]
      rw [integral_const_mul]
    _ = (Real.sqrt overlap)⁻¹ ^ 2 * overlap := by
      rw [induced_integral_lorentzRestGaussian_sq hwidth Λ hΛ center]
    _ = 1 := by
      dsimp [overlap]
      rw [inv_pow, Real.sq_sqrt hoverlap.le]
      field_simp [ne_of_gt hoverlap]
      rfl

#print axioms boostedSliceTangent_minkowskiGram
#print axioms boostedSliceMetric_eq_one
#print axioms boostedSliceVolumeDensity_eq_one
#print axioms inducedBoostedSliceMeasure_eq_volume
#print axioms induced_integral_boostedRestGaussian_sq
#print axioms lorentzSliceTangent_minkowskiGram
#print axioms lorentzSliceMetric_eq_one
#print axioms lorentzSliceVolumeDensity_eq_one
#print axioms inducedLorentzSliceMeasure_eq_volume
#print axioms induced_integral_lorentzRestGaussian_sq
#print axioms induced_integral_poincareLorentzRestGaussian_sq
#print axioms induced_integral_normalizedLorentzRestGaussian

end InfoGeometry.Physics.Candidates.RelativisticFMDInducedHypersurfaceMeasure
