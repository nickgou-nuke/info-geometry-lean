/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import InfoGeometry.Canonical.ZornFiniteVectorCalculus
import Mathlib.Algebra.MvPolynomial.PDeriv
import Mathlib.RingTheory.Derivation.Lie
set_option autoImplicit false

/-!
# Concrete polynomial spacetime carrier for two-potential readouts

This module starts the Cabibbo--Ferrari formalization on
`ℝ[t,x₁,x₂,x₃]`.  Derivatives are Mathlib's native polynomial partial
derivatives; this is a concrete algebraic carrier, not a record of assumed
derivative laws.  It proves the coordinate actions, mixed-partial
commutation, and the resulting instance of the repository's vector-calculus
operations.  It makes no claim about smooth functions or global gauge bundles.
-/

noncomputable section

namespace InfoGeometry.Canonical.ZornCabibboFerrariPolynomial

open InfoGeometry.Algebra
open InfoGeometry.Algebra.ZornVec3
open InfoGeometry.Canonical.ZornFiniteVectorCalculus

@[reducible] def SpacetimePoly := MvPolynomial (Fin 4) ℝ

def timeCoordinate : Fin 4 := 0

def spaceCoordinate (i : Fin 3) : Fin 4 := Fin.succ i

def timeVariable : SpacetimePoly := MvPolynomial.X timeCoordinate

def spaceVariable (i : Fin 3) : SpacetimePoly := MvPolynomial.X (spaceCoordinate i)

/-- Native coordinate partial derivatives commute on the four-variable
polynomial algebra. -/
theorem pderiv_commute (i j : Fin 4) (p : SpacetimePoly) :
    MvPolynomial.pderiv i (MvPolynomial.pderiv j p) =
      MvPolynomial.pderiv j (MvPolynomial.pderiv i p) := by
  classical
  let C : Derivation ℝ SpacetimePoly SpacetimePoly :=
    ⁅(MvPolynomial.pderiv i : Derivation ℝ SpacetimePoly SpacetimePoly),
      (MvPolynomial.pderiv j : Derivation ℝ SpacetimePoly SpacetimePoly)⁆
  have hC : C = 0 := by
    apply MvPolynomial.derivation_ext
    intro k
    fin_cases i <;> fin_cases j <;> fin_cases k <;>
      simp [C, Derivation.commutator_apply, MvPolynomial.pderiv_def]
  have hzero :
      MvPolynomial.pderiv i (MvPolynomial.pderiv j p) -
        MvPolynomial.pderiv j (MvPolynomial.pderiv i p) = 0 := by
    have h := Derivation.congr_fun hC p
    simpa [C, Derivation.commutator_apply] using h
  exact sub_eq_zero.mp hzero

/-- The four-dimensional derivative frame on the concrete polynomial ring.
Time is coordinate `0`; spatial coordinates are `1`, `2`, and `3`. -/
def polynomialFrame : DifferentialCarrier (R := SpacetimePoly) where
  timeDerivative := MvPolynomial.pderiv timeCoordinate
  spatialDerivative i := MvPolynomial.pderiv (spaceCoordinate i)
  time_add := fun x y => (MvPolynomial.pderiv timeCoordinate).map_add x y
  time_mul := fun x y => by
    simpa using (MvPolynomial.pderiv_mul (i := timeCoordinate) (f := x) (g := y))
  spatial_add := fun i x y =>
    (MvPolynomial.pderiv (spaceCoordinate i)).map_add x y
  spatial_neg := fun i x =>
    (MvPolynomial.pderiv (spaceCoordinate i)).map_neg x
  spatial_mul := fun i x y => by
    simpa using (MvPolynomial.pderiv_mul (i := spaceCoordinate i) (f := x) (g := y))
  spatial_commute := by
    intro i j x
    exact pderiv_commute (spaceCoordinate i) (spaceCoordinate j) x

theorem time_coordinate_derivative :
    polynomialFrame.timeDerivative timeVariable = 1 := by
  simp [polynomialFrame, timeVariable, timeCoordinate]

theorem spatial_coordinate_derivative (i j : Fin 3) :
    polynomialFrame.spatialDerivative i (spaceVariable j) = if i = j then 1 else 0 := by
  by_cases hij : i = j
  · subst j
    simp [polynomialFrame, spaceVariable, spaceCoordinate]
  · simp [polynomialFrame, spaceVariable, spaceCoordinate, hij,
      MvPolynomial.pderiv_X]

theorem spatial_derivative_of_time_coordinate (i : Fin 3) :
    polynomialFrame.spatialDerivative i timeVariable = 0 := by
  simp [polynomialFrame, timeVariable, timeCoordinate, spaceCoordinate]

theorem time_derivative_of_spatial_coordinate (i : Fin 3) :
    polynomialFrame.timeDerivative (spaceVariable i) = 0 := by
  simp [polynomialFrame, spaceVariable, timeCoordinate, spaceCoordinate]

theorem time_space_mixed_partials_commute (i : Fin 3) (p : SpacetimePoly) :
    polynomialFrame.spatialDerivative i (polynomialFrame.timeDerivative p) =
      polynomialFrame.timeDerivative (polynomialFrame.spatialDerivative i p) :=
  pderiv_commute (spaceCoordinate i) timeCoordinate p

local notation "Vec3" => ZornVec3 SpacetimePoly

/-- Spatial gradient formed from the actual three polynomial partials. -/
def spatialGradient (p : SpacetimePoly) : Vec3 :=
  fun i => polynomialFrame.spatialDerivative i p

/-- Electric field for the vector/axial two-potential convention. -/
def electricField (phiV : SpacetimePoly) (AV AA : Vec3) : Vec3 :=
  fun i => -(polynomialFrame.spatialDerivative i phiV +
    polynomialFrame.timeDerivative (AV i) + curl polynomialFrame AA i)

/-- Magnetic field for the vector/axial two-potential convention. -/
def magneticField (phiA : SpacetimePoly) (AV AA : Vec3) : Vec3 :=
  fun i => curl polynomialFrame AV i -
    polynomialFrame.spatialDerivative i phiA -
    polynomialFrame.timeDerivative (AA i)

/-- Electric-potential gauge shift, with the convention
`φ ↦ φ - ∂ₜΛ`, `A ↦ A + ∇Λ`. -/
def gaugeScalarShift (phi parameter : SpacetimePoly) : SpacetimePoly :=
  phi - polynomialFrame.timeDerivative parameter

/-- Vector-potential gauge shift, with the convention `A ↦ A + ∇Λ`. -/
def gaugeVectorShift (A : Vec3) (parameter : SpacetimePoly) : Vec3 :=
  fun i => A i + spatialGradient parameter i

private theorem partial_sub (i : Fin 3) (x y : SpacetimePoly) :
    polynomialFrame.spatialDerivative i (x - y) =
      polynomialFrame.spatialDerivative i x - polynomialFrame.spatialDerivative i y := by
  exact (MvPolynomial.pderiv (spaceCoordinate i)).map_sub x y

private theorem curl_add (v w : Vec3) :
    curl polynomialFrame (v + w) = curl polynomialFrame v + curl polynomialFrame w := by
  funext i
  fin_cases i
  · change polynomialFrame.spatialDerivative 1 (v 2 + w 2) -
      polynomialFrame.spatialDerivative 2 (v 1 + w 1) =
        (polynomialFrame.spatialDerivative 1 (v 2) -
          polynomialFrame.spatialDerivative 2 (v 1)) +
        (polynomialFrame.spatialDerivative 1 (w 2) -
          polynomialFrame.spatialDerivative 2 (w 1))
    rw [polynomialFrame.spatial_add, polynomialFrame.spatial_add]
    abel
  · change polynomialFrame.spatialDerivative 2 (v 0 + w 0) -
      polynomialFrame.spatialDerivative 0 (v 2 + w 2) =
        (polynomialFrame.spatialDerivative 2 (v 0) -
          polynomialFrame.spatialDerivative 0 (v 2)) +
        (polynomialFrame.spatialDerivative 2 (w 0) -
          polynomialFrame.spatialDerivative 0 (w 2))
    rw [polynomialFrame.spatial_add, polynomialFrame.spatial_add]
    abel
  · change polynomialFrame.spatialDerivative 0 (v 1 + w 1) -
      polynomialFrame.spatialDerivative 1 (v 0 + w 0) =
        (polynomialFrame.spatialDerivative 0 (v 1) -
          polynomialFrame.spatialDerivative 1 (v 0)) +
        (polynomialFrame.spatialDerivative 0 (w 1) -
          polynomialFrame.spatialDerivative 1 (w 0))
    rw [polynomialFrame.spatial_add, polynomialFrame.spatial_add]
    abel

/-- For the concrete polynomial field carrier, independent electric and
magnetic gauge shifts leave both Cabibbo--Ferrari field strengths unchanged.
The proof uses native mixed-partial commutation and `curl_gradient`; it does
not assume gauge invariance as a field. -/
theorem two_potential_fields_gauge_invariant
    (phiV phiA : SpacetimePoly) (AV AA : Vec3)
    (lambdaV lambdaA : SpacetimePoly) :
    electricField (gaugeScalarShift phiV lambdaV)
      (gaugeVectorShift AV lambdaV) (gaugeVectorShift AA lambdaA) =
        electricField phiV AV AA ∧
    magneticField (gaugeScalarShift phiA lambdaA)
      (gaugeVectorShift AV lambdaV) (gaugeVectorShift AA lambdaA) =
        magneticField phiA AV AA := by
  have hgradV : ∀ i, curl polynomialFrame (spatialGradient lambdaV) i = 0 := by
    intro i
    change curl polynomialFrame (gradient polynomialFrame lambdaV) i = 0
    exact congrFun (curl_gradient polynomialFrame lambdaV) i
  have hgradA : ∀ i, curl polynomialFrame (spatialGradient lambdaA) i = 0 := by
    intro i
    change curl polynomialFrame (gradient polynomialFrame lambdaA) i = 0
    exact congrFun (curl_gradient polynomialFrame lambdaA) i
  constructor
  · funext i
    change -(polynomialFrame.spatialDerivative i
        (phiV - polynomialFrame.timeDerivative lambdaV) +
      polynomialFrame.timeDerivative
        (AV i + spatialGradient lambdaV i) +
      curl polynomialFrame (AA + spatialGradient lambdaA) i) =
      -(polynomialFrame.spatialDerivative i phiV +
        polynomialFrame.timeDerivative (AV i) + curl polynomialFrame AA i)
    rw [partial_sub, polynomialFrame.time_add, curl_add]
    simp only [Pi.add_apply, hgradA i]
    rw [time_space_mixed_partials_commute]
    simp only [spatialGradient]
    ring
  · funext i
    change curl polynomialFrame (AV + spatialGradient lambdaV) i -
        polynomialFrame.spatialDerivative i
          (phiA - polynomialFrame.timeDerivative lambdaA) -
        polynomialFrame.timeDerivative
          (AA i + spatialGradient lambdaA i) =
      curl polynomialFrame AV i -
        polynomialFrame.spatialDerivative i phiA -
        polynomialFrame.timeDerivative (AA i)
    rw [curl_add]
    simp only [Pi.add_apply, hgradV i]
    rw [partial_sub, polynomialFrame.time_add, time_space_mixed_partials_commute]
    simp only [spatialGradient]
    ring

end InfoGeometry.Canonical.ZornCabibboFerrariPolynomial
