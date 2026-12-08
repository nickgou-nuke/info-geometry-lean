/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/

import InfoGeometry.Clifford.RealConformalGeometry
import InfoGeometry.Twistor.PluckerLorentzRealForm

/-!
# Native conformal coordinates in the existing Lorentzian Plücker real form

The real quadratic carrier `RealConformalGeometry.V24` is identified with the
existing `ConformalSix` coordinates by an explicit equivalence. The positive
conformal coordinate changes sign: `((p,m),x)` maps to
`(x₀,x₁,x₂,x₃,m,-p)`. This is the sign needed for the normalized null point to
agree with the existing Dirac-cone embedding and hence its Pauli graph frame.

The composite map reuses the established Lorentz conjugation and Klein form.
No additional real structure, spinor representation, Clifford classification,
or projective compactification is introduced here. `ConformalSix` is a plain
coordinate structure, so its equivalence is stated as `Equiv`; no new additive
or module instances are supplied for that owner.
-/

noncomputable section

namespace InfoGeometry.Twistor.RealConformalPlucker

open HestenesCl14
open InfoGeometry.Clifford.RealConformalGeometry
open InfoGeometry.Bridge.ZornConformalSixCone
open InfoGeometry.Canonical.PauliHestenesSpinMomentum
open InfoGeometry.Projective.KleinQuadricPlucker
open InfoGeometry.Projective.KleinQuadricPlucker.Plucker6
open InfoGeometry.Twistor.PluckerInfinityChart
open InfoGeometry.Twistor.PluckerLorentzRealForm

/-- Preserve the four spacetime coordinates in the existing Pauli carrier. -/
def spacetimePauli (x : V14) : PauliParavector where
  energy := x 0
  px := x 1
  py := x 2
  pz := x 3

@[simp] theorem minkowskiNormSq_spacetimePauli (x : V14) :
    (spacetimePauli x).minkowskiNormSq = Q14 x := by
  rw [Q14_coordinates]
  rfl

/-- The sign-preserving adapter between the two existing `(2,4)` forms. -/
def toConformalSix (X : V24) : ConformalSix where
  a0 := X.2 0
  ax := X.2 1
  ay := X.2 2
  az := X.2 3
  b0 := X.1.2
  bz := -X.1.1

/-- All six real coordinates are recovered explicitly. -/
def fromConformalSix (X : ConformalSix) : V24 :=
  ((-X.bz, X.b0), ![X.a0, X.ax, X.ay, X.az])

@[simp] theorem fromConformalSix_toConformalSix (X : V24) :
    fromConformalSix (toConformalSix X) = X := by
  apply Prod.ext
  · apply Prod.ext <;> simp [fromConformalSix, toConformalSix]
  · funext i
    fin_cases i <;> simp [fromConformalSix, toConformalSix]

@[simp] theorem toConformalSix_fromConformalSix (X : ConformalSix) :
    toConformalSix (fromConformalSix X) = X := by
  cases X
  simp [toConformalSix, fromConformalSix]

/-- A genuine equivalence of the existing real coordinate carriers. -/
def conformalSixEquiv : V24 ≃ ConformalSix where
  toFun := toConformalSix
  invFun := fromConformalSix
  left_inv := fromConformalSix_toConformalSix
  right_inv := toConformalSix_fromConformalSix

theorem toConformalSix_injective : Function.Injective toConformalSix :=
  conformalSixEquiv.injective

/-- The ambient quadratic forms agree with their declared signs. -/
theorem quadratic24_toConformalSix (X : V24) :
    quadratic24 (toConformalSix X) = Q24 X := by
  rw [Q24_coordinates]
  simp only [quadratic24, toConformalSix]
  ring

/-- The normalized native null point is the existing Dirac-cone point. -/
theorem toConformalSix_conformalPoint (x : V14) :
    toConformalSix (conformalPoint x) =
      diracConeEmbedding 1 (spacetimePauli x) := by
  simp only [toConformalSix, conformalPoint, diracConeEmbedding,
    spacetimePauli, one_mul]
  congr 1 <;>
    simp only [PauliParavector.minkowskiNormSq, Q14_coordinates] <;> ring

/-- The native real conformal carrier inside the existing complex Klein carrier. -/
def conformalPlucker (X : V24) : Plucker6 ℂ :=
  lorentzPlucker (toConformalSix X)

theorem conformalPlucker_injective : Function.Injective conformalPlucker :=
  lorentzPlucker_injective.comp toConformalSix_injective

/-- Every image is fixed by the owner's Lorentzian conjugation. -/
@[simp] theorem lorentzConjugation_conformalPlucker (X : V24) :
    lorentzConjugation (conformalPlucker X) = conformalPlucker X :=
  lorentzConjugation_lorentzPlucker (toConformalSix X)

/-- The owner's Klein polynomial is the negative of the native quadratic form. -/
theorem kleinQ_conformalPlucker (X : V24) :
    kleinQ (conformalPlucker X) = -(Q24 X : ℂ) := by
  rw [conformalPlucker, kleinQ_lorentzPlucker, quadratic24_toConformalSix]

/-- The normalized conformal point maps to the actual Pauli graph minors. -/
@[simp] theorem conformalPlucker_conformalPoint (x : V14) :
    conformalPlucker (conformalPoint x) =
      graphPlucker (spacetimePauli x).pauliMatrix := by
  rw [conformalPlucker, toConformalSix_conformalPoint,
    lorentzPlucker_diracConeEmbedding_one]

/-- The image lies in the normalized affine Plücker chart. -/
@[simp] theorem conformalPlucker_conformalPoint_p23 (x : V14) :
    (conformalPlucker (conformalPoint x)).p23 = 1 := by
  rw [conformalPlucker_conformalPoint]
  exact graphPlucker_p23 _

/-- The projective pairing recovers the full Lorentzian interval of any two events. -/
theorem normalizedInterval_conformalPoint (x y : V14) :
    normalizedInterval (conformalPlucker (conformalPoint x))
        (conformalPlucker (conformalPoint y)) = (Q14 (x - y) : ℂ) := by
  rw [conformalPlucker_conformalPoint, conformalPlucker_conformalPoint,
    normalizedInterval_pauli]
  simp only [spacetimePauli, Q14_coordinates, Pi.sub_apply]

end InfoGeometry.Twistor.RealConformalPlucker
