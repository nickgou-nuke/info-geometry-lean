/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import InfoGeometry.Physics.NuclearFMDGaussianCoordinates
import InfoGeometry.Canonical.MadelungChiralEvolutionBridge
set_option autoImplicit false

/-!
# FMD centre labels in a real planar even-algebra carrier

At fixed Gaussian width, the FMD complex centre has an exact componentwise
encoding as a scalar-plus-bivector element of the repository's real planar
even algebra. This transports the already-proved coordinate injection only.
It does not construct an FMD wave function, identify spin/isospin amplitudes,
prove an overlap formula, or identify the planar phase with Krein grading.
-/

namespace InfoGeometry.Physics.NuclearFMDHestenesPlaneCoordinates

open InfoGeometry.Physics.NuclearFMDGaussianCoordinates
open InfoGeometry.Canonical.MadelungChiral

local notation "Position" => (Fin 3 → ℝ)
local notation "Momentum" => (Fin 3 → ℝ)

/-- The real-linear coordinate identification from `ℂ` to the underlying
scalar-plus-bivector plane. This records real and imaginary parts; it does not
assert a Clifford-algebra embedding beyond the carrier's existing operations. -/
def complexToHestenesPlane (z : ℂ) : HestenesBivectorPlane :=
  ⟨z.re, z.im⟩

/-- The FMD centre coordinate, read componentwise in the real planar carrier. -/
def complexCentrePlane (a : ℂ) (r : Position) (p : Momentum) :
    Fin 3 → HestenesBivectorPlane :=
  fun i => complexToHestenesPlane (complexCentre a r p i)

/-- The planar encoding preserves the real coordinate of each FMD centre. -/
theorem complexCentrePlane_scalar (a : ℂ) (r : Position) (p : Momentum) (i : Fin 3) :
    (complexCentrePlane a r p i).scalar = r i - a.im * p i := by
  simp [complexCentrePlane, complexToHestenesPlane, complexCentre_re]

/-- The planar encoding preserves the imaginary coordinate of each FMD centre. -/
theorem complexCentrePlane_bivector (a : ℂ) (r : Position) (p : Momentum) (i : Fin 3) :
    (complexCentrePlane a r p i).bivector = a.re * p i := by
  simp [complexCentrePlane, complexToHestenesPlane, complexCentre_im]

/-- At fixed width with positive real part, the real planar encoding is
injective in the physical position and momentum coordinates. -/
theorem complexCentrePlane_injective (a : ℂ) (ha : 0 < a.re) :
    Function.Injective (fun x : Position × Momentum =>
      complexCentrePlane a x.1 x.2) := by
  intro x y h
  have hz : complexCentre a x.1 x.2 = complexCentre a y.1 y.2 := by
    funext i
    apply Complex.ext
    · have hs := congrArg HestenesBivectorPlane.scalar (congrFun h i)
      simpa [complexCentrePlane, complexToHestenesPlane] using hs
    · have hb := congrArg HestenesBivectorPlane.bivector (congrFun h i)
      simpa [complexCentrePlane, complexToHestenesPlane] using hb
  exact complexCentre_injective a ha hz

end InfoGeometry.Physics.NuclearFMDHestenesPlaneCoordinates
