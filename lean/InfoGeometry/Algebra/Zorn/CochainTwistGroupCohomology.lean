/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/

import InfoGeometry.Algebra.Zorn.NativeGradedCochainTwist
import Mathlib.RepresentationTheory.Homological.GroupCohomology.LowDegree
set_option autoImplicit false

/-!
# Binary-twist associators in native third group cohomology

The coefficient of a reassociation in `Z2ThreeCochainBridge` is an explicit
multiplicative coboundary. Here it is placed in Mathlib's actual complex of
inhomogeneous group cochains and its actual third cohomology object.

For an additive abelian group `G` and a commutative ring `R`, the group is
`Multiplicative G`, the coefficient module is `Additive Rˣ`, and the action
is trivial. The scalar ring of the cohomology complex is `ℤ`; no logarithm
or scalar projection of the units is involved.

Mathlib's differential of a multiplicative two-cochain has the inverse of
the repository's associator convention. Consequently the inverse binary
cochain is the explicit primitive of the repository's associator. This
identification is proved before passing to the native cohomology quotient.

The native split-Zorn example has a nonzero cocycle whose value at the
three standard binary grades is `-1`, while its class in ordinary `H³`
is zero. This statement concerns this ordinary group-cohomology complex;
it makes no assertion about a restricted, relative, or analytic complex.
-/

noncomputable section

namespace InfoGeometry.Algebra.Zorn.CochainTwistGroupCohomology

open CategoryTheory groupCohomology
open InfoGeometry.Algebra.Zorn.Z2ThreeCochainBridge
open InfoGeometry.Algebra.Zorn.NativeGradedCochainTwist

variable {G R : Type} [AddCommGroup G] [CommRing R]

/-- The native trivial representation on the additive form of the unit group. -/
local notation "unitCoefficients" G:arg R:arg =>
  Rep.trivial ℤ (Multiplicative G) (Additive Rˣ)

/-- The explicit inverse binary cochain; inversion fixes the sign convention
between the repository's associator and Mathlib's inhomogeneous differential. -/
def inverseBinaryCochain (F : G → G → Rˣ) :
    Multiplicative G × Multiplicative G → Additive Rˣ :=
  fun g => Additive.ofMul ((F g.1.toAdd g.2.toAdd)⁻¹)

/-- The native low-degree differential of the inverse cochain is exactly
the multiplicative associator, with no change of its unit-valued coefficient. -/
theorem d_inverseBinaryCochain_apply (F : G → G → Rˣ) (x y z : G) :
    d₂₃ (unitCoefficients G R) (inverseBinaryCochain F)
        (Multiplicative.ofAdd x, Multiplicative.ofAdd y, Multiplicative.ofAdd z) =
      Additive.ofMul (associatorCochain F x y z) := by
  change
    Additive.ofMul ((F y z)⁻¹) - Additive.ofMul ((F (x + y) z)⁻¹) +
        Additive.ofMul ((F x (y + z))⁻¹) - Additive.ofMul ((F x y)⁻¹) =
      Additive.ofMul (associatorCochain F x y z)
  simp only [associatorCochain, ofMul_mul, ofMul_inv]
  abel

/-- The associator as an actual native degree-three cocycle. Its primitive
is `inverseBinaryCochain F`, transported by the native cochain isomorphism. -/
def associatorCocycle (F : G → G → Rˣ) :
    cocycles (unitCoefficients G R) 3 :=
  toCocycles (unitCoefficients G R) 2 3
    ((cochainsIso₂ (unitCoefficients G R)).inv (inverseBinaryCochain F))

/-- The underlying cochain of the constructed native cocycle is the original
associator coefficient at every triple. -/
theorem associatorCocycle_apply (F : G → G → Rˣ) (x y z : G) :
    (cochainsIso₃ (unitCoefficients G R)).hom
        (iCocycles (unitCoefficients G R) 3 (associatorCocycle F))
        (Multiplicative.ofAdd x, Multiplicative.ofAdd y, Multiplicative.ofAdd z) =
      Additive.ofMul (associatorCochain F x y z) := by
  change
    (((cochainsIso₂ (unitCoefficients G R)).inv ≫
        (inhomogeneousCochains (unitCoefficients G R)).toCycles 2 3 ≫
        (inhomogeneousCochains (unitCoefficients G R)).iCycles 3 ≫
        (cochainsIso₃ (unitCoefficients G R)).hom) (inverseBinaryCochain F))
        (Multiplicative.ofAdd x, Multiplicative.ofAdd y, Multiplicative.ofAdd z) = _
  rw [HomologicalComplex.toCycles_i_assoc, eq_d₂₃_comp_inv_assoc,
    Iso.inv_hom_id, Category.comp_id]
  exact d_inverseBinaryCochain_apply F x y z

/-- The associator class vanishes in Mathlib's actual third group cohomology,
because the displayed cocycle is the image of its explicit degree-two primitive. -/
theorem associator_class_eq_zero (F : G → G → Rˣ) :
    π (unitCoefficients G R) 3 (associatorCocycle F) = 0 := by
  change
    (((cochainsIso₂ (unitCoefficients G R)).inv ≫
        (inhomogeneousCochains (unitCoefficients G R)).toCycles 2 3 ≫
        (inhomogeneousCochains (unitCoefficients G R)).homologyπ 3)
      (inverseBinaryCochain F)) = 0
  rw [HomologicalComplex.toCycles_comp_homologyπ, Limits.comp_zero]
  exact LinearMap.zero_apply _

/-- The native split-Zorn reassociation is `-1` on the standard grade triple,
when read from the genuine group cocycle constructed from `nativeTwist`. -/
theorem nativeAssociatorCocycle_basis :
    (cochainsIso₃ (unitCoefficients Z2Grade ℝ)).hom
        (iCocycles (unitCoefficients Z2Grade ℝ) 3 (associatorCocycle nativeTwist))
        (Multiplicative.ofAdd ![1, 0, 0], Multiplicative.ofAdd ![0, 1, 0],
          Multiplicative.ofAdd ![0, 0, 1]) =
      Additive.ofMul (-1 : ℝˣ) := by
  rw [associatorCocycle_apply, nativeTwist_coboundary, splitCochain_associator_basis]

/-- This native cocycle is nonzero before passing to cohomology. -/
theorem nativeAssociatorCocycle_ne_zero :
    associatorCocycle nativeTwist ≠ 0 := by
  intro h
  let eval (c : cocycles (unitCoefficients Z2Grade ℝ) 3) :=
    (cochainsIso₃ (unitCoefficients Z2Grade ℝ)).hom
      (iCocycles (unitCoefficients Z2Grade ℝ) 3 c)
      (Multiplicative.ofAdd ![1, 0, 0], Multiplicative.ofAdd ![0, 1, 0],
        Multiplicative.ofAdd ![0, 0, 1])
  have hzero : eval 0 = 0 := by
    simp only [eval, map_zero]
    rfl
  have heq : eval 0 = eval (associatorCocycle nativeTwist) := congrArg eval h.symm
  have hvalue : (0 : Additive ℝˣ) = Additive.ofMul (-1 : ℝˣ) := by
    calc
      0 = eval 0 := hzero.symm
      _ = eval (associatorCocycle nativeTwist) := heq
      _ = Additive.ofMul (-1 : ℝˣ) := nativeAssociatorCocycle_basis
  have hunit := congrArg Additive.toMul hvalue
  have hreal := congrArg (fun u : ℝˣ => (u : ℝ)) hunit
  norm_num at hreal

/-- The same nonzero native split-Zorn cocycle represents zero in ordinary
third group cohomology with the specified trivial unit-valued coefficients. -/
theorem nativeAssociator_class_eq_zero :
    π (unitCoefficients Z2Grade ℝ) 3 (associatorCocycle nativeTwist) = 0 :=
  associator_class_eq_zero nativeTwist

end InfoGeometry.Algebra.Zorn.CochainTwistGroupCohomology
