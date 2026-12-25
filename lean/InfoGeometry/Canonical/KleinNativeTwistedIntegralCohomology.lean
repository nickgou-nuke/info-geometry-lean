/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import InfoGeometry.Canonical.KleinIntegralLatticeQuantization

noncomputable section
namespace InfoGeometry.Canonical.KleinNativeTwistedIntegralCohomology

open CategoryTheory groupCohomology
open InfoGeometry.Canonical.KleinPresentedGroup
open InfoGeometry.Canonical.KleinBerezinianCocycle
open InfoGeometry.Canonical.KleinIntegralLatticeQuantization
open InfoGeometry.Topology.KleinQuotientDeckInvariants
open scoped InfoGeometry.Topology.KleinDeckRepresentation

/-- Native integer orientation representation. The glide acts by -1,
the transverse translation by +1. -/
def orientationRho : Representation ℤ KleinGroup ℤ where
  toFun g :=
    { toFun := fun x => orientation g * x
      map_add' x y := by ring
      map_smul' c x := by change orientation g * (c*x) = c*(orientation g*x); ring }
  map_one' := by
    apply LinearMap.ext
    intro x
    change orientation 1 * x = x
    unfold orientation glideCoordinate
    rw [map_one]
    change signZ 0 * x = x
    norm_num [signZ]
  map_mul' g h := by
    apply LinearMap.ext
    intro x
    change orientation (g*h) * x = orientation g * (orientation h*x)
    rw [orientation_mul, mul_assoc]

abbrev OrientationCoefficients := Rep.of orientationRho

/-- The arithmetic lattice cocycle lives in actual mathlib H² with
orientation-twisted integral coefficients. -/
def nativeIntegralCocycle (k : ℤ) : cocycles₂ OrientationCoefficients :=
  ⟨fun p => latticeCocycle k p.1 p.2,
    (mem_cocycles₂_iff _).2 (by
      intro g h j
      exact lattice_cocycle_law k g h j)⟩

def integralClass (k : ℤ) : H2 OrientationCoefficients :=
  H2π OrientationCoefficients (nativeIntegralCocycle k)

theorem integralClass_eq_zero_iff (k : ℤ) : integralClass k = 0 ↔ k = 0 := by
  rw [integralClass, H2π_eq_zero_iff]
  constructor
  · intro h
    obtain ⟨f,hf⟩ := h
    exact integral_not_coboundary k f (fun g j => congrFun hf (g,j))
  · rintro rfl
    refine ⟨0, ?_⟩
    funext p
    change orientation p.1 * 0 - 0 + 0 = latticeCocycle 0 p.1 p.2
    simp [latticeCocycle]

theorem integralClass_eq_iff (k l : ℤ) : integralClass k = integralClass l ↔ k = l := by
  change H2π OrientationCoefficients (nativeIntegralCocycle k) =
    H2π OrientationCoefficients (nativeIntegralCocycle l) ↔ k = l
  rw [H2π_eq_iff]
  have he : (⇑(nativeIntegralCocycle k) - ⇑(nativeIntegralCocycle l)) =
      (⇑(nativeIntegralCocycle (k-l))) := by
    funext p
    change latticeCocycle k p.1 p.2 - latticeCocycle l p.1 p.2 =
      latticeCocycle (k-l) p.1 p.2
    unfold latticeCocycle
    ring
  rw [he, ← H2π_eq_zero_iff]
  exact (integralClass_eq_zero_iff (k-l)).trans sub_eq_zero

end InfoGeometry.Canonical.KleinNativeTwistedIntegralCohomology
