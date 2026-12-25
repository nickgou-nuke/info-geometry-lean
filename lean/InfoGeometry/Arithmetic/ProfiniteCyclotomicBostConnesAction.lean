/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import InfoGeometry.Arithmetic.PrimeCyclotomicGaloisGroupTower
import InfoGeometry.PureMath.FilteredColimitProjectiveLimit

/-!
# Profinite cyclotomic coordinates and the Bost--Connes-related group-algebra action

This file uses one inverse-limit unit `u` for two already-built finite-stage
actions:

* its coordinates at conductors `2` and `6` are read as automorphisms of the
  corresponding rational cyclotomic fields;
* its conductor-`6` coordinate acts on the matching finite group-algebra
  diagram stage by multiplication on `ZMod 6`.

The compatibility square is proved for the existing transported `6 -> 2`
unit-group map. The owner explicitly does not identify that map with restriction
along its chosen field embedding. This is a finite-stage compatibility theorem.
It does not prove the Kronecker--Weber
identification for the full maximal abelian extension, and it does not identify
the Drazin unipotent flow with a Picard--Vessiot group. Those are distinct
theorem contracts. Existing companion owners include
`PureMath.DrazinExponentialIntertwining` (square-zero exponential evolution),
`Canonical.MajoranaSpinCoherentVietaBridge` (root-permutation invariance), and
`Algebraic.FrobeniusGolayPerfection` (the binary Golay Frobenius certificate).
Those companion statements are separate: the Majorana result is symmetric
polynomial invariance under permutations, and the Golay result proves a
divisibility/order certificate. Neither identifies a field-theoretic Galois
group or supplies a joint action with the Drazin flow.
The field-tower maps used here belong to the fixed squarefree conductor spine
`2 -> 6 -> 30 -> ...`; the `ZHatUnits` argument has all divisibility
coordinates, but this owner does not construct a compatible cyclotomic field
tower at every conductor.
-/

noncomputable section

namespace InfoGeometry.Arithmetic.ProfiniteCyclotomicBostConnesAction

open InfoGeometry.Arithmetic.PrimeCyclotomicGaloisDirectedClosure
open InfoGeometry.Arithmetic.PrimeCyclotomicGaloisFieldTower
open InfoGeometry.Arithmetic.PrimeCyclotomicGaloisGroupTower
open InfoGeometry.PureMath.FilteredColimitProjectiveLimit

private def conductorTwo : ℕ+ := ⟨2, by norm_num⟩
private def conductorSix : ℕ+ := ⟨6, by norm_num⟩
private def conductorThirty : ℕ+ := ⟨30, by norm_num⟩

/-- Chinese-remainder decomposition of the finite unit group for coprime
moduli. For positive `m` and `n`, this is the corresponding finite
cyclotomic Galois-unit decomposition. -/
def zmodUnitsCrtEquiv (m n : ℕ) (hcop : Nat.Coprime m n) :
    (ZMod (m * n))ˣ ≃* (ZMod m)ˣ × (ZMod n)ˣ :=
  (Units.mapEquiv (ZMod.chineseRemainder hcop).toMulEquiv).trans MulEquiv.prodUnits

/-- Finite cyclotomic Galois group at conductor `30 = 6 * 5`, decomposed into
its two CRT unit channels. The field-to-unit identification is Mathlib's
finite cyclotomic equivalence; the second map is the ring-theoretic CRT
isomorphism. -/
def gal30CrtEquiv : (K30 ≃ₐ[ℚ] K30) ≃* (ZMod 6)ˣ × (ZMod 5)ˣ :=
  gal30EquivUnits.trans (zmodUnitsCrtEquiv 6 5 (by norm_num))

/-- The conductor-`2` coordinate of the compatible profinite unit system. -/
def zHatUnitAt2 : ZHatUnits →* (ZMod 2)ˣ where
  toFun u := u.val conductorTwo
  map_one' := rfl
  map_mul' _ _ := rfl

/-- The conductor-`6` coordinate of the compatible profinite unit system. -/
def zHatUnitAt6 : ZHatUnits →* (ZMod 6)ˣ where
  toFun u := u.val conductorSix
  map_one' := rfl
  map_mul' _ _ := rfl

/-- The conductor-`30` coordinate of the compatible profinite unit system. -/
def zHatUnitAt30 : ZHatUnits →* (ZMod 30)ˣ where
  toFun u := u.val conductorThirty
  map_one' := rfl
  map_mul' _ _ := rfl

/-- Read a profinite unit coordinate as a rational cyclotomic automorphism
at conductor `2`, through Mathlib's finite cyclotomic Galois equivalence. -/
def zHatGaloisAt2 : ZHatUnits →* (K2 ≃ₐ[ℚ] K2) :=
  gal2EquivUnits.symm.toMonoidHom.comp zHatUnitAt2

/-- Read a profinite unit coordinate as a rational cyclotomic automorphism
at conductor `6`, through Mathlib's finite cyclotomic Galois equivalence. -/
def zHatGaloisAt6 : ZHatUnits →* (K6 ≃ₐ[ℚ] K6) :=
  gal6EquivUnits.symm.toMonoidHom.comp zHatUnitAt6

/-- Read a profinite unit coordinate as a rational cyclotomic automorphism
at conductor `30`, through Mathlib's finite cyclotomic Galois equivalence. -/
def zHatGaloisAt30 : ZHatUnits →* (K30 ≃ₐ[ℚ] K30) :=
  gal30EquivUnits.symm.toMonoidHom.comp zHatUnitAt30

@[simp] theorem zHatGaloisAt2_unit_readback (u : ZHatUnits) :
    gal2EquivUnits (zHatGaloisAt2 u) = zHatUnitAt2 u := by
  simp [zHatGaloisAt2, zHatUnitAt2]

@[simp] theorem zHatGaloisAt6_unit_readback (u : ZHatUnits) :
    gal6EquivUnits (zHatGaloisAt6 u) = zHatUnitAt6 u := by
  simp [zHatGaloisAt6, zHatUnitAt6]

@[simp] theorem zHatGaloisAt30_unit_readback (u : ZHatUnits) :
    gal30EquivUnits (zHatGaloisAt30 u) = zHatUnitAt30 u := by
  simp [zHatGaloisAt30, zHatUnitAt30]

/-- The transported finite Galois-group map agrees with the corresponding
inverse-limit unit projection. This uses the actual compatibility field of
`ZHatUnits`; it is not asserted to be restriction along the selected field
embedding. -/
theorem zHatGaloisAt6_compatible_under_unit_transport (u : ZHatUnits) :
    gal6To2 (zHatGaloisAt6 u) = zHatGaloisAt2 u := by
  apply gal2EquivUnits.injective
  rw [gal6To2_unit_readback, zHatGaloisAt6_unit_readback,
    zHatGaloisAt2_unit_readback]
  change ZMod.unitsMap conductor_dvd_01 (u.val conductorSix) =
    u.val conductorTwo
  exact u.compat (by decide : (conductorTwo : ℕ) ∣ (conductorSix : ℕ))

/-- The transported `30 -> 6` Galois-group map agrees with the corresponding
inverse-limit unit projection. As above, this states compatibility of the
chosen unit-group models, not restriction along a field embedding. -/
theorem zHatGaloisAt30_compatible_under_unit_transport (u : ZHatUnits) :
    gal30To6 (zHatGaloisAt30 u) = zHatGaloisAt6 u := by
  apply gal6EquivUnits.injective
  rw [gal30To6_unit_readback, zHatGaloisAt30_unit_readback,
    zHatGaloisAt6_unit_readback]
  change ZMod.unitsMap conductor_dvd_12 (u.val conductorThirty) =
    u.val conductorSix
  exact u.compat (by decide : (conductorSix : ℕ) ∣ (conductorThirty : ℕ))

/-- At conductor `6`, the divisibility group-algebra diagram stage acts on a
group basis element by the same profinite unit coordinate that labels the
cyclotomic Galois automorphism. -/
theorem zHatUnitStageAlgEquiv_single_matches_galois
    (R : Type) [CommRing R] (u : ZHatUnits) (x : ZMod 6) :
    zHatUnitStageAlgEquiv R u ⟨⟨6, by norm_num⟩⟩
        (AddMonoidAlgebra.single x (1 : R)) =
      AddMonoidAlgebra.single
        ((gal6EquivUnits (zHatGaloisAt6 u) : ZMod 6) * x) (1 : R) := by
  simp only [zHatUnitStageAlgEquiv, zModUnitAddAut, zHatGaloisAt6_unit_readback,
    AddMonoidAlgebra.domCongr, AddMonoidAlgebra.mapDomainRingEquiv]
  exact AddMonoidAlgebra.mapDomain_single

/-- At conductor `30`, the divisibility group-algebra stage acts on basis
elements using the same profinite coordinate that labels the corresponding
finite cyclotomic Galois automorphism. -/
theorem zHatUnitStageAlgEquiv30_single_matches_galois
    (R : Type) [CommRing R] (u : ZHatUnits) (x : ZMod 30) :
    zHatUnitStageAlgEquiv R u ⟨⟨30, by norm_num⟩⟩
        (AddMonoidAlgebra.single x (1 : R)) =
      AddMonoidAlgebra.single
        ((gal30EquivUnits (zHatGaloisAt30 u) : ZMod 30) * x) (1 : R) := by
  simp only [zHatUnitStageAlgEquiv, zModUnitAddAut, zHatGaloisAt30_unit_readback,
    AddMonoidAlgebra.domCongr, AddMonoidAlgebra.mapDomainRingEquiv]
  exact AddMonoidAlgebra.mapDomain_single

end InfoGeometry.Arithmetic.ProfiniteCyclotomicBostConnesAction
