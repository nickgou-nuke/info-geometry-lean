/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import Mathlib.Topology.Instances.AddCircle.Defs
import InfoGeometry.Arithmetic.ZetaCoordinateSymmetryBase
import InfoGeometry.External.Auto.KleinBottle

/-!
# Conjugate affine maps on the complex period cylinder

The carrier is Mathlib's literal additive quotient `ℂ ⧸ ℤ ∙ 2`, written
`AddCircle (2 : ℂ)`. Complex conjugation preserves the period subgroup and
therefore induces an additive endomorphism of this quotient.

The affine maps induced by `z ↦ 1 + conj z` and `z ↦ 1 - conj z` are both
continuous involutions of the cylinder. The first is free; the second fixes
the vertical families with real part `1/2` and `3/2`, which are distinct on
the cylinder. Representative formulas reuse the existing complex glide and
critical-reflection owners.

This file does not identify a further orbit quotient with a chosen Möbius
surface model and does not compute cohomology, characteristic classes, or
Euler characteristic.
-/

noncomputable section

namespace InfoGeometry.Topology.ComplexPeriodCylinder

open InfoGeometry.Arithmetic.ZetaCoordinateSymmetry (antiunitaryCriticalReflection)
open InfoGeometry.External.Auto.KleinBottle (G glide_reflection_sq)

/-- The complex plane modulo the horizontal period subgroup `2ℤ`. -/
abbrev Cylinder := AddCircle (2 : ℂ)

private theorem conjugation_preserves_periods :
    AddSubgroup.zmultiples (2 : ℂ) ≤
      (AddSubgroup.zmultiples (2 : ℂ)).comap
        (starRingEnd ℂ).toAddMonoidHom := by
  intro z hz
  change (starRingEnd ℂ) z ∈ AddSubgroup.zmultiples (2 : ℂ)
  obtain ⟨n, rfl⟩ := AddSubgroup.mem_zmultiples_iff.mp hz
  refine AddSubgroup.mem_zmultiples_iff.mpr ⟨n, ?_⟩
  rw [map_zsmul, map_ofNat]

/-- Conjugation descended through the native additive quotient map. -/
def conjugation : Cylinder →+ Cylinder :=
  QuotientAddGroup.map (AddSubgroup.zmultiples (2 : ℂ))
    (AddSubgroup.zmultiples (2 : ℂ)) (starRingEnd ℂ).toAddMonoidHom
    conjugation_preserves_periods

@[simp] theorem conjugation_mk (z : ℂ) :
    conjugation (z : Cylinder) = ((starRingEnd ℂ) z : Cylinder) := rfl

theorem conjugation_involutive : Function.Involutive conjugation := by
  intro point
  refine QuotientAddGroup.induction_on point ?_
  intro z
  simp only [conjugation_mk, starRingEnd_self_apply]

theorem conjugation_continuous : Continuous conjugation := by
  apply (QuotientAddGroup.isQuotientMap_mk
    (AddSubgroup.zmultiples (2 : ℂ))).continuous_iff.mpr
  change Continuous (fun z : ℂ => ((starRingEnd ℂ) z : Cylinder))
  exact QuotientAddGroup.continuous_mk.comp Complex.continuous_conj

/-- The cylinder glide induced by the existing lift `G z = conj z + 1`. -/
def glide (point : Cylinder) : Cylinder :=
  ((1 : ℂ) : Cylinder) + conjugation point

/-- The critical mirror induced by `antiunitaryCriticalReflection z`. -/
def criticalReflection (point : Cylinder) : Cylinder :=
  ((1 : ℂ) : Cylinder) - conjugation point

/-- The glide commutes with projection from its already-owned affine lift. -/
@[simp] theorem glide_mk (z : ℂ) : glide (z : Cylinder) = (G z : Cylinder) := by
  change ((1 : ℂ) : Cylinder) + ((star z : ℂ) : Cylinder) =
    ((star z : ℂ) : Cylinder) + ((1 : ℂ) : Cylinder)
  exact add_comm _ _

/-- The critical mirror commutes with projection from its already-owned lift. -/
@[simp] theorem criticalReflection_mk (z : ℂ) :
    criticalReflection (z : Cylinder) = (antiunitaryCriticalReflection z : Cylinder) := rfl

theorem glide_continuous : Continuous glide :=
  continuous_const.add conjugation_continuous

theorem criticalReflection_continuous : Continuous criticalReflection :=
  continuous_const.sub conjugation_continuous

/-- The lifted square is translation by `2`, which is zero in this quotient. -/
theorem glide_involutive : Function.Involutive glide := by
  intro point
  refine QuotientAddGroup.induction_on point ?_
  intro z
  rw [glide_mk, glide_mk, glide_reflection_sq]
  exact AddCircle.coe_add_period (2 : ℂ) z

theorem criticalReflection_involutive : Function.Involutive criticalReflection := by
  intro point
  refine QuotientAddGroup.induction_on point ?_
  intro z
  rw [criticalReflection_mk, criticalReflection_mk]
  simp [antiunitaryCriticalReflection]

/-- The glide has no fixed point on the actual cylinder quotient. -/
theorem glide_ne_self (point : Cylinder) : glide point ≠ point := by
  refine QuotientAddGroup.induction_on point ?_
  intro z hfixed
  rw [glide_mk] at hfixed
  have hperiod : G z - z ∈ AddSubgroup.zmultiples (2 : ℂ) :=
    QuotientAddGroup.eq_iff_sub_mem.mp hfixed
  obtain ⟨n, hn⟩ := AddSubgroup.mem_zmultiples_iff.mp hperiod
  have hre := congrArg Complex.re hn
  norm_num [zsmul_eq_mul, G] at hre
  have hnreal : (n : ℝ) * 2 = 1 := by linarith
  have hnint : n * (2 : ℤ) = 1 := by exact_mod_cast hnreal
  omega

/-- On the seam, the glide reverses the vertical coordinate. -/
theorem glide_mk_imaginary (t : ℝ) :
    glide ((Complex.I * (t : ℂ) : ℂ) : Cylinder) =
      ((1 - Complex.I * (t : ℂ) : ℂ) : Cylinder) := by
  rw [glide_mk]
  apply congrArg (fun z : ℂ => (z : Cylinder))
  simp [G]
  ring

/-- On the same seam, the critical mirror preserves the vertical coordinate. -/
theorem criticalReflection_mk_imaginary (t : ℝ) :
    criticalReflection ((Complex.I * (t : ℂ) : ℂ) : Cylinder) =
      ((1 + Complex.I * (t : ℂ) : ℂ) : Cylinder) := by
  rw [criticalReflection_mk]
  apply congrArg (fun z : ℂ => (z : Cylinder))
  simp [antiunitaryCriticalReflection]

/-- Every integer translate of the line with real part `1/2` consists of fixed cylinder points. -/
theorem criticalReflection_fixed_integer_translate (k : ℤ) (t : ℝ) :
    criticalReflection (((1 / 2 : ℂ) + (k : ℂ) + Complex.I * (t : ℂ) : ℂ) : Cylinder) =
      (((1 / 2 : ℂ) + (k : ℂ) + Complex.I * (t : ℂ) : ℂ) : Cylinder) := by
  rw [criticalReflection_mk]
  apply QuotientAddGroup.eq_iff_sub_mem.mpr
  apply AddSubgroup.mem_zmultiples_iff.mpr
  refine ⟨-k, ?_⟩
  simp [zsmul_eq_mul, antiunitaryCriticalReflection]
  ring

/-- The entire critical-line family is fixed by the critical mirror. -/
theorem criticalReflection_fixed_half (t : ℝ) :
    criticalReflection (((1 / 2 : ℂ) + Complex.I * (t : ℂ) : ℂ) : Cylinder) =
      (((1 / 2 : ℂ) + Complex.I * (t : ℂ) : ℂ) : Cylinder) := by
  simpa using criticalReflection_fixed_integer_translate 0 t

/-- The second fixed vertical family on the period-two cylinder. -/
theorem criticalReflection_fixed_three_halves (t : ℝ) :
    criticalReflection (((3 / 2 : ℂ) + Complex.I * (t : ℂ) : ℂ) : Cylinder) =
      (((3 / 2 : ℂ) + Complex.I * (t : ℂ) : ℂ) : Cylinder) := by
  convert criticalReflection_fixed_integer_translate 1 t using 1 <;> norm_num

/-- The two fixed vertical families are disjoint as sets of cylinder points. -/
theorem fixed_families_disjoint (t u : ℝ) :
    (((1 / 2 : ℂ) + Complex.I * (t : ℂ) : ℂ) : Cylinder) ≠
      (((3 / 2 : ℂ) + Complex.I * (u : ℂ) : ℂ) : Cylinder) := by
  intro heq
  have hperiod :
      ((1 / 2 : ℂ) + Complex.I * (t : ℂ)) -
          ((3 / 2 : ℂ) + Complex.I * (u : ℂ)) ∈
        AddSubgroup.zmultiples (2 : ℂ) :=
    QuotientAddGroup.eq_iff_sub_mem.mp heq
  obtain ⟨n, hn⟩ := AddSubgroup.mem_zmultiples_iff.mp hperiod
  have hre := congrArg Complex.re hn
  norm_num [zsmul_eq_mul] at hre
  have hnreal : (n : ℝ) * 2 = -1 := by linarith
  have hnint : n * (2 : ℤ) = -1 := by exact_mod_cast hnreal
  omega

/-- The critical mirror fails the fixed-point-free condition on the quotient. -/
theorem criticalReflection_not_free :
    ¬ ∀ point : Cylinder, criticalReflection point ≠ point := by
  intro hfree
  exact hfree _ (criticalReflection_fixed_half 0)

end InfoGeometry.Topology.ComplexPeriodCylinder
