/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import InfoGeometry.OperatorAlgebra.PeirceSpine.CyclotomicGaloisNilpotentSylvesterSynthesis
import InfoGeometry.Canonical.TwelveFoldCyclotomicNative
import InfoGeometry.Canonical.Cyclotomic24GaloisNative
import InfoGeometry.Canonical.NullConeP0HorizonIntertwiningBridge

/-!
# Cyclotomic field units and operator polynomial roots

Mathlib identifies the Galois groups of the twelfth and twenty-fourth
cyclotomic fields with the corresponding groups of units. The Peirce-spine
operator owner proves that powers by coprime natural exponents preserve the
operator polynomial kernels. These theorems connect those two facts by using
the unit attached to a field automorphism as the exponent. This is a power
label on an operator root; it does not define a Galois action on an arbitrary
operator ring.

The four-state clock and shift have a separate relation: their product is a
primitive eighth-root operator. It lies in the `Φ₈` kernel and not in the
`Φ₁₂` or `Φ₂₄` kernels.
-/

noncomputable section

namespace InfoGeometry.Canonical.CyclotomicOperatorGaloisBridge

open InfoGeometry.Canonical.TwelveFoldCyclotomicNative
open InfoGeometry.Canonical.Cyclotomic24GaloisNative
open InfoGeometry.OperatorAlgebra.PeirceSpine.CyclotomicGaloisNilpotentSylvesterSynthesis
open InfoGeometry.Canonical.NullConeP0HorizonIntertwiningBridge

/-- The Galois unit of any twelfth-cyclotomic automorphism indexes a
power of an operator `Φ₁₂` root that is again a `Φ₁₂` root. This statement
connects the field-side unit labels to the operator-side power theorem without
identifying the operator carrier with the cyclotomic field. -/
theorem opPhi12_root_power_indexed_by_cyclotomicGal
    {B : Type*} [Ring B] {X : B} (hX : opPhi12 X = 0)
    (σ : Gal(CyclotomicField 12 ℚ / ℚ)) :
    opPhi12 (X ^ (cyclotomic12_galEquivUnits σ).val.val) = 0 := by
  apply opPhi12_root_power_of_coprime hX
  exact ZMod.val_coe_unit_coprime (cyclotomic12_galEquivUnits σ)

/-- The Galois unit of any twenty-fourth-cyclotomic automorphism indexes a
power of an operator `Φ₂₄` root that is again a `Φ₂₄` root. This is a power
preservation theorem, not an action of the field Galois group on `B`. -/
theorem opPhi24_root_power_indexed_by_cyclotomicGal
    {B : Type*} [Ring B] {X : B} (hX : opPhi24 X = 0)
    (σ : Gal(CyclotomicField 24 ℚ / ℚ)) :
    opPhi24 (X ^ (cyclotomic24_galEquivUnits σ).val.val) = 0 := by
  apply opPhi24_root_power_of_coprime hX
  exact ZMod.val_coe_unit_coprime (cyclotomic24_galEquivUnits σ)

/-- Squaring a `Φ₂₄` operator root gives a `Φ₁₂` root, and the reduced
conductor-12 Galois label acts on that square by a power that remains in the
`Φ₁₂` kernel. This is the operator-side compatibility of the arithmetic
label reduction `W₂₄ → W₁₂`; it does not identify either Galois group with an
action on the ambient noncommutative ring. -/
theorem opPhi24_square_root_power_indexed_by_reduced_cyclotomicGal
    {B : Type*} [Ring B] {X : B} (hX : opPhi24 X = 0)
    (σ : Gal(CyclotomicField 24 ℚ / ℚ)) :
    opPhi12 ((X ^ 2) ^
      (cyclotomic12_galEquivUnits (cyclotomic24_galLabelTo12 σ)).val.val) = 0 := by
  have hX₂ : opPhi12 (X ^ 2) = 0 := by
    rw [← (opPhi12_neg_and_opPhi24_eq X).2]
    exact hX
  exact opPhi12_root_power_indexed_by_cyclotomicGal hX₂
    (cyclotomic24_galLabelTo12 σ)

/-- The clock-shift product is not a `Φ₁₂` root. -/
theorem clockShiftProd_not_opPhi12 : opPhi12 clockShiftProd ≠ 0 := by
  intro h
  have hU2 : clockShiftProd ^ 2 ≠ 0 := by
    intro hz
    have hU4 : clockShiftProd ^ 4 = 0 := by
      calc
        _ = (clockShiftProd ^ 2) ^ 2 := by exact pow_mul clockShiftProd 2 2
        _ = 0 := by rw [hz, zero_pow (by norm_num : 2 ≠ 0)]
    rw [clockShiftProd_pow_four] at hU4
    exact one_ne_zero (neg_eq_zero.mp hU4)
  apply hU2
  have hcalc : opPhi12 clockShiftProd = -(clockShiftProd ^ 2) := by
    rw [opPhi12, clockShiftProd_pow_four]
    noncomm_ring
  rw [h] at hcalc
  exact neg_eq_zero.mp hcalc.symm

/-- The clock-shift product is not a `Φ₂₄` root. Its `Φ₂₄` evaluation is
exactly three times the identity over `ℂ`. -/
theorem clockShiftProd_opPhi24_eval : opPhi24 clockShiftProd = 3 • 1 := by
  rw [opPhi24, clockShiftProd_pow_four]
  have hpow8 : clockShiftProd ^ 8 = 1 := by
    calc
      clockShiftProd ^ 8 = (clockShiftProd ^ 4) ^ 2 := pow_mul _ 4 2
      _ = (-1 : Matrix (Fin 4) (Fin 4) ℂ) ^ 2 := by rw [clockShiftProd_pow_four]
      _ = 1 := by noncomm_ring
  rw [hpow8]
  noncomm_ring

theorem clockShiftProd_not_opPhi24 : opPhi24 clockShiftProd ≠ 0 := by
  rw [clockShiftProd_opPhi24_eval]
  intro h
  have h00 := congrArg (fun A : Matrix (Fin 4) (Fin 4) ℂ => A 0 0) h
  norm_num at h00

end InfoGeometry.Canonical.CyclotomicOperatorGaloisBridge
