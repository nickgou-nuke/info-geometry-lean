/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/

import InfoGeometry.OperatorAlgebra.OperatorMobiusChart
import InfoGeometry.Algebraic.MatrixAutomorphyFactor

/-!
# Constructing operator automorphy on a preserved domain

The inputs are a native matrix representation of a group, a subset of the
coefficient semiring, genuine denominator units on that subset, and a proof
that the resulting fractions preserve it. From these inputs we construct the
native group action and the existing `MatrixAutomorphyFactor` interface.
Neither the action law nor the cocycle law is assumed.

A group representation into the matrix monoid already has inverse matrices:
`ρ(g⁻¹)` is the inverse of `ρ(g)`. No determinant or commutativity is used.
Domain preservation remains explicit; an arbitrary matrix group is not
asserted to preserve any analytic upper half-space.
-/

namespace InfoGeometry.OperatorAlgebra

open InfoGeometry.Algebraic.Cartan

variable {A G : Type*} [Semiring A] [Group G]

section Domain

variable (ρ : G →* Matrix (Fin 2) (Fin 2) A) (D : Set A)
  (U : G → D → Aˣ)
  (hU : ∀ (g : G) (z : D), (U g z : A) = mobiusDenominator (ρ g) z)
  (hD : ∀ (g : G) (z : D), mobiusFraction (ρ g) z (U g z) ∈ D)

include hU in
/-- Denominator certificates satisfy the ordered cocycle law because their
values do. They are not independent choices of automorphy factors. -/
theorem mobius_denominatorUnit_mul (g h : G) (z : D) :
    U (g * h) z =
      U g ⟨mobiusFraction (ρ h) z (U h z), hD h z⟩ * U h z := by
  apply Units.ext
  rw [hU, Units.val_mul, hU, map_mul]
  exact mobiusDenominator_mul (ρ g) (ρ h) z (U h z) (hU h z)

/-- The native group action on a subset with certified denominators and
proved preservation. No new geometric domain is postulated here. -/
@[instance_reducible] def mobiusDomainAction : MulAction G D where
  smul g z := ⟨mobiusFraction (ρ g) z (U g z), hD g z⟩
  one_smul z := by
    apply Subtype.ext
    change mobiusFraction (ρ 1) z (U 1 z) = (z : A)
    have hunit : U 1 z = 1 := by
      apply Units.ext
      simpa only [map_one, mobiusDenominator_one, Units.val_one] using hU 1 z
    rw [map_one, hunit, mobiusFraction_one]
  mul_smul g h z := by
    apply Subtype.ext
    change mobiusFraction (ρ (g * h)) z (U (g * h) z) =
      mobiusFraction (ρ g) (mobiusFraction (ρ h) z (U h z))
        (U g ⟨mobiusFraction (ρ h) z (U h z), hD h z⟩)
    rw [mobius_denominatorUnit_mul ρ D U hU hD g h z, map_mul]
    exact mobiusFraction_mul (ρ g) (ρ h) z (U h z) _ (hU h z)

/-- Construct the existing automorphy interface from matrix denominators.
The unit cocycle law is proved by affine composition, not supplied as data. -/
def mobiusAutomorphyFactor :
    letI := mobiusDomainAction ρ D U hU hD
    MatrixAutomorphyFactor G D Aˣ := by
  letI := mobiusDomainAction ρ D U hU hD
  exact
    { toFun := U
      map_one := fun z => by
        apply Units.ext
        simpa only [map_one, mobiusDenominator_one, Units.val_one] using hU 1 z
      map_mul := fun g h z => mobius_denominatorUnit_mul ρ D U hU hD g h z }

end Domain

section RightScaling

/-- A concrete representation that can carry noncommuting denominator values. -/
def rightScalingRepresentation (A : Type*) [Semiring A] :
    Aˣ →* Matrix (Fin 2) (Fin 2) A where
  toFun u := !![1, 0; 0, (u : A)]
  map_one' := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp
  map_mul' u v := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_two]

@[simp] theorem rightScaling_denominator (u : Aˣ) (z : A) :
    mobiusDenominator (rightScalingRepresentation A u) z = (u : A) := by
  simp [rightScalingRepresentation]

/-- The chart is right multiplication by the inverse unit. -/
@[simp] theorem rightScaling_fraction (u : Aˣ) (z : A) :
    mobiusFraction (rightScalingRepresentation A u) z u = z * (↑(u⁻¹) : A) := by
  simp [mobiusFraction, rightScalingRepresentation]

/-- A nonempty full-domain realization of the general construction. -/
@[instance_reducible] def rightScalingDomainAction (A : Type*) [Semiring A] :
    MulAction Aˣ (Set.univ : Set A) :=
  mobiusDomainAction (rightScalingRepresentation A) Set.univ (fun u _ => u)
    (fun u z => (rightScaling_denominator u z).symm) (fun _ _ => Set.mem_univ _)

/-- This concrete automorphy factor has value `u` and can therefore have
noncommuting values. It witnesses that the domain construction is inhabited. -/
def rightScalingAutomorphyFactor (A : Type*) [Semiring A] :
    letI := rightScalingDomainAction A
    MatrixAutomorphyFactor Aˣ (Set.univ : Set A) Aˣ :=
  mobiusAutomorphyFactor (rightScalingRepresentation A) Set.univ (fun u _ => u)
    (fun u z => (rightScaling_denominator u z).symm) (fun _ _ => Set.mem_univ _)

@[simp] theorem rightScalingAutomorphyFactor_apply (u : Aˣ) (z : (Set.univ : Set A)) :
    letI := rightScalingDomainAction A
    (rightScalingAutomorphyFactor A).toFun u z = u := by
  rfl

end RightScaling

end InfoGeometry.OperatorAlgebra
