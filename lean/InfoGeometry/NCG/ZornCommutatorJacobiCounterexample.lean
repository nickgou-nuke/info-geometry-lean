/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/

import InfoGeometry.NCG.ZornCommutator
import InfoGeometry.NCG.AnomalyGradeGeneration
import Mathlib.Tactic

/-!
# Noncommutative Jacobi obstructions in the operator-valued Zorn algebra

The carrier is the repository's `OpZornMatrix` over a coefficient ring. The
general coordinate formula is proved for an arbitrary ring; a specialization
to the genuinely noncommutative coefficient ring `M₂(ℤ)` gives a concrete
failure of Jacobi on the full carrier. Sector-restricted Lie theorems are
unaffected.
-/

namespace InfoGeometry.NCG.ZornCommutatorJacobiCounterexample

open InfoGeometry.Canonical.AlbertCayleyDickson
open InfoGeometry.Canonical.AlbertCayleyDickson.SplitQuaternion
open InfoGeometry.Canonical.AlbertCayleyDickson.SplitQuaternion.OpZornMatrix
open InfoGeometry.NCG.ZornCommutator
open InfoGeometry.NCG.AnomalyGradeGeneration

namespace GeneralCoefficient

variable {A : Type*} [Ring A]

/-- The upper `x`-coordinate vector embedded in the operator-valued Zorn
carrier over a general coefficient ring. -/
def upperX (c : A) : OpZornMatrix A := ⟨0, ⟨c, 0, 0⟩, 0, 0⟩

/-- The upper `y`-coordinate vector embedded in the operator-valued Zorn
carrier over a general coefficient ring. -/
def upperY (c : A) : OpZornMatrix A := ⟨0, ⟨0, c, 0⟩, 0, 0⟩

/-- The lower `x`-coordinate vector embedded in the operator-valued Zorn
carrier over a general coefficient ring. -/
def lowerX (c : A) : OpZornMatrix A := ⟨0, 0, ⟨c, 0, 0⟩, 0⟩

/-- For the ordered upper-`x`, upper-`y`, lower-`x` input family, the full
Jacobiator has only an upper-`y` Peirce component even over a noncommutative
coefficient ring. Coefficient ordering changes the value of that component,
but activates none of the other three components. -/
theorem jacobiator_exact_noncommutative (a b c : A) :
    zornJacobiator (upperX a) (upperY b) (lowerX c) =
      ⟨0, ⟨0,
        (-4 : ℤ) • (c * (a * b)) +
          (-4 : ℤ) • (c * (b * a)) +
          (-4 : ℤ) • (a * (b * c)) +
          (-4 : ℤ) • (b * (a * c)) +
          a * (c * b) + b * (c * a), 0⟩, 0, 0⟩ := by
  ext <;> (simp [zornJacobiator, opCommutator, upperX, upperY, lowerX,
    OpVec3.dot, OpVec3.skewCross, OpVec3.naiveCross,
    OpVec3.leftScale, OpVec3.rightScale] <;> noncomm_ring)

/-- Full Jacobiator formula for this input family over a commutative
coefficient ring. The defect lies entirely in the upper-`y` Peirce direction
and has coefficient `-14abc`; no noncommutativity assumption on the
coefficient ring is involved. -/
theorem jacobiator_exact_commutative {A : Type*} [CommRing A] (a b c : A) :
    zornJacobiator (upperX a) (upperY b) (lowerX c) =
      ⟨0, ⟨0, (-14 : A) * (a * b * c), 0⟩, 0, 0⟩ := by
  ext <;> (simp [zornJacobiator, opCommutator, upperX, upperY, lowerX,
    OpVec3.dot, OpVec3.skewCross, OpVec3.naiveCross,
    OpVec3.leftScale, OpVec3.rightScale] <;> ring)

/-- Exact Jacobi locus for this commutative input family. The obstruction
vanishes precisely when the characteristic-sensitive coefficient `14abc`
vanishes; this includes rings with zero divisors as well as positive
characteristic. -/
theorem jacobiator_eq_zero_iff_commutative_coefficient_eq_zero
    {A : Type*} [CommRing A] (a b c : A) :
    zornJacobiator (upperX a) (upperY b) (lowerX c) = 0 ↔
      (-14 : A) * (a * b * c) = 0 := by
  rw [jacobiator_exact_commutative]
  constructor
  · intro h
    have hy := congrArg (fun X : OpZornMatrix A => X.v.y) h
    simpa using hy
  · intro h
    ext <;> simp [h]

end GeneralCoefficient

abbrev CoefficientOperator := Matrix (Fin 2) (Fin 2) ℤ

def e11 : CoefficientOperator := !![1, 0; 0, 0]
def e12 : CoefficientOperator := !![0, 1; 0, 0]
def e21 : CoefficientOperator := !![0, 0; 1, 0]

def upperX (c : CoefficientOperator) : OpZornMatrix CoefficientOperator :=
  ⟨0, ⟨c, 0, 0⟩, 0, 0⟩

def upperY (c : CoefficientOperator) : OpZornMatrix CoefficientOperator :=
  ⟨0, ⟨0, c, 0⟩, 0, 0⟩

def lowerX (c : CoefficientOperator) : OpZornMatrix CoefficientOperator :=
  ⟨0, 0, ⟨c, 0, 0⟩, 0⟩

/-- The coefficient matrix units fail to commute in `M₂(ℤ)`. -/
theorem coefficient_units_noncommute : e11 * e21 ≠ e21 * e11 := by
  decide

/-- Exact nonzero `v.y` component of the commutator Jacobiator on three
matrix-operator-supported Zorn elements. -/
theorem jacobiator_component :
    (zornJacobiator (upperX e11) (upperY e21) (lowerX e12)).v.y =
      !![-3, 0; 0, -4] := by
  change (zornJacobiator (GeneralCoefficient.upperX e11)
    (GeneralCoefficient.upperY e21) (GeneralCoefficient.lowerX e12)).v.y = _
  rw [GeneralCoefficient.jacobiator_exact_noncommutative]
  decide

/-- Exact value of the Jacobiator for the matrix-unit triple. All diagonal
corners and the lower off-diagonal corner vanish; the obstruction is supported
entirely in the upper off-diagonal Peirce component. -/
theorem jacobiator_exact_value :
    zornJacobiator (upperX e11) (upperY e21) (lowerX e12) =
      ⟨0, ⟨0, !![-3, 0; 0, -4], 0⟩, 0, 0⟩ := by
  ext <;> simp [jacobiator_component] <;>
    all_goals (rename_i i j; fin_cases i <;> fin_cases j <;> decide)

/-- The same input pattern already violates Jacobi over the commutative ring
`ℤ`: its Jacobiator is exactly the upper off-diagonal element with coefficient
`-14`. This separates intrinsic nonassociativity of the Zorn carrier from
noncommutativity of its coefficient ring. -/
theorem commutative_integer_jacobiator_exact_value :
    zornJacobiator
      (GeneralCoefficient.upperX (1 : ℤ))
      (GeneralCoefficient.upperY 1)
      (GeneralCoefficient.lowerX 1) =
        ⟨0, ⟨0, -14, 0⟩, 0, 0⟩ := by
  decide

/-- The full operator-valued Zorn commutator does not satisfy Jacobi on all
triples, even with genuinely noncommuting matrix coefficients. -/
theorem commutator_not_jacobi_on_full_operator_zorn :
    zornJacobiator (upperX e11) (upperY e21) (lowerX e12) ≠ 0 := by
  intro h
  rw [jacobiator_exact_value] at h
  have hy := congrArg (fun X : OpZornMatrix CoefficientOperator => X.v.y) h
  have h00 := congrArg (fun M : CoefficientOperator => M 0 0) hy
  norm_num at h00

/-- Consequently the commutator Jacobi identity cannot hold universally on
the full operator-valued Zorn carrier. -/
theorem not_universally_jacobi :
    ¬ ∀ X Y Z : OpZornMatrix CoefficientOperator,
      zornJacobiator X Y Z = 0 := by
  intro h
  exact commutator_not_jacobi_on_full_operator_zorn (h _ _ _)

end InfoGeometry.NCG.ZornCommutatorJacobiCounterexample
