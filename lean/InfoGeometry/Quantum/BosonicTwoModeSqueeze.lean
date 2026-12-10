/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import Mathlib.Algebra.Ring.Basic
import Mathlib.Tactic.NoncommRing

set_option autoImplicit false

/-!
# Two-mode squeeze algebra under a parity-mode change of variables

This file proves the finite associative-algebra identity behind the change
from two modes `(R,L)` to their sum and difference modes. It does not construct
bosonic Fock space, a vacuum state, a Gibbs density, or a continuum field.
-/

namespace InfoGeometry.Quantum.BosonicTwoModeSqueeze

variable {A : Type*} [Ring A]

/-- Sum mode for a pair of algebra elements. -/
def sumMode (x y : A) : A := x + y

/-- Difference mode for a pair of algebra elements. -/
def differenceMode (x y : A) : A := x - y

/-- The unnormalized quadratic difference of the sum and difference modes.
The first pair is the creation pair and the second pair is the annihilation
pair; the subtraction order is part of the definition. -/
def parityQuadraticDifference (createR createL annihilateR annihilateL : A) : A :=
  (sumMode createR createL) * (sumMode createR createL) -
      (sumMode annihilateR annihilateL) * (sumMode annihilateR annihilateL) -
    ((differenceMode createR createL) * (differenceMode createR createL) -
      (differenceMode annihilateR annihilateL) *
        (differenceMode annihilateR annihilateL))

/-- Without assuming that different modes commute, the sum/difference
quadratics give the symmetrized cross-mode products. -/
theorem parityQuadraticDifference_eq_symmetrized_pair
    (createR createL annihilateR annihilateL : A) :
    parityQuadraticDifference createR createL annihilateR annihilateL =
      2 • ((createR * createL + createL * createR) -
        (annihilateR * annihilateL + annihilateL * annihilateR)) := by
  simp only [parityQuadraticDifference, sumMode, differenceMode]
  noncomm_ring

/-- If the two creation modes commute and the two annihilation modes commute,
the symmetrized identity reduces to the ordered two-mode pair generator. -/
theorem parityQuadraticDifference_eq_pair_generator
    (createR createL annihilateR annihilateL : A)
    (hCreate : createR * createL = createL * createR)
    (hAnnihilate : annihilateR * annihilateL = annihilateL * annihilateR) :
    parityQuadraticDifference createR createL annihilateR annihilateL =
      4 • (createR * createL - annihilateR * annihilateL) := by
  rw [parityQuadraticDifference_eq_symmetrized_pair]
  rw [hCreate, hAnnihilate]
  noncomm_ring

/-- Exchanging the two mode labels fixes their sum mode. -/
theorem sumMode_swap (x y : A) :
    sumMode y x = sumMode x y := by
  simp [sumMode, add_comm]

/-- Exchanging the two mode labels reverses their difference mode. -/
theorem differenceMode_swap (x y : A) :
    differenceMode y x = -differenceMode x y := by
  simp [differenceMode, sub_eq_add_neg]

/-- The quadratic pair generator is invariant under exchanging the two mode
labels. This is the exact finite-algebraic content of survival of a quadratic
pair term under the mode-swap involution; it asserts nothing about a Fock
vacuum, an orbifold projection, or convergence of a state vector. -/
theorem parityQuadraticDifference_swap_modes
    (createR createL annihilateR annihilateL : A) :
    parityQuadraticDifference createL createR annihilateL annihilateR =
      parityQuadraticDifference createR createL annihilateR annihilateL := by
  unfold parityQuadraticDifference sumMode differenceMode
  noncomm_ring

end InfoGeometry.Quantum.BosonicTwoModeSqueeze
