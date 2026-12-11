/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import Mathlib.Tactic.Abel
import Mathlib.Tactic.NoncommRing

set_option autoImplicit false

/-!
# Order-sensitive nilpotents from involutions and orthogonal idempotents

This candidate records algebraic identities over an arbitrary unital ring. It does not
assert a cyclotomic decomposition, a Galois action, or any analytic geometry.
-/

namespace NoncommutativeInvolutionNilpotents

variable {A : Type*} [Ring A]

/-- Anticommuting square roots of `1` and `-1` produce two square-zero elements. -/
theorem anticommuting_roots_give_nilpotents {E I : A}
    (hE : E * E = 1) (hI : I * I = -1) (hEI : E * I = -(I * E)) :
    (E + I) * (E + I) = 0 ∧ (E - I) * (E - I) = 0 := by
  have hIE : I * E = -(E * I) := by rw [hEI]; simp
  constructor
  · calc
      (E + I) * (E + I) = E * E + E * I + I * E + I * I := by noncomm_ring
      _ = 1 + E * I + -(E * I) + -1 := by rw [hE, hI, hIE]
      _ = 0 := by abel
  · calc
      (E - I) * (E - I) = E * E - E * I - I * E + I * I := by noncomm_ring
      _ = 1 - E * I - -(E * I) + -1 := by rw [hE, hI, hIE]
      _ = 0 := by abel

/-- The order of these nilpotents selects opposite `E * I` corners. -/
theorem nilpotent_products_select_corners {E I : A}
    (hE : E * E = 1) (hI : I * I = -1) (hEI : E * I = -(I * E)) :
    (E + I) * (E - I) = (2 : A) * (1 - E * I) ∧
    (E - I) * (E + I) = (2 : A) * (1 + E * I) := by
  have hIE : I * E = -(E * I) := by rw [hEI]; simp
  constructor
  · calc
      (E + I) * (E - I) = E * E - E * I + I * E - I * I := by noncomm_ring
      _ = 1 - E * I + -(E * I) - -1 := by rw [hE, hI, hIE]
      _ = (2 : A) * (1 - E * I) := by noncomm_ring
  · calc
      (E - I) * (E + I) = E * E + E * I - I * E - I * I := by noncomm_ring
      _ = 1 + E * I - -(E * I) - -1 := by rw [hE, hI, hIE]
      _ = (2 : A) * (1 + E * I) := by noncomm_ring

/-- An off-diagonal sandwich `p * x * q` is square-zero when the middle idempotents
are orthogonal in the order `q * p = 0`. -/
theorem sandwich_square_eq_zero {p q x : A}
    (hpxq : p * x * q = x) (hqp : q * p = 0) : x * x = 0 := by
  calc
    x * x = (p * x * q) * (p * x * q) := by rw [hpxq]
    _ = p * x * (q * p) * x * q := by noncomm_ring
    _ = 0 := by rw [hqp]; simp

/-- Products of incompatible matrix-corner sandwiches vanish, with the shared
middle idempotents appearing in the order forced by multiplication. -/
theorem incompatible_sandwiches_mul_eq_zero {p q r s x y : A}
    (hpxq : p * x * q = x) (hrys : r * y * s = y) (hqr : q * r = 0) :
    x * y = 0 := by
  calc
    x * y = (p * x * q) * (r * y * s) := by rw [hpxq, hrys]
    _ = p * x * (q * r) * y * s := by noncomm_ring
    _ = 0 := by rw [hqr]; simp

end NoncommutativeInvolutionNilpotents
