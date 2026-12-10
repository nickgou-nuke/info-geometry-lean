/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Algebra.Polynomial.BigOperators
set_option autoImplicit false

/-!
# Finite exponential moments and their polynomial annihilators

For a finite exponential signal, a polynomial vanishing at every frequency
annihilates every shifted moment. The carrier is a commutative ring, the
frequency type is finite, and the result is an exact coefficient identity.
-/

namespace InfoGeometry.Arithmetic.PronyHankelAnnihilation

open Polynomial

/-- The `m`th moment of a finite exponential signal with amplitudes `a` and
frequencies `z`. -/
def moment {R ι : Type*} [CommRing R] [Fintype ι]
    (a z : ι → R) (m : ℕ) : R :=
  ∑ j : ι, a j * z j ^ m

/-- A polynomial that vanishes at every frequency gives a linear recurrence
for all shifted moments of the corresponding finite exponential signal. -/
theorem polynomial_annihilates_moments
    {R ι : Type*} [CommRing R] [Fintype ι]
    (a z : ι → R) (q : Polynomial R)
    (hq : ∀ j : ι, q.eval (z j) = 0) (m : ℕ) :
    ∑ ℓ ∈ q.support, q.coeff ℓ * moment a z (m + ℓ) = 0 := by
  unfold moment
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_eq_zero
  intro j hj
  have hfactor :
      (∑ ℓ ∈ q.support, q.coeff ℓ * (a j * z j ^ (m + ℓ))) =
        a j * z j ^ m * q.eval (z j) := by
    rw [Polynomial.eval_eq_sum, Polynomial.sum_def]
    calc
      (∑ ℓ ∈ q.support, q.coeff ℓ * (a j * z j ^ (m + ℓ))) =
          ∑ ℓ ∈ q.support, a j * z j ^ m * (q.coeff ℓ * z j ^ ℓ) := by
            apply Finset.sum_congr rfl
            intro ℓ hℓ
            rw [pow_add]
            ring
      _ = a j * z j ^ m *
          (∑ ℓ ∈ q.support, q.coeff ℓ * z j ^ ℓ) := by rw [Finset.mul_sum]
  rw [hfactor, hq j, mul_zero]

/-- The product polynomial with the signal frequencies as roots annihilates
the signal moments. -/
theorem root_product_annihilates_moments
    {R ι : Type*} [CommRing R] [Fintype ι]
    (a z : ι → R) (m : ℕ) :
    ∑ ℓ ∈ (∏ j : ι, (Polynomial.X - Polynomial.C (z j))).support,
      (∏ j : ι, (Polynomial.X - Polynomial.C (z j))).coeff ℓ *
        moment a z (m + ℓ) = 0 := by
  apply polynomial_annihilates_moments a z
  intro j
  rw [Polynomial.eval_prod]
  apply Finset.prod_eq_zero (Finset.mem_univ j)
  simp

end InfoGeometry.Arithmetic.PronyHankelAnnihilation
