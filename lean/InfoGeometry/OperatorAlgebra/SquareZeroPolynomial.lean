/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import Mathlib.Algebra.Polynomial.AlgebraMap
import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.RingTheory.Nilpotent.Exp
import Mathlib.Tactic.NoncommRing

/-!
# Polynomial evaluation along square-zero operator directions

The ambient algebra is allowed to be noncommutative. Exact first-order
polynomial evaluation at a base `x` uses the explicit hypothesis `Commute x N`.
The scalar-base specialization therefore applies to every square-zero operator.

A Peirce shear is a different exact identity: if `P * N = N` and `N * P = 0`,
then `P + N` is idempotent and its polynomial response is the divided difference
`F.eval 1 - F.eval 0`. No differentiability or convergence assumption is hidden
in either algebraic statement. The exponential below is Mathlib's finite
nilpotent exponential, not a newly defined analytic exponential.
-/

namespace InfoGeometry.OperatorAlgebra.SquareZeroPolynomial

open Polynomial

section PureRingPeirceShear

variable {A : Type*} [Ring A]

/-- The two directional Peirce relations already force square-zero
nilpotency over any ring `[Ring A]`. In particular, nonzero is a separate condition. -/
theorem sq_zero_of_peirce_relations {P N : A}
    (hPN : P * N = N) (hNP : N * P = 0) : N * N = 0 := by
  calc
    N * N = N * (P * N) := by rw [hPN]
    _ = (N * P) * N := (mul_assoc N P N).symm
    _ = 0 := by rw [hNP, zero_mul]

/-- Adding one oriented off-diagonal corner to an idempotent gives an
idempotent over any ring `[Ring A]` even though the two operators need not commute. -/
theorem add_idempotent_of_peirce_relations {P N : A} (hP : P * P = P)
    (hPN : P * N = N) (hNP : N * P = 0) :
    (P + N) * (P + N) = P + N := by
  have hN := sq_zero_of_peirce_relations hPN hNP
  noncomm_ring [hP, hPN, hNP, hN]

end PureRingPeirceShear

section Polynomial

variable {R A : Type*} [CommRing R] [Ring A] [Algebra R A]

/-- Exact polynomial Taylor evaluation when the base commutes with the
square-zero direction; the ambient algebra need not be commutative. -/
theorem aeval_add_of_commute_sq_zero (F : R[X]) {x N : A}
    (hxN : Commute x N) (hN : N * N = 0) :
    aeval (x + N) F = aeval x F + aeval x F.derivative * N := by
  have step (q : R[X])
      (hq : aeval (x + N) q = aeval x q + aeval x q.derivative * N) :
      aeval (x + N) (q * X) =
        aeval x (q * X) + aeval x (q * X).derivative * N := by
    simp only [aeval_mul, aeval_X, derivative_mul, derivative_X, mul_one,
      map_add, hq]
    noncomm_ring [hxN.symm.eq, hN]
  refine Polynomial.induction_on F ?_ ?_ ?_
  · intro r
    simp
  · intro p q hp hq
    simp only [aeval_add, derivative_add, hp, hq, add_mul]
    abel
  · intro n r ih
    simpa only [pow_succ, mul_assoc] using step (C r * X ^ n) ih

/-- At a central scalar base, every square-zero direction gives an exact
first-order formula with the native formal polynomial derivative. -/
theorem aeval_scalar_add_sq_zero (F : R[X]) (r : R) {N : A}
    (hN : N * N = 0) :
    aeval (algebraMap R A r + N) F =
      algebraMap R A (F.eval r) + F.derivative.eval r • N := by
  simpa only [aeval_algebraMap_apply_eq_algebraMap_eval, Algebra.smul_def] using
    aeval_add_of_commute_sq_zero F (Algebra.commutes r N) hN

/-- On a right annihilator of `x`, polynomial evaluation at `x` reduces to
the constant coefficient. No commutation or nilpotency condition on `y` is
needed: every positive power of `x` vanishes after multiplication by `y`. -/
theorem aeval_mul_of_mul_eq_zero (p : R[X]) {x y : A} (hxy : x * y = 0) :
    aeval x p * y = algebraMap R A (p.eval 0) * y := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
      rw [Polynomial.aeval_add, Polynomial.eval_add, map_add, add_mul, hp, hq]
      noncomm_ring
  | monomial n r =>
      cases n with
      | zero => simp
      | succ n =>
          have hpow : x ^ (n + 1) * y = 0 := by
            calc
              x ^ (n + 1) * y = x ^ n * (x * y) := by rw [pow_succ, mul_assoc]
              _ = 0 := by rw [hxy, mul_zero]
          calc
            aeval x (Polynomial.monomial (n + 1) r) * y =
                algebraMap R A r * (x ^ (n + 1) * y) := by
                  rw [Polynomial.aeval_monomial]
                  noncomm_ring
            _ = 0 := by rw [hpow, mul_zero]
            _ = algebraMap R A ((Polynomial.monomial (n + 1) r).eval 0) * y := by
                  simp [Polynomial.eval_monomial]

/-- Polynomial evaluation at an idempotent is determined by the values at
zero and one, inside the full ambient algebra. -/
theorem aeval_idempotent (F : R[X]) {P : A} (hP : P * P = P) :
    aeval P F = algebraMap R A (F.eval 0) + (F.eval 1 - F.eval 0) • P := by
  have step (q : R[X])
      (hq : aeval P q =
        algebraMap R A (q.eval 0) + (q.eval 1 - q.eval 0) • P) :
      aeval P (q * X) =
        algebraMap R A ((q * X).eval 0) +
          ((q * X).eval 1 - (q * X).eval 0) • P := by
    simp only [aeval_mul, aeval_X, eval_mul, eval_X, mul_zero, mul_one,
      map_zero, sub_zero, zero_add, hq, Algebra.smul_def, map_sub]
    noncomm_ring [hP]
  refine Polynomial.induction_on F ?_ ?_ ?_
  · intro r
    simp
  · intro p q hp hq
    simp only [eval_add, hp, hq, Algebra.smul_def, map_add, map_sub]
    noncomm_ring
  · intro n r ih
    simpa only [pow_succ, mul_assoc] using step (C r * X ^ n) ih

/-- Exact polynomial response to an oriented Peirce shear. Its coefficient
is the divided difference at zero and one, not `F.derivative.eval 1`. -/
theorem aeval_peirce_shear (F : R[X]) {P N : A} (hP : P * P = P)
    (hPN : P * N = N) (hNP : N * P = 0) :
    aeval (P + N) F = aeval P F + (F.eval 1 - F.eval 0) • N := by
  rw [aeval_idempotent F (add_idempotent_of_peirce_relations hP hPN hNP),
    aeval_idempotent F hP, smul_add]
  abel

/-- The whole scalar-parameter Peirce shear has exact polynomial response,
with no limit or remainder construction. -/
theorem aeval_peirce_smul_shear (F : R[X]) (t : R) {P N : A}
    (hP : P * P = P) (hPN : P * N = N) (hNP : N * P = 0) :
    aeval (P + t • N) F = aeval P F + (F.eval 1 - F.eval 0) • (t • N) := by
  apply aeval_peirce_shear F hP
  · rw [mul_smul_comm, hPN]
  · rw [smul_mul_assoc, hNP, smul_zero]

end Polynomial

section NoncommutativeResidual

variable {A : Type*} [Ring A]

/-- The ordered noncommutative divided difference of the monomial `X^n` at
`x` and `y`. The recursion records the factor order, so it does not presume
that the two arguments commute. -/
def powerDividedDifference (x y : A) : ℕ → A
  | 0 => 0
  | n + 1 => powerDividedDifference x y n * y + x ^ n * (x - y)

/-- Telescoping expansion of the difference of two powers in a possibly
noncommutative ring. The factors remain in their actual order. -/
theorem sub_pow_eq_powerDividedDifference (x y : A) (n : ℕ) :
    x ^ n - y ^ n = powerDividedDifference x y n := by
  induction n with
  | zero => simp [powerDividedDifference]
  | succ n ih =>
      rw [pow_succ, pow_succ, powerDividedDifference, ← ih]
      noncomm_ring

variable {R : Type*} [CommRing R] [Algebra R A]

/-- Exact finite polynomial difference in a noncommutative algebra. This
formula is the finite divided-difference expansion; it does not replace the
response by `p.derivative(y) * (x-y)`, which requires extra commutation. -/
theorem aeval_sub_eq_sum_powerDividedDifference (p : R[X]) (x y : A) :
    aeval x p - aeval y p =
      p.sum fun n a => algebraMap R A a * powerDividedDifference x y n := by
  rw [aeval_def, eval₂_eq_sum, aeval_def, eval₂_eq_sum, Polynomial.sum_def,
    Polynomial.sum_def, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun n hn => ?_
  rw [← mul_sub, sub_pow_eq_powerDividedDifference]

/-- Applying the exact finite-difference theorem to an additive increment
gives a complete algebraic expansion, with no commutation assumption and no
discarded higher words. -/
theorem aeval_add_sub_eq_sum_powerDividedDifference (p : R[X]) (x N : A) :
    aeval (x + N) p - aeval x p =
      p.sum fun n a =>
        algebraMap R A a * powerDividedDifference (x + N) x n :=
  aeval_sub_eq_sum_powerDividedDifference p (x + N) x

/-- The ordered first variation of a monomial. It records every possible
position of one copy of `N` among powers of `x`. -/
def powerDirectionalDerivative (x N : A) : ℕ → A
  | 0 => 0
  | n + 1 => powerDirectionalDerivative x N n * x + x ^ n * N

/-- Under the explicit two-occurrence annihilation condition
`x^i * N * x^m * N = 0`, the first variation itself is annihilated by every
right-hand word `x^m * N`. -/
theorem powerDirectionalDerivative_mul_pow_mul_direction_eq_zero
    (x N : A) (hWords : ∀ i m : ℕ, x ^ i * N * x ^ m * N = 0) :
    ∀ n m : ℕ, powerDirectionalDerivative x N n * x ^ m * N = 0 := by
  intro n
  induction n with
  | zero => intro m; simp [powerDirectionalDerivative]
  | succ n ih =>
      intro m
      have hleft :
          (powerDirectionalDerivative x N n * x) * x ^ m * N = 0 := by
        calc
          (powerDirectionalDerivative x N n * x) * x ^ m * N =
              powerDirectionalDerivative x N n * (x * x ^ m) * N := by
                noncomm_ring
          _ = powerDirectionalDerivative x N n * x ^ (m + 1) * N := by
                rw [← pow_succ']
          _ = 0 := ih (m + 1)
      have hright : x ^ n * N * x ^ m * N = 0 := hWords n m
      rw [powerDirectionalDerivative, add_mul, add_mul, hleft, hright, zero_add]

/-- Exact first-order power expansion when every word with two separated
copies of `N` vanishes. Unlike the commutative Taylor shortcut, the linear
term keeps the noncommutative position of `N`. -/
theorem pow_add_eq_pow_add_directionalDerivative
    (x N : A) (hWords : ∀ i m : ℕ, x ^ i * N * x ^ m * N = 0) (n : ℕ) :
    (x + N) ^ n = x ^ n + powerDirectionalDerivative x N n := by
  induction n with
  | zero => simp [powerDirectionalDerivative]
  | succ n ih =>
      have hDN : powerDirectionalDerivative x N n * N = 0 := by
        simpa using
          powerDirectionalDerivative_mul_pow_mul_direction_eq_zero x N hWords n 0
      calc
        (x + N) ^ (n + 1) = (x + N) ^ n * (x + N) := by rw [pow_succ]
        _ = (x ^ n + powerDirectionalDerivative x N n) * (x + N) := by rw [ih]
        _ = x ^ (n + 1) + powerDirectionalDerivative x N (n + 1) := by
          rw [powerDirectionalDerivative]
          rw [pow_succ]
          noncomm_ring [hDN]

/-- The finite polynomial first variation for noncommuting `x` and `N`.
The hypothesis states precisely that all terms with at least two separated
occurrences of `N` vanish; no commutation is imposed. -/
def aevalDirectionalDerivative (p : R[X]) (x N : A) : A :=
  p.sum fun n a => algebraMap R A a * powerDirectionalDerivative x N n

theorem aeval_add_eq_aeval_add_directionalDerivative
    (p : R[X]) (x N : A)
    (hWords : ∀ i m : ℕ, x ^ i * N * x ^ m * N = 0) :
    aeval (x + N) p = aeval x p + aevalDirectionalDerivative p x N := by
  rw [aeval_def, eval₂_eq_sum, aeval_def, eval₂_eq_sum,
    aevalDirectionalDerivative, ← Polynomial.sum_add]
  rw [Polynomial.sum_def, Polynomial.sum_def]
  refine Finset.sum_congr rfl fun n hn => ?_
  rw [← mul_add, pow_add_eq_pow_add_directionalDerivative x N hWords n]

/-- Square-zero alone does not suppress separated occurrences of the
direction: the cubic expansion retains the quadratic word `N * x * N`. -/
theorem cube_add_sq_zero (x : A) {N : A} (hN : N * N = 0) :
    (x + N) ^ 3 =
      x ^ 3 + (x ^ 2 * N + x * N * x + N * x ^ 2) + N * x * N := by
  noncomm_ring [hN]

end NoncommutativeResidual

section NilpotentExponential

variable {A : Type*} [Ring A] [Module ℚ A]

/-- Mathlib's finite nilpotent exponential truncates exactly at degree one
on a square-zero operator. No analytic exponential is identified here. -/
theorem nilpotent_exp_eq_one_add {N : A} (hN : N * N = 0) :
    IsNilpotent.exp N = 1 + N := by
  rw [IsNilpotent.exp_eq_sum (show N ^ 2 = 0 by simpa only [pow_two] using hN)]
  simp [Finset.sum_range_succ]

end NilpotentExponential

end InfoGeometry.OperatorAlgebra.SquareZeroPolynomial
