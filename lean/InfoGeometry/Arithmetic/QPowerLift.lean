/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import Mathlib.Algebra.Polynomial.Expand
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.RingTheory.Polynomial.Cyclotomic.Basic

/-!
# Commuting Frobenius lifts and the conormal line at one

On the polynomial ring over the integers, power substitutions commute.
For prime indices they reduce to Frobenius. They all fix specialization at
one, while their actions on the first infinitesimal neighborhood separate
the indices. The cyclotomic factor is computed before specialization.
-/

noncomputable section

namespace InfoGeometry.Arithmetic.QPowerLift

open Polynomial

theorem power_commute (m n : ℕ) (f : ℤ[X]) :
    expand ℤ m (expand ℤ n f) = expand ℤ n (expand ℤ m f) := by
  rw [expand_expand, expand_expand, Nat.mul_comm m n]

/-- Coefficientwise reduction identifies the prime power substitution with
the Frobenius endomorphism on the entire polynomial ring. -/
theorem frobenius_reduction (p : ℕ) [Fact p.Prime] (f : ℤ[X]) :
    (expand ℤ p f).map (Int.castRingHom (ZMod p)) =
      (f.map (Int.castRingHom (ZMod p))) ^ p := by
  rw [map_expand]
  simpa only [ZMod.frobenius_zmod, Polynomial.map_id] using
    Polynomial.map_frobenius_expand p (f.map (Int.castRingHom (ZMod p)))

theorem specialize_one (n : ℕ) (f : ℤ[X]) :
    (expand ℤ n f).eval 1 = f.eval 1 := by
  rw [expand_eval, one_pow]

/-- This polynomial records the change of generator of the ideal at one. -/
def qNumber (n : ℕ) : ℤ[X] := ∑ i ∈ Finset.range n, X ^ i

theorem qNumber_prime (p : ℕ) [Fact p.Prime] : qNumber p = cyclotomic p ℤ :=
  (cyclotomic_prime ℤ p).symm

theorem qNumber_mul (n : ℕ) : (X - 1) * qNumber n = X ^ n - 1 :=
  mul_geom_sum X n

theorem qNumber_one_eval (n : ℕ) : (qNumber n).eval 1 = (n : ℤ) := by
  simp only [qNumber, eval_X, one_pow, Finset.sum_const, eval_pow, eval_finsetSum,
    Finset.card_range, nsmul_eq_mul, mul_one]

/-- The full cocycle law holds integrally before taking the fiber at one. -/
theorem qNumber_comp (m n : ℕ) :
    qNumber (m * n) = qNumber m * expand ℤ m (qNumber n) := by
  have hx : (X - 1 : ℤ[X]) ≠ 0 := by simpa using X_sub_C_ne_zero (1 : ℤ)
  apply mul_left_cancel₀ hx
  rw [qNumber_mul, ← mul_assoc, qNumber_mul]
  have h := congrArg (expand ℤ m) (qNumber_mul n)
  rw [_root_.map_mul, _root_.map_sub, _root_.map_sub, _root_.map_pow, expand_X,
    _root_.map_one, ← pow_mul] at h
  exact h.symm

/-- The coefficient of the transported generator modulo the square of the
ideal is forced. This tests an arbitrary candidate coefficient polynomial. -/
theorem first_order_iff (n : ℕ) (f : ℤ[X]) :
    (X - 1) ^ 2 ∣ expand ℤ n (X - 1) - (X - 1) * f ↔ f.eval 1 = (n : ℤ) := by
  have hx : (X - 1 : ℤ[X]) ≠ 0 := by simpa using X_sub_C_ne_zero (1 : ℤ)
  rw [_root_.map_sub, expand_X, _root_.map_one, ← qNumber_mul, ← mul_sub, pow_two,
    mul_dvd_mul_iff_left hx]
  have h : (X - 1 : ℤ[X]) ∣ qNumber n - f ↔ IsRoot (qNumber n - f) 1 := by
    simpa only [C_1] using
      (dvd_iff_isRoot (a := (1 : ℤ)) (p := qNumber n - f))
  rw [h, IsRoot.def, eval_sub, qNumber_one_eval, sub_eq_zero, eq_comm]

/-- Distinct substitutions can be distinguished to first order even when
they induce exactly the same map on the closed fiber. -/
theorem first_order_separates (m n : ℕ) :
    (X - 1) ^ 2 ∣ expand ℤ m (X - 1) - expand ℤ n (X - 1) ↔ m = n := by
  have h : expand ℤ n (X - 1) = (X - 1) * qNumber n := by
    rw [qNumber_mul, _root_.map_sub, expand_X, _root_.map_one]
  rw [h, first_order_iff, qNumber_one_eval, Nat.cast_inj, eq_comm]

end InfoGeometry.Arithmetic.QPowerLift
