/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import InfoGeometry.Arithmetic.CyclotomicTangency
import Mathlib.Algebra.Polynomial.Derivation
import Mathlib.Data.Nat.PrimeFin
import Mathlib.RingTheory.Polynomial.Cyclotomic.Roots

/-!
# Cyclotomic tangency on the integral polynomial line

A single primitive root of order p² for each prime p already separates
integral polynomials. Consequently, a derivation tangent to every one of
these cyclotomic divisors vanishes. The complex points only witness
separation. Both the derivation and divisibility conditions are integral.
-/

noncomputable section

namespace InfoGeometry.Arithmetic.CyclotomicTangency

open Polynomial

/-- One point of each prime-square order. -/
def primeSquareRoot (p : Nat.Primes) : ℂ :=
  Complex.exp (2 * Real.pi * Complex.I / (((p : ℕ) ^ 2 : ℕ) : ℂ))

theorem primeSquareRoot_primitive (p : Nat.Primes) :
    IsPrimitiveRoot (primeSquareRoot p) ((p : ℕ) ^ 2) :=
  Complex.isPrimitiveRoot_exp _ (pow_ne_zero 2 p.property.ne_zero)

theorem primeSquareRoot_injective : Function.Injective primeSquareRoot := by
  intro p r h
  have hp := primeSquareRoot_primitive p
  rw [h] at hp
  apply Nat.Primes.coe_nat_injective
  exact Nat.pow_left_injective (n := 2) (by decide)
    (hp.unique (primeSquareRoot_primitive r))

def primeSquareEval (p : Nat.Primes) : ℤ[X] →+* ℂ :=
  eval₂RingHom (Int.castRingHom ℂ) (primeSquareRoot p)

theorem primeSquareEval_cyclotomic (p : Nat.Primes) :
    primeSquareEval p (cyclotomic ((p : ℕ) ^ 2) ℤ) = 0 := by
  rw [primeSquareEval, coe_eval₂RingHom, eval₂_eq_eval_map, map_cyclotomic_int,
    ← IsRoot.def]
  exact (primeSquareRoot_primitive p).isRoot_cyclotomic (pow_pos p.property.pos 2)

/-- Injectivity of the evaluations taken together follows from the finite
number of roots of a nonzero polynomial over a domain. -/
theorem primeSquareEval_separates (f : ℤ[X])
    (h : ∀ p : Nat.Primes, primeSquareEval p f = 0) : f = 0 := by
  apply Polynomial.map_injective (Int.castRingHom ℂ) Int.cast_injective
  rw [Polynomial.map_zero]
  apply Polynomial.eq_zero_of_infinite_isRoot
  refine Set.Infinite.mono ?_ (Set.infinite_range_of_injective primeSquareRoot_injective)
  rintro _ ⟨p, rfl⟩
  change (f.map (Int.castRingHom ℂ)).IsRoot (primeSquareRoot p)
  rw [IsRoot.def, eval_map]
  exact h p

/-- No nonzero integral polynomial derivation is tangent to all
prime-square cyclotomic divisors. -/
theorem polynomial_tangent_zero (D : Derivation ℤ ℤ[X] ℤ[X])
    (ht : ∀ p : Nat.Primes, cyclotomic ((p : ℕ) ^ 2) ℤ ∣
      D (cyclotomic ((p : ℕ) ^ 2) ℤ)) : D = 0 := by
  refine tangent_zero (X : ℤ[X]) (fun p : Nat.Primes => cyclotomic ((p : ℕ) ^ 2) ℤ)
    (fun p => (p : ℕ) ^ 2) primeSquareEval primeSquareEval_separates
    (fun p => pow_pos p.property.pos 2) primeSquareEval_cyclotomic
    (fun p => cyclotomic.dvd_X_pow_sub_one ((p : ℕ) ^ 2) ℤ) ?_ D ht
  intro p f
  refine ⟨f, ?_⟩
  erw [aeval_X_left_apply, sub_self]
  exact dvd_zero _

/-- Any finite set of these tests admits a nonzero derivation. In fact
every output is divisible by each of the requested factors. -/
theorem finite_tests_pass (s : Finset Nat.Primes) :
    ∃ D : Derivation ℤ ℤ[X] ℤ[X], D X ≠ 0 ∧
      ∀ p ∈ s, ∀ f, cyclotomic ((p : ℕ) ^ 2) ℤ ∣ D f := by
  let F := ∏ p ∈ s, cyclotomic ((p : ℕ) ^ 2) ℤ
  refine ⟨mkDerivation ℤ F, ?_, ?_⟩
  · rw [mkDerivation_X]
    exact Finset.prod_ne_zero_iff.mpr (fun _ _ => cyclotomic_ne_zero _ _)
  · intro p hp f
    rw [mkDerivation_apply, smul_eq_mul]
    exact dvd_mul_of_dvd_right
      (Finset.dvd_prod_of_mem (fun r : Nat.Primes => cyclotomic ((r : ℕ) ^ 2) ℤ) hp) _

end InfoGeometry.Arithmetic.CyclotomicTangency
