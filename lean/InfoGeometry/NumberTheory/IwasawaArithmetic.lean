/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import Mathlib.NumberTheory.Padics.PadicVal.Basic
import Mathlib.RingTheory.Polynomial.Cyclotomic.Basic
import Mathlib.Tactic
import InfoGeometry.NumberTheory.IwasawaTower

/-!
# Cyclotomic layers and valuation models

Finite arithmetic identities used in the Iwasawa picture. The valuation
statement applies to numbers with the displayed factorization; it does not
assert that class numbers of a given tower have that factorization.
-/

namespace InfoGeometry.NumberTheory.IwasawaArithmetic

open Polynomial
open InfoGeometry.NumberTheory.IwasawaTower

variable (p : ℕ) [hp : Fact p.Prime]

/-- The product of the successive cyclotomic factors recovers the
difference between the prime-power roots equation and its initial layer. -/
theorem cyclotomic_tower_product (n : ℕ) :
    (∏ k ∈ Finset.range n, cyclotomic (p ^ (k + 1)) ℤ) * (X - 1) =
      X ^ (p ^ n) - 1 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.prod_range_succ]
    rw [mul_comm (∏ k ∈ Finset.range n, cyclotomic (p ^ (k + 1)) ℤ),
      mul_assoc, ih]
    exact cyclotomic_prime_pow_mul_X_pow_sub_one ℤ p n

/-- A prime-to-p factor contributes zero to the valuation. -/
theorem valuation_of_factorization (e u : ℕ) (hu : ¬p ∣ u) :
    padicValNat p (p ^ e * u) = e := by
  have hp0 : p ≠ 0 := hp.out.ne_zero
  have hu0 : u ≠ 0 := fun h => hu (h ▸ dvd_zero p)
  rw [Nat.padicValNat_def, Nat.multiplicity_mul (pow_ne_zero _ hp0) hu0,
    Nat.multiplicity_prime_pow, multiplicity_eq_zero_of_not_dvd hu, add_zero]

/-- A factored model has the Iwasawa valuation expression when the
constant is nonnegative. The general growth expression allows an integer constant. -/
theorem valuation_growth (μ lam c n u : ℕ) (hu : ¬p ∣ u) :
    (padicValNat p (p ^ (μ * p ^ n + lam * n + c) * u) : ℤ) =
      growth p μ lam (c : ℤ) n := by
  rw [valuation_of_factorization p _ _ hu]
  simp only [growth, Nat.cast_add, Nat.cast_mul, Nat.cast_pow]

end InfoGeometry.NumberTheory.IwasawaArithmetic
