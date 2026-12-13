/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Algebra.Polynomial.Coeff
import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.Ring

/-!
# One-Time-Pad Uniformity and Filtered-Power Polynomial Isolation

This module formalizes two finite algebraic mechanisms used in the arithmetic-tensor
analysis:

1. **One-time-pad / independent-digits uniformity**: subtracting a uniform key
   `b : ZMod q` (or vector `b : Fin k → ZMod q`) from a message `v` induces a
   bijection `Equiv.subLeft v`, preserving sums, subset cardinalities, and uniform
   probabilities over `ZMod q` and `Fin k → ZMod q`.
2. **Filtered-power polynomial isolation**: separating the mixed monomial `X 0 ^ 2 * X 1`
   in `(1 + p * x * y + (x * y)^2) * (1 + p * x + x^2)` (coefficient `p^2`) from the
   unfiltered specialization `y = 1`, `(1 + p * x + x^2)^2` (degree-2 coefficient `p^2 + 2`).
-/

namespace InfoGeometry.Arithmetic.ERHArithmeticTensor

section OneTimePadUniformity

/-- Masking a message `v : ZMod q` by subtracting a varying key `b ↦ v - b`
is an equivalence on `ZMod q`. -/
def oneTimePadSubLeftEquiv (q : ℕ) [NeZero q] (v : ZMod q) : ZMod q ≃ ZMod q :=
  Equiv.subLeft v

/-- Subtracting a fixed key `b : ZMod q` from a varying message `v ↦ v - b`
is an equivalence on `ZMod q`. -/
def oneTimePadSubRightEquiv (q : ℕ) [NeZero q] (b : ZMod q) : ZMod q ≃ ZMod q :=
  Equiv.subRight b

theorem oneTimePad_sum_over_key {q : ℕ} [NeZero q] {M : Type*} [AddCommMonoid M]
    (f : ZMod q → M) (v : ZMod q) :
    ∑ b : ZMod q, f (v - b) = ∑ r : ZMod q, f r := by
  exact Fintype.sum_equiv (oneTimePadSubLeftEquiv q v)
    (fun b => f (v - b)) f (fun b => by rw [oneTimePadSubLeftEquiv, Equiv.subLeft_apply])

theorem oneTimePad_sum_over_msg {q : ℕ} [NeZero q] {M : Type*} [AddCommMonoid M]
    (f : ZMod q → M) (b : ZMod q) :
    ∑ v : ZMod q, f (v - b) = ∑ r : ZMod q, f r := by
  exact Fintype.sum_equiv (oneTimePadSubRightEquiv q b)
    (fun v => f (v - b)) f (fun v => by rw [oneTimePadSubRightEquiv, Equiv.subRight_apply])

theorem oneTimePad_fiber_card (q : ℕ) [NeZero q] (v r : ZMod q) :
    (Finset.univ.filter (fun b : ZMod q => v - b = r)).card = 1 := by
  have hfilter : Finset.univ.filter (fun b : ZMod q => v - b = r) = {v - r} := by
    ext b
    rw [Finset.mem_filter, Finset.mem_singleton]
    constructor
    · rintro ⟨_, hb⟩
      rw [← hb, sub_sub_cancel]
    · intro hb
      refine ⟨Finset.mem_univ b, ?_⟩
      rw [hb, sub_sub_cancel]
  rw [hfilter, Finset.card_singleton]

theorem oneTimePad_subset_card (q : ℕ) [NeZero q] (v : ZMod q) (A : Finset (ZMod q)) :
    (Finset.univ.filter (fun b : ZMod q => v - b ∈ A)).card = A.card := by
  rw [Finset.card_filter]
  rw [oneTimePad_sum_over_key (fun r : ZMod q => if r ∈ A then (1 : ℕ) else 0) v]
  rw [← Finset.card_filter, Finset.filter_mem_eq_inter, Finset.univ_inter]

theorem oneTimePad_uniform_prob (q : ℕ) [NeZero q] (v : ZMod q) (A : Finset (ZMod q)) :
    ((Finset.univ.filter (fun b : ZMod q => v - b ∈ A)).card : ℚ) / (q : ℚ) =
      (A.card : ℚ) / (q : ℚ) := by
  rw [oneTimePad_subset_card q v A]

theorem independentDigits_subset_card (k q : ℕ) [NeZero q] (v : Fin k → ZMod q)
    (A : Finset (Fin k → ZMod q)) :
    (Finset.univ.filter (fun b : Fin k → ZMod q => v - b ∈ A)).card = A.card := by
  rw [Finset.card_filter]
  have hsum :
      (∑ b : Fin k → ZMod q, if v - b ∈ A then (1 : ℕ) else 0) =
        ∑ r : Fin k → ZMod q, if r ∈ A then (1 : ℕ) else 0 :=
    Fintype.sum_equiv (Equiv.subLeft v)
      (fun b => if v - b ∈ A then (1 : ℕ) else 0)
      (fun r => if r ∈ A then (1 : ℕ) else 0)
      (fun b => by rw [Equiv.subLeft_apply])
  rw [hsum, ← Finset.card_filter, Finset.filter_mem_eq_inter, Finset.univ_inter]

theorem independentDigits_uniform_prob (k q : ℕ) [NeZero q] (v : Fin k → ZMod q)
    (A : Finset (Fin k → ZMod q)) :
    ((Finset.univ.filter (fun b : Fin k → ZMod q => v - b ∈ A)).card : ℚ) / (q : ℚ) ^ k =
      (A.card : ℚ) / (q : ℚ) ^ k := by
  rw [independentDigits_subset_card k q v A]

end OneTimePadUniformity

section FilteredPowerIsolation

open MvPolynomial

private lemma coeff_single_add_single_mul {R : Type*} [CommRing R]
    (a : R) (i j m n : ℕ) :
    ((C a * (X 0 ^ i * X 1 ^ j) : MvPolynomial (Fin 2) R)).coeff
      (Finsupp.single 0 m + Finsupp.single 1 n) =
        if i = m ∧ j = n then a else 0 := by
  have hmon :
      (C a * (X 0 ^ i * X 1 ^ j) : MvPolynomial (Fin 2) R) =
        monomial (Finsupp.single 0 i + Finsupp.single 1 j) a := by
    rw [← mul_assoc, C_mul_X_pow_eq_monomial, X_pow_eq_monomial, monomial_mul_monomial, mul_one]
  rw [hmon, coeff_monomial]
  by_cases hij : i = m ∧ j = n
  · rcases hij with ⟨rfl, rfl⟩
    simp only [and_self, ite_true]
  · have hneq : Finsupp.single (0 : Fin 2) i + Finsupp.single (1 : Fin 2) j ≠
        Finsupp.single (0 : Fin 2) m + Finsupp.single (1 : Fin 2) n := by
      intro heq
      apply hij
      have h0' := DFunLike.congr_fun heq 0
      have h1' := DFunLike.congr_fun heq 1
      rw [Finsupp.coe_add, Pi.add_apply, Finsupp.coe_add, Pi.add_apply,
        Finsupp.single_eq_same, Finsupp.single_eq_same,
        Finsupp.single_eq_of_ne (Fin.zero_ne_one : (0 : Fin 2) ≠ 1),
        Finsupp.single_eq_of_ne (Fin.zero_ne_one : (0 : Fin 2) ≠ 1),
        add_zero, add_zero] at h0'
      rw [Finsupp.coe_add, Pi.add_apply, Finsupp.coe_add, Pi.add_apply,
        Finsupp.single_eq_of_ne (Fin.zero_ne_one.symm : (1 : Fin 2) ≠ 0),
        Finsupp.single_eq_of_ne (Fin.zero_ne_one.symm : (1 : Fin 2) ≠ 0),
        Finsupp.single_eq_same, Finsupp.single_eq_same,
        zero_add, zero_add] at h1'
      exact ⟨h0', h1'⟩
    have hL : (if Finsupp.single (0 : Fin 2) i + Finsupp.single (1 : Fin 2) j =
        Finsupp.single (0 : Fin 2) m + Finsupp.single (1 : Fin 2) n then a else 0) = 0 :=
      ite_eq_right_iff.mpr (fun h => False.elim (hneq h))
    have hR : (if i = m ∧ j = n then a else 0) = 0 :=
      ite_eq_right_iff.mpr (fun h => False.elim (hij h))
    rw [hL, hR]

/-- Filtered bivariate two-factor polynomial `(1 + p x y + (x y)^2) (1 + p x + x^2)`
where variable `0` represents `x` and variable `1` represents the filter tag `y`. -/
noncomputable def filteredTwoFactorPoly {R : Type*} [CommRing R] (p : R) :
    MvPolynomial (Fin 2) R :=
  (1 + MvPolynomial.C p * (MvPolynomial.X 0 * MvPolynomial.X 1) +
      (MvPolynomial.X 0 * MvPolynomial.X 1) ^ 2) *
    (1 + MvPolynomial.C p * MvPolynomial.X 0 + MvPolynomial.X 0 ^ 2)

private lemma filteredTwoFactorPoly_expanded {R : Type*} [CommRing R] (p : R) :
    filteredTwoFactorPoly p =
      C 1 * (X 0 ^ 0 * X 1 ^ 0) +
        C p * (X 0 ^ 1 * X 1 ^ 0) +
        C 1 * (X 0 ^ 2 * X 1 ^ 0) +
        C p * (X 0 ^ 1 * X 1 ^ 1) +
        C (p ^ 2) * (X 0 ^ 2 * X 1 ^ 1) +
        C p * (X 0 ^ 3 * X 1 ^ 1) +
        C 1 * (X 0 ^ 2 * X 1 ^ 2) +
        C p * (X 0 ^ 3 * X 1 ^ 2) +
        C 1 * (X 0 ^ 4 * X 1 ^ 2) := by
  rw [filteredTwoFactorPoly, MvPolynomial.C_pow, map_one]
  ring

theorem filteredTwoFactorPoly_coeff_x2_y {R : Type*} [CommRing R] (p : R) :
    (filteredTwoFactorPoly p).coeff (Finsupp.single 0 2 + Finsupp.single 1 1) = p ^ 2 := by
  rw [filteredTwoFactorPoly_expanded]
  simp only [AddMonoidAlgebra.coeff_add, Finsupp.coe_add, Pi.add_apply,
    coeff_single_add_single_mul]
  norm_num

/-- Unfiltered univariate two-factor polynomial `(1 + p x + x^2)^2`. -/
noncomputable def unfilteredTwoFactorPoly {R : Type*} [CommRing R] (p : R) : Polynomial R :=
  (1 + Polynomial.C p * Polynomial.X + Polynomial.X ^ 2) ^ 2

theorem unfilteredTwoFactorPoly_coeff_two {R : Type*} [CommRing R] (p : R) :
    (unfilteredTwoFactorPoly p).coeff 2 = p ^ 2 + 2 := by
  have hexp :
      unfilteredTwoFactorPoly p =
        Polynomial.C 1 +
          Polynomial.C (2 * p) * Polynomial.X +
          Polynomial.C (p ^ 2 + 2) * Polynomial.X ^ 2 +
          Polynomial.C (2 * p) * Polynomial.X ^ 3 +
          Polynomial.C 1 * Polynomial.X ^ 4 := by
    rw [unfilteredTwoFactorPoly, map_one, map_mul, map_add, map_pow, map_ofNat]
    ring
  rw [hexp]
  simp only [Polynomial.coeff_add, Polynomial.coeff_C, Polynomial.coeff_C_mul_X,
    Polynomial.coeff_C_mul_X_pow]
  norm_num

theorem filteredTwoFactorPoly_eval_y_one {R : Type*} [CommRing R] (p : R) :
    MvPolynomial.eval₂ Polynomial.C ![Polynomial.X, 1] (filteredTwoFactorPoly p) =
      unfilteredTwoFactorPoly p := by
  rw [filteredTwoFactorPoly, unfilteredTwoFactorPoly]
  simp only [MvPolynomial.eval₂_mul, MvPolynomial.eval₂_add, MvPolynomial.eval₂_one,
    MvPolynomial.eval₂_C, MvPolynomial.eval₂_pow, MvPolynomial.eval₂_X,
    Matrix.cons_val_zero, Matrix.cons_val_one, mul_one]
  ring

theorem filtered_vs_unfiltered_isolation {R : Type*} [CommRing R] [CharZero R] (p : R) :
    (filteredTwoFactorPoly p).coeff (Finsupp.single 0 2 + Finsupp.single 1 1) + 2 =
        (unfilteredTwoFactorPoly p).coeff 2 ∧
      (filteredTwoFactorPoly p).coeff (Finsupp.single 0 2 + Finsupp.single 1 1) ≠
        (unfilteredTwoFactorPoly p).coeff 2 := by
  rw [filteredTwoFactorPoly_coeff_x2_y, unfilteredTwoFactorPoly_coeff_two]
  refine ⟨rfl, ?_⟩
  intro heq
  have hzero : (2 : R) = 0 := by
    have hsub := congrArg (fun z : R => z - p ^ 2) heq
    rw [sub_self, add_sub_cancel_left] at hsub
    exact hsub.symm
  have hcast : ((2 : ℕ) : R) = ((0 : ℕ) : R) := by
    rw [Nat.cast_ofNat, Nat.cast_zero]
    exact hzero
  exact Nat.succ_ne_zero 1 (Nat.cast_injective hcast)

end FilteredPowerIsolation

end InfoGeometry.Arithmetic.ERHArithmeticTensor
