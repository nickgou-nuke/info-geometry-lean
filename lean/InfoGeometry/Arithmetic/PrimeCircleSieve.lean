/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import Mathlib.NumberTheory.Divisors
import Mathlib.Algebra.BigOperators.Ring.Finset

/-!
# Proper-multiple collisions and the prime sieve

A chain of step `d` contributes a collision at `n` precisely when
`2 ≤ d`, `d < n`, and `d ∣ n`.  The finite set is the native proper-divisor
finset with the trivial divisor `1` removed.  Its cardinality is zero exactly
at primes, once the carrier is restricted to integers at least two.

This owner proves the arithmetic readout, its finite indicator-sum realization,
and the square-root cutoff.  Geometric circles and Hilbert-space operators are
separate carriers that must be connected by explicit maps.
-/

namespace InfoGeometry.Arithmetic.PrimeCircleSieve

open scoped BigOperators

/-- Nontrivial proper divisors: the chain steps that collide at `n`. -/
def collisionDivisors (n : ℕ) : Finset ℕ := n.properDivisors.erase 1

/-- Number of proper-multiple chains that collide at `n`. -/
def collisionCount (n : ℕ) : ℕ := (collisionDivisors n).card

@[simp]
theorem mem_collisionDivisors {d n : ℕ} :
    d ∈ collisionDivisors n ↔ 2 ≤ d ∧ d < n ∧ d ∣ n := by
  constructor
  · intro h
    obtain ⟨hd1, hd⟩ := Finset.mem_erase.mp h
    have hpos := Nat.pos_of_mem_properDivisors hd
    obtain ⟨hdvd, hlt⟩ := Nat.mem_properDivisors.mp hd
    exact ⟨by omega, hlt, hdvd⟩
  · rintro ⟨hd2, hlt, hdvd⟩
    exact Finset.mem_erase.mpr ⟨by omega, Nat.mem_properDivisors.mpr ⟨hdvd, hlt⟩⟩

theorem collisionDivisors_eq_filter_Ico (n : ℕ) :
    collisionDivisors n = (Finset.Ico 2 n).filter (fun d => d ∣ n) := by
  ext d
  simp only [mem_collisionDivisors, Finset.mem_filter, Finset.mem_Ico]
  exact and_assoc.symm

theorem collisionDivisors_subset_range {n B : ℕ} (hn : n ≤ B) :
    collisionDivisors n ⊆ Finset.range B := by
  intro d hd
  exact Finset.mem_range.mpr (lt_of_lt_of_le (mem_collisionDivisors.mp hd).2.1 hn)

theorem collisionDivisors_eq_filter_range {n B : ℕ} (hn : n ≤ B) :
    collisionDivisors n =
      (Finset.range B).filter (fun d => 2 ≤ d ∧ d < n ∧ d ∣ n) := by
  ext d
  simp only [mem_collisionDivisors, Finset.mem_filter, Finset.mem_range]
  constructor
  · intro h
    exact ⟨lt_of_lt_of_le h.2.1 hn, h⟩
  · exact fun h => h.2

/-- A finite chain sum has exactly the collision count on every covered coordinate. -/
theorem collisionCount_eq_sum {n B : ℕ} (hn : n ≤ B) :
    collisionCount n =
      ∑ d ∈ Finset.range B, if 2 ≤ d ∧ d < n ∧ d ∣ n then (1 : ℕ) else 0 := by
  rw [collisionCount, collisionDivisors_eq_filter_range hn, Finset.card_filter]

/-- The indicator sum works in every additive commutative monoid with one. -/
theorem sum_collisionIndicator {R : Type*} [AddCommMonoidWithOne R]
    {n B : ℕ} (hn : n ≤ B) :
    (∑ d ∈ Finset.range B, if d ∈ collisionDivisors n then (1 : R) else 0) =
      (collisionCount n : R) := by
  have hfilter :
      (Finset.range B).filter (fun d => d ∈ collisionDivisors n) =
        collisionDivisors n := by
    ext d
    simp only [Finset.mem_filter]
    exact ⟨fun h => h.2, fun h => ⟨collisionDivisors_subset_range hn h, h⟩⟩
  rw [Finset.sum_boole, hfilter]
  rfl

/-- A prime is exactly a coordinate with no nontrivial proper-divisor collision. -/
theorem collisionCount_eq_zero_iff_prime {n : ℕ} (hn : 2 ≤ n) :
    collisionCount n = 0 ↔ Nat.Prime n := by
  constructor
  · intro h
    have hempty : collisionDivisors n = ∅ := Finset.card_eq_zero.mp h
    apply Nat.prime_def_lt'.mpr
    refine ⟨hn, ?_⟩
    intro d hd2 hdn hdvd
    have hmem := mem_collisionDivisors.mpr ⟨hd2, hdn, hdvd⟩
    simp only [hempty, Finset.notMem_empty] at hmem
  · intro hp
    simp [collisionCount, collisionDivisors, hp.properDivisors]

/-- Composite coordinates have strictly positive collision weights. -/
theorem collisionCount_pos_iff_not_prime {n : ℕ} (hn : 2 ≤ n) :
    0 < collisionCount n ↔ ¬Nat.Prime n := by
  rw [Nat.pos_iff_ne_zero]
  exact not_congr (collisionCount_eq_zero_iff_prime hn)

/-- Restoring the two trivial divisor chains gives the full divisor count. -/
theorem collisionCount_add_two {n : ℕ} (hn : 2 ≤ n) :
    collisionCount n + 2 = n.divisors.card := by
  have h1 : 1 ∈ n.properDivisors :=
    Nat.one_mem_properDivisors_iff_one_lt.mpr hn
  have herase := Finset.card_erase_add_one h1
  have hins : n.divisors.card = n.properDivisors.card + 1 := by
    rw [← Nat.insert_self_properDivisors (n := n) (by omega),
      Finset.card_insert_of_notMem Nat.self_notMem_properDivisors]
  change (n.properDivisors.erase 1).card + 2 = n.divisors.card
  omega

theorem collisionCount_eq_divisorCount_sub_two {n : ℕ} (hn : 2 ≤ n) :
    collisionCount n = n.divisors.card - 2 := by
  have h := collisionCount_add_two hn
  omega

/-- Every prime power realizes its exponent minus one as a collision weight. -/
theorem collisionCount_prime_pow_succ {p : ℕ} (hp : Nat.Prime p) (k : ℕ) :
    collisionCount (p ^ (k + 1)) = k := by
  have hn : 2 ≤ p ^ (k + 1) := by
    calc
      2 ≤ p := hp.two_le
      _ ≤ p ^ k * p := Nat.le_mul_of_pos_left p (pow_pos hp.pos k)
      _ = p ^ (k + 1) := (pow_succ p k).symm
  have hc := collisionCount_add_two hn
  have hd : (p ^ (k + 1)).divisors.card = k + 2 := by
    rw [Nat.divisors_prime_pow hp, Finset.card_map, Finset.card_range]
  omega

/-- Explicit weights tending to infinity, used by the unbounded-operator bridge. -/
theorem collisionCount_two_pow (m : ℕ) :
    collisionCount (2 ^ (m + 2)) = m + 1 := by
  simpa only [Nat.add_assoc] using collisionCount_prime_pow_succ Nat.prime_two (m + 1)

/-- Steps that have to be checked by the square-root version of the sieve. -/
def sqrtCollisionDivisors (n : ℕ) : Finset ℕ :=
  (Finset.Icc 2 (Nat.sqrt n)).filter (fun d => d ∣ n)

/-- Checking only steps at most the integer square root detects all composites. -/
theorem sqrtCollisionDivisors_eq_empty_iff_prime {n : ℕ} (hn : 2 ≤ n) :
    sqrtCollisionDivisors n = ∅ ↔ Nat.Prime n := by
  unfold sqrtCollisionDivisors
  rw [Finset.filter_eq_empty_iff]
  constructor
  · intro h
    apply Nat.prime_def_le_sqrt.mpr
    refine ⟨hn, ?_⟩
    intro d hd2 hds
    exact h (Finset.mem_Icc.mpr ⟨hd2, hds⟩)
  · intro hp d hd
    obtain ⟨hd2, hds⟩ := Finset.mem_Icc.mp hd
    exact (Nat.prime_def_le_sqrt.mp hp).2 d hd2 hds

theorem collisionCount_eq_zero_iff_sqrtCollisionDivisors_eq_empty
    {n : ℕ} (hn : 2 ≤ n) :
    collisionCount n = 0 ↔ sqrtCollisionDivisors n = ∅ := by
  rw [collisionCount_eq_zero_iff_prime hn, sqrtCollisionDivisors_eq_empty_iff_prime hn]

end InfoGeometry.Arithmetic.PrimeCircleSieve
