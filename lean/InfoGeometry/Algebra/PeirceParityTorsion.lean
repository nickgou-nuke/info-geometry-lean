/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import InfoGeometry.Algebra.PeirceParityClosure

/-!
# Exact sign and commutator conditions for Peirce parity

Contract: use the native `grading`, `evenPart`, and `oddPart` in an arbitrary
associative ring. The identities follow from `two_nsmul_evenPart` and
`two_nsmul_oddPart`; even idempotency is unnecessary for these two algebraic
equivalences. No cancellation of two or identification of sign eigenspaces
with Peirce components is asserted by those sign equivalences.

The commutator results below retain the exact four-torsion obstruction for
the square of the grading action. Their centralizer corollaries explicitly
assume injective doubling; the coefficient ring remains noncommutative.
-/

namespace InfoGeometry.Algebra.PeirceDeWittChiralSplit

variable {A : Type*} [Ring A]

/-- The precise obstruction to recovering even parity from a positive sign. -/
theorem grading_conjugation_fixed_iff_odd_two_torsion (p x : A) :
    grading p * x * grading p = x ↔ (2 : ℕ) • oddPart p x = 0 := by
  rw [two_nsmul_oddPart, sub_eq_zero, eq_comm]

/-- The precise obstruction to recovering odd parity from a negative sign. -/
theorem grading_conjugation_neg_iff_even_two_torsion (p x : A) :
    grading p * x * grading p = -x ↔ (2 : ℕ) • evenPart p x = 0 := by
  rw [two_nsmul_evenPart, add_comm x, add_eq_zero_iff_eq_neg]

/-- Positive and negative sign conditions can overlap in the presence of torsion. -/
theorem grading_conjugation_both_signs_iff (p x : A) :
    (grading p * x * grading p = x ∧ grading p * x * grading p = -x) ↔
      ((2 : ℕ) • oddPart p x = 0 ∧ (2 : ℕ) • evenPart p x = 0) := by
  rw [grading_conjugation_fixed_iff_odd_two_torsion,
    grading_conjugation_neg_iff_even_two_torsion]

/-- The grading commutator is twice the commutator with `p`, even when `p`
is not idempotent. -/
theorem grading_commutator_eq_two_nsmul (p x : A) :
    grading p * x - x * grading p = (2 : ℕ) • (p * x - x * p) := by
  simp only [grading, compIdempotent, sub_mul, mul_sub, one_mul, mul_one,
    two_nsmul]
  abel

/-- The grading double commutator is four times the existing odd projection. -/
theorem grading_double_commutator_eq_four_nsmul_oddPart {p : A}
    (hp : IsIdempotent p) (x : A) :
    grading p * (grading p * x - x * grading p) -
        (grading p * x - x * grading p) * grading p =
      (4 : ℕ) • oddPart p x := by
  simp only [grading_commutator_eq_two_nsmul]
  rw [oddPart_eq_double_commutator hp]
  simp only [show (4 : ℕ) = 2 + 2 from rfl, add_nsmul, two_nsmul,
    mul_add, add_mul]
  abel

/-- Without cancellation assumptions, the exact obstruction is four-torsion
in the odd Peirce component. -/
theorem grading_double_commutator_zero_iff_odd_four_torsion {p : A}
    (hp : IsIdempotent p) (x : A) :
    grading p * (grading p * x - x * grading p) -
        (grading p * x - x * grading p) * grading p = 0 ↔
      (4 : ℕ) • oddPart p x = 0 := by
  rw [grading_double_commutator_eq_four_nsmul_oddPart hp]

/-- Injective doubling detects the centralizer from the grading commutator.
This equivalence does not need idempotency. -/
theorem grading_commutator_zero_iff_commute
    (h2 : Function.Injective (fun z : A => (2 : ℕ) • z)) (p x : A) :
    grading p * x - x * grading p = 0 ↔ p * x = x * p := by
  rw [grading_commutator_eq_two_nsmul]
  constructor
  · intro hx
    apply sub_eq_zero.mp
    apply h2
    simpa only [nsmul_zero] using hx
  · intro hx
    rw [hx, sub_self, nsmul_zero]

/-- Cancel doubling twice, then reuse the native odd-projection centralizer
criterion. Multiplication in the ambient ring remains noncommutative. -/
theorem grading_double_commutator_zero_iff_commute {p : A}
    (hp : IsIdempotent p)
    (h2 : Function.Injective (fun z : A => (2 : ℕ) • z)) (x : A) :
    grading p * (grading p * x - x * grading p) -
        (grading p * x - x * grading p) * grading p = 0 ↔
      p * x = x * p := by
  rw [grading_double_commutator_zero_iff_odd_four_torsion hp]
  constructor
  · intro hx
    apply (oddPart_zero_iff_commute hp x).mp
    apply h2
    apply h2
    simpa only [show (4 : ℕ) = 2 + 2 from rfl, add_nsmul, two_nsmul,
      nsmul_zero, add_zero] using hx
  · intro hx
    rw [(oddPart_zero_iff_commute hp x).mpr hx, nsmul_zero]

/-- Under injective doubling, the first and second grading commutators
have the same kernel for an idempotent. -/
theorem grading_double_commutator_zero_iff_commutator_zero {p : A}
    (hp : IsIdempotent p)
    (h2 : Function.Injective (fun z : A => (2 : ℕ) • z)) (x : A) :
    grading p * (grading p * x - x * grading p) -
        (grading p * x - x * grading p) * grading p = 0 ↔
      grading p * x - x * grading p = 0 := by
  rw [grading_double_commutator_zero_iff_commute hp h2,
    grading_commutator_zero_iff_commute h2 p x]

end InfoGeometry.Algebra.PeirceDeWittChiralSplit
