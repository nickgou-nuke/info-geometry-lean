/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import InfoGeometry.Core.PeirceDecomposition
import InfoGeometry.OperatorAlgebra.CStarBimoduleConvexityNorm

/-!
# Contractive two-sided combinations in a Peirce corner

The off-diagonal carrier is the existing `peirce10 P = P A (1-P)`.
Its left and right coefficient algebras are the existing diagonal sectors
`peirce11 P` and `peirce00 P`. Their identities are `P` and `1-P`.

The algebraic closure result reuses the existing Peirce multiplication laws.
For a native star projection in an arbitrary C*-algebra, the row-column
estimate then preserves every fixed closed ball centered at zero in this
corner. Both normalized equalities and subunital inequalities are exposed.

These are statements on the actual ambient noncommutative operators. They do
not construct C*-algebra instances on the two corner subtypes or the general
abstract Hilbert A-B-bimodule of Kian--Dehghani, Theorem 10.
-/

set_option autoImplicit false

namespace InfoGeometry.OperatorAlgebra.PeirceBimoduleConvexity

open InfoGeometry.Core.PeirceDecomposition
open scoped BigOperators

section Algebraic

variable {A ι : Type*} [Ring A] [Fintype ι]

/-- Finite addition stays in the existing off-diagonal Peirce sector.
No idempotency is needed for this linear-image closure statement. -/
theorem sum_mem_peirce10 (P : A) (x : ι → A)
    (hx : ∀ i, x i ∈ peirce10 P) :
    (∑ i, x i) ∈ peirce10 P := by
  classical
  change ∀ i, ∃ c : A, x i = P * c * complementIdempotent P at hx
  choose c hc using hx
  refine ⟨∑ i, c i, ?_⟩
  simp only [Finset.mul_sum, Finset.sum_mul]
  exact Finset.sum_congr rfl fun i _ => hc i

/-- Left coefficients in `P A P` and right coefficients in `(1-P) A (1-P)`
preserve the actual sector `P A (1-P)` under finite two-sided combinations. -/
theorem sum_mul_mul_mem_peirce10 (P : A) (hP : P * P = P)
    (a x b : ι → A)
    (ha : ∀ i, a i ∈ peirce11 P)
    (hx : ∀ i, x i ∈ peirce10 P)
    (hb : ∀ i, b i ∈ peirce00 P) :
    (∑ i, a i * x i * b i) ∈ peirce10 P := by
  apply sum_mem_peirce10 P
  intro i
  exact peirce10_mul_peirce00 P hP
    (peirce11_mul_peirce10 P hP (ha i) (hx i)) (hb i)

end Algebraic

section Normed

variable {A ι : Type*} [CStarAlgebra A] [PartialOrder A]
  [StarOrderedRing A] [Fintype ι]

/-- The radius-`r` ball in the Peirce corner is stable when the left row and
right column are subunital relative to their own corner identities. -/
theorem sum_mul_mul_mem_peirce10_and_norm_le_of_sums_le
    (P : A) (hP : IsStarProjection P) (a x b : ι → A) {r : ℝ}
    (ha : ∀ i, a i ∈ peirce11 P)
    (hx : ∀ i, x i ∈ peirce10 P)
    (hb : ∀ i, b i ∈ peirce00 P)
    (hr : 0 ≤ r)
    (hrow : (∑ i, a i * star (a i)) ≤ P)
    (hcolumn : (∑ i, star (b i) * b i) ≤ complementIdempotent P)
    (hnorm : ∀ i, ‖x i‖ ≤ r) :
    (∑ i, a i * x i * b i) ∈ peirce10 P ∧
      ‖∑ i, a i * x i * b i‖ ≤ r := by
  have hrow_one : (∑ i, a i * star (a i)) ≤ 1 :=
    hrow.trans hP.le_one
  have hcolumn_one : (∑ i, star (b i) * b i) ≤ 1 := by
    apply hcolumn.trans
    simpa only [complementIdempotent] using hP.one_sub.le_one
  exact ⟨sum_mul_mul_mem_peirce10 P hP.isIdempotentElem.eq a x b ha hx hb,
    CStarBimoduleConvexity.norm_sum_mul_mul_le_of_sums_le
      a x b hr hrow_one hcolumn_one hnorm⟩

/-- Normalized bimodule combinations use the distinct local identities `P`
and `1-P`, and preserve a fixed closed ball in `P A (1-P)`. -/
theorem sum_mul_mul_mem_peirce10_and_norm_le_of_sums_eq
    (P : A) (hP : IsStarProjection P) (a x b : ι → A) {r : ℝ}
    (ha : ∀ i, a i ∈ peirce11 P)
    (hx : ∀ i, x i ∈ peirce10 P)
    (hb : ∀ i, b i ∈ peirce00 P)
    (hr : 0 ≤ r)
    (hrow : (∑ i, a i * star (a i)) = P)
    (hcolumn : (∑ i, star (b i) * b i) = complementIdempotent P)
    (hnorm : ∀ i, ‖x i‖ ≤ r) :
    (∑ i, a i * x i * b i) ∈ peirce10 P ∧
      ‖∑ i, a i * x i * b i‖ ≤ r :=
  sum_mul_mul_mem_peirce10_and_norm_le_of_sums_le
    P hP a x b ha hx hb hr hrow.le hcolumn.le hnorm

end Normed

end InfoGeometry.OperatorAlgebra.PeirceBimoduleConvexity
