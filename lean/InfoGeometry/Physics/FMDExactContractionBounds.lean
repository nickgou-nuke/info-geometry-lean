/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import Mathlib
import Mathlib.Data.Int.Basic
import Mathlib.Data.Int.ModEq
import Mathlib.Analysis.Complex.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Analysis.Normed.Field.Basic
import Mathlib.Data.Fintype.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
set_option autoImplicit false

/-!
# Exact integer bounds and cancellation for FMD contractions

The statements here concern exact integer and complex arithmetic.  In
particular, the slice bound does not itself model IEEE-754 rounding, fused
multiply-add, exponent selection, or a GPU execution pipeline.
-/

namespace InfoGeometry.Physics.FMDExactContractionBounds

open scoped BigOperators

/-- Exact integer dot product of two finite component arrays. -/
def integerSliceDot {n : ℕ} (x y : Fin n → ℤ) : ℤ :=
  ∑ i : Fin n, x i * y i

/-- If each signed integer component has magnitude at most `2^b - 1`, then an
`n`-term exact integer dot product is bounded by the sum of the componentwise
product bounds. -/
theorem abs_integerSliceDot_le {n b : ℕ} (x y : Fin n → ℤ)
    (hx : ∀ i, |x i| ≤ (2 : ℤ) ^ b - 1)
    (hy : ∀ i, |y i| ≤ (2 : ℤ) ^ b - 1) :
    |integerSliceDot x y| ≤ (n : ℤ) * ((2 : ℤ) ^ b - 1) ^ 2 := by
  have hcomponent (i : Fin n) :
      |x i * y i| ≤ ((2 : ℤ) ^ b - 1) ^ 2 := by
    rw [abs_mul]
    have hnonneg : 0 ≤ (2 : ℤ) ^ b - 1 := by
      have hpow : 1 ≤ (2 : ℤ) ^ b := one_le_pow₀ (by norm_num)
      omega
    calc
      |x i| * |y i| ≤ ((2 : ℤ) ^ b - 1) * |y i| :=
        mul_le_mul_of_nonneg_right (hx i) (abs_nonneg _)
      _ ≤ ((2 : ℤ) ^ b - 1) * ((2 : ℤ) ^ b - 1) :=
        mul_le_mul_of_nonneg_left (hy i) hnonneg
      _ = ((2 : ℤ) ^ b - 1) ^ 2 := by ring
  calc
    |integerSliceDot x y| = |∑ i : Fin n, x i * y i| := rfl
    _ ≤ ∑ i : Fin n, |x i * y i| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _i : Fin n, ((2 : ℤ) ^ b - 1) ^ 2 :=
      Finset.sum_le_sum fun i _ => hcomponent i
    _ = (n : ℤ) * ((2 : ℤ) ^ b - 1) ^ 2 := by simp

/-- The 64-term, 9-bit integer slice dot-product bound is strictly below
`2^24`.  This is an exact magnitude theorem over `ℤ`, not a claim about a
particular floating-point instruction. -/
theorem integerSliceDot_64_9_lt_two_pow_24 (x y : Fin 64 → ℤ)
    (hx : ∀ i, |x i| ≤ 511)
    (hy : ∀ i, |y i| ≤ 511) :
    |integerSliceDot x y| < (2 : ℤ) ^ 24 := by
  have hx' : ∀ i : Fin 64, |x i| ≤ (2 : ℤ) ^ 9 - 1 := by
    intro i
    simpa using hx i
  have hy' : ∀ i : Fin 64, |y i| ≤ (2 : ℤ) ^ 9 - 1 := by
    intro i
    simpa using hy i
  have h := abs_integerSliceDot_le x y hx' hy'
  norm_num at h ⊢
  omega

/-- A signed representative is unique in a bounded interval when its modulus
exceeds the interval's full width. This is the exact reconstruction condition
used after CRT residues have already been combined; it does not construct CRT
residues or prove the moduli pairwise coprime. -/
theorem signedRepresentative_unique {bound modulus x y : ℤ}
    (hbound : 0 ≤ bound) (hmodulus : 2 * bound < modulus)
    (hx : |x| ≤ bound) (hy : |y| ≤ bound)
    (hresidue : Int.ModEq modulus x y) :
    x = y := by
  have hdiv : modulus ∣ x - y := by
    have h := hresidue.dvd
    simpa only [show x - y = -(y - x) by ring, Int.dvd_neg] using h
  have habs : |x - y| < modulus := by
    calc
      |x - y| ≤ |x| + |y| := by simpa using (abs_sub_le x 0 y)
      _ ≤ bound + bound := add_le_add hx hy
      _ < modulus := by linarith [hbound, hmodulus]
  have hz : x - y = 0 := Int.eq_zero_of_abs_lt_dvd hdiv habs
  exact sub_eq_zero.mp hz

/-- Exact real component of a complex product.  The minus sign records the
`i^2 = -1` contribution and is essential when real and imaginary heads nearly
cancel. -/
theorem complexMul_re (z w : ℂ) :
    (z * w).re = z.re * w.re - z.im * w.im := by
  exact Complex.mul_re z w

/-- A concrete exact cancellation of the two real head products. -/
theorem complex_head_cancellation :
    (((1 + Complex.I) * (1 + Complex.I) : ℂ)).re = 0 := by
  norm_num [Complex.mul_re, Complex.add_re, Complex.add_im]

/-- Finite quadrature cancellation ratio.  A nonzero coherent sum is required
so that the ratio is defined. -/
noncomputable def quadratureCancellationRatio {ι : Type*} [Fintype ι]
    (w : ι → ℂ) : ℝ :=
  (∑ i : ι, ‖w i‖) / ‖∑ i : ι, w i‖

/-- The absolute-sum to coherent-sum ratio is at least one whenever its
denominator is nonzero. -/
theorem one_le_quadratureCancellationRatio {ι : Type*} [Fintype ι]
    (w : ι → ℂ) (hsum : (∑ i : ι, w i) ≠ 0) :
    1 ≤ quadratureCancellationRatio w := by
  rw [quadratureCancellationRatio]
  apply (le_div_iff₀ (norm_pos_iff.mpr hsum)).2
  simpa using norm_sum_le (Finset.univ : Finset ι) w

end InfoGeometry.Physics.FMDExactContractionBounds
