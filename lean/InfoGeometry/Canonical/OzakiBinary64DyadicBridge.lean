/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import Mathlib
import InfoGeometry.Canonical.OzakiIIFP4FP6FP8CRTEmulation

set_option autoImplicit false

/-!
# Finite IEEE binary64 encodings as exact dyadic values

This owner decodes finite IEEE-754 binary64 bit patterns into the existing
integer-mantissa / integer-exponent carrier `DyadicFP`. It proves exact
representation of the finite encoding; it does not model CUDA rounding,
NaN/infinity, subnormal flushing, or the final rounded hardware conversion.
-/

namespace InfoGeometry.Canonical.OzakiBinary64DyadicBridge

open InfoGeometry.Canonical.OzakiIIFP4FP6FP8CRTEmulation

/-- A 64-bit word whose exponent field is not the all-ones NaN/infinity code.
The representation is the subtype of 64-bit words satisfying that finite-value condition. -/
def FiniteBinary64 : Type :=
  { bits : Fin (2 ^ 64) // bits.val / 2 ^ 52 % 2 ^ 11 < 2047 }

/-- The low 52 fraction bits of a finite binary64 encoding. -/
def FiniteBinary64.fractionField (x : FiniteBinary64) : ℕ :=
  x.val.val % 2 ^ 52

/-- The biased 11-bit exponent field of a finite binary64 encoding. -/
def FiniteBinary64.exponentField (x : FiniteBinary64) : ℕ :=
  x.val.val / 2 ^ 52 % 2 ^ 11

/-- The sign bit, extracted from bit 63. -/
def FiniteBinary64.negative (x : FiniteBinary64) : Bool :=
  x.val.val / 2 ^ 63 = 1

/-- The integer significand prescribed by IEEE binary64 decoding, including
the implicit leading bit for normal values. -/
def FiniteBinary64.significand (x : FiniteBinary64) : ℕ :=
  if x.exponentField = 0 then x.fractionField else 2 ^ 52 + x.fractionField

/-- Exact power-of-two exponent in the decoded dyadic value. -/
def FiniteBinary64.scaleExponent (x : FiniteBinary64) : ℤ :=
  if x.exponentField = 0 then -1074 else (x.exponentField : ℤ) - 1075

/-- Exact dyadic interpretation of the finite binary64 word. -/
def FiniteBinary64.toDyadic (x : FiniteBinary64) : ℤ × ℤ :=
  ⟨if x.negative then -(x.significand : ℤ) else x.significand,
    x.scaleExponent⟩

/-- The mathematical real value of the decoded finite IEEE binary64 word. -/
noncomputable def FiniteBinary64.value (x : FiniteBinary64) : ℝ :=
  (if x.negative then (-1 : ℝ) else 1) *
    (if x.exponentField = 0 then (x.fractionField : ℝ)
      else ((2 ^ 52 + x.fractionField : ℕ) : ℝ)) *
    (2 : ℝ) ^ (if x.exponentField = 0 then (-1074 : ℤ)
      else (x.exponentField : ℤ) - 1075)

/-- Decoding a finite binary64 bit pattern into `DyadicFP` preserves its exact
real value, including subnormal values and signed zero. Here `value` is given
directly by the IEEE fraction/exponent/sign fields, while `toDyadic` is the
integer-mantissa representation. -/
theorem FiniteBinary64.value_eq_dyadic (x : FiniteBinary64) :
    x.value = DyadicFP.toReal x.toDyadic := by
  by_cases he : x.exponentField = 0 <;> by_cases hs : x.negative <;>
    simp [FiniteBinary64.value, FiniteBinary64.toDyadic, FiniteBinary64.significand,
      FiniteBinary64.scaleExponent, DyadicFP.toReal, he, hs] <;>
    push_cast <;> ring

/-- Every finite binary64 significand fits strictly below the 54-bit boundary;
normal values use at most 53 significant bits, and subnormals use fewer. -/
theorem FiniteBinary64.significand_lt_two_pow_53 (x : FiniteBinary64) :
    x.significand < 2 ^ 53 := by
  have hf : x.fractionField < 2 ^ 52 := by
    exact Nat.mod_lt _ (by norm_num)
  unfold FiniteBinary64.significand
  split
  · omega
  · omega

/-- The signed integer mantissa in the decoded dyadic representation is
strictly below the binary64 54-bit boundary. -/
theorem FiniteBinary64.toDyadic_mant_abs_lt_two_pow_53
    (x : FiniteBinary64) : |x.toDyadic.1| < 2 ^ 53 := by
  have hs : (x.significand : ℤ) < (2 : ℤ) ^ 53 := by
    exact_mod_cast x.significand_lt_two_pow_53
  unfold FiniteBinary64.toDyadic
  split
  · simp only [abs_neg, abs_of_nonneg (Int.natCast_nonneg _)]
    exact hs
  · simp only [abs_of_nonneg (Int.natCast_nonneg _)]
    exact hs

end InfoGeometry.Canonical.OzakiBinary64DyadicBridge
