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

/-! ## Uniform fixed-point conversion and forward error

The dyadic decoder above represents finite binary64 inputs exactly. The
following separate conversion is the mathematical fixed-point quantizer used
before an integer GEMM: it floors `2^p * x` and rescales. Its error is bounded
explicitly; CRT exactness applies only after this conversion. -/

/-- Integer fixed-point representative at binary scale `2^p`, using floor
rounding (including for negative inputs). -/
noncomputable def fixedPointInteger (p : ℕ) (x : ℝ) : ℤ :=
  Int.floor (x * (2 : ℝ) ^ p)

/-- Real value represented by `fixedPointInteger` at scale `2^p`. -/
noncomputable def fixedPointValue (p : ℕ) (x : ℝ) : ℝ :=
  (fixedPointInteger p x : ℝ) / (2 : ℝ) ^ p

/-- Flooring at scale `2^p` has a one-unit fixed-point error interval,
including for negative reals: `0 ≤ x - q_p(x) < 2^-p`. -/
theorem fixedPointValue_error (p : ℕ) (x : ℝ) :
    0 ≤ x - fixedPointValue p x ∧
      x - fixedPointValue p x < 1 / (2 : ℝ) ^ p := by
  let scale : ℝ := (2 : ℝ) ^ p
  have hscale : 0 < scale := by positivity
  have hfloorLo : (fixedPointInteger p x : ℝ) ≤ x * scale := by
    exact_mod_cast Int.floor_le (x * scale)
  have hfloorHi : x * scale < (fixedPointInteger p x : ℝ) + 1 := by
    exact_mod_cast Int.lt_floor_add_one (x * scale)
  have hscaled :
      0 ≤ x * scale - (fixedPointInteger p x : ℝ) ∧
        x * scale - (fixedPointInteger p x : ℝ) < 1 := by
    constructor <;> linarith
  have hrepr : x - fixedPointValue p x =
      (x * scale - (fixedPointInteger p x : ℝ)) / scale := by
    change x - (Int.floor (x * (2 : ℝ) ^ p) : ℝ) / (2 : ℝ) ^ p = _
    rw [eq_div_iff hscale.ne']
    dsimp [scale]
    field_simp [pow_ne_zero p (by norm_num : (2 : ℝ) ≠ 0)]
    rfl
  rw [hrepr]
  constructor
  · exact div_nonneg hscaled.1 hscale.le
  · change (x * scale - (fixedPointInteger p x : ℝ)) / scale <
      1 / scale
    exact div_lt_div_of_pos_right hscaled.2 hscale

/-- Absolute fixed-point error is at most one unit at the chosen binary scale. -/
theorem fixedPointValue_abs_error_le (p : ℕ) (x : ℝ) :
    |x - fixedPointValue p x| ≤ 1 / (2 : ℝ) ^ p := by
  obtain ⟨hlo, hhi⟩ := fixedPointValue_error p x
  rw [abs_of_nonneg hlo]
  exact hhi.le

/-- The magnitude of a floored fixed-point representative is bounded by the
input magnitude plus one fixed-point unit. -/
theorem fixedPointValue_abs_le (p : ℕ) (x : ℝ) :
    |fixedPointValue p x| ≤ |x| + 1 / (2 : ℝ) ^ p := by
  calc
    |fixedPointValue p x| = |x - (x - fixedPointValue p x)| := by
      congr 1
      ring
    _ ≤ |x - 0| + |0 - (x - fixedPointValue p x)| := abs_sub_le x 0 _
    _ = |x| + |x - fixedPointValue p x| := by
      rw [sub_zero, zero_sub, abs_neg]
    _ ≤ |x| + 1 / (2 : ℝ) ^ p := by
      gcongr
      exact fixedPointValue_abs_error_le p x

/-- Forward error for an exact finite dot product after independently flooring
both operands to the same fixed-point scale. This is an input-conversion bound;
it makes no assumption about a particular residue implementation. -/
theorem fixedPointDotProduct_error {K : ℕ} (p : ℕ)
    (a b : Fin K → ℝ) (A B : ℝ)
    (ha : ∀ i, |a i| ≤ A) (hb : ∀ i, |b i| ≤ B) :
    |(∑ i : Fin K, a i * b i) -
      (∑ i : Fin K, fixedPointValue p (a i) * fixedPointValue p (b i))| ≤
      (K : ℝ) *
        ((1 / (2 : ℝ) ^ p) * B +
          (A + 1 / (2 : ℝ) ^ p) * (1 / (2 : ℝ) ^ p)) := by
  let δ : ℝ := 1 / (2 : ℝ) ^ p
  have hδ : 0 ≤ δ := by positivity
  have hterm (i : Fin K) :
      |a i * b i - fixedPointValue p (a i) * fixedPointValue p (b i)| ≤
        δ * B + (A + δ) * δ := by
    have hea := fixedPointValue_abs_error_le p (a i)
    have heb := fixedPointValue_abs_error_le p (b i)
    have hqa := fixedPointValue_abs_le p (a i)
    have hea' : |a i - fixedPointValue p (a i)| ≤ δ := by simpa [δ] using hea
    have heb' : |b i - fixedPointValue p (b i)| ≤ δ := by simpa [δ] using heb
    have hqa' : |fixedPointValue p (a i)| ≤ A + δ := by
      calc
        |fixedPointValue p (a i)| ≤ |a i| + δ := by simpa [δ] using hqa
        _ ≤ A + δ := add_le_add (ha i) le_rfl
    have hterm1 :
        |a i - fixedPointValue p (a i)| * |b i| ≤ δ * B := by
      exact (mul_le_mul_of_nonneg_right hea' (abs_nonneg (b i))).trans
        (mul_le_mul_of_nonneg_left (hb i) hδ)
    have hterm2 :
        |fixedPointValue p (a i)| * |b i - fixedPointValue p (b i)| ≤
          (A + δ) * δ := by
      exact (mul_le_mul_of_nonneg_left heb' (abs_nonneg (fixedPointValue p (a i)))).trans
        (mul_le_mul_of_nonneg_right hqa' hδ)
    calc
      |a i * b i - fixedPointValue p (a i) * fixedPointValue p (b i)| =
          |(a i - fixedPointValue p (a i)) * b i +
            fixedPointValue p (a i) * (b i - fixedPointValue p (b i))| := by
              congr 1
              ring
      _ ≤ |(a i - fixedPointValue p (a i)) * b i| +
            |fixedPointValue p (a i) * (b i - fixedPointValue p (b i))| := by
              simpa using abs_sub_le
                ((a i - fixedPointValue p (a i)) * b i) 0
                (-(fixedPointValue p (a i) * (b i - fixedPointValue p (b i))))
      _ = |a i - fixedPointValue p (a i)| * |b i| +
            |fixedPointValue p (a i)| * |b i - fixedPointValue p (b i)| := by
              rw [abs_mul, abs_mul]
      _ ≤ δ * B + (A + δ) * δ := by
              exact add_le_add hterm1 hterm2
  calc
    |(∑ i : Fin K, a i * b i) -
        (∑ i : Fin K, fixedPointValue p (a i) * fixedPointValue p (b i))| =
        |∑ i : Fin K,
          (a i * b i - fixedPointValue p (a i) * fixedPointValue p (b i))| := by
            rw [← Finset.sum_sub_distrib]
    _ ≤ ∑ i : Fin K,
          |a i * b i - fixedPointValue p (a i) * fixedPointValue p (b i)| :=
            Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _i : Fin K, (δ * B + (A + δ) * δ) :=
          Finset.sum_le_sum fun i _ => hterm i
    _ = (K : ℝ) * (δ * B + (A + δ) * δ) := by simp [mul_add]
    _ = (K : ℝ) *
        ((1 / (2 : ℝ) ^ p) * B +
          (A + 1 / (2 : ℝ) ^ p) * (1 / (2 : ℝ) ^ p)) := by rfl

end InfoGeometry.Canonical.OzakiBinary64DyadicBridge
