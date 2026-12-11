/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Contributors
-/
import Mathlib
set_option autoImplicit false

/-!
# Exact finite bounds relevant to sliced dot products

These are integer and real-analysis statements only. They do not model IEEE
rounding, prove an Ozaki decomposition, or certify an FMD kernel. In
particular, the slice bound below is a sufficient integer range calculation
for a proposed 9-bit/64-term tile, not a floating-point implementation proof.
-/

namespace InfoGeometry.Canonical.OzakiFiniteArithmeticBounds

/-- A crude absolute bound for a dot product of `K` pairs of unsigned
`b`-bit integers. -/
def unsignedDotBound (b K : ℕ) : ℕ := K * ((2 ^ b - 1) ^ 2)

/-- For 9-bit unsigned entries, a 64-term integer dot product is below
`2^24`, the familiar exact-integer range associated with a 24-bit
significand. -/
theorem unsignedDotBound_nine_bit_tile :
    unsignedDotBound 9 64 ≤ 2 ^ 24 := by
  norm_num [unsignedDotBound]

/-- Any dot product with 9-bit unsigned entries and at most 64 terms is
bounded by the exact tile bound. -/
theorem unsigned_dot_le_nine_bit_tile
    {K : ℕ} (hK : K ≤ 64) (a c : Fin K → ℕ)
    (ha : ∀ i, a i < 2 ^ 9) (hc : ∀ i, c i < 2 ^ 9) :
    (∑ i : Fin K, a i * c i) ≤ 2 ^ 24 := by
  calc
    (∑ i : Fin K, a i * c i) ≤ K * ((2 ^ 9 - 1) ^ 2) := by
      calc
        (∑ i : Fin K, a i * c i) ≤ ∑ _i : Fin K, (2 ^ 9 - 1) ^ 2 :=
          Finset.sum_le_sum fun i _ => by
            have hai : a i ≤ 2 ^ 9 - 1 := Nat.le_pred_of_lt (ha i)
            have hci : c i ≤ 2 ^ 9 - 1 := Nat.le_pred_of_lt (hc i)
            exact Nat.mul_le_mul hai hci
        _ = K * ((2 ^ 9 - 1) ^ 2) := by simp
    _ ≤ 2 ^ 24 := by
      calc
        K * ((2 ^ 9 - 1) ^ 2) ≤ 64 * ((2 ^ 9 - 1) ^ 2) :=
          Nat.mul_le_mul_right _ hK
        _ ≤ 2 ^ 24 := by norm_num

/-- A 64-term dot product of signed INT8-range integers fits strictly inside
the signed INT32 accumulator range.  This is the accumulator bound needed for
one residue GEMM tile; it does not assert anything about CRT reconstruction or
floating-point input conversion. -/
theorem signed_int8_dot_abs_le_int32
    {K : ℕ} (hK : K ≤ 64) (a c : Fin K → ℤ)
    (ha : ∀ i, -128 ≤ a i ∧ a i ≤ 127)
    (hc : ∀ i, -128 ≤ c i ∧ c i ≤ 127) :
    |∑ i : Fin K, a i * c i| ≤ (2 ^ 20 : ℤ) := by
  have hterm (i : Fin K) : |a i * c i| ≤ (128 : ℤ) * 128 := by
    rw [abs_mul]
    have hia : |a i| ≤ (128 : ℤ) := by
      rcases ha i with ⟨hlo, hhi⟩
      rw [abs_le]
      omega
    have hic : |c i| ≤ (128 : ℤ) := by
      rcases hc i with ⟨hlo, hhi⟩
      rw [abs_le]
      omega
    exact mul_le_mul hia hic (abs_nonneg _) (by norm_num)
  calc
    |∑ i : Fin K, a i * c i| ≤ ∑ i : Fin K, |a i * c i| :=
      Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _i : Fin K, ((128 : ℤ) * 128) :=
      Finset.sum_le_sum fun i _ => hterm i
    _ = (K : ℤ) * (128 * 128) := by simp
    _ ≤ (64 : ℤ) * (128 * 128) := by
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast hK) (by norm_num)
    _ = 2 ^ 20 := by norm_num

/-- The finite cancellation ratio is defined whenever the signed sum is
nonzero. -/
noncomputable def cancellationRatio {ι : Type*} [DecidableEq ι]
    (s : Finset ι) (w : ι → ℝ) : ℝ :=
  (∑ i ∈ s, |w i|) / |∑ i ∈ s, w i|

/-- Triangle inequality gives the exact lower bound `Xi ≥ 1` for the
finite cancellation ratio. This does not estimate its size for any particular
quadrature grid. -/
theorem one_le_cancellationRatio {ι : Type*} [DecidableEq ι]
    (s : Finset ι) (w : ι → ℝ) (hs : (∑ i ∈ s, w i) ≠ 0) :
    1 ≤ cancellationRatio s w := by
  have hden : 0 < |∑ i ∈ s, w i| := abs_pos.mpr hs
  rw [cancellationRatio, le_div_iff₀ hden]
  simpa using (Finset.abs_sum_le_sum_abs (s := s) (f := w))

end InfoGeometry.Canonical.OzakiFiniteArithmeticBounds
