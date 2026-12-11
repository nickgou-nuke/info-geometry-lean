/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Matrix.Mul
import Mathlib.Data.ZMod.QuotientRing
import Mathlib.Data.ZMod.ValMinAbs
import Mathlib.Tactic.NormNum
set_option autoImplicit false

/-!
# Integer matrix products through residue channels

The carrier is Mathlib's rectangular matrix over `ℤ`. Reduction uses native
integer cast ring homomorphisms; reconstruction uses `ZMod.prodEquivPi` and
`ZMod.valMinAbs`. A strict bound on the product of the moduli gives an actual
centered decoder, rather than assuming a reconstructed output is correct.

The finite-sum bound applies to every subset of an inner index set. It supplies
the integer range obligation for zero-initialized signed INT32 accumulation.
These are exact integer statements. Floating-point conversion and rounding,
instruction semantics, physical cache residency, and performance are outside
this module's claims.
-/

namespace InfoGeometry.Canonical.ResidueMatrixExactness

open scoped BigOperators Function

/-- A bound for any subset of a dot product, independent of accumulation order.
The radii are natural numbers, so nonnegativity is part of their type. -/
theorem abs_sum_mul_le {ι : Type*} (s : Finset ι) (x y : ι → ℤ) (a b : ℕ)
    (hx : ∀ i ∈ s, |x i| ≤ a) (hy : ∀ i ∈ s, |y i| ≤ b) :
    |∑ i ∈ s, x i * y i| ≤ (s.card : ℤ) * a * b := by
  calc
    |∑ i ∈ s, x i * y i| ≤ ∑ i ∈ s, |x i * y i| :=
      Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _i ∈ s, (a : ℤ) * b := by
      apply Finset.sum_le_sum
      intro i hi
      rw [abs_mul]
      exact mul_le_mul (hx i hi) (hy i hi) (abs_nonneg _) (Int.natCast_nonneg a)
    _ = (s.card : ℤ) * a * b := by
      simp [mul_assoc]

/-- Every entry of an integer matrix product has the stated uniform bound. -/
theorem abs_mul_apply_le {m k n : Type*} [Fintype k]
    (A : Matrix m k ℤ) (B : Matrix k n ℤ) (a b : ℕ)
    (hA : ∀ i l, |A i l| ≤ a) (hB : ∀ l j, |B l j| ≤ b) (i : m) (j : n) :
    |(A * B) i j| ≤ (Fintype.card k : ℤ) * a * b := by
  classical
  simpa only [Matrix.mul_apply, Finset.card_univ] using
    abs_sum_mul_le Finset.univ (fun l ↦ A i l) (fun l ↦ B l j) a b
      (fun l _ ↦ hA i l) (fun l _ ↦ hB l j)

/-- Centered representatives of every positive modulus at most `239` fit in
`[-119, 119]`. Primality or oddness is not needed for this range bound. -/
theorem centered_residue_abs_le_119 (p : ℕ) [NeZero p] (hp : p ≤ 239)
    (x : ZMod p) : |x.valMinAbs| ≤ (119 : ℤ) := by
  have hhalf : p / 2 ≤ 119 := (Nat.div_le_div_right hp).trans (by decide)
  have hx := (ZMod.natAbs_valMinAbs_le x).trans hhalf
  rw [Int.abs_eq_natAbs]
  exact_mod_cast hx

/-- The magnitude bound is well inside signed INT32 for any subset with at
most `2^14` products of centered residues of magnitude at most `119`. -/
theorem abs_sum_mul_le_232013824 {ι : Type*} (s : Finset ι) (x y : ι → ℤ)
    (hs : s.card ≤ 16384)
    (hx : ∀ i ∈ s, |x i| ≤ 119) (hy : ∀ i ∈ s, |y i| ≤ 119) :
    |∑ i ∈ s, x i * y i| ≤ (232013824 : ℤ) := by
  have h := abs_sum_mul_le s x y 119 119 hx hy
  norm_num at h
  have hs' : (s.card : ℤ) ≤ 16384 := by exact_mod_cast hs
  nlinarith

/-- Exact integer range obligation for a zero-initialized INT32 accumulator.
This does not model a hardware instruction or a nonzero GEMM epilogue. -/
theorem signed_int32_sum_bounds {ι : Type*} (s : Finset ι) (x y : ι → ℤ)
    (hs : s.card ≤ 16384)
    (hx : ∀ i ∈ s, |x i| ≤ 119) (hy : ∀ i ∈ s, |y i| ≤ 119) :
    -(2147483648 : ℤ) ≤ ∑ i ∈ s, x i * y i ∧
      (∑ i ∈ s, x i * y i) ≤ (2147483647 : ℤ) := by
  have h := abs_le.mp (abs_sum_mul_le_232013824 s x y hs hx hy)
  constructor <;> omega

/-- Reduction preserves the ordered rectangular product, and centered decoding
recovers it when the modulus is strictly wider than twice the entry bound. -/
theorem centered_decode_mul {m k n : Type*} [Fintype k]
    (A : Matrix m k ℤ) (B : Matrix k n ℤ) (a b p : ℕ)
    (hA : ∀ i l, |A i l| ≤ a) (hB : ∀ l j, |B l j| ≤ b)
    (hp : 2 * (Fintype.card k * a * b) < p) :
    (A.map (Int.castRingHom (ZMod p)) * B.map (Int.castRingHom (ZMod p))).map
        ZMod.valMinAbs = A * B := by
  have hp0 : 0 < p := lt_of_le_of_lt (Nat.zero_le _) hp
  let : NeZero p := ⟨Nat.ne_of_gt hp0⟩
  rw [← Matrix.map_mul]
  ext i j
  change (((A * B) i j : ZMod p).valMinAbs) = (A * B) i j
  apply (ZMod.valMinAbs_spec _ _).2
  refine ⟨rfl, ?_, ?_⟩
  · have h := abs_le.mp (abs_mul_apply_le A B a b hA hB i j)
    have hp' : 2 * ((Fintype.card k : ℤ) * a * b) < p := by
      exact_mod_cast hp
    linarith
  · have h := abs_le.mp (abs_mul_apply_le A B a b hA hB i j)
    have hp' : 2 * ((Fintype.card k : ℤ) * a * b) < p := by
      exact_mod_cast hp
    linarith

/-- Full residue-channel reconstruction using the native CRT inverse.
All matrix products retain their original order. Pairwise coprimality and the
strict product bound are precisely the range and CRT hypotheses. -/
theorem crt_decode_residue_products {ι m k n : Type*} [Fintype ι] [Fintype k]
    (p : ι → ℕ) (hcoprime : Pairwise (Nat.Coprime on p))
    (A : Matrix m k ℤ) (B : Matrix k n ℤ) (a b : ℕ)
    (hA : ∀ i l, |A i l| ≤ a) (hB : ∀ l j, |B l j| ≤ b)
    (hp : 2 * (Fintype.card k * a * b) < ∏ t, p t) :
    (fun i j ↦
      ((ZMod.prodEquivPi p hcoprime).symm (fun t ↦
        (A.map (Int.castRingHom (ZMod (p t))) *
          B.map (Int.castRingHom (ZMod (p t)))) i j)).valMinAbs) = A * B := by
  have hdecode := centered_decode_mul A B a b (∏ t, p t) hA hB hp
  ext i j
  have hcrt :
      (ZMod.prodEquivPi p hcoprime).symm (fun t ↦
        (A.map (Int.castRingHom (ZMod (p t))) *
          B.map (Int.castRingHom (ZMod (p t)))) i j) =
        ((A * B) i j : ZMod (∏ t, p t)) := by
    apply (ZMod.prodEquivPi p hcoprime).injective
    rw [RingEquiv.apply_symm_apply]
    funext t
    rw [ZMod.prodEquivPi_apply, map_intCast]
    exact congrArg (fun M ↦ M i j)
      (Matrix.map_mul (L := A) (M := B) (f := Int.castRingHom (ZMod (p t)))).symm
  rw [hcrt]
  rw [← Matrix.map_mul] at hdecode
  exact congrArg (fun M ↦ M i j) hdecode

end InfoGeometry.Canonical.ResidueMatrixExactness
