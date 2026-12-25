/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import Mathlib.Data.Fin.Basic
import Mathlib.Data.Nat.Bitwise
import Mathlib.Logic.Equiv.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Cantor Bitword Lattice, Dilated Arithmetic, and SWAR Torus Addition

Pure-mathematics formalization of:
1. The base-`m` carry function `carry m x y = (x + y) / m` and its normalized
   2-cocycle identity for natural representatives.
2. Explicit Cantor bijections `cantorDeinterleave : (ℕ → Bool) ≃ (Fin d → ℕ → Bool)`,
   the symmetric two-way split `twoWaySplit : (ℤ → Bool) ≃ (ℕ → Bool) × (ℕ → Bool)`
   with orientation-reversal swap `two_way_split_flip`, and the combined product
   equivalence `twoWaySplitDeinterleave`.
3. Bit-dilated lane arithmetic (`dilate`, `laneMask`, `compMask`): bit-extraction
   lemmas for `a + 2 ^ d * b`, `dilate_mod_two_pow`, mask recovery
   `dilate_add_comp_mask_and_lane_mask`, carry-aware dilated addition
   `dilated_add_carry` / `dilated_add`, forward hopping `dilated_hop_forward`, and
   backward torus/positive hopping `dilated_hop_backward` / `dilated_hop_backward_pos`.
4. SWAR simultaneous packed torus addition `swarTorusAdd` and its correctness theorem
   `swar_torus_add` across `d` contiguous `b`-bit lanes (`b ≥ 1`).
-/

set_option autoImplicit false

namespace InfoGeometry.PureMath.CantorBitwordLattice

/-- The carry produced when adding natural representatives in base `m`. -/
def carry (m x y : ℕ) : ℕ := (x + y) / m

/-- Carries satisfy the normalized associativity (2-cocycle) identity. -/
theorem carry_two_cocycle {m : ℕ} (hm : 0 < m) (x y z : ℕ) :
    carry m x y + carry m ((x + y) % m) z =
      carry m x ((y + z) % m) + carry m y z := by
  unfold carry
  have hleft : (x + y + z) / m = ((x + y) % m + z) / m + (x + y) / m := by
    have hdiv := Nat.div_add_mod (x + y) m
    have hsplit : x + y + z = ((x + y) % m + z) + m * ((x + y) / m) := by omega
    rw [hsplit, Nat.add_mul_div_left _ _ hm]
  have hright : (x + y + z) / m = (x + (y + z) % m) / m + (y + z) / m := by
    have hdiv := Nat.div_add_mod (y + z) m
    have hsplit : x + y + z = (x + (y + z) % m) + m * ((y + z) / m) := by omega
    rw [hsplit, Nat.add_mul_div_left _ _ hm]
  omega

section CantorBijections

/-- Bijection between a 1D Cantor bitstream `ℕ → Bool` and a `d`-dimensional
    product of Cantor bitstreams `Fin d → ℕ → Bool` via bit-interleaving
    `n ↦ (n % d, n / d)` and `(r, k) ↦ d * k + r`. -/
def cantorDeinterleave (d : ℕ) (hd : 0 < d) :
    (ℕ → Bool) ≃ (Fin d → ℕ → Bool) where
  toFun b r k := b (d * k + r.val)
  invFun f n := f ⟨n % d, Nat.mod_lt n hd⟩ (n / d)
  left_inv b := by
    funext n
    have h : d * (n / d) + n % d = n := Nat.div_add_mod n d
    simp [h]
  right_inv f := by
    funext r k
    have hmod : (d * k + r.val) % d = r.val := by
      rw [Nat.mul_add_mod, Nat.mod_eq_of_lt r.isLt]
    have hdiv : (d * k + r.val) / d = k := by
      rw [Nat.mul_add_div hd, Nat.div_eq_of_lt r.isLt, add_zero]
    simp [hmod, hdiv]

/-- Symmetric split of a two-way Cantor sequence `ℤ → Bool` into two half-lines. -/
def twoWaySplit : (ℤ → Bool) ≃ (ℕ → Bool) × (ℕ → Bool) where
  toFun b := (fun n => b (n : ℤ), fun n => b (-1 - (n : ℤ)))
  invFun p z := if 0 ≤ z then p.1 z.toNat else p.2 (-1 - z).toNat
  left_inv b := by
    funext z
    dsimp
    by_cases hz : 0 ≤ z
    · simp only [hz, ↓reduceIte]; congr 1; omega
    · simp only [hz, ↓reduceIte]; congr 1; omega
  right_inv p := by
    refine Prod.ext (funext fun n => ?_) (funext fun n => ?_)
    · dsimp
    · dsimp
      have hneg : ¬ (0 : ℤ) ≤ -1 - (n : ℤ) := by omega
      simp only [hneg, ↓reduceIte]
      have hsub : -1 - (-1 - (n : ℤ)) = (n : ℤ) := by ring
      rw [hsub, Int.toNat_natCast]

/-- Orientation-reversing involution `z ↦ -1 - z` on `ℤ → Bool` swaps the two halves. -/
theorem two_way_split_flip (b : ℤ → Bool) :
    twoWaySplit (fun z => b (-1 - z)) = (twoWaySplit b).swap := by
  refine Prod.ext (funext fun n => rfl) (funext fun n => ?_)
  dsimp [twoWaySplit]
  congr 1; omega

/-- Full `(d, d)` symmetrically split bijection from a single two-way Cantor cylinder. -/
def twoWaySplitDeinterleave (d : ℕ) (hd : 0 < d) :
    (ℤ → Bool) ≃ (Fin d → ℕ → Bool) × (Fin d → ℕ → Bool) :=
  twoWaySplit.trans ((cantorDeinterleave d hd).prodCongr (cantorDeinterleave d hd))

end CantorBijections

section DilatedLatticeHopping

/-- Bit-dilation of the low `b` bits of `x` with stride `d`:
    bit `k` of `x` is placed at bit position `d * k`. -/
def dilate (d : ℕ) : ℕ → ℕ → ℕ
  | 0, _ => 0
  | b + 1, x => (x % 2) + 2 ^ d * dilate d b (x / 2)

/-- Dilated mask for lane 0: 1s at positions `0, d, 2d, ..., (b-1)d`. -/
def laneMask (d : ℕ) : ℕ → ℕ
  | 0 => 0
  | b + 1 => 1 + 2 ^ d * laneMask d b

/-- Complement mask inside `[0, d*b)`: 1s at all non-lane-0 positions. -/
def compMask (d : ℕ) : ℕ → ℕ
  | 0 => 0
  | b + 1 => (2 ^ d - 2) + 2 ^ d * compMask d b

lemma test_bit_add_two_pow_mul {d a b k : ℕ} (ha : a < 2 ^ d) :
    (a + 2 ^ d * b).testBit k = if k < d then a.testBit k else b.testBit (k - d) := by
  simp only [Nat.testBit, Nat.shiftRight_eq_div_pow]
  by_cases hk : k < d
  · simp only [hk, ↓reduceIte]
    have hpow : 2 ^ d = 2 ^ k * (2 * 2 ^ (d - k - 1)) := by
      have hexp : d = k + 1 + (d - k - 1) := by omega
      conv_lhs => rw [hexp, Nat.pow_add, Nat.pow_succ]
      ring
    have hdiv : (a + 2 ^ d * b) / 2 ^ k = a / 2 ^ k + 2 * (2 ^ (d - k - 1) * b) := by
      rw [hpow, mul_assoc, Nat.add_mul_div_left _ _ (Nat.pow_pos (by omega : 0 < 2)),
          Nat.mul_assoc]
    rw [hdiv, Nat.and_comm 1 _, Nat.and_comm 1 (a / 2 ^ k), Nat.and_one_is_mod,
        Nat.and_one_is_mod, Nat.add_mul_mod_self_left]
  · simp only [hk, ↓reduceIte]
    have hpow : 2 ^ k = 2 ^ d * 2 ^ (k - d) := by
      rw [← Nat.pow_add]; congr 1; omega
    have hdiv : (a + 2 ^ d * b) / 2 ^ k = b / 2 ^ (k - d) := by
      rw [hpow, ← Nat.div_div_eq_div_mul,
          Nat.add_mul_div_left _ _ (Nat.pow_pos (by omega : 0 < 2)),
          Nat.div_eq_of_lt ha, zero_add]
    rw [hdiv]

lemma and_add_two_pow_mul {d a u b v : ℕ} (ha : a < 2 ^ d) (hu : u < 2 ^ d) :
    (a + 2 ^ d * b) &&& (u + 2 ^ d * v) = (a &&& u) + 2 ^ d * (b &&& v) := by
  apply Nat.eq_of_testBit_eq
  intro k
  have hau : a &&& u < 2 ^ d := lt_of_le_of_lt Nat.and_le_left ha
  rw [Nat.testBit_and, test_bit_add_two_pow_mul ha, test_bit_add_two_pow_mul hu,
      test_bit_add_two_pow_mul hau]
  by_cases hk : k < d
  · simp [hk, Nat.testBit_and]
  · simp [hk, Nat.testBit_and]

lemma xor_add_two_pow_mul {d a u b v : ℕ} (ha : a < 2 ^ d) (hu : u < 2 ^ d) :
    (a + 2 ^ d * b) ^^^ (u + 2 ^ d * v) = (a ^^^ u) + 2 ^ d * (b ^^^ v) := by
  apply Nat.eq_of_testBit_eq
  intro k
  have h1 : (a ^^^ u).testBit k = (a.testBit k ^^ u.testBit k) := Nat.testBit_xor a u k
  have hau : a ^^^ u < 2 ^ d := Nat.xor_lt_two_pow ha hu
  rw [Nat.testBit_xor, test_bit_add_two_pow_mul ha, test_bit_add_two_pow_mul hu,
      test_bit_add_two_pow_mul hau]
  by_cases hk : k < d
  · simp [hk, h1]
  · simp [hk, Nat.testBit_xor]

lemma two_le_two_pow {d : ℕ} (hd : 1 ≤ d) : 2 ≤ 2 ^ d := by
  calc 2 = 2 ^ 1 := by simp
    _ ≤ 2 ^ d := Nat.pow_le_pow_right (by omega) hd

lemma two_pow_sub_two_even {d : ℕ} (hd : 1 ≤ d) : (2 ^ d - 2) % 2 = 0 := by
  have h2d : 2 ≤ 2 ^ d := two_le_two_pow hd
  have hpow : 2 ^ d = 2 * 2 ^ (d - 1) := by
    rw [Nat.mul_comm 2, ← Nat.pow_succ, Nat.succ_eq_add_one, Nat.sub_add_cancel hd]
  omega

/-- Disjointness / masking recovery: adding `compMask` does not alter the dilated lane. -/
lemma dilate_add_comp_mask_and_lane_mask (d : ℕ) (hd : 1 ≤ d) :
    ∀ b x, (dilate d b x + compMask d b) &&& laneMask d b = dilate d b x
  | 0, _ => by simp [dilate, compMask, laneMask]
  | b + 1, x => by
      have h2d : 2 ≤ 2 ^ d := two_le_two_pow hd
      have ha : x % 2 + (2 ^ d - 2) < 2 ^ d := by omega
      have hu : 1 < 2 ^ d := by omega
      have hsum : dilate d (b + 1) x + compMask d (b + 1) =
          (x % 2 + (2 ^ d - 2)) + 2 ^ d * (dilate d b (x / 2) + compMask d b) := by
        dsimp [dilate, compMask]
        rw [Nat.mul_add]
        omega
      rw [hsum, laneMask, and_add_two_pow_mul ha hu,
          dilate_add_comp_mask_and_lane_mask d hd b (x / 2), Nat.and_one_is_mod]
      have hlow : (x % 2 + (2 ^ d - 2)) % 2 = x % 2 := by
        have hev := two_pow_sub_two_even hd
        omega
      rw [hlow]; rfl

/-- Dilation only depends on the low `b` bits of its input. -/
theorem dilate_mod_two_pow (d : ℕ) : ∀ b x, dilate d b (x % 2 ^ b) = dilate d b x
  | 0, _ => rfl
  | b + 1, x => by
      dsimp [dilate]
      have hpow : 2 ^ (b + 1) = 2 * 2 ^ b := by rw [Nat.pow_succ, Nat.mul_comm]
      have hrem_lt : 2 * ((x / 2) % 2 ^ b) + x % 2 < 2 * 2 ^ b := by
        have h1 : (x / 2) % 2 ^ b < 2 ^ b :=
          Nat.mod_lt _ (Nat.pow_pos (by omega : 0 < 2))
        omega
      have hx_split :
          x = (2 * 2 ^ b) * ((x / 2) / 2 ^ b) +
            (2 * ((x / 2) % 2 ^ b) + x % 2) := by
        have h1 := Nat.div_add_mod x 2
        have h2 := Nat.div_add_mod (x / 2) (2 ^ b)
        linarith
      have hrem : x % 2 ^ (b + 1) = 2 * ((x / 2) % 2 ^ b) + x % 2 := by
        rw [hpow]
        conv_lhs => rw [hx_split]
        rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hrem_lt]
      have hmod2 : (x % 2 ^ (b + 1)) % 2 = x % 2 := by
        rw [hrem]
        omega
      have hdiv2 : (x % 2 ^ (b + 1)) / 2 = (x / 2) % 2 ^ b := by
        rw [hrem]
        omega
      rw [hmod2, hdiv2, dilate_mod_two_pow d b (x / 2)]

/-- Exact lane-zero dilated addition with carry-in `c ≤ 1`. -/
theorem dilated_add_carry (d : ℕ) (hd : 1 ≤ d) :
    ∀ b x y c, c ≤ 1 →
      (dilate d b x + compMask d b + dilate d b y + c) &&& laneMask d b =
        dilate d b (x + y + c)
  | 0, _, _, _, _ => by simp [dilate, compMask, laneMask]
  | b + 1, x, y, c, hc => by
      have h2d : 2 ≤ 2 ^ d := two_le_two_pow hd
      have hu : 1 < 2 ^ d := by omega
      have hev : (2 ^ d - 2) % 2 = 0 := two_pow_sub_two_even hd
      by_cases hs : x % 2 + y % 2 + c < 2
      · have hsum : dilate d (b + 1) x + compMask d (b + 1) + dilate d (b + 1) y + c =
            (x % 2 + y % 2 + c + (2 ^ d - 2)) +
              2 ^ d * (dilate d b (x / 2) + compMask d b + dilate d b (y / 2) + 0) := by
          dsimp [dilate, compMask]
          simp only [Nat.mul_add]
          omega
        rw [hsum, laneMask, and_add_two_pow_mul (by omega) hu,
            dilated_add_carry d hd b (x / 2) (y / 2) 0 (by omega),
            Nat.and_one_is_mod]
        have hmod : (x % 2 + y % 2 + c + (2 ^ d - 2)) % 2 = (x + y + c) % 2 := by omega
        have hdiv : (x + y + c) / 2 = x / 2 + y / 2 + 0 := by omega
        rw [hmod, dilate, hdiv]
      · have hsum : dilate d (b + 1) x + compMask d (b + 1) + dilate d (b + 1) y + c =
            (x % 2 + y % 2 + c - 2) +
              2 ^ d * (dilate d b (x / 2) + compMask d b + dilate d b (y / 2) + 1) := by
          dsimp [dilate, compMask]
          rw [Nat.mul_add, Nat.mul_add, Nat.mul_add, Nat.mul_one]
          omega
        rw [hsum, laneMask, and_add_two_pow_mul (by omega) hu,
            dilated_add_carry d hd b (x / 2) (y / 2) 1 (by omega),
            Nat.and_one_is_mod]
        have hmod : (x % 2 + y % 2 + c - 2) % 2 = (x + y + c) % 2 := by omega
        have hdiv : (x + y + c) / 2 = x / 2 + y / 2 + 1 := by omega
        rw [hmod, dilate, hdiv]

/-- Generalized lane-zero dilated addition without carry-in. -/
theorem dilated_add (d : ℕ) (hd : 1 ≤ d) (b x y : ℕ) :
    (dilate d b x + compMask d b + dilate d b y) &&& laneMask d b = dilate d b (x + y) := by
  simpa using dilated_add_carry d hd b x y 0 (by omega)

/-- The value of a dilated coordinate placed in lane `r` of a stride-`d` word. -/
def dilateLane (d b r x : ℕ) : ℕ := 2 ^ r * dilate d b x

/-- Mask selecting lane `r` in a stride-`d`, depth-`b` bit-interleaved word. -/
def laneMaskAt (d b r : ℕ) : ℕ := 2 ^ r * laneMask d b

/-- Carry-teleportation mask for lane `r`. The low `r` one-bits are inert because
    both lane operands have zeros there; above them this is the shifted lane-zero mask. -/
def laneCompMaskAt (d b r : ℕ) : ℕ := (2 ^ r - 1) + 2 ^ r * compMask d b

/-- Exact dilated addition in any offset lane. This is the arithmetic core of a
    source-to-destination packed-lane adder after its source lane has been aligned
    to the destination offset. The theorem is over `ℕ`; machine-word truncation is
    a separate fixed-width implementation obligation. -/
theorem dilated_lane_add (d : ℕ) (hd : 1 ≤ d) (b r x y : ℕ) :
    (dilateLane d b r x + laneCompMaskAt d b r + dilateLane d b r y) &&&
        laneMaskAt d b r = dilateLane d b r (x + y) := by
  have hsum : dilateLane d b r x + laneCompMaskAt d b r + dilateLane d b r y =
      (2 ^ r - 1) + 2 ^ r * (dilate d b x + compMask d b + dilate d b y) := by
    dsimp [dilateLane, laneCompMaskAt]
    rw [Nat.mul_add, Nat.mul_add]
    omega
  have hlow : 2 ^ r - 1 < 2 ^ r := by
    have hp : 0 < 2 ^ r := Nat.pow_pos (by omega : 0 < 2)
    omega
  have hupper : 0 < 2 ^ r := Nat.pow_pos (by omega : 0 < 2)
  rw [hsum, show laneMaskAt d b r = 0 + 2 ^ r * laneMask d b by simp [laneMaskAt],
    and_add_two_pow_mul hlow hupper]
  simp only [Nat.and_zero, zero_add]
  rw [dilated_add d hd b x y]
  rfl

/-- Exact dilated-integer forward hopping theorem for arbitrary dimension `d ≥ 1`
    and bit-depth `b`: adding `compMask + 1` and masking by `laneMask` computes
    the exact mod-`2^b` increment `x ↦ x + 1` directly on the bit-interleaved word
    with zero unpacking. -/
theorem dilated_hop_forward (d : ℕ) (hd : 1 ≤ d) :
    ∀ b x, (dilate d b x + compMask d b + 1) &&& laneMask d b = dilate d b (x + 1)
  | 0, _ => by simp [dilate, compMask, laneMask]
  | b + 1, x => by
      have h2d : 2 ≤ 2 ^ d := two_le_two_pow hd
      have hu : 1 < 2 ^ d := by omega
      by_cases hx : x % 2 = 0
      · have hsum : dilate d (b + 1) x + compMask d (b + 1) + 1 =
            (2 ^ d - 1) + 2 ^ d * (dilate d b (x / 2) + compMask d b) := by
          dsimp [dilate, compMask]
          rw [hx, zero_add, Nat.mul_add]
          omega
        rw [hsum, laneMask, and_add_two_pow_mul (by omega) hu,
            dilate_add_comp_mask_and_lane_mask d hd b (x / 2), Nat.and_one_is_mod]
        have hodd : (2 ^ d - 1) % 2 = 1 := by
          have hev := two_pow_sub_two_even hd; omega
        have hmod1 : (x + 1) % 2 = 1 := by omega
        have hdiv1 : (x + 1) / 2 = x / 2 := by omega
        rw [hodd, dilate, hmod1, hdiv1]
      · have hx1 : x % 2 = 1 := by omega
        have hsum : dilate d (b + 1) x + compMask d (b + 1) + 1 =
            0 + 2 ^ d * (dilate d b (x / 2) + compMask d b + 1) := by
          dsimp [dilate, compMask]
          rw [hx1, Nat.mul_add, Nat.mul_add, Nat.mul_one]
          omega
        rw [hsum, laneMask, and_add_two_pow_mul (by omega) hu,
            dilated_hop_forward d hd b (x / 2)]
        have hmod0 : (x + 1) % 2 = 0 := by omega
        have hdiv0 : (x + 1) / 2 = x / 2 + 1 := by omega
        simp [dilate, hmod0, hdiv0]

private lemma comp_mask_add_dilate_all_ones (d : ℕ) (hd : 1 ≤ d) :
    ∀ b, compMask d b + dilate d b (2 ^ b - 1) = 2 ^ (d * b) - 1
  | 0 => by simp [compMask, dilate]
  | b + 1 => by
      have h2d : 2 ≤ 2 ^ d := two_le_two_pow hd
      have h2b : 1 ≤ 2 ^ b := Nat.pow_pos (by omega : 0 < 2)
      have h2db : 1 ≤ 2 ^ (d * b) := Nat.pow_pos (by omega : 0 < 2)
      have hpow_b : 2 ^ (b + 1) = 2 * 2 ^ b := by rw [Nat.pow_succ, Nat.mul_comm]
      have hmod : (2 ^ (b + 1) - 1) % 2 = 1 := by omega
      have hdiv : (2 ^ (b + 1) - 1) / 2 = 2 ^ b - 1 := by omega
      have hih := comp_mask_add_dilate_all_ones d hd b
      have hmul_pow : 2 ^ (d * (b + 1)) = 2 ^ d * 2 ^ (d * b) := by
        rw [Nat.mul_add, Nat.mul_one, Nat.pow_add, Nat.mul_comm (2 ^ (d * b))]
      dsimp [compMask, dilate]
      rw [hmod, hdiv, hmul_pow]
      have hmul : 2 ^ d * compMask d b + 2 ^ d * dilate d b (2 ^ b - 1) =
          2 ^ d * (2 ^ (d * b) - 1) := by
        rw [← Nat.mul_add, hih]
      have hsub : 2 ^ d * (2 ^ (d * b) - 1) = 2 ^ d * 2 ^ (d * b) - 2 ^ d := by
        rw [Nat.mul_sub_left_distrib, Nat.mul_one]
      have hle : 2 ^ d ≤ 2 ^ d * 2 ^ (d * b) := Nat.le_mul_of_pos_right _ h2db
      omega

private lemma dilate_le_lane_mask (d : ℕ) : ∀ b x, dilate d b x ≤ laneMask d b
  | 0, _ => le_rfl
  | b + 1, x => by
      dsimp [dilate, laneMask]
      have h1 : x % 2 ≤ 1 := by omega
      have h2 := dilate_le_lane_mask d b (x / 2)
      exact Nat.add_le_add h1 (Nat.mul_le_mul_left _ h2)

private lemma lane_mask_lt_two_pow (d : ℕ) (hd : 1 ≤ d) :
    ∀ b, laneMask d b < 2 ^ (d * b)
  | 0 => by simp [laneMask]
  | b + 1 => by
      have h2d : 2 ≤ 2 ^ d := two_le_two_pow hd
      have hih := lane_mask_lt_two_pow d hd b
      have hmul_pow : 2 ^ (d * (b + 1)) = 2 ^ d * 2 ^ (d * b) := by
        rw [Nat.mul_add, Nat.mul_one, Nat.pow_add, Nat.mul_comm (2 ^ (d * b))]
      dsimp [laneMask]
      rw [hmul_pow]
      have hstep : 1 + 2 ^ d * laneMask d b ≤ 1 + 2 ^ d * (2 ^ (d * b) - 1) := by
        exact Nat.add_le_add_left (Nat.mul_le_mul_left _ (by omega)) 1
      have h2db : 1 ≤ 2 ^ (d * b) := Nat.pow_pos (by omega : 0 < 2)
      have hsub : 2 ^ d * (2 ^ (d * b) - 1) = 2 ^ d * 2 ^ (d * b) - 2 ^ d := by
        rw [Nat.mul_sub_left_distrib, Nat.mul_one]
      have hle : 2 ^ d ≤ 2 ^ d * 2 ^ (d * b) := Nat.le_mul_of_pos_right _ h2db
      omega

private lemma dilate_pos_of_mod_pos (d : ℕ) :
    ∀ b x, 0 < x % 2 ^ b → 0 < dilate d b x
  | 0, x, hx => by
      rw [pow_zero, Nat.mod_one] at hx
      exact absurd hx (by omega)
  | b + 1, x, hx => by
      dsimp [dilate]
      have h2p : 1 ≤ 2 ^ d := Nat.pow_pos (by omega : 0 < 2)
      by_cases hmod : x % 2 = 0
      · have hdiv_pos : 0 < (x / 2) % 2 ^ b := by
          have hpow : 2 ^ (b + 1) = 2 * 2 ^ b := by rw [Nat.pow_succ, Nat.mul_comm]
          have hx_split : x = 2 * (x / 2) + x % 2 := by
            have h1 := Nat.div_add_mod x 2
            linarith
          have : x % (2 * 2 ^ b) = 2 * ((x / 2) % 2 ^ b) + x % 2 := by
            have h2 := Nat.div_add_mod (x / 2) (2 ^ b)
            have hrem_lt : 2 * ((x / 2) % 2 ^ b) + x % 2 < 2 * 2 ^ b := by
              have hlt : (x / 2) % 2 ^ b < 2 ^ b :=
                Nat.mod_lt (x / 2) (Nat.pow_pos (by omega : 0 < 2))
              omega
            have hsplit : x = (2 * 2 ^ b) * ((x / 2) / 2 ^ b) +
                (2 * ((x / 2) % 2 ^ b) + x % 2) := by linarith
            conv_lhs => rw [hsplit]
            rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hrem_lt]
          rw [hpow] at hx
          omega
        have hih := dilate_pos_of_mod_pos d b (x / 2) hdiv_pos
        exact Nat.add_pos_right _ (Nat.mul_pos h2p hih)
      · omega

/-- Exact dilated-integer backward torus hopping theorem for arbitrary dimension `d ≥ 1`
    and bit-depth `b`: adding `2^(d*b) - 1` and masking by `laneMask` computes the exact
    mod-`2^b` decrement `x ↦ x + 2^b - 1` directly on the bit-interleaved word. -/
theorem dilated_hop_backward (d : ℕ) (hd : 1 ≤ d) (b x : ℕ) :
    (dilate d b x + (2 ^ (d * b) - 1)) &&& laneMask d b = dilate d b (x + 2 ^ b - 1) := by
  have h2b : 1 ≤ 2 ^ b := Nat.pow_pos (by omega : 0 < 2)
  have hsub_add : x + 2 ^ b - 1 = x + (2 ^ b - 1) := by omega
  rw [← comp_mask_add_dilate_all_ones d hd b, ← add_assoc, hsub_add]
  exact dilated_add d hd b x (2 ^ b - 1)

/-- Direct `ℕ`-subtraction backward hopping away from `0 mod 2^b`. -/
theorem dilated_hop_backward_pos (d : ℕ) (hd : 1 ≤ d) (b x : ℕ) (hx : 0 < x % 2 ^ b) :
    (dilate d b x - 1) &&& laneMask d b = dilate d b (x - 1) := by
  have hdil_pos : 0 < dilate d b x := dilate_pos_of_mod_pos d b x hx
  have hdil_lt : dilate d b x < 2 ^ (d * b) :=
    lt_of_le_of_lt (dilate_le_lane_mask d b x) (lane_mask_lt_two_pow d hd b)
  have h2db : 1 ≤ 2 ^ (d * b) := Nat.pow_pos (by omega : 0 < 2)
  have hlane_lt : laneMask d b < 2 ^ (d * b) := lane_mask_lt_two_pow d hd b
  have hadd : dilate d b x + (2 ^ (d * b) - 1) = (dilate d b x - 1) + 2 ^ (d * b) * 1 := by
    omega
  have hand_top : ((dilate d b x - 1) + 2 ^ (d * b) * 1) &&& (laneMask d b + 2 ^ (d * b) * 0) =
      ((dilate d b x - 1) &&& laneMask d b) + 2 ^ (d * b) * (1 &&& 0) :=
    and_add_two_pow_mul (by omega) hlane_lt
  have hback := dilated_hop_backward d hd b x
  rw [hadd] at hback
  have hleft : ((dilate d b x - 1) + 2 ^ (d * b) * 1) &&& laneMask d b =
      (dilate d b x - 1) &&& laneMask d b := by
    have h0 : laneMask d b + 2 ^ (d * b) * 0 = laneMask d b := by ring
    rw [← h0, hand_top]
    simp
  rw [hleft] at hback
  have h2b : 1 ≤ 2 ^ b := Nat.pow_pos (by omega : 0 < 2)
  have hx1 : 1 ≤ x := by
    by_contra hlt
    have hx0 : x = 0 := by omega
    rw [hx0, Nat.zero_mod] at hx
    omega
  have hmod_eq : dilate d b (x + 2 ^ b - 1) = dilate d b (x - 1) := by
    rw [← dilate_mod_two_pow d b (x + 2 ^ b - 1), ← dilate_mod_two_pow d b (x - 1)]
    have hexp : x + 2 ^ b - 1 = (x - 1) + 2 ^ b := by omega
    rw [hexp, Nat.add_mod_right]
  rw [hback, hmod_eq]

end DilatedLatticeHopping

section SwarTorusAddition

/-- High-bit mask for `d` contiguous `b`-bit lanes: bit `b - 1` of each lane is `1`. -/
def swarHiMask (b : ℕ) : ℕ → ℕ
  | 0 => 0
  | d + 1 => 2 ^ (b - 1) + 2 ^ b * swarHiMask b d

/-- Low-bits mask for `d` contiguous `b`-bit lanes: bits `0 .. b - 2` of each lane are `1`. -/
def swarLoMask (b : ℕ) : ℕ → ℕ
  | 0 => 0
  | d + 1 => (2 ^ (b - 1) - 1) + 2 ^ b * swarLoMask b d

/-- Contiguous `b`-bit lane packing of `x : Fin d → ℕ` modulo `2 ^ b`. -/
def swarPack (b : ℕ) : (d : ℕ) → (Fin d → ℕ) → ℕ
  | 0, _ => 0
  | d + 1, x => (x 0 % 2 ^ b) + 2 ^ b * swarPack b d (fun r => x r.succ)

/-- Branchless SWAR simultaneous torus addition with precomputed masks `mLo`, `mHi`. -/
def swarTorusAdd (mLo mHi w v : ℕ) : ℕ :=
  ((w &&& mLo) + (v &&& mLo)) ^^^ ((w ^^^ v) &&& mHi)

private lemma swar_single_lane {b a u : ℕ} (hb : 1 ≤ b) (ha : a < 2 ^ b) (hu : u < 2 ^ b) :
    ((a &&& (2 ^ (b - 1) - 1)) + (u &&& (2 ^ (b - 1) - 1))) ^^^
        ((a ^^^ u) &&& 2 ^ (b - 1)) = (a + u) % 2 ^ b := by
  have hpow : 2 ^ b = 2 * 2 ^ (b - 1) := by
    rw [Nat.mul_comm 2, ← Nat.pow_succ, Nat.succ_eq_add_one, Nat.sub_add_cancel hb]
  have h2bm1 : 1 ≤ 2 ^ (b - 1) := Nat.pow_pos (by omega : 0 < 2)
  set H := 2 ^ (b - 1)
  set L := H - 1
  have ha_split : a % H + H * (a / H) = a := Nat.mod_add_div a H
  have hu_split : u % H + H * (u / H) = u := Nat.mod_add_div u H
  have ha_lo_lt : a % H < H := Nat.mod_lt a h2bm1
  have hu_lo_lt : u % H < H := Nat.mod_lt u h2bm1
  have ha_hi_lt : a / H < 2 := by
    rw [hpow] at ha
    exact (Nat.div_lt_iff_lt_mul h2bm1).mpr (by linarith)
  have hu_hi_lt : u / H < 2 := by
    rw [hpow] at hu
    exact (Nat.div_lt_iff_lt_mul h2bm1).mpr (by linarith)
  have hL_lt : L < H := by omega
  have ha_and_L : a &&& L = a % H := by
    have h0 : L = L + H * 0 := by ring
    conv_lhs => rw [← ha_split, h0]
    rw [and_add_two_pow_mul ha_lo_lt hL_lt]
    have hmask : a % H &&& L = a % H := by
      apply Nat.eq_of_testBit_eq
      intro k
      rw [Nat.testBit_and]
      by_cases hk : k < b - 1
      · have hLbit : L.testBit k = true := by
          have : L = 2 ^ (b - 1) - 1 := rfl
          rw [this, Nat.testBit_two_pow_sub_one]
          simp [hk]
        simp [hLbit]
      · have hzero : (a % H).testBit k = false :=
          Nat.testBit_lt_two_pow
            (lt_of_lt_of_le ha_lo_lt (Nat.pow_le_pow_right (by omega) (by omega)))
        simp [hzero]
    simp [hmask]
  have hu_and_L : u &&& L = u % H := by
    have h0 : L = L + H * 0 := by ring
    conv_lhs => rw [← hu_split, h0]
    rw [and_add_two_pow_mul hu_lo_lt hL_lt]
    have hmask : u % H &&& L = u % H := by
      apply Nat.eq_of_testBit_eq
      intro k
      rw [Nat.testBit_and]
      by_cases hk : k < b - 1
      · have hLbit : L.testBit k = true := by
          have : L = 2 ^ (b - 1) - 1 := rfl
          rw [this, Nat.testBit_two_pow_sub_one]
          simp [hk]
        simp [hLbit]
      · have hzero : (u % H).testBit k = false :=
          Nat.testBit_lt_two_pow
            (lt_of_lt_of_le hu_lo_lt (Nat.pow_le_pow_right (by omega) (by omega)))
        simp [hzero]
    simp [hmask]
  have haxor_and_H : (a ^^^ u) &&& H = H * (a / H ^^^ u / H) := by
    have hxor : a ^^^ u = (a % H ^^^ u % H) + H * (a / H ^^^ u / H) := by
      conv_lhs => rw [← ha_split, ← hu_split]
      exact xor_add_two_pow_mul ha_lo_lt hu_lo_lt
    have hH_eq : H = 0 + H * 1 := by ring
    have hxor_lt : a % H ^^^ u % H < H := Nat.xor_lt_two_pow ha_lo_lt hu_lo_lt
    rw [hxor]
    conv_lhs => rhs; rw [hH_eq]
    rw [and_add_two_pow_mul hxor_lt h2bm1]
    have hhi_one : (a / H ^^^ u / H) &&& 1 = a / H ^^^ u / H := by
      have hlt2 : a / H ^^^ u / H < 2 := Nat.xor_lt_two_pow (n := 1) (by omega) (by omega)
      have : ∀ t < 2, t &&& 1 = t := by
        intro t ht
        have ht' : t = 0 ∨ t = 1 := by omega
        rcases ht' with rfl | rfl <;> rfl
      exact this _ hlt2
    rw [Nat.and_zero, zero_add, hhi_one]
  rw [ha_and_L, hu_and_L, haxor_and_H]
  set s := (a % H + u % H) % H
  set c := (a % H + u % H) / H
  have hs_lt : s < H := Nat.mod_lt _ h2bm1
  have hc_lt : c < 2 := by
    rw [Nat.div_lt_iff_lt_mul h2bm1]
    omega
  have hsum_lo : a % H + u % H = s + H * c := by
    have hdm : H * c + s = a % H + u % H := Nat.div_add_mod (a % H + u % H) H
    linarith
  have h0H : H * (a / H ^^^ u / H) = 0 + H * (a / H ^^^ u / H) := by ring
  rw [hsum_lo, h0H, xor_add_two_pow_mul hs_lt h2bm1, Nat.xor_zero]
  have hbit_xor : ∀ p q r : ℕ, p < 2 → q < 2 → r < 2 →
      p ^^^ (q ^^^ r) = (p + q + r) % 2 := by
    intro p q r hp hq hr
    have hp' : p = 0 ∨ p = 1 := by omega
    have hq' : q = 0 ∨ q = 1 := by omega
    have hr' : r = 0 ∨ r = 1 := by omega
    rcases hp' with rfl | rfl <;> rcases hq' with rfl | rfl <;>
      rcases hr' with rfl | rfl <;> rfl
  rw [hbit_xor c (a / H) (u / H) hc_lt ha_hi_lt hu_hi_lt]
  have htotal : a + u = s + H * (c + a / H + u / H) := by linarith
  rw [htotal, hpow]
  have hdiv2 : (c + a / H + u / H) = 2 * ((c + a / H + u / H) / 2) + (c + a / H + u / H) % 2 :=
    (Nat.div_add_mod _ 2).symm
  have hsplit_mod : s + H * (c + a / H + u / H) =
      (2 * H) * ((c + a / H + u / H) / 2) + (s + H * ((c + a / H + u / H) % 2)) := by
    calc s + H * (c + a / H + u / H)
        = s + H * (2 * ((c + a / H + u / H) / 2) + (c + a / H + u / H) % 2) := by
            conv_lhs => rw [hdiv2]
      _ = (2 * H) * ((c + a / H + u / H) / 2) + (s + H * ((c + a / H + u / H) % 2)) := by ring
  have hrem_lt : s + H * ((c + a / H + u / H) % 2) < 2 * H := by
    have : (c + a / H + u / H) % 2 < 2 := Nat.mod_lt _ (by omega)
    nlinarith
  rw [hsplit_mod, Nat.mul_add_mod, Nat.mod_eq_of_lt hrem_lt]

private lemma lane_and_lo_lt {b a : ℕ} :
    a &&& (2 ^ (b - 1) - 1) < 2 ^ (b - 1) := by
  have h2bm1 : 1 ≤ 2 ^ (b - 1) := Nat.pow_pos (by omega : 0 < 2)
  exact lt_of_le_of_lt Nat.and_le_right (by omega)

/-- Exact SWAR simultaneous torus addition across `d` contiguous `b`-bit lanes (`b ≥ 1`). -/
theorem swar_torus_add (b : ℕ) (hb : 1 ≤ b) :
    ∀ d (x y : Fin d → ℕ),
      ((swarPack b d x &&& swarLoMask b d) +
          (swarPack b d y &&& swarLoMask b d)) ^^^
        ((swarPack b d x ^^^ swarPack b d y) &&& swarHiMask b d) =
        swarPack b d (fun r => (x r + y r) % 2 ^ b)
  | 0, _, _ => by simp [swarPack, swarLoMask, swarHiMask]
  | d + 1, x, y => by
      have h2b : 1 ≤ 2 ^ b := Nat.pow_pos (by omega : 0 < 2)
      have h2bm1 : 1 ≤ 2 ^ (b - 1) := Nat.pow_pos (by omega : 0 < 2)
      have hpow : 2 ^ b = 2 * 2 ^ (b - 1) := by
        rw [Nat.mul_comm 2, ← Nat.pow_succ, Nat.succ_eq_add_one, Nat.sub_add_cancel hb]
      set x' : Fin d → ℕ := fun r => x r.succ
      set y' : Fin d → ℕ := fun r => y r.succ
      have hx0 : x 0 % 2 ^ b < 2 ^ b := Nat.mod_lt _ h2b
      have hy0 : y 0 % 2 ^ b < 2 ^ b := Nat.mod_lt _ h2b
      have hL_lt : 2 ^ (b - 1) - 1 < 2 ^ b := by omega
      have hH_lt : 2 ^ (b - 1) < 2 ^ b := by omega
      have hlo_x : swarPack b (d + 1) x &&& swarLoMask b (d + 1) =
          ((x 0 % 2 ^ b) &&& (2 ^ (b - 1) - 1)) +
            2 ^ b * (swarPack b d x' &&& swarLoMask b d) := by
        dsimp [swarPack, swarLoMask]
        exact and_add_two_pow_mul hx0 hL_lt
      have hlo_y : swarPack b (d + 1) y &&& swarLoMask b (d + 1) =
          ((y 0 % 2 ^ b) &&& (2 ^ (b - 1) - 1)) +
            2 ^ b * (swarPack b d y' &&& swarLoMask b d) := by
        dsimp [swarPack, swarLoMask]
        exact and_add_two_pow_mul hy0 hL_lt
      have hxor_xy : swarPack b (d + 1) x ^^^ swarPack b (d + 1) y =
          ((x 0 % 2 ^ b) ^^^ (y 0 % 2 ^ b)) +
            2 ^ b * (swarPack b d x' ^^^ swarPack b d y') := by
        dsimp [swarPack]
        exact xor_add_two_pow_mul hx0 hy0
      have hhi_xy : (swarPack b (d + 1) x ^^^ swarPack b (d + 1) y) &&& swarHiMask b (d + 1) =
          (((x 0 % 2 ^ b) ^^^ (y 0 % 2 ^ b)) &&& 2 ^ (b - 1)) +
            2 ^ b * ((swarPack b d x' ^^^ swarPack b d y') &&& swarHiMask b d) := by
        rw [hxor_xy]
        dsimp [swarHiMask]
        exact and_add_two_pow_mul (Nat.xor_lt_two_pow hx0 hy0) hH_lt
      have hlo_sum_lt :
          ((x 0 % 2 ^ b) &&& (2 ^ (b - 1) - 1)) +
            ((y 0 % 2 ^ b) &&& (2 ^ (b - 1) - 1)) < 2 ^ b := by
        have h1 : (x 0 % 2 ^ b) &&& (2 ^ (b - 1) - 1) < 2 ^ (b - 1) := lane_and_lo_lt
        have h2 : (y 0 % 2 ^ b) &&& (2 ^ (b - 1) - 1) < 2 ^ (b - 1) := lane_and_lo_lt
        omega
      have hhi_and_lt :
          (((x 0 % 2 ^ b) ^^^ (y 0 % 2 ^ b)) &&& 2 ^ (b - 1)) < 2 ^ b :=
        lt_of_le_of_lt Nat.and_le_right hH_lt
      have hadd_split :
          (swarPack b (d + 1) x &&& swarLoMask b (d + 1)) +
            (swarPack b (d + 1) y &&& swarLoMask b (d + 1)) =
          (((x 0 % 2 ^ b) &&& (2 ^ (b - 1) - 1)) +
            ((y 0 % 2 ^ b) &&& (2 ^ (b - 1) - 1))) +
          2 ^ b * ((swarPack b d x' &&& swarLoMask b d) +
            (swarPack b d y' &&& swarLoMask b d)) := by
        rw [hlo_x, hlo_y]
        ring
      rw [hadd_split, hhi_xy, xor_add_two_pow_mul hlo_sum_lt hhi_and_lt]
      rw [swar_single_lane hb hx0 hy0, swar_torus_add b hb d x' y']
      dsimp [swarPack]
      have hmod0 : ((x 0 % 2 ^ b + y 0 % 2 ^ b) % 2 ^ b) = ((x 0 + y 0) % 2 ^ b) % 2 ^ b := by
        rw [Nat.mod_mod, ← Nat.add_mod]
      rw [hmod0]

end SwarTorusAddition

end InfoGeometry.PureMath.CantorBitwordLattice
