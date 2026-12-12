/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import InfoGeometry.Combinatorics.ExtendedBinaryGolay
import Mathlib.InformationTheory.Hamming

/-!
# Bounded-distance decoding for the repository's extended binary Golay code

The reference decoder searches the finite message space. A syndrome implementation
can replace this search when it returns the same radius-three candidates.
-/

namespace InfoGeometry.Combinatorics.GolayDecoder
open ExtendedBinaryGolay

theorem distance_eight {m n : Message} (hne : m ≠ n) :
    8 ≤ hammingDist (encode m) (encode n) := by
  rw [hammingDist_eq_hammingNorm]
  change 8 ≤ hammingWeight (-encodeLinear m + encodeLinear n)
  rw [← map_neg, ← map_add]
  exact minimumWeight_encode_finite (-m + n) (by
    rw [show encode (-m + n) = -encode m + encode n from
      by change encodeLinear _ = -encodeLinear _ + encodeLinear _; rw [map_add, map_neg]]
    exact fun he => hne (encode_injective (neg_add_eq_zero.mp he)))

theorem unique {r : Word24} {m n : Message}
    (hm : hammingDist (encode m) r + hammingDist (encode n) r < 8) : m = n := by
  by_contra h
  have ht := hammingDist_triangle (encode m) r (encode n)
  rw [hammingDist_comm r] at ht
  exact (distance_eight h).not_gt (ht.trans_lt hm)

/-- Enumeration is a reference algorithm. Each accepted ball has one center. -/
def candidates (r : Word24) : Finset Message :=
  Finset.univ.filter fun m => hammingDist (encode m) r ≤ 3

def decode (r : Word24) : Option Message :=
  if (candidates r).Nonempty then some (∑ m ∈ candidates r, m) else none

theorem correct {m : Message} {r : Word24} (h : hammingDist (encode m) r ≤ 3) :
    decode r = some m := by
  have eq : candidates r = {m} := by
    ext n
    simp only [candidates, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
    exact ⟨fun hn => unique (r := r) (by omega), by rintro rfl; exact h⟩
  simp [decode, eq]

theorem accepted_iff (r : Word24) (m : Message) :
    decode r = some m ↔ hammingDist (encode m) r ≤ 3 := by
  refine ⟨fun h => ?_, correct⟩
  by_cases he : (candidates r).Nonempty
  · obtain ⟨n, hn⟩ := he
    have hd := (Finset.mem_filter.mp hn).2
    have e := Option.some.inj ((correct hd).symm.trans h)
    exact e ▸ hd
  · simp [decode, he] at h

/-- Exactly four flips are flagged, regardless of the transmitted message. -/
theorem reject_four {r : Word24} {m : Message} (h : hammingDist (encode m) r = 4) :
    decode r = none := by
  cases e : decode r with
  | none => rfl
  | some n =>
    have hn := (accepted_iff r n).mp e
    have eq : n = m := unique (r := r) (by rw [h]; omega)
    subst n
    omega

/-- The syndrome class is the coset modulo the code. Error patterns of
weight at most three have distinct classes. -/
theorem short_error_unique {e f : Word24} (he : hammingWeight e ≤ 3)
    (hf : hammingWeight f ≤ 3) (hs : e - f ∈ codeSubmodule) : e = f := by
  by_contra h
  have lo := minimumWeight_eq_eight_finite.1 (e - f)
    ((mem_code_iff_mem_codeSubmodule _).mpr hs) (sub_ne_zero.mpr h)
  have hi := hammingDist_triangle f 0 e
  rw [hammingDist_zero_right, hammingDist_zero_left, hammingDist_eq_hammingNorm,
      add_comm (-f), ← sub_eq_add_neg] at hi
  change hammingWeight (e - f) ≤ hammingWeight f + hammingWeight e at hi
  exact (Nat.not_le_of_lt (by decide : 6 < 8)) (lo.trans (hi.trans (Nat.add_le_add hf he)))

/-- Low bit first. The natural number is interpreted modulo 4096. -/
def bits (n : ℕ) : Message := fun i => if n.testBit i.val then 1 else 0

def number (m : Message) : ℕ :=
  (BitVec.ofBoolListLE (List.ofFn fun i => decide (m i ≠ 0))).toNat

theorem number_bits {n : ℕ} (hn : n < 4096) : number (bits n) = n := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [number, BitVec.testBit_toNat, BitVec.getLsbD_ofBoolListLE]
  rw [List.getD, List.getElem?_ofFn]
  by_cases h : i < 12
  · simp [h, bits]
  · have lt : n < 2 ^ i :=
      lt_of_lt_of_le (show n < 2 ^ 12 from hn) (Nat.pow_le_pow_right (by decide) (by omega))
    simp [h, Nat.testBit_lt_two_pow lt]

/-- Two independently encoded halves of a 24-bit local address. -/
abbrev Packet := Word24 × Word24

def pack (x : ℕ) : Packet := (encode (bits (x % 4096)), encode (bits (x / 4096)))

def unpack (w : Packet) : Option ℕ := do
  let lo ← decode w.1
  let hi ← decode w.2
  return number lo + 4096 * number hi

theorem unpack_correct {x : ℕ} (hx : x < 2 ^ 24) {w : Packet}
    (lo : hammingDist (pack x).1 w.1 ≤ 3) (hi : hammingDist (pack x).2 w.2 ≤ 3) :
    unpack w = some x := by
  unfold pack at lo hi
  have h₀ : x % 4096 < 4096 := Nat.mod_lt _ (by decide)
  have h₁ : x / 4096 < 4096 := (Nat.div_lt_iff_lt_mul (by decide : 0 < 4096)).mpr hx
  simp [unpack, correct lo, correct hi, number_bits h₀, number_bits h₁, Nat.mod_add_div]

def cost (u v : Packet) : ℕ := hammingDist u.1 v.1 + hammingDist u.2 v.2

theorem cost_triangle (u v w : Packet) : cost u w ≤ cost u v + cost w v := by
  have a := hammingDist_triangle u.1 v.1 w.1
  have b := hammingDist_triangle u.2 v.2 w.2
  rw [hammingDist_comm v.1] at a
  rw [hammingDist_comm v.2] at b
  unfold cost
  omega

theorem cost_lower {x y : ℕ} (hx : x < 2 ^ 24) (hy : y < 2 ^ 24) (hne : x ≠ y) :
    8 ≤ cost (pack x) (pack y) := by
  by_cases h : bits (x % 4096) = bits (y % 4096)
  · have g : bits (x / 4096) ≠ bits (y / 4096) := by
      intro he
      have e := congrArg number h
      have f := congrArg number he
      rw [number_bits (Nat.mod_lt _ (by decide)), number_bits (Nat.mod_lt _ (by decide))] at e
      have bound {u : ℕ} (hu : u < 2 ^ 24) : u / 4096 < 4096 :=
        (Nat.div_lt_iff_lt_mul (by decide : 0 < 4096)).mpr hu
      rw [number_bits (bound hx), number_bits (bound hy)] at f
      apply hne
      omega
    exact (distance_eight g).trans (Nat.le_add_left _ _)
  · exact (distance_eight h).trans (Nat.le_add_right _ _)

end InfoGeometry.Combinatorics.GolayDecoder
