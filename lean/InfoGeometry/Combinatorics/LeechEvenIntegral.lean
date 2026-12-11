/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import Mathlib.Tactic
import InfoGeometry.Combinatorics.LeechLattice

set_option autoImplicit false

/-!
# Evenness and integrality of the Golay Construction-A lattice and the Leech numerator

Discharges the integrality/evenness obligations left open in
`InfoGeometry.Combinatorics.GolayConstructionA` and `InfoGeometry.Combinatorics.LeechLattice`,
from the Golay facts already proved there (`four_dvd_hammingWeight`, `self_orthogonal`).

* Construction A (`x mod 2 ∈ C`): `Σ xᵢ² ≡ wt(x mod 2) (mod 4)` and
  `Σ xᵢ yᵢ ≡ dot (x mod 2) (y mod 2) (mod 2)`; hence for the Golay lattice
  `4 ∣ Σ xᵢ²` and `2 ∣ Σ xᵢ yᵢ` (the `1/√2`-scaled lattice is even integral).
* Leech numerator (`2c + 4z`, `Σz` even; `1 + 2c + 4z`, `Σz` odd): `16 ∣ Σ aᵢ²` and
  `8 ∣ Σ aᵢ bᵢ`; hence the `1/√8`-scaled carrier is even integral.
* Using the concrete Golay minimum-weight theorem, every nonzero scaled numerator vector has
  squared norm at least four. Together with the explicit norm-four witness, this proves the
  minimum norm of this constructed carrier.

The separate `LeechConstructionBIdentification` owner identifies this carrier
with the standard Construction-B model and transports the full 196,560-vector
norm-four shell count to it. The separate `LeechConstructionBIndex` owner
proves numerator index, scaled Gram determinant one, and Euclidean self-duality.

## BUCKET 1: Kernel-verified finite arithmetic
The norm and inner-product congruences, divisibility statements, and scaled
metric conclusions below are proved for the explicitly defined carriers.

## BUCKET 2: Conditional code-to-lattice consequences
The concrete encoded extended Golay code has an unconditional minimum-weight
zero-codeword even branch and the parity-constrained odd branch to prove minimum norm four for
the constructed carrier.

## Remaining lattice obligations
This module's norm arguments do not count the norm-four shell. The standard-model
identification is in `LeechConstructionBIdentification`; index and self-duality
are proved in `LeechConstructionBIndex`; the 196,560-vector shell count is
transported in `Canonical/Candidates/LeechFirstShellCount`.
-/

namespace InfoGeometry.Combinatorics.LeechEvenIntegral

open InfoGeometry.Combinatorics.ExtendedBinaryGolay
open InfoGeometry.Combinatorics.GolayConstructionA
open InfoGeometry.Combinatorics.LeechLattice

/-- The exact nonnegative correction from one odd numerator coordinate above
its baseline square `1`. -/
def oddNumeratorCoordinateCorrection (b : F₂) (z : ℤ) : ℤ :=
  bitLift b + z + 2 * (bitLift b * z + z * z)

private theorem f2_eq_zero_or_one (b : F₂) : b = 0 ∨ b = 1 := by
  have hb : b.val < 2 := b.val_lt
  have hval : b.val = 0 ∨ b.val = 1 := by omega
  rcases hval with h | h
  · exact Or.inl ((ZMod.val_injective 2) (by simpa using h))
  · have h' : b.val = (1 : F₂).val := by
      change b.val = 1
      exact h
    exact Or.inr ((ZMod.val_injective 2) h')

/-! ### Elementary parity facts -/

/-- `x² ≡ (x mod 2) (mod 4)` as an exact divisibility. -/
theorem four_dvd_sq_sub_bit (x : ℤ) :
    4 ∣ x * x - (if (x : ZMod 2) = 0 then 0 else 1) := by
  rcases Int.even_or_odd' x with ⟨k, rfl | rfl⟩
  · have : ((2 * k : ℤ) : ZMod 2) = 0 := by push_cast; simp [show (2 : ZMod 2) = 0 from rfl]
    rw [if_pos this]; exact ⟨k * k, by ring⟩
  · have : ((2 * k + 1 : ℤ) : ZMod 2) ≠ 0 := by
      push_cast; simp [show (2 : ZMod 2) = 0 from rfl]
    rw [if_neg this]; exact ⟨k * k + k, by ring⟩

/-- Hamming weight as a sum of indicator values. -/
theorem hammingWeight_eq_sum {n : ℕ} (w : Fin n → F₂) :
    (hammingWeight w : ℤ) = ∑ i, (if w i = 0 then 0 else 1 : ℤ) := by
  simp only [hammingWeight, Finset.card_filter, Nat.cast_sum]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  by_cases h : w i = 0 <;> simp [h]

/-- Construction A norm law: `Σ xᵢ² ≡ wt(x mod 2) (mod 4)`. -/
theorem four_dvd_normSq_sub_weight {n : ℕ} (x : Fin n → ℤ) :
    4 ∣ (∑ i, x i * x i) - (hammingWeight (fun i => (x i : F₂)) : ℤ) := by
  rw [hammingWeight_eq_sum, ← Finset.sum_sub_distrib]
  exact Finset.dvd_sum (fun i _ => four_dvd_sq_sub_bit (x i))

/-- Construction A inner-product law: `Σ xᵢ yᵢ ≡ dot (x mod 2) (y mod 2) (mod 2)`. -/
theorem cast_inner {n : ℕ} (x y : Fin n → ℤ) :
    ((∑ i, x i * y i : ℤ) : F₂) = dot (fun i => (x i : F₂)) (fun i => (y i : F₂)) := by
  simp [dot]

/-! ### The Golay Construction-A lattice is even integral after `1/√2` scaling -/

/-- A Construction-A Golay vector has squared-norm numerator divisible by four. -/
theorem golayA_four_dvd_normSq {x : IntegerWord24} (hx : x ∈ lattice) :
    4 ∣ GolayConstructionA.normSqNumerator x := by
  have hw := four_dvd_hammingWeight _
    ((mem_lattice_iff_reduction_mem_code x).mp hx)
  have h := four_dvd_normSq_sub_weight x
  have hw' : (4 : ℤ) ∣ (hammingWeight (fun i => (x i : F₂)) : ℤ) := by
    exact_mod_cast hw
  have := dvd_add h hw'
  simpa [GolayConstructionA.normSqNumerator] using this

/-- Two Construction-A Golay vectors have an even integral inner-product numerator. -/
theorem golayA_two_dvd_inner {x y : IntegerWord24} (hx : x ∈ lattice) (hy : y ∈ lattice) :
    2 ∣ ∑ i, x i * y i := by
  apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ 2).mp
  rw [cast_inner]
  exact self_orthogonal _ ((mem_lattice_iff_reduction_mem_code x).mp hx) _
    ((mem_lattice_iff_reduction_mem_code y).mp hy)

/-! ### The Leech numerator lattice is even integral after `1/√8` scaling -/

/-- The chosen `{0,1}` integer lift preserves the idempotent bit square. -/
theorem bitLift_sq (b : F₂) : bitLift b * bitLift b = bitLift b := by
  fin_cases b <;> simp [bitLift]

/-- Reducing the canonical integer lift modulo two recovers the original bit. -/
theorem bitLift_cast (b : F₂) : ((bitLift b : ℤ) : F₂) = b := by
  fin_cases b
  · change ((bitLift (0 : F₂) : ℤ) : F₂) = 0
    simp [bitLift]
  · change ((bitLift (1 : F₂) : ℤ) : F₂) = 1
    simp [bitLift]

/-- The coordinate sum of a lifted Golay word equals its Hamming weight. -/
theorem sum_wordLift (c : Word24) : ∑ i, wordLift c i = (hammingWeight c : ℤ) := by
  rw [hammingWeight_eq_sum]
  rfl

/-- Integer lifts of two Golay words have even inner-product numerator. -/
theorem two_dvd_lift_inner {c c' : Word24} (hc : c ∈ codeSubmodule) (hc' : c' ∈ codeSubmodule) :
    2 ∣ ∑ i, wordLift c i * wordLift c' i := by
  apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ 2).mp
  rw [cast_inner]
  have e1 : (fun i => ((wordLift c i : ℤ) : F₂)) = c := funext fun i => bitLift_cast (c i)
  have e2 : (fun i => ((wordLift c' i : ℤ) : F₂)) = c' := funext fun i => bitLift_cast (c' i)
  rw [e1, e2]
  exact self_orthogonal _ ((mem_code_iff_mem_codeSubmodule c).mpr hc) _
    ((mem_code_iff_mem_codeSubmodule c').mpr hc')

/-- Per-vector norm expansion of the even branch. -/
theorem normSq_even (c : Word24) (z : IntegerWord24) :
    LeechLattice.normSqNumerator (evenNumerator c z) =
      4 * hammingWeight c + 16 * ∑ i, (wordLift c i * z i + z i * z i) := by
  rw [← sum_wordLift, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  have h := bitLift_sq (c i)
  simp only [evenNumerator, wordLift] at *
  linear_combination 4 * h

/-- Per-vector norm expansion of the odd branch. -/
theorem normSq_odd (c : Word24) (z : IntegerWord24) :
    LeechLattice.normSqNumerator (oddNumerator c z) =
      24 + 8 * hammingWeight c + 8 * coordinateSum z +
        16 * ∑ i, (wordLift c i * z i + z i * z i) := by
  rw [← sum_wordLift, coordinateSum, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum,
    show (24 : ℤ) = ∑ _i : Fin 24, (1 : ℤ) by simp, ← Finset.sum_add_distrib,
    ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  have h := bitLift_sq (c i)
  simp only [oddNumerator, wordLift] at *
  linear_combination 4 * h

/-- Each coordinate correction in the even numerator norm expansion is
nonnegative: for a binary coordinate `b`, the integer polynomial is either
`z^2` or `z(z+1)`. -/
theorem bitLift_quadratic_nonneg (b : F₂) (z : ℤ) :
    0 ≤ bitLift b * z + z * z := by
  by_cases hb : b = 0
  · simp [bitLift, hb]
    exact mul_self_nonneg z
  · simp [bitLift, hb]
    by_cases hz : z < 0
    · have hz' : z + 1 ≤ 0 := by omega
      have hprod : 0 ≤ z * (z + 1) := mul_nonneg_of_nonpos_of_nonpos
        (le_of_lt hz) hz'
      nlinarith [hprod]
    · have hz' : 0 ≤ z := le_of_not_gt hz
      have hprod : 0 ≤ z * (z + 1) := mul_nonneg hz' (by omega)
      nlinarith [hprod]

/-- Exact zero set of an even-branch coordinate correction. -/
theorem bitLift_quadratic_eq_zero_iff (b : F₂) (z : ℤ) :
    bitLift b * z + z * z = 0 ↔
      (b = 0 ∧ z = 0) ∨ (b = 1 ∧ (z = 0 ∨ z = -1)) := by
  rcases f2_eq_zero_or_one b with hb | hb
  · subst b
    constructor
    · intro h
      have hz : z * z = 0 := by simpa [LeechLattice.bitLift] using h
      exact Or.inl ⟨rfl, mul_self_eq_zero.mp hz⟩
    · rintro (⟨_, hz⟩ | ⟨hb, _⟩)
      · subst z
        simp [LeechLattice.bitLift]
      · norm_num at hb
  · subst b
    constructor
    · intro h
      have hz : z * (z + 1) = 0 := by
        have h' : z + z * z = 0 := by
          simp [LeechLattice.bitLift] at h
          nlinarith [h]
        nlinarith [h']
      rcases mul_eq_zero.mp hz with hz | hz
      · exact Or.inr ⟨rfl, Or.inl hz⟩
      · exact Or.inr ⟨rfl, Or.inr (by omega)⟩
    · rintro (⟨hb, _⟩ | ⟨_, hz | hz⟩)
      · norm_num at hb
      · subst z
        simp [LeechLattice.bitLift]
      · subst z
        simp [LeechLattice.bitLift]

/-- Exact zero and unit correction values in the odd branch. -/
theorem oddNumerator_coordinate_correction_eq_zero_iff (b : F₂) (z : ℤ) :
    oddNumeratorCoordinateCorrection b z = 0 ↔
      (b = 0 ∧ z = 0) ∨ (b = 1 ∧ z = -1) := by
  rcases f2_eq_zero_or_one b with hb | hb
  · subst b
    constructor
    · intro h
      have hz : z * (2 * z + 1) = 0 := by
        unfold oddNumeratorCoordinateCorrection at h
        simp [LeechLattice.bitLift] at h
        nlinarith [h]
      rcases mul_eq_zero.mp hz with hz | hz
      · exact Or.inl ⟨rfl, hz⟩
      · have hdvd : (2 : ℤ) ∣ 1 := ⟨-z, by nlinarith⟩
        norm_num at hdvd
    · rintro (⟨_, hz⟩ | ⟨hb, _⟩)
      · subst z
        simp [oddNumeratorCoordinateCorrection, LeechLattice.bitLift]
      · norm_num at hb
  · subst b
    constructor
    · intro h
      have hz : (z + 1) * (2 * z + 1) = 0 := by
        unfold oddNumeratorCoordinateCorrection at h
        simp [LeechLattice.bitLift] at h
        nlinarith [h]
      rcases mul_eq_zero.mp hz with hz | hz
      · exact Or.inr ⟨rfl, by omega⟩
      · have hdvd : (2 : ℤ) ∣ 1 := ⟨-z, by nlinarith⟩
        norm_num at hdvd
    · rintro (⟨hb, _⟩ | ⟨_, hz⟩)
      · norm_num at hb
      · subst z
        simp [oddNumeratorCoordinateCorrection, LeechLattice.bitLift]

/-- The odd-branch coordinate correction is one exactly at its two minimal
integer carry configurations. -/
theorem oddNumerator_coordinate_correction_eq_one_iff (b : F₂) (z : ℤ) :
    oddNumeratorCoordinateCorrection b z = 1 ↔
      (b = 0 ∧ z = -1) ∨ (b = 1 ∧ z = 0) := by
  rcases f2_eq_zero_or_one b with hb | hb
  · subst b
    constructor
    · intro h
      have hz : (z + 1) * (2 * z - 1) = 0 := by
        unfold oddNumeratorCoordinateCorrection at h
        simp [LeechLattice.bitLift] at h
        nlinarith [h]
      rcases mul_eq_zero.mp hz with hz | hz
      · exact Or.inl ⟨rfl, by omega⟩
      · have hdvd : (2 : ℤ) ∣ 1 := ⟨z, by nlinarith⟩
        norm_num at hdvd
    · rintro (⟨_, hz⟩ | ⟨hb, _⟩)
      · subst z
        simp [oddNumeratorCoordinateCorrection, LeechLattice.bitLift]
      · norm_num at hb
  · subst b
    constructor
    · intro h
      have hz : z * (2 * z + 3) = 0 := by
        unfold oddNumeratorCoordinateCorrection at h
        simp [LeechLattice.bitLift] at h
        nlinarith [h]
      rcases mul_eq_zero.mp hz with hz | hz
      · exact Or.inr ⟨rfl, hz⟩
      · have hdvd : (2 : ℤ) ∣ 3 := ⟨-z, by nlinarith⟩
        norm_num at hdvd
    · rintro (⟨hb, _⟩ | ⟨_, hz⟩)
      · norm_num at hb
      · subst z
        simp [oddNumeratorCoordinateCorrection, LeechLattice.bitLift]

/-- A nonzero Golay word contributes at least `32` to the even numerator
squared norm. This uses the unconditional minimum-weight theorem for the
concrete encoded Golay code, together with nonnegativity of every integer
coordinate correction. -/
theorem evenNumerator_normSq_ge_32_of_codeword_ne_zero
    {c : Word24} (hc : c ∈ codeSubmodule) (hc0 : c ≠ 0)
    (z : IntegerWord24) :
    32 ≤ LeechLattice.normSqNumerator (evenNumerator c z) := by
  have hweight := minimumWeight_eq_eight_finite.1 c
    ((mem_code_iff_mem_codeSubmodule c).2 hc) hc0
  have hterms : 0 ≤ ∑ i, (wordLift c i * z i + z i * z i) := by
    apply Finset.sum_nonneg
    intro i hi
    exact bitLift_quadratic_nonneg (c i) (z i)
  rw [normSq_even]
  have hweightZ : (8 : ℤ) ≤ (hammingWeight c : ℤ) := by exact_mod_cast hweight
  nlinarith

/-- A zero total even-branch correction is equivalent to zero correction at
each coordinate, since all coordinate corrections are nonnegative. -/
theorem evenNumerator_correction_sum_eq_zero_iff
    (c : Word24) (z : IntegerWord24) :
    (∑ i, (wordLift c i * z i + z i * z i)) = 0 ↔
      ∀ i, wordLift c i * z i + z i * z i = 0 := by
  constructor
  · intro h i
    have hterms := (Finset.sum_eq_zero_iff_of_nonneg
      (fun i _ => bitLift_quadratic_nonneg (c i) (z i))).mp h
    exact hterms i (Finset.mem_univ i)
  · intro h
    exact Finset.sum_eq_zero fun i _ => h i

/-- Equality in the nonzero-codeword even-branch lower bound occurs exactly
when the Golay word has weight eight and every coordinate correction vanishes.
This is the first classification step toward counting the full norm-four shell. -/
theorem evenNumerator_normSq_eq_32_iff
    {c : Word24} (hc : c ∈ codeSubmodule) (hc0 : c ≠ 0)
    (z : IntegerWord24) :
    LeechLattice.normSqNumerator (evenNumerator c z) = 32 ↔
      hammingWeight c = 8 ∧
        ∀ i, wordLift c i * z i + z i * z i = 0 := by
  have hweight := minimumWeight_eq_eight_finite.1 c
    ((mem_code_iff_mem_codeSubmodule c).2 hc) hc0
  have hweightZ : (8 : ℤ) ≤ (hammingWeight c : ℤ) := by exact_mod_cast hweight
  have hcorrection : 0 ≤ ∑ i, (wordLift c i * z i + z i * z i) := by
    apply Finset.sum_nonneg
    intro i hi
    exact bitLift_quadratic_nonneg (c i) (z i)
  rw [normSq_even]
  constructor
  · intro hnorm
    have hweightEq : hammingWeight c = 8 := by omega
    constructor
    · exact hweightEq
    · apply (evenNumerator_correction_sum_eq_zero_iff c z).1
      omega
  · rintro ⟨hweightEq, hcorrectionEq⟩
    have hcorrection :
        (∑ i, (wordLift c i * z i + z i * z i)) = 0 :=
      (evenNumerator_correction_sum_eq_zero_iff c z).2 hcorrectionEq
    rw [hweightEq, hcorrection]
    norm_num

/-- **Evenness:** every Leech numerator vector has `16 ∣ Σ aᵢ²`, i.e. scaled norm `Σ aᵢ²/8` even. -/
theorem leech_sixteen_dvd_normSq {a : IntegerWord24} (ha : a ∈ numerator) :
    16 ∣ LeechLattice.normSqNumerator a := by
  rcases ha with ⟨c, hc, z, hz, rfl⟩ | ⟨c, hc, z, hz, rfl⟩
  · rw [normSq_even]
    have hweight := four_dvd_hammingWeight c ((mem_code_iff_mem_codeSubmodule c).mpr hc)
    have hweightInt : (4 : ℤ) ∣ (hammingWeight c : ℤ) := by exact_mod_cast hweight
    obtain ⟨k, hk⟩ := hweightInt
    rw [hk]
    exact ⟨k + ∑ i, (wordLift c i * z i + z i * z i), by ring⟩
  · rw [normSq_odd]
    have hweight := four_dvd_hammingWeight c ((mem_code_iff_mem_codeSubmodule c).mpr hc)
    have hweightInt : (4 : ℤ) ∣ (hammingWeight c : ℤ) := by exact_mod_cast hweight
    obtain ⟨k, hk⟩ := hweightInt
    obtain ⟨m, hm⟩ := hz
    rw [hk, hm]
    exact ⟨2 + 2 * k + m + ∑ i, (wordLift c i * z i + z i * z i), by ring⟩

/-! ### Minimum norm of the constructed scaled numerator -/

/-- Every integer square is congruent to its integer modulo two. -/
theorem two_dvd_sq_sub_self (x : ℤ) : 2 ∣ x * x - x := by
  rcases Int.even_or_odd' x with ⟨k, rfl | rfl⟩
  · exact ⟨2 * k * k - k, by ring⟩
  · exact ⟨2 * k * k + k, by ring⟩

/-- An even coordinate sum forces the sum of coordinate squares to be even. -/
theorem two_dvd_sum_sq_of_even_sum (z : IntegerWord24)
    (hz : Even (coordinateSum z)) :
    2 ∣ ∑ i, z i * z i := by
  have hdiff : 2 ∣ ∑ i, (z i * z i - z i) :=
    Finset.dvd_sum fun i _ => two_dvd_sq_sub_self (z i)
  obtain ⟨k, hk⟩ := hz
  have hsum : 2 ∣ coordinateSum z := ⟨k, by nlinarith [hk]⟩
  have hrewrite : (∑ i, z i * z i) =
      (∑ i, (z i * z i - z i)) + coordinateSum z := by
    simp [coordinateSum, Finset.sum_add_distrib]
  rw [hrewrite]
  exact dvd_add hdiff hsum

/-- A nonzero integer word with even coordinate sum has sum of squares at least two. -/
theorem two_le_sum_sq_of_even_sum_nonzero (z : IntegerWord24)
    (hz : Even (coordinateSum z)) (hne : z ≠ 0) :
    2 ≤ ∑ i, z i * z i := by
  have hnonneg : 0 ≤ ∑ i, z i * z i :=
    Finset.sum_nonneg fun i _ => mul_self_nonneg (z i)
  have hzero_ne : (∑ i, z i * z i) ≠ 0 := by
    intro hzero
    have hterms := (Finset.sum_eq_zero_iff_of_nonneg
      (fun i _ => mul_self_nonneg (z i))).mp hzero
    apply hne
    funext i
    have hi := hterms i (Finset.mem_univ i)
    exact mul_self_eq_zero.mp hi
  obtain ⟨k, hk⟩ := two_dvd_sum_sq_of_even_sum z hz
  omega

/-- The zero-codeword even branch still has norm numerator at least 32 when the
integral word is nonzero: its coordinate-sum parity forces at least two unit
contributions to the sum of squares. -/
theorem even_zeroCodeword_normSq_ge_32 (z : IntegerWord24)
    (hz : Even (coordinateSum z))
    (hne : evenNumerator (0 : Word24) z ≠ 0) :
    32 ≤ LeechLattice.normSqNumerator (evenNumerator (0 : Word24) z) := by
  have hz0 : z ≠ 0 := by
    intro hz0
    apply hne
    subst z
    funext i
    simp [evenNumerator, wordLift_zero]
  have hnorm : LeechLattice.normSqNumerator (evenNumerator (0 : Word24) z) =
      16 * ∑ i, z i * z i := by
    rw [normSq_even]
    simp [wordLift_zero, hammingWeight]
  rw [hnorm]
  have hsum := two_le_sum_sq_of_even_sum_nonzero z hz hz0
  nlinarith

/-- In the zero-codeword even branch, the first-shell equation is exactly the
elementary integer equation `∑ zᵢ² = 2`. This isolates the remaining
classification task from the Golay-code part of the shell argument. -/
theorem even_zeroCodeword_normSq_eq_32_iff (z : IntegerWord24) :
    LeechLattice.normSqNumerator (evenNumerator (0 : Word24) z) = 32 ↔
      ∑ i, z i * z i = 2 := by
  rw [normSq_even]
  simp only [wordLift_zero, zero_mul, zero_add]
  simp [hammingWeight]
  constructor <;> intro h <;> nlinarith

/-- An integer whose square is at most two is either zero or a signed unit. -/
theorem int_eq_zero_or_unit_of_sq_le_two (z : ℤ) (hz : z * z ≤ 2) :
    z = 0 ∨ z = 1 ∨ z = -1 := by
  have hlo : -1 ≤ z := by
    by_contra h
    have hle : z ≤ -2 := by omega
    have hprod : 0 ≤ (-z - 2) * (-z + 2) :=
      mul_nonneg (by omega) (by omega)
    nlinarith [hz]
  have hhi : z ≤ 1 := by
    by_contra h
    have hge : 2 ≤ z := by omega
    have hprod : 0 ≤ (z - 2) * (z + 2) :=
      mul_nonneg (by omega) (by omega)
    nlinarith [hz]
  interval_cases z <;> norm_num at * <;> omega

/-- If a finite integer word has sum of squares two, it has exactly two
nonzero coordinates, each a signed unit; all other coordinates vanish. -/
theorem sum_sq_eq_two_has_two_unit_coordinates (z : IntegerWord24)
    (hsq : ∑ i, z i * z i = 2) :
    ∃ i j : Fin 24, i ≠ j ∧ (z i = 1 ∨ z i = -1) ∧
      (z j = 1 ∨ z j = -1) ∧ ∀ k, k ≠ i → k ≠ j → z k = 0 := by
  classical
  have hcoord (i : Fin 24) : z i * z i ≤ 2 := by
    calc
      z i * z i ≤ ∑ k : Fin 24, z k * z k :=
        Finset.single_le_sum (s := Finset.univ)
          (f := fun k => z k * z k) (fun k _ => mul_self_nonneg (z k))
          (Finset.mem_univ i)
      _ = 2 := hsq
  let support : Finset (Fin 24) := Finset.univ.filter fun i => z i ≠ 0
  have hsum_indicator :
      (∑ i : Fin 24, z i * z i) = ∑ i : Fin 24, if z i ≠ 0 then 1 else 0 := by
    apply Finset.sum_congr rfl
    intro i hi
    rcases int_eq_zero_or_unit_of_sq_le_two (z i) (hcoord i) with hzero | hone | hminus
    · simp [hzero]
    · simp [hone]
    · simp [hminus]
  have hindicator_int :
      (∑ i : Fin 24, (if z i ≠ 0 then (1 : ℤ) else 0)) = 2 := by
    rw [← hsum_indicator, hsq]
  have hcard : support.card = 2 := by
    calc
      support.card = ∑ i : Fin 24, if z i ≠ 0 then 1 else 0 := by
        change (Finset.univ.filter (fun i : Fin 24 => z i ≠ 0)).card = _
        exact (Finset.sum_boole (fun i : Fin 24 => z i ≠ 0) Finset.univ).symm
      _ = 2 := by exact_mod_cast hindicator_int
  obtain ⟨i, j, hij, hsupport⟩ := Finset.card_eq_two.mp hcard
  have hiMem : i ∈ support := by rw [hsupport]; simp
  have hjMem : j ∈ support := by rw [hsupport]; simp
  have hiNe : z i ≠ 0 := (Finset.mem_filter.mp hiMem).2
  have hjNe : z j ≠ 0 := (Finset.mem_filter.mp hjMem).2
  have hiUnit := int_eq_zero_or_unit_of_sq_le_two (z i) (hcoord i)
  have hjUnit := int_eq_zero_or_unit_of_sq_le_two (z j) (hcoord j)
  have hiSign : z i = 1 ∨ z i = -1 := by
    rcases hiUnit with h | h | h
    · exact (hiNe h).elim
    · exact Or.inl h
    · exact Or.inr h
  have hjSign : z j = 1 ∨ z j = -1 := by
    rcases hjUnit with h | h | h
    · exact (hjNe h).elim
    · exact Or.inl h
    · exact Or.inr h
  refine ⟨i, j, hij, hiSign, hjSign, ?_⟩
  intro k hki hkj
  have hkNot : k ∉ support := by
    rw [hsupport]
    simp [hki, hkj]
  have hkZero : ¬ z k ≠ 0 := by
    intro hk
    apply hkNot
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ k, hk⟩
  exact not_ne_iff.mp hkZero

/-- Coordinatewise odd-branch norm identity: every square is `1` plus eight
times an integer correction. -/
theorem oddBranch_coordinate_correction (c : Word24) (z : IntegerWord24)
    (i : Fin 24) :
    oddNumerator c z i * oddNumerator c z i =
      1 + 8 * oddNumeratorCoordinateCorrection (c i) (z i) := by
  simp only [oddNumerator, wordLift]
  dsimp [oddNumeratorCoordinateCorrection]
  nlinarith [bitLift_sq (c i)]

/-- The odd-branch coordinate correction is nonnegative for every integer
carry and either binary coordinate. -/
theorem oddNumerator_coordinate_correction_nonneg (b : F₂) (z : ℤ) :
    0 ≤ oddNumeratorCoordinateCorrection b z := by
  rcases f2_eq_zero_or_one b with hb | hb
  · subst b
    rw [oddNumeratorCoordinateCorrection, bitLift_zero]
    by_cases hz : z < 0
    · have hz' : z ≤ -1 := by omega
      have hfactor : 0 ≤ z * (2 * z + 1) :=
        mul_nonneg_of_nonpos_of_nonpos (by omega) (by omega)
      nlinarith [hfactor]
    · have hz' : 0 ≤ z := by omega
      have hfactor : 0 ≤ z * (2 * z + 1) :=
        mul_nonneg (by omega) (by omega)
      nlinarith [hfactor]
  · subst b
    rw [oddNumeratorCoordinateCorrection, bitLift_one]
    by_cases hz : z < 0
    · have hz' : z ≤ -1 := by omega
      have hfactor : 0 ≤ (z + 1) * (2 * z + 1) :=
        mul_nonneg_of_nonpos_of_nonpos (by omega) (by omega)
      nlinarith [hfactor]
    · have hz' : 0 ≤ z := by omega
      have hfactor : 0 ≤ (z + 1) * (2 * z + 1) :=
        mul_nonneg (by omega) (by omega)
      nlinarith [hfactor]

/-- Every odd-branch numerator vector has squared-norm numerator at least 32.
The coordinate corrections give a baseline of 24, and evenness forces the
next possible value to be at least 32. -/
theorem oddNumerator_normSq_ge_32 (c : Word24) (hc : c ∈ codeSubmodule)
    (z : IntegerWord24) (hz : Odd (coordinateSum z)) :
    32 ≤ LeechLattice.normSqNumerator (oddNumerator c z) := by
  have hmem : oddNumerator c z ∈ numerator :=
    Or.inr ⟨c, hc, z, hz, rfl⟩
  have hnorm : LeechLattice.normSqNumerator (oddNumerator c z) =
      24 + 8 * ∑ i, oddNumeratorCoordinateCorrection (c i) (z i) := by
    unfold LeechLattice.normSqNumerator
    calc
      (∑ i, oddNumerator c z i * oddNumerator c z i) =
          ∑ i, (1 + 8 * oddNumeratorCoordinateCorrection (c i) (z i)) := by
            apply Finset.sum_congr rfl
            intro i hi
            exact oddBranch_coordinate_correction c z i
      _ = 24 + 8 * ∑ i, oddNumeratorCoordinateCorrection (c i) (z i) := by
            rw [Finset.sum_add_distrib]
            simp [← Finset.mul_sum]
  have hcorrection : 0 ≤ ∑ i, oddNumeratorCoordinateCorrection (c i) (z i) :=
    Finset.sum_nonneg fun i _ => oddNumerator_coordinate_correction_nonneg (c i) (z i)
  have hbaseline : 24 ≤ LeechLattice.normSqNumerator (oddNumerator c z) := by
    rw [hnorm]
    nlinarith
  obtain ⟨k, hk⟩ := leech_sixteen_dvd_normSq hmem
  omega

/-- Equality in the odd-branch norm-four bound is equivalent to total
coordinate correction one, by the coordinatewise norm expansion. -/
theorem oddNumerator_normSq_eq_32_iff (c : Word24) (z : IntegerWord24) :
    LeechLattice.normSqNumerator (oddNumerator c z) = 32 ↔
      ∑ i, oddNumeratorCoordinateCorrection (c i) (z i) = 1 := by
  have hnorm : LeechLattice.normSqNumerator (oddNumerator c z) =
      24 + 8 * ∑ i, oddNumeratorCoordinateCorrection (c i) (z i) := by
    unfold LeechLattice.normSqNumerator
    calc
      (∑ i, oddNumerator c z i * oddNumerator c z i) =
          ∑ i, (1 + 8 * oddNumeratorCoordinateCorrection (c i) (z i)) := by
            apply Finset.sum_congr rfl
            intro i hi
            exact oddBranch_coordinate_correction c z i
      _ = 24 + 8 * ∑ i, oddNumeratorCoordinateCorrection (c i) (z i) := by
            rw [Finset.sum_add_distrib]
            simp [← Finset.mul_sum]
  rw [hnorm]
  constructor
  · intro heq
    nlinarith
  · intro hsum
    rw [hsum]
    norm_num

/-- A finite sum of nonnegative odd-branch coordinate corrections is one
exactly when one coordinate contributes one and all remaining coordinates
contribute zero. -/
theorem oddNumerator_correction_sum_eq_one_iff (c : Word24) (z : IntegerWord24) :
    (∑ i, oddNumeratorCoordinateCorrection (c i) (z i)) = 1 ↔
      ∃ i, oddNumeratorCoordinateCorrection (c i) (z i) = 1 ∧
        ∀ j, j ≠ i → oddNumeratorCoordinateCorrection (c j) (z j) = 0 := by
  let f : Fin 24 → ℤ := fun i => oddNumeratorCoordinateCorrection (c i) (z i)
  have hf : ∀ i ∈ Finset.univ, 0 ≤ f i := by
    intro i hi
    exact oddNumerator_coordinate_correction_nonneg (c i) (z i)
  change (∑ i, f i) = 1 ↔
    ∃ i, f i = 1 ∧ ∀ j, j ≠ i → f j = 0
  constructor
  · intro hsum
    have hpos : 0 < ∑ i, f i := by omega
    have hex : ∃ i ∈ Finset.univ, 0 < f i :=
      (Finset.sum_pos_iff_of_nonneg hf).mp hpos
    rcases hex with ⟨i, hi, hfi⟩
    have hsplit : f i + ∑ j ∈ Finset.univ.erase i, f j = ∑ j, f j := by
      simpa using (Finset.add_sum_erase Finset.univ f hi)
    have hrest_nonneg : 0 ≤ ∑ j ∈ Finset.univ.erase i, f j :=
      Finset.sum_nonneg fun j hj => hf j (Finset.mem_of_mem_erase hj)
    have hfi_le : f i ≤ 1 := by
      have hsplit' : f i + ∑ j ∈ Finset.univ.erase i, f j = 1 := by
        rw [hsum] at hsplit
        exact hsplit
      omega
    have hfi_eq : f i = 1 := by omega
    have hrest_zero : (∑ j ∈ Finset.univ.erase i, f j) = 0 := by
      rw [hsum, hfi_eq] at hsplit
      omega
    have hrest_terms := (Finset.sum_eq_zero_iff_of_nonneg
      (fun j hj => hf j (Finset.mem_of_mem_erase hj))).mp hrest_zero
    refine ⟨i, hfi_eq, ?_⟩
    intro j hji
    by_cases hji' : j = i
    · exact (hji hji').elim
    · exact hrest_terms j (by simp [hji'])
  · rintro ⟨i, hfi, hrest⟩
    have hsplit : f i + ∑ j ∈ Finset.univ.erase i, f j = ∑ j, f j := by
      simpa using (Finset.add_sum_erase Finset.univ f (Finset.mem_univ i))
    have hrest_zero : (∑ j ∈ Finset.univ.erase i, f j) = 0 := by
      apply Finset.sum_eq_zero
      intro j hj
      apply hrest j
      intro hji
      subst j
      simp at hj
    rw [hfi, hrest_zero] at hsplit
    omega

/-- A norm-four odd-branch vector has one exceptional coordinate with unit
correction; every other coordinate has zero correction. -/
theorem oddNumerator_normSq_eq_32_iff_single_exception
    (c : Word24) (z : IntegerWord24) :
    LeechLattice.normSqNumerator (oddNumerator c z) = 32 ↔
      ∃ i, oddNumeratorCoordinateCorrection (c i) (z i) = 1 ∧
        ∀ j, j ≠ i → oddNumeratorCoordinateCorrection (c j) (z j) = 0 := by
  rw [oddNumerator_normSq_eq_32_iff, oddNumerator_correction_sum_eq_one_iff]

/-- Every nonzero vector in either numerator branch has squared-norm numerator
at least 32. -/
theorem numerator_normSq_ge_32_of_ne_zero {a : IntegerWord24}
    (ha : a ∈ numerator) (hne : a ≠ 0) :
    32 ≤ LeechLattice.normSqNumerator a := by
  rcases ha with ⟨c, hc, z, hz, rfl⟩ | ⟨c, hc, z, hz, rfl⟩
  · by_cases hc0 : c = 0
    · subst c
      exact even_zeroCodeword_normSq_ge_32 z hz hne
    · exact evenNumerator_normSq_ge_32_of_codeword_ne_zero hc hc0 z
  · exact oddNumerator_normSq_ge_32 c hc z hz

/-- Every nonzero vector in the conventional `1 / sqrt 8` realization of the
constructed numerator has squared norm at least four. -/
theorem scaled_normSq_ge_four_of_ne_zero {a : IntegerWord24}
    (ha : a ∈ numerator) (hne : a ≠ 0) :
    4 ≤ ∑ i, scaledRealization a i * scaledRealization a i := by
  rw [LeechLattice.scaledRealization_normSq]
  have hnorm := numerator_normSq_ge_32_of_ne_zero ha hne
  have hnorm' : (32 : ℝ) ≤ (LeechLattice.normSqNumerator a : ℝ) := by
    exact_mod_cast hnorm
  nlinarith

/-- The minimum nonzero squared norm of the explicitly constructed scaled
numerator is four: every nonzero point has norm at least four, and an explicit
point attains the bound. This statement does not identify the carrier with the
standard Leech lattice. -/
theorem minimum_scaled_normSq_eq_four :
    (∀ a ∈ numerator, a ≠ 0 →
      4 ≤ ∑ i, scaledRealization a i * scaledRealization a i) ∧
    ∃ a ∈ numerator, a ≠ 0 ∧
      (∑ i, scaledRealization a i * scaledRealization a i) = 4 := by
  refine ⟨?_, LeechLattice.exists_scaled_norm_four_vector⟩
  intro a ha hne
  exact scaled_normSq_ge_four_of_ne_zero ha hne

/-- Inner-product numerator. -/
def innerNumerator (a b : IntegerWord24) : ℤ := ∑ i, a i * b i

/-- Expand an inner-product numerator for two even-branch vectors. -/
theorem inner_even_even (c c' : Word24) (z z' : IntegerWord24) :
    innerNumerator (evenNumerator c z) (evenNumerator c' z') =
      4 * ∑ i, wordLift c i * wordLift c' i +
        8 * ∑ i, (wordLift c i * z' i + z i * wordLift c' i + 2 * (z i * z' i)) := by
  simp only [innerNumerator, evenNumerator, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl (fun i _ => ?_); ring

/-- Expand an inner-product numerator for one even- and one odd-branch vector. -/
theorem inner_even_odd (c c' : Word24) (z z' : IntegerWord24) :
    innerNumerator (evenNumerator c z) (oddNumerator c' z') =
      2 * hammingWeight c + 4 * ∑ i, wordLift c i * wordLift c' i + 4 * coordinateSum z +
        8 * ∑ i, (wordLift c i * z' i + z i * wordLift c' i + 2 * (z i * z' i)) := by
  rw [← sum_wordLift, coordinateSum]
  simp only [innerNumerator, evenNumerator, oddNumerator, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl (fun i _ => ?_); ring

/-- Expand an inner-product numerator for two odd-branch vectors. -/
theorem inner_odd_odd (c c' : Word24) (z z' : IntegerWord24) :
    innerNumerator (oddNumerator c z) (oddNumerator c' z') =
      24 + 2 * hammingWeight c + 2 * hammingWeight c' + 4 * ∑ i, wordLift c i * wordLift c' i +
        4 * coordinateSum z + 4 * coordinateSum z' +
        8 * ∑ i, (wordLift c i * z' i + z i * wordLift c' i + 2 * (z i * z' i)) := by
  rw [← sum_wordLift, ← sum_wordLift, coordinateSum, coordinateSum,
    show (24 : ℤ) = ∑ _i : Fin 24, (1 : ℤ) by simp]
  simp only [innerNumerator, oddNumerator, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl (fun i _ => ?_); ring

/-- The integral coordinate inner-product numerator is symmetric. -/
theorem innerNumerator_comm (a b : IntegerWord24) : innerNumerator a b = innerNumerator b a := by
  simp only [innerNumerator, mul_comm]

/-- **Integrality:** any two Leech numerator vectors have `8 ∣ Σ aᵢ bᵢ`. -/
theorem leech_eight_dvd_inner {a b : IntegerWord24} (ha : a ∈ numerator) (hb : b ∈ numerator) :
    8 ∣ innerNumerator a b := by
  have key : ∀ {c c' : Word24}, c ∈ codeSubmodule → c' ∈ codeSubmodule →
      ∃ k k' d : ℤ, (hammingWeight c : ℤ) = 4 * k ∧ (hammingWeight c' : ℤ) = 4 * k' ∧
        ∑ i, wordLift c i * wordLift c' i = 2 * d := by
    intro c c' hc hc'
    have hw := four_dvd_hammingWeight c ((mem_code_iff_mem_codeSubmodule c).mpr hc)
    have hw' := four_dvd_hammingWeight c' ((mem_code_iff_mem_codeSubmodule c').mpr hc')
    have hwInt : (4 : ℤ) ∣ (hammingWeight c : ℤ) := by exact_mod_cast hw
    have hw'Int : (4 : ℤ) ∣ (hammingWeight c' : ℤ) := by exact_mod_cast hw'
    obtain ⟨k, hk⟩ := hwInt
    obtain ⟨k', hk'⟩ := hw'Int
    obtain ⟨d, hd⟩ := two_dvd_lift_inner hc hc'
    exact ⟨k, k', d, hk, hk', hd⟩
  rcases ha with ⟨c, hc, z, hz, rfl⟩ | ⟨c, hc, z, hz, rfl⟩ <;>
    rcases hb with ⟨c', hc', z', hz', rfl⟩ | ⟨c', hc', z', hz', rfl⟩ <;>
    obtain ⟨k, k', d, hk, hk', hd⟩ := key hc hc'
  · rw [inner_even_even, hd]
    exact ⟨d + ∑ i, (wordLift c i * z' i + z i * wordLift c' i + 2 * (z i * z' i)), by ring⟩
  · rw [inner_even_odd, hk, hd]
    obtain ⟨m, hm⟩ := hz
    rw [coordinateSum] at hm ⊢
    rw [hm]
    exact ⟨k + d + m + ∑ i, (wordLift c i * z' i + z i * wordLift c' i + 2 * (z i * z' i)),
      by ring⟩
  · rw [innerNumerator_comm, inner_even_odd]
    obtain ⟨d', hd'⟩ := two_dvd_lift_inner hc' hc
    rw [hk', hd']
    obtain ⟨m, hm⟩ := hz'
    rw [coordinateSum] at hm ⊢
    rw [hm]
    exact ⟨k' + d' + m +
      ∑ i, (wordLift c' i * z i + z' i * wordLift c i + 2 * (z' i * z i)), by ring⟩
  · rw [inner_odd_odd, hk, hk', hd]
    obtain ⟨m, hm⟩ := hz
    obtain ⟨m', hm'⟩ := hz'
    rw [coordinateSum, coordinateSum] at *
    rw [hm, hm']
    exact ⟨4 + k + k' + d + m + m' +
      ∑ i, (wordLift c i * z' i + z i * wordLift c' i + 2 * (z i * z' i)), by ring⟩

/-! ### Metric consequences in the actual scaled realization -/

/-- Real inner product after the conventional coordinatewise `1 / sqrt 8`
scaling. -/
noncomputable def scaledInnerProduct (a b : IntegerWord24) : ℝ :=
  ∑ i, scaledRealization a i * scaledRealization b i

/-- The scaled real inner product is the integral numerator divided by eight. -/
theorem scaledInnerProduct_eq (a b : IntegerWord24) :
    scaledInnerProduct a b = (innerNumerator a b : ℝ) / 8 := by
  simp only [scaledInnerProduct, scaledRealization, innerNumerator,
    Int.cast_sum, Int.cast_mul]
  calc
    (∑ i, (a i : ℝ) / Real.sqrt 8 * ((b i : ℝ) / Real.sqrt 8)) =
        ∑ i, ((a i : ℝ) * (b i : ℝ)) / 8 := by
      apply Finset.sum_congr rfl
      intro i hi
      rw [div_mul_div_comm]
      rw [Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 8)]
    _ = (∑ i, (a i : ℝ) * (b i : ℝ)) / 8 := by
      simp only [div_eq_mul_inv]
      rw [Finset.sum_mul]

/-- Every vector in the scaled numerator has even squared norm. This is a
metric consequence of numerator divisibility; it does not assert positivity
or a minimum norm. -/
theorem scaled_normSq_is_even_integer {a : IntegerWord24} (ha : a ∈ numerator) :
    ∃ k : ℤ,
      (∑ i, scaledRealization a i * scaledRealization a i) = (2 * k : ℝ) := by
  obtain ⟨k, hk⟩ := leech_sixteen_dvd_normSq ha
  refine ⟨k, ?_⟩
  rw [LeechLattice.scaledRealization_normSq, hk]
  norm_num [div_eq_mul_inv]
  ring

/-- Every pair of numerator vectors has integral inner product after the
conventional scaling. -/
theorem scaled_innerProduct_is_integer {a b : IntegerWord24}
    (ha : a ∈ numerator) (hb : b ∈ numerator) :
    ∃ k : ℤ, scaledInnerProduct a b = (k : ℝ) := by
  obtain ⟨k, hk⟩ := leech_eight_dvd_inner ha hb
  refine ⟨k, ?_⟩
  rw [scaledInnerProduct_eq, hk]
  norm_num [div_eq_mul_inv]
  ring

end InfoGeometry.Combinatorics.LeechEvenIntegral
