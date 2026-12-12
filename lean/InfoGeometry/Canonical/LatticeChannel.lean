/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import InfoGeometry.Combinatorics.ExtendedBinaryGolayWeightEnumerator
import InfoGeometry.Canonical.GolayToLeech
import InfoGeometry.Canonical.TurynGolayBitwordSyndrome
import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Continuous-to-Discrete Λ₂₄ Lattice-Quantized Bottleneck Channel

Bridges continuous latent vectors `y : EuclideanSpace ℝ (Fin 24)` (`Latent24`) to the
Leech congruence lattice `LeechLattice.numerator` (`Λ₂₄` scaled by `1 / √8`), the
Golay syndrome map `TurynGolayBitwordSyndrome.golaySyndromeMap`, and commuting
Cartan involution projectors:

1. `leechVec` & `leechVec_min_dist`: minimum distance `2 ≤ dist (leechVec a) (leechVec b)`
   (`4 ≤ dist ^ 2`) between any two distinct vectors in `LeechLattice.numerator`.
2. `extractBinaryWord` & `extractBinaryWord_syndrome_zero`: Conway–Sloane mod-4 residue
   projection mapping both even (`2c + 4z`) and odd (`1 + 2c + 4z`) numerator branches
   onto `codeSubmodule` (`golaySyndromeMap = 0`).
3. `quantizedChannel`: Voronoi nearest-lattice decoder requiring uniqueness within squared
   radius `τ` and zero syndrome; proves `channel_drift_immunity` (true Euclidean packing
   radius `0 ≤ τ < 1`), `channel_erasure_brake`, and `channel_midpoint_ambiguity` (explicit
   tie witness at `τ = 3 / 2` showing why `τ < 1` is sharp in `L²`).
4. `bitQuantizedChannel`: coordinatewise `1 / √8` threshold quantizer composed with
   bounded-distance syndrome decoding, recovering from any perturbation with `dist² < 1 / 2`
   or up to `3` arbitrary coordinate bit flips, and erasing when no weight-`≤ 3` coset fits.
5. `channel_translation_equivariant`, `cartanSignFlip`, and `cartanFlipLin`: exact
   coset translation equivariance, Cartan sign-flip preservation across `numerator`, and
   orthogonal commuting Cartan involution projectors on `Latent24`.
-/

namespace InfoGeometry.Canonical.LatticeChannel

open scoped BigOperators
open InfoGeometry.Combinatorics.ExtendedBinaryGolay
open InfoGeometry.Combinatorics.GolayConstructionA
open InfoGeometry.Combinatorics.LeechLattice
open InfoGeometry.Combinatorics.LeechEvenIntegral
open InfoGeometry.Canonical.GolayToLeech

abbrev Latent24 := EuclideanSpace ℝ (Fin 24)

section GeometryAndMinDist

/-- Scaled `1 / √8` Leech vector embedded in `EuclideanSpace ℝ (Fin 24)`. -/
noncomputable def leechVec (a : IntegerWord24) : Latent24 :=
  WithLp.toLp 2 (scaledRealization a)

/-- Canonical `Λ₂₄` representative for a 12-bit Golay message via `2 * encode m / √8`. -/
noncomputable def golayEmbed (m : Message) : Latent24 :=
  leechVec (golayNumeratorLift (encode m))

theorem leechVec_sub (a b : IntegerWord24) :
    leechVec a - leechVec b = leechVec (a - b) := by
  ext i
  simp only [leechVec, PiLp.sub_apply, scaledRealization, Pi.sub_apply, Int.cast_sub]
  ring

theorem dist_leechVec_sq (a b : IntegerWord24) :
    dist (leechVec a) (leechVec b) ^ 2 =
      ∑ i : Fin 24, scaledRealization (a - b) i * scaledRealization (a - b) i := by
  rw [EuclideanSpace.dist_sq_eq]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hsub : leechVec a i - leechVec b i = scaledRealization (a - b) i := by
    have h := congrArg (fun v : Latent24 => v i) (leechVec_sub a b)
    simpa [leechVec] using h
  rw [Real.dist_eq, sq_abs, hsub, sq]

/-- Distinct Leech lattice vectors are separated by squared Euclidean distance at least `4`. -/
theorem leechVec_sq_dist_ge_four {a b : IntegerWord24}
    (ha : a ∈ numerator) (hb : b ∈ numerator) (hne : a ≠ b) :
    4 ≤ dist (leechVec a) (leechVec b) ^ 2 := by
  rw [dist_leechVec_sq]
  have hdiff_mem : a - b ∈ numerator :=
    numeratorAddSubgroup.sub_mem ha hb
  have hdiff_ne : a - b ≠ 0 := sub_ne_zero.mpr hne
  exact scaled_normSq_ge_four_of_ne_zero hdiff_mem hdiff_ne

/-- Distinct Leech lattice vectors are separated by Euclidean distance at least `2`. -/
theorem leechVec_min_dist {a b : IntegerWord24}
    (ha : a ∈ numerator) (hb : b ∈ numerator) (hne : a ≠ b) :
    2 ≤ dist (leechVec a) (leechVec b) := by
  have h4 := leechVec_sq_dist_ge_four ha hb hne
  nlinarith [dist_nonneg (x := leechVec a) (y := leechVec b)]

theorem golayNumeratorLift_encode_mem (m : Message) :
    golayNumeratorLift (encode m) ∈ numerator :=
  golayNumeratorLift_mem (encode m) ⟨m, rfl⟩

theorem golayNumeratorLift_injective :
    Function.Injective (fun m : Message => golayNumeratorLift (encode m)) := by
  intro m₁ m₂ h
  have hc : encode m₁ = encode m₂ := by
    ext i
    have hi := congrFun h i
    simp only [golayNumeratorLift, evenNumerator, wordLift, Pi.zero_apply,
      mul_zero, add_zero] at hi
    have hbit : bitLift (encode m₁ i) = bitLift (encode m₂ i) := by omega
    have hcast := congrArg (fun z : ℤ => (z : F₂)) hbit
    simpa [bitLift_cast] using hcast
  exact encode_injective hc

/-- Distinct 12-bit Golay messages stay at Euclidean distance `≥ 2` in `Λ₂₄`. -/
theorem golayEmbed_min_dist {m₁ m₂ : Message} (hne : m₁ ≠ m₂) :
    2 ≤ dist (golayEmbed m₁) (golayEmbed m₂) := by
  refine leechVec_min_dist (golayNumeratorLift_encode_mem m₁)
    (golayNumeratorLift_encode_mem m₂) ?_
  intro heq
  exact hne (golayNumeratorLift_injective heq)

end GeometryAndMinDist

section ResidueProjectionAndDecoder

open Classical

/-- Restriction of a 24-bit word to its first 12 coordinates. -/
def prefix12 (w : Word24) : Message :=
  fun j => w ⟨j.val, by omega⟩

private lemma prefix12_add (u v : Word24) :
    prefix12 (u + v) = prefix12 u + prefix12 v := rfl

private lemma prefix12_encode (m : Message) :
    prefix12 (encode m) = TurynGolayBitwordSyndrome.golayPrefixMatrix.mulVec m := by
  ext j
  have hj23 : j.val < 23 := by omega
  simp [prefix12, encode, hj23, cyclicGolayWord, TurynGolayBitwordSyndrome.golayPrefixMatrix,
    Matrix.mulVec, dotProduct, mul_comm]

/-- Recovered 12-bit message from a 24-bit binary word via `golayPrefixMatrix⁻¹`. -/
noncomputable def extractMessageFromWord (w : Word24) : Message :=
  TurynGolayBitwordSyndrome.golayPrefixMatrix⁻¹.mulVec (prefix12 w)

theorem extractMessageFromWord_add (u v : Word24) :
    extractMessageFromWord (u + v) = extractMessageFromWord u + extractMessageFromWord v := by
  simp [extractMessageFromWord, prefix12_add, Matrix.mulVec_add]

@[simp]
theorem extractMessageFromWord_encode (m : Message) :
    extractMessageFromWord (encode m) = m := by
  have hunit : IsUnit TurynGolayBitwordSyndrome.golayPrefixMatrix.det :=
    isUnit_iff_ne_zero.mpr TurynGolayBitwordSyndrome.golayPrefixMatrix_det_ne_zero
  simp only [extractMessageFromWord, prefix12_encode, Matrix.mulVec_mulVec,
    Matrix.nonsing_inv_mul _ hunit, Matrix.one_mulVec]

/-- Conway–Sloane mod-4 residue projection extracting the binary word `c ∈ F₂^24`
from either the even (`2c + 4z`) or odd (`1 + 2c + 4z`) numerator branch. -/
def extractBinaryWord (a : IntegerWord24) : Word24 :=
  fun i => if a 0 % 2 = 0 then ((a i / 2 : ℤ) : F₂) else (((a i - 1) / 2 : ℤ) : F₂)

/-- Recovered 12-bit message coordinate from the binary codeword projection. -/
noncomputable def extractMessage (a : IntegerWord24) : Message :=
  extractMessageFromWord (extractBinaryWord a)

private lemma int_two_mul_cast_F2 (z : ℤ) : ((2 * z : ℤ) : F₂) = 0 := by
  push_cast
  have h2 : (2 : F₂) = 0 := by decide
  rw [h2, zero_mul]

theorem extractBinaryWord_evenNumerator (c : Word24) (z : IntegerWord24) :
    extractBinaryWord (evenNumerator c z) = c := by
  ext i
  have h0_even : evenNumerator c z 0 % 2 = 0 := by
    unfold evenNumerator
    omega
  unfold extractBinaryWord
  simp only [h0_even, ↓reduceIte]
  unfold evenNumerator
  have hdiv : (2 * wordLift c i + 4 * z i) / 2 = wordLift c i + 2 * z i := by omega
  rw [hdiv, Int.cast_add, int_two_mul_cast_F2, add_zero]
  exact bitLift_cast (c i)

theorem extractBinaryWord_oddNumerator (c : Word24) (z : IntegerWord24) :
    extractBinaryWord (oddNumerator c z) = c := by
  ext i
  have h0_odd : oddNumerator c z 0 % 2 ≠ 0 := by
    unfold oddNumerator
    omega
  unfold extractBinaryWord
  split_ifs with hcond
  · exact absurd hcond h0_odd
  · unfold oddNumerator
    have hdiv : (1 + 2 * wordLift c i + 4 * z i - 1) / 2 = wordLift c i + 2 * z i := by omega
    rw [hdiv, Int.cast_add, int_two_mul_cast_F2, add_zero]
    exact bitLift_cast (c i)

/-- Every point of `LeechLattice.numerator` projects into `codeSubmodule`. -/
theorem extractBinaryWord_mem_codeSubmodule {a : IntegerWord24} (ha : a ∈ numerator) :
    extractBinaryWord a ∈ codeSubmodule := by
  rcases ha with ⟨c, hc, z, _, rfl⟩ | ⟨c, hc, z, _, rfl⟩
  · rwa [extractBinaryWord_evenNumerator]
  · rwa [extractBinaryWord_oddNumerator]

/-- Every point of `LeechLattice.numerator` passes the self-dual Golay parity check `s = 0`. -/
theorem extractBinaryWord_syndrome_zero {a : IntegerWord24} (ha : a ∈ numerator) :
    TurynGolayBitwordSyndrome.golaySyndromeMap (extractBinaryWord a) = 0 := by
  rw [← LinearMap.mem_ker, TurynGolayBitwordSyndrome.ker_golaySyndromeMap]
  exact extractBinaryWord_mem_codeSubmodule ha

@[simp]
theorem extractMessage_golayNumeratorLift (m : Message) :
    extractMessage (golayNumeratorLift (encode m)) = m := by
  unfold extractMessage golayNumeratorLift
  rw [extractBinaryWord_evenNumerator, extractMessageFromWord_encode]

/-- Voronoi nearest-plane channel: accepts `y` when a unique `a ∈ Λ₂₄` lies within
squared Euclidean radius `τ` and satisfies the Golay syndrome check `s = 0`. -/
noncomputable def quantizedChannel (τ : ℝ) (y : Latent24) : Option Message :=
  if h : ∃ a : IntegerWord24, a ∈ numerator ∧ dist y (leechVec a) ^ 2 ≤ τ ∧
      ∀ b ∈ numerator, dist y (leechVec b) ^ 2 ≤ τ → b = a then
    let a := Classical.choose h
    if TurynGolayBitwordSyndrome.golaySyndromeMap (extractBinaryWord a) = 0 then
      some (extractMessage a)
    else none
  else none

private lemma quantizedChannel_eq_some_of {τ : ℝ} {y : Latent24} {a : IntegerWord24}
    (ha : a ∈ numerator) (h_rad : dist y (leechVec a) ^ 2 ≤ τ)
    (h_uniq : ∀ b ∈ numerator, dist y (leechVec b) ^ 2 ≤ τ → b = a) :
    quantizedChannel τ y = some (extractMessage a) := by
  have hex : ∃ a' : IntegerWord24, a' ∈ numerator ∧ dist y (leechVec a') ^ 2 ≤ τ ∧
      ∀ b ∈ numerator, dist y (leechVec b) ^ 2 ≤ τ → b = a' :=
    ⟨a, ha, h_rad, h_uniq⟩
  have hcho : Classical.choose hex = a :=
    h_uniq (Classical.choose hex) (Classical.choose_spec hex).1
      (Classical.choose_spec hex).2.1
  simp [quantizedChannel, hex, hcho, extractBinaryWord_syndrome_zero ha]

private lemma quantizedChannel_eq_none_of {τ : ℝ} {y : Latent24}
    (hnone : ¬ ∃ a : IntegerWord24, a ∈ numerator ∧ dist y (leechVec a) ^ 2 ≤ τ ∧
      ∀ b ∈ numerator, dist y (leechVec b) ^ 2 ≤ τ → b = a) :
    quantizedChannel τ y = none := by
  simp [quantizedChannel, hnone]

/-- Lattice Drift Immunity: within the Euclidean packing radius `τ < 1`, every point
near a Leech lattice vector `a` snaps uniquely to `a` and decodes `extractMessage a`. -/
theorem channel_drift_immunity {τ : ℝ} (hτ : τ < 1)
    {a : IntegerWord24} (ha : a ∈ numerator) (y : Latent24)
    (h_rad : dist y (leechVec a) ^ 2 ≤ τ) :
    quantizedChannel τ y = some (extractMessage a) := by
  have h_uniq : ∀ b ∈ numerator, dist y (leechVec b) ^ 2 ≤ τ → b = a := by
    intro b hb hby
    by_contra hne
    have h2 := leechVec_min_dist hb ha hne
    have h_ya_lt : dist y (leechVec a) < 1 := by
      have hsq : dist y (leechVec a) ^ 2 < 1 := lt_of_le_of_lt h_rad hτ
      nlinarith [dist_nonneg (x := y) (y := leechVec a)]
    have h_yb_lt : dist y (leechVec b) < 1 := by
      have hsq : dist y (leechVec b) ^ 2 < 1 := lt_of_le_of_lt hby hτ
      nlinarith [dist_nonneg (x := y) (y := leechVec b)]
    have htri := dist_triangle_left (leechVec b) (leechVec a) y
    linarith [h2, h_ya_lt, h_yb_lt, htri]
  exact quantizedChannel_eq_some_of ha h_rad h_uniq

/-- Golay Semantic Drift Immunity: any continuous perturbation within `dist² ≤ τ < 1`
around `golayEmbed m` snaps back identically to `some m`. -/
theorem golay_drift_immunity {τ : ℝ} (hτ : τ < 1) (m : Message) (y : Latent24)
    (h_rad : dist y (golayEmbed m) ^ 2 ≤ τ) :
    quantizedChannel τ y = some m := by
  have h := channel_drift_immunity hτ (golayNumeratorLift_encode_mem m) y h_rad
  rwa [extractMessage_golayNumeratorLift] at h

/-- Hard Erasure Safety Brake: any continuous vector outside `τ`-balls around all
`Λ₂₄` points returns `none` (erasure halt). -/
theorem channel_erasure_brake (τ : ℝ) (y : Latent24)
    (h_outside : ∀ a ∈ numerator, τ < dist y (leechVec a) ^ 2) :
    quantizedChannel τ y = none := by
  refine quantizedChannel_eq_none_of ?_
  rintro ⟨a, ha, hle, _⟩
  exact absurd hle (not_le.mpr (h_outside a ha))

/-- Sharpness of `τ < 1`: at the midpoint `y = (1 / 2) • golayEmbed (leftHalf c)` of a
weight-8 Golay codeword `c`, two distinct `Λ₂₄` centers (`0` and `golayNumeratorLift c`)
both lie at squared distance `1 ≤ 3 / 2`, so `quantizedChannel τ y = none` for every `τ ≥ 1`
(and in particular `τ = 3 / 2`). -/
theorem channel_midpoint_ambiguity {c : Word24} (hc : c ∈ encodedWeightEightWords)
    {τ : ℝ} (hτ : 1 ≤ τ) :
    let mid : Latent24 := (1 / 2 : ℝ) • leechVec (golayNumeratorLift c)
    dist mid (leechVec 0) ^ 2 = 1 ∧
      dist mid (leechVec (golayNumeratorLift c)) ^ 2 = 1 ∧
      quantizedChannel τ mid = none := by
  intro mid
  have hc_mem := (encodedWeightEightWords_mem c hc).1
  have hc_wt := (encodedWeightEightWords_mem c hc).2
  have hc_sub : c ∈ codeSubmodule := (mem_code_iff_mem_codeSubmodule c).mp hc_mem
  have hlift_mem : golayNumeratorLift c ∈ numerator := golayNumeratorLift_mem c hc_sub
  have hnorm4 : ∑ i : Fin 24, scaledRealization (golayNumeratorLift c) i *
      scaledRealization (golayNumeratorLift c) i = 4 := by
    rw [golayNumeratorLift_scaled_normSq, hc_wt]
    norm_num
  have hmid0 : dist mid (leechVec 0) ^ 2 = 1 := by
    rw [EuclideanSpace.dist_sq_eq]
    have hpt : ∀ i : Fin 24,
        dist (mid i) (leechVec 0 i) ^ 2 =
          (1 / 4 : ℝ) * (scaledRealization (golayNumeratorLift c) i *
            scaledRealization (golayNumeratorLift c) i) := by
      intro i
      have h0 : scaledRealization 0 i = 0 := by simp [scaledRealization]
      simp only [mid, PiLp.smul_apply, smul_eq_mul, leechVec, h0, Real.dist_eq, sq_abs]
      ring
    simp_rw [hpt, ← Finset.mul_sum, hnorm4]
    norm_num
  have hmidc : dist mid (leechVec (golayNumeratorLift c)) ^ 2 = 1 := by
    rw [EuclideanSpace.dist_sq_eq]
    have hpt : ∀ i : Fin 24,
        dist (mid i) (leechVec (golayNumeratorLift c) i) ^ 2 =
          (1 / 4 : ℝ) * (scaledRealization (golayNumeratorLift c) i *
            scaledRealization (golayNumeratorLift c) i) := by
      intro i
      simp only [mid, PiLp.smul_apply, smul_eq_mul, leechVec, Real.dist_eq, sq_abs]
      ring
    simp_rw [hpt, ← Finset.mul_sum, hnorm4]
    norm_num
  have hne : golayNumeratorLift c ≠ 0 := by
    intro h0
    have hsum := hnorm4
    rw [h0] at hsum
    simp [scaledRealization] at hsum
  have hnone : quantizedChannel τ mid = none := by
    refine quantizedChannel_eq_none_of ?_
    rintro ⟨a, _, _, huniq⟩
    have ha0 := huniq 0 zero_mem_numerator (by linarith [hmid0, hτ])
    have hac := huniq (golayNumeratorLift c) hlift_mem (by linarith [hmidc, hτ])
    exact hne (hac.trans ha0.symm)
  exact ⟨hmid0, hmidc, hnone⟩

end ResidueProjectionAndDecoder

section BitwiseQuantizedChannel

open Classical

private lemma f2_add_self (x : F₂) : x + x = 0 := by
  rw [← two_mul, show (2 : F₂) = 0 by decide, zero_mul]

private lemma word24_add_self (w : Word24) : w + w = 0 := by
  ext i
  exact f2_add_self (w i)

/-- Coordinatewise threshold map sending `y : Latent24` to `F₂^24` via threshold `1 / √8`
(half of the binary coordinate step `2 / √8`). -/
noncomputable def bitQuantize (y : Latent24) : Word24 :=
  fun i => if (1 / Real.sqrt 8 : ℝ) ≤ y i then 1 else 0

/-- Unique radius-3 bounded-distance Golay syndrome decoder. -/
noncomputable def boundedSyndromeDecode (w : Word24) : Option Message :=
  if h : ∃ e : Word24, hammingWeight e ≤ 3 ∧
      TurynGolayBitwordSyndrome.golaySyndromeMap e =
        TurynGolayBitwordSyndrome.golaySyndromeMap w then
    some (extractMessageFromWord (w + Classical.choose h))
  else none

theorem boundedSyndromeDecode_correct (m : Message) (e₀ : Word24)
    (hw : hammingWeight e₀ ≤ 3) :
    boundedSyndromeDecode (encode m + e₀) = some m := by
  have hcode_syn : TurynGolayBitwordSyndrome.golaySyndromeMap (encode m) = 0 := by
    rw [← LinearMap.mem_ker, TurynGolayBitwordSyndrome.ker_golaySyndromeMap]
    exact ⟨m, rfl⟩
  have hsyn : TurynGolayBitwordSyndrome.golaySyndromeMap e₀ =
      TurynGolayBitwordSyndrome.golaySyndromeMap (encode m + e₀) := by
    rw [map_add, hcode_syn, zero_add]
  unfold boundedSyndromeDecode
  split_ifs with hex
  · have hcho : Classical.choose hex = e₀ := by
      by_contra hne
      exact TurynGolayBitwordSyndrome.golaySyndromeMap_inj_on_weight_le_three
        (Classical.choose_spec hex).1 hw hne ((Classical.choose_spec hex).2.trans hsyn.symm)
    rw [hcho, add_assoc, word24_add_self, add_zero, extractMessageFromWord_encode]
  · exact absurd ⟨e₀, hw, hsyn⟩ hex

theorem boundedSyndromeDecode_erasure_iff (w : Word24) :
    boundedSyndromeDecode w = none ↔
      ¬ ∃ e : Word24, hammingWeight e ≤ 3 ∧
        TurynGolayBitwordSyndrome.golaySyndromeMap e =
          TurynGolayBitwordSyndrome.golaySyndromeMap w := by
  unfold boundedSyndromeDecode
  split_ifs with h
  · constructor
    · intro hnone; cases hnone
    · intro hno; exact absurd h hno
  · constructor
    · intro _; exact h
    · intro _; rfl

/-- Threshold quantizer + bounded-distance Golay syndrome decoder. -/
noncomputable def bitQuantizedChannel (y : Latent24) : Option Message :=
  boundedSyndromeDecode (bitQuantize y)

private lemma golayEmbed_apply_eq (m : Message) (i : Fin 24) :
    golayEmbed m i = if encode m i = 0 then 0 else 2 / Real.sqrt 8 := by
  simp only [golayEmbed, leechVec, scaledRealization, golayNumeratorLift, evenNumerator,
    wordLift, bitLift, Pi.zero_apply, mul_zero, add_zero]
  by_cases h : encode m i = 0
  · simp [h]
  · simp [h]

private lemma bitQuantize_eq_encode_of_abs_lt {m : Message} {y : Latent24} {i : Fin 24}
    (h : |y i - golayEmbed m i| < 1 / Real.sqrt 8) :
    bitQuantize y i = encode m i := by
  have hsqrt : (0 : ℝ) < Real.sqrt 8 := Real.sqrt_pos.mpr (by norm_num)
  have h2div : 2 / Real.sqrt 8 - 1 / Real.sqrt 8 = 1 / Real.sqrt 8 := by ring
  rw [golayEmbed_apply_eq] at h
  unfold bitQuantize
  by_cases hc : encode m i = 0
  · simp only [hc, ↓reduceIte, sub_zero] at h
    have hlt : y i < 1 / Real.sqrt 8 := (abs_lt.mp h).2
    split_ifs with hy
    · linarith [hlt, hy]
    · exact hc.symm
  · have hc1 : encode m i = 1 := by
      have h01 : ∀ x : F₂, x = 0 ∨ x = 1 := by decide
      exact (h01 _).resolve_left hc
    simp only [hc, ↓reduceIte] at h
    have hlow : 1 / Real.sqrt 8 < y i := by
      have hgt := (abs_lt.mp h).1
      linarith [hgt, h2div]
    split_ifs with hy
    · exact hc1.symm
    · linarith [hlow, hy]

/-- Any perturbation of `golayEmbed m` with squared `L²` distance `< 1 / 2` flips at most
`3` thresholded bits (so even `L²` excursions inside `1/2`, or `≤ 3` full bit flips of
squared Euclidean cost `≤ 3 / 2`, decode cleanly to `some m`). -/
theorem bitQuantizedChannel_of_sq_lt_half (m : Message) (y : Latent24)
    (hlt : dist y (golayEmbed m) ^ 2 < (1 / 2 : ℝ)) :
    bitQuantizedChannel y = some m := by
  have hflip : ∀ i : Fin 24, bitQuantize y i ≠ encode m i →
      (1 / 8 : ℝ) ≤ dist (y i) (golayEmbed m i) ^ 2 := by
    intro i hne
    have hnot : ¬ |y i - golayEmbed m i| < 1 / Real.sqrt 8 := fun hlt_i =>
      hne (bitQuantize_eq_encode_of_abs_lt hlt_i)
    have hge : 1 / Real.sqrt 8 ≤ |y i - golayEmbed m i| := not_lt.mp hnot
    have hsqrt_nn : (0 : ℝ) ≤ 1 / Real.sqrt 8 :=
      div_nonneg zero_le_one (Real.sqrt_nonneg _)
    have hsq : (1 / Real.sqrt 8) ^ 2 ≤ |y i - golayEmbed m i| ^ 2 :=
      pow_le_pow_left₀ hsqrt_nn hge 2
    have h18 : (1 / Real.sqrt 8 : ℝ) ^ 2 = 1 / 8 := by
      rw [div_pow, one_pow, Real.sq_sqrt (by norm_num)]
    rw [h18] at hsq
    simpa [Real.dist_eq, sq_abs] using hsq
  let bad : Finset (Fin 24) := Finset.univ.filter fun i => bitQuantize y i + encode m i ≠ 0
  have hbad_sub : ∀ i ∈ bad, (1 / 8 : ℝ) ≤ dist (y i) (golayEmbed m i) ^ 2 := by
    intro i hi
    refine hflip i ?_
    intro heq
    have hi' := (Finset.mem_filter.mp hi).2
    apply hi'
    rw [heq]
    exact f2_add_self (encode m i)
  have hcard_bound : (bad.card : ℝ) * (1 / 8 : ℝ) ≤ dist y (golayEmbed m) ^ 2 := by
    calc
      (bad.card : ℝ) * (1 / 8 : ℝ)
          = ∑ _i ∈ bad, (1 / 8 : ℝ) := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ i ∈ bad, dist (y i) (golayEmbed m i) ^ 2 :=
          Finset.sum_le_sum fun i hi => hbad_sub i hi
      _ ≤ ∑ i : Fin 24, dist (y i) (golayEmbed m i) ^ 2 :=
          Finset.sum_le_univ_sum_of_nonneg fun i => sq_nonneg _
      _ = dist y (golayEmbed m) ^ 2 := (EuclideanSpace.dist_sq_eq y (golayEmbed m)).symm
  have hlt4 : bad.card < 4 := by
    have hcard_lt : (bad.card : ℝ) < 4 := by linarith [hcard_bound, hlt]
    exact_mod_cast hcard_lt
  have hwt : hammingWeight (bitQuantize y + encode m) ≤ 3 := by
    change bad.card ≤ 3
    omega
  have heq_sum : bitQuantize y = encode m + (bitQuantize y + encode m) := by
    calc
      bitQuantize y = bitQuantize y + (encode m + encode m) := by
          rw [word24_add_self, add_zero]
      _ = encode m + (bitQuantize y + encode m) := by ac_rfl
  unfold bitQuantizedChannel
  rw [heq_sum]
  exact boundedSyndromeDecode_correct m (bitQuantize y + encode m) hwt

/-- Exact bit-flip immunity up to `3` corrupted coordinates (`hammingWeight ≤ 3`, which
accommodates Euclidean excursions up to squared norm `3 / 2` along coordinate jumps). -/
theorem bitQuantizedChannel_of_weight_le_three (m : Message) (y : Latent24)
    (hw : hammingWeight (bitQuantize y + encode m) ≤ 3) :
    bitQuantizedChannel y = some m := by
  have heq_sum : bitQuantize y = encode m + (bitQuantize y + encode m) := by
    calc
      bitQuantize y = bitQuantize y + (encode m + encode m) := by
          rw [word24_add_self, add_zero]
      _ = encode m + (bitQuantize y + encode m) := by ac_rfl
  unfold bitQuantizedChannel
  rw [heq_sum]
  exact boundedSyndromeDecode_correct m (bitQuantize y + encode m) hw

/-- Bitwise erasure brake whenever no error of weight `≤ 3` matches `golaySyndromeMap (bitQuantize y)`. -/
theorem bitQuantizedChannel_erasure_iff (y : Latent24) :
    bitQuantizedChannel y = none ↔
      ¬ ∃ e : Word24, hammingWeight e ≤ 3 ∧
        TurynGolayBitwordSyndrome.golaySyndromeMap e =
          TurynGolayBitwordSyndrome.golaySyndromeMap (bitQuantize y) :=
  boundedSyndromeDecode_erasure_iff (bitQuantize y)

end BitwiseQuantizedChannel

section TranslationAndCartanEquivariance

private theorem golayNumeratorLift_add_even (s : Word24) (hs : s ∈ codeSubmodule)
    (c : Word24) (hc : c ∈ codeSubmodule) (z : IntegerWord24) (hz : Even (coordinateSum z)) :
    evenNumerator c z + golayNumeratorLift s =
      evenNumerator (c + s) (z + wordCarry c s) ∧ Even (coordinateSum (z + wordCarry c s)) := by
  refine ⟨?_, ?_⟩
  · ext i
    have hwc : wordLift c i + wordLift s i = wordLift (c + s) i + 2 * wordCarry c s i := by
      simpa using congrFun (wordLift_add_carry c s) i
    simp only [Pi.add_apply, evenNumerator, golayNumeratorLift, Pi.zero_apply, mul_zero, add_zero]
    linarith [hwc]
  · change Even (∑ i : Fin 24, (z i + wordCarry c s i))
    rw [Finset.sum_add_distrib]
    exact Even.add hz (wordCarry_sum_even hc hs)

private theorem golayNumeratorLift_add_odd (s : Word24) (hs : s ∈ codeSubmodule)
    (c : Word24) (hc : c ∈ codeSubmodule) (z : IntegerWord24) (hz : Odd (coordinateSum z)) :
    oddNumerator c z + golayNumeratorLift s =
      oddNumerator (c + s) (z + wordCarry c s) ∧ Odd (coordinateSum (z + wordCarry c s)) := by
  refine ⟨?_, ?_⟩
  · ext i
    have hwc : wordLift c i + wordLift s i = wordLift (c + s) i + 2 * wordCarry c s i := by
      simpa using congrFun (wordLift_add_carry c s) i
    simp only [Pi.add_apply, oddNumerator, evenNumerator, golayNumeratorLift, Pi.zero_apply,
      mul_zero, add_zero]
    linarith [hwc]
  · change Odd (∑ i : Fin 24, (z i + wordCarry c s i))
    rw [Finset.sum_add_distrib]
    exact Odd.add_even hz (wordCarry_sum_even hc hs)

theorem add_golayNumeratorLift_mem_numerator {a : IntegerWord24} (ha : a ∈ numerator)
    (s : Message) :
    a + golayNumeratorLift (encode s) ∈ numerator := by
  have hs : encode s ∈ codeSubmodule := ⟨s, rfl⟩
  rcases ha with ⟨c, hc, z, hz, rfl⟩ | ⟨c, hc, z, hz, rfl⟩
  · obtain ⟨heq, hsum⟩ := golayNumeratorLift_add_even (encode s) hs c hc z hz
    rw [heq]
    exact Or.inl ⟨c + encode s, codeSubmodule.add_mem hc hs, z + wordCarry c (encode s),
      hsum, rfl⟩
  · obtain ⟨heq, hsum⟩ := golayNumeratorLift_add_odd (encode s) hs c hc z hz
    rw [heq]
    exact Or.inr ⟨c + encode s, codeSubmodule.add_mem hc hs, z + wordCarry c (encode s),
      hsum, rfl⟩

theorem sub_golayNumeratorLift_mem_numerator {a : IntegerWord24} (ha : a ∈ numerator)
    (s : Message) :
    a - golayNumeratorLift (encode s) ∈ numerator := by
  exact numeratorAddSubgroup.sub_mem ha (golayNumeratorLift_encode_mem s)

theorem extractMessage_add_golayNumeratorLift {a : IntegerWord24} (ha : a ∈ numerator)
    (s : Message) :
    extractMessage (a + golayNumeratorLift (encode s)) = extractMessage a + s := by
  have hs : encode s ∈ codeSubmodule := ⟨s, rfl⟩
  unfold extractMessage
  rcases ha with ⟨c, hc, z, hz, rfl⟩ | ⟨c, hc, z, hz, rfl⟩
  · obtain ⟨heq, _⟩ := golayNumeratorLift_add_even (encode s) hs c hc z hz
    rw [heq, extractBinaryWord_evenNumerator, extractBinaryWord_evenNumerator,
      extractMessageFromWord_add, extractMessageFromWord_encode]
  · obtain ⟨heq, _⟩ := golayNumeratorLift_add_odd (encode s) hs c hc z hz
    rw [heq, extractBinaryWord_oddNumerator, extractBinaryWord_oddNumerator,
      extractMessageFromWord_add, extractMessageFromWord_encode]

private theorem leechVec_add (a b : IntegerWord24) :
    leechVec (a + b) = leechVec a + leechVec b := by
  ext i
  simp only [leechVec, PiLp.add_apply, scaledRealization, Pi.add_apply, Int.cast_add]
  ring

private theorem leechVec_sub_eq_add_neg (a b : IntegerWord24) :
    leechVec (a - b) = leechVec a - leechVec b :=
  (leechVec_sub a b).symm

/-- Lattice-Translation Equivariance: translating a continuous latent vector by a valid
codeword lift `golayEmbed s` translates the quantized output identically by `+ s`. -/
theorem channel_translation_equivariant (τ : ℝ) (s : Message) (y : Latent24) :
    quantizedChannel τ (y + golayEmbed s) =
      Option.map (· + s) (quantizedChannel τ y) := by
  classical
  let g := golayNumeratorLift (encode s)
  have hdist : ∀ a : IntegerWord24,
      dist (y + golayEmbed s) (leechVec (a + g)) = dist y (leechVec a) := by
    intro a
    rw [leechVec_add, show golayEmbed s = leechVec g from rfl,
      dist_add_right]
  have hiff :
      (∃ a' ∈ numerator, dist (y + golayEmbed s) (leechVec a') ^ 2 ≤ τ ∧
          ∀ b' ∈ numerator, dist (y + golayEmbed s) (leechVec b') ^ 2 ≤ τ → b' = a') ↔
        (∃ a ∈ numerator, dist y (leechVec a) ^ 2 ≤ τ ∧
          ∀ b ∈ numerator, dist y (leechVec b) ^ 2 ≤ τ → b = a) := by
    constructor
    · rintro ⟨a', ha', hle', huniq'⟩
      refine ⟨a' - g, sub_golayNumeratorLift_mem_numerator ha' s, ?_, ?_⟩
      · have hre : a' - g + g = a' := sub_add_cancel a' g
        have hd := hdist (a' - g)
        rw [hre] at hd
        rwa [← hd]
      · intro b hb hleb
        have hb' := add_golayNumeratorLift_mem_numerator hb s
        have hdb := hdist b
        rw [← hdb] at hleb
        have heq := huniq' (b + g) hb' hleb
        exact eq_sub_of_add_eq heq
    · rintro ⟨a, ha, hle, huniq⟩
      refine ⟨a + g, add_golayNumeratorLift_mem_numerator ha s, ?_, ?_⟩
      · rwa [hdist a]
      · intro b' hb' hleb'
        have hbg := sub_golayNumeratorLift_mem_numerator hb' s
        have hd := hdist (b' - g)
        rw [sub_add_cancel] at hd
        rw [hd] at hleb'
        have heq := huniq (b' - g) hbg hleb'
        exact eq_add_of_sub_eq heq
  by_cases hy : ∃ a ∈ numerator, dist y (leechVec a) ^ 2 ≤ τ ∧
      ∀ b ∈ numerator, dist y (leechVec b) ^ 2 ≤ τ → b = a
  · rcases hy with ⟨a, ha, hle, huniq⟩
    have ha'_mem : a + g ∈ numerator := add_golayNumeratorLift_mem_numerator ha s
    have ha'_le : dist (y + golayEmbed s) (leechVec (a + g)) ^ 2 ≤ τ := by
      rwa [hdist a]
    have ha'_uniq : ∀ b' ∈ numerator,
        dist (y + golayEmbed s) (leechVec b') ^ 2 ≤ τ → b' = a + g := by
      intro b' hb' hleb'
      have hbg := sub_golayNumeratorLift_mem_numerator hb' s
      have hd := hdist (b' - g)
      rw [sub_add_cancel] at hd
      rw [hd] at hleb'
      exact eq_add_of_sub_eq (huniq (b' - g) hbg hleb')
    rw [quantizedChannel_eq_some_of ha hle huniq,
      quantizedChannel_eq_some_of ha'_mem ha'_le ha'_uniq,
      extractMessage_add_golayNumeratorLift ha s]
    rfl
  · have hy' : ¬ (∃ a' ∈ numerator, dist (y + golayEmbed s) (leechVec a') ^ 2 ≤ τ ∧
        ∀ b' ∈ numerator, dist (y + golayEmbed s) (leechVec b') ^ 2 ≤ τ → b' = a') :=
      fun h => hy (hiff.mp h)
    rw [quantizedChannel_eq_none_of hy, quantizedChannel_eq_none_of hy']
    rfl

/-- Cartan coordinatewise sign-flip on `Latent24` supported on `c : Word24` (`y_i ↦ ±y_i`). -/
noncomputable def cartanSignFlip (c : Word24) (y : Latent24) : Latent24 :=
  WithLp.toLp 2 (fun i => if c i = 1 then -y i else y i)

/-- Real-linear involution endomorphism realizing `cartanSignFlip c`. -/
noncomputable def cartanFlipLin (c : Word24) : Module.End ℝ Latent24 where
  toFun := cartanSignFlip c
  map_add' x y := by
    ext i
    by_cases h : c i = 1
    · simp [cartanSignFlip, h]; ring
    · simp [cartanSignFlip, h]
  map_smul' r x := by
    ext i
    by_cases h : c i = 1 <;> simp [cartanSignFlip, h, mul_neg]

/-- Cartan projector `(1 + σ • S) / 2` for a linear involution `S` and sign `σ ∈ {1, -1}`. -/
noncomputable def cartanProj (S : Module.End ℝ Latent24) (σ : ℝ) : Module.End ℝ Latent24 :=
  (1 / 2 : ℝ) • (1 + σ • S)

theorem cartanFlipLin_involutive (c : Word24) :
    cartanFlipLin c * cartanFlipLin c = 1 := by
  apply LinearMap.ext
  intro y
  ext i
  by_cases h : c i = 1 <;> simp [cartanFlipLin, cartanSignFlip, h]

theorem cartanFlipLin_comm (c₁ c₂ : Word24) :
    cartanFlipLin c₁ * cartanFlipLin c₂ = cartanFlipLin c₂ * cartanFlipLin c₁ := by
  apply LinearMap.ext
  intro y
  ext i
  by_cases h₁ : c₁ i = 1 <;> by_cases h₂ : c₂ i = 1 <;> simp [cartanFlipLin, cartanSignFlip, h₁, h₂]

/-- The Cartan flip `cartanFlipLin c` produces orthogonal idempotent projectors
`cartanProj (cartanFlipLin c) (±1)` whose sum is `1`, and projectors for distinct
codewords commute. -/
theorem cartanFlip_projectors (c₁ c₂ : Word24) :
    cartanProj (cartanFlipLin c₁) 1 * cartanProj (cartanFlipLin c₁) 1 =
        cartanProj (cartanFlipLin c₁) 1 ∧
      cartanProj (cartanFlipLin c₁) 1 * cartanProj (cartanFlipLin c₁) (-1) = 0 ∧
      cartanProj (cartanFlipLin c₁) 1 + cartanProj (cartanFlipLin c₁) (-1) = 1 ∧
      cartanProj (cartanFlipLin c₁) 1 * cartanProj (cartanFlipLin c₂) 1 =
        cartanProj (cartanFlipLin c₂) 1 * cartanProj (cartanFlipLin c₁) 1 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · apply LinearMap.ext; intro y; ext i
    by_cases h : c₁ i = 1 <;> simp [cartanProj, cartanFlipLin, cartanSignFlip, h]
    all_goals ring
  · apply LinearMap.ext; intro y; ext i
    by_cases h : c₁ i = 1 <;> simp [cartanProj, cartanFlipLin, cartanSignFlip, h]
    all_goals ring
  · apply LinearMap.ext; intro y; ext i
    by_cases h : c₁ i = 1 <;> simp [cartanProj, cartanFlipLin, cartanSignFlip, h]
    all_goals ring
  · apply LinearMap.ext; intro y; ext i
    by_cases h₁ : c₁ i = 1 <;> by_cases h₂ : c₂ i = 1 <;>
      simp [cartanProj, cartanFlipLin, cartanSignFlip, h₁, h₂]
    all_goals ring

/-- Integral sign-flip on `IntegerWord24` supported on `c : Word24`. -/
def intSignFlip (c : Word24) (a : IntegerWord24) : IntegerWord24 :=
  fun i => if c i = 1 then -a i else a i

theorem intSignFlip_involutive (c : Word24) (a : IntegerWord24) :
    intSignFlip c (intSignFlip c a) = a := by
  ext i
  by_cases h : c i = 1 <;> simp [intSignFlip, h]

theorem leechVec_intSignFlip (c : Word24) (a : IntegerWord24) :
    leechVec (intSignFlip c a) = cartanSignFlip c (leechVec a) := by
  ext i
  by_cases h : c i = 1 <;> simp [leechVec, cartanSignFlip, intSignFlip, scaledRealization, h, neg_div]

theorem dist_cartanSignFlip (c : Word24) (x y : Latent24) :
    dist (cartanSignFlip c x) (cartanSignFlip c y) = dist x y := by
  have hsq : dist (cartanSignFlip c x) (cartanSignFlip c y) ^ 2 = dist x y ^ 2 := by
    rw [EuclideanSpace.dist_sq_eq, EuclideanSpace.dist_sq_eq]
    refine Finset.sum_congr rfl fun i _ => ?_
    by_cases h : c i = 1
    · simp [cartanSignFlip, h, Real.dist_eq, sq_abs]
    · simp [cartanSignFlip, h]
  have hmul : (dist (cartanSignFlip c x) (cartanSignFlip c y) - dist x y) *
      (dist (cartanSignFlip c x) (cartanSignFlip c y) + dist x y) = 0 := by
    linarith [hsq]
  rcases mul_eq_zero.mp hmul with hsub | hadd
  · exact sub_eq_zero.mp hsub
  · linarith [dist_nonneg (x := cartanSignFlip c x) (y := cartanSignFlip c y),
      dist_nonneg (x := x) (y := y), hadd]

/-- Coordinatewise sign flips over any Golay codeword preserve `LeechLattice.numerator`. -/
theorem intSignFlip_mem_numerator {c : Word24} (hc : c ∈ codeSubmodule)
    {a : IntegerWord24} (ha : a ∈ numerator) :
    intSignFlip c a ∈ numerator := by
  rcases ha with ⟨c', hc', z, hz, rfl⟩ | ⟨c', hc', z, hz, rfl⟩
  · let z' : IntegerWord24 := fun i => if c i = 1 then -z i - wordLift c' i else z i
    have heq : intSignFlip c (evenNumerator c' z) = evenNumerator c' z' := by
      ext i
      by_cases hci : c i = 1
      · simp only [intSignFlip, evenNumerator, hci, ↓reduceIte, z']
        ring
      · simp [intSignFlip, evenNumerator, hci, z']
    have hsum : Even (coordinateSum z') := by
      have hdiff : coordinateSum z' + coordinateSum z =
          (∑ i : Fin 24, if c i = 1 then -wordLift c' i else 2 * z i) := by
        unfold coordinateSum
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun i _ => ?_
        by_cases hci : c i = 1 <;> simp [z', hci] <;> ring
      have hmod : Even (coordinateSum z' + coordinateSum z) := by
        rw [hdiff]
        have hstep :
            ∀ i : Fin 24,
              (if c i = 1 then -wordLift c' i else 2 * z i) =
                2 * (if c i = 1 then 0 else z i) - wordLift c i * wordLift c' i := by
          intro i
          by_cases hci : c i = 1
          · simp [hci, wordLift, bitLift]
          · have hc0 : c i = 0 := by
              have h01 : ∀ x : F₂, x = 0 ∨ x = 1 := by decide
              exact (h01 _).resolve_right hci
            simp [hc0, wordLift, bitLift]
        simp_rw [hstep, Finset.sum_sub_distrib, ← Finset.mul_sum]
        have h2 : Even (2 * ∑ i : Fin 24, if c i = 1 then (0 : ℤ) else z i) := ⟨_, by ring⟩
        have hinner := two_dvd_lift_inner hc hc'
        rcases hinner with ⟨k, hk⟩
        have hk' : Even (∑ i : Fin 24, wordLift c i * wordLift c' i) := ⟨k, by linarith [hk]⟩
        exact Even.sub h2 hk'
      rw [Int.even_add] at hmod
      exact hmod.mpr hz
    rw [heq]
    exact Or.inl ⟨c', hc', z', hsum, rfl⟩
  · let z' : IntegerWord24 := fun i => if c i = 1 then -1 - z i else z i
    have heq : intSignFlip c (oddNumerator c' z) = oddNumerator (c' + c) z' := by
      ext i
      have bit_cases : ∀ x : F₂, x = 0 ∨ x = 1 := by decide
      by_cases hci : c i = 1
      · rcases bit_cases (c' i) with hc'0 | hc'1
        · have hsum1 : (c' + c) i = 1 := by
            change c' i + c i = 1
            rw [hc'0, hci, zero_add]
          simp [intSignFlip, oddNumerator, hci, z', wordLift, bitLift, hc'0, hsum1]
          ring
        · have hsum0 : (c' + c) i = 0 := by
            change c' i + c i = 0
            rw [hc'1, hci]
            decide
          simp [intSignFlip, oddNumerator, hci, z', wordLift, bitLift, hc'1, hsum0]
          ring
      · have hc0 : c i = 0 := (bit_cases (c i)).resolve_right hci
        have hadd : (c' + c) i = c' i := by
          change c' i + c i = c' i
          rw [hc0, add_zero]
        have hwl : wordLift (c' + c) i = wordLift c' i := by
          simp only [wordLift, hadd]
        simp [intSignFlip, oddNumerator, hci, z', hwl]
    have hsum : Odd (coordinateSum z') := by
      have hdiff : coordinateSum z' + coordinateSum z =
          2 * (∑ i : Fin 24, if c i = 1 then (0 : ℤ) else z i) - (hammingWeight c : ℤ) := by
        rw [← sum_wordLift c]
        unfold coordinateSum
        rw [← Finset.sum_add_distrib, Finset.mul_sum, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun i _ => ?_
        by_cases hci : c i = 1
        · simp [z', hci, wordLift, bitLift]
        · have hc0 : c i = 0 := by
            have h01 : ∀ x : F₂, x = 0 ∨ x = 1 := by decide
            exact (h01 _).resolve_right hci
          simp [z', hc0, wordLift, bitLift]; ring
      have h4 : 4 ∣ hammingWeight c :=
        four_dvd_hammingWeight c ((mem_code_iff_mem_codeSubmodule c).mpr hc)
      have heven_wt : Even (hammingWeight c : ℤ) := by
        rcases h4 with ⟨k, hk⟩
        have hk_int : (hammingWeight c : ℤ) = 4 * k := by exact_mod_cast hk
        exact ⟨2 * (k : ℤ), by linarith [hk_int]⟩
      have hmod : Even (coordinateSum z' + coordinateSum z) := by
        rw [hdiff]
        exact Even.sub ⟨_, by ring⟩ heven_wt
      rw [Int.even_add] at hmod
      exact Int.not_even_iff_odd.mp fun he => (Int.not_even_iff_odd.mpr hz) (hmod.mp he)
    rw [heq]
    exact Or.inr ⟨c' + c, codeSubmodule.add_mem hc' hc, z', hsum, rfl⟩

theorem extractBinaryWord_intSignFlip_even {c' c : Word24} (z : IntegerWord24) :
    extractBinaryWord (intSignFlip c (evenNumerator c' z)) = c' := by
  have h0_even : intSignFlip c (evenNumerator c' z) 0 % 2 = 0 := by
    by_cases h : c 0 = 1 <;> simp [intSignFlip, evenNumerator, h] <;> omega
  ext i
  dsimp only [extractBinaryWord]
  simp only [h0_even, ↓reduceIte]
  by_cases h : c i = 1
  · simp only [intSignFlip, evenNumerator, h, ↓reduceIte]
    have hdiv : (-(2 * wordLift c' i + 4 * z i)) / 2 =
        -(wordLift c' i + 2 * z i) := by omega
    rw [hdiv, Int.cast_neg]
    have hneg : ∀ x : F₂, -x = x := fun x => by
      have h2 := f2_add_self x
      exact neg_eq_iff_add_eq_zero.mpr h2
    rw [hneg, Int.cast_add, int_two_mul_cast_F2, add_zero]
    exact bitLift_cast (c' i)
  · simp only [intSignFlip, evenNumerator, h, ↓reduceIte]
    have hdiv : (2 * wordLift c' i + 4 * z i) / 2 =
        wordLift c' i + 2 * z i := by omega
    rw [hdiv, Int.cast_add, int_two_mul_cast_F2, add_zero]
    exact bitLift_cast (c' i)

theorem extractMessage_intSignFlip_even {c' c : Word24} (z : IntegerWord24) :
    extractMessage (intSignFlip c (evenNumerator c' z)) = extractMessageFromWord c' := by
  unfold extractMessage
  rw [extractBinaryWord_intSignFlip_even]

/-- Cartan Sign-Flip Invariance on the even Golay channel: flipping signs on any valid
Golay codeword support preserves quantized decoding identically inside `τ < 1`. -/
theorem golay_cartan_signFlip_invariant {τ : ℝ} (hτ : τ < 1)
    {c : Word24} (hc : c ∈ codeSubmodule) (m : Message) (y : Latent24)
    (h_rad : dist y (golayEmbed m) ^ 2 ≤ τ) :
    quantizedChannel τ (cartanSignFlip c y) = some m := by
  let a := intSignFlip c (golayNumeratorLift (encode m))
  have ha_mem : a ∈ numerator :=
    intSignFlip_mem_numerator hc (golayNumeratorLift_encode_mem m)
  have hdist_flip : dist (cartanSignFlip c y) (leechVec a) ^ 2 ≤ τ := by
    rw [leechVec_intSignFlip]
    change dist (cartanSignFlip c y) (cartanSignFlip c (golayEmbed m)) ^ 2 ≤ τ
    rw [dist_cartanSignFlip]
    exact h_rad
  have hch := channel_drift_immunity hτ ha_mem (cartanSignFlip c y) hdist_flip
  have hmsg : extractMessage a = m := by
    change extractMessage (intSignFlip c (evenNumerator (encode m) 0)) = m
    rw [extractMessage_intSignFlip_even, extractMessageFromWord_encode]
  rwa [hmsg] at hch

end TranslationAndCartanEquivariance

end InfoGeometry.Canonical.LatticeChannel
