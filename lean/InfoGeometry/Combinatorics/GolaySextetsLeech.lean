/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/

import InfoGeometry.Combinatorics.GolaySextetDesign
import InfoGeometry.Canonical.Candidates.LeechFirstShellCount

/-!
# From a sextet to a signed Leech vector

Represent a signed support by two masks. The first marks nonzero entries,
the second marks the negative ones. In the integral numerator coordinates,
the permitted entries are 0, 2, and -2. The norm recovers the support size,
the mod-four residues recover the Golay word, and the glue condition recovers
the parity of the negative mask.
-/

set_option autoImplicit false

namespace InfoGeometry.Combinatorics.GolaySextets

open Finset
open InfoGeometry.Combinatorics.ExtendedBinaryGolay
open InfoGeometry.Combinatorics.GolayConstructionA
open InfoGeometry.Combinatorics.LeechLattice
open InfoGeometry.Combinatorics.LeechEvenIntegral
open InfoGeometry.Canonical.Candidates.LeechFirstShellCount

/-- Put a minus sign on the coordinates of N inside O. -/
def signed (O N : Mask) : IntegerWord24 :=
  evenNumerator (word O) (-wordLift (word N))

theorem signed_apply (O N : Mask) (i : Fin 24) :
    signed O N i = (if i ∈ O then 2 else 0) - (if i ∈ N then 4 else 0) := by
  by_cases ho : i ∈ O <;> by_cases hn : i ∈ N <;>
    norm_num [signed, evenNumerator, wordLift, word, bitLift, ho, hn]

theorem signed_norm {O N : Mask} (hn : N ⊆ O) :
    LeechLattice.normSqNumerator (signed O N) = 4 * (O.card : ℤ) := by
  have he : (O.card : ℤ) = ∑ i, wordLift (word O) i := by
    rw [sum_wordLift, word_weight]
  rw [LeechLattice.normSqNumerator, he, mul_sum]
  apply sum_congr rfl
  intro i _
  rw [signed_apply]
  by_cases hn' : i ∈ N
  · norm_num [hn', hn hn', wordLift, word, bitLift]
  · by_cases ho : i ∈ O <;> norm_num [hn', ho, wordLift, word, bitLift]

/-- The quotient and the binary residue of an even numerator are unique. -/
private theorem even_components {c d : Word24} {z w : IntegerWord24}
    (he : evenNumerator c z = evenNumerator d w) : c = d ∧ z = w := by
  have hbits (b : F₂) : bitLift b = 0 ∨ bitLift b = 1 := by
    by_cases hb : b = 0 <;> simp [bitLift, hb]
  have hc : c = d := by
    funext i
    have h := congrFun he i
    simp only [evenNumerator, wordLift] at h
    have heq : bitLift (c i) = bitLift (d i) := by
      have := hbits (c i)
      have := hbits (d i)
      omega
    rw [← bitLift_cast (c i), heq, bitLift_cast]
  refine ⟨hc, ?_⟩
  subst d
  funext i
  have h := congrFun he i
  simp only [evenNumerator] at h
  omega

private theorem neg_lift_even (N : Mask) :
    Even (coordinateSum (-wordLift (word N))) ↔ Even N.card := by
  have he : coordinateSum (-wordLift (word N)) = -coordinateSum (wordLift (word N)) := by
    simp [coordinateSum]
  rw [he, coordinateSum_wordLift, word_weight]
  simp

theorem signed_injective {O N P Q : Mask} (he : signed O N = signed P Q) :
    O = P ∧ N = Q := by
  obtain ⟨hc, hz⟩ := even_components he
  have heq := neg_injective hz
  refine ⟨word_injective hc, word_injective ?_⟩
  funext i
  have h : bitLift (word N i) = bitLift (word Q i) := congrFun heq i
  rw [← bitLift_cast (word N i), h, bitLift_cast]

/-- This includes the glue condition. Coordinates alone allow odd sign parity. -/
theorem signed_mem (O N : Mask) :
    signed O N ∈ constructionBNumerator ↔ word O ∈ codeSubmodule ∧ Even N.card := by
  rw [← numerator_iff_constructionBNumerator, ← neg_lift_even]
  constructor
  · rintro (⟨c, hc, z, hz, he⟩ | ⟨c, _, z, _, he⟩)
    · obtain ⟨hc', hz'⟩ := even_components he
      exact ⟨hc'.symm ▸ hc, hz'.symm ▸ hz⟩
    · have h := congrFun he 0
      simp only [signed, evenNumerator, oddNumerator] at h
      omega
  · exact fun ⟨hc, hz⟩ => evenNumerator_mem hc hz

/-- Exact Type II criterion for the repository's real Construction B shell. -/
theorem signed_shell_iff {O N : Mask} (hn : N ⊆ O) :
    scaledRealization (signed O N) ∈ constructionBNormFourShell ↔
      O ∈ octadMasks ∧ Even N.card := by
  have hm : scaledRealization (signed O N) ∈ constructionBLeechLattice ↔
      signed O N ∈ constructionBNumerator := by
    constructor
    · rintro ⟨a, ha, he⟩
      exact scaledRealization_injective he ▸ ha
    · exact fun h => ⟨_, h, rfl⟩
  simp only [constructionBNormFourShell, Set.mem_ofPred_eq, hm, signed_mem,
    scaledRealization_normSq, signed_norm hn, Int.cast_mul, Int.cast_ofNat, Int.cast_natCast,
    octad_iff]
  have he : (4 * (O.card : ℝ)) / 8 = 4 ↔ O.card = 8 := by
    constructor
    · intro h
      have hc : (O.card : ℝ) = 8 := by linarith
      exact_mod_cast hc
    · intro h
      rw [h]
      norm_num
  rw [he]
  tauto

/-- Five prescribed nonzero coordinates force one support. On that support
the admissible sign choices are exactly the even ones. -/
theorem five_points_shell (F : Mask) (hf : F.card = 5) :
    ∃! O : Mask, F ⊆ O ∧ ∀ N : Mask, N ⊆ O →
      (scaledRealization (signed O N) ∈ constructionBNormFourShell ↔ Even N.card) := by
  obtain ⟨O, ⟨ho, hfo⟩, hu⟩ := steiner F hf
  refine ⟨O, ⟨hfo, fun N hn => ?_⟩, ?_⟩
  · rw [signed_shell_iff hn, and_iff_right ho]
  · rintro P ⟨hfp, hp⟩
    have h := (hp ∅ (empty_subset _)).mpr (by simp)
    exact hu P ⟨((signed_shell_iff (empty_subset _)).mp h).1, hfp⟩

/-- Each sign mask is counted once by its number of negative entries. -/
def signMasks (O : Mask) : Finset Mask := O.powerset.filter fun N => Even N.card

@[simp] theorem mem_signMasks {O N : Mask} : N ∈ signMasks O ↔ N ⊆ O ∧ Even N.card := by
  simp [signMasks]

theorem card_signMasks {O : Mask} (ho : O.card = 8) : (signMasks O).card = 128 := by
  let sizes : Finset ℕ := {0, 2, 4, 6, 8}
  have hu : signMasks O = sizes.biUnion (fun k => O.powersetCard k) := by
    ext N
    rw [mem_signMasks, mem_biUnion]
    constructor
    · rintro ⟨hn, he⟩
      have := card_le_card hn
      rw [Nat.even_iff] at he
      refine ⟨N.card, ?_, mem_powersetCard.mpr ⟨hn, rfl⟩⟩
      simp only [sizes, mem_insert, mem_singleton]
      omega
    · rintro ⟨k, hk, h⟩
      obtain ⟨hn, he⟩ := mem_powersetCard.mp h
      refine ⟨hn, ?_⟩
      simp only [sizes, mem_insert, mem_singleton] at hk
      rw [Nat.even_iff]
      omega
  have hd : (↑sizes : Set ℕ).PairwiseDisjoint (fun k => O.powersetCard k) := by
    intro i _ j _ h
    exact disjoint_left.mpr fun _ hi hj =>
      h ((mem_powersetCard.mp hi).2.symm.trans (mem_powersetCard.mp hj).2)
  rw [hu, card_biUnion hd]
  simp only [card_powersetCard, ho]
  norm_num [sizes, Nat.choose]

/-- Distinct signed Type II numerators produced by the syndrome construction. -/
def family (O : Mask) := (signMasks O).image (signed O)

def typeII : Set IntegerWord24 :=
  {a | ∃ O ∈ octadMasks, ∃ N ∈ signMasks O, signed O N = a}

/-- Count all negative masks without identifying two distinct signed vectors. -/
theorem family_card {O : Mask} (ho : O ∈ octadMasks) : (family O).card = 128 := by
  have hi : Function.Injective (signed O) := fun _ _ h => (signed_injective h).2
  rw [family, card_image_of_injective _ hi, card_signMasks (octad_iff.mp ho).1]

/-- The signed octad vectors whose support contains a prescribed five-set.
The support is determined, but the 128 admissible sign assignments remain. -/
theorem five_points_count (F : Mask) (hf : F.card = 5) :
    (((octadMasks).filter (F ⊆ ·)).biUnion family).card = 128 := by
  obtain ⟨O, ⟨ho, hfo⟩, hu⟩ := steiner F hf
  have he : (octadMasks).filter (F ⊆ ·) = {O} := by
    ext P
    rw [mem_filter, mem_singleton]
    exact ⟨hu P, fun e => e.symm ▸ And.intro ho hfo⟩
  rw [he, singleton_biUnion, family_card ho]

theorem typeII_card : typeII.ncard = 97152 := by
  have he : typeII = (↑((octadMasks).biUnion family) : Set IntegerWord24) := by
    ext a
    simp only [typeII, Set.mem_ofPred_eq, mem_coe, mem_biUnion, family, mem_image]
  have hd : (↑(octadMasks) : Set Mask).PairwiseDisjoint family := by
    intro O _ P _ h
    apply disjoint_left.mpr
    intro a ha hb
    obtain ⟨N, _, hn⟩ := mem_image.mp ha
    obtain ⟨Q, _, hq⟩ := mem_image.mp hb
    exact h (signed_injective (hn.trans hq.symm)).1
  have hc : ∀ O ∈ octadMasks, (family O).card = 128 := fun _ => family_card
  rw [he, Set.ncard_coe_finset, card_biUnion hd, sum_const_nat hc, golay_octad_count]

theorem typeII_shell {a : IntegerWord24} (ha : a ∈ typeII) :
    scaledRealization a ∈ constructionBNormFourShell := by
  obtain ⟨O, ho, N, hn, rfl⟩ := ha
  obtain ⟨hs, he⟩ := mem_signMasks.mp hn
  exact (signed_shell_iff hs).mpr ⟨ho, he⟩

theorem typeII_scaled_count : (scaledRealization '' typeII).ncard = 97152 := by
  rw [Set.ncard_image_of_injective _ scaledRealization_injective, typeII_card]

/-- Recognition from integral coordinates alone. This also proves that no
vectors of this shape are missing from the counted family. -/
theorem typeII_iff (a : IntegerWord24) :
    a ∈ typeII ↔ scaledRealization a ∈ constructionBNormFourShell ∧
      ∀ i, a i = 0 ∨ a i = 2 ∨ a i = -2 := by
  constructor
  · intro ha
    refine ⟨typeII_shell ha, ?_⟩
    obtain ⟨O, _, N, hn, rfl⟩ := ha
    have hs := (mem_signMasks.mp hn).1
    intro i
    rw [signed_apply]
    by_cases hi : i ∈ N
    · norm_num [hi, hs hi]
    · by_cases ho : i ∈ O <;> norm_num [hi, ho]
  · rintro ⟨ha, h⟩
    let O : Mask := univ.filter fun i => a i ≠ 0
    let N : Mask := univ.filter fun i => a i = -2
    have hs : N ⊆ O := by
      intro i hi
      have he := (mem_filter.mp hi).2
      simp [O, he]
    have he : signed O N = a := by
      funext i
      rw [signed_apply]
      rcases h i with hi | hi | hi <;> norm_num [O, N, hi]
    have hm := (signed_shell_iff hs).mp (by rw [he]; exact ha)
    exact ⟨O, hm.1, N, mem_signMasks.mpr ⟨hs, hm.2⟩, he⟩

end InfoGeometry.Combinatorics.GolaySextets
