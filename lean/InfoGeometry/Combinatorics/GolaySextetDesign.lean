/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/

import InfoGeometry.Combinatorics.GolayOctads

/-!
# From systematic syndrome slots to the Golay design

Transfer the existing tetrads and weight-eight layer to finite coordinate masks.
A point outside a given tetrad picks its unique partner in the sextet. This
constructs the octad through any five points. The same disjointness resolves
a radius-four decoding tie when one changed position is known.
-/

set_option autoImplicit false

namespace InfoGeometry.Combinatorics.GolaySextets

open Finset ExtendedBinaryGolay GolaySystematic GolayLookup

abbrev Mask := Finset (Fin 24)

/-- The binary indicator of an error support in the 24 coordinates. -/
def word (A : Mask) : Word24 := fun i => if i ∈ A then 1 else 0

theorem word_support (A : Mask) :
    support (word A) = A := by
  ext i
  by_cases hi : i ∈ A <;> simp [support, word, hi]

theorem word_weight (A : Mask) : hammingWeight (word A) = A.card :=
  congrArg Finset.card (word_support A)

theorem word_injective : Function.Injective word := by
  intro A B h
  exact (word_support A).symm.trans (by rw [h, word_support])

theorem support_word (e : Word24) : word (support e) = e := by
  funext i
  have hb : ∀ x : F₂, x = 0 ∨ x = 1 := by decide
  rcases hb (e i) with h | h <;> simp [word, support, h]

theorem support_injective : Function.Injective support :=
  Function.LeftInverse.injective (show Function.LeftInverse word support from support_word)

private theorem mask_iff {D : Finset Word24} {A : Mask} :
    A ∈ D.image support ↔ word A ∈ D := by
  rw [mem_image]
  constructor
  · rintro ⟨e, he, rfl⟩
    rwa [support_word]
  · exact fun h => ⟨word A, h, word_support A⟩

/-- In characteristic two, the difference records precisely the changed bits. -/
theorem word_sub (A B : Mask) :
    word A - word B = word ((A \ B) ∪ (B \ A)) := by
  funext i
  have hneg : -(1 : F₂) = 1 := by decide
  by_cases ha : i ∈ A <;> by_cases hb : i ∈ B <;> simp [word, ha, hb, hneg]

theorem mask_cancel {A B : Mask} (hd : Disjoint A B) :
    word (A ∪ B) ∈ codeSubmodule ↔ syndrome (word A) = syndrome (word B) := by
  have hu := word_sub A B
  rw [sdiff_eq_self_of_disjoint hd, sdiff_eq_self_of_disjoint hd.symm] at hu
  rw [← hu, ← zero_iff, syndrome_sub, sub_eq_zero]

def tetradMasks (s : Message) : Finset Mask := (tetrads s).image support

theorem mem_tetradMasks {s : Message} {A : Mask} :
    A ∈ tetradMasks s ↔ A.card = 4 ∧ syndrome (word A) = s := by
  rw [tetradMasks, mask_iff, mem_tetrads, word_weight]

theorem disjoint_masks (s : Message) :
    (↑(tetradMasks s) : Set Mask).PairwiseDisjoint id := by
  intro A ha B hb hne
  have hd : Disjoint (support (word A)) (support (word B)) :=
    disjoint_tetrads s (mask_iff.mp ha) (mask_iff.mp hb) (word_injective.ne hne)
  rw [word_support, word_support] at hd
  exact hd

private theorem cover_image (D : Finset Word24) (hc : D.biUnion support = univ) :
    (D.image support).biUnion id = univ := by
  apply eq_univ_iff_forall.mpr
  intro p
  have hm : p ∈ D.biUnion support := by rw [hc]; exact mem_univ p
  obtain ⟨e, he, hp⟩ := mem_biUnion.mp hm
  exact mem_biUnion.mpr ⟨support e, mem_image.mpr ⟨e, he, rfl⟩, hp⟩

theorem mask_partition {s : Message} (hs : s ∈ emptySlots) :
    (tetradMasks s).biUnion id = univ :=
  cover_image _ (GolaySextets.partition s hs)

def octadMasks : Finset Mask := (GolayOctads.layer 8).image support

theorem octad_iff {O : Mask} :
    O ∈ octadMasks ↔ O.card = 8 ∧ word O ∈ codeSubmodule := by
  rw [octadMasks, mask_iff, GolayOctads.layer, mem_filter, mem_code_iff_mem_codeSubmodule,
    word_weight, and_comm]

theorem golay_octad_count : octadMasks.card = 759 := by
  rw [octadMasks, card_image_of_injective _ support_injective, GolayOctads.octads]

theorem union_octad {s : Message} {A B : Mask} (ha : A ∈ tetradMasks s)
    (hb : B ∈ tetradMasks s) (hne : A ≠ B) : A ∪ B ∈ octadMasks := by
  have hd : Disjoint A B := disjoint_masks s ha hb hne
  obtain ⟨hA, ea⟩ := mem_tetradMasks.mp ha
  obtain ⟨hB, eb⟩ := mem_tetradMasks.mp hb
  apply octad_iff.mpr
  exact ⟨by rw [card_union_of_disjoint hd, hA, hB], (mask_cancel hd).mpr (ea.trans eb.symm)⟩

/-- An octad through a fixed tetrad corresponds to a partner in its sextet. -/
theorem partner_iff {A O : Mask} (ha : A.card = 4) (hsub : A ⊆ O) :
    O ∈ octadMasks ↔ O \ A ∈ tetradMasks (syndrome (word A)) := by
  have hd : Disjoint A (O \ A) := disjoint_sdiff
  have he := mask_cancel hd
  rw [union_sdiff_of_subset hsub] at he
  rw [octad_iff, mem_tetradMasks, card_sdiff_of_subset hsub, he,
    eq_comm (a := syndrome (word A))]
  have := card_le_card hsub
  exact and_congr (by omega) Iff.rfl

private theorem unique_block {A : Mask} {p : Fin 24} {D : Finset Mask}
    (hp : p ∉ A) (hd : (↑D : Set Mask).PairwiseDisjoint id) (hc : D.biUnion id = univ) :
    ∃! B, B ∈ D ∧ B ≠ A ∧ p ∈ B := by
  have hm : p ∈ D.biUnion id := by rw [hc]; exact mem_univ p
  obtain ⟨B, hb, hpb⟩ := mem_biUnion.mp hm
  change p ∈ B at hpb
  refine ⟨B, ⟨hb, fun e => hp (e ▸ hpb), hpb⟩, ?_⟩
  intro C hc
  by_contra hne
  have hd : Disjoint C B := hd hc.1 hb hne
  exact disjoint_left.mp hd hc.2.2 hpb

/-- A fifth point outside a tetrad identifies its unique partner. -/
theorem select_partner {A : Mask} (ha : A.card = 4)
    {p : Fin 24} (hp : p ∉ A) :
    ∃! B, B ∈ tetradMasks (syndrome (word A)) ∧ B ≠ A ∧ p ∈ B := by
  exact unique_block hp (disjoint_masks _) (mask_partition (weight_four_slot ((word_weight A).trans ha)))

/-- Every five-set lies in exactly one octad, obtained from a sextet. -/
theorem steiner (F : Mask) (hf : F.card = 5) :
    ∃! O, O ∈ octadMasks ∧ F ⊆ O := by
  obtain ⟨p, hp⟩ := card_pos.mp (show 0 < F.card by omega)
  let A := F.erase p
  have ha : A.card = 4 := by
    unfold A
    rw [card_erase_of_mem hp, hf]
  have hpA : p ∉ A := notMem_erase _ _
  obtain ⟨B, ⟨hb, hne, hpB⟩, hu⟩ := select_partner ha hpA
  have hA : A ∈ tetradMasks (syndrome (word A)) := mem_tetradMasks.mpr ⟨ha, rfl⟩
  refine ⟨A ∪ B, ⟨union_octad hA hb hne.symm, ?_⟩, ?_⟩
  · intro x hx
    by_cases he : x = p
    · exact mem_union_right _ (he.symm ▸ hpB)
    · exact mem_union_left _ (mem_erase.mpr ⟨he, hx⟩)
  · rintro O ⟨ho, hfo⟩
    have hao : A ⊆ O := (erase_subset _ _).trans hfo
    have hpo : p ∈ O \ A := mem_sdiff.mpr ⟨hfo hp, hpA⟩
    have he := hu (O \ A) ⟨(partner_iff ha hao).mp ho, fun e => hpA (e ▸ hpo), hpo⟩
    rw [← he, union_sdiff_of_subset hao]

private theorem count_flags {s t : Finset Mask} {m n : ℕ} (r : Mask → Mask → Prop)
    [∀ a b, Decidable (r a b)] (hm : ∀ a ∈ s, (t.filter (r a)).card = m)
    (hn : ∀ b ∈ t, (s.filter (fun a => r a b)).card = n) :
    s.card * m = t.card * n := by
  rw [← sum_const_nat hm, ← sum_const_nat hn]
  simp only [card_eq_sum_ones, sum_filter]
  rw [sum_comm]

/-- Count flags `S ⊆ F ⊆ O` with `F` a five-set and `O` an octad.
Each octad through `S` admits the same number of flags, and each
five-set through `S` extends to exactly one flag. -/
theorem octad_incidence (S : Mask) (hS : S.card ≤ 5) :
    (octadMasks.filter (S ⊆ ·)).card * Nat.choose (8 - S.card) (5 - S.card) =
      Nat.choose (24 - S.card) (5 - S.card) := by
  let B := octadMasks.filter (S ⊆ ·)
  let T := ((Finset.univ : Mask).powersetCard 5).filter (S ⊆ ·)
  have hcount : B.card * Nat.choose (8 - S.card) (5 - S.card) = T.card * 1 := by
    refine count_flags (fun O F : Mask => F ⊆ O) ?_ ?_
    · intro O hOB
      obtain ⟨hO, hSO⟩ := Finset.mem_filter.mp hOB
      change (T.filter (fun F => F ⊆ O)).card = _
      have he : T.filter (fun F => F ⊆ O) = (O.powersetCard 5).filter (S ⊆ ·) := by
        ext F
        simp only [T, Finset.mem_filter, Finset.mem_powersetCard]
        exact ⟨fun ⟨⟨⟨_, hc⟩, hs⟩, ho⟩ => ⟨⟨ho, hc⟩, hs⟩,
          fun ⟨⟨ho, hc⟩, hs⟩ => ⟨⟨⟨Finset.subset_univ _, hc⟩, hs⟩, ho⟩⟩
      rw [he, Finset.card_filter_powersetCard_subset S O 5 hSO hS, (octad_iff.mp hO).1]
    · intro F hFT
      obtain ⟨hF, hSF⟩ := Finset.mem_filter.mp hFT
      obtain ⟨O, ⟨hO, hFO⟩, hu⟩ := steiner F (Finset.mem_powersetCard.mp hF).2
      change (B.filter (fun P => F ⊆ P)).card = 1
      apply Finset.card_eq_one_iff_existsUnique.mpr
      simp only [B, Finset.mem_filter]
      exact ⟨O, ⟨⟨hO, hSF.trans hFO⟩, hFO⟩, fun P hp => hu P ⟨hp.1.1, hp.2⟩⟩
  have ht : T.card = Nat.choose (24 - S.card) (5 - S.card) := by
    dsimp only [T]
    rw [Finset.card_filter_powersetCard_subset S Finset.univ 5 (Finset.subset_univ _) hS,
      Finset.card_univ, Fintype.card_fin]
  rw [ht, mul_one] at hcount
  exact hcount

private theorem count_octads_through (S : Mask) (hS : S.card ≤ 5) (n : ℕ)
    (he : Nat.choose (24 - S.card) (5 - S.card) =
      n * Nat.choose (8 - S.card) (5 - S.card)) :
    (octadMasks.filter (S ⊆ ·)).card = n :=
  Nat.eq_of_mul_eq_mul_right (Nat.choose_pos (Nat.sub_le_sub_right (by decide : 5 ≤ 8) S.card))
    ((octad_incidence S hS).trans he)

theorem count_octads_through_point (S : Mask) (hc : S.card = 1) :
    (octadMasks.filter (S ⊆ ·)).card = 253 := by
  apply count_octads_through S (by omega)
  simp only [hc, Nat.choose_eq_descFactorial_div_factorial]
  decide

theorem count_octads_through_pair (S : Mask) (hc : S.card = 2) :
    (octadMasks.filter (S ⊆ ·)).card = 77 := by
  apply count_octads_through S (by omega)
  simp only [hc, Nat.choose_eq_descFactorial_div_factorial]
  decide

theorem count_octads_through_triple (S : Mask) (hc : S.card = 3) :
    (octadMasks.filter (S ⊆ ·)).card = 21 := by
  apply count_octads_through S (by omega)
  simp only [hc, Nat.choose_eq_descFactorial_div_factorial]
  decide

theorem count_octads_through_tetrad (S : Mask) (hc : S.card = 4) :
    (octadMasks.filter (S ⊆ ·)).card = 5 := by
  apply count_octads_through S (by omega)
  simp only [hc, Nat.choose_eq_descFactorial_div_factorial]
  decide

/-- All error masks of weight at most four compatible with the received syndrome. -/
def corrections (w : Word24) : Finset Mask :=
  (bucket (syndrome w) ∪ tetrads (syndrome w)).image support

theorem correction_test {w : Word24} {A : Mask} :
    A ∈ corrections w ↔ A.card ≤ 4 ∧ syndrome (word A) = syndrome w := by
  rw [corrections, mask_iff, mem_union, bucket_spec, mem_tetrads, word_weight]
  constructor
  · rintro (⟨ha, he⟩ | ⟨ha, he⟩) <;> exact ⟨by omega, he⟩
  · rintro ⟨ha, he⟩
    rcases ha.eq_or_lt with h | h
    · exact Or.inr ⟨h, he⟩
    · exact Or.inl ⟨by omega, he⟩

/-- The correction list is sound and complete in the closed radius-four ball. -/
theorem mem_corrections {w : Word24} {A : Mask} :
    A ∈ corrections w ↔ A.card ≤ 4 ∧ w - word A ∈ codeSubmodule := by
  rw [correction_test, ← zero_iff, syndrome_sub, sub_eq_zero]
  exact and_congr Iff.rfl eq_comm

theorem light_correction {w : Word24} {A : Mask} (ha : A.card ≤ 3)
    (hc : w - word A ∈ codeSubmodule) : corrections w = {A} := by
  have hm : A ∈ corrections w := mem_corrections.mpr ⟨by omega, hc⟩
  ext B
  rw [mem_singleton]
  refine ⟨fun hb => ?_, fun h => h.symm ▸ hm⟩
  have hA := (correction_test.mp hm).2
  obtain ⟨hB, hs⟩ := correction_test.mp hb
  rcases hB.eq_or_lt with h4 | hl
  · have hr := weight_four_slot ((word_weight B).trans h4)
    exact ((mem_empty _).mp hr (word A) (by rwa [word_weight]) (hA.trans hs.symm)).elim
  · exact word_injective (syndrome_unique (by rw [word_weight]; omega)
      (by rwa [word_weight]) (hs.trans hA.symm))

theorem flagged_corrections {w : Word24} (hr : syndrome w ∈ emptySlots) :
    corrections w = tetradMasks (syndrome w) := by
  ext B
  rw [correction_test, mem_tetradMasks]
  refine ⟨fun ⟨hb, eb⟩ => ⟨?_, eb⟩, fun ⟨hb, eb⟩ => ⟨hb.le, eb⟩⟩
  by_contra hn
  exact (mem_empty _).mp hr (word B) (by rw [word_weight]; omega) eb

theorem weight_four_corrections {w : Word24} {A : Mask} (ha : A.card = 4)
    (hc : w - word A ∈ codeSubmodule) :
    corrections w = tetradMasks (syndrome w) ∧ (corrections w).card = 6 ∧
    (↑(corrections w) : Set Mask).PairwiseDisjoint id ∧ (corrections w).biUnion id = univ := by
  have he := (correction_test.mp (mem_corrections.mpr ⟨ha.le, hc⟩)).2
  have hr : syndrome w ∈ emptySlots := he ▸ weight_four_slot ((word_weight A).trans ha)
  rw [flagged_corrections hr]
  refine ⟨rfl, ?_, disjoint_masks _, mask_partition hr⟩
  rw [tetradMasks, card_image_of_injective _ support_injective, six_tetrads _ hr]

/-- Every word has one or six possible corrections within radius four. -/
theorem one_or_six (w : Word24) : (corrections w).card = 1 ∨ (corrections w).card = 6 := by
  cases hl : leader (syndrome w) with
  | none =>
    have hr := (erasure_iff _).mp hl
    right
    rw [flagged_corrections hr, tetradMasks, card_image_of_injective _ support_injective,
      six_tetrads _ hr]
  | some e =>
    obtain ⟨hw, he⟩ := (leader_spec _ _).mp hl
    have hs : (support e).card ≤ 3 := hw
    have hc : w - word (support e) ∈ codeSubmodule := by
      rw [support_word, ← zero_iff, syndrome_sub, he, sub_self]
    left
    rw [light_correction hs hc, card_singleton]

/-- A trusted error location breaks the six-way tie. The location must be
known to have changed. An erasure flag alone need not certify a flip. -/
theorem known_flip {w : Word24} {A : Mask} (ha : A.card = 4)
    (hc : w - word A ∈ codeSubmodule) {p : Fin 24} (hp : p ∈ A) :
    ((corrections w).filter fun B => p ∈ B) = {A} := by
  have hm : A ∈ corrections w := mem_corrections.mpr ⟨ha.le, hc⟩
  have hd := (weight_four_corrections ha hc).2.2.1
  ext B
  rw [mem_filter, mem_singleton]
  constructor
  · rintro ⟨hb, hpb⟩
    by_contra hne
    have hdisj : Disjoint B A := hd hb hm hne
    exact disjoint_left.mp hdisj hpb hp
  · rintro rfl
    exact ⟨hm, hp⟩

/-- The other corrections are obtained by switching across octads.
This equivalence uses the received word only through its known correction. -/
theorem other_correction_iff {w : Word24} {A B : Mask} (ha : A.card = 4)
    (hc : w - word A ∈ codeSubmodule) (hne : A ≠ B) :
    B ∈ corrections w ↔ Disjoint A B ∧ A ∪ B ∈ octadMasks := by
  have hm : A ∈ corrections w := mem_corrections.mpr ⟨ha.le, hc⟩
  have he := (correction_test.mp hm).2
  have ht := (weight_four_corrections ha hc).1
  rw [ht] at hm ⊢
  constructor
  · intro hb
    exact ⟨disjoint_masks _ hm hb hne, union_octad hm hb hne⟩
  · rintro ⟨hd, ho⟩
    obtain ⟨h8, h0⟩ := octad_iff.mp ho
    rw [card_union_of_disjoint hd] at h8
    exact mem_tetradMasks.mpr
      ⟨by omega, ((mask_cancel hd).mp h0).symm.trans he⟩

end InfoGeometry.Combinatorics.GolaySextets
