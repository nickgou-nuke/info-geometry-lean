/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import InfoGeometry.Combinatorics.GolayLookup

/-!
# Sextets in the extended binary Golay code

An empty radius-three lookup slot has exactly six leaders of weight four.
Their supports partition the 24 coordinates. Subtracting these leaders
from a received word gives the six distinct closest codewords.
-/

namespace InfoGeometry.Combinatorics.GolaySextets
open ExtendedBinaryGolay GolaySystematic GolayPuncture GolayLookup

def tetrads (s : Message) : Finset Word24 :=
  (Finset.univ.filter fun e : Word24 => hammingWeight e = 4).filter fun e => syndrome e = s

def support (e : Word24) : Finset (Fin 24) := Finset.univ.filter fun i => e i ≠ 0

theorem mem_tetrads {s : Message} {e : Word24} :
    e ∈ tetrads s ↔ hammingWeight e = 4 ∧ syndrome e = s := by
  rw [tetrads, Finset.mem_filter, Finset.mem_filter, and_iff_right (Finset.mem_univ e)]

/-- The distance between distinct leaders of one coset is at least eight. -/
theorem coset_distance {e f : Word24} (hne : e ≠ f) (hs : syndrome e = syndrome f) :
    8 ≤ hammingDist e f := by
  have hm : f - e ∈ codeSubmodule :=
    (zero_iff _).mp (by rw [syndrome_sub, hs, sub_self])
  rw [← weight_sub]
  exact minimumWeight_eq_eight_finite.1 _ ((mem_code_iff_mem_codeSubmodule _).mpr hm)
    (sub_ne_zero.mpr hne.symm)

theorem weight_four_slot {e : Word24} (he : hammingWeight e = 4) :
    syndrome e ∈ emptySlots := by
  apply (mem_empty _).mpr
  intro f hf h
  have hne : f ≠ e := by rintro rfl; omega
  have lo := coset_distance hne h
  have hi := hammingDist_triangle f 0 e
  rw [hammingDist_zero_right, hammingDist_zero_left] at hi
  change hammingDist f e ≤ hammingWeight f + hammingWeight e at hi
  rw [he] at hi
  omega

theorem disjoint_tetrads (s : Message) :
    (↑(tetrads s) : Set Word24).PairwiseDisjoint support := by
  intro e he f hf hne
  obtain ⟨hew, hes⟩ := mem_tetrads.mp he
  obtain ⟨hfw, hfs⟩ := mem_tetrads.mp hf
  have lo := coset_distance hne (hes.trans hfs.symm)
  have hi : hammingDist e f ≤ (support e ∪ support f).card := by
    apply Finset.card_le_card
    intro i hi
    have h : e i ≠ f i := (Finset.mem_filter.mp hi).2
    by_cases h₀ : e i = 0
    · exact Finset.mem_union_right _ (Finset.mem_filter.mpr
        ⟨Finset.mem_univ _, fun h₁ => h (h₀.trans h₁.symm)⟩)
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h₀⟩)
  change Disjoint (support e) (support f)
  apply Finset.card_union_eq_card_add_card.mp
  apply le_antisymm (Finset.card_union_le _ _)
  change hammingWeight e + hammingWeight f ≤ _
  rw [hew, hfw]
  exact lo.trans hi

theorem union_card (s : Message) :
    ((tetrads s).biUnion support).card = (tetrads s).card * 4 := by
  rw [Finset.card_biUnion (disjoint_tetrads s)]
  have four : ∀ e ∈ tetrads s, (support e).card = 4 :=
    fun _ he => (mem_tetrads.mp he).1
  rw [Finset.sum_congr rfl four, Finset.sum_const, nsmul_eq_mul, Nat.cast_id]

theorem at_most_six (s : Message) : (tetrads s).card ≤ 6 := by
  have h := Finset.card_le_univ ((tetrads s).biUnion support)
  rw [union_card, Fintype.card_fin] at h
  omega

theorem total_tetrads : (∑ s ∈ emptySlots, (tetrads s).card) = 10626 := by
  unfold tetrads
  rw [Finset.sum_card_fiberwise_eq_card_filter]
  rw [Finset.filter_true_of_mem]
  · rw [card_weight]
    decide
  · exact fun _ he => weight_four_slot (Finset.mem_filter.mp he).2

/-- All 1,771 empty slots attain their common upper bound. -/
theorem six_tetrads (s : Message) (hs : s ∈ emptySlots) : (tetrads s).card = 6 := by
  refine (at_most_six s).eq_or_lt.resolve_right fun hlt => ?_
  have strict : (∑ t ∈ emptySlots, (tetrads t).card) < ∑ _ ∈ emptySlots, 6 :=
    Finset.sum_lt_sum (fun t _ => at_most_six t) ⟨s, hs, hlt⟩
  rw [total_tetrads, Finset.sum_const, nsmul_eq_mul, empty_card] at strict
  exact (by decide : ¬ (10626 < 1771 * 6)) strict

theorem partition (s : Message) (hs : s ∈ emptySlots) :
    (tetrads s).biUnion support = Finset.univ := by
  apply Finset.eq_univ_of_card
  rw [union_card, six_tetrads s hs, Fintype.card_fin]

/-- Distinct nearest messages correspond bijectively to the six leaders. -/
theorem six_nearest (r : Word24) (hr : syndrome r ∈ emptySlots) :
    (Finset.univ.filter fun m : Message => hammingDist (encode m) r = 4).card = 6 := by
  rw [← six_tetrads _ hr]
  refine Finset.card_bij (fun m _ => r - encode m) ?_ ?_ ?_
  · intro m hm
    refine mem_tetrads.mpr ⟨(weight_sub _ _).trans (Finset.mem_filter.mp hm).2, ?_⟩
    rw [syndrome_sub, (zero_iff _).mpr (show encode m ∈ codeSubmodule from ⟨m, rfl⟩), sub_zero]
  · intro m _ n _ h
    apply encode_injective
    have he := congrArg (fun e => r - e) h
    simpa only [sub_sub_cancel] using he
  · intro e he
    obtain ⟨hw, hs⟩ := mem_tetrads.mp he
    have hc : r - e ∈ codeSubmodule := (zero_iff _).mp (by rw [syndrome_sub, hs, sub_self])
    obtain ⟨m, hm⟩ := hc
    change encode m = r - e at hm
    have h : r - encode m = e := by rw [hm, sub_sub_cancel]
    refine ⟨m, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, h⟩
    rw [← weight_sub, h, hw]

end InfoGeometry.Combinatorics.GolaySextets
