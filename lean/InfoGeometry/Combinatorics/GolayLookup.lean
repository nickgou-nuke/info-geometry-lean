/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import InfoGeometry.Combinatorics.GolayPuncture
import Mathlib.Tactic

/-!
# Syndrome Lookup Table, All-Input Decoder Equivalence, and Odd-Weight Miscorrection

Establishes the complete `4,096`-entry syndrome partition (`1 + 24 + 276 + 2024 + 1771`),
implements a computable radius-3 syndrome lookup decoder `lookupDecode` over the
`2,325` short-error patterns, proves all-input equivalence `lookup_eq_decode` with the
polynomial-basis decoder `decode`, and proves `miscorrect_odd`: every odd-weight error
of weight `> 3` (in particular every weight-5 and weight-7 error) causes a wrong
codeword decision under radius-3 correction.
-/

namespace InfoGeometry.Combinatorics.GolayLookup

open InfoGeometry.Combinatorics.ExtendedBinaryGolay
open InfoGeometry.Combinatorics.GolaySystematic
open InfoGeometry.Combinatorics.GolayPuncture
open scoped BigOperators

set_option autoImplicit false

/-- Single-bit error vector with `1` at coordinate `i`. -/
def singleBit (i : Fin 24) : Word24 :=
  Pi.single i 1

theorem support_singleBit (i : Fin 24) : support (singleBit i) = {i} := by
  ext j
  rw [mem_support_iff, Finset.mem_singleton]
  simp [singleBit, Pi.single_apply]

theorem hammingWeight_singleBit (i : Fin 24) : hammingWeight (singleBit i) = 1 := by
  rw [hammingWeight_eq_card_support, support_singleBit, Finset.card_singleton]

theorem sum_singleBit_support (w : Word24) :
    ∑ i ∈ support w, singleBit i = w := by
  ext j
  rw [Finset.sum_apply]
  by_cases hj : j ∈ support w
  · rw [Finset.sum_eq_single j]
    · have hwj : w j ≠ 0 := (mem_support_iff w j).mp hj
      have h01 : ∀ x : F₂, x = 0 ∨ x = 1 := by decide
      rcases h01 (w j) with hz | ho
      · exact (hwj hz).elim
      · simp [singleBit, ho]
    · intro i _ hij
      simp [singleBit, Pi.single_eq_of_ne hij.symm]
    · intro hnot
      exact (hnot hj).elim
  · rw [Finset.sum_eq_zero]
    · have hwj : w j = 0 := by
        by_contra hne
        exact hj ((mem_support_iff w j).mpr hne)
      exact hwj.symm
    · intro i hi
      have hij : j ≠ i := fun heq => hj (heq ▸ hi)
      simp [singleBit, Pi.single_eq_of_ne hij]

private def weight1List : List Word24 :=
  (List.finRange 24).map singleBit

private def weight2List : List Word24 :=
  (List.finRange 24).flatMap fun i =>
    ((List.finRange 24).filter fun j => i < j).map fun j =>
      singleBit i + singleBit j

private def weight3List : List Word24 :=
  (List.finRange 24).flatMap fun i =>
    ((List.finRange 24).filter fun j => i < j).flatMap fun j =>
      ((List.finRange 24).filter fun k => j < k).map fun k =>
        singleBit i + singleBit j + singleBit k

/-- Computable list of all `2,325` error patterns of Hamming weight `≤ 3`. -/
def shortErrorList : List Word24 :=
  [0] ++ weight1List ++ weight2List ++ weight3List

private theorem hammingWeight_zero : hammingWeight (0 : Word24) = 0 := by
  simp [hammingWeight]

private theorem two_distinct_ordered {a b : Fin 24} (hab : a ≠ b) :
    ∃ i j : Fin 24, i < j ∧ singleBit a + singleBit b = singleBit i + singleBit j := by
  rcases lt_trichotomy a b with h | rfl | h
  · exact ⟨a, b, h, rfl⟩
  · exact (hab rfl).elim
  · exact ⟨b, a, h, add_comm _ _⟩

private theorem three_distinct_ordered {a b c : Fin 24}
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    ∃ i j k : Fin 24, i < j ∧ j < k ∧
      singleBit a + singleBit b + singleBit c = singleBit i + singleBit j + singleBit k := by
  rcases lt_trichotomy a b with hab_lt | rfl | hba_lt
  · rcases lt_trichotomy b c with hbc_lt | rfl | hcb_lt
    · exact ⟨a, b, c, hab_lt, hbc_lt, rfl⟩
    · exact (hbc rfl).elim
    · rcases lt_trichotomy a c with hac_lt | rfl | hca_lt
      · refine ⟨a, c, b, hac_lt, hcb_lt, ?_⟩
        ac_rfl
      · exact (hac rfl).elim
      · refine ⟨c, a, b, hca_lt, hab_lt, ?_⟩
        ac_rfl
  · exact (hab rfl).elim
  · rcases lt_trichotomy a c with hac_lt | rfl | hca_lt
    · refine ⟨b, a, c, hba_lt, hac_lt, ?_⟩
      ac_rfl
    · exact (hac rfl).elim
    · rcases lt_trichotomy b c with hbc_lt | rfl | hcb_lt
      · refine ⟨b, c, a, hbc_lt, hca_lt, ?_⟩
        ac_rfl
      · exact (hbc rfl).elim
      · refine ⟨c, b, a, hcb_lt, hba_lt, ?_⟩
        ac_rfl

theorem mem_shortErrorList_iff (e : Word24) :
    e ∈ shortErrorList ↔ hammingWeight e ≤ 3 := by
  constructor
  · intro he
    simp only [shortErrorList, List.mem_append, List.mem_singleton] at he
    rcases he with ((rfl | h1) | h2) | h3
    · rw [hammingWeight_zero]; omega
    · simp only [weight1List, List.mem_map, List.mem_finRange, true_and] at h1
      rcases h1 with ⟨i, rfl⟩
      rw [hammingWeight_singleBit]
      omega
    · simp only [weight2List, List.mem_flatMap, List.mem_map, List.mem_filter,
        List.mem_finRange, true_and] at h2
      rcases h2 with ⟨i, j, _, rfl⟩
      have hle := hammingWeight_add_le (singleBit i) (singleBit j)
      rw [hammingWeight_singleBit, hammingWeight_singleBit] at hle
      omega
    · simp only [weight3List, List.mem_flatMap, List.mem_map, List.mem_filter,
        List.mem_finRange, true_and] at h3
      rcases h3 with ⟨i, j, _, k, _, rfl⟩
      have hle1 := hammingWeight_add_le (singleBit i + singleBit j) (singleBit k)
      have hle2 := hammingWeight_add_le (singleBit i) (singleBit j)
      rw [hammingWeight_singleBit] at hle1
      rw [hammingWeight_singleBit, hammingWeight_singleBit] at hle2
      omega
  · intro hwt
    have hcard : (support e).card ≤ 3 := hwt
    have hsum : e = ∑ x ∈ support e, singleBit x := (sum_singleBit_support e).symm
    have hcases : (support e).card = 0 ∨ (support e).card = 1 ∨
        (support e).card = 2 ∨ (support e).card = 3 := by omega
    simp only [shortErrorList, List.mem_append, List.mem_singleton]
    rcases hcases with h0 | h1 | h2 | h3
    · left; left; left
      rw [Finset.card_eq_zero.mp h0, Finset.sum_empty] at hsum
      exact hsum
    · left; left; right
      rcases Finset.card_eq_one.mp h1 with ⟨i, hi⟩
      rw [hi, Finset.sum_singleton] at hsum
      rw [hsum]
      exact List.mem_map.mpr ⟨i, List.mem_finRange i, rfl⟩
    · left; right
      rcases Finset.card_eq_two.mp h2 with ⟨a, b, hab, hi⟩
      rw [hi, Finset.sum_pair hab] at hsum
      rcases two_distinct_ordered hab with ⟨i, j, hij, heq⟩
      rw [hsum, heq]
      simp only [weight2List, List.mem_flatMap, List.mem_map, List.mem_filter,
        List.mem_finRange, decide_eq_true_eq, true_and]
      exact ⟨i, j, hij, rfl⟩
    · right
      rcases Finset.card_eq_three.mp h3 with ⟨a, b, c, hab, hac, hbc, hi⟩
      have ha_bc : a ∉ ({b, c} : Finset (Fin 24)) := by
        simp [hab, hac]
      rw [hi, Finset.sum_insert ha_bc, Finset.sum_pair hbc, ← add_assoc] at hsum
      rcases three_distinct_ordered hab hac hbc with ⟨i, j, k, hij, hjk, heq⟩
      rw [hsum, heq]
      simp only [weight3List, List.mem_flatMap, List.mem_map, List.mem_filter,
        List.mem_finRange, decide_eq_true_eq, true_and]
      exact ⟨i, j, hij, k, hjk, rfl⟩

/-- Computable syndrome lookup returning the unique weight `≤ 3` error pattern, or `none` on erasure. -/
def syndromeLookup (s : Message) : Option Word24 :=
  shortErrorList.find? fun e => decide (syndrome e = s)

theorem syndromeLookup_eq_some_iff (s : Message) (e : Word24) :
    syndromeLookup s = some e ↔ hammingWeight e ≤ 3 ∧ syndrome e = s := by
  constructor
  · intro h
    unfold syndromeLookup at h
    have hmem := List.mem_of_find?_eq_some h
    have hpred := List.find?_some h
    simp only [decide_eq_true_eq] at hpred
    exact ⟨(mem_shortErrorList_iff e).mp hmem, hpred⟩
  · rintro ⟨hwt, rfl⟩
    have hmem : e ∈ shortErrorList := (mem_shortErrorList_iff e).mpr hwt
    have hne : syndromeLookup (syndrome e) ≠ none := by
      unfold syndromeLookup
      intro hnone
      rw [List.find?_eq_none] at hnone
      have := hnone e hmem
      simp at this
    cases hres : syndromeLookup (syndrome e) with
    | none => exact (hne hres).elim
    | some e' =>
      have hmem' := List.mem_of_find?_eq_some hres
      have hpred' := List.find?_some hres
      simp only [decide_eq_true_eq] at hpred'
      have hwt' : hammingWeight e' ≤ 3 := (mem_shortErrorList_iff e').mp hmem'
      by_cases heq : e' = e
      · subst heq; rfl
      · exact (syndrome_inj_on_weight_le_three hwt' hwt heq hpred').elim

section SyndromeSets

/-- Set of 24-bit words of exact Hamming weight `k`. -/
def weightSet (k : ℕ) : Finset Word24 :=
  Finset.univ.filter fun e => hammingWeight e = k

/-- Set of 24-bit error patterns of Hamming weight at most `3`. -/
def shortErrors : Finset Word24 :=
  Finset.univ.filter fun e => hammingWeight e ≤ 3

open Classical in
/-- Syndromes of weight-`k` error patterns. -/
noncomputable def syndromeClass (k : ℕ) : Finset Message :=
  (weightSet k).image syndrome

/-- Syndromes uniquely assigned to radius-3 error patterns (`2,325` entries). -/
def shortSyndromes : Finset Message :=
  Finset.univ.filter fun s => ¬ syndromeLookup s = none

/-- Unassigned syndromes corresponding to erasure / 4-bit ambiguity (`1,771` entries). -/
def ambiguousSyndromes : Finset Message :=
  Finset.univ.filter fun s => syndromeLookup s = none

theorem card_weightSet (k : ℕ) : (weightSet k).card = Nat.choose 24 k :=
  card_words_of_weight k

theorem shortErrors_eq_biUnion :
    shortErrors = (Finset.range 4).biUnion weightSet := by
  ext e
  simp [shortErrors, weightSet, Nat.lt_succ_iff]

theorem card_shortErrors : shortErrors.card = 2325 := by
  rw [shortErrors_eq_biUnion, Finset.card_biUnion]
  · calc
      ∑ k ∈ Finset.range 4, (weightSet k).card
        = ∑ k ∈ Finset.range 4, Nat.choose 24 k := by
          refine Finset.sum_congr rfl fun k _ => card_weightSet k
      _ = 2325 := by
          simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add]
          decide
  · intro i _ j _ hij
    rw [Function.onFun, Finset.disjoint_left]
    intro e hei hej
    simp only [weightSet, Finset.mem_filter, Finset.mem_univ, true_and] at hei hej
    exact hij (hei.symm.trans hej)

theorem card_syndromeClass_le_three {k : ℕ} (hk : k ≤ 3) :
    (syndromeClass k).card = Nat.choose 24 k := by
  classical
  rw [syndromeClass, Finset.card_image_of_injOn]
  · exact card_weightSet k
  · intro e₁ he₁ e₂ he₂ hsyn
    by_contra hne
    simp only [weightSet, Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at he₁ he₂
    exact syndrome_inj_on_weight_le_three (he₁.symm ▸ hk) (he₂.symm ▸ hk) hne hsyn

theorem card_syndromeClass_zero : (syndromeClass 0).card = 1 := by
  rw [card_syndromeClass_le_three (by omega)]
  decide

theorem card_syndromeClass_one : (syndromeClass 1).card = 24 := by
  rw [card_syndromeClass_le_three (by omega)]
  decide

theorem card_syndromeClass_two : (syndromeClass 2).card = 276 := by
  rw [card_syndromeClass_le_three (by omega)]
  decide

theorem card_syndromeClass_three : (syndromeClass 3).card = 2024 := by
  rw [card_syndromeClass_le_three (by omega)]
  decide

theorem card_shortSyndromes : shortSyndromes.card = 2325 := by
  rw [← card_shortErrors]
  symm
  refine Finset.card_bij (fun e _ => syndrome e) ?_ ?_ ?_
  · intro e he
    have hwt : hammingWeight e ≤ 3 := (Finset.mem_filter.mp he).2
    have hsome := (syndromeLookup_eq_some_iff (syndrome e) e).mpr ⟨hwt, rfl⟩
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
    rw [hsome]
    simp
  · intro e₁ he₁ e₂ he₂ hsyn
    by_contra hne
    exact syndrome_inj_on_weight_le_three (Finset.mem_filter.mp he₁).2
      (Finset.mem_filter.mp he₂).2 hne hsyn
  · intro s hs
    have hne : syndromeLookup s ≠ none := (Finset.mem_filter.mp hs).2
    cases hres : syndromeLookup s with
    | none => exact (hne hres).elim
    | some e =>
      rcases (syndromeLookup_eq_some_iff s e).mp hres with ⟨hwt, hsyn⟩
      exact ⟨e, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hwt⟩, hsyn⟩

theorem card_ambiguousSyndromes : ambiguousSyndromes.card = 1771 := by
  let e : ambiguousSyndromes ⊕ shortSyndromes ≃ Message :=
    { toFun := fun x => match x with | Sum.inl a => a.1 | Sum.inr b => b.1
      invFun := fun s =>
        if h : syndromeLookup s = none then
          Sum.inl ⟨s, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩⟩
        else
          Sum.inr ⟨s, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩⟩
      left_inv := fun x => by
        rcases x with ⟨s, hs⟩ | ⟨s, hs⟩
        · have h : syndromeLookup s = none := (Finset.mem_filter.mp hs).2
          simp [h]
        · have h : ¬ syndromeLookup s = none := (Finset.mem_filter.mp hs).2
          simp [h]
      right_inv := fun s => by
        dsimp
        split_ifs <;> rfl }
  have hcard : ambiguousSyndromes.card + shortSyndromes.card = Fintype.card Message := by
    simpa [Fintype.card_sum, Fintype.card_coe] using Fintype.card_congr e
  have hmsg : Fintype.card Message = 4096 := by
    rw [Fintype.card_fun, ZMod.card, Fintype.card_fin]
    norm_num
  rw [card_shortSyndromes, hmsg] at hcard
  exact (Nat.eq_sub_of_add_eq hcard).trans (by norm_num)

theorem syndrome_partition_total :
    (syndromeClass 0).card + (syndromeClass 1).card + (syndromeClass 2).card +
      (syndromeClass 3).card + ambiguousSyndromes.card = 4096 := by
  rw [card_syndromeClass_zero, card_syndromeClass_one, card_syndromeClass_two,
    card_syndromeClass_three, card_ambiguousSyndromes]

end SyndromeSets

theorem syndromeLookup_eq_none_iff (s : Message) :
    syndromeLookup s = none ↔ s ∈ ambiguousSyndromes := by
  simp [ambiguousSyndromes]

theorem mem_ambiguousSyndromes_iff (s : Message) :
    s ∈ ambiguousSyndromes ↔ ∀ e : Word24, hammingWeight e ≤ 3 → syndrome e ≠ s := by
  rw [← syndromeLookup_eq_none_iff]
  constructor
  · intro hnone e hwt hsyn
    have hsome := (syndromeLookup_eq_some_iff s e).mpr ⟨hwt, hsyn⟩
    rw [hnone] at hsome
    cases hsome
  · intro hforall
    cases hres : syndromeLookup s with
    | none => rfl
    | some e =>
      exfalso
      rcases (syndromeLookup_eq_some_iff s e).mp hres with ⟨hwt, hsyn⟩
      exact hforall e hwt hsyn

/-- Computable systematic radius-3 Golay decoder. Returns `none` on the `1,771` ambiguous syndromes. -/
def lookupDecode (r : Word24) : Option Message :=
  (syndromeLookup (syndrome r)).map fun e => leftHalf (r + e)

/-- Reference polynomial-basis radius-3 Golay decoder. -/
noncomputable def decode (r : Word24) : Option Message :=
  if h : ∃ m : Message, hammingDist r (encode m) ≤ 3 then
    some (Classical.choose h)
  else
    none

theorem lookupDecode_eq_some_iff (r : Word24) (u : Message) :
    lookupDecode r = some u ↔ hammingDist r (sysEncode u) ≤ 3 := by
  constructor
  · intro h
    unfold lookupDecode at h
    cases hlu : syndromeLookup (syndrome r) with
    | none =>
      rw [hlu] at h
      cases h
    | some e =>
      rw [hlu] at h
      simp only [Option.map_some, Option.some.injEq] at h
      rcases (syndromeLookup_eq_some_iff (syndrome r) e).mp hlu with ⟨hwt, hsyn⟩
      have hker : syndrome (r + e) = 0 := by
        rw [syndrome_add, hsyn, word_add_self]
      have hmem : r + e ∈ codeSubmodule := (syndrome_eq_zero_iff (r + e)).mp hker
      rcases (mem_codeSubmodule_iff_exists_sysEncode (r + e)).mp hmem with ⟨u', hu'⟩
      have hu'_eq : u' = u := by
        rw [← h, ← hu', sysEncode_leftHalf]
      rw [hu'_eq] at hu'
      have he_eq : r + sysEncode u = e := by
        calc
          r + sysEncode u = r + (r + e) := by rw [hu']
          _ = e + (r + r) := by ac_rfl
          _ = e := by rw [word24_add_self, add_zero]
      change hammingWeight (r + sysEncode u) ≤ 3
      rw [he_eq]
      exact hwt
  · intro hdist
    let e := r + sysEncode u
    have hwt : hammingWeight e ≤ 3 := hdist
    have hsyn : syndrome e = syndrome r := by
      dsimp [e]
      rw [syndrome_add, syndrome_sysEncode, add_zero]
    have hlu : syndromeLookup (syndrome r) = some e :=
      (syndromeLookup_eq_some_iff (syndrome r) e).mpr ⟨hwt, hsyn⟩
    unfold lookupDecode
    rw [hlu]
    simp only [Option.map_some, Option.some.injEq]
    have hre : r + e = sysEncode u := by
      dsimp [e]
      calc
        r + (r + sysEncode u) = (r + r) + sysEncode u := by ac_rfl
        _ = sysEncode u := by rw [word24_add_self, zero_add]
    rw [hre, sysEncode_leftHalf]

theorem lookupDecode_correct (u : Message) (e : Word24) (he : hammingWeight e ≤ 3) :
    lookupDecode (sysEncode u + e) = some u := by
  rw [lookupDecode_eq_some_iff]
  change hammingWeight ((sysEncode u + e) + sysEncode u) ≤ 3
  have hsum : (sysEncode u + e) + sysEncode u = e := by
    calc
      (sysEncode u + e) + sysEncode u = e + (sysEncode u + sysEncode u) := by ac_rfl
      _ = e := by rw [word24_add_self, add_zero]
  rw [hsum]
  exact he

theorem lookupDecode_erasure_iff (r : Word24) :
    lookupDecode r = none ↔ syndrome r ∈ ambiguousSyndromes := by
  unfold lookupDecode
  rw [Option.map_eq_none_iff, syndromeLookup_eq_none_iff]

theorem lookup_eq_decode (r : Word24) :
    (lookupDecode r).map toPolyMsg = decode r := by
  unfold decode
  split_ifs with h
  · have hm : hammingDist r (encode (Classical.choose h)) ≤ 3 := Classical.choose_spec h
    rw [change_of_basis_encode] at hm
    have hlu := (lookupDecode_eq_some_iff r (toSysMsg (Classical.choose h))).mpr hm
    rw [hlu]
    simp [toPolyMsg_toSysMsg]
  · have hnone : lookupDecode r = none := by
      cases hlu : lookupDecode r with
      | none => rfl
      | some u =>
        exfalso
        apply h
        refine ⟨toPolyMsg u, ?_⟩
        rw [← change_of_basis_sysEncode u]
        exact (lookupDecode_eq_some_iff r u).mp hlu
    rw [hnone]
    rfl

theorem miscorrect_odd (u : Message) (e : Word24)
    (hodd : Odd (hammingWeight e)) (hgt : 3 < hammingWeight e) :
    ∃ u' : Message, u' ≠ u ∧ lookupDecode (sysEncode u + e) = some u' := by
  have heven_c : Even (hammingWeight (sysEncode u)) :=
    even_hammingWeight (sysEncode u) ((mem_code_iff_exists_sysEncode (sysEncode u)).mpr ⟨u, rfl⟩)
  have hodd_r : Odd (hammingWeight (sysEncode u + e)) := by
    have hmod := hammingWeight_add_parity (sysEncode u) e
    rcases hodd with ⟨k, hk⟩
    rcases heven_c with ⟨l, hl⟩
    have hmod1 : hammingWeight (sysEncode u + e) % 2 = 1 := by omega
    exact ⟨hammingWeight (sysEncode u + e) / 2, by omega⟩
  rcases exists_unique_weight_le_three_of_odd_weight hodd_r with ⟨c, ⟨hc, hdist⟩, _⟩
  rcases (mem_codeSubmodule_iff_exists_sysEncode c).mp hc with ⟨u', rfl⟩
  refine ⟨u', ?_, (lookupDecode_eq_some_iff (sysEncode u + e) u').mpr hdist⟩
  intro heq
  rw [heq] at hdist
  change hammingWeight ((sysEncode u + e) + sysEncode u) ≤ 3 at hdist
  have hsum : (sysEncode u + e) + sysEncode u = e := by
    calc
      (sysEncode u + e) + sysEncode u = e + (sysEncode u + sysEncode u) := by ac_rfl
      _ = e := by rw [word24_add_self, add_zero]
  rw [hsum] at hdist
  omega

theorem miscorrect_weight_five (u : Message) (e : Word24) (h5 : hammingWeight e = 5) :
    ∃ u' : Message, u' ≠ u ∧ lookupDecode (sysEncode u + e) = some u' :=
  miscorrect_odd u e ⟨2, by omega⟩ (by omega)

theorem miscorrect_weight_seven (u : Message) (e : Word24) (h7 : hammingWeight e = 7) :
    ∃ u' : Message, u' ≠ u ∧ lookupDecode (sysEncode u + e) = some u' :=
  miscorrect_odd u e ⟨3, by omega⟩ (by omega)

theorem even_weight_of_ambiguous {w : Word24} (hw : syndrome w ∈ ambiguousSyndromes) :
    Even (hammingWeight w) := by
  by_contra hnot
  have hodd : Odd (hammingWeight w) := Nat.not_even_iff_odd.mp hnot
  rcases exists_unique_weight_le_three_of_odd_weight hodd with ⟨c, ⟨hc, hdist⟩, _⟩
  rcases (mem_codeSubmodule_iff_exists_sysEncode c).mp hc with ⟨u, rfl⟩
  have hsome := (lookupDecode_eq_some_iff w u).mpr hdist
  have hnone := (lookupDecode_erasure_iff w).mpr hw
  rw [hsome] at hnone
  cases hnone

end InfoGeometry.Combinatorics.GolayLookup
