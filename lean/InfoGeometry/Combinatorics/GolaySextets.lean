/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import InfoGeometry.Combinatorics.GolayLookup
import Mathlib.Tactic

/-!
# Golay Sextet Structure and Exact Radius-4 Bounded List Decoder

Proves that every one of the `1,771` ambiguous syndromes has exactly `6` weight-`4`
representatives (`tetradSet`), whose supports are pairwise disjoint and partition
`Fin 24` (`6 × 4 = 24`), yielding `6` competing nearest codewords at distance `4`.

Also formalizes the exact bounded radius-4 list decoder `corrections w`:
- `one_or_six`: `|(corrections w)| = 1` or `|(corrections w)| = 6` for every `w : Word24`.
- `known_flip`: knowing one flipped coordinate `p ∈ A` in a 4-bit error uniquely
  isolates `A` from the 6-element sextet.
-/

namespace InfoGeometry.Combinatorics.GolaySextets

open InfoGeometry.Combinatorics.ExtendedBinaryGolay
open InfoGeometry.Combinatorics.GolaySystematic
open InfoGeometry.Combinatorics.GolayPuncture
open InfoGeometry.Combinatorics.GolayLookup
open scoped BigOperators

set_option autoImplicit false

/-- Weight-4 coset representatives (tetrads) with syndrome `s`. -/
def tetradSet (s : Message) : Finset Word24 :=
  ((Finset.powersetCard 4 (Finset.univ : Finset (Fin 24))).image indicator).filter
    fun e => syndrome e = s

theorem mem_tetradSet_iff (s : Message) (e : Word24) :
    e ∈ tetradSet s ↔ hammingWeight e = 4 ∧ syndrome e = s := by
  simp only [tetradSet, Finset.mem_filter, Finset.mem_image, Finset.mem_powersetCard,
    Finset.subset_univ, true_and]
  constructor
  · rintro ⟨⟨A, hA, rfl⟩, hsyn⟩
    exact ⟨by rw [hammingWeight_indicator, hA], hsyn⟩
  · rintro ⟨hwt, hsyn⟩
    exact ⟨⟨support e, hwt, indicator_support e⟩, hsyn⟩

theorem tetradSet_disjoint {s : Message} {e₁ e₂ : Word24}
    (h1 : e₁ ∈ tetradSet s) (h2 : e₂ ∈ tetradSet s) (hne : e₁ ≠ e₂) :
    Disjoint (support e₁) (support e₂) := by
  rcases (mem_tetradSet_iff s e₁).mp h1 with ⟨hw1, hs1⟩
  rcases (mem_tetradSet_iff s e₂).mp h2 with ⟨hw2, hs2⟩
  have hker : syndrome (e₁ + e₂) = 0 := by
    rw [syndrome_add, hs1, hs2, word_add_self]
  have hmem : e₁ + e₂ ∈ codeSubmodule := (syndrome_eq_zero_iff (e₁ + e₂)).mp hker
  have hdiff_ne : e₁ + e₂ ≠ 0 := by
    intro h0
    apply hne
    have := congrArg (fun x => x + e₂) h0
    simpa [add_assoc, word24_add_self] using this
  rcases hmem with ⟨m, hm⟩
  change encode m = e₁ + e₂ at hm
  have h8 : 8 ≤ hammingWeight (e₁ + e₂) := by
    rw [← hm]
    exact minimumWeight_encode_finite m (by rw [hm]; exact hdiff_ne)
  have hinter := hammingWeight_add_twice_inter e₁ e₂
  rw [hw1, hw2] at hinter
  have hinter_zero : (support e₁ ∩ support e₂).card = 0 := by omega
  exact Finset.disjoint_iff_inter_eq_empty.mpr (Finset.card_eq_zero.mp hinter_zero)

private theorem hammingWeight_add_singleBit_of_not_mem (e : Word24) (i : Fin 24)
    (hi : i ∉ support e) :
    hammingWeight (e + singleBit i) = hammingWeight e + 1 := by
  have hsup : support (e + singleBit i) = insert i (support e) := by
    ext j
    rw [mem_support_iff, Finset.mem_insert, mem_support_iff]
    by_cases hji : j = i
    · subst hji
      have hej : e j = 0 := by
        by_contra hne
        exact hi ((mem_support_iff e j).mpr hne)
      simp [singleBit, hej]
    · simp [singleBit, hji]
  rw [hammingWeight_eq_card_support, hsup, Finset.card_insert_of_notMem hi,
    hammingWeight_eq_card_support]

theorem tetradSet_covers {s : Message} (hs : s ∈ ambiguousSyndromes) (i : Fin 24) :
    ∃! e ∈ tetradSet s, i ∈ support e := by
  let w : Word24 := joinHalves s 0
  have hsw : syndrome w = s := syndrome_joinHalves_zero s
  have heven_w : Even (hammingWeight w) :=
    even_weight_of_ambiguous (by rw [hsw]; exact hs)
  have hodd_wi : Odd (hammingWeight (w + singleBit i)) := by
    have hmod := hammingWeight_add_parity w (singleBit i)
    rw [hammingWeight_singleBit] at hmod
    rcases heven_w with ⟨k, hk⟩
    have hmod1 : hammingWeight (w + singleBit i) % 2 = 1 := by omega
    exact ⟨hammingWeight (w + singleBit i) / 2, by omega⟩
  rcases exists_unique_weight_le_three_of_odd_weight hodd_wi with ⟨c, ⟨hc, hdist⟩, _⟩
  let e : Word24 := w + c
  have hse : syndrome e = s := by
    dsimp [e]
    rw [syndrome_add, hsw, (syndrome_eq_zero_iff c).mpr hc, add_zero]
  have hgt3 : 3 < hammingWeight e := by
    by_contra hle3
    have hle : hammingWeight e ≤ 3 := by omega
    exact (mem_ambiguousSyndromes_iff s).mp hs e hle hse
  have hle4 : hammingWeight e ≤ 4 := by
    have hsum : e = (w + singleBit i + c) + singleBit i := by
      dsimp [e]
      calc
        w + c = (w + c) + (singleBit i + singleBit i) := by rw [word24_add_self, add_zero]
        _ = (w + singleBit i + c) + singleBit i := by ac_rfl
    rw [hsum]
    have hle := hammingWeight_add_le (w + singleBit i + c) (singleBit i)
    rw [hammingWeight_singleBit] at hle
    change hammingWeight (w + singleBit i + c) ≤ 3 at hdist
    omega
  have hw4 : hammingWeight e = 4 := by omega
  have he_mem : e ∈ tetradSet s := (mem_tetradSet_iff s e).mpr ⟨hw4, hse⟩
  have hi_mem : i ∈ support e := by
    by_contra hnot
    have h5 := hammingWeight_add_singleBit_of_not_mem e i hnot
    have hsum : e + singleBit i = w + singleBit i + c := by
      dsimp [e]
      ac_rfl
    rw [hsum] at h5
    change hammingWeight (w + singleBit i + c) ≤ 3 at hdist
    omega
  refine ⟨e, ⟨he_mem, hi_mem⟩, ?_⟩
  rintro e' ⟨he', hi'⟩
  by_contra hne
  have hdisj := tetradSet_disjoint he' he_mem hne
  exact (Finset.disjoint_left.mp hdisj) hi' hi_mem

theorem tetradSet_nonempty {s : Message} (hs : s ∈ ambiguousSyndromes) :
    (tetradSet s).Nonempty := by
  rcases tetradSet_covers hs ⟨0, by decide⟩ with ⟨e, ⟨he, _⟩, _⟩
  exact ⟨e, he⟩

theorem tetradSet_biUnion_eq_univ {s : Message} (hs : s ∈ ambiguousSyndromes) :
    (tetradSet s).biUnion support = Finset.univ := by
  ext i
  simp only [Finset.mem_biUnion, Finset.mem_univ, iff_true]
  rcases tetradSet_covers hs i with ⟨e, ⟨he, hi⟩, _⟩
  exact ⟨e, he, hi⟩

theorem tetradSet_card {s : Message} (hs : s ∈ ambiguousSyndromes) :
    (tetradSet s).card = 6 := by
  have huniv : ((tetradSet s).biUnion support).card = 24 := by
    rw [tetradSet_biUnion_eq_univ hs, Finset.card_univ, Fintype.card_fin]
  rw [Finset.card_biUnion] at huniv
  · have hsum : (∑ e ∈ tetradSet s, (support e).card) = (tetradSet s).card * 4 := by
      calc
        (∑ e ∈ tetradSet s, (support e).card)
          = ∑ _e ∈ tetradSet s, 4 := by
              refine Finset.sum_congr rfl fun e he => ?_
              exact ((mem_tetradSet_iff s e).mp he).1
        _ = (tetradSet s).card * 4 := by rw [Finset.sum_const, smul_eq_mul]
    rw [hsum] at huniv
    omega
  · intro e₁ he₁ e₂ he₂ hne
    exact tetradSet_disjoint he₁ he₂ hne

theorem sextet_competing_codewords {r : Word24} (hr : syndrome r ∈ ambiguousSyndromes) :
    (Finset.univ.filter fun u : Message => hammingDist r (sysEncode u) = 4).card = 6 := by
  rw [← tetradSet_card hr]
  refine Finset.card_bij (fun u _ => r + sysEncode u) ?_ ?_ ?_
  · intro u hu
    have hdist : hammingWeight (r + sysEncode u) = 4 := (Finset.mem_filter.mp hu).2
    rw [mem_tetradSet_iff]
    refine ⟨hdist, ?_⟩
    rw [syndrome_add, syndrome_sysEncode, add_zero]
  · intro u₁ _ u₂ _ heq
    apply sysEncode_injective
    have := congrArg (fun x => r + x) heq
    simpa [add_left_comm, add_assoc, word24_add_self] using this
  · intro e he
    rcases (mem_tetradSet_iff (syndrome r) e).mp he with ⟨hwt, hsyn⟩
    have hker : syndrome (r + e) = 0 := by
      rw [syndrome_add, hsyn, word_add_self]
    have hmem : r + e ∈ codeSubmodule := (syndrome_eq_zero_iff (r + e)).mp hker
    rcases (mem_codeSubmodule_iff_exists_sysEncode (r + e)).mp hmem with ⟨u, hu⟩
    refine ⟨u, ?_, ?_⟩
    · refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      change hammingWeight (r + sysEncode u) = 4
      have hre : r + sysEncode u = e := by
        calc
          r + sysEncode u = r + (r + e) := by rw [hu]
          _ = e + (r + r) := by ac_rfl
          _ = e := by rw [word24_add_self, add_zero]
      rw [hre, hwt]
    · calc
        r + sysEncode u = r + (r + e) := by rw [hu]
        _ = e + (r + r) := by ac_rfl
        _ = e := by rw [word24_add_self, add_zero]

/-- Exact bounded radius-4 correction sets `D_4(w) = {A | |A| ≤ 4 ∧ w + indicator A ∈ codeSubmodule}`. -/
def corrections (w : Word24) : Finset (Finset (Fin 24)) :=
  ((Finset.range 5).biUnion fun k =>
    Finset.powersetCard k (Finset.univ : Finset (Fin 24))).filter
    fun A => syndrome (w + indicator A) = 0

theorem mem_corrections_iff (w : Word24) (A : Finset (Fin 24)) :
    A ∈ corrections w ↔ A.card ≤ 4 ∧ w + indicator A ∈ codeSubmodule := by
  simp only [corrections, Finset.mem_filter, Finset.mem_biUnion, Finset.mem_range,
    Finset.mem_powersetCard, Finset.subset_univ, true_and, syndrome_eq_zero_iff]
  constructor
  · rintro ⟨⟨k, hk, heq⟩, hmem⟩
    exact ⟨heq ▸ Nat.lt_succ_iff.mp hk, hmem⟩
  · rintro ⟨hle, hmem⟩
    exact ⟨⟨A.card, Nat.lt_succ_iff.mpr hle, rfl⟩, hmem⟩

private theorem syndrome_eq_of_mem_corrections {w : Word24} {A : Finset (Fin 24)}
    (hA : A ∈ corrections w) :
    syndrome (indicator A) = syndrome w := by
  have hmem := ((mem_corrections_iff w A).mp hA).2
  have hker := (syndrome_eq_zero_iff (w + indicator A)).mpr hmem
  rw [syndrome_add] at hker
  have hadd := congrArg (fun x => x + syndrome (indicator A)) hker
  have hl : syndrome w + syndrome (indicator A) + syndrome (indicator A) = syndrome w := by
    calc
      syndrome w + syndrome (indicator A) + syndrome (indicator A)
        = syndrome w + (syndrome (indicator A) + syndrome (indicator A)) := add_assoc _ _ _
      _ = syndrome w := by rw [word_add_self, add_zero]
  rw [hl, zero_add] at hadd
  exact hadd.symm

theorem one_or_six (w : Word24) :
    (corrections w).card = 1 ∨ (corrections w).card = 6 := by
  cases hlu : syndromeLookup (syndrome w) with
  | some e =>
    left
    rcases (syndromeLookup_eq_some_iff (syndrome w) e).mp hlu with ⟨hwt, hsyn⟩
    have hset : corrections w = {support e} := by
      ext A
      rw [mem_corrections_iff, Finset.mem_singleton]
      constructor
      · rintro ⟨hle, hmem⟩
        have hsynA : syndrome (indicator A) = syndrome w :=
          syndrome_eq_of_mem_corrections ((mem_corrections_iff w A).mpr ⟨hle, hmem⟩)
        have hker : syndrome (indicator A + e) = 0 := by
          rw [syndrome_add, hsynA, hsyn, word_add_self]
        have hcode := (syndrome_eq_zero_iff (indicator A + e)).mp hker
        have heq : indicator A = e := by
          by_contra hne
          have hdiff_ne : indicator A + e ≠ 0 := by
            intro h0
            apply hne
            have := congrArg (fun x => x + e) h0
            simpa [add_assoc, word24_add_self] using this
          rcases hcode with ⟨m, hm⟩
          change encode m = indicator A + e at hm
          have h8 : 8 ≤ hammingWeight (indicator A + e) := by
            rw [← hm]
            exact minimumWeight_encode_finite m (by rw [hm]; exact hdiff_ne)
          have hle7 := hammingWeight_add_le (indicator A) e
          rw [hammingWeight_indicator] at hle7
          omega
        rw [← support_indicator A, heq]
      · rintro rfl
        refine ⟨?_, ?_⟩
        · rw [← hammingWeight_eq_card_support]
          omega
        · rw [indicator_support, ← syndrome_eq_zero_iff, syndrome_add, hsyn, word_add_self]
    rw [hset, Finset.card_singleton]
  | none =>
    right
    have hamb : syndrome w ∈ ambiguousSyndromes := (syndromeLookup_eq_none_iff (syndrome w)).mp hlu
    have hset : corrections w = (tetradSet (syndrome w)).image support := by
      ext A
      rw [mem_corrections_iff, Finset.mem_image]
      constructor
      · rintro ⟨hle, hmem⟩
        have hsynA : syndrome (indicator A) = syndrome w :=
          syndrome_eq_of_mem_corrections ((mem_corrections_iff w A).mpr ⟨hle, hmem⟩)
        have hgt3 : 3 < hammingWeight (indicator A) := by
          by_contra hle3
          exact (mem_ambiguousSyndromes_iff (syndrome w)).mp hamb (indicator A) (by omega) hsynA
        rw [hammingWeight_indicator] at hgt3
        have h4 : hammingWeight (indicator A) = 4 := by
          rw [hammingWeight_indicator]; omega
        exact ⟨indicator A, (mem_tetradSet_iff (syndrome w) (indicator A)).mpr ⟨h4, hsynA⟩,
          support_indicator A⟩
      · rintro ⟨e, he, rfl⟩
        rcases (mem_tetradSet_iff (syndrome w) e).mp he with ⟨hw4, hsyn⟩
        refine ⟨hw4.le, ?_⟩
        rw [indicator_support, ← syndrome_eq_zero_iff, syndrome_add, hsyn, word_add_self]
    rw [hset, Finset.card_image_of_injective _ support_injective, tetradSet_card hamb]

theorem known_flip {w : Word24} {A : Finset (Fin 24)}
    (ha : A.card = 4) (hc : w + indicator A ∈ codeSubmodule)
    {p : Fin 24} (hp : p ∈ A) :
    (corrections w).filter (fun B => p ∈ B) = {A} := by
  have hAmem : A ∈ corrections w := (mem_corrections_iff w A).mpr ⟨ha.le, hc⟩
  have hsynA : syndrome (indicator A) = syndrome w := syndrome_eq_of_mem_corrections hAmem
  have hamb : syndrome w ∈ ambiguousSyndromes := by
    rw [mem_ambiguousSyndromes_iff]
    intro e hwt hsyn_e
    have hker : syndrome (indicator A + e) = 0 := by
      rw [syndrome_add, hsynA, hsyn_e, word_add_self]
    have hcode := (syndrome_eq_zero_iff (indicator A + e)).mp hker
    have hne : indicator A + e ≠ 0 := by
      intro h0
      have heq : indicator A = e := by
        have := congrArg (fun x => x + e) h0
        simpa [add_assoc, word24_add_self] using this
      have hwtA : hammingWeight (indicator A) = 4 := by rw [hammingWeight_indicator, ha]
      rw [heq] at hwtA
      omega
    rcases hcode with ⟨m, hm⟩
    change encode m = indicator A + e at hm
    have h8 : 8 ≤ hammingWeight (indicator A + e) := by
      rw [← hm]
      exact minimumWeight_encode_finite m (by rw [hm]; exact hne)
    have hle7 := hammingWeight_add_le (indicator A) e
    rw [hammingWeight_indicator, ha] at hle7
    omega
  ext B
  rw [Finset.mem_filter, Finset.mem_singleton, mem_corrections_iff]
  constructor
  · rintro ⟨⟨hBle, hBmem⟩, hpB⟩
    have hsynB : syndrome (indicator B) = syndrome w :=
      syndrome_eq_of_mem_corrections ((mem_corrections_iff w B).mpr ⟨hBle, hBmem⟩)
    have hgt3 : 3 < hammingWeight (indicator B) := by
      by_contra hle3
      exact (mem_ambiguousSyndromes_iff (syndrome w)).mp hamb (indicator B) (by omega) hsynB
    rw [hammingWeight_indicator] at hgt3
    have hB4 : hammingWeight (indicator B) = 4 := by rw [hammingWeight_indicator]; omega
    have hA4 : hammingWeight (indicator A) = 4 := by rw [hammingWeight_indicator, ha]
    have htetB : indicator B ∈ tetradSet (syndrome w) :=
      (mem_tetradSet_iff (syndrome w) (indicator B)).mpr ⟨hB4, hsynB⟩
    have htetA : indicator A ∈ tetradSet (syndrome w) :=
      (mem_tetradSet_iff (syndrome w) (indicator A)).mpr ⟨hA4, hsynA⟩
    by_contra hne
    have hne_ind : indicator B ≠ indicator A := fun heq => hne (indicator_injective heq)
    have hdisj := tetradSet_disjoint htetB htetA hne_ind
    rw [support_indicator, support_indicator] at hdisj
    exact (Finset.disjoint_left.mp hdisj) hpB hp
  · rintro rfl
    exact ⟨⟨ha.le, hc⟩, hp⟩

end InfoGeometry.Combinatorics.GolaySextets
