/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import InfoGeometry.Combinatorics.GolaySystematic
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Tactic

/-!
# Punctured Golay Code G₂₃, Perfect Sphere Packing, and Covering Radius 4

Formalizes the support/indicator bijection for Hamming weight `k` words,
puncturing `Word24 → Word23`, the perfect `[23, 12, 7]` sphere packing
(`4096 * 2048 = 2^23`), covering radius `4` of the extended code `G₂₄`,
and unique weight-`≤ 3` coset leaders for odd-weight 24-bit words.
-/

namespace InfoGeometry.Combinatorics.GolayPuncture

open InfoGeometry.Combinatorics.ExtendedBinaryGolay
open InfoGeometry.Combinatorics.GolaySystematic
open scoped BigOperators

set_option autoImplicit false

/-- Support of a binary word as a `Finset`. -/
def support {n : ℕ} (w : Fin n → F₂) : Finset (Fin n) :=
  Finset.univ.filter fun i => w i ≠ 0

/-- Indicator word of a `Finset (Fin n)`. -/
def indicator {n : ℕ} (s : Finset (Fin n)) : Fin n → F₂ :=
  fun i => if i ∈ s then 1 else 0

/-- Binary Hamming distance `wt(u + v)`. -/
def hammingDist {n : ℕ} (u v : Fin n → F₂) : ℕ :=
  hammingWeight (u + v)

theorem mem_support_iff {n : ℕ} (w : Fin n → F₂) (i : Fin n) :
    i ∈ support w ↔ w i ≠ 0 := by
  simp [support]

theorem hammingWeight_eq_card_support {n : ℕ} (w : Fin n → F₂) :
    hammingWeight w = (support w).card :=
  rfl

@[simp]
theorem support_indicator {n : ℕ} (s : Finset (Fin n)) :
    support (indicator s) = s := by
  ext i
  simp [support, indicator]

@[simp]
theorem indicator_support {n : ℕ} (w : Fin n → F₂) :
    indicator (support w) = w := by
  ext i
  by_cases h : w i = 0
  · simp [indicator, support, h]
  · have h1 : w i = 1 := by
      have h01 : ∀ x : F₂, x = 0 ∨ x = 1 := by decide
      rcases h01 (w i) with hz | ho
      · exact (h hz).elim
      · exact ho
    simp [indicator, support, h1]

theorem hammingWeight_indicator {n : ℕ} (s : Finset (Fin n)) :
    hammingWeight (indicator s) = s.card := by
  rw [hammingWeight_eq_card_support, support_indicator]

theorem support_injective {n : ℕ} : Function.Injective (@support n) := by
  intro u v h
  calc
    u = indicator (support u) := (indicator_support u).symm
    _ = indicator (support v) := congrArg indicator h
    _ = v := indicator_support v

theorem indicator_injective {n : ℕ} : Function.Injective (@indicator n) := by
  intro s t h
  calc
    s = support (indicator s) := (support_indicator s).symm
    _ = support (indicator t) := congrArg support h
    _ = t := support_indicator t

theorem card_words_of_weight {n : ℕ} (k : ℕ) :
    (Finset.univ.filter fun w : Fin n → F₂ => hammingWeight w = k).card =
      Nat.choose n k := by
  have hcard : (Finset.powersetCard k (Finset.univ : Finset (Fin n))).card = Nat.choose n k := by
    rw [Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
  rw [← hcard]
  refine Finset.card_bij (fun w _ => support w) ?_ ?_ ?_
  · intro w hw
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hw
    rw [Finset.mem_powersetCard]
    exact ⟨Finset.subset_univ _, by rw [← hammingWeight_eq_card_support, hw]⟩
  · intro u _ v _ huv
    exact support_injective huv
  · intro s hs
    rw [Finset.mem_powersetCard] at hs
    refine ⟨indicator s, ?_, support_indicator s⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    rw [hammingWeight_indicator, hs.2]

theorem hammingDist_comm {n : ℕ} (u v : Fin n → F₂) :
    hammingDist u v = hammingDist v u := by
  simp [hammingDist, add_comm]

@[simp]
theorem hammingDist_self {n : ℕ} (u : Fin n → F₂) :
    hammingDist u u = 0 := by
  rw [hammingDist, word_add_self]
  simp [hammingWeight]

theorem hammingDist_eq_zero_iff {n : ℕ} (u v : Fin n → F₂) :
    hammingDist u v = 0 ↔ u = v := by
  constructor
  · intro h
    by_contra hne
    have hadd : u + v ≠ 0 := by
      intro h0
      apply hne
      have := congrArg (fun x => x + v) h0
      simpa [add_assoc, word_add_self] using this
    exact Nat.ne_of_gt (hammingWeight_pos hadd) h
  · rintro rfl
    exact hammingDist_self u

theorem hammingDist_triangle {n : ℕ} (u v w : Fin n → F₂) :
    hammingDist u w ≤ hammingDist u v + hammingDist v w := by
  unfold hammingDist
  have hsum : u + w = (u + v) + (v + w) := by
    calc
      u + w = u + (v + v) + w := by rw [word_add_self, add_zero]
      _ = (u + v) + (v + w) := by ac_rfl
  rw [hsum]
  exact hammingWeight_add_le (u + v) (v + w)

@[simp]
theorem hammingDist_add_right {n : ℕ} (u v c : Fin n → F₂) :
    hammingDist (u + c) (v + c) = hammingDist u v := by
  unfold hammingDist
  have hsum : (u + c) + (v + c) = u + v := by
    calc
      (u + c) + (v + c) = (u + v) + (c + c) := by ac_rfl
      _ = u + v := by rw [word_add_self, add_zero]
  rw [hsum]

theorem hammingWeight_add_twice_inter {n : ℕ} (u v : Fin n → F₂) :
    hammingWeight (u + v) + 2 * (support u ∩ support v).card =
      hammingWeight u + hammingWeight v := by
  have hpoint : ∀ x y : F₂,
      (if x + y ≠ 0 then 1 else 0) + 2 * (if x ≠ 0 ∧ y ≠ 0 then 1 else 0) =
        (if x ≠ 0 then 1 else 0) + (if y ≠ 0 then 1 else 0) := by
    decide
  have hcard1 : hammingWeight (u + v) =
      ∑ i : Fin n, if (u + v) i ≠ 0 then 1 else 0 := by
    simp [hammingWeight, Finset.card_filter]
  have hcardu : hammingWeight u =
      ∑ i : Fin n, if u i ≠ 0 then 1 else 0 := by
    simp [hammingWeight, Finset.card_filter]
  have hcardv : hammingWeight v =
      ∑ i : Fin n, if v i ≠ 0 then 1 else 0 := by
    simp [hammingWeight, Finset.card_filter]
  have hinter : (support u ∩ support v).card =
      ∑ i : Fin n, if u i ≠ 0 ∧ v i ≠ 0 then 1 else 0 := by
    rw [← Finset.card_filter]
    congr 1
    ext i
    simp [support]
  rw [hcard1, hcardu, hcardv, hinter, Finset.mul_sum, ← Finset.sum_add_distrib,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => hpoint (u i) (v i)

theorem hammingWeight_add_parity {n : ℕ} (u v : Fin n → F₂) :
    hammingWeight (u + v) % 2 = (hammingWeight u + hammingWeight v) % 2 := by
  have h := hammingWeight_add_twice_inter u v
  omega

/-- Puncture a 24-bit word by dropping the final parity bit. -/
def puncture (w : Word24) : Word23 :=
  fun j => w j.castSucc

/-- Extend a 23-bit word by appending its overall parity bit. -/
def extendEven (v : Word23) : Word24 :=
  fun j => if h : j.val < 23 then v ⟨j.val, h⟩ else parityBit v

@[simp]
theorem puncture_add (u v : Word24) :
    puncture (u + v) = puncture u + puncture v := by
  ext j; rfl

@[simp]
theorem puncture_encode (m : Message) :
    puncture (encode m) = cyclicGolayWord m := by
  ext j
  simp [puncture, encode, j.isLt]

theorem extendEven_cyclicGolayWord (m : Message) :
    extendEven (cyclicGolayWord m) = encode m := by
  ext j
  by_cases hj : j.val < 23
  · simp [extendEven, encode, hj]
  · simp [extendEven, encode, hj]

theorem extendEven_puncture_of_mem {c : Word24} (hc : c ∈ codeSubmodule) :
    extendEven (puncture c) = c := by
  rcases hc with ⟨m, rfl⟩
  change extendEven (puncture (encode m)) = encode m
  rw [puncture_encode, extendEven_cyclicGolayWord]

theorem cyclicGolayWord_injective : Function.Injective cyclicGolayWord := by
  intro m₁ m₂ h
  apply encode_injective
  rw [← extendEven_cyclicGolayWord m₁, ← extendEven_cyclicGolayWord m₂, h]

/-- The punctured `[23, 12, 7]` binary cyclic Golay code. -/
def cyclicCode : Finset Word23 :=
  Finset.univ.image cyclicGolayWord

theorem card_cyclicCode : cyclicCode.card = 4096 := by
  rw [cyclicCode, Finset.card_image_of_injective Finset.univ cyclicGolayWord_injective,
    Finset.card_univ, Fintype.card_fun, ZMod.card, Fintype.card_fin]
  decide

theorem cyclicCode_add_mem {c₁ c₂ : Word23} (h1 : c₁ ∈ cyclicCode) (h2 : c₂ ∈ cyclicCode) :
    c₁ + c₂ ∈ cyclicCode := by
  rcases Finset.mem_image.mp h1 with ⟨m₁, -, hm1⟩
  rcases Finset.mem_image.mp h2 with ⟨m₂, -, hm2⟩
  rw [← hm1, ← hm2, ← cyclicGolayWord_add]
  exact Finset.mem_image.mpr ⟨m₁ + m₂, Finset.mem_univ _, rfl⟩

theorem hammingWeight_puncture_add_one (w : Word24) :
    hammingWeight w ≤ hammingWeight (puncture w) + 1 := by
  have hsub : support w ⊆ (support (puncture w)).image Fin.castSucc ∪ {⟨23, by decide⟩} := by
    intro i hi
    rw [mem_support_iff] at hi
    by_cases h23 : i.val < 23
    · apply Finset.mem_union_left
      rw [Finset.mem_image]
      refine ⟨⟨i.val, h23⟩, ?_, Fin.ext rfl⟩
      rw [mem_support_iff]
      simpa [puncture] using hi
    · apply Finset.mem_union_right
      rw [Finset.mem_singleton]
      have hi23 : i.val = 23 := by
        have := i.isLt
        omega
      exact Fin.ext hi23
  calc
    hammingWeight w = (support w).card := rfl
    _ ≤ ((support (puncture w)).image Fin.castSucc ∪ {⟨23, by decide⟩}).card :=
        Finset.card_le_card hsub
    _ ≤ ((support (puncture w)).image Fin.castSucc).card + ({⟨23, by decide⟩} : Finset (Fin 24)).card :=
        Finset.card_union_le _ _
    _ ≤ (support (puncture w)).card + 1 := by
        gcongr
        · exact Finset.card_image_le
        · simp

theorem hammingWeight_puncture_le (w : Word24) :
    hammingWeight (puncture w) ≤ hammingWeight w := by
  dsimp [hammingWeight]
  refine Finset.card_le_card_of_injOn Fin.castSucc ?_ ?_
  · intro j hj
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
    exact hj
  · intro i _ j _ hij
    exact Fin.castSucc_injective 23 hij

theorem cyclicCode_minWeight :
    ∀ v ∈ cyclicCode, v ≠ 0 → 7 ≤ hammingWeight v := by
  intro v hv hne
  rcases Finset.mem_image.mp hv with ⟨m, -, rfl⟩
  have henc_ne : encode m ≠ 0 := by
    intro h0
    apply hne
    rw [← puncture_encode m, h0]
    ext j; rfl
  have h8 := minimumWeight_encode_finite m henc_ne
  have hle := hammingWeight_puncture_add_one (encode m)
  rw [puncture_encode] at hle
  omega

/-- Hamming ball of radius `r` in `Word23`. -/
def ball23 (c : Word23) (r : ℕ) : Finset Word23 :=
  Finset.univ.filter fun x => hammingDist x c ≤ r

theorem card_ball23_three (c : Word23) : (ball23 c 3).card = 2048 := by
  have hbij : (ball23 c 3).card = (ball23 0 3).card := by
    refine Finset.card_bij (fun x _ => x + c) ?_ ?_ ?_
    · intro x hx
      have hx' : hammingWeight (x + c) ≤ 3 := (Finset.mem_filter.mp hx).2
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simpa [hammingDist, add_zero] using hx'⟩
    · intro x _ y _ hxy
      have := congrArg (fun z => z + c) hxy
      simpa [add_assoc, word_add_self] using this
    · intro y hy
      have hy' : hammingWeight (y + 0) ≤ 3 := (Finset.mem_filter.mp hy).2
      refine ⟨y + c, ?_, ?_⟩
      · refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
        simpa [hammingDist, add_assoc, word_add_self] using hy'
      · simp [add_assoc, word_add_self]
  rw [hbij]
  have hpart : ball23 0 3 =
      (Finset.range 4).biUnion (fun k => Finset.univ.filter fun w : Word23 => hammingWeight w = k) := by
    ext w
    simp [ball23, hammingDist, Nat.lt_succ_iff]
  rw [hpart, Finset.card_biUnion]
  · calc
      ∑ k ∈ Finset.range 4,
          (Finset.univ.filter fun w : Word23 => hammingWeight w = k).card
        = ∑ k ∈ Finset.range 4, Nat.choose 23 k := by
          refine Finset.sum_congr rfl fun k _ => card_words_of_weight k
      _ = 2048 := by
          simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add]
          decide
  · intro i _ j _ hij
    rw [Function.onFun, Finset.disjoint_left]
    intro w hwi hwj
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hwi hwj
    exact hij (hwi.symm.trans hwj)

theorem ball23_three_disjoint {c₁ c₂ : Word23}
    (h1 : c₁ ∈ cyclicCode) (h2 : c₂ ∈ cyclicCode) (hne : c₁ ≠ c₂) :
    Disjoint (ball23 c₁ 3) (ball23 c₂ 3) := by
  rw [Finset.disjoint_left]
  intro x hx1 hx2
  simp only [ball23, Finset.mem_filter, Finset.mem_univ, true_and] at hx1 hx2
  have hdiff_ne : c₁ + c₂ ≠ 0 := by
    intro h0
    apply hne
    have := congrArg (fun z => z + c₂) h0
    simpa [add_assoc, word_add_self] using this
  have hmin := cyclicCode_minWeight (c₁ + c₂) (cyclicCode_add_mem h1 h2) hdiff_ne
  have htri : hammingDist c₁ c₂ ≤ hammingDist c₁ x + hammingDist x c₂ :=
    hammingDist_triangle c₁ x c₂
  rw [hammingDist_comm c₁ x] at htri
  change hammingWeight (c₁ + c₂) ≤ hammingDist x c₁ + hammingDist x c₂ at htri
  omega

theorem cyclicCode_perfect_packing :
    ∀ x : Word23, ∃! c ∈ cyclicCode, hammingDist x c ≤ 3 := by
  let f : cyclicCode × ball23 0 3 → Word23 := fun p => p.1.1 + p.2.1
  have hf_inj : Function.Injective f := by
    rintro ⟨⟨c₁, hc₁⟩, ⟨e₁, he₁⟩⟩ ⟨⟨c₂, hc₂⟩, ⟨e₂, he₂⟩⟩ heq
    have hw1 : hammingWeight e₁ ≤ 3 := by
      simpa [ball23, hammingDist, add_zero] using (Finset.mem_filter.mp he₁).2
    have hw2 : hammingWeight e₂ ≤ 3 := by
      simpa [ball23, hammingDist, add_zero] using (Finset.mem_filter.mp he₂).2
    have hc_eq : c₁ = c₂ := by
      by_contra hne
      have hdiff_ne : c₁ + c₂ ≠ 0 := by
        intro h0
        apply hne
        have := congrArg (fun z => z + c₂) h0
        simpa [add_assoc, word_add_self] using this
      have hmin := cyclicCode_minWeight (c₁ + c₂) (cyclicCode_add_mem hc₁ hc₂) hdiff_ne
      have hsum : c₁ + c₂ = e₁ + e₂ := by
        have h1 : c₁ + e₁ = c₂ + e₂ := heq
        have h2 := congrArg (fun z => z + c₂ + e₁) h1
        have hl : c₁ + e₁ + c₂ + e₁ = c₁ + c₂ := by
          calc
            c₁ + e₁ + c₂ + e₁ = (c₁ + c₂) + (e₁ + e₁) := by ac_rfl
            _ = c₁ + c₂ := by rw [word_add_self, add_zero]
        have hr : c₂ + e₂ + c₂ + e₁ = e₁ + e₂ := by
          calc
            c₂ + e₂ + c₂ + e₁ = (e₁ + e₂) + (c₂ + c₂) := by ac_rfl
            _ = e₁ + e₂ := by rw [word_add_self, add_zero]
        rw [hl, hr] at h2
        exact h2
      have hle : hammingWeight (c₁ + c₂) ≤ 6 := by
        rw [hsum]
        have := hammingWeight_add_le e₁ e₂
        omega
      omega
    subst hc_eq
    have he_eq : e₁ = e₂ := by
      have h1 : c₁ + e₁ = c₁ + e₂ := heq
      have h2 := congrArg (fun z => c₁ + z) h1
      simpa [add_left_comm, add_assoc, word_add_self] using h2
    subst he_eq
    rfl
  have hcard : Fintype.card (cyclicCode × ball23 0 3) = Fintype.card Word23 := by
    rw [Fintype.card_prod, Fintype.card_coe, Fintype.card_coe, card_cyclicCode,
      card_ball23_three 0, Fintype.card_fun, ZMod.card, Fintype.card_fin]
    norm_num
  have hf_surj : Function.Surjective f :=
    (Fintype.bijective_iff_injective_and_card f).mpr ⟨hf_inj, hcard⟩ |>.2
  intro x
  rcases hf_surj x with ⟨⟨⟨c, hc⟩, ⟨e, he⟩⟩, rfl⟩
  have he_le : hammingWeight e ≤ 3 := by
    simpa [ball23, hammingDist, add_zero] using (Finset.mem_filter.mp he).2
  have hdist : hammingDist (c + e) c ≤ 3 := by
    have hsum : (c + e) + c = e := by
      calc
        (c + e) + c = e + (c + c) := by ac_rfl
        _ = e := by rw [word_add_self, add_zero]
    change hammingWeight ((c + e) + c) ≤ 3
    rw [hsum]
    exact he_le
  refine ⟨c, ⟨hc, hdist⟩, ?_⟩
  rintro c' ⟨hc', hball'⟩
  by_contra hne
  have hdisj := ball23_three_disjoint hc' hc hne
  rw [Finset.disjoint_left] at hdisj
  exact hdisj (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hball'⟩)
    (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hdist⟩)

theorem golay24_covering_radius_four :
    ∀ w : Word24, ∃ c ∈ codeSubmodule, hammingDist w c ≤ 4 := by
  intro w
  rcases cyclicCode_perfect_packing (puncture w) with ⟨c₀, ⟨hc₀, hdist⟩, _⟩
  rcases Finset.mem_image.mp hc₀ with ⟨m, -, rfl⟩
  refine ⟨encode m, ⟨m, rfl⟩, ?_⟩
  have hle := hammingWeight_puncture_add_one (w + encode m)
  rw [puncture_add, puncture_encode] at hle
  change hammingWeight (w + encode m) ≤ 4
  change hammingWeight (puncture w + cyclicGolayWord m) ≤ 3 at hdist
  omega

theorem exists_unique_weight_le_three_of_odd_weight {w : Word24}
    (hodd : Odd (hammingWeight w)) :
    ∃! c ∈ codeSubmodule, hammingDist w c ≤ 3 := by
  rcases golay24_covering_radius_four w with ⟨c, hc, hle⟩
  have heven_c : Even (hammingWeight c) :=
    even_hammingWeight c ((mem_code_iff_mem_codeSubmodule c).mpr hc)
  have hmod : hammingWeight (w + c) % 2 = (hammingWeight w + hammingWeight c) % 2 :=
    hammingWeight_add_parity w c
  rcases hodd with ⟨k, hk⟩
  rcases heven_c with ⟨l, hl⟩
  have hne4 : hammingDist w c ≠ 4 := by
    change hammingWeight (w + c) ≠ 4
    omega
  have hle3 : hammingDist w c ≤ 3 := by omega
  refine ⟨c, ⟨hc, hle3⟩, ?_⟩
  rintro c' ⟨hc', hle'⟩
  by_contra hne
  have hs1 : syndrome (w + c) = syndrome w := by
    rw [syndrome_add, (syndrome_eq_zero_iff c).mpr hc, add_zero]
  have hs2 : syndrome (w + c') = syndrome w := by
    rw [syndrome_add, (syndrome_eq_zero_iff c').mpr hc', add_zero]
  have hdiff : w + c ≠ w + c' := by
    intro heq
    apply hne
    have hcc : c = c' := by
      have := congrArg (fun x => w + x) heq
      simpa [add_assoc, word24_add_self] using this
    exact hcc.symm
  exact syndrome_inj_on_weight_le_three hle3 hle' hdiff (hs1.trans hs2.symm)

end InfoGeometry.Combinatorics.GolayPuncture
