/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import InfoGeometry.Combinatorics.GolaySextets
import InfoGeometry.Combinatorics.ExtendedBinaryGolayWeightEnumerator
import Mathlib.Tactic

/-!
# Octad Counting, Weight Enumerator, Steiner S(5,8,24), Incidence Hierarchy, and Sinkhorn Coupling

1. Proves `octads_card = 759` both by double counting ordered tetrad pairs across
   the `1,771` sextets (`70 * |Octads| = 1771 * 6 * 5`) and by bridge to
   `ExtendedBinaryGolayWeightEnumerator.encoded_weight_data`.
2. Proves the full weight enumerator `1 + 759 X^8 + 2576 X^{12} + 759 X^{16} + X^{24}`.
3. Derives the Steiner system `golay_steiner : S(5, 8, 24)` constructively from
   sextet coverage and proves the complete incidence hierarchy `λ_j` (`759, 253, 77, 21, 5, 1`).
4. Proves the exact two-eigenvalue spectral decomposition `P Pᵀ = Π₀ + (2/23) Π_⊥`
   and uniform-marginal rectangular Sinkhorn coupling `Γ = B / 6072` (`1/24` and `1/759`).
-/

namespace InfoGeometry.Combinatorics.GolayOctads

open InfoGeometry.Combinatorics.ExtendedBinaryGolay
open InfoGeometry.Combinatorics.GolaySystematic
open InfoGeometry.Combinatorics.GolayPuncture
open InfoGeometry.Combinatorics.GolayLookup
open InfoGeometry.Combinatorics.GolaySextets
open scoped BigOperators

set_option autoImplicit false

/-- The finite set of weight-8 extended Golay codewords (octads). -/
def octads : Finset Word24 :=
  code.filter fun c => hammingWeight c = 8

/-- Helper for removing `tetradPairs` when not needed externally; replaced by `TetradPairSigma`. -/
def tetradPairCount : ℕ := 1771 * 6 * 5

/-- Number of codewords of Hamming weight `k` in `ExtendedBinaryGolay.code`. -/
def weightCount (k : ℕ) : ℕ :=
  (code.filter fun c => hammingWeight c = k).card

/-- Weight enumerator polynomial `∑ c ∈ code, X^(wt c)`. -/
noncomputable def weightEnumeratorPoly : Polynomial ℕ :=
  ∑ c ∈ code, Polynomial.X ^ hammingWeight c

theorem mem_octads_iff (c : Word24) :
    c ∈ octads ↔ c ∈ InfoGeometry.Combinatorics.ExtendedBinaryGolay.code ∧ hammingWeight c = 8 := by
  simp [octads]

theorem weightCount_eq_encodedWeightCount (k : ℕ) :
    weightCount k = encodedWeightCount k := by
  unfold weightCount encodedWeightCount
  symm
  refine Finset.card_bij (fun m _ => encode m) ?_ ?_ ?_
  · intro m hm
    have hwt : computableWeight (encode m) = k := (Finset.mem_filter.mp hm).2
    rw [← hammingWeight_eq_computableWeight] at hwt
    exact Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨m, Finset.mem_univ _, rfl⟩, hwt⟩
  · intro m₁ _ m₂ _ h
    exact encode_injective h
  · intro c hc
    rcases Finset.mem_filter.mp hc with ⟨hc_code, hc_wt⟩
    rcases Finset.mem_image.mp hc_code with ⟨m, -, rfl⟩
    refine ⟨m, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, rfl⟩
    rw [← hammingWeight_eq_computableWeight]
    exact hc_wt

theorem syndrome_mem_ambiguous_of_weight_four {w : Word24}
    (hw : hammingWeight w = 4) :
    syndrome w ∈ ambiguousSyndromes := by
  rw [mem_ambiguousSyndromes_iff]
  intro e he hsyn
  have hker : syndrome (w + e) = 0 := by
    rw [syndrome_add, hsyn, word_add_self]
  have hcode := (syndrome_eq_zero_iff (w + e)).mp hker
  have hne : w + e ≠ 0 := by
    intro h0
    have heq : w = e := by
      have := congrArg (fun x => x + e) h0
      simpa [add_assoc, word24_add_self] using this
    rw [heq] at hw
    omega
  rcases hcode with ⟨m, hm⟩
  change encode m = w + e at hm
  have h8 : 8 ≤ hammingWeight (w + e) := by
    rw [← hm]
    exact minimumWeight_encode_finite m (by rw [hm]; exact hne)
  have hle7 := hammingWeight_add_le w e
  omega

theorem syndrome_mem_ambiguous_of_weight_four_subset_octad
    {A : Finset (Fin 24)} (hcard : A.card = 4) :
    syndrome (indicator A) ∈ ambiguousSyndromes :=
  syndrome_mem_ambiguous_of_weight_four (by rw [hammingWeight_indicator, hcard])

private theorem sum_const_nat {α : Type*} (S : Finset α) (k : ℕ) :
    (∑ _x ∈ S, k) = S.card * k := by
  rw [Finset.sum_const, smul_eq_mul]

private def countOctadSyndrome (c : Word24) (s : Message) : ℕ :=
  ((Finset.powersetCard 4 (support c)).filter fun A => syndrome (indicator A) = s).card

private theorem sum_countOctadSyndrome_lhs :
    (∑ c ∈ octads, ∑ s ∈ ambiguousSyndromes, countOctadSyndrome c s) = 70 * octads.card := by
  have hinner : ∀ c ∈ octads, (∑ s ∈ ambiguousSyndromes, countOctadSyndrome c s) = 70 := by
    intro c hc
    have hmap : ∀ A ∈ Finset.powersetCard 4 (support c),
        syndrome (indicator A) ∈ ambiguousSyndromes := by
      intro A hA
      rw [Finset.mem_powersetCard] at hA
      exact syndrome_mem_ambiguous_of_weight_four_subset_octad hA.2
    have hsum_fib := Finset.sum_card_fiberwise_eq_card_filter
      (s := Finset.powersetCard 4 (support c)) (t := ambiguousSyndromes)
      (g := fun A => syndrome (indicator A))
    have hfilt : (Finset.powersetCard 4 (support c)).filter
        (fun A => syndrome (indicator A) ∈ ambiguousSyndromes) =
          Finset.powersetCard 4 (support c) :=
      Finset.filter_true_of_mem hmap
    dsimp only [countOctadSyndrome]
    rw [hsum_fib, hfilt, Finset.card_powersetCard, ← hammingWeight_eq_card_support,
      ((mem_octads_iff c).mp hc).2]
    decide
  calc
    (∑ c ∈ octads, ∑ s ∈ ambiguousSyndromes, countOctadSyndrome c s)
      = ∑ _c ∈ octads, 70 := Finset.sum_congr rfl hinner
    _ = octads.card * 70 := sum_const_nat octads 70
    _ = 70 * octads.card := mul_comm _ _

private theorem countOctadSyndrome_eq_sum_tetradSet (s : Message) (c : Word24) :
    countOctadSyndrome c s = ∑ e₁ ∈ tetradSet s, if support e₁ ⊆ support c then 1 else 0 := by
  have hbij : countOctadSyndrome c s = ((tetradSet s).filter fun e₁ => support e₁ ⊆ support c).card := by
    refine Finset.card_bij (fun A _ => indicator A) ?_ ?_ ?_
    · intro A hA
      rw [Finset.mem_filter, Finset.mem_powersetCard] at hA
      rw [Finset.mem_filter, mem_tetradSet_iff]
      exact ⟨⟨by rw [hammingWeight_indicator, hA.1.2], hA.2⟩,
        by rw [support_indicator]; exact hA.1.1⟩
    · intro A₁ _ A₂ _ h
      exact indicator_injective h
    · intro e₁ he1
      rw [Finset.mem_filter, mem_tetradSet_iff] at he1
      refine ⟨support e₁, ?_, indicator_support e₁⟩
      rw [Finset.mem_filter, Finset.mem_powersetCard]
      refine ⟨⟨he1.2, he1.1.1⟩, ?_⟩
      rw [indicator_support]
      exact he1.1.2
  rw [hbij, Finset.card_filter]

private theorem sum_countOctadSyndrome_s {s : Message} (hs : s ∈ ambiguousSyndromes) :
    (∑ c ∈ octads, countOctadSyndrome c s) = 30 := by
  calc
    (∑ c ∈ octads, countOctadSyndrome c s)
      = ∑ c ∈ octads, ∑ e₁ ∈ tetradSet s, if support e₁ ⊆ support c then 1 else 0 :=
        Finset.sum_congr rfl (fun c _ => countOctadSyndrome_eq_sum_tetradSet s c)
    _ = ∑ e₁ ∈ tetradSet s, ∑ c ∈ octads, if support e₁ ⊆ support c then 1 else 0 :=
        Finset.sum_comm
    _ = ∑ _e₁ ∈ tetradSet s, 5 := by
        refine Finset.sum_congr rfl fun e₁ he1 => ?_
        rw [← Finset.card_filter]
        rcases (mem_tetradSet_iff s e₁).mp he1 with ⟨hw1, hs1⟩
        have hbij2 :
            ((tetradSet s).erase e₁).card =
              (octads.filter fun c => support e₁ ⊆ support c).card := by
          refine Finset.card_bij (fun e₂ _ => e₁ + e₂) ?_ ?_ ?_
          · intro e₂ he2
            rw [Finset.mem_erase] at he2
            have hne : e₁ ≠ e₂ := he2.1.symm
            have he2_mem : e₂ ∈ tetradSet s := he2.2
            rcases (mem_tetradSet_iff s e₂).mp he2_mem with ⟨hw2, hs2⟩
            have hdisj := tetradSet_disjoint he1 he2_mem hne
            have hker : syndrome (e₁ + e₂) = 0 := by
              rw [syndrome_add, hs1, hs2, word_add_self]
            have hcode : e₁ + e₂ ∈ InfoGeometry.Combinatorics.ExtendedBinaryGolay.code :=
              (mem_code_iff_mem_codeSubmodule _).mpr ((syndrome_eq_zero_iff _).mp hker)
            have hinter := hammingWeight_add_twice_inter e₁ e₂
            have hinter0 : (support e₁ ∩ support e₂).card = 0 := by
              rw [Finset.disjoint_iff_inter_eq_empty.mp hdisj, Finset.card_empty]
            rw [hw1, hw2, hinter0] at hinter
            have h8 : hammingWeight (e₁ + e₂) = 8 := by omega
            rw [Finset.mem_filter, mem_octads_iff]
            refine ⟨⟨hcode, h8⟩, ?_⟩
            intro i hi
            have hi2 : i ∉ support e₂ := Finset.disjoint_left.mp hdisj hi
            rw [mem_support_iff] at hi ⊢
            have he2_0 : e₂ i = 0 := by
              by_contra hne2
              exact hi2 ((mem_support_iff e₂ i).mpr hne2)
            change e₁ i + e₂ i ≠ 0
            rw [he2_0, add_zero]
            exact hi
          · intro e₂ _ e₂' _ heq
            have := congrArg (fun x => e₁ + x) heq
            simpa [add_left_comm, add_assoc, word24_add_self] using this
          · intro c hc
            rw [Finset.mem_filter, mem_octads_iff] at hc
            rcases hc with ⟨⟨hc_code, hc_wt⟩, hsub⟩
            have hc_syn : syndrome c = 0 :=
              (syndrome_eq_zero_iff c).mpr ((mem_code_iff_mem_codeSubmodule c).mp hc_code)
            have hsup2 : support (c + e₁) = support c \ support e₁ := by
              ext i
              rw [mem_support_iff, Finset.mem_sdiff, mem_support_iff, mem_support_iff]
              by_cases hie : e₁ i = 0
              · simp [hie]
              · have h1 : e₁ i = 1 := by
                  have h01 : ∀ x : F₂, x = 0 ∨ x = 1 := by decide
                  rcases h01 (e₁ i) with hz | ho
                  · exact (hie hz).elim
                  · exact ho
                have hic : c i ≠ 0 := (mem_support_iff c i).mp (hsub ((mem_support_iff e₁ i).mpr hie))
                have hc1 : c i = 1 := by
                  have h01 : ∀ x : F₂, x = 0 ∨ x = 1 := by decide
                  rcases h01 (c i) with hz | ho
                  · exact (hic hz).elim
                  · exact ho
                simp [h1, hc1, F₂_add_self]
            have hwt2 : hammingWeight (c + e₁) = 4 := by
              rw [hammingWeight_eq_card_support, hsup2, Finset.card_sdiff_of_subset hsub,
                ← hammingWeight_eq_card_support, hc_wt, ← hammingWeight_eq_card_support, hw1]
            have hsyn2 : syndrome (c + e₁) = s := by
              rw [syndrome_add, hc_syn, zero_add, hs1]
            have hne : c + e₁ ≠ e₁ := by
              intro h0
              have hc0 : c = 0 := by
                have := congrArg (fun x => x + e₁) h0
                simpa [add_assoc, word24_add_self] using this
              rw [hc0] at hc_wt
              simp [hammingWeight] at hc_wt
            refine ⟨c + e₁, Finset.mem_erase.mpr ⟨hne, (mem_tetradSet_iff s _).mpr ⟨hwt2, hsyn2⟩⟩, ?_⟩
            calc
              e₁ + (c + e₁) = c + (e₁ + e₁) := by ac_rfl
              _ = c := by rw [word24_add_self, add_zero]
        rw [← hbij2, Finset.card_erase_of_mem he1, tetradSet_card hs]
    _ = (tetradSet s).card * 5 := by rw [Finset.sum_const, smul_eq_mul]
    _ = 30 := by rw [tetradSet_card hs]

private theorem sum_countOctadSyndrome_rhs :
    (∑ c ∈ octads, ∑ s ∈ ambiguousSyndromes, countOctadSyndrome c s) = 1771 * 30 := by
  rw [Finset.sum_comm]
  calc
    (∑ s ∈ ambiguousSyndromes, ∑ c ∈ octads, countOctadSyndrome c s)
      = ∑ _s ∈ ambiguousSyndromes, 30 := Finset.sum_congr rfl fun s hs => sum_countOctadSyndrome_s hs
    _ = ambiguousSyndromes.card * 30 := sum_const_nat ambiguousSyndromes 30
    _ = 1771 * 30 := congrArg (· * 30) card_ambiguousSyndromes

theorem octads_card_from_sextets : octads.card = 759 := by
  have heq : 70 * octads.card = 1771 * 30 :=
    sum_countOctadSyndrome_lhs.symm.trans sum_countOctadSyndrome_rhs
  generalize octads.card = x at heq ⊢
  omega

theorem octads_card : octads.card = 759 := octads_card_from_sextets

theorem weightCount_zero : weightCount 0 = 1 := by
  rw [weightCount_eq_encodedWeightCount]
  exact encoded_weight_data.1

theorem weightCount_eight : weightCount 8 = 759 := by
  rw [weightCount_eq_encodedWeightCount]
  exact encoded_weight_data.2.1

theorem weightCount_twelve : weightCount 12 = 2576 := by
  rw [weightCount_eq_encodedWeightCount]
  exact encoded_weight_data.2.2.1

theorem weightCount_sixteen : weightCount 16 = 759 := by
  rw [weightCount_eq_encodedWeightCount]
  exact encoded_weight_data.2.2.2.1

theorem weightCount_twentyfour : weightCount 24 = 1 := by
  rw [weightCount_eq_encodedWeightCount]
  exact encoded_weight_data.2.2.2.2.1

theorem weightCount_complement (k : ℕ) (hk : k ≤ 24) :
    weightCount (24 - k) = weightCount k := by
  unfold weightCount
  symm
  refine Finset.card_bij (fun c _ => c + 1) ?_ ?_ ?_
  · intro c hc
    rcases Finset.mem_filter.mp hc with ⟨hc_code, hc_wt⟩
    have hc1 : c + 1 ∈ InfoGeometry.Combinatorics.ExtendedBinaryGolay.code := by
      rw [mem_code_iff_mem_codeSubmodule] at hc_code ⊢
      exact codeSubmodule.add_mem hc_code one_mem_codeSubmodule
    have hwt1 : hammingWeight (c + 1) = 24 - k := by
      have hsup : support (c + 1) = Finset.univ \ support c := by
        ext i
        rw [mem_support_iff]
        simp only [Finset.mem_sdiff, Finset.mem_univ, true_and, mem_support_iff, Pi.add_apply,
          Pi.one_apply]
        have h01 : ∀ x : F₂, x = 0 ∨ x = 1 := by decide
        rcases h01 (c i) with hz | ho
        · simp [hz]
        · simp [ho, F₂_add_self]
      rw [hammingWeight_eq_card_support, hsup]
      have hadd := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ (support c))
      rw [Finset.card_univ, Fintype.card_fin] at hadd
      have hwtc : (support c).card = k := hc_wt
      omega
    exact Finset.mem_filter.mpr ⟨hc1, hwt1⟩
  · intro c₁ _ c₂ _ heq
    have := congrArg (fun x => x + 1) heq
    simpa [add_assoc, word24_add_self] using this
  · intro d hd
    rcases Finset.mem_filter.mp hd with ⟨hd_code, hd_wt⟩
    have hd1 : d + 1 ∈ InfoGeometry.Combinatorics.ExtendedBinaryGolay.code := by
      rw [mem_code_iff_mem_codeSubmodule] at hd_code ⊢
      exact codeSubmodule.add_mem hd_code one_mem_codeSubmodule
    have hwt1 : hammingWeight (d + 1) = k := by
      have hsup : support (d + 1) = Finset.univ \ support d := by
        ext i
        rw [mem_support_iff]
        simp only [Finset.mem_sdiff, Finset.mem_univ, true_and, mem_support_iff, Pi.add_apply,
          Pi.one_apply]
        have h01 : ∀ x : F₂, x = 0 ∨ x = 1 := by decide
        rcases h01 (d i) with hz | ho
        · simp [hz]
        · simp [ho, F₂_add_self]
      rw [hammingWeight_eq_card_support, hsup]
      have hadd := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ (support d))
      rw [Finset.card_univ, Fintype.card_fin] at hadd
      have hwtd : (support d).card = 24 - k := hd_wt
      omega
    refine ⟨d + 1, Finset.mem_filter.mpr ⟨hd1, hwt1⟩, ?_⟩
    simp [add_assoc, word24_add_self]

theorem golay_weight_enumerator_coeffs :
    weightCount 0 = 1 ∧
    weightCount 8 = 759 ∧
    weightCount 12 = 2576 ∧
    weightCount 16 = 759 ∧
    weightCount 24 = 1 :=
  ⟨weightCount_zero, weightCount_eight, weightCount_twelve,
    weightCount_sixteen, weightCount_twentyfour⟩

private theorem poly_sum_X_pow_coeff (S : Finset Word24) (n : ℕ) :
    (∑ c ∈ S, (Polynomial.X ^ hammingWeight c : Polynomial ℕ)).coeff n =
      (S.filter fun c => hammingWeight c = n).card := by
  rw [Polynomial.finsetSum_coeff]
  calc
    (∑ c ∈ S, (Polynomial.X ^ hammingWeight c : Polynomial ℕ).coeff n)
      = ∑ c ∈ S, if hammingWeight c = n then (1 : ℕ) else 0 := by
        refine Finset.sum_congr rfl fun c _ => ?_
        rw [Polynomial.coeff_X_pow]
        by_cases h : hammingWeight c = n
        · simp [h]
        · simp [h, Ne.symm h]
    _ = (S.filter fun c => hammingWeight c = n).card := by
        rw [Finset.card_filter]

private theorem weightEnumeratorPoly_coeff (n : ℕ) :
    weightEnumeratorPoly.coeff n = weightCount n := by
  rw [weightEnumeratorPoly, weightCount]
  exact poly_sum_X_pow_coeff code n

private theorem weightCount_eq_zero_of_not_mem {n : ℕ}
    (h0 : n ≠ 0) (h8 : n ≠ 8) (h12 : n ≠ 12) (h16 : n ≠ 16) (h24 : n ≠ 24) :
    weightCount n = 0 := by
  unfold weightCount
  rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro c hc hwt
  rcases Finset.mem_image.mp hc with ⟨m, -, rfl⟩
  have hw := encoded_weight_data.2.2.2.2.2 m
  rcases hw with hw | hw | hw | hw | hw
  · exact h0 (hwt.symm.trans hw)
  · exact h8 (hwt.symm.trans hw)
  · exact h12 (hwt.symm.trans hw)
  · exact h16 (hwt.symm.trans hw)
  · exact h24 (hwt.symm.trans hw)

set_option maxRecDepth 4096 in
theorem weightEnumeratorPoly_eq :
    weightEnumeratorPoly =
      1 + 759 * Polynomial.X ^ 8 + 2576 * Polynomial.X ^ 12 +
        759 * Polynomial.X ^ 16 + Polynomial.X ^ 24 := by
  ext n
  have hmul : ∀ (a k n : ℕ),
      ((Polynomial.C a) * Polynomial.X ^ k : Polynomial ℕ).coeff n =
        if n = k then a else 0 := by
    intro a k n
    rw [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
    split_ifs <;> simp
  have hC_small : ∀ a : ℕ, a ≤ 200 → Polynomial.C a = (a : Polynomial ℕ) := fun a _ =>
    Polynomial.C_eq_natCast a
  have h759 : (759 : Polynomial ℕ) = Polynomial.C 759 := by
    have hn : (759 : ℕ) = 23 * 33 := by decide
    have hp : (759 : Polynomial ℕ) = (23 : Polynomial ℕ) * 33 := by norm_num
    rw [hp, hn, map_mul, hC_small 23 (by decide), hC_small 33 (by decide),
      Nat.cast_ofNat, Nat.cast_ofNat]
  have h2576 : (2576 : Polynomial ℕ) = Polynomial.C 2576 := by
    have hn : (2576 : ℕ) = 16 * 161 := by decide
    have hp : (2576 : Polynomial ℕ) = (16 : Polynomial ℕ) * 161 := by norm_num
    rw [hp, hn, map_mul, hC_small 16 (by decide), hC_small 161 (by decide),
      Nat.cast_ofNat, Nat.cast_ofNat]
  have hrhs :
      (1 + 759 * Polynomial.X ^ 8 + 2576 * Polynomial.X ^ 12 +
          759 * Polynomial.X ^ 16 + Polynomial.X ^ 24 : Polynomial ℕ).coeff n =
        (1 + Polynomial.C 759 * Polynomial.X ^ 8 + Polynomial.C 2576 * Polynomial.X ^ 12 +
          Polynomial.C 759 * Polynomial.X ^ 16 + Polynomial.X ^ 24).coeff n := by
    rw [h759, h2576]
  rw [weightEnumeratorPoly_coeff n, hrhs]
  simp only [Polynomial.coeff_add, Polynomial.coeff_one, hmul, Polynomial.coeff_X_pow]
  by_cases h0 : n = 0
  · subst h0; rw [weightCount_zero]; decide
  · by_cases h8 : n = 8
    · subst h8; rw [weightCount_eight]; decide
    · by_cases h12 : n = 12
      · subst h12; rw [weightCount_twelve]; norm_num
      · by_cases h16 : n = 16
        · subst h16; rw [weightCount_sixteen]; decide
        · by_cases h24 : n = 24
          · subst h24; rw [weightCount_twentyfour]; decide
          · rw [weightCount_eq_zero_of_not_mem h0 h8 h12 h16 h24]
            simp [h0, h8, h12, h16, h24]

/-- Constructive proof of the Steiner system `S(5, 8, 24)` from sextet coverage. -/
theorem golay_steiner (F : Finset (Fin 24)) (hf : F.card = 5) :
    ∃! O : Finset (Fin 24), O.card = 8 ∧ indicator O ∈ codeSubmodule ∧ F ⊆ O := by
  have hne : F.Nonempty := Finset.card_pos.mp (by omega)
  rcases hne with ⟨p, hp⟩
  let T : Finset (Fin 24) := F.erase p
  have hT_card : T.card = 4 := by
    rw [Finset.card_erase_of_mem hp, hf]
  have hsyn_amb : syndrome (indicator T) ∈ ambiguousSyndromes :=
    syndrome_mem_ambiguous_of_weight_four (by rw [hammingWeight_indicator, hT_card])
  rcases tetradSet_covers hsyn_amb p with ⟨e₂, ⟨he2_mem, hp_sup⟩, _⟩
  rcases (mem_tetradSet_iff (syndrome (indicator T)) e₂).mp he2_mem with ⟨he2_wt, he2_syn⟩
  have hne_ind : indicator T ≠ e₂ := by
    intro heq
    have hp_T : p ∈ support (indicator T) := heq ▸ hp_sup
    rw [support_indicator] at hp_T
    exact (Finset.notMem_erase p F) hp_T
  have hT_tet : indicator T ∈ tetradSet (syndrome (indicator T)) :=
    (mem_tetradSet_iff _ _).mpr ⟨by rw [hammingWeight_indicator, hT_card], rfl⟩
  have hdisj : Disjoint (support (indicator T)) (support e₂) :=
    tetradSet_disjoint hT_tet he2_mem hne_ind
  rw [support_indicator] at hdisj
  let O : Finset (Fin 24) := T ∪ support e₂
  have hO_card : O.card = 8 := by
    rw [Finset.card_union_of_disjoint hdisj, hT_card, ← hammingWeight_eq_card_support, he2_wt]
  have hO_ind : indicator O = indicator T + e₂ := by
    ext i
    by_cases hiT : i ∈ T
    · have hie : i ∉ support e₂ := Finset.disjoint_left.mp hdisj hiT
      have he2_0 : e₂ i = 0 := by
        by_contra h
        exact hie ((mem_support_iff e₂ i).mpr h)
      have hiO : i ∈ O := Finset.mem_union_left _ hiT
      simp [indicator, hiO, hiT, he2_0]
    · by_cases hie : i ∈ support e₂
      · have hiO : i ∈ O := Finset.mem_union_right _ hie
        have he2_1 : e₂ i = 1 := by
          have h01 : ∀ x : F₂, x = 0 ∨ x = 1 := by decide
          rcases h01 (e₂ i) with hz | ho
          · exact ((mem_support_iff e₂ i).mp hie hz).elim
          · exact ho
        simp [indicator, hiO, hiT, he2_1]
      · have hiO : i ∉ O := fun h => (Finset.mem_union.mp h).elim hiT hie
        have he2_0 : e₂ i = 0 := by
          by_contra h
          exact hie ((mem_support_iff e₂ i).mpr h)
        simp [indicator, hiO, hiT, he2_0]
  have hO_mem : indicator O ∈ codeSubmodule := by
    rw [← syndrome_eq_zero_iff, hO_ind, syndrome_add, he2_syn, word_add_self]
  have hFO : F ⊆ O := by
    intro q hq
    by_cases hqp : q = p
    · subst hqp
      exact Finset.mem_union_right _ hp_sup
    · exact Finset.mem_union_left _ (Finset.mem_erase.mpr ⟨hqp, hq⟩)
  refine ⟨O, ⟨hO_card, hO_mem, hFO⟩, ?_⟩
  rintro O' ⟨hO'_card, hO'_mem, hFO'⟩
  by_contra hne_O
  have hne_ind' : indicator O' ≠ indicator O := fun heq => hne_O (indicator_injective heq)
  have hdiff_ne : indicator O' + indicator O ≠ 0 := by
    intro h0
    apply hne_ind'
    have := congrArg (fun x => x + indicator O) h0
    simpa [add_assoc, word24_add_self] using this
  have hcode_diff : indicator O' + indicator O ∈ codeSubmodule :=
    codeSubmodule.add_mem hO'_mem hO_mem
  rcases hcode_diff with ⟨m, hm⟩
  change encode m = indicator O' + indicator O at hm
  have h8 : 8 ≤ hammingWeight (indicator O' + indicator O) := by
    rw [← hm]
    exact minimumWeight_encode_finite m (by rw [hm]; exact hdiff_ne)
  have hinter := hammingWeight_add_twice_inter (indicator O') (indicator O)
  rw [hammingWeight_indicator, hammingWeight_indicator, support_indicator, support_indicator,
    hO'_card, hO_card] at hinter
  have hsub_inter : F ⊆ O' ∩ O := Finset.subset_inter hFO' hFO
  have h5 : 5 ≤ (O' ∩ O).card := hf ▸ Finset.card_le_card hsub_inter
  omega

/-- Octads containing a prescribed coordinate subset `S`. -/
def containingOctads (S : Finset (Fin 24)) : Finset Word24 :=
  octads.filter fun c => S ⊆ support c

theorem containingOctads_mul_choose (S : Finset (Fin 24)) (hS : S.card ≤ 5) :
    (containingOctads S).card * Nat.choose (8 - S.card) (5 - S.card) =
      Nat.choose (24 - S.card) (5 - S.card) := by
  let FSet : Finset (Finset (Fin 24)) :=
    (Finset.powersetCard 5 (Finset.univ : Finset (Fin 24))).filter fun F => S ⊆ F
  have hFSet_lhs :
      FSet.card = (containingOctads S).card * Nat.choose (8 - S.card) (5 - S.card) := by
    let fiberF : Word24 → Finset (Finset (Fin 24)) :=
      fun c => (Finset.powersetCard 5 (support c)).filter fun F => S ⊆ F
    have hpart : FSet = (containingOctads S).biUnion fiberF := by
      ext F
      simp only [FSet, Finset.mem_filter, Finset.mem_powersetCard, Finset.subset_univ, true_and,
        Finset.mem_biUnion, containingOctads, fiberF, mem_octads_iff]
      constructor
      · rintro ⟨hF5, hSF⟩
        rcases golay_steiner F hF5 with ⟨O, ⟨hO8, hOmem, hFO⟩, _⟩
        refine ⟨indicator O, ⟨⟨(mem_code_iff_mem_codeSubmodule _).mpr hOmem, ?_⟩, ?_⟩, ?_, hSF⟩
        · rw [hammingWeight_indicator, hO8]
        · rw [support_indicator]; exact hSF.trans hFO
        · rw [support_indicator]; exact ⟨hFO, hF5⟩
      · rintro ⟨c, ⟨⟨_, _⟩, _⟩, ⟨_, hF5⟩, hSF⟩
        exact ⟨hF5, hSF⟩
    rw [hpart, Finset.card_biUnion]
    · calc
        ∑ c ∈ containingOctads S, (fiberF c).card
          = ∑ _c ∈ containingOctads S, Nat.choose (8 - S.card) (5 - S.card) := by
              refine Finset.sum_congr rfl fun c hc => ?_
              have hSc : S ⊆ support c := (Finset.mem_filter.mp hc).2
              have hc_oct : c ∈ octads := (Finset.mem_filter.mp hc).1
              have hc8 : (support c).card = 8 := ((mem_octads_iff c).mp hc_oct).2
              have hbij : (fiberF c).card = (Finset.powersetCard (5 - S.card) (support c \ S)).card := by
                refine Finset.card_bij (fun F _ => F \ S) ?_ ?_ ?_
                · intro F hF
                  simp only [fiberF, Finset.mem_filter, Finset.mem_powersetCard] at hF
                  rw [Finset.mem_powersetCard]
                  refine ⟨Finset.sdiff_subset_sdiff hF.1.1 Finset.Subset.rfl, ?_⟩
                  have hadd := Finset.card_sdiff_add_card_eq_card hF.2
                  rw [hF.1.2] at hadd
                  omega
                · intro F₁ hF1 F₂ hF2 heq
                  simp only [fiberF, Finset.mem_filter, Finset.mem_powersetCard] at hF1 hF2
                  rw [← Finset.sdiff_union_of_subset hF1.2, ← Finset.sdiff_union_of_subset hF2.2, heq]
                · intro U hU
                  rw [Finset.mem_powersetCard] at hU
                  have hdisj_U : Disjoint S U := by
                    rw [Finset.disjoint_left]
                    intro x hxS hxU
                    exact (Finset.mem_sdiff.mp (hU.1 hxU)).2 hxS
                  refine ⟨S ∪ U, ?_, ?_⟩
                  · simp only [fiberF, Finset.mem_filter, Finset.mem_powersetCard]
                    refine ⟨⟨Finset.union_subset hSc (hU.1.trans Finset.sdiff_subset), ?_⟩,
                      Finset.subset_union_left⟩
                    rw [Finset.card_union_of_disjoint hdisj_U, hU.2]
                    omega
                  · ext x
                    simp only [Finset.mem_sdiff, Finset.mem_union]
                    constructor
                    · rintro ⟨hxS | hxU, hnot⟩
                      · exact (hnot hxS).elim
                      · exact hxU
                    · intro hxU
                      exact ⟨Or.inr hxU, fun hxS => (Finset.disjoint_left.mp hdisj_U) hxS hxU⟩
              rw [hbij, Finset.card_powersetCard]
              have hdiff : (support c \ S).card = 8 - S.card := by
                have hadd := Finset.card_sdiff_add_card_eq_card hSc
                rw [hc8] at hadd
                omega
              rw [hdiff]
        _ = (containingOctads S).card * Nat.choose (8 - S.card) (5 - S.card) := by
              rw [Finset.sum_const, smul_eq_mul]
    · intro c₁ hc₁ c₂ hc₂ hne
      rw [Function.onFun, Finset.disjoint_left]
      intro F hF1 hF2
      simp only [fiberF, Finset.mem_filter, Finset.mem_powersetCard] at hF1 hF2
      have hc1_oct := ((mem_octads_iff c₁).mp (Finset.mem_filter.mp hc₁).1)
      have hc2_oct := ((mem_octads_iff c₂).mp (Finset.mem_filter.mp hc₂).1)
      rcases golay_steiner F hF1.1.2 with ⟨O, _, huniq⟩
      have hO1 : support c₁ = O := huniq (support c₁)
        ⟨hc1_oct.2, by rw [indicator_support]; exact (mem_code_iff_mem_codeSubmodule _).mp hc1_oct.1,
          hF1.1.1⟩
      have hO2 : support c₂ = O := huniq (support c₂)
        ⟨hc2_oct.2, by rw [indicator_support]; exact (mem_code_iff_mem_codeSubmodule _).mp hc2_oct.1,
          hF2.1.1⟩
      exact hne (support_injective (hO1.trans hO2.symm))
  have hFSet_rhs : FSet.card = Nat.choose (24 - S.card) (5 - S.card) := by
    have hbij : FSet.card =
        (Finset.powersetCard (5 - S.card) (Finset.univ \ S)).card := by
      refine Finset.card_bij (fun F _ => F \ S) ?_ ?_ ?_
      · intro F hF
        simp only [FSet, Finset.mem_filter, Finset.mem_powersetCard, Finset.subset_univ,
          true_and] at hF
        rw [Finset.mem_powersetCard]
        refine ⟨Finset.sdiff_subset_sdiff (Finset.subset_univ _) Finset.Subset.rfl, ?_⟩
        have hadd := Finset.card_sdiff_add_card_eq_card hF.2
        rw [hF.1] at hadd
        omega
      · intro F₁ hF1 F₂ hF2 heq
        simp only [FSet, Finset.mem_filter] at hF1 hF2
        rw [← Finset.sdiff_union_of_subset hF1.2, ← Finset.sdiff_union_of_subset hF2.2, heq]
      · intro U hU
        rw [Finset.mem_powersetCard] at hU
        have hdisj_U : Disjoint S U := by
          rw [Finset.disjoint_left]
          intro x hxS hxU
          exact (Finset.mem_sdiff.mp (hU.1 hxU)).2 hxS
        refine ⟨S ∪ U, ?_, ?_⟩
        · simp only [FSet, Finset.mem_filter, Finset.mem_powersetCard, Finset.subset_univ,
            true_and]
          refine ⟨?_, Finset.subset_union_left⟩
          rw [Finset.card_union_of_disjoint hdisj_U, hU.2]
          omega
        · ext x
          simp only [Finset.mem_sdiff, Finset.mem_union]
          constructor
          · rintro ⟨hxS | hxU, hnot⟩
            · exact (hnot hxS).elim
            · exact hxU
          · intro hxU
            exact ⟨Or.inr hxU, fun hxS => (Finset.disjoint_left.mp hdisj_U) hxS hxU⟩
    rw [hbij, Finset.card_powersetCard]
    have hdiff : ((Finset.univ : Finset (Fin 24)) \ S).card = 24 - S.card := by
      have hadd := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ S)
      rw [Finset.card_univ, Fintype.card_fin] at hadd
      omega
    rw [hdiff]
  exact hFSet_lhs.symm.trans hFSet_rhs

theorem card_containingOctads_of_card (S : Finset (Fin 24)) (j : ℕ) (hj : j ≤ 5)
    (hS : S.card = j) :
    (containingOctads S).card * Nat.choose (8 - j) (5 - j) =
      Nat.choose (24 - j) (5 - j) := by
  have h := containingOctads_mul_choose S (hS ▸ hj)
  rwa [hS] at h

theorem card_containingOctads_zero : (containingOctads ∅).card = 759 := by
  have h : containingOctads ∅ = octads := by
    ext c
    simp [containingOctads]
  rw [h, octads_card]

theorem card_containingOctads_one (i : Fin 24) : (containingOctads {i}).card = 253 := by
  have h := card_containingOctads_of_card {i} 1 (by omega) (Finset.card_singleton i)
  have h1 : Nat.choose 7 4 = 35 := by decide
  have h2 : Nat.choose 23 4 = 8855 := by
    have hm := Nat.descFactorial_eq_factorial_mul_choose 23 4
    have hd : Nat.descFactorial 23 4 = 23 * 22 * 21 * 20 := by
      simp [Nat.descFactorial_succ, Nat.descFactorial_zero]
    have hf : Nat.factorial 4 = 24 := by decide
    rw [hd, hf] at hm
    omega
  dsimp at h
  rw [h1, h2] at h
  generalize hx : (containingOctads {i}).card = x at h
  omega

theorem card_containingOctads_two {i j : Fin 24} (hij : i ≠ j) :
    (containingOctads {i, j}).card = 77 := by
  have h := card_containingOctads_of_card {i, j} 2 (by omega) (Finset.card_pair hij)
  have h1 : Nat.choose 6 3 = 20 := by decide
  have h2 : Nat.choose 22 3 = 1540 := by
    have hm := Nat.descFactorial_eq_factorial_mul_choose 22 3
    have hd : Nat.descFactorial 22 3 = 22 * 21 * 20 := by
      simp [Nat.descFactorial_succ, Nat.descFactorial_zero]
    have hf : Nat.factorial 3 = 6 := by decide
    rw [hd, hf] at hm
    omega
  dsimp at h
  rw [h1, h2] at h
  generalize hx : (containingOctads {i, j}).card = x at h
  omega

theorem card_containingOctads_three (S : Finset (Fin 24)) (hS : S.card = 3) :
    (containingOctads S).card = 21 := by
  have h := card_containingOctads_of_card S 3 (by omega) hS
  have h1 : Nat.choose 5 2 = 10 := by decide
  have h2 : Nat.choose 21 2 = 210 := by
    have hm := Nat.descFactorial_eq_factorial_mul_choose 21 2
    have hd : Nat.descFactorial 21 2 = 21 * 20 := by
      simp [Nat.descFactorial_succ, Nat.descFactorial_zero]
    have hf : Nat.factorial 2 = 2 := by decide
    rw [hd, hf] at hm
    omega
  dsimp at h
  rw [h1, h2] at h
  generalize hx : (containingOctads S).card = x at h
  omega

theorem card_containingOctads_four (S : Finset (Fin 24)) (hS : S.card = 4) :
    (containingOctads S).card = 5 := by
  have h := card_containingOctads_of_card S 4 (by omega) hS
  have h1 : Nat.choose 4 1 = 4 := by decide
  have h2 : Nat.choose 20 1 = 20 := Nat.choose_one_right 20
  dsimp at h
  rw [h1, h2] at h
  generalize hx : (containingOctads S).card = x at h
  omega

theorem card_containingOctads_five (S : Finset (Fin 24)) (hS : S.card = 5) :
    (containingOctads S).card = 1 := by
  have h := card_containingOctads_of_card S 5 (by omega) hS
  simp at h
  exact h

/-- Point–octad incidence Gram matrix `(B Bᵀ)_{ij}`. -/
noncomputable def incidenceGram (i j : Fin 24) : ℝ :=
  ∑ c ∈ octads, (if i ∈ support c then (1 : ℝ) else 0) * (if j ∈ support c then (1 : ℝ) else 0)

theorem incidenceGram_eq (i j : Fin 24) :
    incidenceGram i j = if i = j then 253 else 77 := by
  unfold incidenceGram
  have hsum :
      (∑ c ∈ octads,
        (if i ∈ support c then (1 : ℝ) else 0) * (if j ∈ support c then (1 : ℝ) else 0)) =
      ((containingOctads {i, j}).card : ℝ) := by
    have hprod : ∀ c : Word24,
        (if i ∈ support c then (1 : ℝ) else 0) * (if j ∈ support c then (1 : ℝ) else 0) =
          if ({i, j} : Finset (Fin 24)) ⊆ support c then (1 : ℝ) else 0 := by
      intro c
      by_cases hi : i ∈ support c <;> by_cases hj : j ∈ support c <;>
        simp [hi, hj, Finset.insert_subset_iff]
    calc
      (∑ c ∈ octads,
          (if i ∈ support c then (1 : ℝ) else 0) * (if j ∈ support c then (1 : ℝ) else 0))
        = ∑ c ∈ octads, if ({i, j} : Finset (Fin 24)) ⊆ support c then (1 : ℝ) else 0 := by
          refine Finset.sum_congr rfl fun c _ => hprod c
      _ = ∑ _c ∈ containingOctads {i, j}, (1 : ℝ) := by
          rw [containingOctads, Finset.sum_filter]
      _ = ((containingOctads {i, j}).card : ℝ) := by
          rw [Finset.sum_const, nsmul_eq_mul, mul_one]
  rw [hsum]
  by_cases hij : i = j
  · subst hij
    simp only [↓reduceIte, show ({i, i} : Finset (Fin 24)) = {i} by simp,
      card_containingOctads_one i]
    norm_num
  · simp only [hij, ↓reduceIte, card_containingOctads_two hij]
    norm_num

/-- Constant-direction orthogonal projector `Π₀ = J / 24`. -/
noncomputable def projConst (_i _j : Fin 24) : ℝ :=
  1 / 24

/-- Centered orthogonal projector `Π_⊥ = I - Π₀`. -/
noncomputable def projCentered (i j : Fin 24) : ℝ :=
  (if i = j then 1 else 0) - 1 / 24

/-- Normalized octad incidence Gram `P Pᵀ = B Bᵀ / (253 * 8)`. -/
noncomputable def normIncidenceGram (i j : Fin 24) : ℝ :=
  incidenceGram i j / 2024

theorem normIncidenceGram_spectral (i j : Fin 24) :
    normIncidenceGram i j = projConst i j + (2 / 23 : ℝ) * projCentered i j := by
  rw [normIncidenceGram, incidenceGram_eq, projConst, projCentered]
  by_cases hij : i = j <;> simp [hij] <;> norm_num

/-- Uniform-marginal rectangular Sinkhorn coupling `Γ_{i,c} = B_{i,c} / 6072`. -/
noncomputable def sinkhornCoupling (i : Fin 24) (c : Word24) : ℝ :=
  if i ∈ support c then 1 / 6072 else 0

theorem sinkhornCoupling_row_sum (i : Fin 24) :
    ∑ c ∈ octads, sinkhornCoupling i c = 1 / 24 := by
  unfold sinkhornCoupling
  rw [← Finset.sum_filter]
  have hfilt : (octads.filter fun c => i ∈ support c) = containingOctads {i} := by
    ext c
    simp [containingOctads]
  rw [hfilt, Finset.sum_const, nsmul_eq_mul, card_containingOctads_one i]
  norm_num

theorem sinkhornCoupling_col_sum {c : Word24} (hc : c ∈ octads) :
    ∑ i : Fin 24, sinkhornCoupling i c = 1 / 759 := by
  unfold sinkhornCoupling
  rw [← Finset.sum_filter]
  have hfilt : (Finset.univ.filter fun i : Fin 24 => i ∈ support c) = support c := by
    ext i; simp
  rw [hfilt, Finset.sum_const, nsmul_eq_mul, ← hammingWeight_eq_card_support,
    ((mem_octads_iff c).mp hc).2]
  norm_num

end InfoGeometry.Combinatorics.GolayOctads
