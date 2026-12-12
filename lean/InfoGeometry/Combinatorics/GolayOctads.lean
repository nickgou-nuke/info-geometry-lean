/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import InfoGeometry.Combinatorics.GolaySextets
import Mathlib.Data.Finset.Prod

/-!
# Weight distribution of the extended binary Golay code

Choosing an ordered pair of distinct tetrads in a sextet is equivalent
to marking four coordinates of an octad. Counting both sides gives 759
octads. Complementation and double evenness determine the other weights.
-/

namespace InfoGeometry.Combinatorics.GolayOctads
open ExtendedBinaryGolay GolaySystematic GolayLookup GolaySextets

def layer (k : ℕ) : Finset Word24 := code.filter fun c => hammingWeight c = k

private theorem mem_layer {k : ℕ} {c : Word24} :
    c ∈ layer k ↔ c ∈ code ∧ hammingWeight c = k := by
  rw [layer, Finset.mem_filter]

private def pairs : Finset (Word24 × Word24) :=
  emptySlots.biUnion fun s => (tetrads s).offDiag

private theorem count_pairs (E : Finset Message) (hE : E.card = 1771)
    (hh : ∀ s ∈ E, (tetrads s).card = 6) :
    (E.biUnion fun s => (tetrads s).offDiag).card = 53130 := by
  have h : ∀ s ∈ E, (tetrads s).offDiag.card = 30 := by
    intro s hs
    rw [Finset.offDiag_card, hh s hs]
  rw [Finset.card_biUnion]
  · rw [Finset.sum_congr rfl h, Finset.sum_const, nsmul_eq_mul, Nat.cast_id, hE]
    decide
  · intro s _ t _ hne
    change Disjoint (tetrads s).offDiag (tetrads t).offDiag
    apply Finset.disjoint_left.mpr
    intro q hs ht
    have h₁ : syndrome q.1 = s := (mem_tetrads.mp (Finset.mem_offDiag.mp hs).1).2
    have h₂ : syndrome q.1 = t := (mem_tetrads.mp (Finset.mem_offDiag.mp ht).1).2
    exact hne (h₁.symm.trans h₂)

private theorem pair_flag {s : Message} {e f : Word24}
    (he : e ∈ tetrads s) (hf : f ∈ tetrads s) (hne : e ≠ f) :
    (e - f) ∈ layer 8 ∧ support e ∈ Finset.powersetCard 4 (support (e - f)) := by
  have hd : Disjoint (support e) (support f) := disjoint_tetrads s he hf hne
  have hd' := Finset.disjoint_left.mp hd
  have eq : support (e - f) = support e ∪ support f := by
    ext i
    by_cases hi : e i = 0
    · simp [support, hi]
    · have hfi : f i = 0 := by
        by_contra hfi
        exact hd' (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩)
          (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hfi⟩)
      simp [support, hi, hfi]
  have hew : (support e).card = 4 := (mem_tetrads.mp he).1
  have hfw : (support f).card = 4 := (mem_tetrads.mp hf).1
  have hcode : e - f ∈ code := by
    rw [mem_code_iff_mem_codeSubmodule, ← zero_iff, syndrome_sub,
      (mem_tetrads.mp he).2, (mem_tetrads.mp hf).2, sub_self]
  refine ⟨mem_layer.mpr ⟨hcode, ?_⟩, Finset.mem_powersetCard.mpr ⟨?_, hew⟩⟩
  · change (support (e - f)).card = 8
    rw [eq, Finset.card_union_of_disjoint hd, hew, hfw]
  · rw [eq]
    exact Finset.subset_union_left

private theorem flag_pair {c : Word24} {t : Finset (Fin 24)}
    (hc : c ∈ layer 8) (ht : t ∈ Finset.powersetCard 4 (support c)) :
    ∃ s e f, s ∈ emptySlots ∧ (e, f) ∈ (tetrads s).offDiag ∧ e - f = c ∧ support e = t := by
  obtain ⟨hcode, hw⟩ := mem_layer.mp hc
  obtain ⟨hsub, hcard⟩ := Finset.mem_powersetCard.mp ht
  let e : Word24 := fun i => if i ∈ t then c i else 0
  let f := e - c
  have he : support e = t := by
    ext i
    by_cases hi : i ∈ t
    · have hci : c i ≠ 0 := (Finset.mem_filter.mp (hsub hi)).2
      simp [support, e, hi, hci]
    · simp [support, e, hi]
  have hf : support f = support c \ t := by
    ext i
    by_cases hi : i ∈ t <;> simp [support, f, e, hi]
  have hew : hammingWeight e = 4 := by
    change (support e).card = 4
    rw [he, hcard]
  have hfw : hammingWeight f = 4 := by
    change (support f).card = 4
    change (support c).card = 8 at hw
    rw [hf, Finset.card_sdiff_of_subset hsub, hw, hcard]
  have hs : syndrome f = syndrome e := by
    have hz := (zero_iff _).mpr ((mem_code_iff_mem_codeSubmodule _).mp hcode)
    rw [show f = e - c from rfl, syndrome_sub, hz, sub_zero]
  have eq : e - f = c := sub_sub_cancel _ _
  have hne : e ≠ f := by
    intro h
    have hz : c = 0 := by rw [← eq, h, sub_self]
    change hammingNorm c = 8 at hw
    rw [hz, hammingNorm_zero] at hw
    exact (by decide : ¬ (0 : ℕ) = 8) hw
  exact ⟨syndrome e, e, f, weight_four_slot hew, Finset.mem_offDiag.mpr
    ⟨mem_tetrads.mpr ⟨hew, rfl⟩, mem_tetrads.mpr ⟨hfw, hs⟩, hne⟩, eq, he⟩

private theorem pair_data (ps : Finset (Word24 × Word24))
    (spec : ∀ p, p ∈ ps ↔ ∃ s ∈ emptySlots, p ∈ (tetrads s).offDiag)
    {p : Word24 × Word24} (hp : p ∈ ps) :
    p.1 - p.2 ∈ layer 8 ∧ support p.1 ∈ Finset.powersetCard 4 (support (p.1 - p.2)) := by
  obtain ⟨s, _, hs⟩ := (spec _).mp hp
  obtain ⟨he, hf, hne⟩ := Finset.mem_offDiag.mp hs
  exact pair_flag he hf hne

private theorem marked_count (ps : Finset (Word24 × Word24))
    (spec : ∀ p, p ∈ ps ↔ ∃ s ∈ emptySlots, p ∈ (tetrads s).offDiag)
    (c : Word24) (hc : c ∈ layer 8) :
    (ps.filter fun p => p.1 - p.2 = c).card = 70 := by
  have count : (Finset.powersetCard 4 (support c)).card = 70 := by
    have hw : (support c).card = 8 := (mem_layer.mp hc).2
    rw [Finset.card_powersetCard, hw]
    decide
  rw [← count]
  refine Finset.card_bij (fun p _ => support p.1) ?_ ?_ ?_
  · intro p hp
    obtain ⟨h, eq⟩ := Finset.mem_filter.mp hp
    rw [← eq]
    exact (pair_data ps spec h).2
  · rintro ⟨e, f⟩ hp ⟨e', f'⟩ hp' h
    have hsub : e - f = e' - f' :=
      (Finset.mem_filter.mp hp).2.trans (Finset.mem_filter.mp hp').2.symm
    change support e = support e' at h
    have he : e = e' := by
      funext i
      have hi : i ∈ support e ↔ i ∈ support e' := by rw [h]
      have binary : ∀ a b : F₂, (a ≠ 0 ↔ b ≠ 0) → a = b := by decide
      exact binary _ _ (by simpa [support] using hi)
    subst e'
    have hf : f = f' := by
      have heq := congrArg (fun v => e - v) hsub
      simpa only [sub_sub_cancel] using heq
    rw [hf]
  · intro t ht
    obtain ⟨s, e, f, hs, hp, eq, he⟩ := flag_pair hc ht
    exact ⟨(e, f), Finset.mem_filter.mpr ⟨(spec _).mpr ⟨s, hs, hp⟩, eq⟩, he⟩

private theorem count_layer {α β : Type} [DecidableEq β] (ps : Finset α)
    (L : Finset β) (f : α → β) (count : ps.card = 53130)
    (maps : ∀ p ∈ ps, f p ∈ L)
    (fibers : ∀ c ∈ L, (ps.filter fun p => f p = c).card = 70) : L.card = 759 := by
  have h := Finset.card_eq_sum_card_fiberwise (s := ps) (t := L) (f := f)
    (fun p hp => maps p hp)
  rw [count, Finset.sum_congr rfl fibers, Finset.sum_const, nsmul_eq_mul,
    Nat.cast_id] at h
  omega

private theorem by_pairs (ps : Finset (Word24 × Word24))
    (spec : ∀ p, p ∈ ps ↔ ∃ s ∈ emptySlots, p ∈ (tetrads s).offDiag)
    (count : ps.card = 53130) : (layer 8).card = 759 :=
  count_layer ps (layer 8) (fun p => p.1 - p.2) count
    (fun _ hp => (pair_data ps spec hp).1) (marked_count ps spec)

theorem octads : (layer 8).card = 759 :=
  by_pairs pairs (by intro p; rw [pairs, Finset.mem_biUnion])
    (count_pairs emptySlots empty_card six_tetrads)

theorem complement_weight (c : Word24) : hammingWeight c + hammingWeight (1 - c) = 24 := by
  have h : support (1 - c) = Finset.univ \ support c := by
    ext i
    have binary : ∀ a : F₂, a = 0 ∨ a = 1 := by decide
    rcases binary (c i) with hi | hi <;> simp [support, hi]
  change (support c).card + (support (1 - c)).card = 24
  rw [h, Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin]
  have bound := Finset.card_le_univ (support c)
  rw [Fintype.card_fin] at bound
  omega

private theorem complement_mem {c : Word24} (hc : c ∈ code) : 1 - c ∈ code :=
  (mem_code_iff_mem_codeSubmodule _).mpr
    (codeSubmodule.sub_mem one_mem_codeSubmodule ((mem_code_iff_mem_codeSubmodule _).mp hc))

theorem layer_symmetry (k l : ℕ) (h : k + l = 24) : (layer k).card = (layer l).card := by
  have step {a b : ℕ} (hab : a + b = 24) {c : Word24} (hc : c ∈ layer a) : 1 - c ∈ layer b := by
    obtain ⟨hcode, hw⟩ := mem_layer.mp hc
    exact mem_layer.mpr ⟨complement_mem hcode, by have := complement_weight c; omega⟩
  refine Finset.card_bij (fun c _ => 1 - c) (fun _ hc => step h hc) ?_ ?_
  · intro c _ d _ he
    have eq := congrArg (fun v : Word24 => 1 - v) he
    simpa only [sub_sub_cancel] using eq
  · intro d hd
    exact ⟨1 - d, step (by omega) hd, sub_sub_cancel _ _⟩

theorem allowed_weights {c : Word24} (hc : c ∈ code) :
    hammingWeight c ∈ ({0, 8, 12, 16, 24} : Finset ℕ) := by
  have gap (w : Word24) (hw : w ∈ code) : hammingWeight w = 0 ∨ 8 ≤ hammingWeight w := by
    by_cases hz : w = 0
    · exact Or.inl (show hammingNorm w = 0 from hammingNorm_eq_zero.mpr hz)
    · exact Or.inr (minimumWeight_eq_eight_finite.1 w hw hz)
  have h := gap c hc
  have h' := gap _ (complement_mem hc)
  have hsum := complement_weight c
  obtain ⟨n, hn⟩ := four_dvd_hammingWeight c hc
  simp only [Finset.mem_insert, Finset.mem_singleton]
  omega

private theorem total (C : Finset Word24) (L : ℕ → Finset Word24)
    (spec : ∀ k c, c ∈ L k ↔ c ∈ C ∧ hammingWeight c = k)
    (hC : ∀ c ∈ C, hammingWeight c ∈ ({0, 8, 12, 16, 24} : Finset ℕ)) :
    C.card = (L 0).card + ((L 8).card + ((L 12).card + ((L 16).card + (L 24).card))) := by
  have sum : C.card = ∑ k ∈ ({0, 8, 12, 16, 24} : Finset ℕ), (L k).card := by
    rw [Finset.card_eq_sum_card_fiberwise (s := C) (f := hammingWeight)
      (t := ({0, 8, 12, 16, 24} : Finset ℕ)) (fun c hc => hC c hc)]
    apply Finset.sum_congr rfl
    intro k _
    exact congrArg Finset.card (Finset.ext (fun c => Finset.mem_filter.trans (spec k c).symm))
  rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton] at sum
  exact sum

private theorem counts (x₀ x₈ x₁₂ x₁₆ x₂₄ : ℕ)
    (count : 4096 = x₀ + (x₈ + (x₁₂ + (x₁₆ + x₂₄))))
    (h₀ : x₀ = 1) (h₈ : x₈ = 759) (h₁₆ : x₁₆ = x₈) (h₂₄ : x₂₄ = x₀) :
    x₀ = 1 ∧ x₈ = 759 ∧ x₁₂ = 2576 ∧ x₁₆ = 759 ∧ x₂₄ = 1 := by
  rw [h₁₆, h₂₄, h₀, h₈] at count
  exact ⟨h₀, h₈, by omega, h₁₆.trans h₈, h₂₄.trans h₀⟩

theorem weight_distribution :
    (layer 0).card = 1 ∧ (layer 8).card = 759 ∧ (layer 12).card = 2576 ∧
    (layer 16).card = 759 ∧ (layer 24).card = 1 := by
  have h₀ : (layer 0).card = 1 := by
    apply Finset.card_eq_one_iff_existsUnique.mpr
    refine ⟨0, mem_layer.mpr ⟨(mem_code_iff_mem_codeSubmodule _).mpr
      (codeSubmodule.zero_mem), hammingNorm_zero⟩, ?_⟩
    exact fun c hc => hammingNorm_eq_zero.mp (mem_layer.mp hc).2
  have sum := total code layer (fun _ _ => mem_layer) (fun _ hc => allowed_weights hc)
  exact counts _ _ _ _ _ (card_code.symm.trans sum) h₀ octads
    (layer_symmetry 16 8 rfl) (layer_symmetry 24 0 rfl)

end InfoGeometry.Combinatorics.GolayOctads
