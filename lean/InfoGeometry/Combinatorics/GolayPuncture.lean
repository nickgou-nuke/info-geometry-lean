/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import InfoGeometry.Combinatorics.GolayDecoder
import Mathlib.Data.Finset.Powerset
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fintype.EquivFin

/-!
# Perfect decoding after removing the parity bit

The existing cyclic encoder is the first 23 coordinates of the extended
encoder. Puncturing costs at most one unit of distance. Counting binary
error supports makes the packing by radius-three balls an exact partition.
Appending the parity coordinate again gives a covering bound of four.
-/

namespace InfoGeometry.Combinatorics.GolayPuncture
open ExtendedBinaryGolay

/-- A binary word of weight `k` is determined by its `k`-element support. -/
theorem card_weight (n k : ℕ) :
    (Finset.univ.filter fun e : Fin n → F₂ => hammingWeight e = k).card = n.choose k := by
  let supp := fun e : Fin n → F₂ => Finset.univ.filter fun i => e i ≠ 0
  have count : (Finset.powersetCard k (Finset.univ : Finset (Fin n))).card =
      n.choose k := by rw [Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
  rw [← count]
  refine Finset.card_bij (fun e _ => supp e) ?_ ?_ ?_
  · intro e he
    exact Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, (Finset.mem_filter.mp he).2⟩
  · intro e _ f _ h
    funext i
    have hi : i ∈ supp e ↔ i ∈ supp f := by rw [h]
    have binary : ∀ a b : F₂, (a ≠ 0 ↔ b ≠ 0) → a = b := by decide
    exact binary _ _ (by simpa [supp] using hi)
  · intro s hs
    let e : Fin n → F₂ := fun i => if i ∈ s then 1 else 0
    have eq : supp e = s := by
      ext i
      by_cases hi : i ∈ s <;> simp [supp, e, hi]
    refine ⟨e, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, eq⟩
    change (supp e).card = k
    rw [eq]
    exact (Finset.mem_powersetCard.mp hs).2

theorem card_weight_le (n t : ℕ) :
    (Finset.univ.filter fun e : Fin n → F₂ => hammingWeight e ≤ t).card =
      ∑ k ∈ Finset.range (t + 1), n.choose k := by
  have h := Finset.sum_card_fiberwise_eq_card_filter
    (Finset.univ : Finset (Fin n → F₂)) (Finset.range (t + 1)) hammingWeight
  simpa only [card_weight, Finset.mem_range, Nat.lt_succ_iff] using h.symm

theorem card_short23 :
    (Finset.univ.filter fun e : Word23 => hammingWeight e ≤ 3).card = 2048 := by
  rw [card_weight_le]
  decide

theorem card_short24 :
    (Finset.univ.filter fun e : Word24 => hammingWeight e ≤ 3).card = 2325 := by
  rw [card_weight_le]
  decide

def puncture (x : Word24) : Word23 := fun i => x i.castSucc

theorem puncture_encode (m : Message) : puncture (encode m) = cyclicGolayWord m := by
  funext i
  simp [puncture, encode, i.isLt]

theorem dist_split (x y : Word24) :
    hammingDist x y = hammingDist (puncture x) (puncture y) +
      (if x (Fin.last 23) ≠ y (Fin.last 23) then 1 else 0) := by
  simp only [hammingDist, Finset.card_eq_sum_ones, Finset.sum_filter]
  rw [Fin.sum_univ_castSucc]
  rfl

theorem distance_seven {m n : Message} (hne : m ≠ n) :
    7 ≤ hammingDist (cyclicGolayWord m) (cyclicGolayWord n) := by
  have bound := GolayDecoder.distance_eight hne
  rw [dist_split, puncture_encode, puncture_encode] at bound
  split at bound <;> omega

theorem distance_attained :
    hammingDist (cyclicGolayWord 0) (cyclicGolayWord (basisMessage 0)) = 7 := by
  rw [cyclicGolayWord_zero]
  decide

theorem unique {r : Word23} {m n : Message}
    (hm : hammingDist (cyclicGolayWord m) r ≤ 3)
    (hn : hammingDist (cyclicGolayWord n) r ≤ 3) : m = n := by
  by_contra h
  have lo := distance_seven h
  have hi := hammingDist_triangle_right (cyclicGolayWord m) (cyclicGolayWord n) r
  exact (Nat.not_le_of_lt (by decide : 6 < 7)) (lo.trans (hi.trans (Nat.add_le_add hm hn)))

/-- Every received string has a unique decomposition into codeword and short error. -/
theorem packing_bijective :
    Function.Bijective (fun p : Message × {e : Word23 // hammingWeight e ≤ 3} =>
      cyclicGolayWord p.1 + p.2.val) := by
  apply (Fintype.bijective_iff_injective_and_card _).mpr
  constructor
  · rintro ⟨m, e⟩ ⟨n, f⟩ he
    change cyclicGolayWord m + e.val = cyclicGolayWord n + f.val at he
    have eq : m = n := by
      apply unique (r := cyclicGolayWord n + f.val)
      · rw [← he, hammingDist_eq_hammingNorm, neg_add_cancel_left]
        exact e.property
      · rw [hammingDist_eq_hammingNorm, neg_add_cancel_left]
        exact f.property
    subst n
    exact Prod.ext rfl (Subtype.ext (add_left_cancel he))
  · rw [Fintype.card_prod, Fintype.card_subtype, card_short23,
      Fintype.card_fun, Fintype.card_fun, ZMod.card, Fintype.card_fin, Fintype.card_fin]
    decide

theorem perfect (r : Word23) : ∃! m, hammingDist (cyclicGolayWord m) r ≤ 3 := by
  obtain ⟨⟨m, e⟩, he⟩ := packing_bijective.2 r
  change cyclicGolayWord m + e.val = r at he
  have hm : hammingDist (cyclicGolayWord m) r ≤ 3 := by
    rw [← he, hammingDist_eq_hammingNorm, neg_add_cancel_left]
    exact e.property
  exact ⟨m, hm, fun _ hn => unique hn hm⟩

/-- Every extended word is at distance at most four from an extended codeword. -/
theorem covering_four (r : Word24) : ∃ m, hammingDist (encode m) r ≤ 4 := by
  obtain ⟨m, hm, _⟩ := perfect (puncture r)
  refine ⟨m, ?_⟩
  rw [dist_split, puncture_encode]
  split <;> omega

end InfoGeometry.Combinatorics.GolayPuncture
