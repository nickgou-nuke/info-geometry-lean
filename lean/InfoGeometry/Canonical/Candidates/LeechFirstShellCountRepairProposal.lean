/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import InfoGeometry.Combinatorics.LeechEvenIntegral

set_option autoImplicit false

/-!
# Small repair proposal: the zero-codeword even shell family

This proposal concerns only the explicit Golay numerator carrier already
defined in `LeechLattice`. It does not identify that carrier with the standard
Leech lattice. The theorem below certifies a finite family of 1,104 distinct
scaled norm-four vectors in its zero-codeword even branch.
-/

noncomputable section

namespace InfoGeometry.Canonical.Candidates.LeechFirstShellCountRepairProposal

open InfoGeometry.Combinatorics.LeechLattice
open InfoGeometry.Combinatorics.LeechEvenIntegral

/-- Increasing pairs of distinct coordinates in the 24-coordinate numerator. -/
abbrev PairPosition := {p : Fin 24 × Fin 24 // p.1 < p.2}

/-- A pair together with the independent signs of its two coordinates. -/
abbrev SignedPairIndex := (PairPosition × Bool) × Bool

def pairFirst (s : SignedPairIndex) : Fin 24 := s.1.1.1.1
def pairSecond (s : SignedPairIndex) : Fin 24 := s.1.1.1.2

/-- Interpret a Boolean as the signed unit used in the pair family. -/
def pairSign (b : Bool) : ℤ := if b then -1 else 1

/-- The zero-codeword even numerator supported on an increasing coordinate pair. -/
def signedPairVector (s : SignedPairIndex) :
    InfoGeometry.Combinatorics.GolayConstructionA.IntegerWord24 :=
  evenNumerator 0 (twoCoordinateParameterAt (pairFirst s) (pairSecond s)
    (pairSign s.1.2) (pairSign s.2))

@[simp] theorem signedPairVector_apply (s : SignedPairIndex) (k : Fin 24) :
    signedPairVector s k =
      (if k = pairFirst s then 4 * pairSign s.1.2 else 0) +
      (if k = pairSecond s then 4 * pairSign s.2 else 0) := by
  have hneCoord : s.1.1.1.1 ≠ s.1.1.1.2 := ne_of_lt s.1.1.2
  by_cases hik : k = pairFirst s
  · subst k
    simp [signedPairVector, pairFirst, pairSecond, twoCoordinateParameterAt,
      evenNumerator, wordLift, bitLift, hneCoord] <;> ring
  · by_cases hjk : k = pairSecond s
    · subst k
      simp [signedPairVector, pairFirst, pairSecond, twoCoordinateParameterAt,
        evenNumerator, wordLift, bitLift, hik, hneCoord, hneCoord.symm] <;> ring
    · have hik' : k ≠ s.1.1.1.1 := fun h => hik h
      have hjk' : k ≠ s.1.1.1.2 := fun h => hjk h
      simp [signedPairVector, pairFirst, pairSecond, twoCoordinateParameterAt,
        evenNumerator, wordLift, bitLift, hik', hjk'] <;> ring_nf

/-- The finite parameter family has the expected cardinality `4 * choose(24,2)`. -/
theorem signedPairIndex_card : Fintype.card SignedPairIndex = 1104 := by
  have hp : Fintype.card PairPosition = Nat.choose 24 2 := by
    simp [PairPosition, Fintype.card_subtype, Fintype.card_product_filter_lt]
  simp [SignedPairIndex, hp]
  norm_num [Nat.choose]

/-- Distinct signed-pair indices have distinct numerator vectors. -/
theorem signedPairVector_injective :
    Function.Injective (signedPairVector : SignedPairIndex →
      InfoGeometry.Combinatorics.GolayConstructionA.IntegerWord24) := by
  intro s t hst
  have hfirst := congrFun hst (pairFirst s)
  have hsecond := congrFun hst (pairSecond s)
  have hsne : pairFirst s ≠ pairSecond s := ne_of_lt s.1.1.2
  have hmatchFirst : pairFirst s = pairFirst t ∨ pairFirst s = pairSecond t := by
    by_contra h
    push_neg at h
    simp [signedPairVector_apply, h.1, h.2, hsne] at hfirst
    cases hs : s.1.2 <;> norm_num [pairSign, hs] at hfirst
  have hmatchSecond : pairSecond s = pairFirst t ∨ pairSecond s = pairSecond t := by
    by_contra h
    push_neg at h
    simp [signedPairVector_apply, h.1, h.2, hsne, hsne.symm] at hsecond
    cases hs : s.2 <;> norm_num [pairSign, hs] at hsecond
  have hpair : s.1.1 = t.1.1 := by
    rcases hmatchFirst with h | h
    · rcases hmatchSecond with h' | h'
      · exact False.elim (hsne (h.trans h'.symm))
      · apply Subtype.ext
        exact Prod.ext h h'
    · rcases hmatchSecond with h' | h'
      · have hleft : pairFirst s < pairSecond s := s.1.1.2
        have hright : pairFirst t < pairSecond t := t.1.1.2
        rw [h, h'] at hleft
        omega
      · exact False.elim (hsne (h.trans h'.symm))
  have hi : pairFirst s = pairFirst t := congrArg (fun p : PairPosition => p.1.1) hpair
  have hj : pairSecond s = pairSecond t := congrArg (fun p : PairPosition => p.1.2) hpair
  have hneT : pairFirst t ≠ pairSecond t := by rw [← hi, ← hj]; exact hsne
  have hb₁ : s.1.2 = t.1.2 := by
    cases hs : s.1.2 <;> cases ht : t.1.2 <;>
      simp [signedPairVector_apply, hi, hj, hsne, hneT, hneT.symm,
        hs, ht, pairSign] at hfirst ⊢
  have hb₂ : s.2 = t.2 := by
    cases hs : s.2 <;> cases ht : t.2 <;>
      simp [signedPairVector_apply, hi, hj, hsne, hneT, hneT.symm,
        hs, ht, pairSign] at hsecond ⊢
  apply Prod.ext
  · exact Prod.ext hpair hb₁
  · exact hb₂

/-- Each index gives a genuine member of the explicitly constructed numerator
and has squared norm four after the `1 / sqrt 8` realization. -/
theorem signedPairVector_mem_scaled_shell (s : SignedPairIndex) :
    signedPairVector s ∈ InfoGeometry.Combinatorics.LeechLattice.numerator ∧
      signedPairVector s ≠ 0 ∧
      (∑ k, InfoGeometry.Combinatorics.LeechLattice.scaledRealization
        (signedPairVector s) k * InfoGeometry.Combinatorics.LeechLattice.scaledRealization
        (signedPairVector s) k) = 4 := by
  simpa [signedPairVector, pairFirst, pairSecond, twoCoordinateParameterAt,
      evenNumerator] using signed_two_coordinate_vector_has_scaled_norm_four
    (pairFirst s) (pairSecond s) (ne_of_lt s.1.1.2)
    (pairSign s.1.2) (pairSign s.2)
    (by cases s.1.2 <;> simp [pairSign])
    (by cases s.2 <;> simp [pairSign])

/-- The explicitly embedded family contains exactly 1,104 distinct scaled
norm-four vectors. This is a lower bound for the constructed numerator's
shell, not a count of the full shell. -/
theorem signedPairVector_image_card :
    (Finset.univ.image signedPairVector).card = 1104 := by
  rw [Finset.card_image_of_injective Finset.univ signedPairVector_injective]
  exact signedPairIndex_card

end InfoGeometry.Canonical.Candidates.LeechFirstShellCountRepairProposal
