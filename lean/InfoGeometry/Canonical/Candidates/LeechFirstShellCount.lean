/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Pi
import InfoGeometry.Combinatorics.LeechLattice
import InfoGeometry.Combinatorics.ExtendedBinaryGolay
import InfoGeometry.Combinatorics.ExtendedBinaryGolayWeightEnumerator
import InfoGeometry.Combinatorics.LeechEvenIntegral
import InfoGeometry.Combinatorics.LeechConstructionBIdentification

set_option autoImplicit false
set_option maxRecDepth 4096

/-!
# Finite families in the first shell of the constructed Leech numerator

This candidate uses the explicit Golay numerator carrier in
`InfoGeometry.Combinatorics.LeechLattice`. It proves that the signed
two-coordinate family has 1,104 distinct vectors, the odd branch has 98,304
distinct vectors, and an even-support family has 97,152 distinct vectors, all
of scaled squared norm four and in the numerator carrier. The three families
cover the explicit numerator's norm-four shell, are jointly injective, and
give exactly 196,560 distinct vectors. The final bridge below transfers this
count to the real-scaled standard Construction-B carrier. This does not prove
unimodularity or a lattice-classification theorem, and does not construct a
theta series/modular form.
-/

noncomputable section

namespace InfoGeometry.Canonical.Candidates.LeechFirstShellCount

open InfoGeometry.Combinatorics.LeechLattice
open InfoGeometry.Combinatorics.LeechEvenIntegral
open InfoGeometry.Combinatorics.ExtendedBinaryGolay
open InfoGeometry.Combinatorics.GolayConstructionA

private theorem f2_zero_or_one (b : F₂) : b = 0 ∨ b = 1 := by
  have hb : b.val < 2 := b.val_lt
  have hval : b.val = 0 ∨ b.val = 1 := by omega
  rcases hval with h | h
  · exact Or.inl ((ZMod.val_injective 2) (by simpa using h))
  · have h' : b.val = (1 : F₂).val := by change b.val = 1; exact h
    exact Or.inr ((ZMod.val_injective 2) h')

/-- Messages whose encoded Golay word has weight eight. -/
abbrev WeightEightMessage :=
  {m : Message // hammingWeight (encode m) = 8}

/-- The concrete encoder has exactly 759 weight-eight messages. -/
theorem weightEightMessage_card : Fintype.card WeightEightMessage = 759 := by
  classical
  rw [Fintype.card_subtype]
  simp only [hammingWeight_eq_computableWeight]
  exact encoded_weight_data.2.1

/-- Sign functions on a finite support with an even number of negative choices. -/
@[reducible] def EvenSignAssignment (α : Type*) [Fintype α] [DecidableEq α] :=
  {s : α → Bool // Even (∑ i, if s i then 1 else 0 : ℕ)}

instance evenSignAssignmentDecidable (α : Type*) [Fintype α] [DecidableEq α] :
    DecidablePred (fun s : α → Bool => Even (∑ i, if s i then 1 else 0 : ℕ)) := by
  intro s
  infer_instance

instance evenSignAssignmentFintype (α : Type*) [Fintype α] [DecidableEq α] :
    Fintype (EvenSignAssignment α) := by
  classical
  letI : Fintype (α → Bool) := Pi.instFintype
  exact Fintype.subtype (Finset.univ.filter
    (fun s : α → Bool => Even (∑ i, if s i then 1 else 0 : ℕ))) (by
      intro s
      simp)

/-- There are 128 even-parity sign assignments on an eight-element support. -/
theorem evenSignAssignment8_card : Fintype.card (EvenSignAssignment (Fin 8)) = 128 := by
  classical
  rw [Fintype.card_subtype]
  decide

/-- The even-parity sign count depends only on the support cardinality. -/
theorem evenSignAssignment_card_of_card_eight {α : Type*} [Fintype α] [DecidableEq α]
    (hα : Fintype.card α = 8) : Fintype.card (EvenSignAssignment α) = 128 := by
  classical
  letI : Fintype (EvenSignAssignment α) := evenSignAssignmentFintype α
  let e : α ≃ Fin 8 := Fintype.equivFinOfCardEq hα
  let ef : (α → Bool) ≃ (Fin 8 → Bool) := Equiv.arrowCongr e (Equiv.refl Bool)
  have hsum (s : α → Bool) :
      (∑ i : α, if s i then 1 else 0 : ℕ) =
        ∑ i : Fin 8, if ef s i then 1 else 0 := by
    exact Fintype.sum_equiv e _ _ (by intro i; simp [ef])
  have hprop (s : α → Bool) :
      Even (∑ i : α, if s i then 1 else 0 : ℕ) ↔
        Even (∑ i : Fin 8, if ef s i then 1 else 0) := by
    rw [hsum]
  have hEquiv : EvenSignAssignment α ≃ EvenSignAssignment (Fin 8) :=
    ef.subtypeEquiv hprop
  calc
    Fintype.card (EvenSignAssignment α) =
        Fintype.card (EvenSignAssignment (Fin 8)) :=
      Fintype.card_congr hEquiv
    _ = 128 := evenSignAssignment8_card

/-- The support of a weight-eight encoded word has exactly eight coordinates. -/
@[reducible] def GolaySupport (m : Message) := {i : Fin 24 // encode m i ≠ 0}

theorem golaySupport_card_of_weight_eight (m : Message)
    (hweight : hammingWeight (encode m) = 8) : Fintype.card (GolaySupport m) = 8 := by
  rw [Fintype.card_subtype]
  change (Finset.univ.filter fun i : Fin 24 => encode m i ≠ 0).card = 8
  exact hweight

/-- Each weight-eight Golay word therefore has exactly 128 even sign choices
on its support. -/
theorem golaySupport_evenSignAssignment_card (m : Message)
    (hweight : hammingWeight (encode m) = 8) :
    Fintype.card (EvenSignAssignment (GolaySupport m)) = 128 :=
  evenSignAssignment_card_of_card_eight (golaySupport_card_of_weight_eight m hweight)

/-- Extend signs on the Golay support by the canonical positive choice away
from the support. -/
def golaySupportSignExtend (m : Message) (s : GolaySupport m → Bool) : Fin 24 → Bool :=
  fun i => if h : encode m i ≠ 0 then s ⟨i, h⟩ else false

/-- Even-branch carry selected by the negative signs on the Golay support. -/
def evenShellCarry (m : Message) (s : Fin 24 → Bool) : IntegerWord24 :=
  fun i => if encode m i = 1 ∧ s i then -1 else 0

/-- The carry sum of an extended support sign assignment is the negative of
the number of negative signs on the support. -/
theorem golaySupportSignExtend_carry_sum (m : Message) (s : GolaySupport m → Bool) :
    coordinateSum (evenShellCarry m (golaySupportSignExtend m s)) =
      -(∑ i : GolaySupport m, if s i then (1 : ℤ) else 0) := by
  let f : Fin 24 → ℤ := fun i => evenShellCarry m (golaySupportSignExtend m s) i
  have hsplit :=
    Fintype.sum_subtype_add_sum_subtype (fun i : Fin 24 => encode m i ≠ 0) f
  have houtside :
      (∑ i : {i : Fin 24 // ¬ encode m i ≠ 0}, f i.1) = 0 := by
    apply Finset.sum_eq_zero
    intro i hi
    have hzero : encode m i.1 = 0 := by
      rcases f2_zero_or_one (encode m i.1) with hbit0 | hbit1
      · exact hbit0
      · exact False.elim (i.2 (by rw [hbit1]; norm_num))
    simp [f, evenShellCarry, golaySupportSignExtend, hzero]
  have hinside :
      (∑ i : GolaySupport m, f i.1) =
        -(∑ i : GolaySupport m, if s i then (1 : ℤ) else 0) := by
    calc
      (∑ i : GolaySupport m, f i.1) =
          ∑ i : GolaySupport m, -(if s i then (1 : ℤ) else 0) := by
        apply Fintype.sum_congr
        intro i
        have hbit : encode m i.1 = 1 := by
          rcases f2_zero_or_one (encode m i.1) with hbit0 | hbit1
          · exact False.elim (i.2 hbit0)
          · exact hbit1
        cases hs : s i <;>
          simp [f, evenShellCarry, golaySupportSignExtend, hbit, i.2, hs]
      _ = -(∑ i : GolaySupport m, if s i then (1 : ℤ) else 0) := by
        rw [← Finset.sum_neg_distrib]
  change (∑ i : Fin 24, f i) = _
  rw [← hsplit, houtside, add_zero, hinside]

/-- An even number of negative signs on an eight-coordinate Golay support
gives the parity condition required by the numerator construction. -/
theorem golaySupportSignExtend_evenCarry (m : Message) (s : GolaySupport m → Bool)
    (hs : Even (∑ i : GolaySupport m, if s i then 1 else 0 : ℕ)) :
    Even (coordinateSum (evenShellCarry m (golaySupportSignExtend m s))) := by
  obtain ⟨k, hk⟩ := hs
  have hcast :
      (∑ i : GolaySupport m, if s i then (1 : ℤ) else 0) =
        ((∑ i : GolaySupport m, if s i then 1 else 0 : ℕ) : ℤ) := by
    norm_cast
  rw [golaySupportSignExtend_carry_sum, hcast, hk]
  refine ⟨-(k : ℤ), ?_⟩
  push_cast
  ring

abbrev PairPosition := {p : Fin 24 × Fin 24 // p.1 < p.2}
abbrev SignedPairIndex := PairPosition × Bool × Bool

def pairSign (b : Bool) : ℤ := if b then -1 else 1

def signedPairVector (s : SignedPairIndex) : IntegerWord24 :=
  evenNumerator 0 (twoCoordinateParameterAt s.1.1.1 s.1.1.2
    (pairSign s.2.1) (pairSign s.2.2))

lemma signedPairVector_apply (s : SignedPairIndex) (k : Fin 24) :
    signedPairVector s k =
      (if k = s.1.1.1 then 4 * pairSign s.2.1 else 0) +
      (if k = s.1.1.2 then 4 * pairSign s.2.2 else 0) := by
  simp [signedPairVector, twoCoordinateParameterAt, evenNumerator, wordLift, bitLift]
  split_ifs <;> ring

/-- Every signed-pair coordinate is divisible by four. -/
theorem signedPairVector_dvd_four (s : SignedPairIndex) (i : Fin 24) :
    ∃ n : ℤ, signedPairVector s i = 4 * n := by
  refine ⟨(if i = s.1.1.1 then pairSign s.2.1 else 0) +
      (if i = s.1.1.2 then pairSign s.2.2 else 0), ?_⟩
  rw [signedPairVector_apply]
  split_ifs <;> ring

/-- The sign bit recovers either signed-unit coordinate. -/
theorem pairSign_decide_eq (x : ℤ) (hx : x = 1 ∨ x = -1) :
    pairSign (decide (x = -1)) = x := by
  rcases hx with h | h <;> simp [pairSign, h]

/-- The signed-pair realization is the zero-codeword even numerator whenever
the carry has precisely the two indicated signed-unit coordinates. -/
theorem signedPairVector_eq_evenNumerator_zero
    (i j : Fin 24) (hij : i < j) (b₁ b₂ : Bool) (z : IntegerWord24)
    (hi : z i = pairSign b₁) (hj : z j = pairSign b₂)
    (hzero : ∀ k, k ≠ i → k ≠ j → z k = 0) :
    signedPairVector
        (⟨⟨(i, j), hij⟩, (b₁, b₂)⟩ : SignedPairIndex) =
      evenNumerator 0 z := by
  funext k
  rw [signedPairVector_apply]
  have hijne : i ≠ j := ne_of_lt hij
  by_cases hki : k = i
  · subst k
    simp [evenNumerator, wordLift_zero, hi, hijne, pairSign]
  · by_cases hkj : k = j
    · subst k
      simp [evenNumerator, wordLift_zero, hj, hki, hijne.symm, pairSign]
    · have hkz := hzero k hki hkj
      simp [evenNumerator, wordLift_zero, hki, hkj, hkz]

/-- Every zero-codeword even-branch norm-four numerator is represented by the
signed coordinate-pair family. -/
theorem evenZeroCode_normFour_covered {a : IntegerWord24}
    (z : IntegerWord24) (hvec : a = evenNumerator 0 z)
    (hnorm : _root_.InfoGeometry.Combinatorics.LeechLattice.normSqNumerator a = 32) :
    ∃ p : SignedPairIndex, signedPairVector p = a := by
  have hnorm' : _root_.InfoGeometry.Combinatorics.LeechLattice.normSqNumerator (evenNumerator 0 z) = 32 := by
    rw [← hvec]
    exact hnorm
  have hsq := (even_zeroCodeword_normSq_eq_32_iff z).mp hnorm'
  obtain ⟨i, j, hij, hi, hj, hzero⟩ :=
    sum_sq_eq_two_has_two_unit_coordinates z hsq
  rcases lt_or_gt_of_ne hij with hlt | hgt
  · let b₁ := decide (z i = -1)
    let b₂ := decide (z j = -1)
    have hsign₁ : z i = pairSign b₁ := (pairSign_decide_eq (z i) hi).symm
    have hsign₂ : z j = pairSign b₂ := (pairSign_decide_eq (z j) hj).symm
    let p : SignedPairIndex := ⟨⟨(i, j), hlt⟩, (b₁, b₂)⟩
    refine ⟨p, ?_⟩
    rw [signedPairVector_eq_evenNumerator_zero i j hlt b₁ b₂ z hsign₁ hsign₂ hzero]
    exact hvec.symm
  · let b₁ := decide (z j = -1)
    let b₂ := decide (z i = -1)
    have hsign₁ : z j = pairSign b₁ := (pairSign_decide_eq (z j) hj).symm
    have hsign₂ : z i = pairSign b₂ := (pairSign_decide_eq (z i) hi).symm
    let p : SignedPairIndex := ⟨⟨(j, i), hgt⟩, (b₁, b₂)⟩
    refine ⟨p, ?_⟩
    have hrealize := signedPairVector_eq_evenNumerator_zero j i hgt b₁ b₂ z
      hsign₁ hsign₂ (by
        intro k hkj hki
        exact hzero k hki hkj)
    rw [hrealize]
    exact hvec.symm

/-- The signed coordinate-pair parameterization is injective: the support of
each output determines the unordered coordinate pair, its fixed increasing
order determines the ordering, and the two nonzero coordinate values recover
the signs. -/
theorem signedPairVector_injective :
    Function.Injective (signedPairVector : SignedPairIndex → IntegerWord24) := by
  intro s t hst
  have hleft := congrFun hst s.1.1.1
  have hright := congrFun hst s.1.1.2
  have hs₁ : s.1.1.1 ≠ s.1.1.2 := by
    intro h
    have := s.1.2
    simp only [h, lt_self_iff_false] at this
  have ht₁ : t.1.1.1 ≠ t.1.1.2 := by
    intro h
    have := t.1.2
    simp only [h, lt_self_iff_false] at this
  have hmatch₁ : s.1.1.1 = t.1.1.1 ∨ s.1.1.1 = t.1.1.2 := by
    by_contra h
    push_neg at h
    rw [signedPairVector_apply, signedPairVector_apply,
      if_neg h.1, if_neg h.2, if_neg hs₁] at hleft
    cases hb : s.2.1 <;> simp [hb, pairSign] at hleft
  have hmatch₂ : s.1.1.2 = t.1.1.1 ∨ s.1.1.2 = t.1.1.2 := by
    by_contra h
    push_neg at h
    rw [signedPairVector_apply, signedPairVector_apply,
      if_neg h.1, if_neg h.2, if_neg hs₁.symm] at hright
    cases hb : s.2.2 <;> simp [hb, pairSign, hs₁.symm] at hright
  have hpair : s.1 = t.1 := by
    rcases hmatch₁ with hi | hi
    · rcases hmatch₂ with hj | hj
      · have : s.1.1.2 = s.1.1.1 := hi ▸ hj
        exact (hs₁ this.symm).elim
      · apply Subtype.ext
        exact Prod.ext hi hj
    · rcases hmatch₂ with hj | hj
      · have hsi := s.1.2
        have htj := t.1.2
        simp only [hi, hj] at hsi htj
        exact (not_lt_of_ge (by omega) hsi).elim
      · have : s.1.1.1 = s.1.1.2 := hi.trans hj.symm
        exact (hs₁ this).elim
  have hpos : (s.1.1 : Fin 24 × Fin 24) = t.1.1 :=
    congrArg Subtype.val hpair
  have hfirst : s.1.1.1 = t.1.1.1 := congrArg Prod.fst hpos
  have hsecond : s.1.1.2 = t.1.1.2 := congrArg Prod.snd hpos
  have hsign₁ : s.2.1 = t.2.1 := by
    simp [signedPairVector_apply, hs₁, ht₁, hfirst, hsecond] at hleft
    cases h₁ : s.2.1 <;> cases h₂ : t.2.1 <;>
      simp [h₁, h₂, pairSign] at hleft ⊢
  have hsign₂ : s.2.2 = t.2.2 := by
    simp [signedPairVector_apply, hs₁, hs₁.symm, ht₁, ht₁.symm,
      hfirst, hsecond] at hright
    cases h₁ : s.2.2 <;> cases h₂ : t.2.2 <;>
      simp [h₁, h₂, pairSign] at hright ⊢
  apply Prod.ext
  · exact hpair
  · exact Prod.ext hsign₁ hsign₂

/-- Every indexed vector belongs to the actual Golay numerator and lies on its
scaled norm-four shell. -/
theorem signedPairVector_mem_shell (s : SignedPairIndex) :
    signedPairVector s ∈ numerator ∧ signedPairVector s ≠ 0 ∧
      (∑ k, scaledRealization (signedPairVector s) k *
        scaledRealization (signedPairVector s) k) = 4 := by
  exact signed_two_coordinate_vector_has_scaled_norm_four
    s.1.1.1 s.1.1.2 (ne_of_lt s.1.2) (pairSign s.2.1) (pairSign s.2.2)
    (by cases s.2.1 <;> simp [pairSign])
    (by cases s.2.2 <;> simp [pairSign])

/-- The index type has exactly four sign choices for each increasing pair of
coordinates in `Fin 24`. -/
theorem signedPairIndex_card : Fintype.card SignedPairIndex = 1104 := by
  have hp : Fintype.card PairPosition = Nat.choose 24 2 := by
    simp [PairPosition, Fintype.card_subtype, Fintype.card_product_filter_lt]
  simp [SignedPairIndex, hp]
  norm_num [Nat.choose]

/-- The parameter type indexes 1,104 distinct actual vectors, all in the
scaled norm-four shell of the constructed numerator. No decidable equality on
the infinite function-valued ambient coordinate type is needed. -/
theorem signedPairVector_family_card_and_shell :
    Fintype.card SignedPairIndex = 1104 ∧
    Function.Injective (signedPairVector : SignedPairIndex → IntegerWord24) ∧
    ∀ s : SignedPairIndex,
      signedPairVector s ∈ numerator ∧ signedPairVector s ≠ 0 ∧
        (∑ k, scaledRealization (signedPairVector s) k *
          scaledRealization (signedPairVector s) k) = 4 := by
  exact ⟨signedPairIndex_card, signedPairVector_injective, signedPairVector_mem_shell⟩

/-- Even-branch norm-four vector indexed by a Golay message and its coordinate
signs. -/
def evenShellVector (m : Message) (s : Fin 24 → Bool) : IntegerWord24 :=
  evenNumerator (encode m) (evenShellCarry m s)

/-- Coordinate values decode the code support and, on that support, the chosen
sign. -/
theorem evenShellVector_apply (m : Message) (s : Fin 24 → Bool) (i : Fin 24) :
    evenShellVector m s i =
      if encode m i = 0 then 0 else if s i then -2 else 2 := by
  by_cases hbit : encode m i = 0
  · simp [evenShellVector, evenShellCarry, evenNumerator, wordLift, bitLift, hbit]
  · have hbit1 : encode m i = 1 := by
      rcases f2_zero_or_one (encode m i) with hbit0 | hbit1 <;> simp_all
    cases hs : s i <;>
      simp [evenShellVector, evenShellCarry, evenNumerator, wordLift, bitLift,
        hbit1, hs]

/-- On canonical sign functions, an even-shell vector determines both its
Golay message and all signs. The weight and parity hypotheses are unnecessary
for this decoding lemma; canonicality makes unused signs unique. -/
theorem evenShellVector_injective_of_canonical
    {m n : Message} {s t : Fin 24 → Bool}
    (hcanonS : ∀ i, encode m i = 0 → s i = false)
    (hcanonT : ∀ i, encode n i = 0 → t i = false)
    (hvec : evenShellVector m s = evenShellVector n t) :
    m = n ∧ s = t := by
  have hencode : encode m = encode n := by
    funext i
    by_cases hm0 : encode m i = 0
    · have hvalue := congrFun hvec i
      rw [evenShellVector_apply, evenShellVector_apply, hm0] at hvalue
      by_cases hn0 : encode n i = 0
      · exact hm0.trans hn0.symm
      · have hn1 : encode n i = 1 := by
          rcases f2_zero_or_one (encode n i) with hbit0 | hbit1 <;> simp_all
        cases ht : t i <;> simp [hn1, ht] at hvalue
    · have hm1 : encode m i = 1 := by
        rcases f2_zero_or_one (encode m i) with hbit0 | hbit1 <;> simp_all
      by_cases hn0 : encode n i = 0
      · have hvalue := congrFun hvec i
        rw [evenShellVector_apply, evenShellVector_apply, hm1, hn0] at hvalue
        cases hs : s i <;> simp [hs] at hvalue
      · have hn1 : encode n i = 1 := by
          rcases f2_zero_or_one (encode n i) with hbit0 | hbit1 <;> simp_all
        exact hm1.trans hn1.symm
  have hmn : m = n := encode_injective hencode
  subst n
  refine ⟨rfl, ?_⟩
  funext i
  by_cases hbit : encode m i = 0
  · rw [hcanonS i hbit, hcanonT i hbit]
  · have hbit1 : encode m i = 1 := by
      rcases f2_zero_or_one (encode m i) with hbit0 | hbit1 <;> simp_all
    have hvalue := congrFun hvec i
    simp [evenShellVector_apply, hbit1] at hvalue
    cases hs : s i <;> cases ht : t i <;> simp_all

/-- The exact hypotheses under which `evenShellVector` is a member of the
constructed norm-four shell. The weight condition selects the 759 weight-eight
codewords, and the parity condition is exactly the even-carry condition in the
numerator construction. -/
theorem evenShellVector_mem_shell (m : Message) (s : Fin 24 → Bool)
    (hweight : hammingWeight (encode m) = 8)
    (hparity : Even (coordinateSum (evenShellCarry m s))) :
    evenShellVector m s ∈ numerator ∧
      (∑ i, scaledRealization (evenShellVector m s) i *
        scaledRealization (evenShellVector m s) i) = 4 := by
  have hc : encode m ∈ codeSubmodule := by
    apply (mem_code_iff_mem_codeSubmodule (encode m)).1
    exact Finset.mem_image.mpr ⟨m, Finset.mem_univ _, rfl⟩
  have hc0 : encode m ≠ 0 := by
    intro hzero
    have : hammingWeight (encode m) = 0 := by simp [hzero, hammingWeight]
    omega
  have hcorrection : ∀ i,
      wordLift (encode m) i * evenShellCarry m s i +
        evenShellCarry m s i * evenShellCarry m s i = 0 := by
    intro i
    by_cases hbit : encode m i = 0
    · have hcarry : evenShellCarry m s i = 0 := by
        simp [evenShellCarry, hbit]
      simp [hbit, hcarry, wordLift, bitLift]
    · have hbit1 : encode m i = 1 := by
        rcases f2_zero_or_one (encode m i) with hbit0 | hbit1 <;> simp_all
      by_cases hsign : s i = true
      · simp [evenShellCarry, hbit1, hsign, wordLift, bitLift]
      · have hsignFalse : s i = false := by cases hs : s i <;> simp_all
        simp [evenShellCarry, hbit1, hsignFalse, wordLift, bitLift]
  have hnormNum : _root_.InfoGeometry.Combinatorics.LeechLattice.normSqNumerator
      (evenShellVector m s) = 32 := by
    apply (evenNumerator_normSq_eq_32_iff hc hc0 _).2
    exact ⟨hweight, hcorrection⟩
  have hmem : evenShellVector m s ∈ numerator := by
    exact Or.inl ⟨encode m, hc, evenShellCarry m s, hparity, rfl⟩
  refine ⟨hmem, ?_⟩
  rw [_root_.InfoGeometry.Combinatorics.LeechLattice.scaledRealization_normSq, hnormNum]
  norm_num

/-- Finite indices for the canonical even-branch norm-four family. -/
abbrev EvenShellIndex :=
  {p : Message × (Fin 24 → Bool) //
    hammingWeight (encode p.1) = 8 ∧
      Even (coordinateSum (evenShellCarry p.1 p.2)) ∧
      ∀ i, encode p.1 i = 0 → p.2 i = false}

/-- The realization map from canonical even-branch indices. -/
def evenShellIndexVector (p : EvenShellIndex) : IntegerWord24 :=
  evenShellVector p.1.1 p.1.2

/-- Every canonical even-branch index gives a genuine vector in the scaled
norm-four shell of the constructed numerator. -/
theorem evenShellIndexVector_mem_shell (p : EvenShellIndex) :
    evenShellIndexVector p ∈ numerator ∧
      (∑ i, scaledRealization (evenShellIndexVector p) i *
        scaledRealization (evenShellIndexVector p) i) = 4 := by
  exact evenShellVector_mem_shell p.1.1 p.1.2 p.2.1 p.2.2.1

/-- Distinct canonical even-branch indices yield distinct numerator vectors. -/
theorem evenShellIndexVector_injective : Function.Injective evenShellIndexVector := by
  intro p q hpq
  rcases p with ⟨⟨m, s⟩, hp⟩
  rcases q with ⟨⟨n, t⟩, hq⟩
  have hvec : evenShellVector m s = evenShellVector n t := by
    simpa [evenShellIndexVector] using hpq
  obtain ⟨hmn, hst⟩ := evenShellVector_injective_of_canonical
    hp.2.2 hq.2.2 hvec
  apply Subtype.ext
  exact Prod.ext hmn hst

/-- The image cardinality of the canonical even family is exactly the number
of its finite indices; the explicit numeric evaluation is the remaining
combinatorial step. -/
theorem evenShellIndexVector_image_card :
    (Finset.univ.image evenShellIndexVector).card = Fintype.card EvenShellIndex := by
  rw [Finset.card_image_of_injective Finset.univ evenShellIndexVector_injective]
  simp

/-- A weight-eight Golay message paired with an even-parity sign assignment
on its support. This representation has no unused off-support signs. -/
abbrev EvenSupportShellIndex :=
  Σ m : WeightEightMessage, EvenSignAssignment (GolaySupport m.1)

/-- The even-support parameter space has 759 choices of codeword and 128
even-parity sign assignments on each support. -/
theorem evenSupportShellIndex_card : Fintype.card EvenSupportShellIndex = 97152 := by
  have hfiber (m : WeightEightMessage) :
      Fintype.card (EvenSignAssignment (GolaySupport m.1)) = 128 :=
    golaySupport_evenSignAssignment_card m.1 m.2
  let e : EvenSupportShellIndex ≃ WeightEightMessage × Fin 128 :=
    Equiv.sigmaEquivProdOfEquiv (fun m =>
      Fintype.equivFinOfCardEq (hfiber m))
  calc
    Fintype.card EvenSupportShellIndex = Fintype.card (WeightEightMessage × Fin 128) :=
      Fintype.card_congr e
    _ = Fintype.card WeightEightMessage * 128 := by simp
    _ = 97152 := by norm_num [weightEightMessage_card]

/-- Realization of an even-support index as a numerator vector. -/
def evenSupportShellVector (p : EvenSupportShellIndex) : IntegerWord24 :=
  evenShellVector p.1.1 (golaySupportSignExtend p.1.1 p.2.1)

/-- Every even-support index realizes an actual numerator vector of scaled
squared norm four. -/
theorem evenSupportShellVector_mem_shell (p : EvenSupportShellIndex) :
    evenSupportShellVector p ∈ numerator ∧
      (∑ i, scaledRealization (evenSupportShellVector p) i *
        scaledRealization (evenSupportShellVector p) i) = 4 := by
  exact evenShellVector_mem_shell p.1.1 (golaySupportSignExtend p.1.1 p.2.1)
    p.1.2 (golaySupportSignExtend_evenCarry p.1.1 p.2.1 p.2.2)

/-- Every coordinate of an even-support shell vector is zero or a signed two. -/
theorem evenSupportShellVector_coord_cases (p : EvenSupportShellIndex) (i : Fin 24) :
    evenSupportShellVector p i = 0 ∨ evenSupportShellVector p i = 2 ∨
      evenSupportShellVector p i = -2 := by
  rcases p with ⟨m, s⟩
  rw [evenSupportShellVector, evenShellVector_apply]
  by_cases hb : encode m.1 i = 0
  · simp [hb]
  · have hb1 : encode m.1 i = 1 := by
      rcases f2_zero_or_one (encode m.1 i) with hbit0 | hbit1 <;> simp_all
    by_cases hs : golaySupportSignExtend m.1 s.1 i
    · simp [hb1, hs]
    · simp [hb1, hs]

/-- The support-based parametrization maps injectively to actual numerator
vectors: coordinate values recover the message and the supported signs. -/
theorem evenSupportShellVector_injective : Function.Injective evenSupportShellVector := by
  intro p q hpq
  rcases p with ⟨m, s⟩
  rcases q with ⟨n, t⟩
  have hvec :
      evenShellVector m.1 (golaySupportSignExtend m.1 s.1) =
        evenShellVector n.1 (golaySupportSignExtend n.1 t.1) := by
    simpa [evenSupportShellVector] using hpq
  have hcanonS : ∀ i, encode m.1 i = 0 → golaySupportSignExtend m.1 s.1 i = false := by
    intro i hi
    simp [golaySupportSignExtend, hi]
  have hcanonT : ∀ i, encode n.1 i = 0 → golaySupportSignExtend n.1 t.1 i = false := by
    intro i hi
    simp [golaySupportSignExtend, hi]
  obtain ⟨hmn, hsign⟩ :=
    evenShellVector_injective_of_canonical hcanonS hcanonT hvec
  have hmn' : m = n := by
    apply Subtype.ext
    exact hmn
  subst n
  have hst : s.1 = t.1 := by
    funext i
    have hvalue := congrFun hsign i.1
    simpa [golaySupportSignExtend, i.2] using hvalue
  have hst' : s = t := by
    apply Subtype.ext
    exact hst
  subst t
  rfl

/-- The image of the 97,152 support indices consists of that many distinct
actual vectors on the constructed numerator's norm-four shell. -/
theorem evenSupportShellVector_image_card :
    (Finset.univ.image evenSupportShellVector).card = 97152 := by
  calc
    (Finset.univ.image evenSupportShellVector).card =
        Fintype.card EvenSupportShellIndex := by
      rw [Finset.card_image_of_injective Finset.univ evenSupportShellVector_injective]
      rfl
    _ = 97152 := evenSupportShellIndex_card

/-- Every norm-four even-branch vector with nonzero Golay word is represented
by the support-sign family. The zero-codeword even branch is the separate
two-coordinate family. -/
theorem evenNonzeroCode_normFour_covered {a : IntegerWord24}
    (c : Word24) (z : IntegerWord24)
    (hc : c ∈ codeSubmodule)
    (hz : Even (coordinateSum z))
    (hc0 : c ≠ 0)
    (hvec : a = evenNumerator c z)
    (hnorm : _root_.InfoGeometry.Combinatorics.LeechLattice.normSqNumerator a = 32) :
    ∃ p : EvenSupportShellIndex, evenSupportShellVector p = a := by
  have hnorm' : _root_.InfoGeometry.Combinatorics.LeechLattice.normSqNumerator (evenNumerator c z) = 32 := by
    rw [← hvec]
    exact hnorm
  obtain ⟨hweight, hcorrection⟩ :=
    (evenNumerator_normSq_eq_32_iff hc hc0 z).1 hnorm'
  have hcCode : c ∈ InfoGeometry.Combinatorics.ExtendedBinaryGolay.code := (mem_code_iff_mem_codeSubmodule c).2 hc
  rcases Finset.mem_image.mp hcCode with ⟨m, -, hencode⟩
  subst c
  let s : GolaySupport m → Bool := fun i => z i.1 = -1
  have hcoordinateSum : coordinateSum z =
      -(∑ i : GolaySupport m, if s i then (1 : ℤ) else 0) := by
    let f : Fin 24 → ℤ := fun i => z i
    have hsplit := Fintype.sum_subtype_add_sum_subtype
      (fun i : Fin 24 => encode m i ≠ 0) f
    have houtside :
        (∑ i : {i : Fin 24 // ¬ encode m i ≠ 0}, f i.1) = 0 := by
      apply Finset.sum_eq_zero
      intro i hi
      have hbit : encode m i.1 = 0 := by
        rcases f2_zero_or_one (encode m i.1) with hbit0 | hbit1
        · exact hbit0
        · exact False.elim (i.2 (by rw [hbit1]; norm_num))
      have hcorr := hcorrection i.1
      have hquad : bitLift (encode m i.1) * z i.1 + z i.1 * z i.1 = 0 := by
        simpa [wordLift] using hcorr
      have hcases := (bitLift_quadratic_eq_zero_iff (encode m i.1) (z i.1)).1 hquad
      have hz0 : z i.1 = 0 := by
        rcases hcases with ⟨hb, hz⟩ | ⟨hb, hz | hz⟩ <;> simp_all
      simp [f, hz0]
    have hinside :
        (∑ i : GolaySupport m, f i.1) =
          -(∑ i : GolaySupport m, if s i then (1 : ℤ) else 0) := by
      calc
        (∑ i : GolaySupport m, f i.1) =
            ∑ i : GolaySupport m, -(if s i then (1 : ℤ) else 0) := by
          apply Fintype.sum_congr
          intro i
          have hbit0 : encode m i.1 ≠ 0 := i.2
          have hbit1 : encode m i.1 = 1 := by
            rcases f2_zero_or_one (encode m i.1) with hbit0 | hbit1 <;> simp_all
          have hcorr := hcorrection i.1
          have hquad : bitLift (encode m i.1) * z i.1 + z i.1 * z i.1 = 0 := by
            simpa [wordLift] using hcorr
          have hcases := (bitLift_quadratic_eq_zero_iff (encode m i.1) (z i.1)).1 hquad
          have hzCases : z i.1 = 0 ∨ z i.1 = -1 := by
            rcases hcases with ⟨hb0, hz⟩ | ⟨hb1, hz | hz⟩ <;> simp_all
          rcases hzCases with hz0 | hzm1
          · simp [f, s, hz0]
          · simp [f, s, hzm1]
        _ = -(∑ i : GolaySupport m, if s i then (1 : ℤ) else 0) := by
          rw [← Finset.sum_neg_distrib]
    change (∑ i : Fin 24, f i) = _
    rw [← hsplit, houtside, add_zero, hinside]
  let signCount : ℕ := ∑ i : GolaySupport m, if s i then 1 else 0
  obtain ⟨k, hk⟩ := hz
  have hsignCountCast :
      (signCount : ℤ) = -coordinateSum z := by
    dsimp [signCount]
    rw [hcoordinateSum]
    push_cast
    ring
  have hdivZ : (2 : ℤ) ∣ (signCount : ℤ) := by
    refine ⟨-k, ?_⟩
    rw [hsignCountCast, hk]
    ring
  have hdiv : 2 ∣ signCount := by
    exact_mod_cast hdivZ
  have hs : Even signCount :=
    Nat.even_iff.mpr (Nat.dvd_iff_mod_eq_zero.mp hdiv)
  have hcarry : z = evenShellCarry m (golaySupportSignExtend m s) := by
    funext i
    have hcorr := hcorrection i
    have hquad : bitLift (encode m i) * z i + z i * z i = 0 := by
      simpa [wordLift] using hcorr
    have hcases := (bitLift_quadratic_eq_zero_iff (encode m i) (z i)).1 hquad
    by_cases hbit0 : encode m i = 0
    · have hz0 : z i = 0 := by
        rcases hcases with ⟨hb0, hz⟩ | ⟨hb1, _⟩
        · exact hz
        · rw [hb1] at hbit0
          norm_num at hbit0
      simp [evenShellCarry, golaySupportSignExtend, hbit0, hz0]
    · have hbit1 : encode m i = 1 := by
        rcases f2_zero_or_one (encode m i) with hzero | hone
        · exact (hbit0 hzero).elim
        · exact hone
      have hzCases : z i = 0 ∨ z i = -1 := by
        rcases hcases with ⟨hb0, hz⟩ | ⟨hb1, hz⟩
        · exact False.elim (hbit0 hb0)
        · exact hz
      rcases hzCases with hz0 | hzm1
      · simp [evenShellCarry, golaySupportSignExtend, hbit1, s, hz0]
      · simp [evenShellCarry, golaySupportSignExtend, hbit1, s, hzm1]
  refine ⟨⟨⟨m, hweight⟩, ⟨s, hs⟩⟩, ?_⟩
  change evenShellVector m (golaySupportSignExtend m s) = a
  rw [evenShellVector, ← hcarry]
  exact hvec.symm

/-- The default odd-branch carry `-c`. -/
def oddShellBaseline (m : Message) : IntegerWord24 :=
  fun i => -bitLift (encode m i)

/-- A carry word for the odd branch, indexed by a message and one exceptional
coordinate. Away from the exceptional coordinate it is `-c`; at that
coordinate it changes the carry by one so that the local norm correction is
exactly one. -/
def oddShellCarry (m : Message) (j : Fin 24) : IntegerWord24 :=
  Function.update (oddShellBaseline m) j
    (if encode m j = 0 then -1 else 0)

/-- Odd-branch numerator vector associated to a Golay message and an
exceptional coordinate. -/
def oddShellVector (m : Message) (j : Fin 24) : IntegerWord24 :=
  oddNumerator (encode m) (oddShellCarry m j)

/-- Finite parameter type for the odd-branch norm-four family. -/
abbrev OddShellIndex := Message × Fin 24

/-- The realization map on odd-branch parameters. -/
def oddShellIndexVector (p : OddShellIndex) : IntegerWord24 :=
  oddShellVector p.1 p.2

/-- Exact coordinate-sum formula for the odd-branch carry family. -/
theorem oddShellCarry_coordinateSum (m : Message) (j : Fin 24) :
    coordinateSum (oddShellCarry m j) =
      -(hammingWeight (encode m) : ℤ) + (if encode m j = 0 then -1 else 1) := by
  let base := oddShellBaseline m
  let exceptional := if encode m j = 0 then -1 else 0
  have hupdate :
      (∑ i, Function.update base j exceptional i) =
        exceptional + ∑ i ∈ Finset.univ.erase j, base i := by
    simpa [Finset.sdiff_singleton_eq_erase] using
      (Finset.sum_update_of_mem (s := Finset.univ) (f := base) (i := j)
        (b := exceptional) (Finset.mem_univ j))
  have hbaseUpdate :
      (∑ i, base i) = base j + ∑ i ∈ Finset.univ.erase j, base i := by
    simpa using
      (Finset.sum_update_of_mem (s := Finset.univ) (f := base) (i := j)
        (b := base j) (Finset.mem_univ j))
  have hbaseSum : (∑ i, base i) = -(hammingWeight (encode m) : ℤ) := by
    rw [show (∑ i, base i) = -coordinateSum (wordLift (encode m)) by
      simp [base, oddShellBaseline, coordinateSum, wordLift, bitLift]]
    rw [coordinateSum_wordLift]
  have hcoordinate : base j = -bitLift (encode m j) := by
    rfl
  have hbase_relation :
      base j + ∑ i ∈ Finset.univ.erase j, base i =
        -(hammingWeight (encode m) : ℤ) := by
    rw [← hbaseSum]
    exact hbaseUpdate.symm
  change (∑ i, Function.update base j exceptional i) = _
  rw [hupdate]
  by_cases hb : encode m j = 0
  · have hbbase : base j = 0 := by
      simp [base, oddShellBaseline, bitLift, hb]
    simp [exceptional, hb]
    linarith
  · have hb1 : encode m j = 1 := by
      rcases f2_zero_or_one (encode m j) with hbit0 | hbit1
      · exact (hb hbit0).elim
      · exact hbit1
    have hbbase : base j = -1 := by
      simp [base, oddShellBaseline, bitLift, hb1]
    simp [exceptional, hb, hb1]
    linarith

/-- The exceptional-coordinate carry has odd coordinate sum, so the odd
numerator vector belongs to the actual parity-restricted carrier. -/
theorem oddShellCarry_sum_odd (m : Message) (j : Fin 24) :
    Odd (coordinateSum (oddShellCarry m j)) := by
  obtain ⟨k, hk⟩ := four_dvd_hammingWeight_encode m
  have hweight : (hammingWeight (encode m) : ℤ) = 4 * (k : ℤ) := by
    exact_mod_cast hk
  rw [oddShellCarry_coordinateSum, hweight]
  by_cases hb : encode m j = 0
  · rw [if_pos hb]
    refine ⟨-2 * (k : ℤ) - 1, ?_⟩
    ring
  · have hb1 : encode m j = 1 := by
      rcases f2_zero_or_one (encode m j) with hbit0 | hbit1 <;> simp_all
    rw [if_neg hb]
    refine ⟨-2 * (k : ℤ), ?_⟩
    ring

/-- Coordinate values in this odd-branch family are `±1` off the exceptional
coordinate and `±3` at it. -/
theorem oddShellVector_apply (m : Message) (j i : Fin 24) :
    oddShellVector m j i =
      if i = j then (if encode m i = 0 then -3 else 3)
      else if encode m i = 0 then 1 else -1 := by
  by_cases hij : i = j
  · subst i
    by_cases hb : encode m j = 0 <;>
      simp [oddShellVector, oddShellCarry, oddNumerator, wordLift, bitLift,
        oddShellBaseline, hb]
  · by_cases hb : encode m i = 0 <;>
      simp [oddShellVector, oddShellCarry, oddNumerator, wordLift, bitLift,
        oddShellBaseline, hij, hb]

/-- Odd-branch coordinates are always `±1` or `±3`, separating them from all
even-branch shell coordinates. -/
theorem oddShellVector_coord_cases (m : Message) (j i : Fin 24) :
    oddShellVector m j i = -3 ∨ oddShellVector m j i = 3 ∨
      oddShellVector m j i = -1 ∨ oddShellVector m j i = 1 := by
  rw [oddShellVector_apply]
  by_cases hij : i = j
  · subst i
    by_cases hb : encode m j = 0
    · simp [hb]
    · have hb1 : encode m j = 1 := by
        rcases f2_zero_or_one (encode m j) with hbit0 | hbit1 <;> simp_all
      simp [hb, hb1]
  · by_cases hb : encode m i = 0
    · simp [hij, hb]
    · have hb1 : encode m i = 1 := by
        rcases f2_zero_or_one (encode m i) with hbit0 | hbit1 <;> simp_all
      simp [hij, hb, hb1]

/-- Distinct message/exceptional-coordinate parameters produce distinct
integer numerator vectors. The exceptional coordinate is detected by its
`±3` entry; the remaining `±1` entries recover the encoded word. -/
theorem oddShellIndexVector_injective : Function.Injective oddShellIndexVector := by
  intro p q hpq
  rcases p with ⟨m, j⟩
  rcases q with ⟨n, k⟩
  change oddShellVector m j = oddShellVector n k at hpq
  have hjk : j = k := by
    by_contra hneq
    have hval := congrFun hpq j
    by_cases h₁ : encode m j = 0
    · by_cases h₂ : encode n j = 0 <;>
        simp [oddShellVector_apply, hneq, h₁, h₂] at hval
    · have h₁' : encode m j = 1 := by
        rcases f2_zero_or_one (encode m j) with hbit0 | hbit1 <;> simp_all
      by_cases h₂ : encode n j = 0
      · simp [oddShellVector_apply, hneq, h₁', h₂] at hval
      · have h₂' : encode n j = 1 := by
          rcases f2_zero_or_one (encode n j) with hbit0 | hbit1 <;> simp_all
        simp [oddShellVector_apply, hneq, h₁', h₂'] at hval
  subst k
  have hencode : encode m = encode n := by
    funext i
    have hval := congrFun hpq i
    by_cases h₁ : encode m i = 0
    · by_cases h₂ : encode n i = 0
      · exact h₁.trans h₂.symm
      · have h₂' : encode n i = 1 := by
          rcases f2_zero_or_one (encode n i) with hbit0 | hbit1 <;> simp_all
        by_cases hij : i = j
        · have hm0 : encode m j = 0 := by simpa [hij] using h₁
          have hn1 : encode n j = 1 := by simpa [hij] using h₂'
          simp [oddShellVector_apply, hij, hm0, hn1] at hval
        · simp [oddShellVector_apply, hij, h₁, h₂'] at hval
    · have h₁' : encode m i = 1 := by
        rcases f2_zero_or_one (encode m i) with hbit0 | hbit1 <;> simp_all
      by_cases h₂ : encode n i = 0
      · by_cases hij : i = j
        · have hm1 : encode m j = 1 := by simpa [hij] using h₁'
          have hn0 : encode n j = 0 := by simpa [hij] using h₂
          simp [oddShellVector_apply, hij, hm1, hn0] at hval
        · simp [oddShellVector_apply, hij, h₁', h₂] at hval
      · have h₂' : encode n i = 1 := by
          rcases f2_zero_or_one (encode n i) with hbit0 | hbit1 <;> simp_all
        exact h₁'.trans h₂'.symm
  have hmn : m = n := encode_injective hencode
  subst n
  rfl

/-- Every message/coordinate parameter gives an ambient real norm-four vector
by the exact one-exception correction criterion. -/
theorem oddShellVector_scaledNormSq (m : Message) (j : Fin 24) :
    (∑ i, scaledRealization (oddShellVector m j) i *
      scaledRealization (oddShellVector m j) i) = 4 := by
  have hnum : _root_.InfoGeometry.Combinatorics.LeechLattice.normSqNumerator
      (oddShellVector m j) = 32 := by
    apply (oddNumerator_normSq_eq_32_iff_single_exception _ _).2
    refine ⟨j, ?_, ?_⟩
    · by_cases hb : encode m j = 0
      · apply (oddNumerator_coordinate_correction_eq_one_iff _ _).2
        exact Or.inl ⟨hb, by simp [oddShellCarry, oddShellBaseline, hb, bitLift]⟩
      · have hb1 : encode m j = 1 := by
          rcases f2_zero_or_one (encode m j) with hbit0 | hbit1 <;> simp_all
        apply (oddNumerator_coordinate_correction_eq_one_iff _ _).2
        exact Or.inr ⟨hb1, by simp [oddShellCarry, oddShellBaseline, hb1, bitLift]⟩
    · intro i hne
      by_cases hb : encode m i = 0
      · apply (oddNumerator_coordinate_correction_eq_zero_iff _ _).2
        exact Or.inl ⟨hb, by simp [oddShellCarry, oddShellBaseline, hne, hb, bitLift]⟩
      · have hb1 : encode m i = 1 := by
          rcases f2_zero_or_one (encode m i) with hbit0 | hbit1 <;> simp_all
        apply (oddNumerator_coordinate_correction_eq_zero_iff _ _).2
        exact Or.inr ⟨hb1, by simp [oddShellCarry, oddShellBaseline, hne, hb1, bitLift]⟩
  rw [scaledRealization_normSq, hnum]
  norm_num

/-- Every indexed odd-branch norm-four vector is in the actual numerator
carrier, including its required odd coordinate-sum parity. -/
theorem oddShellVector_mem_numerator (m : Message) (j : Fin 24) :
    oddShellVector m j ∈ numerator := by
  have hc : encode m ∈ codeSubmodule := by
    apply (mem_code_iff_mem_codeSubmodule (encode m)).1
    exact Finset.mem_image.mpr ⟨m, Finset.mem_univ _, rfl⟩
  exact Or.inr ⟨encode m, hc, oddShellCarry m j,
    oddShellCarry_sum_odd m j, rfl⟩

/-- The `(message, exceptional coordinate)` family consists of actual vectors
in the scaled norm-four shell of the constructed numerator. -/
theorem oddShellVector_mem_shell (m : Message) (j : Fin 24) :
    oddShellVector m j ∈ numerator ∧
      (∑ i, scaledRealization (oddShellVector m j) i *
        scaledRealization (oddShellVector m j) i) = 4 :=
  ⟨oddShellVector_mem_numerator m j, oddShellVector_scaledNormSq m j⟩

/-- There are exactly 98,304 distinct actual odd-branch norm-four vectors in
the constructed numerator carrier. -/
theorem oddShellIndexVector_image_card :
    (Finset.univ.image oddShellIndexVector).card = 98304 := by
  rw [Finset.card_image_of_injective _ oddShellIndexVector_injective]
  rw [Finset.card_univ, Fintype.card_prod, Fintype.card_fun,
    ZMod.card, Fintype.card_fin]
  decide

/-- Every member of the finite odd-branch image is in the actual scaled
norm-four shell of the constructed numerator. -/
theorem oddShellIndexVector_image_mem_shell (p : OddShellIndex) :
    oddShellIndexVector p ∈ numerator ∧
      (∑ i, scaledRealization (oddShellIndexVector p) i *
        scaledRealization (oddShellIndexVector p) i) = 4 := by
  rcases p with ⟨m, j⟩
  exact oddShellVector_mem_shell m j

/-- Every norm-four vector in the odd branch is represented by the finite
`(message, exceptional coordinate)` family. This proves exhaustivity for this
branch alone; the full numerator shell still has even-branch cases. -/
theorem oddBranch_normFour_covered {a : IntegerWord24}
    (ha : a ∈ oddBranch)
    (hnorm : _root_.InfoGeometry.Combinatorics.LeechLattice.normSqNumerator a = 32) :
    ∃ p : OddShellIndex, oddShellIndexVector p = a := by
  rcases ha with ⟨c, hc, z, hz, hvec⟩
  have hnorm' : _root_.InfoGeometry.Combinatorics.LeechLattice.normSqNumerator (oddNumerator c z) = 32 := by
    rw [← hvec]
    exact hnorm
  have hclass := (oddNumerator_normSq_eq_32_iff_single_exception c z).1 hnorm'
  rcases hclass with ⟨j, hone, hzero⟩
  have hcCode : c ∈ InfoGeometry.Combinatorics.ExtendedBinaryGolay.code := (mem_code_iff_mem_codeSubmodule c).2 hc
  rcases Finset.mem_image.mp hcCode with ⟨m, -, hencode⟩
  subst c
  have hcarry : z = oddShellCarry m j := by
    funext i
    by_cases hij : i = j
    · subst i
      have hcorr := hone
      rw [oddNumerator_coordinate_correction_eq_one_iff] at hcorr
      rcases hcorr with ⟨hc0, hzj⟩ | ⟨hc1, hzj⟩
      · simpa [oddShellCarry, oddShellBaseline, hc0, wordLift, bitLift] using hzj
      · simpa [oddShellCarry, oddShellBaseline, hc1, wordLift, bitLift] using hzj
    · have hcorr := hzero i hij
      rw [oddNumerator_coordinate_correction_eq_zero_iff] at hcorr
      rcases hcorr with ⟨hc0, hzi⟩ | ⟨hc1, hzi⟩
      · simpa [oddShellCarry, Function.update_of_ne hij, oddShellBaseline,
          hc0, wordLift, bitLift] using hzi
      · simpa [oddShellCarry, Function.update_of_ne hij, oddShellBaseline,
          hc1, wordLift, bitLift] using hzi
  refine ⟨(m, j), ?_⟩
  change oddShellVector m j = a
  rw [oddShellVector, ← hcarry]
  exact hvec.symm

/-- Disjoint-sum index type for the three proposed pieces of the first shell:
the zero-codeword even branch, the nonzero-codeword even branch, and the odd
branch. -/
abbrev FirstShellIndex :=
  SignedPairIndex ⊕ (EvenSupportShellIndex ⊕ OddShellIndex)

/-- The realization map for the three-piece first-shell parameterization. -/
def firstShellVector : FirstShellIndex → IntegerWord24
  | Sum.inl p => signedPairVector p
  | Sum.inr (Sum.inl p) => evenSupportShellVector p
  | Sum.inr (Sum.inr p) => oddShellIndexVector p

/-- The norm-four shell of the explicit Golay numerator carrier, expressed
with the integral squared-norm numerator convention. -/
def numeratorNormFourShell : Set IntegerWord24 :=
  {a | a ∈ numerator ∧ _root_.InfoGeometry.Combinatorics.LeechLattice.normSqNumerator a = 32}

/-- A scaled squared norm of four is the same as numerator norm 32. -/
theorem numeratorNormSq_eq_32_of_scaledNormSq_eq_four (a : IntegerWord24)
    (h : ∑ i, _root_.InfoGeometry.Combinatorics.LeechLattice.scaledRealization a i *
      _root_.InfoGeometry.Combinatorics.LeechLattice.scaledRealization a i = 4) :
    _root_.InfoGeometry.Combinatorics.LeechLattice.normSqNumerator a = 32 := by
  have hscale := _root_.InfoGeometry.Combinatorics.LeechLattice.scaledRealization_normSq a
  rw [h] at hscale
  have hcast : (_root_.InfoGeometry.Combinatorics.LeechLattice.normSqNumerator a : ℝ) = 32 := by
    nlinarith
  exact_mod_cast hcast

/-- Every index in the combined family realizes a member of the numerator's
norm-four shell. -/
theorem firstShellVector_mem_normFourShell (p : FirstShellIndex) :
    firstShellVector p ∈ numeratorNormFourShell := by
  cases p with
  | inl s =>
    obtain ⟨hm, -, hnorm⟩ := signedPairVector_mem_shell s
    exact ⟨hm, numeratorNormSq_eq_32_of_scaledNormSq_eq_four _ hnorm⟩
  | inr rest =>
    cases rest with
    | inl e =>
      obtain ⟨hm, hnorm⟩ := evenSupportShellVector_mem_shell e
      exact ⟨hm, numeratorNormSq_eq_32_of_scaledNormSq_eq_four _ hnorm⟩
    | inr o =>
      obtain ⟨hm, hnorm⟩ := oddShellIndexVector_image_mem_shell o
      exact ⟨hm, numeratorNormSq_eq_32_of_scaledNormSq_eq_four _ hnorm⟩

/-- The signed-pair and nonzero-codeword even families are disjoint: a
coordinate in the weight-eight support has magnitude two in the latter, while
every signed-pair coordinate is divisible by four. -/
theorem signedPairVector_ne_evenSupportShellVector (s : SignedPairIndex)
    (p : EvenSupportShellIndex) :
    signedPairVector s ≠ evenSupportShellVector p := by
  intro h
  rcases p with ⟨m, signs⟩
  have hpos : 0 < Fintype.card (GolaySupport m.1) := by
    rw [golaySupport_card_of_weight_eight m.1 m.2]
    norm_num
  obtain ⟨i⟩ := Fintype.card_pos_iff.mp hpos
  have hvalue := congrFun h i.1
  obtain ⟨n, hn⟩ := signedPairVector_dvd_four s i.1
  rw [hn] at hvalue
  have hcase : evenSupportShellVector ⟨m, signs⟩ i.1 = 2 ∨
      evenSupportShellVector ⟨m, signs⟩ i.1 = -2 := by
    rw [evenSupportShellVector, evenShellVector_apply]
    by_cases hs : golaySupportSignExtend m.1 signs.1 i.1
    · simp [i.2, hs]
    · simp [i.2, hs]
  rcases hcase with hcase | hcase <;> rw [hcase] at hvalue <;> omega

/-- The odd family is disjoint from the even-support family by coordinate
parity. -/
theorem evenSupportShellVector_ne_oddShellVector (p : EvenSupportShellIndex)
    (m : Message) (j : Fin 24) :
    evenSupportShellVector p ≠ oddShellVector m j := by
  intro h
  have hvalue := congrFun h 0
  rcases evenSupportShellVector_coord_cases p 0 with heven | heven | heven <;>
    rcases oddShellVector_coord_cases m j 0 with hodd | hodd | hodd | hodd <;>
    rw [heven, hodd] at hvalue <;> norm_num at hvalue

/-- The odd family is disjoint from the signed-pair family by coordinate
parity. -/
theorem signedPairVector_ne_oddShellVector (s : SignedPairIndex)
    (m : Message) (j : Fin 24) :
    signedPairVector s ≠ oddShellVector m j := by
  intro h
  have hvalue := congrFun h 0
  obtain ⟨n, hn⟩ := signedPairVector_dvd_four s 0
  rw [hn] at hvalue
  rcases oddShellVector_coord_cases m j 0 with hodd | hodd | hodd | hodd <;>
    rw [hodd] at hvalue <;> omega

/-- The three family maps are jointly injective because their coordinate
values separate the even-zero, even-nonzero, and odd numerator branches. -/
theorem firstShellVector_injective : Function.Injective firstShellVector := by
  intro x y h
  cases x with
  | inl s =>
    cases y with
    | inl t =>
      have hst := signedPairVector_injective h
      subst t
      rfl
    | inr yrest =>
      cases yrest with
      | inl p => exact (signedPairVector_ne_evenSupportShellVector s p h).elim
      | inr q =>
        rcases q with ⟨m, j⟩
        exact (signedPairVector_ne_oddShellVector s m j h).elim
  | inr xrest =>
    cases xrest with
    | inl p =>
      cases y with
      | inl s =>
        exact (signedPairVector_ne_evenSupportShellVector s p h.symm).elim
      | inr yrest =>
        cases yrest with
        | inl q =>
          have hpq := evenSupportShellVector_injective h
          subst q
          rfl
        | inr q =>
          rcases q with ⟨m, j⟩
          exact (evenSupportShellVector_ne_oddShellVector p m j h).elim
    | inr q =>
      rcases q with ⟨m, j⟩
      cases y with
      | inl s =>
        exact (signedPairVector_ne_oddShellVector s m j h.symm).elim
      | inr yrest =>
        cases yrest with
        | inl p =>
          exact (evenSupportShellVector_ne_oddShellVector p m j h.symm).elim
        | inr q' =>
          rcases q' with ⟨n, k⟩
          have hmq := oddShellIndexVector_injective h
          exact congrArg (fun r : OddShellIndex => Sum.inr (Sum.inr r)) hmq

/-- The proposed three-piece parameter space has 196,560 indices. -/
theorem firstShellIndex_card : Fintype.card FirstShellIndex = 196560 := by
  have hOdd : Fintype.card OddShellIndex = 98304 := by
    have h := oddShellIndexVector_image_card
    rw [Finset.card_image_of_injective _ oddShellIndexVector_injective] at h
    simpa using h
  simp only [FirstShellIndex, Fintype.card_sum]
  rw [signedPairIndex_card, evenSupportShellIndex_card, hOdd]

/-- The injective three-family realization has exactly 196,560 distinct
vectors. Together with `numerator_normFour_covered`, this is the exact shell
count for the explicit Golay numerator carrier. -/
theorem firstShellVector_image_card :
    (Finset.univ.image firstShellVector).card = 196560 := by
  rw [Finset.card_image_of_injective Finset.univ firstShellVector_injective]
  exact firstShellIndex_card

/-- Every norm-four vector in the explicit Golay numerator is represented by
one of the three finite families. -/
theorem numerator_normFour_covered {a : IntegerWord24}
    (ha : a ∈ numerator)
    (hnorm : _root_.InfoGeometry.Combinatorics.LeechLattice.normSqNumerator a = 32) :
    ∃ p : FirstShellIndex, firstShellVector p = a := by
  change a ∈ evenBranch ∪ oddBranch at ha
  rcases ha with ha | ha
  · rcases ha with ⟨c, hc, z, hz, hvec⟩
    by_cases hc0 : c = 0
    · subst c
      obtain ⟨p, hp⟩ := evenZeroCode_normFour_covered z hvec hnorm
      exact ⟨Sum.inl p, hp⟩
    · obtain ⟨p, hp⟩ := evenNonzeroCode_normFour_covered c z hc hz hc0 hvec hnorm
      exact ⟨Sum.inr (Sum.inl p), hp⟩
  · obtain ⟨p, hp⟩ := oddBranch_normFour_covered ha hnorm
    exact ⟨Sum.inr (Sum.inr p), hp⟩

/-- The range of the combined finite-family realization is exactly the
norm-four shell of the explicit numerator carrier. -/
theorem firstShellVector_range_eq_numeratorNormFourShell :
    Set.range firstShellVector = numeratorNormFourShell := by
  apply Set.ext
  intro a
  constructor
  · rintro ⟨p, rfl⟩
    exact firstShellVector_mem_normFourShell p
  · intro ha
    rcases ha with ⟨ha, hnorm⟩
    obtain ⟨p, hp⟩ := numerator_normFour_covered ha hnorm
    exact ⟨p, hp⟩

/-! ### Transfer of the first shell to the standard Construction-B carrier -/

open InfoGeometry.Combinatorics.LeechLattice

/-- The norm-four shell in the real coordinate carrier identified by
`scaled_numerator_eq_constructionBLeechLattice`. -/
def constructionBNormFourShell : Set (Fin 24 → ℝ) :=
  {x | x ∈ constructionBLeechLattice ∧ ∑ i, x i * x i = 4}

/-- Scale the explicit finite first-shell parametrization into the standard
Construction-B real carrier. -/
def scaledFirstShellVector (p : FirstShellIndex) : Fin 24 → ℝ :=
  scaledRealization (firstShellVector p)

/-- Coordinatewise `1 / sqrt 8` realization is injective on the integral
coordinate carrier. -/
theorem scaledRealization_injective : Function.Injective scaledRealization := by
  intro a b hab
  funext i
  have hsqrt : Real.sqrt 8 ≠ 0 := by positivity
  have hi := congrFun hab i
  dsimp [scaledRealization] at hi
  have hcast : (a i : ℝ) = (b i : ℝ) := calc
    (a i : ℝ) = ((a i : ℝ) / Real.sqrt 8) * Real.sqrt 8 := by
      rw [div_mul_cancel₀ _ hsqrt]
    _ = ((b i : ℝ) / Real.sqrt 8) * Real.sqrt 8 := by rw [hi]
    _ = (b i : ℝ) := div_mul_cancel₀ _ hsqrt
  exact_mod_cast hcast

theorem scaledFirstShellVector_injective :
    Function.Injective scaledFirstShellVector := by
  intro p q hpq
  apply firstShellVector_injective
  exact scaledRealization_injective hpq

/-- The scaled finite-family range is exactly the norm-four shell of the
standard Construction-B carrier. -/
theorem scaledFirstShellVector_range_eq_constructionBNormFourShell :
    Set.range scaledFirstShellVector = constructionBNormFourShell := by
  apply Set.ext
  intro x
  constructor
  · rintro ⟨p, rfl⟩
    obtain ⟨ha, hnorm32⟩ := firstShellVector_mem_normFourShell p
    have hstd : firstShellVector p ∈ constructionBNumerator :=
      (numerator_iff_constructionBNumerator).mp ha
    have hscaled : ∑ i, scaledFirstShellVector p i * scaledFirstShellVector p i = 4 := by
      rw [scaledFirstShellVector,
        _root_.InfoGeometry.Combinatorics.LeechLattice.scaledRealization_normSq,
        hnorm32]
      norm_num
    exact ⟨⟨firstShellVector p, hstd, rfl⟩, hscaled⟩
  · rintro ⟨⟨a, ha, rfl⟩, hnorm⟩
    have hnum : a ∈ numerator :=
      (numerator_iff_constructionBNumerator).mpr ha
    have hnorm32 := numeratorNormSq_eq_32_of_scaledNormSq_eq_four a hnorm
    obtain ⟨p, hp⟩ := numerator_normFour_covered hnum hnorm32
    refine ⟨p, ?_⟩
    change scaledRealization (firstShellVector p) = scaledRealization a
    exact congrArg scaledRealization hp

/-- The standard Construction-B coordinate model has exactly 196,560
real-scaled vectors of squared norm four. -/
theorem constructionB_normFourShell_ncard :
    constructionBNormFourShell.ncard = 196560 := by
  rw [← scaledFirstShellVector_range_eq_constructionBNormFourShell,
    Set.ncard_range_of_injective scaledFirstShellVector_injective]
  rw [Nat.card_eq_fintype_card, firstShellIndex_card]

end InfoGeometry.Canonical.Candidates.LeechFirstShellCount
