/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import InfoGeometry.Combinatorics.LeechEvenIntegral

set_option autoImplicit false

/-!
# Construction-B congruence coordinates for the Golay numerator

The conventional integral Construction-B description uses a Golay word `c`,
a common coordinate residue `m ∈ {0,1}`, the congruences
`aᵢ ≡ m + 2 cᵢ (mod 4)`, and the global condition
`Σ aᵢ ≡ 4m (mod 8)`. This is the coordinate description used for the MOG
Leech lattice in the literature (compare Wilson's Conway-style coordinate
definition and `CFSG.Monster.codeLattice` in the external CFSG source). The
real coordinate normalization scales every coordinate by `1 / sqrt 8`.

This file proves that the repository's parity-parameterized numerator is
exactly the separately stated mod-four/mod-eight congruence carrier. That
carrier uses the published Construction-B coordinate formula, but this Lean
file does not import an independent MOG/CFSG model or prove a code-coordinate
isomorphism to one. The scaled image is therefore the repository's
Construction-B coordinate realization; uniqueness/classification of even
unimodular lattices is also outside this file.
-/

namespace InfoGeometry.Combinatorics.LeechLattice

open InfoGeometry.Combinatorics.ExtendedBinaryGolay
open InfoGeometry.Combinatorics.GolayConstructionA

/-- The integral Construction-B congruence carrier, stated by coordinate and
total-sum congruences rather than parity-labelled carries. -/
def constructionBNumerator : Set IntegerWord24 :=
  {a | ∃ m : ℤ, (m = 0 ∨ m = 1) ∧ ∃ c : Word24, c ∈ codeSubmodule ∧
    (∀ i, a i ≡ m + 2 * wordLift c i [ZMOD 4]) ∧
    coordinateSum a ≡ 4 * m [ZMOD 8]}

/-- The binary support of a fixed coordinate residue modulo four. -/
def constructionBResidueSupport (a : IntegerWord24) (r : ZMod 4) : Word24 :=
  fun i => if (a i : ZMod 4) = r then 1 else 0

/-- Residue-support presentation of Construction B. The common-parity clause
and mod-eight sum glue are part of the carrier data; the four support words
are required to lie in the same local cyclic Golay code as above. This is not
an identification with an independently presented MOG/CFSG code. -/
def constructionBResidueSupportNumerator (a : IntegerWord24) : Prop :=
  ∃ m : ℤ, (m = 0 ∨ m = 1) ∧
    (∀ i, (a i : ZMod 4) = (m : ZMod 4) ∨
      (a i : ZMod 4) = (m + 2 : ℤ)) ∧
    (∀ r : ZMod 4, constructionBResidueSupport a r ∈ codeSubmodule) ∧
    coordinateSum a ≡ 4 * m [ZMOD 8]

/-- The scaled real coordinate realization of the congruence carrier defined
above. -/
noncomputable def constructionBLeechLattice : Set (Fin 24 → ℝ) :=
  scaledRealization '' constructionBNumerator

private theorem constructionB_sum_even (c : Word24) (hc : c ∈ codeSubmodule)
    (z : IntegerWord24) (hz : Even (coordinateSum z)) :
    coordinateSum (evenNumerator c z) ≡ 0 [ZMOD 8] := by
  have hweight := four_dvd_hammingWeight c
    ((mem_code_iff_mem_codeSubmodule c).mpr hc)
  have hweightZ : (4 : ℤ) ∣ (hammingWeight c : ℤ) := by exact_mod_cast hweight
  obtain ⟨k, hk⟩ := hweightZ
  obtain ⟨n, hn⟩ := hz
  have hsum : coordinateSum (evenNumerator c z) =
      2 * (hammingWeight c : ℤ) + 4 * coordinateSum z := by
    simp only [coordinateSum, evenNumerator, Finset.sum_add_distrib,
      ← Finset.mul_sum]
    have hw : (∑ i : Fin 24, wordLift c i) = (hammingWeight c : ℤ) := by
      simpa [coordinateSum] using coordinateSum_wordLift c
    rw [hw]
  rw [Int.modEq_iff_dvd]
  refine ⟨-(k + n), ?_⟩
  rw [hsum, hk, hn]
  ring

private theorem constructionB_sum_odd (c : Word24) (hc : c ∈ codeSubmodule)
    (z : IntegerWord24) (hz : Odd (coordinateSum z)) :
    coordinateSum (oddNumerator c z) ≡ 4 [ZMOD 8] := by
  have hweight := four_dvd_hammingWeight c
    ((mem_code_iff_mem_codeSubmodule c).mpr hc)
  have hweightZ : (4 : ℤ) ∣ (hammingWeight c : ℤ) := by exact_mod_cast hweight
  obtain ⟨k, hk⟩ := hweightZ
  obtain ⟨n, hn⟩ := hz
  have hsum : coordinateSum (oddNumerator c z) =
      24 + 2 * (hammingWeight c : ℤ) + 4 * coordinateSum z := by
    simp only [coordinateSum, oddNumerator, Finset.sum_add_distrib,
      ← Finset.mul_sum,
      Finset.sum_const, Finset.card_univ, Fintype.card_fin]
    have hw : (∑ i : Fin 24, wordLift c i) = (hammingWeight c : ℤ) := by
      simpa [coordinateSum] using coordinateSum_wordLift c
    rw [hw]
    ring
  rw [Int.modEq_iff_dvd]
  refine ⟨-(k + n + 3), ?_⟩
  rw [hsum, hk, hn]
  ring

/-- Exact equivalence between the repository's carry/parity definition and
the conventional Construction-B congruence definition. -/
theorem numerator_iff_constructionBNumerator {a : IntegerWord24} :
    a ∈ numerator ↔ a ∈ constructionBNumerator := by
  constructor
  · intro ha
    rcases ha with ⟨c, hc, z, hz, rfl⟩ | ⟨c, hc, z, hz, rfl⟩
    · refine ⟨0, Or.inl rfl, c, hc, ?_, constructionB_sum_even c hc z hz⟩
      intro i
      rw [Int.modEq_iff_dvd]
      refine ⟨-z i, ?_⟩
      simp [evenNumerator, wordLift]
    · refine ⟨1, Or.inr rfl, c, hc, ?_, constructionB_sum_odd c hc z hz⟩
      intro i
      rw [Int.modEq_iff_dvd]
      refine ⟨-z i, ?_⟩
      simp [oddNumerator, wordLift]
  · rintro ⟨m, hm, c, hc, hcoord, hsum⟩
    let z : IntegerWord24 := fun i =>
      Classical.choose (Int.modEq_iff_dvd.mp (hcoord i).symm)
    have hzcoord (i : Fin 24) :
        a i = m + 2 * wordLift c i + 4 * z i := by
      have h := Classical.choose_spec (Int.modEq_iff_dvd.mp (hcoord i).symm)
      linarith
    have hweight := four_dvd_hammingWeight c
      ((mem_code_iff_mem_codeSubmodule c).mpr hc)
    have hweightZ : (4 : ℤ) ∣ (hammingWeight c : ℤ) := by exact_mod_cast hweight
    obtain ⟨k, hk⟩ := hweightZ
    have hcoordSum : coordinateSum a =
        24 * m + 2 * (hammingWeight c : ℤ) + 4 * coordinateSum z := by
      calc
        coordinateSum a = ∑ i, (m + 2 * wordLift c i + 4 * z i) := by
          apply Finset.sum_congr rfl
          intro i _
          exact hzcoord i
        _ = 24 * m + 2 * (hammingWeight c : ℤ) + 4 * coordinateSum z := by
          simp only [coordinateSum, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const,
            Finset.card_univ, Fintype.card_fin]
          have hw : (∑ i : Fin 24, wordLift c i) = (hammingWeight c : ℤ) := by
            simpa [coordinateSum] using coordinateSum_wordLift c
          rw [hw]
          ring
    have hdiv := Int.modEq_iff_dvd.mp hsum
    obtain ⟨q, hq⟩ := hdiv
    rcases hm with hm | hm
    · subst m
      have hzEven : Even (coordinateSum z) := by
        refine ⟨-(q + k), ?_⟩
        linarith [hcoordSum, hk, hq]
      have hvec : a = evenNumerator c z := by
        funext i
        rw [hzcoord i]
        simp [evenNumerator]
      rw [hvec]
      exact Or.inl ⟨c, hc, z, hzEven, rfl⟩
    · subst m
      have hzOdd : Odd (coordinateSum z) := by
        refine ⟨-(q + k + 3), ?_⟩
        linarith [hcoordSum, hk, hq]
      have hvec : a = oddNumerator c z := by
        funext i
        rw [hzcoord i]
        simp [oddNumerator]
      rw [hvec]
      exact Or.inr ⟨c, hc, z, hzOdd, rfl⟩

private theorem constructionB_wordLift_zero_or_one (c : Word24) (i : Fin 24) :
    wordLift c i = 0 ∨ wordLift c i = 1 := by
  have hv : (c i).val < 2 := ZMod.val_lt _
  by_cases h : (c i).val = 0
  · have hc : c i = 0 := by
      apply ZMod.val_injective 2
      simpa [h]
    left
    simp [wordLift, bitLift, hc]
  · have hv1 : (c i).val = 1 := by omega
    have hc : c i = 1 := by
      apply ZMod.val_injective 2
      rw [ZMod.val_one]
      exact hv1
    right
    simp [wordLift, bitLift, hc]

private theorem constructionB_wordLift_eq_zero_iff (c : Word24) (i : Fin 24) :
    wordLift c i = 0 ↔ c i = 0 := by
  by_cases hc : c i = 0
  · simp [wordLift, bitLift, hc]
  · have hc1 : c i = 1 := by
      apply ZMod.val_injective 2
      have hv : (c i).val < 2 := ZMod.val_lt _
      have hvne : (c i).val ≠ 0 := by
        intro hv0
        apply hc
        apply ZMod.val_injective 2
        simpa [hv0]
      have hv1 : (c i).val = 1 := by omega
      rw [ZMod.val_one]
      exact hv1
    simp [wordLift, bitLift, hc, hc1]

private theorem constructionB_wordLift_eq_one_iff (c : Word24) (i : Fin 24) :
    wordLift c i = 1 ↔ c i = 1 := by
  constructor
  · intro h
    have hc0 : c i ≠ 0 := by
      intro hc0
      simp [wordLift, bitLift, hc0] at h
    apply ZMod.val_injective 2
    have hv : (c i).val < 2 := ZMod.val_lt _
    have hv0 : (c i).val ≠ 0 := by
      intro hv0
      apply hc0
      apply ZMod.val_injective 2
      simpa [hv0]
    have hv1 : (c i).val = 1 := by omega
    rw [ZMod.val_one]
    exact hv1
  · intro hc
    simp [wordLift, bitLift, hc]

private theorem constructionB_residues_distinct (m : ℤ) :
    (m : ZMod 4) ≠ (m + 2 : ℤ) := by
  intro h
  have h' := congrArg (fun z : ZMod 4 => z - (m : ZMod 4)) h
  have h'' : (0 : ZMod 4) = 2 := by simpa [sub_self] using h'
  have hzero : (0 : ZMod 4) ≠ 2 := by decide
  exact hzero h''

private theorem constructionB_residueSupport_complement
    (a : IntegerWord24) (r₀ r₁ : ZMod 4)
    (h01 : r₀ ≠ r₁)
    (hparity : ∀ i, (a i : ZMod 4) = r₀ ∨ (a i : ZMod 4) = r₁) :
    constructionBResidueSupport a r₀ =
      1 + constructionBResidueSupport a r₁ := by
  funext i
  dsimp [constructionBResidueSupport]
  rcases hparity i with hi | hi
  · simp [hi, h01, h01.symm]
  · simp [hi, h01.symm]
    change (0 : ZMod 2) = 2
    exact (ZMod.natCast_self 2).symm

private theorem constructionB_residueSupport_else
    (a : IntegerWord24) (r₀ r₁ r : ZMod 4)
    (hr₀ : r ≠ r₀) (hr₁ : r ≠ r₁)
    (hparity : ∀ i, (a i : ZMod 4) = r₀ ∨ (a i : ZMod 4) = r₁) :
    constructionBResidueSupport a r = 0 := by
  funext i
  dsimp [constructionBResidueSupport]
  rcases hparity i with hi | hi
  · simp [hi, hr₀.symm]
  · simp [hi, hr₁.symm]

/-- The local Construction-B coordinate congruences are equivalent to the
all-residue-support form. This reformulates the same code and coordinate
ordering; it does not prove a coordinate isomorphism to the external MOG
Construction-B model. -/
theorem constructionBNumerator_iff_residueSupportNumerator
    (a : IntegerWord24) :
    a ∈ constructionBNumerator ↔ constructionBResidueSupportNumerator a := by
  constructor
  · rintro ⟨m, hm, c, hc, hcoord, hsum⟩
    have hcast (i : Fin 24) :
        (a i : ZMod 4) = (m + 2 * wordLift c i : ℤ) :=
      (ZMod.intCast_eq_intCast_iff _ _ 4).2 (hcoord i)
    have hparity (i : Fin 24) :
        (a i : ZMod 4) = (m : ZMod 4) ∨
          (a i : ZMod 4) = (m + 2 : ℤ) := by
      rcases constructionB_wordLift_zero_or_one c i with hi | hi
      · left
        simpa [hi] using hcast i
      · right
        simpa [hi] using hcast i
    have h01 : (m : ZMod 4) ≠ (m + 2 : ℤ) :=
      constructionB_residues_distinct m
    have hselected :
        constructionBResidueSupport a ((m + 2 : ℤ) : ZMod 4) = c := by
      funext i
      change (if (a i : ZMod 4) = ((m + 2 : ℤ) : ZMod 4) then 1 else 0) = c i
      rcases constructionB_wordLift_zero_or_one c i with hi | hi
      · have hci : c i = 0 := (constructionB_wordLift_eq_zero_iff c i).1 hi
        have hnot : (m + 2 * wordLift c i : ℤ) ≠ m + 2 := by
          rw [hi]
          omega
        simp [hcast i, hi, hci]
        exact (by decide : (2 : ZMod 4) ≠ 0)
      · have hci : c i = 1 := (constructionB_wordLift_eq_one_iff c i).1 hi
        simp [hcast i, hi, hci]
    have hsupports : ∀ r : ZMod 4, constructionBResidueSupport a r ∈ codeSubmodule := by
      intro r
      by_cases hr₁ : r = ((m + 2 : ℤ) : ZMod 4)
      · rw [hr₁, hselected]
        exact hc
      · by_cases hr₀ : r = (m : ZMod 4)
        · rw [hr₀, constructionB_residueSupport_complement a _ _ h01 hparity]
          apply codeSubmodule.add_mem one_mem_codeSubmodule
          exact hselected.symm ▸ hc
        · rw [constructionB_residueSupport_else a _ _ _ hr₀ hr₁ hparity]
          exact codeSubmodule.zero_mem
    exact ⟨m, hm, hparity, hsupports, hsum⟩
  · rintro ⟨m, hm, hparity, hsupports, hsum⟩
    let c : Word24 := constructionBResidueSupport a ((m + 2 : ℤ) : ZMod 4)
    have hc : c ∈ codeSubmodule := hsupports _
    have h01 : (m : ZMod 4) ≠ (m + 2 : ℤ) :=
      constructionB_residues_distinct m
    refine ⟨m, hm, c, hc, ?_, hsum⟩
    intro i
    rcases hparity i with hi | hi
    · have hci : c i = 0 := by
        simp [c, constructionBResidueSupport, hi]
        exact (by decide : (2 : ZMod 4) ≠ 0)
      have hword : wordLift c i = 0 :=
        (constructionB_wordLift_eq_zero_iff c i).2 hci
      have htarget :
          (a i : ZMod 4) = (m + 2 * wordLift c i : ℤ) := by
        rw [hi, hword]
        simp
      exact (ZMod.intCast_eq_intCast_iff _ _ 4).1 htarget
    · have hci : c i = 1 := by
        simp [c, constructionBResidueSupport, hi]
      have hword : wordLift c i = 1 :=
        (constructionB_wordLift_eq_one_iff c i).2 hci
      have htarget :
          (a i : ZMod 4) = (m + 2 * wordLift c i : ℤ) := by
        rw [hi, hword]
        simp
      exact (ZMod.intCast_eq_intCast_iff _ _ 4).1 htarget

/-- The numerator carrier agrees exactly with its conventional Construction-B
description. -/
theorem numerator_eq_constructionBNumerator :
    numerator = constructionBNumerator := by
  ext a
  exact numerator_iff_constructionBNumerator

/-- Under the `1 / sqrt 8` coordinate scaling, the explicit Golay numerator
has exactly the congruence carrier defined above. -/
theorem scaled_numerator_eq_constructionBLeechLattice :
    scaledRealization '' numerator = constructionBLeechLattice := by
  rw [constructionBLeechLattice, numerator_eq_constructionBNumerator]

/-- The carrier defined by `constructionBNumerator` has minimum nonzero
squared Euclidean norm four in the `1 / sqrt 8` normalization.  This packages
the previously proved numerator bound and explicit witness on the
mod-four/mod-eight coordinate set itself. -/
theorem constructionBLeechLattice_minimum_norm_four :
    (∀ x ∈ constructionBLeechLattice, x ≠ 0 →
      4 ≤ dotProduct x x) ∧
    (∃ x ∈ constructionBLeechLattice, x ≠ 0 ∧ dotProduct x x = 4) := by
  constructor
  · intro x hx hx0
    rcases hx with ⟨a, ha, rfl⟩
    have haNumerator : a ∈ numerator :=
      (numerator_iff_constructionBNumerator).2 ha
    have haNe : a ≠ 0 := by
      intro haZero
      apply hx0
      subst a
      ext i
      simp [scaledRealization]
    simpa [dotProduct] using
      InfoGeometry.Combinatorics.LeechEvenIntegral.scaled_normSq_ge_four_of_ne_zero
        haNumerator haNe
  · obtain ⟨a, ha, haNe, hnorm⟩ :=
      InfoGeometry.Combinatorics.LeechLattice.exists_scaled_norm_four_vector
    refine ⟨scaledRealization a, ?_, ?_, ?_⟩
    · exact ⟨a, (numerator_iff_constructionBNumerator).1 ha, rfl⟩
    · intro hzero
      apply haNe
      funext i
      have hi := congrFun hzero i
      change (a i : ℝ) / Real.sqrt 8 = 0 at hi
      have hs : Real.sqrt 8 ≠ 0 := by positivity
      have hz : (a i : ℝ) = 0 := (div_eq_zero_iff.mp hi).resolve_right hs
      exact_mod_cast hz
    · simpa [dotProduct] using hnorm

/-- The conventional scaled Construction-B set is an additive subgroup of
the real coordinate space. This packages the image carrier needed for a
Euclidean dual statement. -/
noncomputable def constructionBLeechAddSubgroup : AddSubgroup (Fin 24 → ℝ) where
  carrier := constructionBLeechLattice
  zero_mem' := by
    rw [← scaled_numerator_eq_constructionBLeechLattice]
    exact ⟨0, numeratorAddSubgroup.zero_mem, by
      ext i
      simp [scaledRealization]⟩
  add_mem' := by
    intro x y hx hy
    rw [← scaled_numerator_eq_constructionBLeechLattice] at hx hy ⊢
    rcases hx with ⟨a, ha, rfl⟩
    rcases hy with ⟨b, hb, rfl⟩
    refine ⟨a + b, numeratorAddSubgroup.add_mem ha hb, ?_⟩
    ext i
    simp [scaledRealization, add_div]
  neg_mem' := by
    intro x hx
    rw [← scaled_numerator_eq_constructionBLeechLattice] at hx ⊢
    rcases hx with ⟨a, ha, rfl⟩
    refine ⟨-a, numeratorAddSubgroup.neg_mem ha, ?_⟩
    ext i
    simp [scaledRealization, Int.cast_neg, neg_div]

/-- Every Construction-B numerator vector reduces modulo two to the common
coordinate word `m · 1`.  Thus the two Construction-B branches land in the
zero and all-ones words of the extended Golay code, respectively. -/
theorem constructionBNumerator_modTwo (a : IntegerWord24)
    (ha : a ∈ constructionBNumerator) :
    ∃ m : ℤ, (m = 0 ∨ m = 1) ∧
      reduceModTwo a = fun _ => (m : F₂) := by
  rcases ha with ⟨m, hm, c, hc, hcoord, hsum⟩
  refine ⟨m, hm, ?_⟩
  ext i
  have h := Int.modEq_iff_dvd.mp (hcoord i).symm
  obtain ⟨z, hz⟩ := h
  change (a i : F₂) = (m : F₂)
  have hcoord_exact : a i = m + 2 * wordLift c i + 4 * z := by
    linarith
  apply (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ 2).2
  refine ⟨-(wordLift c i + 2 * z), ?_⟩
  rw [hcoord_exact]
  ring

/-- The conventional Construction-B numerator is contained in the ordinary
Golay Construction-A numerator.  This is a one-way carrier map: Construction
B adds mod-four and global sum constraints, so this theorem does not identify
the two lattices or transfer unimodularity. -/
theorem constructionBNumerator_subset_constructionA :
    constructionBNumerator ⊆ GolayConstructionA.lattice := by
  intro a ha
  change reduceModTwo a ∈ codeSubmodule
  obtain ⟨m, hm, hred⟩ := constructionBNumerator_modTwo a ha
  rcases hm with hm | hm
  · subst m
    rw [hred]
    exact codeSubmodule.zero_mem
  · subst m
    rw [hred]
    exact one_mem_codeSubmodule

/-- The original parity/carry numerator has the same one-way inclusion into
Construction A, transported through its standard Construction-B
identification. -/
theorem numerator_subset_constructionA :
    numerator ⊆ GolayConstructionA.lattice := by
  intro a ha
  have hB : a ∈ constructionBNumerator :=
    numerator_iff_constructionBNumerator.mp ha
  exact constructionBNumerator_subset_constructionA hB

/-- The two numerator carriers are genuinely different: a vector with one
coordinate equal to `2` and all others zero lies in Construction A (its
mod-two reduction is zero), while its coordinate sum cannot satisfy the
Construction-B mod-eight gluing condition. This is a strictness statement for
the integral numerator carriers only. -/
theorem constructionA_has_vector_outside_constructionB :
    ∃ a : IntegerWord24, a ∈ GolayConstructionA.lattice ∧
      a ∉ constructionBNumerator := by
  let a : IntegerWord24 := fun i => if i = 0 then 2 else 0
  refine ⟨a, ?_, ?_⟩
  · change reduceModTwo a ∈ codeSubmodule
    have hred : reduceModTwo a = 0 := by
      funext i
      change (a i : F₂) = 0
      by_cases hi : i = 0
      · subst i
        exact (show (2 : F₂) = 0 by decide)
      · simp [a, hi]
    rw [hred]
    exact codeSubmodule.zero_mem
  · intro ha
    rcases ha with ⟨m, hm, c, hc, hcoord, hsum⟩
    have hsumA : coordinateSum a = 2 := by
      simp [coordinateSum, a]
    rw [hsumA] at hsum
    rcases hm with hm | hm
    · subst m
      norm_num at hsum
    · subst m
      norm_num at hsum

/-- Negation is the lattice's central inversion: it preserves the full
Construction-B carrier, including its branch and global mod-eight glue
condition. The branch-preserving proof is inherited from the numerator owner. -/
theorem neg_mem_constructionBNumerator {a : IntegerWord24}
    (ha : a ∈ constructionBNumerator) : -a ∈ constructionBNumerator := by
  apply numerator_iff_constructionBNumerator.mp
  apply neg_mem_numerator
  exact numerator_iff_constructionBNumerator.mpr ha

/-- Central inversion preserves the mod-two branch grade on all integral
words, since negation is the identity in characteristic two. -/
theorem reduceModTwo_neg (a : IntegerWord24) :
    reduceModTwo (-a) = reduceModTwo a := by
  ext i
  change ((-a i : ℤ) : F₂) = (a i : F₂)
  push_cast
  simp

/-- Set-map form of CPT-style central inversion on the standard Construction-B
numerator. This records only the algebraic sign symmetry, not a physical CPT
representation. -/
theorem neg_mapsTo_constructionBNumerator :
    Set.MapsTo (fun a : IntegerWord24 => -a)
      constructionBNumerator constructionBNumerator := by
  intro a ha
  exact neg_mem_constructionBNumerator ha

end InfoGeometry.Combinatorics.LeechLattice
