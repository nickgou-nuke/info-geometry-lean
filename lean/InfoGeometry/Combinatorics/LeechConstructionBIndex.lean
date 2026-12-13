/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import InfoGeometry.Combinatorics.LeechConstructionBIdentification
import Mathlib.LinearAlgebra.FreeModule.Finite.CardQuotient
import Mathlib.LinearAlgebra.FreeModule.ModN
import Mathlib.LinearAlgebra.FreeModule.PID
import Mathlib.GroupTheory.Index

set_option autoImplicit false

/-!
# Construction-B index and unimodularity

This file proves the index and scaled Gram determinant for the repository's
actual extended-Golay Construction-B numerator. The coordinate carrier is
identified in `LeechConstructionBIdentification`; the proof here computes its
index from the mod-four Golay residues and the single global mod-eight
condition.
-/

namespace InfoGeometry.Combinatorics.LeechConstructionBIndex

open InfoGeometry.Combinatorics.ExtendedBinaryGolay
open InfoGeometry.Combinatorics.GolayConstructionA
open InfoGeometry.Combinatorics.LeechLattice
open Module

def allOnes : Word24 := fun _ => 1

def bitLift4 (t : F₂) : ZMod 4 := (t.val : ZMod 4)

def resid4 (m : F₂) (d : Word24) : Fin 24 → ZMod 4 :=
  fun i => bitLift4 m + 2 * bitLift4 (d i)

theorem resid4_add (m m' : F₂) (d d' : Word24) :
    resid4 m d + resid4 m' d' =
      resid4 (m + m') (d + d' + (m * m') • allOnes) := by
  funext i
  simp only [resid4, Pi.add_apply, Pi.smul_apply, smul_eq_mul, allOnes]
  generalize d i = a
  generalize d' i = b
  revert m m' a b
  decide

theorem resid4_neg (m : F₂) (d : Word24) :
    -resid4 m d = resid4 m (d + m • allOnes) := by
  funext i
  simp only [resid4, Pi.neg_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
    allOnes]
  generalize d i = a
  revert m a
  decide

theorem resid4_inj {m m' : F₂} {d d' : Word24}
    (h : resid4 m d = resid4 m' d') : m = m' ∧ d = d' := by
  have key : ∀ m m' a b : F₂,
      bitLift4 m + 2 * bitLift4 a = bitLift4 m' + 2 * bitLift4 b →
      m = m' ∧ a = b := by decide
  refine ⟨(key m m' (d 0) (d' 0) (by simpa [resid4] using congrFun h 0)).1,
    funext fun i => ?_⟩
  exact (key m m' (d i) (d' i) (by simpa [resid4] using congrFun h i)).2

def resid4Subgroup : AddSubgroup (Fin 24 → ZMod 4) where
  carrier := {x | ∃ m : F₂, ∃ d ∈ codeSubmodule, x = resid4 m d}
  zero_mem' := by
    refine ⟨0, 0, codeSubmodule.zero_mem, ?_⟩
    funext i
    simp [resid4, bitLift4]
  add_mem' := by
    rintro x y ⟨m, d, hd, rfl⟩ ⟨m', d', hd', rfl⟩
    refine ⟨m + m', d + d' + (m * m') • allOnes,
      codeSubmodule.add_mem (codeSubmodule.add_mem hd hd')
        (codeSubmodule.smul_mem _ ?_), resid4_add m m' d d'⟩
    change (1 : Word24) ∈ codeSubmodule
    exact one_mem_codeSubmodule
  neg_mem' := by
    rintro x ⟨m, d, hd, rfl⟩
    refine ⟨m, d + m • allOnes,
      codeSubmodule.add_mem hd (codeSubmodule.smul_mem _ ?_), resid4_neg m d⟩
    change (1 : Word24) ∈ codeSubmodule
    exact one_mem_codeSubmodule

theorem card_resid4Subgroup : Nat.card resid4Subgroup = 2 ^ 13 := by
  let f : F₂ × codeSubmodule → resid4Subgroup := fun p =>
    ⟨resid4 p.1 p.2, p.1, p.2, p.2.2, rfl⟩
  have hf : Function.Bijective f := by
    refine ⟨fun p q h => ?_, ?_⟩
    · have h' := resid4_inj (congrArg Subtype.val h)
      exact Prod.ext h'.1 (Subtype.ext h'.2)
    · rintro ⟨_, m, d, hd, rfl⟩
      exact ⟨(m, ⟨d, hd⟩), rfl⟩
  let e : codeSubmodule ≃ {w : Word24 // w ∈ ExtendedBinaryGolay.code} := {
    toFun := fun c => ⟨c.val, (mem_code_iff_mem_codeSubmodule c.val).2 c.property⟩
    invFun := fun c => ⟨c.val, (mem_code_iff_mem_codeSubmodule c.val).1 c.property⟩
    left_inv := fun c => Subtype.ext rfl
    right_inv := fun c => Subtype.ext rfl }
  have hc : Nat.card codeSubmodule = 4096 := by
    rw [Nat.card_congr e, Nat.card_eq_fintype_card]
    simp [card_code]
  calc
    Nat.card resid4Subgroup = Nat.card (F₂ × codeSubmodule) :=
      Nat.card_congr (Equiv.ofBijective f hf).symm
    _ = Nat.card F₂ * Nat.card codeSubmodule := Nat.card_prod _ _
    _ = 2 * 4096 := by rw [Nat.card_zmod, hc]
    _ = 2 ^ 13 := by norm_num

def red4 : IntegerWord24 →+ (Fin 24 → ZMod 4) where
  toFun u i := (u i : ZMod 4)
  map_zero' := by funext i; simp
  map_add' := by intro u v; funext i; simp

theorem red4_surjective : Function.Surjective red4 := by
  intro x
  refine ⟨fun i => (x i).val, funext fun i => ?_⟩
  simp [red4]

def mod4Carrier : AddSubgroup IntegerWord24 := resid4Subgroup.comap red4

theorem bitLift4_eq (t : F₂) :
    bitLift4 t = ((bitLift t : ℤ) : ZMod 4) := by
  fin_cases t <;> rfl

theorem mem_mod4Carrier_iff (a : IntegerWord24) :
  a ∈ mod4Carrier ↔ ∃ m : F₂, ∃ d ∈ codeSubmodule,
      ∀ i, a i ≡ bitLift m + 2 * bitLift (d i) [ZMOD 4] := by
  constructor
  · intro ha
    change red4 a ∈ resid4Subgroup at ha
    obtain ⟨m, d, hd, heq⟩ := ha
    refine ⟨m, d, hd, fun i => ?_⟩
    have hi := congrFun heq i
    change (a i : ZMod 4) = resid4 m d i at hi
    have hi' : (a i : ZMod 4) =
        ((bitLift m + 2 * bitLift (d i) : ℤ) : ZMod 4) := by
      simpa only [resid4, bitLift4_eq, Int.cast_add, Int.cast_mul,
        Int.cast_ofNat] using hi
    exact (ZMod.intCast_eq_intCast_iff _ _ 4).1 hi'
  · rintro ⟨m, d, hd, hcoord⟩
    change red4 a ∈ resid4Subgroup
    refine ⟨m, d, hd, funext fun i => ?_⟩
    rw [resid4, bitLift4_eq, bitLift4_eq]
    change (a i : ZMod 4) = _
    simpa only [Int.cast_add, Int.cast_mul, Int.cast_ofNat] using
      (ZMod.intCast_eq_intCast_iff _ _ 4).2 (hcoord i)

theorem numerator_le_mod4Carrier : numeratorAddSubgroup ≤ mod4Carrier := by
  intro a ha
  apply (mem_mod4Carrier_iff a).2
  have hstd := numerator_iff_constructionBNumerator.mp ha
  obtain ⟨m, hm, c, hc, hcoord, _⟩ := hstd
  refine ⟨(m : F₂), c, hc, fun i => ?_⟩
  have hcoord' := hcoord i
  rcases hm with hm | hm <;> subst m
  · simpa [bitLift, wordLift] using hcoord'
  · simpa [bitLift, wordLift] using hcoord'

theorem bitLift_zero_or_one (m : F₂) : bitLift m = 0 ∨ bitLift m = 1 := by
  fin_cases m
  · exact Or.inl rfl
  · exact Or.inr rfl

theorem mem_numerator_iff_sum_condition (a : IntegerWord24)
    (ha : a ∈ mod4Carrier) :
    a ∈ numerator ↔ coordinateSum a ≡ 4 * (a 0 % 2) [ZMOD 8] := by
  obtain ⟨m, d, hd, hcoord⟩ := (mem_mod4Carrier_iff a).mp ha
  have hparity : bitLift m = a 0 % 2 := by
    have h := hcoord 0
    unfold Int.ModEq at h
    rcases bitLift_zero_or_one m with hm | hm <;>
      rcases bitLift_zero_or_one (d 0) with hd0 | hd1 <;> omega
  constructor
  · intro hn
    obtain ⟨m', hm', d', hd', hcoord', hsum'⟩ :=
      (numerator_iff_constructionBNumerator.mp hn)
    have hmParity : m' = a 0 % 2 := by
      have h := hcoord' 0
      unfold Int.ModEq at h
      rcases hm' with hm' | hm' <;> omega
    rw [hmParity] at hsum'
    exact hsum'
  · intro hs
    have hm' : bitLift m = 0 ∨ bitLift m = 1 := bitLift_zero_or_one m
    have hsum' : coordinateSum a ≡ 4 * bitLift m [ZMOD 8] := by
      simpa [hparity] using hs
    apply (numerator_iff_constructionBNumerator).mpr
    refine ⟨bitLift m, hm', d, hd, ?_, hsum'⟩
    intro i
    simpa [wordLift] using hcoord i

private theorem coordinateSum_mod4_zero_of_mem_mod4Carrier
    (a : IntegerWord24) (ha : a ∈ mod4Carrier) :
    coordinateSum a % 4 = 0 := by
  obtain ⟨m, d, hd, hcoord⟩ := (mem_mod4Carrier_iff a).mp ha
  let k : Fin 24 → ℤ := fun i =>
    (a i - bitLift m - 2 * bitLift (d i)) / 4
  have hcoordExact (i : Fin 24) :
      a i = bitLift m + 2 * bitLift (d i) + 4 * k i := by
    have h := hcoord i
    unfold Int.ModEq at h
    dsimp [k]
    omega
  have hsum : coordinateSum a =
      24 * bitLift m + 2 * hammingWeight d + 4 * (∑ i, k i) := by
    have hword : (∑ i, bitLift (d i)) = hammingWeight d := by
      simpa [coordinateSum, wordLift] using coordinateSum_wordLift d
    rw [coordinateSum]
    calc
      (∑ i, a i) = ∑ i, (bitLift m + 2 * bitLift (d i) + 4 * k i) := by
        apply Finset.sum_congr rfl
        intro i _
        rw [hcoordExact]
      _ = (∑ _i : Fin 24, bitLift m) +
          2 * (∑ i, bitLift (d i)) + 4 * (∑ i, k i) := by
        simp only [Finset.sum_add_distrib, ← Finset.mul_sum]
      _ = 24 * bitLift m + 2 * hammingWeight d + 4 * (∑ i, k i) := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, hword]
        ring
  have hweight : 4 ∣ (hammingWeight d : ℤ) := by
    exact_mod_cast (four_dvd_hammingWeight d
      ((mem_code_iff_mem_codeSubmodule d).mpr hd))
  obtain ⟨q, hq⟩ := hweight
  rw [hsum, hq]
  omega

theorem index_mod4Carrier : mod4Carrier.index = 2 ^ 35 := by
  rw [mod4Carrier, AddSubgroup.index_comap_of_surjective _ red4_surjective]
  have h := resid4Subgroup.index_mul_card
  rw [card_resid4Subgroup, Nat.card_fun, Nat.card_zmod, Nat.card_fin] at h
  have h' : resid4Subgroup.index * 2 ^ 13 = 2 ^ 35 * 2 ^ 13 := by
    rw [h]
    norm_num
  exact Nat.eq_of_mul_eq_mul_right (by norm_num) h'

def fourSingle : IntegerWord24 := (4 : ℤ) • (Pi.single 0 1 : IntegerWord24)

theorem fourSingle_mem_mod4Carrier : fourSingle ∈ mod4Carrier := by
  change red4 fourSingle ∈ resid4Subgroup
  have hz : red4 fourSingle = 0 := by
    funext i
    by_cases hi : i = 0
    · subst i
      change ((4 : ℤ) : ZMod 4) = 0
      exact (show (4 : ZMod 4) = 0 by decide)
    · simp [red4, fourSingle, hi]
  rw [hz]
  exact resid4Subgroup.zero_mem

theorem relIndex_numerator_mod4Carrier :
    numeratorAddSubgroup.relIndex mod4Carrier = 2 := by
  rw [AddSubgroup.relIndex, AddSubgroup.index_eq_two_iff]
  refine ⟨⟨fourSingle, fourSingle_mem_mod4Carrier⟩, fun b => ?_⟩
  simp only [AddSubgroup.mem_addSubgroupOf, AddSubgroup.coe_add]
  have hb4 : (b : IntegerWord24) + fourSingle ∈ mod4Carrier :=
    mod4Carrier.add_mem b.2 fourSingle_mem_mod4Carrier
  have hsum4 : coordinateSum (b : IntegerWord24) % 4 = 0 :=
    coordinateSum_mod4_zero_of_mem_mod4Carrier _ b.2
  have hsum : coordinateSum ((b : IntegerWord24) + fourSingle) =
      coordinateSum (b : IntegerWord24) + 4 := by
    simp [fourSingle, coordinateSum, Finset.sum_add_distrib, Finset.sum_smul,
      Pi.single_apply]
  have h0 : ((b : IntegerWord24) + fourSingle) 0 = (b : IntegerWord24) 0 + 4 := by
    simp [fourSingle]
  change Xor (((b : IntegerWord24) + fourSingle) ∈ numerator)
    ((b : IntegerWord24) ∈ numerator)
  rw [mem_numerator_iff_sum_condition _ hb4,
    mem_numerator_iff_sum_condition _ b.2, hsum, h0]
  by_cases h : coordinateSum (b : IntegerWord24) ≡
      4 * ((b : IntegerWord24) 0 % 2) [ZMOD 8]
  · have hnot : ¬ (coordinateSum (b : IntegerWord24) + 4 ≡
        4 * (((b : IntegerWord24) 0 + 4) % 2) [ZMOD 8]) := by
      intro hplus
      have hcoordMod : ((b : IntegerWord24) 0 + 4) % 2 =
          (b : IntegerWord24) 0 % 2 := by omega
      rw [hcoordMod] at hplus
      unfold Int.ModEq at h hplus
      omega
    simp [h, hnot]
  · have hplus : coordinateSum (b : IntegerWord24) + 4 ≡
        4 * (((b : IntegerWord24) 0 + 4) % 2) [ZMOD 8] := by
      have hcoordMod : ((b : IntegerWord24) 0 + 4) % 2 =
          (b : IntegerWord24) 0 % 2 := by omega
      rw [hcoordMod]
      unfold Int.ModEq at h ⊢
      omega
    simp [h, hplus]

theorem numeratorAddSubgroup_index : numeratorAddSubgroup.index = 2 ^ 36 := by
  have hindex := AddSubgroup.relIndex_mul_index numerator_le_mod4Carrier
  rw [relIndex_numerator_mod4Carrier, index_mod4Carrier] at hindex
  norm_num at hindex ⊢
  exact hindex.symm

/-- The extended binary Golay Construction-A lattice has index `2^12` in
`Z^24`: reduction modulo two is onto, and its image code has dimension 12. -/
theorem constructionA_index : GolayConstructionA.lattice.index = 2 ^ 12 := by
  have hsurj : Function.Surjective GolayConstructionA.reduceModTwo := by
    intro c
    refine ⟨fun i => (c i).val, ?_⟩
    ext i
    simp [GolayConstructionA.reduceModTwo]
  have hcodeCard : Nat.card codeSubmodule = 2 ^ 12 := by
    let e : codeSubmodule ≃ {w : Word24 // w ∈ ExtendedBinaryGolay.code} := {
      toFun := fun c => ⟨c.val, (mem_code_iff_mem_codeSubmodule c.val).2 c.property⟩
      invFun := fun c => ⟨c.val, (mem_code_iff_mem_codeSubmodule c.val).1 c.property⟩
      left_inv := fun c => Subtype.ext rfl
      right_inv := fun c => Subtype.ext rfl }
    rw [Nat.card_congr e, Nat.card_eq_fintype_card]
    simp [card_code]
  have hwordCard : Nat.card Word24 = 2 ^ 24 := by
    rw [Nat.card_eq_fintype_card, Fintype.card_fun]
    rw [Fintype.card_fin, ZMod.card]
  have hcodeAddCard : Nat.card (↥codeSubmodule.toAddSubgroup) = 2 ^ 12 := by
    change Nat.card codeSubmodule = 2 ^ 12
    exact hcodeCard
  have hcodeIndex : codeSubmodule.toAddSubgroup.index = 2 ^ 12 := by
    have hmul := codeSubmodule.toAddSubgroup.index_mul_card
    rw [hcodeAddCard, hwordCard] at hmul
    change codeSubmodule.toAddSubgroup.index * 4096 = 16777216 at hmul
    let n := codeSubmodule.toAddSubgroup.index
    have hn : n * 4096 = 16777216 := hmul
    have hn' : n = 4096 := by
      apply Nat.eq_of_mul_eq_mul_right (by norm_num : 0 < 4096)
      calc
        n * 4096 = 16777216 := hn
        _ = 4096 * 4096 := by norm_num
    change n = 2 ^ 12
    rw [show 2 ^ 12 = 4096 by norm_num]
    exact hn'
  change (codeSubmodule.toAddSubgroup.comap GolayConstructionA.reduceModTwo).index = _
  rw [AddSubgroup.index_comap_of_surjective _ hsurj]
  exact hcodeIndex

/-- Construction B is an index-`2^24` sublattice of the ordinary Golay
Construction-A lattice. This relative index records the combined mod-four
coordinate and mod-eight total-sum gluing conditions. -/
theorem constructionB_relIndex_constructionA :
    numeratorAddSubgroup.relIndex GolayConstructionA.lattice = 2 ^ 24 := by
  have hle : numeratorAddSubgroup ≤ GolayConstructionA.lattice := by
    intro a ha
    exact numerator_subset_constructionA ha
  have hindex := AddSubgroup.relIndex_mul_index hle
  rw [numeratorAddSubgroup_index, constructionA_index] at hindex
  have hpow12 : 2 ^ 12 = 4096 := by norm_num
  have hpow24 : 2 ^ 24 = 16777216 := by norm_num
  have hpow36 : 2 ^ 36 = 68719476736 := by norm_num
  rw [hpow12, hpow36] at hindex
  change numeratorAddSubgroup.relIndex GolayConstructionA.lattice * 4096 =
    68719476736 at hindex
  let r := numeratorAddSubgroup.relIndex GolayConstructionA.lattice
  have hr : r * 4096 = 68719476736 := hindex
  have hr' : r = 16777216 := by
    apply Nat.eq_of_mul_eq_mul_right (by norm_num : 0 < 4096)
    calc
      r * 4096 = 68719476736 := hr
      _ = 16777216 * 4096 := by norm_num
  rw [hpow24]
  change r = 16777216
  exact hr'

theorem nonempty_basis_numerator :
    Nonempty (Basis (Fin 24) ℤ numeratorAddSubgroup) := by
  classical
  obtain ⟨n, b⟩ := Submodule.basisOfPid (Pi.basisFun ℤ (Fin 24))
    numeratorAddSubgroup.toIntSubmodule
  have hn : n = 24 := by
    have h1 : finrank ℤ numeratorAddSubgroup.toIntSubmodule = n := by
      rw [finrank_eq_card_basis b, Fintype.card_fin]
    have hfin : Finite
        ((Fin 24 → ℤ) ⧸ numeratorAddSubgroup.toIntSubmodule) := by
      have h := numeratorAddSubgroup_index
      rw [AddSubgroup.index] at h
      have h' : Nat.card
          ((Fin 24 → ℤ) ⧸ numeratorAddSubgroup.toIntSubmodule) = 2 ^ 36 := h
      exact Nat.finite_of_card_ne_zero (by rw [h']; positivity)
    have h2 := (Submodule.finiteQuotient_iff _).1 hfin
    rw [h1] at h2
    rw [finrank_fin_fun] at h2
    exact h2
  subst hn
  exact ⟨b⟩

def scaledInner (u v : IntegerWord24) : ℚ :=
  (∑ i, (u i : ℚ) * (v i : ℚ)) / 8

/-- Matrix units witnessing noncommutativity of the ambient square integer
matrix algebra used for the basis-coordinate Gram calculation. This separate
algebra fact is not used as evidence in the metric determinant proof. -/
def basisMatrixE00 : Matrix (Fin 24) (Fin 24) ℤ :=
  fun i j => if i = 0 ∧ j = 0 then 1 else 0

/-- The `(0,1)` matrix unit in the same ambient matrix algebra. -/
def basisMatrixE01 : Matrix (Fin 24) (Fin 24) ℤ :=
  fun i j => if i = 0 ∧ j = 1 then 1 else 0

/-- The ambient `24 × 24` matrix algebra over `ℤ` is noncommutative. -/
theorem basisMatrixUnits_noncommute :
    basisMatrixE00 * basisMatrixE01 ≠ basisMatrixE01 * basisMatrixE00 := by
  intro h
  have h01 := congrFun (congrFun h 0) 1
  have hleft : (basisMatrixE00 * basisMatrixE01) 0 1 = 1 := by
    simp [basisMatrixE00, basisMatrixE01, Matrix.mul_apply]
  have hright : (basisMatrixE01 * basisMatrixE00) 0 1 = 0 := by
    simp [basisMatrixE00, basisMatrixE01, Matrix.mul_apply]
  rw [hleft, hright] at h01
  norm_num at h01

theorem det_gram_numerator
    (b : Basis (Fin 24) ℤ numeratorAddSubgroup) :
    (Matrix.of fun i j => scaledInner (b i) (b j)).det = 1 := by
  classical
  have hidx := AddSubgroup.index_eq_natAbs_det
    (Pi.basisFun ℤ (Fin 24)) numeratorAddSubgroup b
  rw [numeratorAddSubgroup_index, Basis.det_apply] at hidx
  set A : Matrix (Fin 24) (Fin 24) ℤ :=
    (Pi.basisFun ℤ (Fin 24)).toMatrix fun i => (b i : IntegerWord24) with hA
  have hAij : ∀ i j, A i j = (b j : IntegerWord24) i := by
    intro i j
    rw [hA, Basis.toMatrix_apply, Pi.basisFun_repr]
  have hgram : (Matrix.of fun i j => scaledInner (b i) (b j)) =
      (8 : ℚ)⁻¹ • (Matrix.transpose (A.map (Int.castRingHom ℚ)) *
        A.map (Int.castRingHom ℚ)) := by
    ext i j
    simp only [Matrix.of_apply, scaledInner, Matrix.smul_apply, Matrix.mul_apply,
      Matrix.transpose_apply, Matrix.map_apply, hAij, eq_intCast, smul_eq_mul]
    ring
  have hdet : (A.map (Int.castRingHom ℚ)).det = (A.det : ℚ) := by
    simpa using (RingHom.map_det (Int.castRingHom ℚ) A).symm
  rw [hgram, Matrix.det_smul, Matrix.det_mul, Matrix.det_transpose, hdet,
    Fintype.card_fin]
  have hsq : (A.det : ℚ) * (A.det : ℚ) = (2 : ℚ) ^ 72 := by
    have h : (A.det.natAbs : ℤ) = 2 ^ 36 := by
      rw [← hidx]
      norm_num
    have h2 : A.det * A.det = 2 ^ 72 := by
      rw [← Int.natAbs_mul_self' A.det, h]
      norm_num
    exact_mod_cast h2
  rw [hsq]
  norm_num

/-- The same Gram determinant in the actual real `1 / sqrt 8` coordinate
realization, rather than only in a rational rescaling of its entries. -/
theorem det_gram_scaled_realization
    (b : Basis (Fin 24) ℤ numeratorAddSubgroup) :
    (Matrix.of fun i j =>
      InfoGeometry.Combinatorics.LeechEvenIntegral.scaledInnerProduct
        (b i) (b j)).det = 1 := by
  classical
  have hentry (i j : Fin 24) :
      ((scaledInner (b i) (b j) : ℚ) : ℝ) =
        InfoGeometry.Combinatorics.LeechEvenIntegral.scaledInnerProduct
          (b i) (b j) := by
    rw [InfoGeometry.Combinatorics.LeechEvenIntegral.scaledInnerProduct_eq]
    simp [scaledInner, InfoGeometry.Combinatorics.LeechEvenIntegral.innerNumerator]
  have hmap :
      (Matrix.of fun i j =>
        InfoGeometry.Combinatorics.LeechEvenIntegral.scaledInnerProduct
          (b i) (b j) : Matrix (Fin 24) (Fin 24) ℝ) =
      (Matrix.of fun i j => scaledInner (b i) (b j)).map (Rat.castHom ℝ) := by
    ext i j
    exact (hentry i j).symm
  rw [hmap]
  have hdet := RingHom.map_det (Rat.castHom ℝ)
    (Matrix.of fun i j => scaledInner (b i) (b j))
  have hdet' :
      ((Matrix.of fun i j => scaledInner (b i) (b j)).map
        (Rat.castHom ℝ)).det =
        ((Matrix.of fun i j => scaledInner (b i) (b j)).det : ℝ) := by
    simpa using hdet.symm
  rw [hdet', det_gram_numerator]
  norm_num

/-- Coordinate matrix whose `j`th column is the actual scaled real image of
the `j`th vector in a numerator subgroup basis. -/
noncomputable def scaledRealBasisMatrix
    (b : Basis (Fin 24) ℤ numeratorAddSubgroup) :
    Matrix (Fin 24) (Fin 24) ℝ :=
  fun i j => scaledRealization (b j) i

/-- The scaled images of a numerator subgroup basis form a basis of the real
24-dimensional ambient coordinate space. The determinant-one Gram theorem
proves that their column matrix is nonsingular. -/
noncomputable def scaledRealBasis
    (b : Basis (Fin 24) ℤ numeratorAddSubgroup) :
    Basis (Fin 24) ℝ (Fin 24 → ℝ) := by
  let V := scaledRealBasisMatrix b
  have hgram :
      (Matrix.of fun i j =>
        InfoGeometry.Combinatorics.LeechEvenIntegral.scaledInnerProduct
          (b i) (b j)) = (Matrix.transpose V) * V := by
    ext i j
    change (∑ k, scaledRealization (b i) k * scaledRealization (b j) k) =
      ∑ k, scaledRealization (b i) k * scaledRealization (b j) k
    rfl
  have hdetGram := det_gram_scaled_realization b
  rw [hgram, Matrix.det_mul, Matrix.det_transpose] at hdetGram
  have hdetV : V.det ≠ 0 := by
    intro hzero
    rw [hzero] at hdetGram
    norm_num at hdetGram
  have hli : LinearIndependent ℝ (fun j => Matrix.col V j) :=
    Matrix.linearIndependent_cols_of_det_ne_zero hdetV
  have hspan :
      Submodule.span ℝ (Set.range fun j => Matrix.col V j) = ⊤ := by
    apply Submodule.eq_top_of_finrank_eq
    rw [finrank_span_eq_card hli, Fintype.card_fin, finrank_fin_fun]
  exact Basis.mk hli (le_of_eq hspan.symm)

/-- A real basis vector from `scaledRealBasis` is exactly the corresponding
coordinatewise `1 / sqrt 8` image. -/
theorem scaledRealBasis_apply
    (b : Basis (Fin 24) ℤ numeratorAddSubgroup) (j : Fin 24) :
    scaledRealBasis b j = scaledRealization (b j) := by
  simp [scaledRealBasis, scaledRealBasisMatrix, Basis.coe_mk]
  ext i
  rfl

/-- An integer witness for one scaled pairing, chosen from the proved
pairwise-integrality statement. -/
noncomputable def scaledIntegerPairing
    (u v : numeratorAddSubgroup) : ℤ :=
  Classical.choose
    (InfoGeometry.Combinatorics.LeechEvenIntegral.scaled_innerProduct_is_integer
      u.property v.property)

/-- The chosen integer pairing witnesses recover the real metric entries. -/
theorem scaledIntegerPairing_spec (u v : numeratorAddSubgroup) :
    InfoGeometry.Combinatorics.LeechEvenIntegral.scaledInnerProduct
      (u : IntegerWord24) (v : IntegerWord24) =
      (scaledIntegerPairing u v : ℝ) :=
  Classical.choose_spec
    (InfoGeometry.Combinatorics.LeechEvenIntegral.scaled_innerProduct_is_integer
      u.property v.property)

/-- The integer Gram matrix obtained from the pairwise integrality theorem. -/
noncomputable def scaledGramInteger
    (b : Basis (Fin 24) ℤ numeratorAddSubgroup) :
    Matrix (Fin 24) (Fin 24) ℤ :=
  Matrix.of fun i j => scaledIntegerPairing (b i) (b j)

/-- Casting the integer Gram matrix to the reals gives the actual scaled
Euclidean Gram matrix. -/
theorem scaledGramInteger_cast
    (b : Basis (Fin 24) ℤ numeratorAddSubgroup) :
    (Int.castRingHom ℝ).mapMatrix (scaledGramInteger b) =
      Matrix.of fun i j =>
        InfoGeometry.Combinatorics.LeechEvenIntegral.scaledInnerProduct
          (b i) (b j) := by
  ext i j
  exact (scaledIntegerPairing_spec (b i) (b j)).symm

/-- The integer Gram matrix has determinant one, so its adjugate is an
integer inverse. -/
theorem det_scaledGramInteger
    (b : Basis (Fin 24) ℤ numeratorAddSubgroup) :
    (scaledGramInteger b).det = 1 := by
  have hdet := RingHom.map_det (Int.castRingHom ℝ) (scaledGramInteger b)
  change ((scaledGramInteger b).det : ℝ) =
    ((Int.castRingHom ℝ).mapMatrix (scaledGramInteger b)).det at hdet
  rw [scaledGramInteger_cast, det_gram_scaled_realization] at hdet
  exact_mod_cast hdet

/-- Coordinatewise `1 / sqrt 8` scaling as a linear map from the integral
coordinate module to the real ambient space. -/
noncomputable def scaledRealizationLinear :
    (Fin 24 → ℤ) →ₗ[ℤ] (Fin 24 → ℝ) where
  toFun := scaledRealization
  map_add' := by
    intro a b
    ext i
    simp [scaledRealization, add_div]
  map_smul' := by
    intro n a
    ext i
    simp [scaledRealization, Int.cast_smul_eq_zsmul]
    ring

/-- Every integer combination of the scaled numerator basis vectors lies
in the concrete Construction-B carrier. -/
theorem intLinearCombination_scaledBasis_mem
    (b : Basis (Fin 24) ℤ numeratorAddSubgroup) (c : Fin 24 → ℤ) :
    (∑ i, c i • scaledRealization (b i)) ∈ constructionBLeechLattice := by
  rw [← scaled_numerator_eq_constructionBLeechLattice]
  refine ⟨∑ i, c i • (b i : IntegerWord24), ?_, ?_⟩
  · exact numeratorAddSubgroup.sum_mem fun i _ =>
      numeratorAddSubgroup.zsmul_mem (b i).property (c i)
  · change scaledRealization (∑ i, c i • (b i : IntegerWord24)) = _
    calc
      scaledRealization (∑ i, c i • (b i : IntegerWord24)) =
          scaledRealizationLinear (∑ i, c i • (b i : IntegerWord24)) := rfl
      _ = ∑ i, scaledRealizationLinear (c i • (b i : IntegerWord24)) :=
        map_sum scaledRealizationLinear _ _
      _ = ∑ i, c i • scaledRealization (b i) := by
        apply Finset.sum_congr rfl
        intro i hi
        change scaledRealization (c i • (b i : IntegerWord24)) = _
        ext j
        simp [scaledRealization, Int.cast_smul_eq_zsmul]
        ring

/-- A real solution of an integer linear system with determinant-one
coefficient matrix has integer coordinates. The adjugate gives the integral
solution explicitly. -/
theorem integer_coordinates_of_det_one
    (G : Matrix (Fin 24) (Fin 24) ℤ) (hdet : G.det = 1)
    (α : Fin 24 → ℝ) (p : Fin 24 → ℤ)
    (h : ∀ j, (∑ i, (G i j : ℝ) * α i) = (p j : ℝ)) :
    ∀ i, α i = (((G.transpose).adjugate.mulVec p) i : ℝ) := by
  have hsys : ((Int.castRingHom ℝ).mapMatrix G.transpose).mulVec α =
      fun j => (p j : ℝ) := by
    ext j
    simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply,
      RingHom.mapMatrix_apply, Int.cast_sum, Int.cast_mul]
    exact h j
  have hmul := congrArg (fun v =>
    ((Int.castRingHom ℝ).mapMatrix (G.transpose).adjugate).mulVec v) hsys
  have hcastDet : ((G.transpose).det : ℝ) = 1 := by
    rw [Matrix.det_transpose, hdet]
    norm_num
  have hleft : ((Int.castRingHom ℝ).mapMatrix (G.transpose).adjugate).mulVec
      (((Int.castRingHom ℝ).mapMatrix G.transpose).mulVec α) = α := by
    calc
      _ = (((Int.castRingHom ℝ).mapMatrix (G.transpose).adjugate) *
          ((Int.castRingHom ℝ).mapMatrix G.transpose)).mulVec α := by
            rw [← Matrix.mulVec_mulVec]
      _ = ((Int.castRingHom ℝ).mapMatrix
          ((G.transpose).adjugate * G.transpose)).mulVec α := by
            congr 1
            ext i j
            simp [Matrix.mul_apply, RingHom.mapMatrix_apply, map_sum]
      _ = α := by
            rw [Matrix.adjugate_mul]
            rw [Matrix.det_transpose, hdet]
            simp
  rw [hleft] at hmul
  intro i
  have hmap : (((Int.castRingHom ℝ).mapMatrix (G.transpose).adjugate).mulVec
      (fun j => (p j : ℝ))) i =
      (((G.transpose).adjugate.mulVec p) i : ℝ) := by
    simp [Matrix.mulVec, dotProduct, Int.cast_sum, Int.cast_mul]
  exact (congrFun hmul i).trans hmap

/-- Evenness, integrality, and unit Gram determinant for the actual scaled
Construction-B carrier. The first two conjuncts reuse the coordinate-level
metric lemmas; the final conjunct is the newly established index-to-Gram
determinant bridge. -/
theorem constructionB_scaled_unimodular :
    (∀ u : numeratorAddSubgroup, ∃ k : ℤ,
      (∑ i, scaledRealization (u : IntegerWord24) i *
        scaledRealization (u : IntegerWord24) i) = (2 * k : ℝ)) ∧
    (∀ u v : numeratorAddSubgroup, ∃ k : ℤ,
      InfoGeometry.Combinatorics.LeechEvenIntegral.scaledInnerProduct
        (u : IntegerWord24) (v : IntegerWord24) = (k : ℝ)) ∧
    ∃ b : Basis (Fin 24) ℤ numeratorAddSubgroup,
      (Matrix.of fun i j =>
        InfoGeometry.Combinatorics.LeechEvenIntegral.scaledInnerProduct
          (b i) (b j)).det = 1 := by
  refine ⟨?_, ?_, ?_⟩
  · intro u
    exact InfoGeometry.Combinatorics.LeechEvenIntegral.scaled_normSq_is_even_integer
      u.property
  · intro u v
    exact InfoGeometry.Combinatorics.LeechEvenIntegral.scaled_innerProduct_is_integer
      u.property v.property
  · obtain ⟨b⟩ := nonempty_basis_numerator
    exact ⟨b, det_gram_scaled_realization b⟩

/-- Euclidean dual of the explicitly scaled Construction-B carrier, defined
by integral pairings in the actual real coordinates. -/
def constructionBEuclideanDual : Set (Fin 24 → ℝ) :=
  {x | ∀ y ∈ constructionBLeechLattice, ∃ n : ℤ,
    (∑ i, x i * y i) = (n : ℝ)}

/-- Every vector in the scaled Construction-B carrier pairs integrally with
every other carrier vector. This is the forward inclusion into the Euclidean
dual; the reverse inclusion requires the real-basis/integral-inverse bridge. -/
theorem constructionB_subset_euclideanDual :
    constructionBLeechLattice ⊆ constructionBEuclideanDual := by
  intro x hx y hy
  rw [← scaled_numerator_eq_constructionBLeechLattice] at hx hy
  rcases hx with ⟨a, ha, rfl⟩
  rcases hy with ⟨b, hb, rfl⟩
  simpa [constructionBEuclideanDual,
    InfoGeometry.Combinatorics.LeechEvenIntegral.scaledInnerProduct] using
    InfoGeometry.Combinatorics.LeechEvenIntegral.scaled_innerProduct_is_integer
      ha hb

/- The pairing with every scaled basis vector gives a system whose right-hand
side is integral. Kept separate from reconstruction to keep elaboration and
the kernel proof focused. -/
theorem dual_has_integral_gram_system
    (x : Fin 24 → ℝ) (hx : x ∈ constructionBEuclideanDual)
    (b : Basis (Fin 24) ℤ numeratorAddSubgroup) :
    ∃ p : Fin 24 → ℤ, ∀ j,
      (∑ i, ((scaledGramInteger b) i j : ℝ) *
        (scaledRealBasis b).repr x i) = (p j : ℝ) := by
  let rb := scaledRealBasis b
  let α : Fin 24 → ℝ := rb.repr x
  let p : Fin 24 → ℤ := fun j => Classical.choose (hx
    (scaledRealization (b j)) (by
      rw [← scaled_numerator_eq_constructionBLeechLattice]
      exact ⟨b j, (b j).property, rfl⟩))
  refine ⟨p, ?_⟩
  intro j
  have hpair := Classical.choose_spec (hx
    (scaledRealization (b j)) (by
      rw [← scaled_numerator_eq_constructionBLeechLattice]
      exact ⟨b j, (b j).property, rfl⟩))
  have hrepr : x = ∑ i, α i • rb i := by
    simpa [α] using (rb.sum_repr x)
  have hGentry (i : Fin 24) :
      ((scaledGramInteger b) i j : ℝ) =
        ∑ k, scaledRealization (b i) k * scaledRealization (b j) k := by
    change (scaledIntegerPairing (b i) (b j) : ℝ) = _
    exact (scaledIntegerPairing_spec (b i) (b j)).symm
  have hcoord (k : Fin 24) :
      x k = ∑ i, α i * scaledRealization (b i) k := by
    rw [hrepr]
    simp only [Finset.sum_apply, Pi.smul_apply]
    apply Finset.sum_congr rfl
    intro i hi
    simp only [smul_eq_mul]
    rw [scaledRealBasis_apply]
  have hexp :
      (∑ i, ((scaledGramInteger b) i j : ℝ) * α i) =
        ∑ k, x k * scaledRealization (b j) k := by
    calc
      _ = ∑ i, (∑ k, scaledRealization (b i) k *
            scaledRealization (b j) k) * α i := by
        apply Finset.sum_congr rfl
        intro i hi
        rw [hGentry i]
      _ = ∑ k, (∑ i, α i * scaledRealization (b i) k) *
            scaledRealization (b j) k := by
        calc
          _ = ∑ i, ∑ k, (scaledRealization (b i) k *
              scaledRealization (b j) k) * α i := by
                simp only [Finset.sum_mul]
          _ = ∑ k, ∑ i, (scaledRealization (b i) k *
              scaledRealization (b j) k) * α i := Finset.sum_comm
          _ = _ := by
                apply Finset.sum_congr rfl
                intro k hk
                calc
                  _ = ∑ i, (α i * scaledRealization (b i) k) *
                      scaledRealization (b j) k := by
                        apply Finset.sum_congr rfl
                        intro i hi
                        ring
                  _ = _ := by rw [← Finset.sum_mul]
      _ = ∑ k, x k * scaledRealization (b j) k := by
        apply Finset.sum_congr rfl
        intro k hk
        rw [← hcoord k]
  exact hexp.trans hpair

/-- A vector in the Euclidean dual has integer coordinates in the scaled
Construction-B basis, by applying the integral adjugate of its Gram matrix. -/
theorem dual_vector_integer_coordinates
    (x : Fin 24 → ℝ) (hx : x ∈ constructionBEuclideanDual)
    (b : Basis (Fin 24) ℤ numeratorAddSubgroup) :
    ∃ c : Fin 24 → ℤ,
      x = ∑ i, (c i : ℝ) • scaledRealization (b i) := by
  let rb := scaledRealBasis b
  let α : Fin 24 → ℝ := rb.repr x
  obtain ⟨p, hp⟩ := dual_has_integral_gram_system x hx b
  have hα := integer_coordinates_of_det_one (scaledGramInteger b)
    (det_scaledGramInteger b) α p hp
  let c : Fin 24 → ℤ :=
    ((scaledGramInteger b).transpose).adjugate.mulVec p
  refine ⟨c, ?_⟩
  have hrepr : x = ∑ i, α i • rb i := by
    simpa [α] using (rb.sum_repr x)
  rw [hrepr]
  apply Finset.sum_congr rfl
  intro i hi
  rw [hα i]
  change (↑(c i) : ℝ) • rb i = (↑(c i) : ℝ) • scaledRealization (b i)
  rw [scaledRealBasis_apply]

/-- Every vector in the Euclidean dual belongs to the explicit scaled
Construction-B carrier. -/
theorem constructionB_euclideanDual_subset :
    constructionBEuclideanDual ⊆ constructionBLeechLattice := by
  intro x hx
  obtain ⟨b⟩ := nonempty_basis_numerator
  obtain ⟨c, rfl⟩ := dual_vector_integer_coordinates x hx b
  simpa [Int.cast_smul_eq_zsmul] using
    intLinearCombination_scaledBasis_mem b c

/-- The conventional scaled Construction-B Leech carrier is exactly
self-dual for the Euclidean pairing used in this file. -/
theorem constructionB_euclidean_selfDual :
    constructionBEuclideanDual = constructionBLeechLattice := by
  apply Set.Subset.antisymm
  · exact constructionB_euclideanDual_subset
  · exact constructionB_subset_euclideanDual

end InfoGeometry.Combinatorics.LeechConstructionBIndex
