/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import InfoGeometry.Canonical.GolayLeechStabilizerCode
import InfoGeometry.Combinatorics.GolayPuncture

/-!
# Logical Pauli labels of the punctured Golay code

The extended code on both axes is maximal isotropic. After puncturing,
use the even subcode on each axis for checks. Parity gives one logical
X bit and one logical Z bit, with their binary commutation form.
Weight counts the union of the two supports, so Y occupies one site.
These are Pauli labels modulo phase. No Hilbert space recovery channel
or hardware noise assumption is used here.
-/

namespace InfoGeometry.Quantum.GolayLogical

open InfoGeometry.Combinatorics.ExtendedBinaryGolay
open InfoGeometry.Combinatorics.GolayPuncture
open InfoGeometry.Canonical.GolayLeechStabilizerCode

/-- Read the proved submodule self-duality directly on finite words. -/
theorem extended_dual (x : Word24) :
    (∀ y ∈ codeSubmodule, dot y x = 0) ↔ x ∈ codeSubmodule := by
  conv_rhs => rw [codeSubmodule_selfDual]
  rw [LinearMap.BilinForm.mem_orthogonal_iff]
  simp only [dotBilin_apply]

/-- The two-axis extended stabilizer has no nontrivial logical Pauli label. -/
theorem extended_centralizer (p : BinaryPauli24) :
    (∀ q ∈ golayPauliCode, symplecticInnerProduct q p = 0) ↔ p ∈ golayPauliCode := by
  simp only [golayPauliCode, golayCode, Finset.mem_product, mem_code_iff_mem_codeSubmodule]
  constructor
  · intro h
    have hz := codeSubmodule.zero_mem
    refine ⟨(extended_dual p.1).mp ?_, (extended_dual p.2).mp ?_⟩
    · intro y hy
      simpa [symplecticInnerProduct, dot] using
        h (0, y) ⟨hz, hy⟩
    · intro y hy
      simpa [symplecticInnerProduct, dot] using
        h (y, 0) ⟨hy, hz⟩
  · intro hp q hq
    rw [symplecticInnerProduct, (extended_dual _).mpr hp.2 _ hq.1,
      (extended_dual _).mpr hp.1 _ hq.2,
      add_zero]

/-- The native submodule obtained by deleting the last coordinate. -/
def punctured : Submodule F₂ Word23 where
  carrier := {x | ∃ m, cyclicGolayWord m = x}
  zero_mem' := ⟨0, cyclicGolayWord_zero⟩
  add_mem' := by
    rintro _ _ ⟨m, rfl⟩ ⟨n, rfl⟩
    exact ⟨m + n, cyclicGolayWord_add m n⟩
  smul_mem' := by
    rintro a _ ⟨m, rfl⟩
    exact ⟨a • m, cyclicGolayWord_smul a m⟩

/-- The even punctured words come from shortening at the parity coordinate. -/
def Check (x : Word23) : Prop := x ∈ punctured ∧ parityBit x = 0

/-- Retain the contribution of the parity coordinate in the bilinear form. -/
theorem dot_split (x y : Word24) :
    dot x y = dot (puncture x) (puncture y) + x (Fin.last 23) * y (Fin.last 23) := by
  unfold dot
  rw [Fin.sum_univ_castSucc]
  rfl

/-- On punctured codewords the dot product factors through one parity bit. -/
theorem dot_punctured {x y : Word23} (hx : x ∈ punctured) (hy : y ∈ punctured) :
    dot x y = parityBit x * parityBit y := by
  obtain ⟨m, rfl⟩ := hx
  obtain ⟨n, rfl⟩ := hy
  have h := self_orthogonal (encode m) (Finset.mem_image.mpr ⟨m, Finset.mem_univ _, rfl⟩)
    (encode n) (Finset.mem_image.mpr ⟨n, Finset.mem_univ _, rfl⟩)
  rw [dot_split, puncture_encode, puncture_encode] at h
  have binary : ∀ a b : F₂, a + b = 0 → a = b := by decide
  apply binary
  simpa only [show ∀ k, encode k (Fin.last 23) = parityBit (cyclicGolayWord k) from
    fun k => by simp [encode]] using h

/-- A concrete odd row with the minimum support. -/
def row : Word23 := cyclicGolayWord (basisMessage 0)

/-- The generator row witnesses the nonzero parity class. -/
theorem row_spec : row ∈ punctured ∧ parityBit row = 1 ∧ hammingWeight row = 7 := by
  have hw := distance_attained
  rw [cyclicGolayWord_zero, hammingDist_zero_left] at hw
  exact ⟨⟨basisMessage 0, rfl⟩, by decide, hw⟩

/-- Annihilating the shortened code is sufficient for membership in the
punctured code. The missing parity coordinate is recovered by testing the row. -/
theorem check_dual (x : Word23) :
    (∀ y, Check y → dot y x = 0) ↔ x ∈ punctured := by
  constructor
  · intro h
    let v : Word24 := Fin.snoc x (dot row x)
    have hv : puncture v = x := by
      funext i
      simp [puncture, v]
    have hlast : v (Fin.last 23) = dot row x := by simp only [v, Fin.snoc_last]
    have mem : v ∈ code := by
      rw [mem_code_iff_mem_codeSubmodule, ← extended_dual]
      intro y hy
      rw [← mem_code_iff_mem_codeSubmodule] at hy
      obtain ⟨m, _, rfl⟩ := Finset.mem_image.mp hy
      rw [dot_split, puncture_encode, hv, hlast,
        show encode m (Fin.last 23) = parityBit (cyclicGolayWord m) by simp [encode]]
      have hm : cyclicGolayWord m ∈ punctured := ⟨m, rfl⟩
      have binary : ∀ b : F₂, b = 0 ∨ b = 1 := by decide
      rcases binary (parityBit (cyclicGolayWord m)) with he | he
      · rw [he, zero_mul, add_zero]
        exact h _ ⟨hm, he⟩
      · have hc : Check (cyclicGolayWord m + row) :=
          ⟨punctured.add_mem hm row_spec.1,
            by rw [parityBit_add, he, row_spec.2.1, CharTwo.add_self_eq_zero]⟩
        rw [he, one_mul, ← dot_add_left]
        exact h _ hc
    obtain ⟨m, _, hm⟩ := Finset.mem_image.mp mem
    exact ⟨m, (puncture_encode m).symm.trans ((congrArg puncture hm).trans hv)⟩
  · intro hx y hy
    rw [dot_punctured hy.1 hx, hy.2, zero_mul]

/-- Both X and Z checks use the same shortened code. -/
def Stabilizer (p : Word23 × Word23) : Prop := Check p.1 ∧ Check p.2

/-- Exponent of the sign acquired by interchanging the two Pauli strings. -/
def commutation (q p : Word23 × Word23) : F₂ := dot q.1 p.2 + dot q.2 p.1

/-- A label commutes with all checks exactly when both axes are codewords. -/
theorem centralizer (p : Word23 × Word23) :
    (∀ q, Stabilizer q → commutation q p = 0) ↔ p.1 ∈ punctured ∧ p.2 ∈ punctured := by
  constructor
  · intro h
    have hz : Check 0 := ⟨punctured.zero_mem, by simp [parityBit]⟩
    refine ⟨(check_dual _).mp ?_, (check_dual _).mp ?_⟩
    · intro y hy
      simpa [commutation, dot] using h (0, y) ⟨hz, hy⟩
    · intro y hy
      simpa [commutation, dot] using h (y, 0) ⟨hy, hz⟩
  · intro hp q hq
    rw [commutation, (check_dual _).mpr hp.2 _ hq.1, (check_dual _).mpr hp.1 _ hq.2,
      add_zero]

/-- The logical X and Z coordinates. -/
def logical (p : Word23 × Word23) : F₂ × F₂ := (parityBit p.1, parityBit p.2)

/-- Every logical label lifts to a physical label commuting with all checks. -/
theorem logical_surjective (a : F₂ × F₂) :
    ∃ p, (∀ q, Stabilizer q → commutation q p = 0) ∧ logical p = a := by
  refine ⟨(a.1 • row, a.2 • row), (centralizer _).mpr
    ⟨punctured.smul_mem _ row_spec.1, punctured.smul_mem _ row_spec.1⟩, ?_⟩
  simp [logical, parityBit_smul, row_spec.2.1]

/-- The logical coordinates separate exactly the stabilizer cosets. -/
theorem logical_eq_iff {p r : Word23 × Word23}
    (hp : ∀ q, Stabilizer q → commutation q p = 0)
    (hr : ∀ q, Stabilizer q → commutation q r = 0) :
    logical p = logical r ↔ Stabilizer (p - r) := by
  obtain ⟨hx, hz⟩ := (centralizer p).mp hp
  obtain ⟨hy, hw⟩ := (centralizer r).mp hr
  simp [logical, Stabilizer, Check, punctured.sub_mem hx hy, punctured.sub_mem hz hw,
    parityBit, Finset.sum_sub_distrib, sub_eq_zero]

/-- The induced sign is the canonical binary symplectic form on one pair. -/
theorem logical_commutation {p r : Word23 × Word23}
    (hp : ∀ q, Stabilizer q → commutation q p = 0)
    (hr : ∀ q, Stabilizer q → commutation q r = 0) :
    commutation p r = (logical p).1 * (logical r).2 + (logical p).2 * (logical r).1 := by
  obtain ⟨hx, hz⟩ := (centralizer p).mp hp
  obtain ⟨hy, hw⟩ := (centralizer r).mp hr
  rw [commutation, dot_punctured hx hw, dot_punctured hz hy]
  rfl

/-- Count each affected site once, including joint bit and phase errors. -/
def sites (p : Word23 × Word23) : ℕ :=
  (Finset.univ.filter fun i => p.1 i ≠ 0 ∨ p.2 i ≠ 0).card

/-- Each separate support lies inside the Pauli support. -/
theorem axes_le_sites (p : Word23 × Word23) :
    hammingWeight p.1 ≤ sites p ∧ hammingWeight p.2 ≤ sites p := by
  constructor
  · apply Finset.card_le_card
    intro i hi
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inl (Finset.mem_filter.mp hi).2⟩
  · apply Finset.card_le_card
    intro i hi
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inr (Finset.mem_filter.mp hi).2⟩

/-- Every nonzero axis of a centralizer label has weight at least seven. -/
theorem axis_bound {x : Word23} (hx : x ∈ punctured) (hne : x ≠ 0) :
    7 ≤ hammingWeight x := by
  obtain ⟨m, rfl⟩ := hx
  have hm : m ≠ 0 := fun h => hne ((congrArg cyclicGolayWord h).trans cyclicGolayWord_zero)
  have hd := distance_seven hm
  rw [cyclicGolayWord_zero, hammingDist_zero_right] at hd
  exact hd

/-- The minimum weight of a non-stabilizer logical Pauli is exactly seven. -/
theorem logical_distance :
    (∀ p, (∀ q, Stabilizer q → commutation q p = 0) → ¬ Stabilizer p → 7 ≤ sites p) ∧
    (∃ p, (∀ q, Stabilizer q → commutation q p = 0) ∧ ¬ Stabilizer p ∧ sites p = 7) := by
  constructor
  · intro p hp hs
    obtain ⟨hx, hz⟩ := (centralizer p).mp hp
    by_cases h : p.1 = 0
    · have hn : p.2 ≠ 0 := by
        intro he
        exact hs ⟨⟨hx, by simp [h, parityBit]⟩, ⟨hz, by simp [he, parityBit]⟩⟩
      exact (axis_bound hz hn).trans (axes_le_sites p).2
    · exact (axis_bound hx h).trans (axes_le_sites p).1
  · refine ⟨(row, 0), (centralizer _).mpr ⟨row_spec.1, punctured.zero_mem⟩, ?_, ?_⟩
    · intro hs
      exact one_ne_zero (row_spec.2.1.symm.trans hs.1.2)
    · simpa [sites, hammingWeight] using row_spec.2.2

/-- Two errors on at most three sites with the same check signs coincide.
The signs are compared jointly, so correlated X and Z errors are included. -/
theorem syndrome_injective {p r : Word23 × Word23} (hp : sites p ≤ 3) (hr : sites r ≤ 3)
    (hs : ∀ q, Stabilizer q → commutation q p = commutation q r) : p = r := by
  have h : ∀ q, Stabilizer q → commutation q (p - r) = 0 := by
    intro q hq
    have he := sub_eq_zero.mpr (hs q hq)
    simp only [commutation, dot, Prod.fst_sub, Prod.snd_sub, Pi.sub_apply, mul_sub,
      Finset.sum_sub_distrib]
    rw [sub_add_sub_comm]
    exact he
  have axis : ∀ x y : Word23, x - y ∈ punctured → hammingWeight x ≤ 3 →
      hammingWeight y ≤ 3 → x = y := by
    intro x y hc hx hy
    by_contra hne
    have hi := hammingDist_triangle y 0 x
    rw [hammingDist_zero_right, hammingDist_zero_left, hammingDist_eq_hammingNorm,
      add_comm (-y), ← sub_eq_add_neg] at hi
    exact (Nat.not_le_of_lt (by decide : 6 < 7))
      ((axis_bound hc (sub_ne_zero.mpr hne)).trans (hi.trans (Nat.add_le_add hy hx)))
  obtain ⟨hx, hz⟩ := (centralizer _).mp h
  exact Prod.ext (axis _ _ hx ((axes_le_sites p).1.trans hp) ((axes_le_sites r).1.trans hr))
    (axis _ _ hz ((axes_le_sites p).2.trans hp) ((axes_le_sites r).2.trans hr))

end InfoGeometry.Quantum.GolayLogical
