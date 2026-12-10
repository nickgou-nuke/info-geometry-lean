/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/

import Mathlib.LinearAlgebra.ExteriorPower.Basis
import Mathlib.LinearAlgebra.ExteriorAlgebra.Basis
import Mathlib.Basic.Real.Basic
import Mathlib.Combinatorics.Colex
import Mathlib.Data.Nat.Bitwise
import InfoGeometry.Physics.NuclearQuasiparticleCARBridge
import InfoGeometry.Clifford.FockSpaceCAR
set_option autoImplicit false

/-!
# Fixed-particle Slater sectors

The exact finite configuration-interaction carrier with `A` particles in `n`
single-particle modes is the `A`th exterior power of the mode space. Its
dimension is `choose n A`, so this representation retains the antisymmetric
many-body state space without constructing a full Clifford multivector.
This module makes no claim about a machine-word encoding or solver interface.
-/

namespace InfoGeometry.Physics.NuclearSlaterSector

open InfoGeometry.Clifford.FockSpaceCAR
open ExteriorAlgebra

/-- Canonical Slater basis indexed by `A`-element subsets of the mode labels
for the `A`-particle antisymmetric sector `⋀[ℝ]^A (Fin n → ℝ)`. -/
noncomputable def slaterBasis (n A : ℕ) :
    Module.Basis (Set.powersetCard (Fin n) A) ℝ (⋀[ℝ]^A (Fin n → ℝ)) :=
  (Pi.basisFun ℝ (Fin n)).exteriorPower A

/-- The fixed-particle Slater sector has exactly `choose n A` independent
configurations, including the zero sector when `A > n`. -/
theorem fixedParticleSector_finrank (n A : ℕ) :
    Module.finrank ℝ (⋀[ℝ]^A (Fin n → ℝ)) = Nat.choose n A := by
  rw [exteriorPower.finrank_eq, Module.finrank_pi_fintype]
  simp

/-- Each basis vector is the exterior product of the selected one-particle
mode vectors, in the canonical increasing order supplied by `Fin n`. -/
theorem slaterBasis_apply (n A : ℕ)
    (s : Set.powersetCard (Fin n) A) :
    slaterBasis n A s =
      exteriorPower.ιMulti_family ℝ A (Pi.basisFun ℝ (Fin n))
        s := by
  exact exteriorPower.basis_apply (R := ℝ) (n := A)
    (Pi.basisFun ℝ (Fin n)) s

/-- Full exterior-Fock basis indexed by occupied mode subsets. -/
noncomputable def fockSlaterBasis (n : ℕ) :
    Module.Basis (Finset (Fin n)) ℝ
      (FockSpace (Fin n → ℝ)) :=
  (Pi.basisFun ℝ (Fin n)).ExteriorAlgebra

/-- The one-particle Slater basis vector is the corresponding exterior
generator in the full Fock algebra. -/
theorem fockSlaterBasis_singleton (n : ℕ) (i : Fin n) :
    fockSlaterBasis n ({i} : Finset (Fin n)) =
      ι ℝ (Pi.single i (1 : ℝ)) := by
  let b := Pi.basisFun ℝ (Fin n)
  let s : Finset (Fin n) := {i}
  have hcard : s.card = 1 := Finset.card_singleton i
  let g := Set.powersetCard.ofFinEmbEquiv.symm
    (Set.powersetCard.ofCard (s := s) hcard)
  have hg_mem : ∀ k : Fin 1, g k ∈ s := fun k =>
    (Set.powersetCard.mem_range_ofFinEmbEquiv_symm_iff_mem _ (g k)).1
      ⟨k, rfl⟩
  have hg0 : g 0 = i := by
    have hmem := hg_mem 0
    simpa [s] using hmem
  change b.ExteriorAlgebra s = _
  rw [ExteriorAlgebra.basis_apply_ofCard b hcard,
    ExteriorAlgebra.ιMulti_family,
    ExteriorAlgebra.ιMulti_succ_apply,
    ExteriorAlgebra.ιMulti_zero_apply, mul_one]
  change ι ℝ (b (g 0)) = ι ℝ (Pi.single i (1 : ℝ))
  rw [hg0]
  simp [b, Pi.basisFun_apply]

/-- Creation by a mode acts on a Slater state by exterior multiplication with
that mode's one-particle basis vector. Mathlib's exterior-basis multiplication
law supplies the corresponding Koszul sign whenever the mode is unoccupied. -/
theorem create_slater_state_eq_wedge (n : ℕ) (i : Fin n)
    (s : Finset (Fin n)) :
    creation (Pi.single i (1 : ℝ)) (fockSlaterBasis n s) =
      fockSlaterBasis n ({i} : Finset (Fin n)) * fockSlaterBasis n s := by
  change creation (Pi.single i (1 : ℝ)) (fockSlaterBasis n s) = _
  rw [creation_apply_ι_mul, fockSlaterBasis_singleton]

/-- Multiplication of two disjoint Slater basis states carries the exact
permutation sign of sorting their concatenated occupied-mode lists. This is
the exterior-algebra Koszul sign used by fermionic bitmask hopping. -/
theorem fockSlaterBasis_mul_of_disjoint (n m k : ℕ)
    (s t : Finset (Fin n)) (hs : s.card = m) (ht : t.card = k)
    (h : Disjoint s t) :
    fockSlaterBasis n s * fockSlaterBasis n t =
      (Set.powersetCard.permOfDisjoint
        (s := Set.powersetCard.ofCard (s := s) hs)
        (t := Set.powersetCard.ofCard (s := t) ht)
        (by simpa using h)).sign •
        fockSlaterBasis n (Finset.disjUnion s t h) := by
  let b := Pi.basisFun ℝ (Fin n)
  change b.ExteriorAlgebra s * b.ExteriorAlgebra t = _
  exact ExteriorAlgebra.basis_mul_of_disjoint b
    (Set.powersetCard.ofCard (s := s) hs)
    (Set.powersetCard.ofCard (s := t) ht) (by simpa using h)

/-- Creation by an unoccupied mode inserts that mode into the occupied set,
with precisely the permutation sign that sorts the new Slater determinant.
This is the finite exterior-Fock action law underlying the usual fermionic
insertion sign; the result remains in the same full Fock algebra carrier. -/
theorem create_slater_state_insert (n : ℕ) (i : Fin n)
    (s : Finset (Fin n)) (hi : i ∉ s) :
    creation (Pi.single i (1 : ℝ)) (fockSlaterBasis n s) =
      (Set.powersetCard.permOfDisjoint
        (s := Set.powersetCard.ofCard (s := ({i} : Finset (Fin n)))
          (Finset.card_singleton i))
        (t := Set.powersetCard.ofCard (s := s) rfl)
        (by simpa using Finset.disjoint_singleton_left.mpr hi)).sign •
        fockSlaterBasis n (Finset.disjUnion {i} s
          (Finset.disjoint_singleton_left.mpr hi)) := by
  rw [create_slater_state_eq_wedge]
  exact fockSlaterBasis_mul_of_disjoint n 1 s.card {i} s
    (Finset.card_singleton i) rfl (Finset.disjoint_singleton_left.mpr hi)

/-- Finite occupancy-vector encoding of a Slater determinant. Each orbital
has exactly one Boolean occupancy bit; unlike a machine-word encoding, this
definition has no orbital-count or shift-width restriction. -/
def occupancyMask (n : ℕ) (s : Finset (Fin n)) : Fin n → Bool :=
  fun i => decide (i ∈ s)

/-- The occupied orbitals represented by a Boolean occupancy vector. -/
def maskSupport {n : ℕ} (mask : Fin n → Bool) : Finset (Fin n) :=
  Finset.univ.filter (fun i => mask i)

/-- Population count of the finite Boolean occupancy vector. -/
def maskPopcount {n : ℕ} (mask : Fin n → Bool) : ℕ :=
  (maskSupport mask).card

/-- Population count of occupied orbitals below a selected mode. This is the
finite-set counterpart of `count_ones(mask & ((1 << i) - 1))`. -/
def maskPopcountBelow {n : ℕ} (mask : Fin n → Bool) (i : Fin n) : ℕ :=
  ((maskSupport mask).filter (fun j => j.val < i.val)).card

/-- The occupancy mask preserves the Slater determinant's occupied set. -/
theorem occupancyMask_support (n : ℕ) (s : Finset (Fin n)) :
    maskSupport (occupancyMask n s) = s := by
  ext i
  simp [maskSupport, occupancyMask]

/-- The Boolean-mask population count is exactly the particle number. -/
theorem occupancyMask_popcount (n : ℕ) (s : Finset (Fin n)) :
    maskPopcount (occupancyMask n s) = s.card := by
  rw [maskPopcount, occupancyMask_support]

/-- The mask's lower-orbital count agrees exactly with the number of occupied
Slater modes preceding the inserted mode. -/
theorem occupancyMask_popcountBelow (n : ℕ) (s : Finset (Fin n))
    (i : Fin n) :
    maskPopcountBelow (occupancyMask n s) i =
      (s.filter (fun j => j.val < i.val)).card := by
  rw [maskPopcountBelow, occupancyMask_support]

/-- Exact unbounded-integer bit encoding of occupied orbital indices. The
encoding uses one binary place `2^i` for orbital `i`; the `Fin n` bound is
carried by the source set, so no machine-word truncation occurs here. -/
def slaterNatMask {n : ℕ} (s : Finset (Fin n)) : ℕ :=
  ∑ i ∈ s.image Fin.val, 2 ^ i

/-- Mathlib's canonical binary expansion recovers exactly the occupied index
set from the natural-number Slater mask. -/
theorem slaterNatMask_support {n : ℕ} (s : Finset (Fin n)) :
    (slaterNatMask s).bitIndices.toFinset = s.image Fin.val := by
  exact Finset.toFinset_bitIndices_sum_two_pow (s.image Fin.val)

/-- Inserting an unoccupied orbital adds exactly its binary place to the
natural-number Slater mask. -/
theorem slaterNatMask_insert {n : ℕ} (s : Finset (Fin n)) (i : Fin n)
    (hi : i ∉ s) :
    slaterNatMask (insert i s) = 2 ^ i.val + slaterNatMask s := by
  unfold slaterNatMask
  rw [Finset.image_insert]
  have hval : i.val ∉ s.image Fin.val := by
    intro h
    obtain ⟨j, hj, hji⟩ := Finset.mem_image.mp h
    exact hi (Fin.ext hji.symm ▸ hj)
  rw [Finset.sum_insert hval]

/-- Removing an occupied orbital removes exactly its binary place from the
natural-number Slater mask. -/
theorem slaterNatMask_erase {n : ℕ} (s : Finset (Fin n)) (i : Fin n)
    (hi : i ∈ s) :
    slaterNatMask s = 2 ^ i.val + slaterNatMask (s.erase i) := by
  calc
    slaterNatMask s = slaterNatMask (insert i (s.erase i)) := by
      rw [Finset.insert_erase hi]
    _ = 2 ^ i.val + slaterNatMask (s.erase i) :=
      slaterNatMask_insert (s.erase i) i (Finset.notMem_erase i s)

/-- The population count of the natural-number mask equals the particle
number. This is the `count_ones` law at the finite-set level. -/
theorem slaterNatMask_popcount {n : ℕ} (s : Finset (Fin n)) :
    (slaterNatMask s).bitIndices.length = s.card := by
  rw [← List.toFinset_card_of_nodup Nat.bitIndices_nodup,
    slaterNatMask_support]
  apply Finset.card_image_iff.mpr
  intro a ha b hb hab
  exact Fin.ext hab

/-- A set bit in the natural-number encoding is exactly a selected orbital. -/
theorem slaterNatMask_testBit {n : ℕ} (s : Finset (Fin n)) (j : ℕ) :
    (slaterNatMask s).testBit j = decide (j ∈ s.image Fin.val) := by
  have h := congrArg (fun t : Finset ℕ => decide (j ∈ t))
    (slaterNatMask_support s)
  simpa [Nat.mem_bitIndices] using h

/-- Fixed-width 64-bit representation of the unbounded natural Slater mask.
`BitVec.ofNat` makes truncation explicit rather than hiding machine overflow. -/
def slaterWordMask {n : ℕ} (s : Finset (Fin n)) : BitVec 64 :=
  BitVec.ofNat 64 (slaterNatMask s)

/-- A word bit below the machine width agrees with membership in the natural
mask's occupied-index set, even when the source orbital universe is larger. -/
theorem slaterWordMask_getLsbD_index {n : ℕ} (s : Finset (Fin n))
    (j : ℕ) (hj : j < 64) :
    (slaterWordMask s).getLsbD j = decide (j ∈ s.image Fin.val) := by
  simp only [slaterWordMask, BitVec.getLsbD, BitVec.toNat_ofNat]
  rw [Nat.testBit_mod_two_pow, slaterNatMask_testBit]
  simp [hj]

/-- Below the word width, the fixed-width mask has exactly the same occupancy
bits as the natural-number encoding. In particular, when the orbital count is
at most 64, this identifies every orbital bit without truncation. -/
theorem slaterWordMask_getLsbD {n : ℕ} (s : Finset (Fin n))
    (hn : n ≤ 64) (i : Fin n) :
    (slaterWordMask s).getLsbD i.val = decide (i ∈ s) := by
  have hi : i.val < 64 := lt_of_lt_of_le i.isLt hn
  rw [slaterWordMask_getLsbD_index s i.val hi]
  apply decide_eq_decide.mpr
  constructor
  · intro h
    obtain ⟨a, ha, haval⟩ := Finset.mem_image.mp h
    have : a = i := Fin.ext haval
    simpa [this] using ha
  · intro h
    exact Finset.mem_image.mpr ⟨i, h, rfl⟩

/-- The recursive hardware population count is the cardinality of the set of
one-bits inspected so far. This is the finite-width counterpart of counting
the list `Nat.bitIndices`. -/
theorem bitVec_cpopNatRec_eq_filter_card {w : ℕ} (x : BitVec w) (k : ℕ) :
    x.cpopNatRec k 0 =
      ((Finset.range k).filter (fun j => x.getLsbD j)).card := by
  induction k with
  | zero => simp
  | succ k ih =>
      rw [BitVec.cpopNatRec_succ, BitVec.cpopNatRec_eq, ih]
      rw [Finset.range_add_one]
      by_cases hb : x.getLsbD k <;> simp [Finset.filter_insert, hb]

/-- For a model space of at most 64 orbitals, the machine-word population
count is exactly the particle number. -/
theorem slaterWordMask_popcount {n : ℕ} (s : Finset (Fin n))
    (hn : n ≤ 64) :
    (slaterWordMask s).cpop.toNat = s.card := by
  rw [BitVec.toNat_cpop, bitVec_cpopNatRec_eq_filter_card]
  have hbits :
      (Finset.range 64).filter (fun j => (slaterWordMask s).getLsbD j) =
        s.image Fin.val := by
    ext j
    constructor
    · intro hword
      rcases Finset.mem_filter.mp hword with ⟨hj64, hbit⟩
      rw [slaterWordMask_getLsbD_index s j (Finset.mem_range.mp hj64)] at hbit
      exact (decide_eq_true_eq.mp hbit)
    · intro himage
      obtain ⟨a, ha, haj⟩ := Finset.mem_image.mp himage
      have hj64 : j < 64 := by
        rw [← haj]
        exact Nat.lt_of_lt_of_le a.isLt hn
      apply Finset.mem_filter.mpr
      refine ⟨Finset.mem_range.mpr hj64, ?_⟩
      rw [slaterWordMask_getLsbD_index s j hj64]
      exact (decide_eq_true_eq.mpr himage)
  rw [hbits]
  apply Finset.card_image_iff.mpr
  intro a ha b hb hab
  exact Fin.ext hab

/-- Setting an unoccupied orbital in a model space of at most 64 orbitals
increments the hardware-word population count by exactly one. This is the
counting part of the finite-width fermion-creation operation; its sign is
handled separately by `slaterInsertionSign`. -/
theorem slaterWordMask_popcount_insert {n : ℕ} (s : Finset (Fin n))
    (hn : n ≤ 64) (i : Fin n) (hi : i ∉ s) :
    (slaterWordMask (insert i s)).cpop.toNat =
      (slaterWordMask s).cpop.toNat + 1 := by
  rw [slaterWordMask_popcount _ hn, slaterWordMask_popcount _ hn,
    Finset.card_insert_of_notMem hi]

/-- The occupied-set result of a one-body hop `c†_p c_q`. A transition is
present exactly when `q` is occupied and `p` is vacant after removing `q`;
the sequential definition also handles the diagonal case `p = q`. -/
def slaterHopResult {n : ℕ} (s : Finset (Fin n)) (p q : Fin n) :
    Option (Finset (Fin n)) :=
  if q ∈ s then
    let remaining := s.erase q
    if p ∉ remaining then some (insert p remaining) else none
  else none

/-- Every allowed one-body hop preserves particle number. This gives the
finite-set conservation law needed before projecting a generator into a
fixed-particle shell-model sector. -/
theorem slaterHopResult_card {n : ℕ} (s t : Finset (Fin n)) (p q : Fin n)
    (h : slaterHopResult s p q = some t) : t.card = s.card := by
  simp only [slaterHopResult] at h
  split_ifs at h with hq hp
  · injection h with ht
    subst t
    rw [Finset.card_insert_of_notMem hp, Finset.card_erase_of_mem hq]
    have hcard : 0 < s.card := Finset.card_pos.mpr ⟨q, hq⟩
    omega

/-- Exact natural-mask update law for every allowed one-body hop. The
identity records the erased orbital `q` and added orbital `p`, including
the diagonal transition where the mask is unchanged. -/
theorem slaterNatMask_hop {n : ℕ} (s t : Finset (Fin n)) (p q : Fin n)
    (h : slaterHopResult s p q = some t) :
    slaterNatMask t + 2 ^ q.val = slaterNatMask s + 2 ^ p.val := by
  simp only [slaterHopResult] at h
  split_ifs at h with hq hp
  · injection h with ht
    subst t
    rw [slaterNatMask_insert (s.erase q) p hp, slaterNatMask_erase s q hq]
    omega

/-- Occupied-set action of an annihilation operator. -/
def slaterAnnihilateResult {n : ℕ} (s : Finset (Fin n)) (i : Fin n) :
    Option (Finset (Fin n)) :=
  if i ∈ s then some (s.erase i) else none

/-- A successful annihilation removes exactly one occupied orbital. -/
theorem slaterAnnihilateResult_card {n : ℕ} (s t : Finset (Fin n))
    (i : Fin n) (h : slaterAnnihilateResult s i = some t) :
    t.card + 1 = s.card := by
  simp only [slaterAnnihilateResult] at h
  split_ifs at h with hi
  · injection h with ht
    subst t
    rw [Finset.card_erase_of_mem hi]
    have hcard : 0 < s.card := Finset.card_pos.mpr ⟨i, hi⟩
    omega

/-- A successful annihilation removes the selected binary place. -/
theorem slaterAnnihilateResult_mask {n : ℕ} (s t : Finset (Fin n))
    (i : Fin n) (h : slaterAnnihilateResult s i = some t) :
    slaterNatMask s = 2 ^ i.val + slaterNatMask t := by
  simp only [slaterAnnihilateResult] at h
  split_ifs at h with hi
  · injection h with ht
    subst t
    exact slaterNatMask_erase s i hi

/-- Occupied-set action of a creation operator. -/
def slaterCreateResult {n : ℕ} (s : Finset (Fin n)) (i : Fin n) :
    Option (Finset (Fin n)) :=
  if i ∉ s then some (insert i s) else none

/-- A successful creation inserts exactly one previously vacant orbital. -/
theorem slaterCreateResult_card {n : ℕ} (s t : Finset (Fin n))
    (i : Fin n) (h : slaterCreateResult s i = some t) :
    t.card = s.card + 1 := by
  simp only [slaterCreateResult] at h
  split_ifs at h with hi
  · injection h with ht
    subst t
    rw [Finset.card_insert_of_notMem hi]

/-- A successful creation adds exactly the selected binary place. -/
theorem slaterCreateResult_mask {n : ℕ} (s t : Finset (Fin n))
    (i : Fin n) (h : slaterCreateResult s i = some t) :
    slaterNatMask t = 2 ^ i.val + slaterNatMask s := by
  simp only [slaterCreateResult] at h
  split_ifs at h with hi
  · injection h with ht
    subst t
    exact slaterNatMask_insert s i hi

/-- The occupied-set action of `c†ₚ c†q cₛ cᵣ`, in operator order (rightmost
first): annihilate `r`, annihilate `s`, create `q`, then create `p`. Forbidden
Pauli transitions evaluate to `none`. -/
def slaterTwoBodyResult {n : ℕ} (occupied : Finset (Fin n))
    (p q r s : Fin n) : Option (Finset (Fin n)) := do
  let afterR ← slaterAnnihilateResult occupied r
  let afterS ← slaterAnnihilateResult afterR s
  let afterQ ← slaterCreateResult afterS q
  slaterCreateResult afterQ p

/-- A successful two-body fermion transition preserves the particle number.
The proof follows the four actual set transitions, so the result does not
depend on a matrix-element or phase convention. -/
theorem slaterTwoBodyResult_card {n : ℕ} (occupied final : Finset (Fin n))
    (p q r s : Fin n)
    (h : slaterTwoBodyResult occupied p q r s = some final) :
    final.card = occupied.card := by
  unfold slaterTwoBodyResult at h
  cases hR : slaterAnnihilateResult occupied r with
  | none => simp [hR] at h
  | some afterR =>
    cases hS : slaterAnnihilateResult afterR s with
    | none => simp [hR, hS] at h
    | some afterS =>
      cases hQ : slaterCreateResult afterS q with
      | none => simp [hR, hS, hQ] at h
      | some afterQ =>
        cases hP : slaterCreateResult afterQ p with
        | none => simp [hR, hS, hQ, hP] at h
        | some afterP =>
          have hfinal : afterP = final := by
            simpa [hR, hS, hQ, hP] using h
          subst final
          have hr := slaterAnnihilateResult_card occupied afterR r hR
          have hs := slaterAnnihilateResult_card afterR afterS s hS
          have hq := slaterCreateResult_card afterS afterQ q hQ
          have hp := slaterCreateResult_card afterQ afterP p hP
          omega

/-- The two-body transition preserves the binary mask with the same four
operator-ordered bit changes as its occupied-set action. The equation is
valid even when an annihilated mode is recreated. -/
theorem slaterTwoBodyResult_mask {n : ℕ} (occupied final : Finset (Fin n))
    (p q r s : Fin n)
    (h : slaterTwoBodyResult occupied p q r s = some final) :
    slaterNatMask final + 2 ^ r.val + 2 ^ s.val =
      slaterNatMask occupied + 2 ^ q.val + 2 ^ p.val := by
  unfold slaterTwoBodyResult at h
  cases hR : slaterAnnihilateResult occupied r with
  | none => simp [hR] at h
  | some afterR =>
    cases hS : slaterAnnihilateResult afterR s with
    | none => simp [hR, hS] at h
    | some afterS =>
      cases hQ : slaterCreateResult afterS q with
      | none => simp [hR, hS, hQ] at h
      | some afterQ =>
        cases hP : slaterCreateResult afterQ p with
        | none => simp [hR, hS, hQ, hP] at h
        | some afterP =>
          have hfinal : afterP = final := by
            simpa [hR, hS, hQ, hP] using h
          subst final
          have hr := slaterAnnihilateResult_mask occupied afterR r hR
          have hs := slaterAnnihilateResult_mask afterR afterS s hS
          have hq := slaterCreateResult_mask afterS afterQ q hQ
          have hp := slaterCreateResult_mask afterQ afterP p hP
          omega

/-- Applying the lower-bit mask `2^i - 1` keeps exactly the occupied orbital
indices below `i`. This is the exact finite-set semantics of the Julia
expression `mask & ((1 << i) - 1)`. -/
theorem slaterNatMask_lowerSupport {n : ℕ} (s : Finset (Fin n))
    (i : Fin n) :
    ((slaterNatMask s &&& (2 ^ i.val - 1)).bitIndices.toFinset) =
      (s.image Fin.val).filter (fun j => j < i.val) := by
  ext j
  simp only [List.mem_toFinset, Nat.mem_bitIndices, Finset.mem_filter]
  rw [Nat.testBit_land, Nat.testBit_two_pow_sub_one,
    slaterNatMask_testBit]
  simp

/-- The `count_ones` value of the lower-bit mask is exactly the number of
occupied modes preceding the inserted mode. -/
theorem slaterNatMask_lowerPopcount {n : ℕ} (s : Finset (Fin n))
    (i : Fin n) :
    (slaterNatMask s &&& (2 ^ i.val - 1)).bitIndices.length =
      (s.filter (fun j => j.val < i.val)).card := by
  rw [← List.toFinset_card_of_nodup Nat.bitIndices_nodup,
    slaterNatMask_lowerSupport]
  have hfilter :
      (s.image Fin.val).filter (fun k => k < i.val) =
        (s.filter (fun j => j.val < i.val)).image Fin.val := by
    ext k
    simp only [Finset.mem_filter, Finset.mem_image]
    constructor
    · rintro ⟨⟨a, ha, rfl⟩, hk⟩
      exact ⟨a, ⟨ha, hk⟩, rfl⟩
    · rintro ⟨a, ⟨ha, hk⟩, rfl⟩
      exact ⟨⟨a, ha, rfl⟩, hk⟩
  rw [hfilter]
  apply Finset.card_image_iff.mpr
  intro a ha b hb hab
  exact Fin.ext hab

/-- Number of occupied orbitals strictly below the insertion position. -/
def slaterLowerCount {n : ℕ} (s : Finset (Fin n)) (i : Fin n) : ℕ :=
  (s.filter (fun j => j.val < i.val)).card

/-- Erasing the selected orbital does not change the count of occupied modes
strictly below it. -/
theorem slaterLowerCount_erase_self {n : ℕ} (s : Finset (Fin n))
    (i : Fin n) :
    slaterLowerCount (s.erase i) i = slaterLowerCount s i := by
  unfold slaterLowerCount
  rw [Finset.filter_erase]
  have hi' : i ∉ s.filter (fun j => j.val < i.val) := by
    simp only [Finset.mem_filter]
    rintro ⟨_, hlt⟩
    exact (lt_irrefl i.val) hlt
  simp

/-- Removing an occupied orbital decreases the insertion count at `i` by one
exactly when the erased orbital lies below `i`. The additive statement avoids
subtraction side conditions on the natural-number count. -/
theorem slaterLowerCount_erase {n : ℕ} (s : Finset (Fin n))
    (q i : Fin n) (hq : q ∈ s) :
    slaterLowerCount (s.erase q) i + (if q.val < i.val then 1 else 0) =
      slaterLowerCount s i := by
  unfold slaterLowerCount
  rw [Finset.filter_erase]
  by_cases hlt : q.val < i.val
  · have hqf : q ∈ s.filter (fun j => j.val < i.val) :=
      Finset.mem_filter.mpr ⟨hq, hlt⟩
    simp only [ite_eq_left hlt]
    exact Finset.card_erase_add_one hqf
  · have hqf : q ∉ s.filter (fun j => j.val < i.val) := by
      simp only [Finset.mem_filter]
      rintro ⟨_, hqi⟩
      exact hlt hqi
    simp only [ite_eq_right hlt]
    rw [Finset.erase_eq_of_notMem hqf]
    simp

/-- Fermionic insertion phase determined by the occupied orbitals below the
inserted mode. This is the Koszul sign for inserting one generator into the
ordered Slater word. -/
def slaterInsertionSign {n : ℕ} (s : Finset (Fin n)) (i : Fin n) : ℤ :=
  (-1 : ℤ) ^ slaterLowerCount s i

/-- The sign assigned to annihilating an occupied mode is the same lower-mode
parity as inserting that mode after its removal. -/
theorem slaterInsertionSign_erase_self {n : ℕ} (s : Finset (Fin n))
    (i : Fin n) :
    slaterInsertionSign (s.erase i) i = slaterInsertionSign s i := by
  simp [slaterInsertionSign, slaterLowerCount_erase_self]

/-- Phase of the ordered one-body action `c†ₚ c_q`: annihilation at `q` is
followed by insertion at `p`. -/
def slaterHopSign {n : ℕ} (s : Finset (Fin n)) (p q : Fin n) : ℤ :=
  slaterInsertionSign s q * slaterInsertionSign (s.erase q) p

/-- The one-body phase is the parity of the sum of the two sequential lower
occupation counts. -/
theorem slaterHopSign_eq_pow {n : ℕ} (s : Finset (Fin n)) (p q : Fin n) :
    slaterHopSign s p q =
      (-1 : ℤ) ^ (slaterLowerCount s q + slaterLowerCount (s.erase q) p) := by
  simp [slaterHopSign, slaterInsertionSign, pow_add]

/-- The sequential fermionic sign of `c†ₚ c_q` is exactly the parity obtained
from the two lower-bit populations of the natural-number mask: first count
below the annihilated mode in the original determinant, then below the
created mode after erasing the annihilated mode. This is the algebraic
counterpart of the two POPCNT operations in a bitmask implementation. -/
theorem slaterHopSign_eq_maskParity {n : ℕ} (s : Finset (Fin n))
    (p q : Fin n) :
    slaterHopSign s p q =
      (-1 : ℤ) ^
        ((slaterNatMask s &&& (2 ^ q.val - 1)).bitIndices.length +
          (slaterNatMask (s.erase q) &&& (2 ^ p.val - 1)).bitIndices.length) := by
  rw [slaterHopSign_eq_pow]
  unfold slaterLowerCount
  rw [← slaterNatMask_lowerPopcount, ← slaterNatMask_lowerPopcount]

/-- Adding a distinct occupied mode changes the insertion count by one exactly
when that mode lies below the insertion position. -/
theorem slaterLowerCount_insert {n : ℕ} (s : Finset (Fin n))
    (j i : Fin n) (hj : j ∉ s) :
    slaterLowerCount (insert j s) i =
      slaterLowerCount s i + if j.val < i.val then 1 else 0 := by
  unfold slaterLowerCount
  rw [Finset.filter_insert]
  split_ifs with hji
  · have hjf : j ∉ s.filter (fun k => k.val < i.val) :=
      fun h => hj (Finset.mem_filter.mp h).1
    rw [Finset.card_insert_of_notMem hjf]
  · rfl

/-- The insertion phases for two distinct empty orbitals anticommute. This is
the signed-mask form of the fermionic relation `cᵢ† cⱼ† = - cⱼ† cᵢ†`. -/
theorem slaterInsertionSign_insert_anticomm {n : ℕ}
    (s : Finset (Fin n)) (i j : Fin n) (hi : i ∉ s) (hj : j ∉ s)
    (hij : i ≠ j) :
    slaterInsertionSign s j * slaterInsertionSign (insert j s) i =
      -(slaterInsertionSign s i * slaterInsertionSign (insert i s) j) := by
  have hji : j ≠ i := Ne.symm hij
  have hcounts := slaterLowerCount_insert s j i hj
  have hcounts' := slaterLowerCount_insert s i j hi
  unfold slaterInsertionSign
  rw [hcounts, hcounts']
  by_cases hlt : j.val < i.val
  · have hnot : ¬ i.val < j.val := not_lt_of_ge hlt.le
    simp [hlt, hnot]
    ring
  · have hgt : i.val < j.val := lt_of_le_of_ne (le_of_not_gt hlt) (by
      intro heq
      exact hij (Fin.ext heq))
    simp [hlt, hgt]
    ring

/-- The parity phase computed from the exact lower-bit mask agrees with the
ordered-set Koszul insertion phase. This theorem concerns the arbitrary-
precision `ℕ` encoding; a fixed-width implementation additionally needs its
own no-overflow bound. -/
theorem slaterNatMask_lowerPopcount_sign {n : ℕ} (s : Finset (Fin n))
    (i : Fin n) :
    (-1 : ℤ) ^
        (slaterNatMask s &&& (2 ^ i.val - 1)).bitIndices.length =
      slaterInsertionSign s i := by
  rw [slaterNatMask_lowerPopcount]
  rfl

/-- Number of inversions of a permutation, counted by pairs `i < j` whose
images occur in the opposite order. -/
def permutationInversionCount {n : ℕ} (σ : Equiv.Perm (Fin n)) : ℕ :=
  ∑ j, ∑ i ∈ Finset.Iio j, if σ j < σ i then 1 else 0

/-- The sign of a finite permutation is `(-1)` to its inversion count. This
turns Mathlib's ordered-pair sign product into the natural-number parity used
by fermionic Koszul signs. -/
theorem permutation_sign_eq_neg_one_pow_inversionCount {n : ℕ}
    (σ : Equiv.Perm (Fin n)) :
    σ.sign = (-1 : ℤˣ) ^ permutationInversionCount σ := by
  rw [Equiv.Perm.sign_eq_prod_prod_Iio]
  have hfactor (i j : Fin n) (hij : i < j) :
      (if σ i < σ j then (1 : ℤˣ) else -1) =
        (-1 : ℤˣ) ^ (if σ j < σ i then 1 else 0) := by
    have hne : σ i ≠ σ j := fun h => hij.ne (σ.injective h)
    by_cases hlt : σ i < σ j
    · have hnot : ¬ σ j < σ i := not_lt_of_ge hlt.le
      simp [hlt, hnot]
    · have hgt : σ j < σ i := lt_of_le_of_ne (le_of_not_gt hlt) hne.symm
      simp [hlt, hgt]
  calc
    (∏ j, ∏ i ∈ Finset.Iio j, if σ i < σ j then (1 : ℤˣ) else -1) =
        ∏ j, ∏ i ∈ Finset.Iio j,
          (-1 : ℤˣ) ^ (if σ j < σ i then 1 else 0) := by
      apply Finset.prod_congr rfl
      intro j hj
      apply Finset.prod_congr rfl
      intro i hij
      exact hfactor i j (Finset.mem_Iio.mp hij)
    _ = (-1 : ℤˣ) ^ permutationInversionCount σ := by
      calc
        (∏ j, ∏ i ∈ Finset.Iio j,
          (-1 : ℤˣ) ^ (if σ j < σ i then 1 else 0)) =
            ∏ j, (-1 : ℤˣ) ^ (∑ i ∈ Finset.Iio j,
              if σ j < σ i then 1 else 0) := by
          apply Finset.prod_congr rfl
          intro j hj
          exact Finset.prod_pow_eq_pow_sum _ _ _
        _ = (-1 : ℤˣ) ^ (∑ j, ∑ i ∈ Finset.Iio j,
              if σ j < σ i then 1 else 0) := by
          exact Finset.prod_pow_eq_pow_sum _ _ _
        _ = (-1 : ℤˣ) ^ permutationInversionCount σ := rfl

end InfoGeometry.Physics.NuclearSlaterSector
