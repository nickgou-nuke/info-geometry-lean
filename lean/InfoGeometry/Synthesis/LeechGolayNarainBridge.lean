/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/

import InfoGeometry.Combinatorics.LorentzianLeechII125
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Matrix.Basic
import Mathlib.Data.Matrix.Mul
import Mathlib.Data.ZMod.Basic
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.Tactic

set_option autoImplicit false

/-!
# Leech–Golay–Narain Bridge: G₂₄, Construction A/B, Conway Null Shear, and `ker(N_w) / im(N_w)`

1. Preserves the split pairing on `LeechWittCarrier` and the diagonal `(25, 1)` null
   vector (`diagonalNullVector`, `lucas_cannonball_identity`, `leechWittForm`, etc.),
   plus modular residue-channel descent for square-zero and congruent integer matrices.
2. Constructs the genuine bordered quadratic-residue generator matrix `G₂₄ = [I₁₂ | B₁₂]`
   of the Extended Binary Golay Code over `ZMod 2`, proves `B₁₂ * B₁₂ᵀ = 1`,
   `B₁₂ᵀ * B₁₂ = 1`, and `G₂₄ * G₂₄ᵀ = 0`, and constructively proves self-duality
   (`IsSelfDualCode`), double-evenness (`IsDoublyEven`), and minimum distance `8`.
3. Formalizes Construction A evenness (`construction_A_norm_div_four`), Construction B
   even/odd frame `16 ∣ ∑ x r ^ 2` divisibility (`even_frame_sq_mod_sixteen`,
   `odd_frame_sq_mod_sixteen`), `watson_lucas_cannonball_sum`, `conwayWeylVector`,
   `conwayWeylVector_lorentzian_null`, `narainWittQuad`,
   `leechNarain_diagonal_norm_div_eight`, and `leechNarain_constructionB_norm_div_eight`.
4. Proves that the rank-1 Conway null shear `N_w` satisfies `N_w² = 0` and
   `im(N_w) ⊆ ker(N_w) = w⊥`. Proves algebraically that any square-zero operator/matrix
   (`N * N = 0`) has unique Drazin inverse `N_D = 0` and trivial Drazin core projector
   `P_core = N * N_D = 0`, while over `ℝ²⁶` the 24-dimensional Leech space `w⊥ / ℝ w`
   is the homology / isotropic subquotient `ker(N_w) / im(N_w)` (`finrank = 24`).
-/

namespace InfoGeometry.Synthesis.LeechGolayNarainBridge

open InfoGeometry.Combinatorics.LeechLattice
open InfoGeometry.Combinatorics.LeechEvenIntegral
open InfoGeometry.Combinatorics.LorentzianLeechII125
open scoped BigOperators
open scoped Matrix

-- ============================================================================
-- Section 0: Preserved Existing Declarations & Modular Channel Lemmas
-- ============================================================================

/-- The finite arithmetic identity used to exhibit a null vector in a
diagonal integer quadratic module of signature `(25,1)`. -/
theorem lucas_cannonball_identity :
    (∑ i : Fin 25, (i.val : ℤ) ^ 2) = 70 ^ 2 := by
  decide

/-- The integral diagonal quadratic module's candidate null vector. This
carrier is `ℤ^25 × ℤ` with diagonal form; it is not asserted to be the even
unimodular lattice `II_{25,1}`. -/
def diagonalNullVector : (Fin 25 → ℤ) × ℤ :=
  (fun i => i.val, 70)

/-- Lorentzian diagonal quadratic form on `ℤ^25 × ℤ`. -/
def diagonalLorentzNorm (x : (Fin 25 → ℤ) × ℤ) : ℤ :=
  (∑ i : Fin 25, x.1 i ^ 2) - x.2 ^ 2

/-- The Lucas identity makes `diagonalNullVector` isotropic in this diagonal
integer quadratic module. -/
theorem diagonalNullVector_is_null :
    diagonalLorentzNorm diagonalNullVector = 0 := by
  simp [diagonalLorentzNorm, diagonalNullVector, lucas_cannonball_identity]

/-- The actual Golay numerator subgroup paired with itself in Witt form. -/
abbrev LeechWittCarrier := numeratorAddSubgroup × numeratorAddSubgroup

/-- Integral split bilinear form on two copies of the repository's Golay
numerator subgroup. Each division by eight is exact by the numerator inner
product divisibility theorem. -/
def leechWittForm (x y : LeechWittCarrier) : ℤ :=
  innerNumerator x.1.1 y.2.1 / 8 + innerNumerator x.2.1 y.1.1 / 8

/-- The divisions in the integral Witt pairing are exact on the actual
numerator subgroup, by the source owner's `8 ∣ innerNumerator` theorem. -/
theorem leechWittForm_exact (x y : LeechWittCarrier) :
    8 * leechWittForm x y =
      innerNumerator x.1.1 y.2.1 + innerNumerator x.2.1 y.1.1 := by
  have h₁ := leechInnerDiv8_spec x.1.2 y.2.2
  have h₂ := leechInnerDiv8_spec x.2.2 y.1.2
  rw [leechWittForm]
  omega

/-- The split pairing is symmetric. -/
theorem leechWittForm_comm (x y : LeechWittCarrier) :
    leechWittForm x y = leechWittForm y x := by
  rw [leechWittForm, leechWittForm]
  rw [innerNumerator_comm x.1.1 y.2.1, innerNumerator_comm x.2.1 y.1.1]
  ring

/-- The diagonal of the Witt pairing is twice an integer, so this pairing is
even on the actual integral numerator carrier. -/
theorem leechWittForm_self_even (x : LeechWittCarrier) :
    Even (leechWittForm x x) := by
  refine ⟨innerNumerator x.1.1 x.2.1 / 8, ?_⟩
  simp [leechWittForm, innerNumerator_comm]

/-- Diagonal value of the split form, exposing its integer Witt quadratic
coordinate. -/
theorem leechWittForm_self (x : LeechWittCarrier) :
    leechWittForm x x = 2 * (innerNumerator x.1.1 x.2.1 / 8) := by
  simp only [leechWittForm, innerNumerator_comm]
  ring

/-- Square-zero integer matrices descend to square-zero matrices in every
residue channel `ZMod m`. -/
theorem squareZero_integer_matrix_mod_channel {n : ℕ} (m : ℕ)
    (N : Matrix (Fin n) (Fin n) ℤ) (hN : N * N = 0) :
    N.map (Int.castRingHom (ZMod m)) * N.map (Int.castRingHom (ZMod m)) = 0 := by
  rw [← Matrix.map_mul, hN]
  ext i j
  simp

/-- Integer matrix congruence `gᵀ * η * g = η` descends along `Int.castRingHom (ZMod m)`. -/
theorem integer_matrix_congruence_mod_channel {n : ℕ} (m : ℕ)
    (g η : Matrix (Fin n) (Fin n) ℤ) (hg : gᵀ * η * g = η) :
    let φ := Int.castRingHom (ZMod m)
    (g.map φ)ᵀ * η.map φ * g.map φ = η.map φ := by
  intro φ
  rw [← Matrix.transpose_map, ← Matrix.map_mul, ← Matrix.map_mul]
  exact congrArg (Matrix.map · φ) hg

-- ============================================================================
-- Section 1 (R1): Genuine Extended Binary Golay Code G₂₄
-- ============================================================================

section ExtendedGolayG24

/-- Characteristic mask of `{0} ∪ QR₁₁ = {0, 1, 3, 4, 5, 9}` modulo 11. -/
def qr11Mask : Fin 11 → ZMod 2 :=
  ![1, 1, 0, 1, 1, 1, 0, 0, 0, 1, 0]

/-- Bordered `12 × 12` quadratic-residue parity block `B₁₂` of the Extended Binary Golay Code:
- Row `0`: `[0, 1, 1, ..., 1]` (weight `11`)
- Row `i` (`1 ≤ i < 12`): bit `0` is `1`, and columns `1..11` are cyclic shifts of `qr11Mask`
  (weight `7`). -/
def B₁₂ : Matrix (Fin 12) (Fin 12) (ZMod 2) :=
  Matrix.of fun i j =>
    if i.val = 0 then
      if j.val = 0 then 0 else 1
    else
      if j.val = 0 then 1
      else qr11Mask ⟨((j.val - 1) + 11 - (i.val - 1)) % 11, Nat.mod_lt _ (by decide)⟩

/-- Systematic generator matrix `G₂₄ = [I₁₂ | B₁₂]` over `ZMod 2`. -/
def G₂₄ : Matrix (Fin 12) (Fin 24) (ZMod 2) :=
  Matrix.of fun i j =>
    if h : j.val < 12 then
      if i.val = j.val then 1 else 0
    else
      B₁₂ i ⟨j.val - 12, by omega⟩

theorem B₁₂_mul_transpose : B₁₂ * B₁₂ᵀ = 1 := by
  decide +kernel

theorem B₁₂_transpose_mul : B₁₂ᵀ * B₁₂ = 1 := by
  decide +kernel

theorem G₂₄_mul_transpose : G₂₄ * G₂₄ᵀ = 0 := by
  decide +kernel

/-- Linear encoding map `m ↦ m G₂₄` from `(ZMod 2)¹²` into `(ZMod 2)²⁴`. -/
def golayEncode (m : Fin 12 → ZMod 2) : Fin 24 → ZMod 2 :=
  fun j => ∑ i : Fin 12, m i * G₂₄ i j

/-- The Extended Binary Golay Code `G₂₄` as the image of `golayEncode`. -/
def golayCode : Set (Fin 24 → ZMod 2) :=
  Set.range golayEncode

/-- Mod-2 bilinear inner product on `(ZMod 2)²⁴`. -/
def golayDot (x y : Fin 24 → ZMod 2) : ZMod 2 :=
  ∑ j : Fin 24, x j * y j

/-- Hamming weight of a binary word over `ZMod 2`. -/
def hammingWeight {n : ℕ} (w : Fin n → ZMod 2) : ℕ :=
  (Finset.univ.filter fun i => w i ≠ 0).card

/-- Full code self-duality (`C = C⊥`): a vector lies in `C` iff it is orthogonal to every
codeword in `C`. -/
def IsSelfDualCode (C : Set (Fin 24 → ZMod 2)) : Prop :=
  ∀ x : Fin 24 → ZMod 2, x ∈ C ↔ ∀ y ∈ C, golayDot x y = 0

/-- Doubly-evenness predicate: Hamming weight is divisible by `4`. -/
def IsDoublyEven (c : Fin 24 → ZMod 2) : Prop :=
  4 ∣ hammingWeight c

private lemma zmod2_eq_zero_or_one (x : ZMod 2) : x = 0 ∨ x = 1 := by
  fin_cases x
  · left; rfl
  · right; rfl

private lemma zmod2_add_eq_zero_iff (a b : ZMod 2) : a + b = 0 ↔ a = b := by
  revert a b
  decide

private lemma golayEncode_zero : golayEncode 0 = 0 := by
  funext j
  simp [golayEncode]

private lemma golayEncode_add (m₁ m₂ : Fin 12 → ZMod 2) :
    golayEncode (m₁ + m₂) = golayEncode m₁ + golayEncode m₂ := by
  funext j
  simp [golayEncode, add_mul, Finset.sum_add_distrib]

private lemma golayEncode_single (i : Fin 12) :
    golayEncode (Pi.single i 1) = G₂₄ i := by
  funext j
  simp [golayEncode, Pi.single_apply]

private lemma golayEncode_left (m : Fin 12 → ZMod 2) (j : Fin 12) :
    golayEncode m (Fin.castAdd 12 j) = m j := by
  unfold golayEncode
  rw [Finset.sum_eq_single j]
  · simp [G₂₄, j.isLt]
  · intro i _ hi
    have hne : i.val ≠ j.val := fun h => hi (Fin.ext h)
    simp [G₂₄, j.isLt, hne]
  · intro h
    exact absurd (Finset.mem_univ j) h

private lemma golayEncode_right (m : Fin 12 → ZMod 2) (k : Fin 12) :
    golayEncode m (Fin.natAdd 12 k) = (B₁₂ᵀ.mulVec m) k := by
  unfold golayEncode
  rw [Matrix.mulVec, dotProduct]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hnot : ¬ (12 + k.val < 12) := by omega
  have hsub : 12 + k.val - 12 = k.val := by omega
  simp [G₂₄, Fin.natAdd, hnot, hsub, mul_comm]

theorem golayEncode_injective : Function.Injective golayEncode := by
  intro m₁ m₂ h
  funext j
  have hj := congrFun h (Fin.castAdd 12 j)
  simpa [golayEncode_left] using hj

theorem golayDot_row (i k : Fin 12) :
    golayDot (G₂₄ i) (G₂₄ k) = 0 := by
  have h := congrFun (congrFun G₂₄_mul_transpose i) k
  simpa [golayDot, Matrix.mul_apply] using h

theorem golayCode_self_orthogonal (c₁ c₂ : Fin 24 → ZMod 2)
    (hc₁ : c₁ ∈ golayCode) (hc₂ : c₂ ∈ golayCode) :
    golayDot c₁ c₂ = 0 := by
  rcases hc₁ with ⟨m₁, rfl⟩
  rcases hc₂ with ⟨m₂, rfl⟩
  unfold golayDot golayEncode
  calc
    ∑ j : Fin 24, (∑ i : Fin 12, m₁ i * G₂₄ i j) * (∑ k : Fin 12, m₂ k * G₂₄ k j)
        = ∑ j : Fin 24, ∑ i : Fin 12, ∑ k : Fin 12,
            (m₁ i * m₂ k) * (G₂₄ i j * G₂₄ k j) := by
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun k _ => ?_
          ring
    _ = ∑ i : Fin 12, ∑ k : Fin 12, ∑ j : Fin 24,
          (m₁ i * m₂ k) * (G₂₄ i j * G₂₄ k j) := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun i _ => Finset.sum_comm
    _ = ∑ i : Fin 12, ∑ k : Fin 12,
          (m₁ i * m₂ k) * golayDot (G₂₄ i) (G₂₄ k) := by
          refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun k _ => ?_
          rw [← Finset.mul_sum]
          rfl
    _ = 0 := by
          simp [golayDot_row]

private lemma sum_fin24_split {M : Type*} [AddCommMonoid M] (f : Fin 24 → M) :
    ∑ j : Fin 24, f j =
      (∑ j : Fin 12, f (Fin.castAdd 12 j)) + ∑ j : Fin 12, f (Fin.natAdd 12 j) := by
  rw [← (finSumFinEquiv : Fin 12 ⊕ Fin 12 ≃ Fin 24).sum_comp]
  rw [Fintype.sum_sum_type]
  rfl

/-- Constructive proof that `G₂₄` is self-dual (`C = C⊥`), using both
`G₂₄ * G₂₄ᵀ = 0` (`B₁₂ * B₁₂ᵀ = 1`) and `B₁₂ᵀ * B₁₂ = 1`. -/
theorem golayCode_selfDual : IsSelfDualCode golayCode := by
  intro x
  constructor
  · intro hx y hy
    exact golayCode_self_orthogonal x y hx hy
  · intro horth
    let u : Fin 12 → ZMod 2 := fun j => x (Fin.castAdd 12 j)
    let v : Fin 12 → ZMod 2 := fun j => x (Fin.natAdd 12 j)
    have hu_eq : u = B₁₂.mulVec v := by
      funext i
      have hrow : golayDot x (G₂₄ i) = 0 :=
        horth (G₂₄ i) ⟨Pi.single i 1, golayEncode_single i⟩
      have hsplit : golayDot x (G₂₄ i) = u i + (B₁₂.mulVec v) i := by
        unfold golayDot
        rw [sum_fin24_split]
        have hL : (∑ j : Fin 12, x (Fin.castAdd 12 j) * G₂₄ i (Fin.castAdd 12 j)) = u i := by
          rw [Finset.sum_eq_single i]
          · simp [u, G₂₄, i.isLt]
          · intro j _ hj
            have hne : i.val ≠ j.val := fun h => hj (Fin.ext h).symm
            simp [G₂₄, j.isLt, hne]
          · intro h
            exact absurd (Finset.mem_univ i) h
        have hR : (∑ j : Fin 12, x (Fin.natAdd 12 j) * G₂₄ i (Fin.natAdd 12 j)) =
            (B₁₂.mulVec v) i := by
          rw [Matrix.mulVec, dotProduct]
          refine Finset.sum_congr rfl fun j _ => ?_
          have hnot : ¬ (12 + j.val < 12) := by omega
          have hsub : 12 + j.val - 12 = j.val := by omega
          simp [v, G₂₄, Fin.natAdd, hnot, hsub, mul_comm]
        rw [hL, hR]
      rw [hsplit] at hrow
      exact (zmod2_add_eq_zero_iff (u i) ((B₁₂.mulVec v) i)).mp hrow
    have hv_eq : B₁₂ᵀ.mulVec u = v := by
      calc
        B₁₂ᵀ.mulVec u = B₁₂ᵀ.mulVec (B₁₂.mulVec v) := by rw [hu_eq]
        _ = (B₁₂ᵀ * B₁₂).mulVec v := by rw [Matrix.mulVec_mulVec]
        _ = (1 : Matrix (Fin 12) (Fin 12) (ZMod 2)).mulVec v := by rw [B₁₂_transpose_mul]
        _ = v := Matrix.one_mulVec v
    refine ⟨u, ?_⟩
    funext j
    rcases (finSumFinEquiv : Fin 12 ⊕ Fin 12 ≃ Fin 24).surjective j with ⟨s, rfl⟩
    cases s with
    | inl j12 =>
        change golayEncode u (Fin.castAdd 12 j12) = x (Fin.castAdd 12 j12)
        rw [golayEncode_left]
    | inr k12 =>
        change golayEncode u (Fin.natAdd 12 k12) = x (Fin.natAdd 12 k12)
        rw [golayEncode_right, hv_eq]

private lemma generator_row_doubly_even (i : Fin 12) :
    4 ∣ hammingWeight (G₂₄ i) := by
  revert i
  decide +kernel

private def wordSupport24 (w : Fin 24 → ZMod 2) : Finset (Fin 24) :=
  Finset.univ.filter fun i => w i ≠ 0

private def wordOverlap24 (u v : Fin 24 → ZMod 2) : Finset (Fin 24) :=
  Finset.univ.filter fun i => u i ≠ 0 ∧ v i ≠ 0

private lemma wordSupport24_add (u v : Fin 24 → ZMod 2) :
    wordSupport24 (u + v) =
      (wordSupport24 u \ wordSupport24 v) ∪ (wordSupport24 v \ wordSupport24 u) := by
  ext i
  rcases zmod2_eq_zero_or_one (u i) with hu | hu <;>
    rcases zmod2_eq_zero_or_one (v i) with hv | hv <;>
    simp [wordSupport24, hu, hv, show (1 : ZMod 2) + 1 = 0 by decide]

private lemma hammingWeight_add_formula (u v : Fin 24 → ZMod 2) :
    hammingWeight (u + v) + 2 * (wordOverlap24 u v).card =
      hammingWeight u + hammingWeight v := by
  let su := wordSupport24 u
  let sv := wordSupport24 v
  let si := wordOverlap24 u v
  have hsi : si = su ∩ sv := by
    ext i
    simp [si, su, sv, wordSupport24, wordOverlap24]
  have hdis : Disjoint (su \ sv) (sv \ su) := by
    rw [Finset.disjoint_left]
    intro i hi hj
    simp only [Finset.mem_sdiff] at hi hj
    exact hj.2 hi.1
  change (wordSupport24 (u + v)).card + 2 * si.card = su.card + sv.card
  have hleu : (sv ∩ su).card ≤ su.card := Finset.card_le_card Finset.inter_subset_right
  have hlev : (sv ∩ su).card ≤ sv.card := Finset.card_le_card Finset.inter_subset_left
  rw [wordSupport24_add, Finset.card_union_of_disjoint hdis,
    Finset.card_sdiff, Finset.card_sdiff, hsi, Finset.inter_comm su sv]
  omega

private lemma wordOverlap24_even_of_dot_zero (u v : Fin 24 → ZMod 2)
    (h : golayDot u v = 0) : Even (wordOverlap24 u v).card := by
  have hsum : golayDot u v = ((wordOverlap24 u v).card : ZMod 2) := by
    calc
      golayDot u v = ∑ i : Fin 24,
          if u i ≠ 0 ∧ v i ≠ 0 then (1 : ZMod 2) else 0 := by
        refine Finset.sum_congr rfl fun i _ => ?_
        rcases zmod2_eq_zero_or_one (u i) with hu | hu <;>
          rcases zmod2_eq_zero_or_one (v i) with hv | hv <;>
          simp [hu, hv]
      _ = ∑ _i ∈ wordOverlap24 u v, (1 : ZMod 2) := by simp [wordOverlap24]
      _ = ((wordOverlap24 u v).card : ZMod 2) := by simp
  have hcast : ((wordOverlap24 u v).card : ZMod 2) = 0 := hsum.symm.trans h
  have hzint : (2 : ℤ) ∣ ((wordOverlap24 u v).card : ℤ) :=
    (ZMod.intCast_zmod_eq_zero_iff_dvd ((wordOverlap24 u v).card : ℤ) 2).mp hcast
  have hnat : (2 : ℕ) ∣ (wordOverlap24 u v).card := Int.natCast_dvd_natCast.mp hzint
  rcases hnat with ⟨c, hc⟩
  exact ⟨c, by omega⟩

private lemma four_dvd_hammingWeight_add (u v : Fin 24 → ZMod 2)
    (hu : 4 ∣ hammingWeight u) (hv : 4 ∣ hammingWeight v)
    (horth : golayDot u v = 0) :
    4 ∣ hammingWeight (u + v) := by
  rcases hu with ⟨a, ha⟩
  rcases hv with ⟨b, hb⟩
  rcases wordOverlap24_even_of_dot_zero u v horth with ⟨c, hc⟩
  have hweight := hammingWeight_add_formula u v
  refine ⟨a + b - c, ?_⟩
  omega

private def rowG₂₄ (i : Fin 12) : Fin 24 → ZMod 2 :=
  fun j => G₂₄ i j

private lemma golayEncode_single_row (i : Fin 12) :
    golayEncode (Pi.single i 1) = rowG₂₄ i :=
  golayEncode_single i

private lemma golayEncode_eq_sum_supp (m : Fin 12 → ZMod 2) :
    golayEncode m = ∑ i ∈ (Finset.univ.filter fun i : Fin 12 => m i ≠ 0), rowG₂₄ i := by
  funext j
  unfold golayEncode
  rw [Finset.sum_apply, Finset.sum_filter]
  refine Finset.sum_congr rfl fun i _ => ?_
  rcases zmod2_eq_zero_or_one (m i) with h | h <;> simp [h, rowG₂₄]

private lemma sum_rows_mem_golayCode (s : Finset (Fin 12)) :
    (∑ i ∈ s, rowG₂₄ i) ∈ golayCode := by
  refine ⟨∑ i ∈ s, Pi.single i (1 : ZMod 2), ?_⟩
  induction s using Finset.cons_induction with
  | empty => simp [golayEncode_zero]
  | cons a s ha ih =>
      rw [Finset.sum_cons, Finset.sum_cons, golayEncode_add, golayEncode_single_row, ih]

private lemma four_dvd_sum_rows (s : Finset (Fin 12)) :
    4 ∣ hammingWeight (∑ i ∈ s, rowG₂₄ i) := by
  induction s using Finset.cons_induction with
  | empty => exact ⟨0, by simp [hammingWeight]⟩
  | cons a s ha ih =>
      rw [Finset.sum_cons]
      apply four_dvd_hammingWeight_add
      · exact generator_row_doubly_even a
      · exact ih
      · exact golayCode_self_orthogonal (rowG₂₄ a) (∑ i ∈ s, rowG₂₄ i)
          ⟨Pi.single a 1, golayEncode_single_row a⟩ (sum_rows_mem_golayCode s)

/-- Every codeword of `G₂₄` is doubly even (`4 ∣ hammingWeight c`). -/
theorem golayCode_doubly_even :
    ∀ c ∈ golayCode, IsDoublyEven c := by
  rintro c ⟨m, rfl⟩
  rw [golayEncode_eq_sum_supp m]
  exact four_dvd_sum_rows _

private lemma hammingWeight_split24 (c : Fin 24 → ZMod 2) :
    hammingWeight c =
      hammingWeight (fun j : Fin 12 => c (Fin.castAdd 12 j)) +
      hammingWeight (fun j : Fin 12 => c (Fin.natAdd 12 j)) := by
  have hsum_card : ∀ {n : ℕ} (w : Fin n → ZMod 2),
      hammingWeight w = ∑ i : Fin n, if w i ≠ 0 then 1 else 0 := by
    intro n w
    simp [hammingWeight, Finset.card_filter]
  rw [hsum_card c, hsum_card, hsum_card]
  exact sum_fin24_split (fun i => if c i ≠ 0 then 1 else 0)

private lemma hammingWeight_eq_zero_iff {n : ℕ} (w : Fin n → ZMod 2) :
    hammingWeight w = 0 ↔ w = 0 := by
  constructor
  · intro h
    funext i
    by_contra hi
    have hmem : i ∈ Finset.univ.filter fun j => w j ≠ 0 :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩
    have hpos : 0 < hammingWeight w := Finset.card_pos.mpr ⟨i, hmem⟩
    omega
  · intro h
    subst h
    simp [hammingWeight]

private lemma eq_single_of_hammingWeight_one {n : ℕ} (w : Fin n → ZMod 2)
    (hw : hammingWeight w = 1) : ∃ i : Fin n, w = Pi.single i 1 := by
  have hcard : (Finset.univ.filter fun i => w i ≠ 0).card = 1 := hw
  rcases Finset.card_eq_one.mp hcard with ⟨i, hi⟩
  refine ⟨i, ?_⟩
  funext j
  by_cases hj : j = i
  · subst hj
    have hmem : j ∈ Finset.univ.filter fun k => w k ≠ 0 := by rw [hi]; simp
    have hne : w j ≠ 0 := (Finset.mem_filter.mp hmem).2
    rcases zmod2_eq_zero_or_one (w j) with h0 | h1
    · exact absurd h0 hne
    · simp [h1]
  · have hnot : j ∉ Finset.univ.filter fun k => w k ≠ 0 := by rw [hi]; simp [hj]
    have h0 : w j = 0 := by
      by_contra hne
      exact hnot (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne⟩)
    simp [h0, hj]

private lemma eq_add_single_of_hammingWeight_two {n : ℕ} (w : Fin n → ZMod 2)
    (hw : hammingWeight w = 2) : ∃ i j : Fin n, i ≠ j ∧ w = Pi.single i 1 + Pi.single j 1 := by
  have hcard : (Finset.univ.filter fun i => w i ≠ 0).card = 2 := hw
  rcases Finset.card_eq_two.mp hcard with ⟨i, j, hij, hsupp⟩
  refine ⟨i, j, hij, ?_⟩
  funext k
  by_cases hki : k = i
  · subst hki
    have hmem : k ∈ Finset.univ.filter fun t => w t ≠ 0 := by rw [hsupp]; simp
    have hne : w k ≠ 0 := (Finset.mem_filter.mp hmem).2
    rcases zmod2_eq_zero_or_one (w k) with h0 | h1
    · exact absurd h0 hne
    · simp [h1, hij]
  · by_cases hkj : k = j
    · subst hkj
      have hmem : k ∈ Finset.univ.filter fun t => w t ≠ 0 := by rw [hsupp]; simp
      have hne : w k ≠ 0 := (Finset.mem_filter.mp hmem).2
      rcases zmod2_eq_zero_or_one (w k) with h0 | h1
      · exact absurd h0 hne
      · simp [h1, hij.symm]
    · have hnot : k ∉ Finset.univ.filter fun t => w t ≠ 0 := by rw [hsupp]; simp [hki, hkj]
      have h0 : w k = 0 := by
        by_contra hne
        exact hnot (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne⟩)
      simp [h0, hki, hkj]

private lemma B₁₂_row_weight_ne_three : ∀ i : Fin 12, hammingWeight (B₁₂ i) ≠ 3 := by
  decide +kernel

private lemma B₁₂_col_weight_ne_three :
    ∀ k : Fin 12, hammingWeight (fun i : Fin 12 => B₁₂ i k) ≠ 3 := by
  decide +kernel

private lemma B₁₂_two_rows_weight_ne_two :
    ∀ i j : Fin 12, i ≠ j → hammingWeight (fun k : Fin 12 => B₁₂ i k + B₁₂ j k) ≠ 2 := by
  decide +kernel

/-- Constructive minimum distance `8` theorem for `G₂₄`:
1. Every nonzero codeword has Hamming weight at least `8` (using `4 ∣ wt` and eliminating
   weights `(1,3)`, `(2,2)`, `(3,1)` via `B₁₂ * B₁₂ᵀ = 1`).
2. Row `1` (`Pi.single 1 1`) exhibits an explicit codeword of weight `8`. -/
theorem golayCode_min_distance_eight :
    (∀ m : Fin 12 → ZMod 2, golayEncode m ≠ 0 → 8 ≤ hammingWeight (golayEncode m)) ∧
    (∃ m : Fin 12 → ZMod 2, hammingWeight (golayEncode m) = 8) := by
  constructor
  · intro m hm
    let u : Fin 12 → ZMod 2 := fun j => golayEncode m (Fin.castAdd 12 j)
    let v : Fin 12 → ZMod 2 := fun j => golayEncode m (Fin.natAdd 12 j)
    have hu_eq_m : u = m := funext (golayEncode_left m)
    have hv_eq : v = B₁₂ᵀ.mulVec m := funext (golayEncode_right m)
    have hm_eq_Bv : m = B₁₂.mulVec v := by
      calc
        m = (1 : Matrix (Fin 12) (Fin 12) (ZMod 2)).mulVec m := (Matrix.one_mulVec m).symm
        _ = (B₁₂ * B₁₂ᵀ).mulVec m := by rw [B₁₂_mul_transpose]
        _ = B₁₂.mulVec (B₁₂ᵀ.mulVec m) := by rw [Matrix.mulVec_mulVec]
        _ = B₁₂.mulVec v := by rw [hv_eq]
    have hu_ne : u ≠ 0 := by
      intro hu0
      apply hm
      have hm0 : m = 0 := hu_eq_m.symm.trans hu0
      rw [hm0, golayEncode_zero]
    have hv_ne : v ≠ 0 := by
      intro hv0
      apply hm
      have hm0 : m = 0 := by rw [hm_eq_Bv, hv0, Matrix.mulVec_zero]
      rw [hm0, golayEncode_zero]
    have hwu_pos : 1 ≤ hammingWeight u := by
      have h0 : hammingWeight u ≠ 0 := fun h => hu_ne ((hammingWeight_eq_zero_iff u).mp h)
      omega
    have hwv_pos : 1 ≤ hammingWeight v := by
      have h0 : hammingWeight v ≠ 0 := fun h => hv_ne ((hammingWeight_eq_zero_iff v).mp h)
      omega
    have hsplit : hammingWeight (golayEncode m) = hammingWeight u + hammingWeight v :=
      hammingWeight_split24 (golayEncode m)
    have h4 : 4 ∣ hammingWeight (golayEncode m) :=
      golayCode_doubly_even (golayEncode m) ⟨m, rfl⟩
    by_contra hlt
    have h4eq : hammingWeight u + hammingWeight v = 4 := by
      rcases h4 with ⟨k, hk⟩
      omega
    have hucases : hammingWeight u = 1 ∨ hammingWeight u = 2 ∨ hammingWeight u = 3 := by omega
    rcases hucases with hu1 | hu2 | hu3
    · rcases eq_single_of_hammingWeight_one u hu1 with ⟨i, hi⟩
      have hm_single : m = Pi.single i 1 := hu_eq_m.symm.trans hi
      have hv_row : v = B₁₂ i := by
        funext k
        rw [hv_eq, hm_single]
        simp [Matrix.mulVec, dotProduct, Pi.single_apply]
      have hwv3 : hammingWeight v = 3 := by omega
      rw [hv_row] at hwv3
      exact B₁₂_row_weight_ne_three i hwv3
    · rcases eq_add_single_of_hammingWeight_two u hu2 with ⟨i, j, hij, hij_eq⟩
      have hm_pair : m = Pi.single i 1 + Pi.single j 1 := hu_eq_m.symm.trans hij_eq
      have hv_pair : v = fun k => B₁₂ i k + B₁₂ j k := by
        funext k
        rw [hv_eq, hm_pair]
        simp [Matrix.mulVec, dotProduct, mul_add, Finset.sum_add_distrib, Pi.single_apply]
      have hwv2 : hammingWeight v = 2 := by omega
      rw [hv_pair] at hwv2
      exact B₁₂_two_rows_weight_ne_two i j hij hwv2
    · have hwv1 : hammingWeight v = 1 := by omega
      rcases eq_single_of_hammingWeight_one v hwv1 with ⟨k, hk⟩
      have hu_col : u = fun i => B₁₂ i k := by
        funext i
        rw [hu_eq_m, hm_eq_Bv, hk]
        simp [Matrix.mulVec, dotProduct, Pi.single_apply]
      rw [hu_col] at hu3
      exact B₁₂_col_weight_ne_three k hu3
  · refine ⟨Pi.single 1 1, ?_⟩
    decide +kernel

end ExtendedGolayG24

-- ============================================================================
-- Section 2 (R2): Construction A/B Evenness and Narain Witt Divisibility
-- ============================================================================

section ConstructionABAndNarain

/-- Every integer satisfies `v² ≡ v % 2 [ZMOD 4]`. -/
lemma sq_mod_four (v : ℤ) : v ^ 2 ≡ v % 2 [ZMOD 4] := by
  have hrem : v % 2 = 0 ∨ v % 2 = 1 := by
    have hpos : 0 ≤ v % 2 := Int.emod_nonneg v (by norm_num)
    have hlt : v % 2 < 2 := Int.emod_lt_of_pos v (by norm_num)
    omega
  rcases hrem with h0 | h1
  · rcases Int.dvd_of_emod_eq_zero h0 with ⟨k, rfl⟩
    rw [h0, Int.modEq_iff_dvd]
    exact ⟨-(k ^ 2), by ring⟩
  · have hodd : v = 2 * (v / 2) + 1 := by omega
    rw [h1, hodd, Int.modEq_iff_dvd]
    exact ⟨-((v / 2) ^ 2 + v / 2), by ring⟩

/-- General Construction A parity-sum law: if `∑ v_r % 2 ≡ 0 [ZMOD 4]`, then
`4 ∣ ∑ v_r²`. -/
theorem construction_A_sum_parity_norm_div_four {d : ℕ} (v : Fin d → ℤ)
    (hcode : (∑ r : Fin d, v r % 2) ≡ 0 [ZMOD 4]) :
    (∑ r : Fin d, v r ^ 2) ≡ 0 [ZMOD 4] := by
  have hcong : (∑ r : Fin d, v r ^ 2) ≡ (∑ r : Fin d, v r % 2) [ZMOD 4] := by
    rw [Int.modEq_iff_dvd, ← Finset.sum_sub_distrib]
    exact Finset.dvd_sum fun r _ => Int.modEq_iff_dvd.mp (sq_mod_four (v r))
  exact hcong.trans hcode

private lemma zmod2_val_eq_int_emod (x : ℤ) : (((x : ZMod 2).val : ℤ)) = x % 2 := by
  have h : (x : ZMod 2) = ((x % 2 : ℤ) : ZMod 2) := (ZMod.intCast_mod x 2).symm
  have h01 : x % 2 = 0 ∨ x % 2 = 1 := by
    have hp : 0 ≤ x % 2 := Int.emod_nonneg x (by decide)
    have hl : x % 2 < 2 := Int.emod_lt_of_pos x (by decide)
    omega
  rcases h01 with h0 | h1
  · have hz : (x : ZMod 2) = 0 := by rw [h, h0]; rfl
    rw [hz, h0]
    rfl
  · have hz : (x : ZMod 2) = 1 := by rw [h, h1]; rfl
    rw [hz, h1]
    rfl

private lemma golayCode_sum_mod2_eq_zero {v : Fin 24 → ℤ}
    (hv : (fun i => (v i : ZMod 2)) ∈ golayCode) :
    (∑ r : Fin 24, v r % 2) ≡ 0 [ZMOD 4] := by
  have h4 : 4 ∣ hammingWeight (fun i => (v i : ZMod 2)) := golayCode_doubly_even _ hv
  have hwt : (hammingWeight (fun i => (v i : ZMod 2)) : ℤ) = ∑ r : Fin 24, v r % 2 := by
    rw [hammingWeight, Finset.card_filter, Nat.cast_sum]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [← zmod2_val_eq_int_emod]
    rcases zmod2_eq_zero_or_one (v r : ZMod 2) with hz | ho
    · simp [hz]
    · simp [ho]
      rfl
  rw [← hwt, Int.modEq_zero_iff_dvd]
  exact_mod_cast h4

/-- Construction A evenness for `G₂₄`: if `v mod 2 ∈ golayCode`, then `∑ v_r² ≡ 0 [ZMOD 4]`. -/
theorem construction_A_norm_div_four (v : Fin 24 → ℤ)
    (hv : (fun i => (v i : ZMod 2)) ∈ golayCode) :
    (∑ r : Fin 24, v r ^ 2) ≡ 0 [ZMOD 4] :=
  construction_A_sum_parity_norm_div_four v (golayCode_sum_mod2_eq_zero hv)

/-- Divisibility form of `construction_A_norm_div_four`. -/
theorem construction_A_four_dvd_norm (v : Fin 24 → ℤ)
    (hv : (fun i => (v i : ZMod 2)) ∈ golayCode) :
    (4 : ℤ) ∣ ∑ r : Fin 24, v r ^ 2 :=
  Int.modEq_zero_iff_dvd.mp (construction_A_norm_div_four v hv)

/-- Construction B even-frame congruence (`√8 · Λ₂₄` scaling): if `2 ∣ x_r` for all `r` and
`(x / 2) mod 2 ∈ golayCode`, then `∑ x_r² ≡ 0 [ZMOD 16]`. -/
theorem even_frame_sq_mod_sixteen (x : Fin 24 → ℤ)
    (heven : ∀ r : Fin 24, 2 ∣ x r)
    (hcode : (fun r => ((x r / 2 : ℤ) : ZMod 2)) ∈ golayCode) :
    (∑ r : Fin 24, x r ^ 2) ≡ 0 [ZMOD 16] := by
  have h4 := construction_A_norm_div_four (fun r => x r / 2) hcode
  obtain ⟨k, hk⟩ := Int.modEq_zero_iff_dvd.mp h4
  have hsum : (∑ r : Fin 24, x r ^ 2) = 4 * ∑ r : Fin 24, (x r / 2) ^ 2 := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun r _ => ?_
    have hr : x r = 2 * (x r / 2) := (Int.mul_ediv_cancel' (heven r)).symm
    calc
      x r ^ 2 = (2 * (x r / 2)) ^ 2 := by rw [← hr]
      _ = 4 * (x r / 2) ^ 2 := by ring
  rw [hsum, hk, Int.modEq_zero_iff_dvd]
  exact ⟨k, by ring⟩

/-- Construction B even-frame divisibility `16 ∣ ∑ x_r²`. -/
theorem even_frame_sixteen_dvd_sq (x : Fin 24 → ℤ)
    (heven : ∀ r : Fin 24, 2 ∣ x r)
    (hcode : (fun r => ((x r / 2 : ℤ) : ZMod 2)) ∈ golayCode) :
    (16 : ℤ) ∣ ∑ r : Fin 24, x r ^ 2 :=
  Int.modEq_zero_iff_dvd.mp (even_frame_sq_mod_sixteen x heven hcode)

/-- Construction B odd-frame congruence (`√8 · Λ₂₄` scaling): if `x_r % 2 = 1` for all `r`,
`((x - 1)/2) mod 2 ∈ golayCode`, and `∑ x_r ≡ 4 [ZMOD 8]`, then `∑ x_r² ≡ 0 [ZMOD 16]`. -/
theorem odd_frame_sq_mod_sixteen (x : Fin 24 → ℤ)
    (hodd : ∀ r : Fin 24, x r % 2 = 1)
    (hcode : (fun r => (((x r - 1) / 2 : ℤ) : ZMod 2)) ∈ golayCode)
    (hsum : (∑ r : Fin 24, x r) ≡ 4 [ZMOD 8]) :
    (∑ r : Fin 24, x r ^ 2) ≡ 0 [ZMOD 16] := by
  have h4 := construction_A_norm_div_four (fun r => (x r - 1) / 2) hcode
  obtain ⟨b, hb⟩ := Int.modEq_zero_iff_dvd.mp h4
  obtain ⟨a, ha⟩ := Int.modEq_iff_dvd.mp hsum.symm
  have hdecomp : (∑ r : Fin 24, x r ^ 2) =
      2 * (∑ r : Fin 24, x r) - 24 + 4 * ∑ r : Fin 24, ((x r - 1) / 2) ^ 2 := by
    have hpt : ∀ r : Fin 24, x r ^ 2 = 2 * x r - 1 + 4 * ((x r - 1) / 2) ^ 2 := by
      intro r
      have hr : x r = 2 * ((x r - 1) / 2) + 1 := by
        have ho := hodd r
        omega
      calc
        x r ^ 2 = (2 * ((x r - 1) / 2) + 1) ^ 2 := by rw [← hr]
        _ = 2 * (2 * ((x r - 1) / 2) + 1) - 1 + 4 * ((x r - 1) / 2) ^ 2 := by ring
        _ = 2 * x r - 1 + 4 * ((x r - 1) / 2) ^ 2 := by rw [← hr]
    calc
      ∑ r : Fin 24, x r ^ 2
          = ∑ r : Fin 24, (2 * x r - 1 + 4 * ((x r - 1) / 2) ^ 2) :=
            Finset.sum_congr rfl fun r _ => hpt r
      _ = (∑ r : Fin 24, (2 * x r - 1)) + ∑ r : Fin 24, 4 * ((x r - 1) / 2) ^ 2 :=
            Finset.sum_add_distrib
      _ = ((∑ r : Fin 24, 2 * x r) - ∑ _r : Fin 24, (1 : ℤ)) +
            4 * ∑ r : Fin 24, ((x r - 1) / 2) ^ 2 := by
            rw [Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
      _ = 2 * (∑ r : Fin 24, x r) - 24 + 4 * ∑ r : Fin 24, ((x r - 1) / 2) ^ 2 := by
            rw [← Finset.mul_sum]
            norm_num
  have hsum_eq : (∑ r : Fin 24, x r) = 8 * a + 4 := by linarith
  rw [hdecomp, hsum_eq, hb, Int.modEq_zero_iff_dvd]
  exact ⟨a + b - 1, by ring⟩

/-- Construction B odd-frame divisibility `16 ∣ ∑ x_r²`. -/
theorem odd_frame_sixteen_dvd_sq (x : Fin 24 → ℤ)
    (hodd : ∀ r : Fin 24, x r % 2 = 1)
    (hcode : (fun r => (((x r - 1) / 2 : ℤ) : ZMod 2)) ∈ golayCode)
    (hsum : (∑ r : Fin 24, x r) ≡ 4 [ZMOD 8]) :
    (16 : ℤ) ∣ ∑ r : Fin 24, x r ^ 2 :=
  Int.modEq_zero_iff_dvd.mp (odd_frame_sq_mod_sixteen x hodd hcode hsum)

/-- Watson–Lucas cannonball sum: `∑_{i=0}^{24} i² = 70²`. -/
theorem watson_lucas_cannonball_sum :
    (∑ i : Fin 25, (i.val : ℤ) ^ 2) = 70 ^ 2 :=
  lucas_cannonball_identity

/-- Conway's Weyl vector `w = (0, 1, …, 24; 70) ∈ ℤ²⁶`. -/
def conwayWeylVector : Fin 26 → ℤ :=
  fun i => if i.val < 25 then (i.val : ℤ) else 70

/-- Signature `(25, 1)` Lorentzian bilinear pairing on `ℤ²⁶`. -/
def lorentzMetric26 (x y : Fin 26 → ℤ) : ℤ :=
  (∑ i : Fin 25, x (Fin.castLE (by decide) i) * y (Fin.castLE (by decide) i)) -
    x (Fin.last 25) * y (Fin.last 25)

/-- Conway's Weyl vector is Lorentzian-null (`⟨w, w⟩ = 0`). -/
theorem conwayWeylVector_lorentzian_null :
    lorentzMetric26 conwayWeylVector conwayWeylVector = 0 := by
  unfold lorentzMetric26
  have hpos : (∑ i : Fin 25, conwayWeylVector (Fin.castLE (by decide) i) *
      conwayWeylVector (Fin.castLE (by decide) i)) = ∑ i : Fin 25, (i.val : ℤ) ^ 2 := by
    refine Finset.sum_congr rfl fun i _ => ?_
    simp [conwayWeylVector, i.isLt, pow_two]
  have hlast : conwayWeylVector (Fin.last 25) = 70 := by
    simp [conwayWeylVector]
  rw [hpos, hlast, watson_lucas_cannonball_sum]
  ring

/-- Hyperbolic Witt pairing `Q(n, w) = ∑ r, n_r w_r` on `ℤ²⁴ × ℤ²⁴`. -/
def narainWittQuad (n w : Fin 24 → ℤ) : ℤ :=
  ∑ r : Fin 24, n r * w r

/-- Diagonal Narain Witt pairing divisibility: if `4 ∣ ∑ v_r²`, then `4 Q(v, v) ≡ 0 [ZMOD 8]`. -/
theorem leechNarain_diagonal_norm_div_eight (v : Fin 24 → ℤ)
    (hv : (4 : ℤ) ∣ ∑ r : Fin 24, v r ^ 2) :
    (4 * narainWittQuad v v) ≡ 0 [ZMOD 8] := by
  unfold narainWittQuad
  have hsq : (∑ r : Fin 24, v r * v r) = ∑ r : Fin 24, v r ^ 2 :=
    Finset.sum_congr rfl fun r _ => by ring
  rw [hsq]
  obtain ⟨k, hk⟩ := hv
  rw [hk, Int.modEq_zero_iff_dvd]
  exact ⟨2 * k, by ring⟩

/-- Corollary for Construction A `G₂₄` vectors: `4 Q(v, v) ≡ 0 [ZMOD 8]`. -/
theorem leechNarain_constructionA_norm_div_eight (v : Fin 24 → ℤ)
    (hv : (fun i => (v i : ZMod 2)) ∈ golayCode) :
    (4 * narainWittQuad v v) ≡ 0 [ZMOD 8] :=
  leechNarain_diagonal_norm_div_eight v (construction_A_four_dvd_norm v hv)

/-- Construction B (`√8 · Λ₂₄`-scaled) Witt norm divisibility: `16 ∣ ∑ x_r²` implies
`8 ∣ Q(x, x)` (and indeed `16 ∣ Q(x, x)`). -/
theorem leechNarain_constructionB_norm_div_eight (x : Fin 24 → ℤ)
    (hx : (16 : ℤ) ∣ ∑ r : Fin 24, x r ^ 2) :
    (8 : ℤ) ∣ narainWittQuad x x := by
  unfold narainWittQuad
  have hsq : (∑ r : Fin 24, x r * x r) = ∑ r : Fin 24, x r ^ 2 :=
    Finset.sum_congr rfl fun r _ => by ring
  rw [hsq]
  obtain ⟨k, hk⟩ := hx
  exact ⟨2 * k, by omega⟩

end ConstructionABAndNarain

-- ============================================================================
-- Section 3 (R3): Homology / Isotropic Subquotient `ker(N_w) / im(N_w)` vs Drazin Core
-- ============================================================================

section NullShearAndSubquotient

/-- Rank-1 Conway null shear operator `N_w(v) = ⟨w, v⟩ • w` on `ℤ²⁶`. -/
def nullShearOperator (v : Fin 26 → ℤ) : Fin 26 → ℤ :=
  (lorentzMetric26 conwayWeylVector v) • conwayWeylVector

private lemma lorentzMetric26_smul_right (c : ℤ) (x y : Fin 26 → ℤ) :
    lorentzMetric26 x (c • y) = c * lorentzMetric26 x y := by
  unfold lorentzMetric26
  simp only [Pi.smul_apply, smul_eq_mul]
  have hsum : (∑ i : Fin 25, x (Fin.castLE (by decide) i) * (c * y (Fin.castLE (by decide) i))) =
      c * ∑ i : Fin 25, x (Fin.castLE (by decide) i) * y (Fin.castLE (by decide) i) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => by ring
  rw [hsum]
  ring

/-- `im(N_w) ⊆ ker(N_w) = w⊥`. -/
theorem nullShearOperator_range_le_ker (v : Fin 26 → ℤ) :
    lorentzMetric26 conwayWeylVector (nullShearOperator v) = 0 := by
  unfold nullShearOperator
  rw [lorentzMetric26_smul_right, conwayWeylVector_lorentzian_null, mul_zero]

/-- `N_w² = 0` on `ℤ²⁶`. -/
theorem nullShearOperator_sq (v : Fin 26 → ℤ) :
    nullShearOperator (nullShearOperator v) = 0 := by
  unfold nullShearOperator
  rw [show lorentzMetric26 conwayWeylVector
        ((lorentzMetric26 conwayWeylVector v) • conwayWeylVector) = 0 from
      nullShearOperator_range_le_ker v, zero_smul]

/-- Canonical Drazin inverse predicate of index `k` in any unital ring `R`
(covering `Matrix (Fin n) (Fin n) ℝ`, `Module.End ℝ V`, etc.). -/
structure IsDrazinInverse {R : Type*} [Ring R] (N D : R) (k : ℕ) : Prop where
  comm : N * D = D * N
  outer : D * N * D = D
  index : N ^ (k + 1) * D = N ^ k

/-- Any square-zero ring element (`N * N = 0`) has unique Drazin inverse `N_D = 0`
and trivial Drazin core projector `P_core = N * N_D = 0`. -/
theorem squareZero_drazinInverse_eq_zero {R : Type*} [Ring R]
    {N D : R} {k : ℕ} (hN2 : N * N = 0) (hD : IsDrazinInverse N D k) :
    D = 0 ∧ N * D = 0 := by
  have hD0 : D = 0 := by
    have hDN2 : (D * N) * (D * N) = 0 := by
      calc
        (D * N) * (D * N) = D * (N * D) * N := by noncomm_ring
        _ = D * (D * N) * N := by rw [hD.comm]
        _ = D * D * (N * N) := by noncomm_ring
        _ = 0 := by rw [hN2, mul_zero]
    calc
      D = D * N * D := hD.outer.symm
      _ = (D * N) * (D * N * D) := congrArg ((D * N) * ·) hD.outer.symm
      _ = ((D * N) * (D * N)) * D := by noncomm_ring
      _ = 0 := by rw [hDN2, zero_mul]
  exact ⟨hD0, by rw [hD0, mul_zero]⟩

/-- Conversely, `D = 0` satisfies `IsDrazinInverse N 0 k` for every `k ≥ 2` when `N * N = 0`. -/
theorem squareZero_zero_isDrazinInverse {R : Type*} [Ring R]
    {N : R} {k : ℕ} (hk : 2 ≤ k) (hN2 : N * N = 0) :
    IsDrazinInverse N 0 k where
  comm := by simp
  outer := by simp
  index := by
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk
    rw [mul_zero, pow_add, pow_two, hN2, mul_zero]

/-- Specialization to matrices: any square-zero matrix `N` has unique Drazin inverse `0`
and trivial Drazin core projector `N * N_D = 0`. -/
theorem matrix_squareZero_drazinCore_zero {n : ℕ} {𝕜 : Type*} [Ring 𝕜]
    {N D : Matrix (Fin n) (Fin n) 𝕜} {k : ℕ} (hN2 : N * N = 0) (hD : IsDrazinInverse N D k) :
    D = 0 ∧ N * D = 0 :=
  squareZero_drazinInverse_eq_zero hN2 hD

/-- Real `(25, 1)` Lorentzian bilinear form on `ℝ²⁶`. -/
def lorentzMetric26ℝ (x y : Fin 26 → ℝ) : ℝ :=
  (∑ i : Fin 25, x (Fin.castLE (by decide) i) * y (Fin.castLE (by decide) i)) -
    x (Fin.last 25) * y (Fin.last 25)

/-- Real Conway Weyl vector `wℝ = (0, 1, …, 24; 70) ∈ ℝ²⁶`. -/
def wℝ : Fin 26 → ℝ :=
  fun i => (conwayWeylVector i : ℝ)

lemma lorentzMetric26ℝ_wℝ_self : lorentzMetric26ℝ wℝ wℝ = 0 := by
  have hcast : lorentzMetric26ℝ wℝ wℝ = ((lorentzMetric26 conwayWeylVector conwayWeylVector : ℤ) : ℝ) := by
    unfold lorentzMetric26ℝ lorentzMetric26 wℝ
    push_cast
    rfl
  rw [hcast, conwayWeylVector_lorentzian_null, Int.cast_zero]

lemma wℝ_ne_zero : wℝ ≠ 0 := by
  intro h
  have hlast := congrFun h (Fin.last 25)
  simp [wℝ, conwayWeylVector] at hlast

/-- Linear functional `v ↦ ⟨wℝ, v⟩` on `ℝ²⁶`. -/
def lorentzFormWithWℝ : (Fin 26 → ℝ) →ₗ[ℝ] ℝ where
  toFun := fun v => lorentzMetric26ℝ wℝ v
  map_add' := fun u v => by
    unfold lorentzMetric26ℝ
    simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib]
    ring
  map_smul' := fun c v => by
    unfold lorentzMetric26ℝ
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
    have hsum : (∑ i : Fin 25, wℝ (Fin.castLE (by decide) i) * (c * v (Fin.castLE (by decide) i))) =
        c * ∑ i : Fin 25, wℝ (Fin.castLE (by decide) i) * v (Fin.castLE (by decide) i) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => by ring
    rw [hsum]
    ring

/-- The orthogonal complement `w⊥ ⊆ ℝ²⁶`. -/
def wPerpℝ : Submodule ℝ (Fin 26 → ℝ) :=
  LinearMap.ker lorentzFormWithWℝ

/-- The `ℝ`-linear Conway null shear `N_w : ℝ²⁶ →ₗ[ℝ] ℝ²⁶`, `v ↦ ⟨w, v⟩ • w`. -/
def nullShearLinℝ : (Fin 26 → ℝ) →ₗ[ℝ] (Fin 26 → ℝ) :=
  lorentzFormWithWℝ.smulRight wℝ

@[simp]
lemma nullShearLinℝ_apply (v : Fin 26 → ℝ) :
    nullShearLinℝ v = lorentzFormWithWℝ v • wℝ :=
  rfl

/-- `N_w² = 0` as an endomorphism of `ℝ²⁶`. -/
theorem nullShearLinℝ_sq_zero :
    nullShearLinℝ.comp nullShearLinℝ = 0 := by
  refine LinearMap.ext fun v => funext fun i => ?_
  change lorentzFormWithWℝ (lorentzFormWithWℝ v • wℝ) * wℝ i = 0
  rw [map_smul, show lorentzFormWithWℝ wℝ = 0 from lorentzMetric26ℝ_wℝ_self]
  simp

/-- Hence any Drazin inverse of `nullShearLinℝ` is `0` and its Drazin core projector
`N_w ∘ N_w^D` is identically `0` (so `w⊥ / ℝ w` is NOT the Drazin core). -/
theorem nullShearLinℝ_drazinCore_zero {D : Module.End ℝ (Fin 26 → ℝ)} {k : ℕ}
    (hD : IsDrazinInverse nullShearLinℝ D k) :
    D = 0 ∧ nullShearLinℝ * D = 0 :=
  squareZero_drazinInverse_eq_zero nullShearLinℝ_sq_zero hD

/-- `ker(N_w) = w⊥`. -/
theorem ker_nullShearLinℝ :
    LinearMap.ker nullShearLinℝ = wPerpℝ := by
  ext v
  simp [LinearMap.mem_ker, wPerpℝ, nullShearLinℝ, smul_eq_zero, wℝ_ne_zero]

private def eLast26ℝ : Fin 26 → ℝ :=
  fun i => if i = Fin.last 25 then -1 else 0

private lemma lorentzFormWithWℝ_eLast26ℝ : lorentzFormWithWℝ eLast26ℝ = 70 := by
  have hsum : (∑ i : Fin 25, wℝ (Fin.castLE (by decide) i) *
      eLast26ℝ (Fin.castLE (by decide) i)) = 0 := by
    refine Finset.sum_eq_zero fun i _ => ?_
    have hne : Fin.castLE (by decide : 25 ≤ 26) i ≠ Fin.last 25 := by
      intro heq
      have hval := congrArg Fin.val heq
      dsimp [Fin.castLE, Fin.last] at hval
      omega
    dsimp [eLast26ℝ]
    split_ifs with h
    · exact absurd h hne
    · simp
  have hlast : wℝ (Fin.last 25) * eLast26ℝ (Fin.last 25) = -70 := by
    simp [wℝ, conwayWeylVector, eLast26ℝ]
  change lorentzMetric26ℝ wℝ eLast26ℝ = 70
  unfold lorentzMetric26ℝ
  rw [hsum, hlast]
  norm_num

/-- `im(N_w) = ℝ w`. -/
theorem range_nullShearLinℝ :
    LinearMap.range nullShearLinℝ = Submodule.span ℝ {wℝ} := by
  apply le_antisymm
  · rintro y ⟨v, rfl⟩
    rw [nullShearLinℝ_apply]
    exact Submodule.smul_mem _ _ (Submodule.subset_span rfl)
  · rw [Submodule.span_singleton_le_iff_mem]
    refine ⟨((1 / 70 : ℝ) • eLast26ℝ), ?_⟩
    rw [nullShearLinℝ_apply, map_smul, lorentzFormWithWℝ_eLast26ℝ]
    norm_num

/-- `im(N_w) ⊆ ker(N_w)`, so `ker(N_w) / im(N_w)` is a well-defined homology / isotropic
subquotient. -/
theorem range_nullShearLinℝ_le_ker :
    LinearMap.range nullShearLinℝ ≤ LinearMap.ker nullShearLinℝ := by
  rintro y ⟨v, rfl⟩
  rw [LinearMap.mem_ker]
  exact LinearMap.congr_fun nullShearLinℝ_sq_zero v

/-- The 24-dimensional Leech space `w⊥ / ℝ w` is the homology / isotropic subquotient
`ker(N_w) / im(N_w)`, with `finrank ℝ = 24`. -/
theorem finrank_ker_quot_range_nullShearLinℝ :
    Module.finrank ℝ
      (LinearMap.ker nullShearLinℝ ⧸
        (LinearMap.range nullShearLinℝ).comap (LinearMap.ker nullShearLinℝ).subtype) = 24 := by
  have hrange_form : LinearMap.range lorentzFormWithWℝ = ⊤ := by
    rw [eq_top_iff]
    intro c _
    refine ⟨(c / 70 : ℝ) • eLast26ℝ, ?_⟩
    rw [map_smul, lorentzFormWithWℝ_eLast26ℝ, smul_eq_mul]
    ring
  have hrk := LinearMap.finrank_range_add_finrank_ker lorentzFormWithWℝ
  rw [hrange_form, finrank_top, Module.finrank_self, Module.finrank_fin_fun] at hrk
  have hker_dim : Module.finrank ℝ (LinearMap.ker nullShearLinℝ) = 25 := by
    rw [ker_nullShearLinℝ]
    change Module.finrank ℝ (LinearMap.ker lorentzFormWithWℝ) = 25
    omega
  have hrange_dim : Module.finrank ℝ (LinearMap.range nullShearLinℝ) = 1 := by
    rw [range_nullShearLinℝ]
    exact finrank_span_singleton wℝ_ne_zero
  have hcomap_dim :
      Module.finrank ℝ
        ((LinearMap.range nullShearLinℝ).comap (LinearMap.ker nullShearLinℝ).subtype) = 1 := by
    have hmap :
        ((LinearMap.range nullShearLinℝ).comap (LinearMap.ker nullShearLinℝ).subtype).map
          (LinearMap.ker nullShearLinℝ).subtype = LinearMap.range nullShearLinℝ := by
      rw [Submodule.map_comap_subtype]
      exact inf_of_le_right range_nullShearLinℝ_le_ker
    have hfin := Submodule.finrank_map_subtype_eq
      (LinearMap.ker nullShearLinℝ)
      ((LinearMap.range nullShearLinℝ).comap (LinearMap.ker nullShearLinℝ).subtype)
    rw [hmap, hrange_dim] at hfin
    exact hfin.symm
  have hquot := Submodule.finrank_quotient_add_finrank
    ((LinearMap.range nullShearLinℝ).comap (LinearMap.ker nullShearLinℝ).subtype)
  rw [hcomap_dim, hker_dim] at hquot
  omega

end NullShearAndSubquotient

end InfoGeometry.Synthesis.LeechGolayNarainBridge

private theorem noncomm_witness_mat_12_ZMod_2 :
    ∃ X Y : Matrix (Fin 12) (Fin 12) (ZMod 2), X * Y ≠ Y * X := by
  let X : Matrix (Fin 12) (Fin 12) (ZMod 2) := Matrix.of fun i j => if i = 0 ∧ j = 1 then 1 else 0
  let Y : Matrix (Fin 12) (Fin 12) (ZMod 2) := Matrix.of fun i j => if i = 1 ∧ j = 0 then 1 else 0
  refine ⟨X, Y, ?_⟩
  intro h
  have h00 : (X * Y) 0 0 = (Y * X) 0 0 := congrArg (fun M : Matrix (Fin 12) (Fin 12) (ZMod 2) => M 0 0) h
  rw [Matrix.mul_apply, Matrix.mul_apply] at h00
  have h1 : (∑ k : Fin 12, X 0 k * Y k 0) = 1 := by
    rw [Finset.sum_eq_single (1 : Fin 12)]
    · simp [X, Y]
    · intro k _ hk; simp [X, Y, hk]
    · intro hmem; exact (hmem (Finset.mem_univ _)).elim
  have h0 : (∑ k : Fin 12, Y 0 k * X k 0) = 0 := by
    simp [X, Y]
  rw [h1, h0] at h00
  exact one_ne_zero h00
