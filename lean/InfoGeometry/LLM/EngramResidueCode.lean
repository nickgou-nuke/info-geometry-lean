/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import InfoGeometry.LLM.EngramAddress
import Mathlib.InformationTheory.Hamming

/-!
# Observation fibers and the residue code of DeepSeek V4.1 Flash

The arithmetic below is over the explicit layout in the checkpoint experiment.
Offset subtraction is per head. A symbol here is an entire residue, not a bit.
-/

namespace InfoGeometry.LLM.Engram.V41

/-- Fibers at attainable observations. The domain may itself be a subtype of admissible states. -/
theorem joint_iff_singleton {X I : Type*} {Y : I → Type*} (f : ∀ i, X → Y i) :
    Function.Injective (fun x i => f i x) ↔
      ∀ x, (⋂ i, {z | f i z = f i x}) = ({x} : Set X) := by
  constructor
  · intro hi x
    ext z
    simp only [Set.mem_iInter, Set.mem_ofPred_eq, Set.mem_singleton_iff]
    exact ⟨fun he => hi (funext he), fun he i => congrArg (f i) he⟩
  · intro h x z he
    have hx : x ∈ ⋂ i, {t | f i t = f i z} := Set.mem_iInter.mpr (fun i => congrFun he i)
    rw [h] at hx
    exact hx

/-- A learned quantity can have an exact decoder even if the observation loses the state.
The equivalence tests the target on all joint fibers. It gives no efficiency bound. -/
theorem target_decoder_iff {X I A : Type*} {Y : I → Type*} [Nonempty A]
    (f : ∀ i, X → Y i) (g : X → A) :
    (∃ d : (∀ i, Y i) → A, g = d ∘ (fun x i => f i x)) ↔
      ∀ x z, (∀ i, f i x = f i z) → g x = g z := by
  rw [← Function.factorsThrough_iff]
  exact ⟨fun h x z e => h (funext e), fun h x z e => h x z (congrFun e)⟩

/-- An extra observation cannot repair a pair that still agrees on every coordinate. -/
theorem delay_two_iff {X Y : Type*} (step : X → X) (obs : X → Y) :
    Function.Injective (fun x => (obs x, obs (step x))) ↔
      ∀ x z, x ≠ z → obs x = obs z → obs (step x) ≠ obs (step z) := by
  constructor
  · exact fun h x z hn he hf => hn (h (Prod.ext he hf))
  · intro h x z eq
    exact by_contra fun hn => h x z hn (congrArg Prod.fst eq) (congrArg Prod.snd eq)

/-- False is layer 1 and true is layer 14. Bands 0, 1, 2 have orders 2, 3, 4. -/
def modulus (layer : Bool) : Fin 3 → Fin 8 → ℕ :=
  if layer then
    ![![16000477, 16000487, 16000499, 16000507, 16000511, 16000573, 16000609, 16000627],
      ![16000667, 16000669, 16000693, 16000697, 16000711, 16000729, 16000759, 16000769],
      ![16000781, 16000799, 16000813, 16000819, 16000841, 16000877, 16000879, 16000889]]
  else
    ![![16000057, 16000079, 16000081, 16000097, 16000121, 16000129, 16000133, 16000183],
      ![16000189, 16000207, 16000211, 16000253, 16000277, 16000289, 16000307, 16000321],
      ![16000339, 16000381, 16000393, 16000399, 16000403, 16000409, 16000447, 16000463]]

theorem layout (l : Bool) (b : Fin 3) :
    (∀ i, 16000000 ≤ modulus l b i) ∧
    (∀ i j, i ≠ j → Nat.Coprime (modulus l b i) (modulus l b j)) := by
  cases l <;> fin_cases b <;> decide

variable (l : Bool) (b : Fin 3)

/-- Eight local row numbers for one mixed word, in increasing head order. -/
def residues (x : ℕ) (i : Fin 8) : ℕ := x % modulus l b i

theorem triple_coprime (i j k : Fin 8) (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) :
    [i, j, k].Pairwise (fun u v => Nat.Coprime (modulus l b u) (modulus l b v)) := by
  have h := (layout l b).2
  simp [List.pairwise_cons]
  exact ⟨⟨h i j hij, h i k hik⟩, h j k hjk⟩

theorem triple_range (i j k : Fin 8) : 2 ^ 63 ≤ ([i, j, k].map (modulus l b)).prod := by
  have h := (layout l b).1
  simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one]
  exact le_trans (by decide : 2 ^ 63 ≤ 16000000 * (16000000 * 16000000))
    (Nat.mul_le_mul (h i) (Nat.mul_le_mul (h j) (h k)))

/-- The decoder touches only the three named coordinates. -/
def decodeThree (r : Fin 8 → ℕ) (i j k : Fin 8)
    (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) : ℕ :=
  (Nat.chineseRemainderOfList r (modulus l b) [i, j, k]
    (triple_coprime l b i j k hij hik hjk)).val % ([i, j, k].map (modulus l b)).prod

theorem decodeThree_eq (r : Fin 8 → ℕ) (i j k : Fin 8)
    (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k)
    {x : ℕ} (hx : x < 2 ^ 63) (h : ∀ a ∈ [i, j, k], r a = residues l b x a) :
    decodeThree l b r i j k hij hik hjk = x := by
  have e := Nat.chineseRemainderOfList_modEq_unique r (modulus l b) [i, j, k]
    (triple_coprime l b i j k hij hik hjk) (z := x)
    (fun a ha => by rw [h a ha]; exact (Nat.mod_modEq _ _).symm)
  exact Eq.trans e.symm (Nat.mod_eq_of_lt (hx.trans_le (triple_range l b i j k)))

theorem distance_lower {x y : ℕ} (hx : x < 2 ^ 63) (hy : y < 2 ^ 63) (hn : x ≠ y) :
    6 ≤ hammingDist (residues l b x) (residues l b y) := by
  let s := Finset.univ.filter (fun i => residues l b x i = residues l b y i)
  have n : s.card ≤ 2 := by
    by_contra! h
    obtain ⟨i, j, k, hi, hj, hk, ij, ik, jk⟩ := Finset.two_lt_card_iff.mp h
    have same : ∀ a ∈ [i, j, k], residues l b x a = residues l b y a := by
      simp [List.mem_cons, (Finset.mem_filter.mp hi).2, (Finset.mem_filter.mp hj).2,
        (Finset.mem_filter.mp hk).2]
    exact hn ((decodeThree_eq l b _ i j k ij ik jk hx (fun _ _ => rfl)).symm.trans
      (decodeThree_eq l b _ i j k ij ik jk hy same))
  have total : s.card + hammingDist (residues l b x) (residues l b y) = 8 := by
    simpa only [s, hammingDist, ne_eq, Finset.card_univ, Fintype.card_fin] using
      Finset.card_filter_add_card_filter_not
        (s := Finset.univ) (fun i => residues l b x i = residues l b y i)
  omega

/-- Sharp on the whole 63-bit domain. The witness need not be a reachable n-gram. -/
theorem distance_sharp :
    let z := modulus l b 0 * modulus l b 1
    0 < z ∧ z < 2 ^ 63 ∧ hammingDist (residues l b 0) (residues l b z) = 6 := by
  let z := modulus l b 0 * modulus l b 1
  have hz : 0 < z ∧ z < 2 ^ 63 := by unfold z; cases l <;> fin_cases b <;> decide
  refine ⟨hz.1, hz.2, le_antisymm ?_ (distance_lower l b (by decide) hz.2 hz.1.ne)⟩
  change hammingDist (residues l b 0) (residues l b z) ≤ 6
  unfold hammingDist
  refine (Finset.card_le_card (t := ({2,3,4,5,6,7} : Finset (Fin 8))) ?_).trans (by decide)
  intro i hi
  have e := (Finset.mem_filter.mp hi).2
  fin_cases i <;> first | decide | simp [residues, z] at e

/-- A common received vector, with erasures E and potentially different
error locations A and B for the two proposed explanations. -/
theorem unique_word {x y : ℕ} (hx : x < 2 ^ 63) (hy : y < 2 ^ 63)
    (r : Fin 8 → ℕ) (E A B : Finset (Fin 8)) (budget : E.card + A.card + B.card < 6)
    (ha : ∀ i ∉ E, i ∉ A → residues l b x i = r i)
    (hb : ∀ i ∉ E, i ∉ B → residues l b y i = r i) : x = y := by
  by_contra hn
  have lower := distance_lower l b hx hy hn
  have upper : hammingDist (residues l b x) (residues l b y) ≤ (E ∪ A ∪ B).card := by
    apply Finset.card_le_card
    intro i hi
    by_contra h
    simp only [Finset.mem_union, not_or] at h
    exact (Finset.mem_filter.mp hi).2 ((ha i h.1.1 h.1.2).trans (hb i h.1.1 h.2).symm)
  have size := Finset.card_union_le (E ∪ A) B
  have part := Finset.card_union_le E A
  omega

end InfoGeometry.LLM.Engram.V41
