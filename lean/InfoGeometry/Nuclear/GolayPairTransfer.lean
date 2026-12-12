/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import InfoGeometry.Canonical.GolayProtectedWalk
import InfoGeometry.Canonical.GolayLeechDecoder
import InfoGeometry.Combinatorics.GolayPuncture

/-!
# Constant pairing on twelve time-reversed doublets

A message bit records an empty or doubly occupied slot. The diagonal term
counts occupied slots. Each off-diagonal term removes one occupied pair
and inserts it into a vacant slot. This is a reduced Hamiltonian in the
paired basis, with an explicit transport to systematic Golay words.
-/

noncomputable section
namespace InfoGeometry.Nuclear.GolayPairTransfer

open InfoGeometry.Combinatorics
open ExtendedBinaryGolay GolaySystematic GolayDecoder
open InfoGeometry.Canonical.GolayProtectedWalk

section OperatorSigns

variable {A : Type*} [Ring A]

/-- One odd generator crosses the two odd factors of a disjoint pair.
The two minus signs cancel, in the displayed order. -/
theorem cross_pair (x a b : A) (ha : x * a = -(a * x)) (hb : x * b = -(b * x)) :
    x * (a * b) = a * b * x := by
  rw [← mul_assoc, ha, neg_mul, mul_assoc a, hb, mul_neg, neg_neg, mul_assoc]

theorem disjoint_pairs (x y a b : A) (hxa : x * a = -(a * x)) (hxb : x * b = -(b * x))
    (hya : y * a = -(a * y)) (hyb : y * b = -(b * y)) :
    x * y * (a * b) = a * b * (x * y) := by
  rw [mul_assoc x, cross_pair y a b hya hyb, ← mul_assoc x, cross_pair x a b hxa hxb,
    mul_assoc]

/-- Grade +2 and grade -2 cancel in the transfer product. -/
theorem transfer_grade_zero (N create destroy : A)
    (hc : N * create - create * N = 2 * create)
    (hd : N * destroy - destroy * N = -(2 * destroy)) :
    N * (create * destroy) = create * destroy * N := by
  rw [← sub_eq_zero]
  calc
    _ = (N * create - create * N) * destroy + create * (N * destroy - destroy * N) := by
      noncomm_ring
    _ = 0 := by rw [hc, hd]; noncomm_ring

/-- The older same-index quartic summed over both indices is N² − N.
The local CAR identity supplies the contraction before summing. -/
theorem contracted_sum {ι : Type*} [Fintype ι] [DecidableEq ι] (a c : ι → A)
    (hac : ∀ i j, a i * c j + c j * a i = if i = j then 1 else 0)
    (haa : ∀ i j, a i * a j + a j * a i = 0) :
    let N := ∑ i, c i * a i
    ∑ i, ∑ j, c i * c j * a j * a i = N * N - N := by
  have localId (i j : ι) : c i * c j * a j * a i =
      c i * a i * (c j * a j) - if i = j then c i * a i else 0 := by
    have hm := eq_sub_of_add_eq (hac i j)
    have hn := eq_neg_of_add_eq_zero_left (haa i j)
    rw [mul_assoc (c i) (a i), ← mul_assoc (a i), hm, sub_mul, mul_sub,
      mul_assoc (c j) (a i), hn, mul_neg, mul_neg, sub_neg_eq_add]
    by_cases h : i = j
    · subst j
      simp [mul_assoc]
    · simp [h, mul_assoc]
  dsimp only
  simp_rw [localId, Finset.sum_sub_distrib, ← Finset.mul_sum]
  simp [Finset.sum_mul]

end OperatorSigns

def slots (u : Message) : Finset (Fin 12) := Finset.univ.filter fun i => u i ≠ 0

def label (s : Finset (Fin 12)) : Message := fun i => if i ∈ s then 1 else 0

theorem slots_label (s : Finset (Fin 12)) : slots (label s) = s := by
  ext i
  simp [slots, label]

theorem label_slots (u : Message) : label (slots u) = u := by
  funext i
  simp only [label, slots, Finset.mem_filter, Finset.mem_univ, true_and]
  exact (by decide : ∀ x : F₂, (if x ≠ 0 then 1 else 0) = x) (u i)

def hop (u : Message) (i j : Fin 12) : Message := label (insert j ((slots u).erase i))

theorem conserve {u : Message} {i j : Fin 12} (hi : i ∈ slots u) (hj : j ∉ slots u) :
    (slots (hop u i j)).card = (slots u).card := by
  have hn : j ∉ (slots u).erase i := fun h => hj (Finset.mem_of_mem_erase h)
  rw [hop, slots_label, Finset.card_insert_of_notMem hn, Finset.card_erase_add_one hi]

theorem reverse_hop {u : Message} {i j : Fin 12} (hi : i ∈ slots u) (hj : j ∉ slots u) :
    hop (hop u i j) j i = u := by
  have hn : j ∉ (slots u).erase i := fun h => hj (Finset.mem_of_mem_erase h)
  rw [hop, hop, slots_label, Finset.erase_insert hn, Finset.insert_erase hi, label_slots]

/-- One directed term for each choice of an occupied and an empty slot. -/
theorem degree (u : Message) :
    (slots u ×ˢ (slots u)ᶜ).card = (slots u).card * (12 - (slots u).card) := by
  rw [Finset.card_product, Finset.card_compl, Fintype.card_fin]

theorem two_pair_count : (Finset.univ.filter fun u : Message => (slots u).card = 2).card = 66 := by
  rw [show (Finset.univ.filter fun u : Message => (slots u).card = 2).card =
      Nat.choose 12 2 from GolayPuncture.card_weight 12 2]
  decide

/-- Change data and parity together by the encoded difference. -/
theorem update_address (u v : Message) : frame u + frame (v - u) = frame v := by
  simp only [generator, Matrix.sub_vecMul]
  abel

/-- No true hop is a single physical address flip. -/
theorem separation (u : Message) (i j : Fin 12) (hj : j ∉ slots u) :
    8 ≤ hammingDist (frame u) (frame (hop u i j)) := by
  apply distance_eight
  intro h
  have he := coefficients_bijective.1 h
  apply hj
  rw [he, hop, slots_label]
  exact Finset.mem_insert_self _ _

/-- The normalized Leech embedding has squared separation at least four. -/
theorem lattice_separation (u : Message) (i j : Fin 12) (hj : j ∉ slots u) :
    let v := LeechLattice.scaledRealization
      (InfoGeometry.Canonical.GolayToLeech.golayNumeratorLift (frame u) -
       InfoGeometry.Canonical.GolayToLeech.golayNumeratorLift (frame (hop u i j)))
    4 ≤ ∑ k, v k * v k := by
  dsimp only
  rw [InfoGeometry.Canonical.GolayLeechDecoder.scaled_distance]
  have hd : (8 : ℝ) ≤ hammingDist (frame u) (frame (hop u i j)) := by
    exact_mod_cast separation u i j hj
  linarith

/-- The reduced attractive interaction for a positive coupling g. -/
def pairH (g : ℝ) (ψ : Message → ℝ) (u : Message) : ℝ :=
  -g * ((slots u).card * ψ u + ∑ i ∈ slots u, ∑ j ∈ (slots u)ᶜ, ψ (hop u i j))

def uniform (n : ℕ) (u : Message) : ℝ := if (slots u).card = n then 1 else 0

def energy (g : ℝ) (n : ℕ) : ℝ := -g * (n : ℝ) * ((↑(12 - n : ℕ) : ℝ) + 1)

/-- The uniform sector vector is an eigenvector whenever the sector is populated. -/
theorem uniform_action (g : ℝ) (n : ℕ) : pairH g (uniform n) = energy g n • uniform n := by
  funext u
  have hc : (∑ i ∈ slots u, ∑ j ∈ (slots u)ᶜ, uniform n (hop u i j)) =
      ∑ _i ∈ slots u, ∑ _j ∈ (slots u)ᶜ, uniform n u := by
    refine Finset.sum_congr rfl fun i hi => Finset.sum_congr rfl fun j hj => ?_
    rw [uniform, conserve hi (Finset.mem_compl.mp hj), uniform]
  rw [pairH, hc, Pi.smul_apply, smul_eq_mul]
  by_cases hn : (slots u).card = n
  · simp only [Finset.sum_const, nsmul_eq_mul, Finset.card_compl, Fintype.card_fin,
      uniform, hn, energy, ↓reduceIte]
    ring
  · simp [uniform, hn]

/-- Recovery from any one correctable shift, followed by the encoded dynamics. -/
theorem recovered_action (g : ℝ) (ψ : Message → ℝ) {e : Word24}
    (he : hammingWeight e ≤ 3) :
    liftOp (pairH g) (shift (-e) (shift e (put ψ))) = put (pairH g ψ) := by
  have hs := orthogonal_branches ψ he he
  unfold liftOp
  rw [show sample 0 (shift (-e) (shift e (put ψ))) = sample e (shift e (put ψ)) by
    funext u
    simp [sample, shift], hs, ite_eq_left rfl]

theorem encoded_two_pair_action (g : ℝ) :
    liftOp (pairH g) (put (uniform 2)) = (-22 * g) • put (uniform 2) := by
  rw [liftOp, retract, uniform_action]
  funext r
  by_cases hr : syndrome r = 0
  · have hg : energy g 2 = -22 * g := by norm_num [energy]; ring
    simp [put, hr, hg]
  · simp [put, hr]


/-- Every real eigenvalue in a populated sector is bounded below by the
uniform-state energy. Take a largest absolute coefficient in that sector. -/
theorem energy_lower {g eVal : ℝ} (hg : 0 ≤ g) (ψ : Message → ℝ) (n : ℕ)
    (hne : ∃ u, (slots u).card = n ∧ ψ u ≠ 0)
    (hev : ∀ u, (slots u).card = n → pairH g ψ u = eVal * ψ u) :
    energy g n ≤ eVal := by
  let S := Finset.univ.filter fun u : Message => (slots u).card = n
  obtain ⟨v, hv, hv0⟩ := hne
  have hvm : v ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv⟩
  obtain ⟨u, hu, hm⟩ := Finset.exists_max_image S (fun w => |ψ w|) ⟨v, hvm⟩
  have hn : (slots u).card = n := (Finset.mem_filter.mp hu).2
  have hpos : 0 < |ψ u| := lt_of_lt_of_le (abs_pos.mpr hv0) (hm v hvm)
  have hsum : |∑ i ∈ slots u, ∑ j ∈ (slots u)ᶜ, ψ (hop u i j)| ≤
      ∑ _i ∈ slots u, ∑ _j ∈ (slots u)ᶜ, |ψ u| := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i hi => ?_)
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j hj => ?_)
    exact hm _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      (conserve hi (Finset.mem_compl.mp hj)).trans hn⟩)
  simp only [Finset.sum_const, nsmul_eq_mul, Finset.card_compl, Fintype.card_fin, hn] at hsum
  have hbound : |eVal| * |ψ u| ≤ (-energy g n) * |ψ u| := by
    rw [← abs_mul, ← hev u hn, pairH, abs_mul, abs_neg, abs_of_nonneg hg, hn]
    refine (mul_le_mul_of_nonneg_left ((abs_add_le _ _).trans
      (add_le_add (le_refl _) hsum)) hg).trans ?_
    rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg n), energy]
    exact le_of_eq (by ring)
  have hl := le_of_mul_le_mul_right hbound hpos
  linarith [neg_le_abs eVal]

theorem two_pair_ground (g : ℝ) (hg : 0 ≤ g) :
    (∃ u, uniform 2 u ≠ 0) ∧ pairH g (uniform 2) = (-22 * g) • uniform 2 ∧
    ∀ (ψ : Message → ℝ) (e : ℝ), (∃ u, (slots u).card = 2 ∧ ψ u ≠ 0) →
      (∀ u, (slots u).card = 2 → pairH g ψ u = e * ψ u) → -22 * g ≤ e := by
  have he : energy g 2 = -22 * g := by norm_num [energy]; ring
  refine ⟨⟨label {0, 1}, ?_⟩, by rw [uniform_action, he], ?_⟩
  · simp [uniform, slots_label]
  · intro ψ e hψ h
    rw [← he]
    exact energy_lower hg ψ 2 hψ h

end InfoGeometry.Nuclear.GolayPairTransfer
