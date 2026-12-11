/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import InfoGeometry.Combinatorics.ExtendedBinaryGolay
set_option autoImplicit false

/-!
# Exact weight enumerator for the concrete extended Golay encoder

This owner proves that the explicit `Fin 12 → F₂` encoder has weight enumerator
`1 + 759 X^8 + 2576 X^12 + 759 X^16 + X^24`, with no other weights.

Rather than brute-force enumerating all 4,096 messages in the kernel, the proof
derives the exact Pless second-moment identity algebraically from:
1. Self-duality of `codeSubmodule` (`codeSubmodule = dotBilin.orthogonal codeSubmodule`)
   and minimum distance `8 > 2`, which force every coordinate projection and every
   pair-of-coordinates projection on `Message` to be surjective over `F₂`;
2. Complement symmetry (`m ↦ m + reciprocalGeneratorMessage`), which maps
   `encode m ↦ encode m + 1` and pairs weights `k ↔ 24 - k`;
3. Four-divisibility (`four_dvd_hammingWeight_encode`) and `minimumWeight_encode_finite`.
-/

namespace InfoGeometry.Combinatorics.ExtendedBinaryGolay

/-- Hamming weight expressed using canonical residue values. -/
def computableWeight {n : ℕ} (w : Fin n → F₂) : ℕ :=
  (Finset.univ.filter fun i => (w i).val ≠ 0).card

theorem hammingWeight_eq_computableWeight {n : ℕ} (w : Fin n → F₂) :
    hammingWeight w = computableWeight w := by
  classical
  unfold hammingWeight computableWeight
  simp [ZMod.val_eq_zero]

/-- Number of twelve-bit messages whose concrete encoded word has weight `k`.
Because `encode` is injective, this is also the number of codewords of weight
`k` in the constructed code. -/
def encodedWeightCount (k : ℕ) : ℕ :=
  (Finset.univ.filter fun m : Message => computableWeight (encode m) = k).card

private theorem F₂_one_add_one : (1 : F₂) + 1 = 0 := by decide

private theorem F₂_eq_zero_or_one' (x : F₂) : x = 0 ∨ x = 1 := by
  have hx : x.val < 2 := x.val_lt
  rcases Nat.lt_succ_iff_lt_or_eq.mp hx with h0 | h1
  · exact Or.inl (ZMod.val_injective 2 (by simp [Nat.lt_one_iff.mp h0]))
  · exact Or.inr (ZMod.val_injective 2 (by exact h1))

private theorem card_message : Fintype.card Message = 4096 := by
  simp [Message, F₂]

private theorem codeSubmodule_eq_orthogonal :
    codeSubmodule = dotBilin.orthogonal codeSubmodule := by
  apply Submodule.eq_of_le_of_finrank_eq codeSubmodule_le_orthogonal
  rw [finrank_codeSubmodule, finrank_orthogonal_codeSubmodule]

private theorem dot_encode_eq_zero_of_orthogonal {x : Word24}
    (hx : ∀ m : Message, dot x (encode m) = 0) :
    x ∈ code := by
  have horth : x ∈ dotBilin.orthogonal codeSubmodule := by
    rw [LinearMap.BilinForm.mem_orthogonal_iff]
    intro v hv
    rcases (mem_code_iff_mem_codeSubmodule v).2 hv |> Finset.mem_image.mp with ⟨m, -, rfl⟩
    have hsymm : dot (encode m) x = dot x (encode m) := by
      simpa [dotBilin_apply] using dotBilin_isSymm.eq (encode m) x
    rw [dotBilin_apply, hsymm, hx m]
  rw [← codeSubmodule_eq_orthogonal] at horth
  exact (mem_code_iff_mem_codeSubmodule x).2 horth

private theorem exists_one_codeword :
    ∃ m₁ : Message, encode m₁ = (1 : Word24) := by
  rcases Finset.mem_image.mp one_mem_code with ⟨m₁, -, hm₁⟩
  exact ⟨m₁, hm₁⟩

private theorem encode_add_complement (m₁ m : Message) (hm₁ : encode m₁ = (1 : Word24)) :
    encode (m + m₁) = encode m + 1 := by
  rw [encode_add, hm₁]

private theorem computableWeight_add_one (w : Word24) :
    computableWeight (w + 1) = 24 - computableWeight w := by
  unfold computableWeight
  have hdisj :
      (Finset.univ.filter fun i : Fin 24 => ((w + 1) i).val ≠ 0) =
        (Finset.univ : Finset (Fin 24)) \ (Finset.univ.filter fun i : Fin 24 => (w i).val ≠ 0) := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_sdiff, Pi.add_apply,
      Pi.one_apply]
    rcases F₂_eq_zero_or_one' (w i) with h | h <;> simp [h, F₂_one_add_one]
  rw [hdisj, Finset.card_sdiff, Finset.inter_univ, Finset.card_fin]

private theorem encode_weights_restricted (m : Message) :
    hammingWeight (encode m) = 0 ∨
    hammingWeight (encode m) = 8 ∨
    hammingWeight (encode m) = 12 ∨
    hammingWeight (encode m) = 16 ∨
    hammingWeight (encode m) = 24 := by
  rcases exists_one_codeword with ⟨m₁, hm₁⟩
  by_cases hm0 : encode m = 0
  · left
    simp [hm0, hammingWeight]
  · by_cases hm1 : encode m = 1
    · right; right; right; right
      simp [hm1, hammingWeight]
    · have hge8 : 8 ≤ hammingWeight (encode m) := minimumWeight_encode_finite m hm0
      have hne0' : encode (m + m₁) ≠ 0 := by
        intro hz
        apply hm1
        have := congrArg (· + (1 : Word24)) hz
        rw [encode_add_complement m₁ m hm₁, add_assoc] at this
        have h11 : (1 : Word24) + 1 = 0 := by
          funext i
          exact F₂_one_add_one
        simpa [h11] using this
      have hge8' : 8 ≤ hammingWeight (encode (m + m₁)) :=
        minimumWeight_encode_finite (m + m₁) hne0'
      rw [hammingWeight_eq_computableWeight, encode_add_complement m₁ m hm₁,
        computableWeight_add_one, ← hammingWeight_eq_computableWeight] at hge8'
      have h4 : 4 ∣ hammingWeight (encode m) := four_dvd_hammingWeight_encode m
      rcases h4 with ⟨k, hk⟩
      have hle24 : hammingWeight (encode m) ≤ 24 := by
        simpa [hammingWeight] using Finset.card_le_univ (Finset.univ.filter fun i : Fin 24 => encode m i ≠ 0)
      omega

private theorem card_single_coord_eq_one (i : Fin 24) :
    (Finset.univ.filter fun m : Message => encode m i = 1).card = 2048 := by
  let e : Fin 24 → Word24 := fun k => Pi.single k 1
  have hex : ∃ m₀ : Message, encode m₀ i = 1 := by
    by_contra hnone
    push_neg at hnone
    have hdot : ∀ m : Message, dot (e i) (encode m) = 0 := by
      intro m
      simp only [dot, e]
      rw [Finset.sum_eq_single i]
      · simp only [Pi.single_eq_same, one_mul]
        rcases F₂_eq_zero_or_one' (encode m i) with hz | ho
        · exact hz
        · exact absurd ho (hnone m)
      · intro b _ hb
        simp [Pi.single_eq_of_ne hb]
      · simp
    have hmem : e i ∈ code := dot_encode_eq_zero_of_orthogonal hdot
    have hwt : hammingWeight (e i) = 1 := by
      have : (Finset.univ.filter fun k : Fin 24 => e i k ≠ 0) = {i} := by
        ext k
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton, e]
        by_cases hk : k = i <;> simp [hk]
      simp [hammingWeight, this]
    have hne0 : e i ≠ 0 := by
      intro h0
      have := congrFun h0 i
      simp [e] at this
    have h8 := minimumWeight_eq_eight_finite.1 (e i) hmem hne0
    omega
  rcases hex with ⟨m₀, hm₀⟩
  let S₀ : Finset Message := Finset.univ.filter fun m : Message => encode m i = 0
  let S₁ : Finset Message := Finset.univ.filter fun m : Message => encode m i = 1
  have hpart : S₀ ∪ S₁ = Finset.univ := by
    ext m
    simp only [S₀, S₁, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
    exact F₂_eq_zero_or_one' (encode m i)
  have hdisj : Disjoint S₀ S₁ := by
    rw [Finset.disjoint_left]
    intro m hm0 hm1
    simp only [S₀, S₁, Finset.mem_filter, Finset.mem_univ, true_and] at hm0 hm1
    rw [hm0] at hm1
    exact zero_ne_one hm1
  have heq : S₀.card = S₁.card := by
    refine Finset.card_bij (fun m _ => m + m₀) ?_ ?_ ?_
    · intro m hm
      simp only [S₀, S₁, Finset.mem_filter, Finset.mem_univ, true_and] at hm ⊢
      rw [encode_add, Pi.add_apply, hm, hm₀, zero_add]
    · intro a _ b _ hab
      exact add_right_cancel hab
    · intro b hb
      refine ⟨b + m₀, ?_, ?_⟩
      · simp only [S₀, S₁, Finset.mem_filter, Finset.mem_univ, true_and] at hb ⊢
        rw [encode_add, Pi.add_apply, hb, hm₀]
        decide
      · rw [add_assoc]
        have h2 : m₀ + m₀ = 0 := by
          funext k
          rcases F₂_eq_zero_or_one' (m₀ k) with h | h <;> simp [Pi.add_apply, h] <;> decide
        rw [h2, add_zero]
  have hsum : S₀.card + S₁.card = 4096 := by
    rw [← Finset.card_union_of_disjoint hdisj, hpart, Finset.card_univ, card_message]
  change S₁.card = 2048
  omega

private theorem card_pair_coord_eq_one {i j : Fin 24} (hij : i ≠ j) :
    (Finset.univ.filter fun m : Message => encode m i = 1 ∧ encode m j = 1).card = 1024 := by
  have hex_diff : ∃ m_d : Message, encode m_d i ≠ encode m_d j := by
    by_contra hsame
    push_neg at hsame
    let eij : Word24 := Pi.single i 1 + Pi.single j 1
    have hdot : ∀ m : Message, dot eij (encode m) = 0 := by
      intro m
      simp only [dot, eij, Pi.add_apply, add_mul, Finset.sum_add_distrib]
      have hi : (∑ k : Fin 24, Pi.single (M := fun _ => F₂) i 1 k * encode m k) = encode m i := by
        rw [Finset.sum_eq_single i]
        · simp
        · intro b _ hb; simp [Pi.single_eq_of_ne hb]
        · simp
      have hj : (∑ k : Fin 24, Pi.single (M := fun _ => F₂) j 1 k * encode m k) = encode m j := by
        rw [Finset.sum_eq_single j]
        · simp
        · intro b _ hb; simp [Pi.single_eq_of_ne hb]
        · simp
      rw [hi, hj, hsame m]
      rcases F₂_eq_zero_or_one' (encode m j) with h | h <;> simp [h] <;> decide
    have hmem : eij ∈ code := dot_encode_eq_zero_of_orthogonal hdot
    have hne0 : eij ≠ 0 := by
      intro h0
      have hval := congrFun h0 i
      simp [eij, hij] at hval
    have hwt : hammingWeight eij = 2 := by
      have hs : (Finset.univ.filter fun k : Fin 24 => eij k ≠ 0) = {i, j} := by
        ext k
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
          Finset.mem_singleton, eij, Pi.add_apply]
        by_cases hki : k = i
        · subst k; simp [hij]
        · by_cases hkj : k = j
          · subst k; simp [Ne.symm hij]
          · simp [hki, hkj]
      rw [hammingWeight, hs, Finset.card_pair hij]
    have h8 := minimumWeight_eq_eight_finite.1 eij hmem hne0
    omega
  rcases exists_one_codeword with ⟨m₁, hm₁⟩
  rcases hex_diff with ⟨m_d, hmd⟩
  have h10 : ∃ m10 : Message, encode m10 i = 1 ∧ encode m10 j = 0 := by
    rcases F₂_eq_zero_or_one' (encode m_d i) with hdi | hdi <;>
      rcases F₂_eq_zero_or_one' (encode m_d j) with hdj | hdj
    · exact absurd (hdi.trans hdj.symm) hmd
    · refine ⟨m_d + m₁, ?_, ?_⟩
      · simp [encode_add_complement m₁ m_d hm₁, hdi]
      · simp [encode_add_complement m₁ m_d hm₁, hdj]; decide
    · exact ⟨m_d, hdi, hdj⟩
    · exact absurd (hdi.trans hdj.symm) hmd
  rcases h10 with ⟨m10, hm10i, hm10j⟩
  have h01 : ∃ m01 : Message, encode m01 i = 0 ∧ encode m01 j = 1 := by
    refine ⟨m10 + m₁, ?_, ?_⟩
    · simp [encode_add_complement m₁ m10 hm₁, hm10i]; decide
    · simp [encode_add_complement m₁ m10 hm₁, hm10j]
  rcases h01 with ⟨m01, hm01i, hm01j⟩
  have hm1i : encode m₁ i = 1 := by simp [hm₁]
  have hm1j : encode m₁ j = 1 := by simp [hm₁]
  let F (a b : F₂) : Finset Message :=
    Finset.univ.filter fun m : Message => encode m i = a ∧ encode m j = b
  have hbij : ∀ a b : F₂, (F 0 0).card = (F a b).card := by
    intro a b
    rcases F₂_eq_zero_or_one' a with rfl | rfl <;> rcases F₂_eq_zero_or_one' b with rfl | rfl
    · rfl
    · refine Finset.card_bij (fun m _ => m + m01) ?_ (fun _ _ _ _ h => add_right_cancel h) ?_
      · intro m hm
        simp only [F, Finset.mem_filter, Finset.mem_univ, true_and] at hm ⊢
        simp [encode_add, hm.1, hm.2, hm01i, hm01j]
      · intro m hm
        refine ⟨m + m01, ?_, ?_⟩
        · simp only [F, Finset.mem_filter, Finset.mem_univ, true_and] at hm ⊢
          simp [encode_add, hm.1, hm.2, hm01i, hm01j]; decide
        · rw [add_assoc]
          have h2 : m01 + m01 = 0 := by
            funext k; rcases F₂_eq_zero_or_one' (m01 k) with h | h <;> simp [Pi.add_apply, h] <;> decide
          rw [h2, add_zero]
    · refine Finset.card_bij (fun m _ => m + m10) ?_ (fun _ _ _ _ h => add_right_cancel h) ?_
      · intro m hm
        simp only [F, Finset.mem_filter, Finset.mem_univ, true_and] at hm ⊢
        simp [encode_add, hm.1, hm.2, hm10i, hm10j]
      · intro m hm
        refine ⟨m + m10, ?_, ?_⟩
        · simp only [F, Finset.mem_filter, Finset.mem_univ, true_and] at hm ⊢
          simp [encode_add, hm.1, hm.2, hm10i, hm10j]; decide
        · rw [add_assoc]
          have h2 : m10 + m10 = 0 := by
            funext k; rcases F₂_eq_zero_or_one' (m10 k) with h | h <;> simp [Pi.add_apply, h] <;> decide
          rw [h2, add_zero]
    · refine Finset.card_bij (fun m _ => m + m₁) ?_ (fun _ _ _ _ h => add_right_cancel h) ?_
      · intro m hm
        simp only [F, Finset.mem_filter, Finset.mem_univ, true_and] at hm ⊢
        simp [encode_add, hm.1, hm.2, hm1i, hm1j]
      · intro m hm
        refine ⟨m + m₁, ?_, ?_⟩
        · simp only [F, Finset.mem_filter, Finset.mem_univ, true_and] at hm ⊢
          simp [encode_add, hm.1, hm.2, hm1i, hm1j]; decide
        · rw [add_assoc]
          have h2 : m₁ + m₁ = 0 := by
            funext k; rcases F₂_eq_zero_or_one' (m₁ k) with h | h <;> simp [Pi.add_apply, h] <;> decide
          rw [h2, add_zero]
  have hsum : (F 0 0).card + (F 0 1).card + (F 1 0).card + (F 1 1).card = 4096 := by
    have hsplit : (Finset.univ : Finset Message) = (F 0 0 ∪ F 0 1) ∪ (F 1 0 ∪ F 1 1) := by
      ext m
      simp only [F, Finset.mem_univ, Finset.mem_union, Finset.mem_filter, true_and, true_iff]
      rcases F₂_eq_zero_or_one' (encode m i) with hi | hi <;>
        rcases F₂_eq_zero_or_one' (encode m j) with hj | hj <;>
        simp [hi, hj]
    have hd0 : Disjoint (F 0 0) (F 0 1) := Finset.disjoint_left.mpr fun m hm0 hm1 => by
      simp only [F, Finset.mem_filter] at hm0 hm1; rw [hm0.2.2] at hm1; exact zero_ne_one hm1.2.2
    have hd1 : Disjoint (F 1 0) (F 1 1) := Finset.disjoint_left.mpr fun m hm0 hm1 => by
      simp only [F, Finset.mem_filter] at hm0 hm1; rw [hm0.2.2] at hm1; exact zero_ne_one hm1.2.2
    have hd01 : Disjoint (F 0 0 ∪ F 0 1) (F 1 0 ∪ F 1 1) :=
      Finset.disjoint_left.mpr fun m hm0 hm1 => by
        simp only [F, Finset.mem_union, Finset.mem_filter] at hm0 hm1
        rcases hm0 with h | h <;> rcases hm1 with h' | h' <;>
          exact zero_ne_one (h.2.1.symm.trans h'.2.1)
    have hcard := congrArg Finset.card hsplit
    rw [Finset.card_univ, card_message, Finset.card_union_of_disjoint hd01,
      Finset.card_union_of_disjoint hd0, Finset.card_union_of_disjoint hd1] at hcard
    omega
  have h01' := (hbij 0 1).symm
  have h10' := (hbij 1 0).symm
  have h11' := (hbij 1 1).symm
  change (F 1 1).card = 1024
  omega

private theorem sum_sq_computableWeight :
    ∑ m : Message, (computableWeight (encode m)) ^ 2 = 614400 := by
  have hwt : ∀ m : Message,
      computableWeight (encode m) =
        ∑ i : Fin 24, if encode m i = 1 then (1 : ℕ) else 0 := by
    intro m
    unfold computableWeight
    rw [Finset.card_filter]
    refine Finset.sum_congr rfl fun i _ => ?_
    rcases F₂_eq_zero_or_one' (encode m i) with h | h
    · simp [h]
    · simp [h]
  simp_rw [hwt, sq, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  trans ∑ i : Fin 24, ∑ j : Fin 24, ∑ m : Message,
      (if encode m i = 1 then 1 else 0) * (if encode m j = 1 then 1 else 0)
  · exact Finset.sum_congr rfl fun i _ => Finset.sum_comm
  calc
    ∑ i : Fin 24, ∑ j : Fin 24, ∑ m : Message,
        (if encode m i = 1 then 1 else 0) * (if encode m j = 1 then 1 else 0)
        = ∑ i : Fin 24, ∑ j : Fin 24,
            if i = j then 2048 else 1024 := by
          refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
          by_cases hij : i = j
          · subst hij
            simp only [ite_true]
            have hsimp : (∑ m : Message, (if encode m i = 1 then 1 else 0) *
                (if encode m i = 1 then 1 else 0)) =
                (Finset.univ.filter fun m : Message => encode m i = 1).card := by
              rw [Finset.card_filter]
              refine Finset.sum_congr rfl fun m _ => ?_
              split_ifs <;> simp
            rw [hsimp, card_single_coord_eq_one i]
          · simp only [hij, ite_false]
            have hsimp : (∑ m : Message, (if encode m i = 1 then 1 else 0) *
                (if encode m j = 1 then 1 else 0)) =
                (Finset.univ.filter fun m : Message => encode m i = 1 ∧ encode m j = 1).card := by
              rw [Finset.card_filter]
              refine Finset.sum_congr rfl fun m _ => ?_
              by_cases hi : encode m i = 1 <;> by_cases hj : encode m j = 1 <;> simp [hi, hj]
            rw [hsimp, card_pair_coord_eq_one hij]
    _ = ∑ _i : Fin 24, (2048 + 23 * 1024) := by
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
          have hii : (if i = i then (2048 : ℕ) else 1024) = 2048 := by simp
          have hrest : (∑ j ∈ Finset.univ.erase i, if i = j then (2048 : ℕ) else 1024) =
              ∑ _j ∈ Finset.univ.erase i, (1024 : ℕ) := by
            refine Finset.sum_congr rfl fun j hj => ?_
            have hne : i ≠ j := (Finset.ne_of_mem_erase hj).symm
            simp [hne]
          rw [hii, hrest, Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ i),
            Finset.card_fin, smul_eq_mul]
    _ = 614400 := by
          simp only [Finset.sum_const, Finset.card_fin, smul_eq_mul]

private theorem encodedWeightCount_zero : encodedWeightCount 0 = 1 := by
  have hs : (Finset.univ.filter fun m : Message => computableWeight (encode m) = 0) = {0} := by
    ext m
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
    rw [← hammingWeight_eq_computableWeight]
    constructor
    · intro hwt
      by_contra hne
      have henc : encode m ≠ 0 := fun h => hne (encode_injective (h.trans encode_zero.symm))
      have := minimumWeight_encode_finite m henc
      omega
    · intro hm
      subst hm
      simp [encode_zero, hammingWeight]
  rw [encodedWeightCount, hs, Finset.card_singleton]

private theorem encodedWeightCount_complement (k : ℕ) (hk : k ≤ 24) :
    encodedWeightCount (24 - k) = encodedWeightCount k := by
  rcases exists_one_codeword with ⟨m₁, hm₁⟩
  unfold encodedWeightCount
  refine Finset.card_bij (fun m _ => m + m₁) ?_ (fun _ _ _ _ h => add_right_cancel h) ?_
  · intro m hm
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hm ⊢
    rw [encode_add_complement m₁ m hm₁, computableWeight_add_one, hm]
    exact Nat.sub_sub_self hk
  · intro m hm
    refine ⟨m + m₁, ?_, ?_⟩
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hm ⊢
      rw [encode_add_complement m₁ m hm₁, computableWeight_add_one, hm]
    · rw [add_assoc]
      have h2 : m₁ + m₁ = 0 := by
        funext i; rcases F₂_eq_zero_or_one' (m₁ i) with h | h <;> simp [Pi.add_apply, h, F₂_one_add_one]
      rw [h2, add_zero]

private def wtInd (k : ℕ) (m : Message) : ℕ :=
  if computableWeight (encode m) = k then 1 else 0

private theorem encodedWeightCount_eq_sum_wtInd (k : ℕ) :
    encodedWeightCount k = ∑ m : Message, wtInd k m := by
  rw [encodedWeightCount, Finset.card_filter]
  refine Finset.sum_congr rfl fun m _ => ?_
  by_cases hm : computableWeight (encode m) = k <;> simp [wtInd, hm]

private theorem card_eq_sum_wtInd (s : Finset Message) :
    s.card =
      (∑ m ∈ s, wtInd 0 m) + (∑ m ∈ s, wtInd 8 m) + (∑ m ∈ s, wtInd 12 m) +
        (∑ m ∈ s, wtInd 16 m) + (∑ m ∈ s, wtInd 24 m) := by
  rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib,
    ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  rw [Finset.card_eq_sum_ones]
  refine Finset.sum_congr rfl fun m _ => ?_
  have hw := encode_weights_restricted m
  rw [hammingWeight_eq_computableWeight] at hw
  rcases hw with h | h | h | h | h <;> simp [wtInd, h]

private theorem sum_sq_eq_weighted_wtInd (s : Finset Message) :
    (∑ m ∈ s, (computableWeight (encode m)) ^ 2) =
      64 * (∑ m ∈ s, wtInd 8 m) + 144 * (∑ m ∈ s, wtInd 12 m) +
        256 * (∑ m ∈ s, wtInd 16 m) + 576 * (∑ m ∈ s, wtInd 24 m) := by
  rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
  rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun m _ => ?_
  have hw := encode_weights_restricted m
  rw [hammingWeight_eq_computableWeight] at hw
  rcases hw with h | h | h | h | h <;> simp [wtInd, h]

private theorem encodedWeightCount_sum_eq_4096 :
    4096 = encodedWeightCount 0 + encodedWeightCount 8 + encodedWeightCount 12 +
      encodedWeightCount 16 + encodedWeightCount 24 := by
  have h := card_eq_sum_wtInd Finset.univ
  rw [Finset.card_univ, card_message] at h
  rw [encodedWeightCount_eq_sum_wtInd 0, encodedWeightCount_eq_sum_wtInd 8,
    encodedWeightCount_eq_sum_wtInd 12, encodedWeightCount_eq_sum_wtInd 16,
    encodedWeightCount_eq_sum_wtInd 24]
  exact h

private theorem encodedWeightCount_sq_sum_eq_614400 :
    614400 =
      64 * encodedWeightCount 8 + 144 * encodedWeightCount 12 +
        256 * encodedWeightCount 16 + 576 * encodedWeightCount 24 := by
  have h := sum_sq_eq_weighted_wtInd Finset.univ
  rw [sum_sq_computableWeight] at h
  rw [encodedWeightCount_eq_sum_wtInd 8, encodedWeightCount_eq_sum_wtInd 12,
    encodedWeightCount_eq_sum_wtInd 16, encodedWeightCount_eq_sum_wtInd 24]
  exact h

/-- The concrete extended binary Golay encoder has weight enumerator
`1 + 759 X^8 + 2576 X^12 + 759 X^16 + X^24`, with no other weights.
The proof uses Pless second-moment linearity over the self-dual Golay code. -/
theorem encoded_weight_data :
    encodedWeightCount 0 = 1 ∧
    encodedWeightCount 8 = 759 ∧
    encodedWeightCount 12 = 2576 ∧
    encodedWeightCount 16 = 759 ∧
    encodedWeightCount 24 = 1 ∧
    (∀ m : Message,
      hammingWeight (encode m) = 0 ∨
      hammingWeight (encode m) = 8 ∨
      hammingWeight (encode m) = 12 ∨
      hammingWeight (encode m) = 16 ∨
      hammingWeight (encode m) = 24) := by
  have h0 : encodedWeightCount 0 = 1 := encodedWeightCount_zero
  have h24 : encodedWeightCount 24 = 1 :=
    (encodedWeightCount_complement 0 (by omega)).trans h0
  have h16_eq_8 : encodedWeightCount 16 = encodedWeightCount 8 :=
    encodedWeightCount_complement 8 (by omega)
  have hcard_part' := encodedWeightCount_sum_eq_4096
  have hsq_part := encodedWeightCount_sq_sum_eq_614400
  have h8 : encodedWeightCount 8 = 759 := by omega
  have h12 : encodedWeightCount 12 = 2576 := by omega
  have h16 : encodedWeightCount 16 = 759 := by omega
  exact ⟨h0, h8, h12, h16, h24, encode_weights_restricted⟩

/-- The actual weight-eight words emitted by the concrete encoder. -/
def encodedWeightEightWords : Finset Word24 :=
  (Finset.univ.filter fun m : Message => computableWeight (encode m) = 8).image encode

/-- Exactly 759 distinct codewords of weight eight occur in the explicit code. -/
theorem encodedWeightEightWords_card : encodedWeightEightWords.card = 759 := by
  rw [encodedWeightEightWords, Finset.card_image_of_injective _ encode_injective]
  exact encoded_weight_data.2.1

/-- Every member of the finite weight-eight set is a genuine encoded codeword. -/
theorem encodedWeightEightWords_mem (w : Word24) (hw : w ∈ encodedWeightEightWords) :
    w ∈ code ∧ hammingWeight w = 8 := by
  rcases Finset.mem_image.mp hw with ⟨m, hm, rfl⟩
  refine ⟨Finset.mem_image.mpr ⟨m, Finset.mem_univ _, rfl⟩, ?_⟩
  rw [hammingWeight_eq_computableWeight]
  exact (Finset.mem_filter.mp hm).2

end InfoGeometry.Combinatorics.ExtendedBinaryGolay
