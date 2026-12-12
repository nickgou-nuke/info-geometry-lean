/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import InfoGeometry.Combinatorics.LeechLattice
import InfoGeometry.Combinatorics.LeechEvenIntegral
import InfoGeometry.Canonical.LatticeChannel
import InfoGeometry.Physics.NuclearGe64JUN45CARHamiltonian
import InfoGeometry.Nuclear.PairContactOperator
import Mathlib.Tactic

set_option autoImplicit false

/-!
# Occupation Leech-Lattice Contact Geometry, Golay Syndrome Recovery, and ⁶⁴Ge Truncation

This module formalizes the geometric embedding of pair-occupation configurations into the
`1 / √8`-scaled Leech lattice numerator `LeechLattice.numerator`:
1. **Occupation Leech Coordinates (`occInt`, `occVec`)**:
   - `occInt S ∈ LeechLattice.numerator ↔ Even S.card`.
   - `occVec S i = √2` if `i ∈ S` else `0`.
   - Exact metric `‖v_S - v_T‖² = 2 |S Δ T|` and `‖v_S - v_T‖² = 4 ↔` single pair transfer
     when `|S| = |T|`.
   - Gram identity `pairingHamiltonian Ω 2 G S T = -(G / 2) ⟨v_S, v_T⟩` for `Ω ≤ 24`.
2. **Golay-Protected Gram Recovery**:
   - Injective encoding `PairConfig 12 2 ↪ ExtendedBinaryGolay.Message` and exact recovery of
     `pairingHamiltonian 12 2 G u v` through `LatticeChannel.boundedSyndromeDecode` under up to
     `3` arbitrary bit-flip errors per codeword.
3. **⁶⁴Ge Reduced Model (`⁵⁶Ni` Core, Reusing JUN45 Subshell Capacities)**:
   - Reuses `JUN45Subshell` and `jun45_species_capacity` (`22` modes → `11` orbital doublets).
   - Cartesian product `J(11, 2) □ J(11, 2)` (`3,025` states, `54,450` edges, `4,573,800` pairs),
     independent-species Hamiltonian `H_p ⊗ I + I ⊗ H_n = -G (4I + A_□)`, uniform ground energy
     `-20 (G_p + G_n)`, and exact Leech contact characterization `‖v - w‖² = 4 ↔ ge64Adj = 1`.
-/

noncomputable section

namespace InfoGeometry.Nuclear.PairContactLeechGeometry

open scoped BigOperators Matrix
open InfoGeometry.Combinatorics.ExtendedBinaryGolay
open InfoGeometry.Combinatorics.GolayConstructionA
open InfoGeometry.Combinatorics.LeechLattice
open InfoGeometry.Combinatorics.LeechEvenIntegral
open InfoGeometry.Canonical.LatticeChannel
open InfoGeometry.Physics.NuclearGe64JUN45CARHamiltonian
open InfoGeometry.Nuclear.PairContactOperator

/-! ## 1. Occupation Leech Coordinates & Gram Identity -/

section OccupationLeech

/-- Integral Leech-numerator representative `4 · 1_S` for a subset `S ⊆ Fin 24`. -/
def occInt (S : Finset (Fin 24)) : IntegerWord24 :=
  fun i => if i ∈ S then 4 else 0

/-- Scaled real realization `v_S = (4 / √8) · 1_S` in `ℝ²⁴`. -/
def occVec (S : Finset (Fin 24)) : Fin 24 → ℝ :=
  scaledRealization (occInt S)

/-- `occInt S ∈ LeechLattice.numerator` if and only if `S` has even cardinality. -/
theorem occInt_mem_numerator_iff_even (S : Finset (Fin 24)) :
    occInt S ∈ numerator ↔ Even S.card := by
  constructor
  · intro hmem
    rcases hmem with ⟨c, _, z, hz, heq⟩ | ⟨c, _, z, _, heq⟩
    · have hc0 : c = 0 := by
        ext i
        have hi := congrFun heq i
        change (if i ∈ S then (4 : ℤ) else 0) = 2 * wordLift c i + 4 * z i at hi
        have h4 : (4 : ℤ) ∣ 2 * wordLift c i := by
          by_cases h : i ∈ S <;> simp only [h, ↓reduceIte] at hi
          · exact ⟨1 - z i, by linarith⟩
          · exact ⟨-z i, by linarith⟩
        have hbit : ∀ x : F₂, x = 0 ∨ x = 1 := by decide
        rcases hbit (c i) with h0 | h1
        · exact h0
        · exfalso
          simp [wordLift, bitLift, h1] at h4
      have hz_eq : z = fun i => if i ∈ S then 1 else 0 := by
        ext i
        have hi := congrFun heq i
        change (if i ∈ S then (4 : ℤ) else 0) = 2 * wordLift c i + 4 * z i at hi
        rw [hc0, wordLift_zero] at hi
        by_cases h : i ∈ S <;> simp only [h, ↓reduceIte, Pi.zero_apply, mul_zero, zero_add] at hi ⊢ <;> omega
      have hsum : coordinateSum z = (S.card : ℤ) := by
        rw [hz_eq, coordinateSum]
        simp
      rw [hsum] at hz
      rcases hz with ⟨k, hk⟩
      exact ⟨k.toNat, by omega⟩
    · exfalso
      have h0 := congrFun heq 0
      have hodd := oddNumerator_coordinate_odd c z 0
      rw [← h0] at hodd
      by_cases h : (0 : Fin 24) ∈ S <;> simp [occInt, h] at hodd
      rcases hodd with ⟨k, hk⟩; omega
  · intro hEven
    let z : IntegerWord24 := fun i => if i ∈ S then 1 else 0
    have hz : Even (coordinateSum z) := by
      have hsum : coordinateSum z = (S.card : ℤ) := by
        simp [z, coordinateSum]
      rw [hsum]
      rcases hEven with ⟨k, hk⟩
      exact ⟨k, by omega⟩
    have heq : occInt S = evenNumerator 0 z := by
      ext i
      by_cases h : i ∈ S <;> simp [occInt, evenNumerator, z, wordLift_zero, h]
    rw [heq]
    exact Or.inl ⟨0, codeSubmodule.zero_mem, z, hz, rfl⟩

private lemma four_div_sqrt_eight_eq_sqrt_two : (4 : ℝ) / Real.sqrt 8 = Real.sqrt 2 := by
  have h8 : Real.sqrt 8 = 2 * Real.sqrt 2 := by
    have h2 : (0 : ℝ) ≤ 2 := by norm_num
    rw [show (8 : ℝ) = 2 ^ 2 * 2 by norm_num, Real.sqrt_mul (sq_nonneg 2), Real.sqrt_sq h2]
  rw [h8]
  have hpos : Real.sqrt 2 ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr (by norm_num))
  field_simp [hpos]
  norm_num

/-- Coordinate formula: `occVec S i = √2` if `i ∈ S` else `0`. -/
theorem occVec_apply (S : Finset (Fin 24)) (i : Fin 24) :
    occVec S i = if i ∈ S then Real.sqrt 2 else 0 := by
  unfold occVec scaledRealization occInt
  by_cases h : i ∈ S <;> simp [h, four_div_sqrt_eight_eq_sqrt_two]

/-- Exact Hamming-metric identity: `‖v_S - v_T‖² = 2 |S Δ T|`. -/
theorem occ_distSq_symmDiff (S T : Finset (Fin 24)) :
    ∑ i : Fin 24, (occVec S i - occVec T i) ^ 2 = 2 * ((symmDiff S T).card : ℝ) := by
  have hpt : ∀ i : Fin 24,
      (occVec S i - occVec T i) ^ 2 = if i ∈ symmDiff S T then (2 : ℝ) else 0 := by
    intro i
    rw [occVec_apply, occVec_apply]
    by_cases hS : i ∈ S <;> by_cases hT : i ∈ T <;>
      simp [Finset.mem_symmDiff, hS, hT, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  simp_rw [hpt, Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, nsmul_eq_mul]
  ring

/-- For equal-cardinality configurations, squared Leech distance `4` characterizes exact
single-pair transfer (`|S \ T| = 1 ∧ |T \ S| = 1`). -/
theorem occ_distSq_four_iff_transfer (S T : Finset (Fin 24)) (hcard : S.card = T.card) :
    ∑ i : Fin 24, (occVec S i - occVec T i) ^ 2 = 4 ↔
      (S \ T).card = 1 ∧ (T \ S).card = 1 := by
  rw [occ_distSq_symmDiff]
  have hdisj : Disjoint (S \ T) (T \ S) :=
    Finset.disjoint_left.mpr fun _ h1 h2 => (Finset.mem_sdiff.mp h1).2 (Finset.mem_sdiff.mp h2).1
  have hsymm : symmDiff S T = (S \ T) ∪ (T \ S) := rfl
  have hcard_symm : (symmDiff S T).card = (S \ T).card + (T \ S).card := by
    rw [hsymm, Finset.card_union_of_disjoint hdisj]
  have hs1 := Finset.card_sdiff_add_card_inter S T
  have hs2 := Finset.card_sdiff_add_card_inter T S
  rw [Finset.inter_comm T S] at hs2
  have hdiff_eq : (S \ T).card = (T \ S).card := by omega
  constructor
  · intro h4
    have h2 : (symmDiff S T).card = 2 := by
      have hR : ((symmDiff S T).card : ℝ) = 2 := by linarith
      exact_mod_cast hR
    omega
  · rintro ⟨h1, h2⟩
    have hsum : (symmDiff S T).card = 2 := by omega
    rw [hsum]
    norm_num

/-- Inner-product overlap formula: `⟨v_S, v_T⟩ = 2 |S ∩ T|`. -/
theorem occ_inner_inter (S T : Finset (Fin 24)) :
    ∑ i : Fin 24, occVec S i * occVec T i = 2 * ((S ∩ T).card : ℝ) := by
  have hpt : ∀ i : Fin 24,
      occVec S i * occVec T i = if i ∈ S ∩ T then (2 : ℝ) else 0 := by
    intro i
    rw [occVec_apply, occVec_apply]
    by_cases hS : i ∈ S <;> by_cases hT : i ∈ T <;>
      simp [hS, hT, Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  simp_rw [hpt, Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, nsmul_eq_mul]
  ring

/-- Canonical zero-padded embedding of `Finset (Fin Ω)` into `Finset (Fin 24)` for `Ω ≤ 24`. -/
def embed24 {Ω : ℕ} (hΩ : Ω ≤ 24) (S : Finset (Fin Ω)) : Finset (Fin 24) :=
  S.map (Fin.castLEEmb hΩ)

theorem embed24_inter_card {Ω : ℕ} (hΩ : Ω ≤ 24) (S T : Finset (Fin Ω)) :
    (embed24 hΩ S ∩ embed24 hΩ T).card = (S ∩ T).card := by
  unfold embed24
  rw [← Finset.map_inter, Finset.card_map]

/-- Exact Gram identity for the two-pair nuclear pairing Hamiltonian (`Ω ≤ 24`):
`H_{ST} = -(G / 2) ⟨v_S, v_T⟩`. -/
theorem pairingHamiltonian_eq_neg_half_occ_inner {Ω : ℕ} (hΩ : Ω ≤ 24) (G : ℝ)
    (S T : PairConfig Ω 2) :
    pairingHamiltonian Ω 2 G S T =
      -(G / 2) * ∑ i : Fin 24, occVec (embed24 hΩ S.1) i * occVec (embed24 hΩ T.1) i := by
  rw [occ_inner_inter, embed24_inter_card]
  have hgram := congrArg (fun M : Matrix (PairConfig Ω 2) (PairConfig Ω 2) ℝ => M S T)
    (pairingHamiltonian_twoPair_eq_neg_gram Ω G)
  have hinc : ((incidenceMatrix Ω)ᵀ * incidenceMatrix Ω) S T = ((S.1 ∩ T.1).card : ℝ) := by
    simp only [Matrix.mul_apply, Matrix.transpose_apply, incidenceMatrix]
    have hpt : ∀ i : Fin Ω,
        (if i ∈ S.1 then (1 : ℝ) else 0) * (if i ∈ T.1 then (1 : ℝ) else 0) =
          if i ∈ S.1 ∩ T.1 then 1 else 0 := by
      intro i
      by_cases hiS : i ∈ S.1 <;> by_cases hiT : i ∈ T.1 <;> simp [hiS, hiT]
    simp_rw [hpt, Finset.sum_boole]
    rw [Finset.filter_mem_eq_inter, Finset.univ_inter]
  rw [Matrix.smul_apply, hinc, smul_eq_mul] at hgram
  rw [hgram]
  ring

end OccupationLeech

/-! ## 2. Golay-Protected Gram Recovery -/

section GolayProtectedRecovery

/-- Explicit injective embedding of `PairConfig 12 2` (66 states) into 12-bit Golay messages
via indicator vectors. -/
def PairConfig12_2_toMessage : PairConfig 12 2 ↪ Message where
  toFun S := fun i => if i ∈ S.1 then 1 else 0
  inj' S T h := by
    apply PairConfig.ext
    ext i
    have hi := congrFun h i
    by_cases hS : i ∈ S.1 <;> by_cases hT : i ∈ T.1 <;> simp [hS, hT] at hi ⊢

/-- Decode two 24-bit words through `LatticeChannel.boundedSyndromeDecode`, invert
`PairConfig12_2_toMessage`, and evaluate `-(G / 2) ⟨v_u, v_v⟩`. -/
def recoveredPairingEntry (G : ℝ) (w₁ w₂ : Word24) : Option ℝ :=
  match boundedSyndromeDecode w₁, boundedSyndromeDecode w₂ with
  | some m₁, some m₂ =>
      let findCfg := fun m : Message =>
        Finset.univ.filter (fun u : PairConfig 12 2 => PairConfig12_2_toMessage u = m)
      if h₁ : (findCfg m₁).Nonempty then
        if h₂ : (findCfg m₂).Nonempty then
          let u := h₁.choose
          let v := h₂.choose
          some (-(G / 2) * ∑ i : Fin 24,
            occVec (embed24 (by decide : 12 ≤ 24) u.1) i *
              occVec (embed24 (by decide : 12 ≤ 24) v.1) i)
        else none
      else none
  | _, _ => none

/-- Exact error-corrected Gram recovery of `pairingHamiltonian 12 2 G u v` under up to `3`
arbitrary bit-flip errors per codeword. -/
theorem recoveredPairingEntry_correct (G : ℝ) (u v : PairConfig 12 2)
    (e₁ e₂ : Word24) (he₁ : hammingWeight e₁ ≤ 3) (he₂ : hammingWeight e₂ ≤ 3) :
    recoveredPairingEntry G (encode (PairConfig12_2_toMessage u) + e₁)
        (encode (PairConfig12_2_toMessage v) + e₂) =
      some (pairingHamiltonian 12 2 G u v) := by
  unfold recoveredPairingEntry
  rw [boundedSyndromeDecode_correct (PairConfig12_2_toMessage u) e₁ he₁,
    boundedSyndromeDecode_correct (PairConfig12_2_toMessage v) e₂ he₂]
  dsimp only
  have hu_mem : u ∈ Finset.univ.filter
      (fun x : PairConfig 12 2 => PairConfig12_2_toMessage x = PairConfig12_2_toMessage u) :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩
  have hv_mem : v ∈ Finset.univ.filter
      (fun x : PairConfig 12 2 => PairConfig12_2_toMessage x = PairConfig12_2_toMessage v) :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩
  have h1 : (Finset.univ.filter (fun x : PairConfig 12 2 =>
      PairConfig12_2_toMessage x = PairConfig12_2_toMessage u)).Nonempty := ⟨u, hu_mem⟩
  have h2 : (Finset.univ.filter (fun x : PairConfig 12 2 =>
      PairConfig12_2_toMessage x = PairConfig12_2_toMessage v)).Nonempty := ⟨v, hv_mem⟩
  simp only [h1, h2, ↓reduceDIte]
  have hu_eq : h1.choose = u :=
    PairConfig12_2_toMessage.injective (Finset.mem_filter.mp h1.choose_spec).2
  have hv_eq : h2.choose = v :=
    PairConfig12_2_toMessage.injective (Finset.mem_filter.mp h2.choose_spec).2
  rw [hu_eq, hv_eq, pairingHamiltonian_eq_neg_half_occ_inner (by decide : 12 ≤ 24)]

end GolayProtectedRecovery

/-! ## 3. ⁶⁴Ge Reduced Model (`⁵⁶Ni` Core, Reusing JUN45 Subshell Owners) -/

section Ge64ReducedModel

/-- Number of time-reversed orbital doublets per nucleon species in the JUN45 valence space. -/
def ge64OrbitalDoublets : ℕ :=
  ∑ s : JUN45Subshell, s.capacity / 2

theorem ge64OrbitalDoublets_eq : ge64OrbitalDoublets = 11 := by
  unfold ge64OrbitalDoublets
  decide

theorem two_mul_ge64OrbitalDoublets_eq :
    2 * ge64OrbitalDoublets = ∑ s : JUN45Subshell, s.capacity := by
  rw [ge64OrbitalDoublets_eq, jun45_species_capacity]

theorem ge64_capacity :
    Fintype.card (PairConfig 11 2 × PairConfig 11 2) = 3025 ∧
      3025 < Fintype.card Message := by
  rw [Fintype.card_prod, card_pairConfig, Fintype.card_fun, ZMod.card, Fintype.card_fin]
  decide

theorem ge64_exhaustive_pair_count : Nat.choose 3025 2 = 4573800 := by
  rw [Nat.choose_two_right]

theorem ge64_edge_count : 3025 * 36 / 2 = 54450 := by
  decide

theorem twelveSlot_edge_count : 66 * 20 / 2 = 660 := by
  decide

/-- Cartesian product adjacency matrix `J(11, 2) □ J(11, 2)` (`A_p ⊗ I + I ⊗ A_n`). -/
def ge64Adj :
    Matrix (PairConfig 11 2 × PairConfig 11 2) (PairConfig 11 2 × PairConfig 11 2) ℝ :=
  fun x y =>
    (if x.2 = y.2 then pairAdjacency 11 2 x.1 y.1 else 0) +
      (if x.1 = y.1 then pairAdjacency 11 2 x.2 y.2 else 0)

/-- Independent-species ⁶⁴Ge reduced pairing Hamiltonian `H_p ⊗ I + I ⊗ H_n`. -/
def ge64Hamiltonian (Gp Gn : ℝ) :
    Matrix (PairConfig 11 2 × PairConfig 11 2) (PairConfig 11 2 × PairConfig 11 2) ℝ :=
  fun x y =>
    (if x.2 = y.2 then pairingHamiltonian 11 2 Gp x.1 y.1 else 0) +
      (if x.1 = y.1 then pairingHamiltonian 11 2 Gn x.2 y.2 else 0)

/-- Equal-coupling Cartesian product identity: `H(G, G) = -G (4 I + A_□)`. -/
theorem ge64Hamiltonian_eq (G : ℝ) :
    ge64Hamiltonian G G = -G • ((4 : ℝ) • 1 + ge64Adj) := by
  ext ⟨Sp, Sn⟩ ⟨Tp, Tn⟩
  simp only [ge64Hamiltonian, ge64Adj, pairingHamiltonian, Matrix.smul_apply, Matrix.add_apply,
    Matrix.one_apply, smul_eq_mul, Prod.mk.injEq]
  by_cases hp : Sp = Tp <;> by_cases hn : Sn = Tn <;> (simp [hp, hn]; try ring)

/-- Uniform ground-state energy `-20 (Gp + Gn)` for `ge64Hamiltonian Gp Gn`. -/
theorem ge64_ground_energy (Gp Gn : ℝ) :
    (ge64Hamiltonian Gp Gn).mulVec (fun _ => 1) = (-20 * (Gp + Gn)) • (fun _ => 1) := by
  have h11 : ∀ G : ℝ, (pairingHamiltonian 11 2 G).mulVec (fun _ => 1) = (-20 * G) • (fun _ => 1) := by
    intro G
    have h := pairingHamiltonian_mulVec_const 11 2 G
    have hg : groundEnergy 11 2 G = -20 * G := by
      unfold groundEnergy
      norm_num
      ring
    rwa [hg] at h
  ext ⟨Sp, Sn⟩
  simp only [Matrix.mulVec, dotProduct, ge64Hamiltonian, mul_one, Pi.smul_apply, smul_eq_mul]
  rw [Finset.sum_add_distrib, Fintype.sum_prod_type, Fintype.sum_prod_type]
  have hs1 :
      (∑ x : PairConfig 11 2, ∑ y : PairConfig 11 2,
          if Sn = y then pairingHamiltonian 11 2 Gp Sp x else 0) = -20 * Gp := by
    have hinner : ∀ x : PairConfig 11 2,
        (∑ y : PairConfig 11 2, if Sn = y then pairingHamiltonian 11 2 Gp Sp x else 0) =
          pairingHamiltonian 11 2 Gp Sp x := fun x => by simp
    simp_rw [hinner]
    simpa [Matrix.mulVec, dotProduct] using congrFun (h11 Gp) Sp
  have hs2 :
      (∑ x : PairConfig 11 2, ∑ y : PairConfig 11 2,
          if Sp = x then pairingHamiltonian 11 2 Gn Sn y else 0) = -20 * Gn := by
    rw [Finset.sum_comm]
    have hinner : ∀ y : PairConfig 11 2,
        (∑ x : PairConfig 11 2, if Sp = x then pairingHamiltonian 11 2 Gn Sn y else 0) =
          pairingHamiltonian 11 2 Gn Sn y := fun y => by simp
    simp_rw [hinner]
    simpa [Matrix.mulVec, dotProduct] using congrFun (h11 Gn) Sn
  rw [hs1, hs2]
  ring

private def protonSlotEmb : Fin 11 ↪ Fin 24 where
  toFun i := ⟨i.val, by omega⟩
  inj' i j h := Fin.ext (by simpa using congrArg Fin.val h)

private def neutronSlotEmb : Fin 11 ↪ Fin 24 where
  toFun i := ⟨i.val + 11, by omega⟩
  inj' i j h := Fin.ext (by have := congrArg Fin.val h; simp at this; omega)

/-- Leech coordinate embedding `11 + 11 + 2 = 24` placing protons in `0..10` and neutrons in
`11..21` (leaving coordinates `22, 23` unoccupied). -/
def ge64OccSet (Sp Sn : PairConfig 11 2) : Finset (Fin 24) :=
  Sp.1.map protonSlotEmb ∪ Sn.1.map neutronSlotEmb

private lemma protonSlotEmb_ne_neutronSlotEmb (i j : Fin 11) :
    protonSlotEmb i ≠ neutronSlotEmb j := by
  intro h
  have hval : i.val = j.val + 11 := congrArg Fin.val h
  omega

private lemma ge64OccSet_disjoint (Sp Sn : PairConfig 11 2) :
    Disjoint (Sp.1.map protonSlotEmb) (Sn.1.map neutronSlotEmb) := by
  rw [Finset.disjoint_left]
  intro x hx1 hx2
  simp only [Finset.mem_map] at hx1 hx2
  rcases hx1 with ⟨i, _, rfl⟩
  rcases hx2 with ⟨j, _, hj⟩
  exact protonSlotEmb_ne_neutronSlotEmb i j hj.symm

theorem ge64OccSet_card (Sp Sn : PairConfig 11 2) :
    (ge64OccSet Sp Sn).card = 4 := by
  unfold ge64OccSet
  rw [Finset.card_union_of_disjoint (ge64OccSet_disjoint Sp Sn),
    Finset.card_map, Finset.card_map, Sp.card_eq, Sn.card_eq]

theorem ge64OccInt_mem_numerator (Sp Sn : PairConfig 11 2) :
    occInt (ge64OccSet Sp Sn) ∈ numerator := by
  rw [occInt_mem_numerator_iff_even, ge64OccSet_card]
  exact ⟨2, rfl⟩

private lemma ge64OccSet_sdiff_card (Sp Sn Tp Tn : PairConfig 11 2) :
    (ge64OccSet Sp Sn \ ge64OccSet Tp Tn).card =
      (Sp.1 \ Tp.1).card + (Sn.1 \ Tn.1).card := by
  have hdisj : Disjoint ((Sp.1 \ Tp.1).map protonSlotEmb) ((Sn.1 \ Tn.1).map neutronSlotEmb) :=
    (ge64OccSet_disjoint Sp Sn).mono
      (Finset.map_subset_map.mpr Finset.sdiff_subset)
      (Finset.map_subset_map.mpr Finset.sdiff_subset)
  have hsdiff : ge64OccSet Sp Sn \ ge64OccSet Tp Tn =
      ((Sp.1 \ Tp.1).map protonSlotEmb) ∪ ((Sn.1 \ Tn.1).map neutronSlotEmb) := by
    ext x
    simp only [ge64OccSet, Finset.mem_sdiff, Finset.mem_union, Finset.mem_map]
    constructor
    · rintro ⟨hx | hx, hnot⟩
      · rcases hx with ⟨i, hi, rfl⟩
        left
        exact ⟨i, ⟨hi, fun hiT => hnot (Or.inl ⟨i, hiT, rfl⟩)⟩, rfl⟩
      · rcases hx with ⟨j, hj, rfl⟩
        right
        exact ⟨j, ⟨hj, fun hjT => hnot (Or.inr ⟨j, hjT, rfl⟩)⟩, rfl⟩
    · rintro (hx | hx)
      · rcases hx with ⟨i, ⟨hiS, hiT⟩, rfl⟩
        refine ⟨Or.inl ⟨i, hiS, rfl⟩, ?_⟩
        rintro (⟨i', hi', hEq⟩ | ⟨j', _, hEq⟩)
        · exact hiT ((protonSlotEmb.injective hEq) ▸ hi')
        · exact protonSlotEmb_ne_neutronSlotEmb i j' hEq.symm
      · rcases hx with ⟨j, ⟨hjS, hjT⟩, rfl⟩
        refine ⟨Or.inr ⟨j, hjS, rfl⟩, ?_⟩
        rintro (⟨i', _, hEq⟩ | ⟨j', hj', hEq⟩)
        · exact protonSlotEmb_ne_neutronSlotEmb i' j hEq
        · exact hjT ((neutronSlotEmb.injective hEq) ▸ hj')
  rw [hsdiff, Finset.card_union_of_disjoint hdisj, Finset.card_map, Finset.card_map]

/-- Exact Leech-contact characterization of `J(11, 2) □ J(11, 2)` graph adjacency on `⁶⁴Ge`:
`‖v_{(Sp,Sn)} - v_{(Tp,Tn)}‖² = 4 ↔ ge64Adj (Sp, Sn) (Tp, Tn) = 1`. -/
theorem ge64_leech_adj_iff (Sp Sn Tp Tn : PairConfig 11 2) :
    ∑ i : Fin 24, (occVec (ge64OccSet Sp Sn) i - occVec (ge64OccSet Tp Tn) i) ^ 2 = 4 ↔
      ge64Adj (Sp, Sn) (Tp, Tn) = 1 := by
  have hcard : (ge64OccSet Sp Sn).card = (ge64OccSet Tp Tn).card := by
    rw [ge64OccSet_card, ge64OccSet_card]
  rw [occ_distSq_four_iff_transfer _ _ hcard,
    ge64OccSet_sdiff_card Sp Sn Tp Tn, ge64OccSet_sdiff_card Tp Tn Sp Sn]
  have hp_eq : (Sp.1 \ Tp.1).card = (Tp.1 \ Sp.1).card := by
    have h1 := Finset.card_sdiff_add_card_inter Sp.1 Tp.1
    have h2 := Finset.card_sdiff_add_card_inter Tp.1 Sp.1
    rw [Finset.inter_comm Tp.1 Sp.1] at h2
    have hc1 := Sp.card_eq
    have hc2 := Tp.card_eq
    omega
  have hn_eq : (Sn.1 \ Tn.1).card = (Tn.1 \ Sn.1).card := by
    have h1 := Finset.card_sdiff_add_card_inter Sn.1 Tn.1
    have h2 := Finset.card_sdiff_add_card_inter Tn.1 Sn.1
    rw [Finset.inter_comm Tn.1 Sn.1] at h2
    have hc1 := Sn.card_eq
    have hc2 := Tn.card_eq
    omega
  have hsub_zero_iff : ∀ A B : PairConfig 11 2,
      (A.1 \ B.1).card = 0 → (B.1 \ A.1).card = 0 → A = B := by
    intro A B h1 h2
    apply PairConfig.ext
    exact Finset.Subset.antisymm
      (Finset.sdiff_eq_empty_iff_subset.mp (Finset.card_eq_zero.mp h1))
      (Finset.sdiff_eq_empty_iff_subset.mp (Finset.card_eq_zero.mp h2))
  unfold ge64Adj pairAdjacency
  dsimp only
  constructor
  · rintro ⟨hL, hR⟩
    have hcases :
        ((Sp.1 \ Tp.1).card = 1 ∧ (Sn.1 \ Tn.1).card = 0) ∨
        ((Sp.1 \ Tp.1).card = 0 ∧ (Sn.1 \ Tn.1).card = 1) := by omega
    rcases hcases with ⟨hp1, hn0⟩ | ⟨hp0, hn1⟩
    · have hn_eq_t : Sn = Tn := hsub_zero_iff Sn Tn hn0 (by omega)
      have hp_ne : Sp ≠ Tp := by
        intro h; subst h; simp at hp1
      simp [hn_eq_t, hp_ne, hp1, hp_eq.symm.trans hp1]
    · have hp_eq_t : Sp = Tp := hsub_zero_iff Sp Tp hp0 (by omega)
      have hn_ne : Sn ≠ Tn := by
        intro h; subst h; simp at hn1
      simp [hp_eq_t, hn_ne, hn1, hn_eq.symm.trans hn1]
  · intro hadj
    by_cases hp : Sp = Tp <;> by_cases hn : Sn = Tn
    · subst hp; subst hn; simp at hadj
    · simp only [hn, ↓reduceIte, hp] at hadj
      split_ifs at hadj with hna
      · have hn1 : (Sn.1 \ Tn.1).card = 1 := hna.1
        simp [hp, hn1, hn_eq.symm.trans hn1]
      · norm_num at hadj
    · simp only [hn, ↓reduceIte, hp] at hadj
      split_ifs at hadj with hpa
      · have hp1 : (Sp.1 \ Tp.1).card = 1 := hpa.1
        simp [hn, hp1, hp_eq.symm.trans hp1]
      · norm_num at hadj
    · simp [hp, hn] at hadj

end Ge64ReducedModel

end InfoGeometry.Nuclear.PairContactLeechGeometry
