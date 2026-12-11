/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import InfoGeometry.Canonical.TurynGolayBitwordSyndrome
import InfoGeometry.Canonical.OzakiIICRTExactness
import InfoGeometry.Combinatorics.LeechLattice
import InfoGeometry.Canonical.RelativisticFMD5Graded
import InfoGeometry.Canonical.FiveGradedDilatonMassClosure
import InfoGeometry.OperatorAlgebra.PeirceSpine.ThreeHorizonIntegerFiveGradingBridge
import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.Group.Subgroup.Defs
import Mathlib.GroupTheory.QuotientGroup.Defs
import Mathlib.LinearAlgebra.Matrix.Trace

set_option autoImplicit false

/-!
# Leech Lattice CRT Quotients, `3 × √2 E₈ ↪ Λ₂₄` Embedding, and 5-Graded KKT Closure

This module connects the Turyn `3 × 8 = 24` Golay frame (`TurynGolayBitwordSyndrome`) and the
Ozaki Scheme II Garner CRT engine (`OzakiIICRTExactness`) to the Leech numerator lattice
(`LeechLattice.numeratorAddSubgroup`) and the 5-graded relativistic FMD matrix closure:

1. **Leech Lattice CRT Quotient & Garner Vector Recovery (`F4`):**
   - `leechModSubgroup m` (`m • ⊤ ≤ numeratorAddSubgroup`) and the additive CRT isomorphism
     `leechCRTQuotientEquiv` decomposing `Λ₂₄ / MΛ₂₄ ≃+ ∏_{m ∈ ms} Λ₂₄ / mΛ₂₄` for pairwise
     coprime moduli.
   - `leechResidueHom`: for every odd modulus `p`, the Leech numerator surjects onto
     `(Fin 24 → ZMod p)` (via modular inversion of `4` and parity adjustment), whereas at `m = 2`
     common coordinate parity prevents surjectivity (`leechResidueHom_two_not_surjective`).
   - `leechGarnerRecover`: coordinatewise Garner mixed-radix reconstruction + symmetric centering,
     with exact recovery over general pairwise-coprime positive moduli (`leech_garner_exact_recovery`)
     and the GB10 15-modulus table (`leech_gb10Moduli15_exact_recovery` for `|a_i| ≤ 2¹¹³`).

2. **`3 × √2 E₈ ↪ Λ₂₄` Orthogonal Embedding (`F5`):**
   - `native_decide`-free doubled `E₈` lattice `e8Lattice : AddSubgroup (Fin 8 → ℤ)` (all-even
     or all-odd coordinates with coordinate sum divisible by `4`), with evenness `8 ∣ ‖u‖²` and
     integrality `4 ∣ ⟨u, v⟩` (representing `⟨u, v⟩ / 4 ∈ ℤ` after `1 / 2` scaling, or
     doubled `√2 E₈` inside `Λ₂₄` under `1 / √8` scaling).
   - Computable 240-element root system `e8Roots` built from `112` `D₈` roots and `128` even-parity
     spinor roots (`Finset.disjUnion`), allowing fast kernel `by decide` membership checks.
   - Three mutually orthogonal block homomorphisms `e8BlockEmbed0`, `e8BlockEmbed1`,
     `e8BlockEmbed2` aligned with `frameOctad0..2` via `turynPerm`, mapping norm-8 roots to
     norm-32 Leech numerator vectors (`norm = 4` after `1 / √8` scaling), and combining into the
     injective norm-preserving embedding `e8TripleEmbed`.

3. **Turyn `3 × 8` 5-Graded KKT Symmetry Closure (`F6`):**
   - Rank-8 orthogonal projectors `P0_24, P1_24, P2_24 : Matrix (Fin 24) (Fin 24) ℝ` onto the
     three `turynPerm`-aligned Turyn/E₈ blocks (`P0_24 + P1_24 + P2_24 = 1`, `trace = 8`), with
     Weyl/dilaton operator `dilatonOp24 := P0_24 - P2_24` realizing the `{-2, -1, 0, 1, 2}`
     `ThreeHorizonIntegerFiveGradingBridge` decomposition on `M₂₄(ℝ)`.
   - Unital associative `ℝ`-algebra embedding `embed6to24 : M₆(ℝ) →ₐ[ℝ] M₂₄(ℝ)` placing `I₄ ⊗ X`
     along the 4-fiber Turyn decomposition (`turynToFiber6 : Fin 24 ≃ Fin 4 × Fin 6`),
     intertwining `RelativisticFMD5Graded.HasFiveGrade` with `IsWeylGrade P0_24 P2_24`.
   - **Scope boundary:** `embed6to24` realizes a 4-copy 5-graded KKT-style matrix closure inside
     the 576-dimensional algebra `M₂₄(ℝ)`; it does not construct the 248-dimensional Lie algebra
     `e₈(8)` or identify `M₆(ℝ)` with `su(2,2|𝒩)`.
-/

namespace InfoGeometry.Canonical.LeechTurynCRTAndFiveGradedClosure

open scoped BigOperators
open InfoGeometry.Combinatorics
open InfoGeometry.Combinatorics.LeechLattice (numerator numeratorAddSubgroup
  evenNumerator oddNumerator normSqNumerator scaledRealization wordLift coordinateSum)
open InfoGeometry.Canonical.TurynGolayBitwordSyndrome (turynPerm frameOctad0 frameOctad1 frameOctad2)

/-! ## Section 1: Leech Lattice CRT Quotients & Garner Vector Recovery (F4) -/

section LeechCRT

/-- The `m`-scaled sublattice `m • Λ₂₄ ≤ Λ₂₄` inside `LeechLattice.numeratorAddSubgroup`. -/
def leechModSubgroup (m : ℕ) : AddSubgroup LeechLattice.numeratorAddSubgroup where
  carrier := {a | ∃ b : LeechLattice.numeratorAddSubgroup, a = (m : ℤ) • b}
  zero_mem' := ⟨0, by simp⟩
  add_mem' := by
    rintro a₁ a₂ ⟨b₁, rfl⟩ ⟨b₂, rfl⟩
    exact ⟨b₁ + b₂, by rw [smul_add]⟩
  neg_mem' := by
    rintro a ⟨b, rfl⟩
    exact ⟨-b, by rw [smul_neg]⟩

@[simp]
theorem mem_leechModSubgroup_iff (m : ℕ) (a : LeechLattice.numeratorAddSubgroup) :
    a ∈ leechModSubgroup m ↔ ∃ b : LeechLattice.numeratorAddSubgroup, a = (m : ℤ) • b :=
  Iff.rfl

/-- Product CRT projection homomorphism from `Λ₂₄` to `∀ m ∈ ms, Λ₂₄ ⧸ mΛ₂₄`. -/
def leechCRTProj (ms : List ℕ) :
    LeechLattice.numeratorAddSubgroup →+
      ∀ m : {m // m ∈ ms},
        (LeechLattice.numeratorAddSubgroup ⧸ leechModSubgroup m.1) where
  toFun a m := QuotientAddGroup.mk a
  map_zero' := by
    funext m
    rfl
  map_add' _ _ := by
    funext m
    rfl

private theorem ker_leechCRTProj (ms : List ℕ) (hpair : ms.Pairwise Nat.Coprime) :
    (leechCRTProj ms).ker = leechModSubgroup ms.prod := by
  ext a
  rw [AddMonoidHom.mem_ker]
  constructor
  · intro ha
    induction ms with
    | nil =>
        refine ⟨a, ?_⟩
        simp
    | cons m ms ih =>
        have hpair_tail : ms.Pairwise Nat.Coprime := (List.pairwise_cons.mp hpair).2
        have hcop_all : ∀ k ∈ ms, Nat.Coprime m k := (List.pairwise_cons.mp hpair).1
        have hcop_prod : Nat.Coprime m ms.prod :=
          Nat.coprime_list_prod_right_iff.mpr hcop_all
        have hm_zero : (QuotientAddGroup.mk a :
            LeechLattice.numeratorAddSubgroup ⧸ leechModSubgroup m) = 0 :=
          congrFun ha ⟨m, List.mem_cons_self⟩
        have hm_mem : a ∈ leechModSubgroup m :=
          (QuotientAddGroup.eq_zero_iff a).mp hm_zero
        obtain ⟨b_m, hb_m⟩ := hm_mem
        have htail_zero : leechCRTProj ms a = 0 := by
          funext k
          exact congrFun ha ⟨k.1, List.mem_cons_of_mem m k.2⟩
        obtain ⟨b_tail, hb_tail⟩ := ih hpair_tail htail_zero
        have hbez := Int.gcd_eq_gcd_ab (m : ℤ) (ms.prod : ℤ)
        have hgcd : (Int.gcd (m : ℤ) (ms.prod : ℤ) : ℤ) = 1 := by
          exact_mod_cast hcop_prod
        rw [hgcd] at hbez
        let u : ℤ := Int.gcdA (m : ℤ) (ms.prod : ℤ)
        let v : ℤ := Int.gcdB (m : ℤ) (ms.prod : ℤ)
        have huv : (m : ℤ) * u + (ms.prod : ℤ) * v = 1 := hbez.symm
        refine ⟨u • b_tail + v • b_m, ?_⟩
        calc
          a = (1 : ℤ) • a := (one_zsmul a).symm
          _ = ((m : ℤ) * u + (ms.prod : ℤ) * v) • a := by rw [huv]
          _ = ((m : ℤ) * u) • a + ((ms.prod : ℤ) * v) • a := add_zsmul a _ _
          _ = ((m : ℤ) * u) • ((ms.prod : ℤ) • b_tail) +
                ((ms.prod : ℤ) * v) • ((m : ℤ) • b_m) := by
              conv_lhs =>
                arg 1; arg 2; rw [hb_tail]
              conv_lhs =>
                arg 2; arg 2; rw [hb_m]
          _ = ((m : ℤ) * (ms.prod : ℤ)) • (u • b_tail) +
                ((m : ℤ) * (ms.prod : ℤ)) • (v • b_m) := by
              rw [← mul_zsmul b_tail, ← mul_zsmul b_tail, ← mul_zsmul b_m, ← mul_zsmul b_m]
              congr 1
              · congr 1; ring
              · congr 1; ring
          _ = ((m :: ms).prod : ℤ) • (u • b_tail + v • b_m) := by
              rw [zsmul_add, List.prod_cons, Nat.cast_mul]
  · rintro ⟨b, rfl⟩
    funext k
    refine (QuotientAddGroup.eq_zero_iff _).mpr ?_
    obtain ⟨c, hc⟩ := List.dvd_prod k.2
    refine ⟨(c : ℤ) • b, ?_⟩
    rw [hc, Nat.cast_mul, mul_zsmul]

private theorem leechCRTProj_preimage_exists
    (ms : List ℕ) (hpair : ms.Pairwise Nat.Coprime)
    (y : {m // m ∈ ms} → LeechLattice.numeratorAddSubgroup) :
    ∃ a : LeechLattice.numeratorAddSubgroup,
      ∀ (k : ℕ) (hk : k ∈ ms), a - y ⟨k, hk⟩ ∈ leechModSubgroup k := by
  induction ms with
  | nil =>
      exact ⟨0, fun _ hk => by simp at hk⟩
  | cons m ms ih =>
      have hpair_tail : ms.Pairwise Nat.Coprime := (List.pairwise_cons.mp hpair).2
      have hcop_all : ∀ k ∈ ms, Nat.Coprime m k := (List.pairwise_cons.mp hpair).1
      have hcop_prod : Nat.Coprime m ms.prod :=
        Nat.coprime_list_prod_right_iff.mpr hcop_all
      let y_tail : ∀ k : {k // k ∈ ms}, LeechLattice.numeratorAddSubgroup :=
        fun k => y ⟨k.1, List.mem_cons_of_mem m k.2⟩
      obtain ⟨a_tail, ha_tail⟩ := ih hpair_tail y_tail
      let a_m : LeechLattice.numeratorAddSubgroup := y ⟨m, List.mem_cons_self⟩
      have hbez := Int.gcd_eq_gcd_ab (m : ℤ) (ms.prod : ℤ)
      have hgcd : (Int.gcd (m : ℤ) (ms.prod : ℤ) : ℤ) = 1 := by
        exact_mod_cast hcop_prod
      rw [hgcd] at hbez
      let u : ℤ := Int.gcdA (m : ℤ) (ms.prod : ℤ)
      let v : ℤ := Int.gcdB (m : ℤ) (ms.prod : ℤ)
      have huv : (m : ℤ) * u + (ms.prod : ℤ) * v = 1 := hbez.symm
      let a : LeechLattice.numeratorAddSubgroup :=
        ((ms.prod : ℤ) * v) • a_m + ((m : ℤ) * u) • a_tail
      refine ⟨a, ?_⟩
      intro k hk
      rcases List.mem_cons.mp hk with rfl | hk_tail
      · refine ⟨u • (a_tail - a_m), ?_⟩
        calc
          a - y ⟨k, hk⟩
              = (((ms.prod : ℤ) * v) • a_m + ((k : ℤ) * u) • a_tail) - (1 : ℤ) • a_m := by
                  rw [one_zsmul]
          _ = ((ms.prod : ℤ) * v - 1) • a_m + ((k : ℤ) * u) • a_tail := by
                  rw [sub_zsmul a_m, one_zsmul]; abel
          _ = (-((k : ℤ) * u)) • a_m + ((k : ℤ) * u) • a_tail := by
                  have hsub : (ms.prod : ℤ) * v - 1 = -((k : ℤ) * u) := by linarith
                  rw [hsub]
          _ = ((k : ℤ) * u) • (a_tail - a_m) := by
                  rw [neg_zsmul, zsmul_sub]; abel
          _ = (k : ℤ) • (u • (a_tail - a_m)) := mul_zsmul (a_tail - a_m) (k : ℤ) u
      · obtain ⟨c, hc⟩ := List.dvd_prod hk_tail
        have hstep1 : a - a_tail ∈ leechModSubgroup k := by
          refine ⟨(c : ℤ) • (v • (a_m - a_tail)), ?_⟩
          calc
            a - a_tail
                = (((ms.prod : ℤ) * v) • a_m + ((m : ℤ) * u) • a_tail) -
                    (1 : ℤ) • a_tail := by rw [one_zsmul]
            _ = ((ms.prod : ℤ) * v) • a_m + ((m : ℤ) * u - 1) • a_tail := by
                    rw [sub_zsmul a_tail, one_zsmul]; abel
            _ = ((ms.prod : ℤ) * v) • a_m + (-((ms.prod : ℤ) * v)) • a_tail := by
                    have hsub : (m : ℤ) * u - 1 = -((ms.prod : ℤ) * v) := by linarith
                    rw [hsub]
            _ = ((ms.prod : ℤ) * v) • (a_m - a_tail) := by
                    rw [neg_zsmul, zsmul_sub]; abel
            _ = (ms.prod : ℤ) • (v • (a_m - a_tail)) :=
                    mul_zsmul (a_m - a_tail) (ms.prod : ℤ) v
            _ = (k : ℤ) • ((c : ℤ) • (v • (a_m - a_tail))) := by
                    rw [hc, Nat.cast_mul, mul_zsmul]
        have hstep2 : a_tail - y ⟨k, hk⟩ ∈ leechModSubgroup k := ha_tail k hk_tail
        have hsum : (a - a_tail) + (a_tail - y ⟨k, hk⟩) ∈ leechModSubgroup k :=
          (leechModSubgroup k).add_mem hstep1 hstep2
        simpa [sub_add_sub_cancel] using hsum

private theorem leechCRTProj_surjective (ms : List ℕ) (hpair : ms.Pairwise Nat.Coprime) :
    Function.Surjective (leechCRTProj ms) := by
  intro f
  let y : ∀ m : {m // m ∈ ms}, LeechLattice.numeratorAddSubgroup :=
    fun m => Classical.choose (Quotient.exists_rep (f m))
  have hy : ∀ m : {m // m ∈ ms}, QuotientAddGroup.mk (y m) = f m :=
    fun m => Classical.choose_spec (Quotient.exists_rep (f m))
  obtain ⟨a, ha⟩ := leechCRTProj_preimage_exists ms hpair y
  refine ⟨a, ?_⟩
  funext m
  rw [← hy m]
  change QuotientAddGroup.mk a = QuotientAddGroup.mk (y m)
  exact QuotientAddGroup.eq.mpr (by
    simpa [sub_eq_add_neg, add_comm] using (leechModSubgroup m.1).neg_mem (ha m.1 m.2))

/-- **Leech Lattice CRT Quotient Isomorphism**: for any pairwise-coprime positive moduli list
`ms`, `Λ₂₄ / ms.prod • Λ₂₄` is canonically isomorphic as an additive group to
`∏_{m ∈ ms} Λ₂₄ / m • Λ₂₄`. -/
noncomputable def leechCRTQuotientEquiv
    (ms : List ℕ) (_hpos : ∀ m ∈ ms, 0 < m) (hpair : ms.Pairwise Nat.Coprime) :
    (LeechLattice.numeratorAddSubgroup ⧸ leechModSubgroup ms.prod) ≃+
      ∀ m : {m // m ∈ ms},
        (LeechLattice.numeratorAddSubgroup ⧸ leechModSubgroup m.1) :=
  let toHom := QuotientAddGroup.lift (leechModSubgroup ms.prod) (leechCRTProj ms) (by
    intro a ha
    rw [← ker_leechCRTProj ms hpair] at ha
    exact ha)
  AddEquiv.ofBijective toHom ⟨
    (AddMonoidHom.ker_eq_bot_iff toHom).mp (by
      ext q
      simp only [AddMonoidHom.mem_ker, AddSubgroup.mem_bot]
      constructor
      · intro hq
        induction q using QuotientAddGroup.induction_on with
        | H a =>
            have ha : a ∈ (leechCRTProj ms).ker := by simpa [toHom] using hq
            rw [ker_leechCRTProj ms hpair] at ha
            exact (QuotientAddGroup.eq_zero_iff a).mpr ha
      · rintro rfl
        exact map_zero toHom),
    fun f => by
      obtain ⟨a, ha⟩ := leechCRTProj_surjective ms hpair f
      exact ⟨QuotientAddGroup.mk a, ha⟩⟩

/-- Coordinatewise modular residue homomorphism `Λ₂₄ →+ (Fin 24 → ZMod m)`. -/
def leechResidueHom (m : ℕ) :
    LeechLattice.numeratorAddSubgroup →+ (Fin 24 → ZMod m) where
  toFun a i := (a.1 i : ZMod m)
  map_zero' := by
    funext i
    simp
  map_add' _ _ := by
    funext i
    simp

/-- For every odd modulus `p`, `leechResidueHom p : Λ₂₄ →+ (Fin 24 → ZMod p)` is surjective. -/
theorem leechResidueHom_surjective_of_odd (p : ℕ) (hp : Odd p) :
    Function.Surjective (leechResidueHom p) := by
  intro y
  have hp_pos : 0 < p := hp.pos
  have h2cop : Nat.Coprime 2 p := hp.coprime_two_left
  have h4cop : Nat.Coprime (4 : ℤ).natAbs p := by
    change Nat.Coprime (2 * 2) p
    exact h2cop.mul_left h2cop
  let u : ℤ := OzakiIICRTExactness.modInvInt 4 p
  have hu_mod : 4 * u ≡ 1 [ZMOD (p : ℤ)] :=
    OzakiIICRTExactness.mul_modInvInt_modEq_one hp_pos h4cop
  have hu_zmod : ((4 : ℤ) : ZMod p) * (u : ZMod p) = 1 := by
    have hcast : (((4 * u : ℤ) : ZMod p)) = ((1 : ℤ) : ZMod p) :=
      (ZMod.intCast_eq_intCast_iff (4 * u) 1 p).mpr hu_mod
    simpa [Int.cast_mul] using hcast
  let z0 : GolayConstructionA.IntegerWord24 := fun i => ((y i).val : ℤ) * u
  let z : GolayConstructionA.IntegerWord24 :=
    if Even (coordinateSum z0) then z0
    else fun i => if i = 0 then z0 0 + (p : ℤ) else z0 i
  have hz_even : Even (coordinateSum z) := by
    by_cases h0 : Even (coordinateSum z0)
    · simp [z, h0]
    · have hp_odd_z : Odd (p : ℤ) := by
        obtain ⟨k, hk⟩ := hp
        exact ⟨(k : ℤ), by omega⟩
      have hz0_odd : Odd (coordinateSum z0) := Int.not_even_iff_odd.mp h0
      have hsum : coordinateSum z = coordinateSum z0 + (p : ℤ) := by
        have hsplit : ∀ f : Fin 24 → ℤ,
            ∑ i : Fin 24, f i = f 0 + ∑ i ∈ Finset.univ.erase 0, f i := fun f =>
          (Finset.add_sum_erase Finset.univ f (Finset.mem_univ 0)).symm
        have htail :
            ∑ i ∈ Finset.univ.erase 0, (if i = 0 then z0 0 + (p : ℤ) else z0 i) =
              ∑ i ∈ Finset.univ.erase 0, z0 i := by
          refine Finset.sum_congr rfl fun i hi => ?_
          have hi0 : i ≠ 0 := (Finset.mem_erase.mp hi).1
          simp [hi0]
        dsimp only [z]
        rw [ite_eq_right (fun he => absurd he h0)]
        dsimp only [coordinateSum]
        rw [hsplit (fun i => if i = 0 then z0 0 + (p : ℤ) else z0 i), hsplit z0]
        simp only [ite_true]
        rw [htail]
        ring
      rw [hsum]
      exact hz0_odd.add_odd hp_odd_z
  let a : LeechLattice.numeratorAddSubgroup :=
    ⟨evenNumerator 0 z,
      LeechLattice.evenNumerator_mem ExtendedBinaryGolay.codeSubmodule.zero_mem hz_even⟩
  refine ⟨a, ?_⟩
  funext i
  have hai : a.1 i = 4 * z i := by
    simp [a, evenNumerator, LeechLattice.wordLift_zero]
  change ((a.1 i : ℤ) : ZMod p) = y i
  rw [hai]
  have hzi : (z i : ZMod p) = ((y i).val : ZMod p) * (u : ZMod p) := by
    by_cases h0 : Even (coordinateSum z0)
    · have hval : z i = z0 i := by
        simp [z, h0]
      rw [hval]
      dsimp only [z0]
      push_cast
      rfl
    · by_cases hi : i = 0
      · subst hi
        have hval : z 0 = z0 0 + (p : ℤ) := by
          simp [z, h0]
        rw [hval]
        dsimp only [z0]
        push_cast
        simp
      · have hval : z i = z0 i := by
          simp [z, h0, hi]
        rw [hval]
        dsimp only [z0]
        push_cast
        rfl
  rw [Int.cast_mul, hzi]
  calc
    ((4 : ℤ) : ZMod p) * (((y i).val : ZMod p) * (u : ZMod p))
        = ((4 : ℤ) : ZMod p) * (u : ZMod p) * ((y i).val : ZMod p) := by ring
    _ = 1 * ((y i).val : ZMod p) := by rw [hu_zmod]
    _ = y i := by rw [one_mul, @ZMod.natCast_zmod_val p ⟨hp_pos.ne'⟩]

/-- At modulus `m = 2`, common coordinate parity of `LeechLattice.numerator` prevents
`leechResidueHom 2` from being surjective. -/
theorem leechResidueHom_two_not_surjective : ¬ Function.Surjective (leechResidueHom 2) := by
  intro hsurj
  let y : Fin 24 → ZMod 2 := fun i => if i = 0 then 1 else 0
  obtain ⟨a, ha⟩ := hsurj y
  have h0 : ((a.1 0 : ℤ) : ZMod 2) = 1 := by
    simpa [leechResidueHom, y] using congrFun ha 0
  have h1 : ((a.1 1 : ℤ) : ZMod 2) = 0 := by
    have h10 : (1 : Fin 24) ≠ 0 := by decide
    simpa [leechResidueHom, y, h10] using congrFun ha 1
  have h2z : ((2 : ℤ) : ZMod 2) = 0 := by decide
  rcases LeechLattice.hasCommonParity_of_mem a.2 with heven | hodd
  · obtain ⟨k, hk⟩ := heven 0
    have hz : ((a.1 0 : ℤ) : ZMod 2) = 0 := by
      rw [hk, ← two_mul, Int.cast_mul, h2z, zero_mul]
    rw [hz] at h0
    exact zero_ne_one h0
  · obtain ⟨k, hk⟩ := hodd 1
    have hz : ((a.1 1 : ℤ) : ZMod 2) = 1 := by
      rw [hk, Int.cast_add, Int.cast_mul, h2z, zero_mul, zero_add, Int.cast_one]
    rw [hz] at h1
    exact one_ne_zero h1

/-- Coordinatewise Garner mixed-radix reconstruction + symmetric centering on a Leech
numerator vector. -/
def leechGarnerRecover (ms : List ℕ) (a : LeechLattice.numeratorAddSubgroup) :
    GolayConstructionA.IntegerWord24 :=
  fun i =>
    OzakiIICRTExactness.symmetricCenter ms.prod
      (OzakiIICRTExactness.garnerReconstruct ms (ms.map fun m => a.1 i % (m : ℤ)))

/-- Exact Garner vector recovery over any pairwise-coprime positive moduli list `ms` whose
product exceeds `2 * |a_i|` at every coordinate `i : Fin 24`. -/
theorem leech_garner_exact_recovery
    (ms : List ℕ) (hpos : ∀ m ∈ ms, 0 < m) (hpair : ms.Pairwise Nat.Coprime)
    (a : LeechLattice.numeratorAddSubgroup)
    (hbound : ∀ i : Fin 24, 2 * |a.1 i| < (ms.prod : ℤ)) :
    leechGarnerRecover ms a = a.1 := by
  funext i
  exact OzakiIICRTExactness.ozaki_ii_garner_exact_recovery ms hpos hpair (a.1 i) (hbound i)

/-- Exact Garner vector recovery for the GB10 15-modulus CRT table (`|a_i| ≤ 2¹¹³`). -/
theorem leech_gb10Moduli15_exact_recovery
    (a : LeechLattice.numeratorAddSubgroup)
    (hbound : ∀ i : Fin 24, |a.1 i| ≤ 2 ^ 113) :
    leechGarnerRecover OzakiIICRTExactness.gb10Moduli15 a = a.1 := by
  funext i
  exact OzakiIICRTExactness.gb10Moduli15_exact_fmd_recovery (a.1 i) (hbound i)

end LeechCRT

/-! ## Section 2: `3 × √2 E₈ ↪ Λ₂₄` Embedding & Computable 240 Roots (F5) -/

section E8Embedding

/-- Doubled `E₈` lattice inside `Fin 8 → ℤ`: all coordinates have common parity and coordinate
sum is divisible by `4` (corresponding to standard `E₈` scaled by `2`, or `√2 E₈` under the
Leech `1 / √8` scaling). Constructed without `native_decide`. -/
def e8Lattice : AddSubgroup (Fin 8 → ℤ) where
  carrier :=
    {u | ((∀ i : Fin 8, Even (u i)) ∨ (∀ i : Fin 8, Odd (u i))) ∧
      (4 : ℤ) ∣ ∑ i : Fin 8, u i}
  zero_mem' := ⟨Or.inl fun _ => ⟨0, by simp⟩, ⟨0, by simp⟩⟩
  add_mem' := by
    rintro u v ⟨hu_par, hu_sum⟩ ⟨hv_par, hv_sum⟩
    refine ⟨?_, ?_⟩
    · rcases hu_par with hu | hu <;> rcases hv_par with hv | hv
      · exact Or.inl fun i => (hu i).add (hv i)
      · exact Or.inr fun i => (hu i).add_odd (hv i)
      · exact Or.inr fun i => (hu i).add_even (hv i)
      · exact Or.inl fun i => (hu i).add_odd (hv i)
    · simp only [Pi.add_apply, Finset.sum_add_distrib]
      exact dvd_add hu_sum hv_sum
  neg_mem' := by
    rintro u ⟨hu_par, hu_sum⟩
    refine ⟨?_, ?_⟩
    · rcases hu_par with hu | hu
      · exact Or.inl fun i => (hu i).neg
      · exact Or.inr fun i => (hu i).neg
    · simp only [Pi.neg_apply, Finset.sum_neg_distrib]
      exact dvd_neg.mpr hu_sum

@[simp]
theorem mem_e8Lattice_iff (u : Fin 8 → ℤ) :
    u ∈ e8Lattice ↔
      (((∀ i : Fin 8, Even (u i)) ∨ (∀ i : Fin 8, Odd (u i))) ∧
        (4 : ℤ) ∣ ∑ i : Fin 8, u i) :=
  Iff.rfl

/-- Every vector in the doubled `E₈` lattice satisfies `8 ∣ ‖u‖²`. -/
theorem e8_eight_dvd_normSq (u : Fin 8 → ℤ) (hu : u ∈ e8Lattice) :
    8 ∣ ∑ i : Fin 8, u i * u i := by
  rcases hu with ⟨hpar, hsum⟩
  rcases hpar with heven | hodd
  · choose z hz using heven
    have hsum_eq : ∑ i : Fin 8, u i = 2 * ∑ i : Fin 8, z i := by
      calc
        ∑ i : Fin 8, u i = ∑ i : Fin 8, (z i + z i) :=
          Finset.sum_congr rfl fun i _ => hz i
        _ = ∑ i : Fin 8, 2 * z i :=
          Finset.sum_congr rfl fun i _ => by ring
        _ = 2 * ∑ i : Fin 8, z i := by rw [Finset.mul_sum]
    have h2sum : (2 : ℤ) ∣ ∑ i : Fin 8, z i := by
      rcases hsum with ⟨k, hk⟩
      rw [hsum_eq] at hk
      exact ⟨k, by linarith⟩
    have h2sq : (2 : ℤ) ∣ ∑ i : Fin 8, z i * z i := by
      have hdiff : (2 : ℤ) ∣ ∑ i : Fin 8, (z i * z i - z i) := by
        refine Finset.dvd_sum fun i _ => ?_
        rcases Int.even_or_odd (z i) with ⟨q, hq⟩ | ⟨q, hq⟩
        · refine ⟨2 * q * q - q, ?_⟩; rw [hq]; ring
        · refine ⟨2 * q * q + q, ?_⟩; rw [hq]; ring
      rw [Finset.sum_sub_distrib] at hdiff
      have hadd := dvd_add hdiff h2sum
      simpa using hadd
    rcases h2sq with ⟨k, hk⟩
    refine ⟨k, ?_⟩
    calc
      ∑ i : Fin 8, u i * u i = ∑ i : Fin 8, (z i + z i) * (z i + z i) :=
        Finset.sum_congr rfl fun i _ => by rw [hz i]
      _ = ∑ i : Fin 8, 4 * (z i * z i) :=
        Finset.sum_congr rfl fun i _ => by ring
      _ = 4 * ∑ i : Fin 8, z i * z i := by rw [Finset.mul_sum]
      _ = 8 * k := by rw [hk]; ring
  · choose z hz using hodd
    have hterm : ∀ i : Fin 8, (8 : ℤ) ∣ (u i * u i - 1) := by
      intro i
      rcases Int.even_or_odd (z i) with ⟨q, hq⟩ | ⟨q, hq⟩
      · refine ⟨2 * q * q + q, ?_⟩
        rw [hz i, hq]
        ring
      · refine ⟨2 * q * q + 3 * q + 1, ?_⟩
        rw [hz i, hq]
        ring
    have hdiff : (8 : ℤ) ∣ ∑ i : Fin 8, (u i * u i - 1) :=
      Finset.dvd_sum fun i _ => hterm i
    rw [Finset.sum_sub_distrib] at hdiff
    have hconst : ∑ _i : Fin 8, (1 : ℤ) = 8 := by simp
    rw [hconst] at hdiff
    exact (dvd_add_left (dvd_refl (8 : ℤ))).mp (by simpa using hdiff)

/-- Any two vectors in the doubled `E₈` lattice have inner product divisible by `4`. -/
theorem e8_four_dvd_inner (u : Fin 8 → ℤ) (hu : u ∈ e8Lattice)
    (v : Fin 8 → ℤ) (hv : v ∈ e8Lattice) :
    4 ∣ ∑ i : Fin 8, u i * v i := by
  rcases hu with ⟨hu_par, hu_sum⟩
  rcases hv with ⟨hv_par, hv_sum⟩
  rcases hu_par with hu_even | hu_odd <;> rcases hv_par with hv_even | hv_odd
  · choose a ha using hu_even
    choose b hb using hv_even
    refine Finset.dvd_sum fun i _ => ?_
    refine ⟨a i * b i, ?_⟩
    rw [ha i, hb i]
    ring
  · choose a ha using hu_even
    choose b hb using hv_odd
    have hdiff : (4 : ℤ) ∣ ∑ i : Fin 8, (u i * v i - u i) := by
      refine Finset.dvd_sum fun i _ => ?_
      refine ⟨a i * b i, ?_⟩
      rw [ha i, hb i]
      ring
    rw [Finset.sum_sub_distrib] at hdiff
    have hadd := dvd_add hdiff hu_sum
    simpa using hadd
  · choose a ha using hu_odd
    choose b hb using hv_even
    have hdiff : (4 : ℤ) ∣ ∑ i : Fin 8, (u i * v i - v i) := by
      refine Finset.dvd_sum fun i _ => ?_
      refine ⟨a i * b i, ?_⟩
      rw [ha i, hb i]
      ring
    rw [Finset.sum_sub_distrib] at hdiff
    have hadd := dvd_add hdiff hv_sum
    simpa using hadd
  · choose a ha using hu_odd
    choose b hb using hv_odd
    have hdiff : (4 : ℤ) ∣ ∑ i : Fin 8, (u i * v i - (u i + v i - 1)) := by
      refine Finset.dvd_sum fun i _ => ?_
      refine ⟨a i * b i, ?_⟩
      rw [ha i, hb i]
      ring
    rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib, Finset.sum_add_distrib] at hdiff
    have hconst : ∑ _i : Fin 8, (1 : ℤ) = 8 := by simp
    rw [hconst] at hdiff
    have hrhs : (4 : ℤ) ∣ (∑ i : Fin 8, u i + ∑ i : Fin 8, v i - 8) :=
      dvd_sub (dvd_add hu_sum hv_sum) ⟨2, by ring⟩
    have hadd := dvd_add hdiff hrhs
    simpa using hadd

/-- Explicit 112 `D₈`-type roots `(±2, ±2, 0^6)` mapped from `{p : Fin 8 × Fin 8 // p.1 < p.2} × Bool × Bool`. -/
def d8RootVec (idx : {p : Fin 8 × Fin 8 // p.1 < p.2} × Bool × Bool) : Fin 8 → ℤ :=
  fun k =>
    if k = idx.1.1.1 then (if idx.2.1 then -2 else 2)
    else if k = idx.1.1.2 then (if idx.2.2 then -2 else 2)
    else 0

private theorem d8RootVec_injective : Function.Injective d8RootVec := by
  rintro ⟨⟨⟨i₁, j₁⟩, hij₁⟩, s₁, t₁⟩ ⟨⟨⟨i₂, j₂⟩, hij₂⟩, s₂, t₂⟩ heq
  have hi_nz : d8RootVec (⟨(i₁, j₁), hij₁⟩, s₁, t₁) i₁ ≠ 0 := by
    dsimp [d8RootVec]; simp; split_ifs <;> norm_num
  have hj_nz : d8RootVec (⟨(i₁, j₁), hij₁⟩, s₁, t₁) j₁ ≠ 0 := by
    dsimp [d8RootVec]
    have hne : j₁ ≠ i₁ := ne_of_gt hij₁
    simp [hne]; split_ifs <;> norm_num
  have hi_mem : i₁ = i₂ ∨ i₁ = j₂ := by
    by_contra hnone
    push Not at hnone
    have h0 : d8RootVec (⟨(i₂, j₂), hij₂⟩, s₂, t₂) i₁ = 0 := by
      dsimp [d8RootVec]; simp [hnone.1, hnone.2]
    rw [← heq] at h0
    exact hi_nz h0
  have hj_mem : j₁ = i₂ ∨ j₁ = j₂ := by
    by_contra hnone
    push Not at hnone
    have h0 : d8RootVec (⟨(i₂, j₂), hij₂⟩, s₂, t₂) j₁ = 0 := by
      dsimp [d8RootVec]; simp [hnone.1, hnone.2]
    rw [← heq] at h0
    exact hj_nz h0
  have hij_eq : i₁ = i₂ ∧ j₁ = j₂ := by
    rcases hi_mem with rfl | rfl <;> rcases hj_mem with hji | rfl
    · exact ⟨rfl, absurd (hji ▸ hij₁) (lt_irrefl _)⟩
    · exact ⟨rfl, rfl⟩
    · exact absurd (lt_trans hij₁ (hji ▸ hij₂)) (lt_irrefl _)
    · exact absurd hij₁ (lt_irrefl _)
  rcases hij_eq with ⟨rfl, rfl⟩
  have h1 := congrFun heq i₁
  have h2 := congrFun heq j₁
  have hne : j₁ ≠ i₁ := ne_of_gt hij₁
  dsimp [d8RootVec] at h1 h2
  simp only [ite_true, hne, ite_false] at h1 h2
  have hs : s₁ = s₂ := by cases s₁ <;> cases s₂ <;> simp_all
  have ht : t₁ = t₂ := by cases t₁ <;> cases t₂ <;> simp_all
  subst hs; subst ht
  rfl

/-- Computable 112-element `D₈` root finset. -/
def d8Roots : Finset (Fin 8 → ℤ) :=
  Finset.univ.map ⟨d8RootVec, d8RootVec_injective⟩

private theorem card_ordered_pairs_fin8 :
    Fintype.card {p : Fin 8 × Fin 8 // p.1 < p.2} = 28 := by
  decide

theorem d8Roots_card : d8Roots.card = 112 := by
  rw [d8Roots, Finset.card_map, Finset.card_univ, Fintype.card_prod, Fintype.card_prod,
    card_ordered_pairs_fin8, Fintype.card_bool]

/-- Sign helper `false ↦ 1, true ↦ -1` for spinor roots. -/
def spinorSign (b : Bool) : ℤ := if b then -1 else 1

/-- Explicit 128 even-parity spinor roots `(±1)^8` indexed by `Bool^7`. -/
def spinorRootVec (b : Bool × Bool × Bool × Bool × Bool × Bool × Bool) : Fin 8 → ℤ
  | ⟨0, _⟩ => spinorSign b.1
  | ⟨1, _⟩ => spinorSign b.2.1
  | ⟨2, _⟩ => spinorSign b.2.2.1
  | ⟨3, _⟩ => spinorSign b.2.2.2.1
  | ⟨4, _⟩ => spinorSign b.2.2.2.2.1
  | ⟨5, _⟩ => spinorSign b.2.2.2.2.2.1
  | ⟨6, _⟩ => spinorSign b.2.2.2.2.2.2
  | ⟨7, _⟩ =>
      spinorSign b.1 * spinorSign b.2.1 * spinorSign b.2.2.1 *
        spinorSign b.2.2.2.1 * spinorSign b.2.2.2.2.1 *
        spinorSign b.2.2.2.2.2.1 * spinorSign b.2.2.2.2.2.2

private theorem spinorSign_injective : Function.Injective spinorSign := by
  intro a b hab
  cases a <;> cases b <;> simp_all [spinorSign]

private theorem spinorRootVec_injective : Function.Injective spinorRootVec := by
  intro a b hab
  have h0 := spinorSign_injective (congrFun hab 0)
  have h1 := spinorSign_injective (congrFun hab 1)
  have h2 := spinorSign_injective (congrFun hab 2)
  have h3 := spinorSign_injective (congrFun hab 3)
  have h4 := spinorSign_injective (congrFun hab 4)
  have h5 := spinorSign_injective (congrFun hab 5)
  have h6 := spinorSign_injective (congrFun hab 6)
  rcases a with ⟨a0, a1, a2, a3, a4, a5, a6⟩
  rcases b with ⟨b0, b1, b2, b3, b4, b5, b6⟩
  dsimp at h0 h1 h2 h3 h4 h5 h6
  subst h0; subst h1; subst h2; subst h3; subst h4; subst h5; subst h6
  rfl

/-- Computable 128-element spinor root finset. -/
def spinorRoots : Finset (Fin 8 → ℤ) :=
  Finset.univ.map ⟨spinorRootVec, spinorRootVec_injective⟩

theorem spinorRoots_card : spinorRoots.card = 128 := by
  rw [spinorRoots, Finset.card_map, Finset.card_univ]
  simp only [Fintype.card_prod, Fintype.card_bool]

private theorem d8Roots_disjoint_spinorRoots : Disjoint d8Roots spinorRoots := by
  rw [Finset.disjoint_left]
  intro u hu_d8 hu_sp
  rw [d8Roots, Finset.mem_map] at hu_d8
  rw [spinorRoots, Finset.mem_map] at hu_sp
  rcases hu_d8 with ⟨x, _, rfl⟩
  rcases hu_sp with ⟨b, _, hEq⟩
  have h0 := congrFun hEq 0
  dsimp [d8RootVec, spinorRootVec, spinorSign] at h0
  split_ifs at h0 <;> norm_num at h0

/-- Computable 240-element minimal root system of the doubled `E₈` lattice (`‖u‖² = 8`),
built as `d8Roots.disjUnion spinorRoots` for fast kernel `by decide` membership checks. -/
def e8Roots : Finset (Fin 8 → ℤ) :=
  d8Roots.disjUnion spinorRoots d8Roots_disjoint_spinorRoots

/-- The doubled `E₈` root system has cardinality `240` (`112 + 128`). -/
theorem e8Roots_card : e8Roots.card = 240 := by
  rw [e8Roots, Finset.card_disjUnion, d8Roots_card, spinorRoots_card]

private theorem spinorSign_pm_one (b : Bool) : spinorSign b = 1 ∨ spinorSign b = -1 := by
  cases b <;> simp [spinorSign]

private theorem pm_one_mul {x y : ℤ} (hx : x = 1 ∨ x = -1) (hy : y = 1 ∨ y = -1) :
    x * y = 1 ∨ x * y = -1 := by
  rcases hx with rfl | rfl <;> rcases hy with rfl | rfl <;> simp

private theorem four_dvd_pm_one_congr {x y : ℤ} (hx : x = 1 ∨ x = -1) (hy : y = 1 ∨ y = -1) :
    (4 : ℤ) ∣ (1 + x * y - (x + y)) := by
  rcases hx with rfl | rfl <;> rcases hy with rfl | rfl <;> norm_num

/-- Every element of `e8Roots` lies in `e8Lattice` and has squared norm `8`. -/
theorem e8Roots_mem_lattice (u : Fin 8 → ℤ) (hu : u ∈ e8Roots) :
    u ∈ e8Lattice ∧ ∑ i : Fin 8, u i * u i = 8 := by
  rw [e8Roots, Finset.mem_disjUnion] at hu
  rcases hu with hu_d8 | hu_sp
  · rw [d8Roots, Finset.mem_map] at hu_d8
    rcases hu_d8 with ⟨⟨⟨⟨i, j⟩, hij⟩, s, t⟩, _, rfl⟩
    have hji : j ≠ i := ne_of_gt hij
    refine ⟨⟨Or.inl ?_, ?_⟩, ?_⟩
    · intro k
      dsimp [d8RootVec]
      split_ifs <;> [exact ⟨-1, by ring⟩; exact ⟨1, by ring⟩;
        exact ⟨-1, by ring⟩; exact ⟨1, by ring⟩; exact ⟨0, by ring⟩]
    · have hsum : ∑ k : Fin 8, d8RootVec (⟨(i, j), hij⟩, s, t) k =
          (if s then (-2 : ℤ) else 2) + (if t then (-2 : ℤ) else 2) := by
        rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i)]
        rw [← Finset.add_sum_erase (Finset.univ.erase i) _
          (Finset.mem_erase.mpr ⟨hji, Finset.mem_univ j⟩)]
        have hrest : ∑ k ∈ (Finset.univ.erase i).erase j,
            d8RootVec (⟨(i, j), hij⟩, s, t) k = 0 := by
          refine Finset.sum_eq_zero fun k hk => ?_
          have hkj : k ≠ j := (Finset.mem_erase.mp hk).1
          have hki : k ≠ i := (Finset.mem_erase.mp (Finset.mem_erase.mp hk).2).1
          dsimp [d8RootVec]
          simp [hki, hkj]
        rw [hrest, add_zero]
        dsimp [d8RootVec]
        simp [hji]
      change (4 : ℤ) ∣ ∑ k : Fin 8, d8RootVec (⟨(i, j), hij⟩, s, t) k
      rw [hsum]
      cases s <;> cases t <;> norm_num
    · have hnorm : ∑ k : Fin 8,
          d8RootVec (⟨(i, j), hij⟩, s, t) k * d8RootVec (⟨(i, j), hij⟩, s, t) k = 8 := by
        rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i)]
        rw [← Finset.add_sum_erase (Finset.univ.erase i) _
          (Finset.mem_erase.mpr ⟨hji, Finset.mem_univ j⟩)]
        have hrest : ∑ k ∈ (Finset.univ.erase i).erase j,
            d8RootVec (⟨(i, j), hij⟩, s, t) k * d8RootVec (⟨(i, j), hij⟩, s, t) k = 0 := by
          refine Finset.sum_eq_zero fun k hk => ?_
          have hkj : k ≠ j := (Finset.mem_erase.mp hk).1
          have hki : k ≠ i := (Finset.mem_erase.mp (Finset.mem_erase.mp hk).2).1
          dsimp [d8RootVec]
          simp [hki, hkj]
        rw [hrest, add_zero]
        dsimp [d8RootVec]
        simp only [ite_true, hji, ite_false]
        cases s <;> cases t <;> norm_num
      exact hnorm
  · rw [spinorRoots, Finset.mem_map] at hu_sp
    rcases hu_sp with ⟨⟨b0, b1, b2, b3, b4, b5, b6⟩, _, rfl⟩
    set s0 := spinorSign b0
    set s1 := spinorSign b1
    set s2 := spinorSign b2
    set s3 := spinorSign b3
    set s4 := spinorSign b4
    set s5 := spinorSign b5
    set s6 := spinorSign b6
    have hs0 := spinorSign_pm_one b0
    have hs1 := spinorSign_pm_one b1
    have hs2 := spinorSign_pm_one b2
    have hs3 := spinorSign_pm_one b3
    have hs4 := spinorSign_pm_one b4
    have hs5 := spinorSign_pm_one b5
    have hs6 := spinorSign_pm_one b6
    set s7 := s0 * s1 * s2 * s3 * s4 * s5 * s6
    have hs7 : s7 = 1 ∨ s7 = -1 :=
      pm_one_mul (pm_one_mul (pm_one_mul (pm_one_mul (pm_one_mul (pm_one_mul hs0 hs1) hs2) hs3) hs4) hs5) hs6
    have hodd_pm : ∀ x : ℤ, x = 1 ∨ x = -1 → Odd x := by
      rintro x (rfl | rfl)
      · exact ⟨0, by ring⟩
      · exact ⟨-1, by ring⟩
    refine ⟨⟨Or.inr ?_, ?_⟩, ?_⟩
    · intro k
      fin_cases k <;> exact hodd_pm _ (by assumption)
    · have hsum_eq :
          ∑ k : Fin 8, spinorRootVec (b0, b1, b2, b3, b4, b5, b6) k =
            s0 + s1 + s2 + s3 + s4 + s5 + s6 + s7 := by
        rw [Fin.sum_univ_eight]
        rfl
      change (4 : ℤ) ∣ ∑ k : Fin 8, spinorRootVec (b0, b1, b2, b3, b4, b5, b6) k
      rw [hsum_eq]
      have d01 := four_dvd_pm_one_congr hs0 hs1
      have d012 := four_dvd_pm_one_congr (pm_one_mul hs0 hs1) hs2
      have d0123 := four_dvd_pm_one_congr (pm_one_mul (pm_one_mul hs0 hs1) hs2) hs3
      have d01234 := four_dvd_pm_one_congr
        (pm_one_mul (pm_one_mul (pm_one_mul hs0 hs1) hs2) hs3) hs4
      have d012345 := four_dvd_pm_one_congr
        (pm_one_mul (pm_one_mul (pm_one_mul (pm_one_mul hs0 hs1) hs2) hs3) hs4) hs5
      have d0123456 := four_dvd_pm_one_congr
        (pm_one_mul (pm_one_mul (pm_one_mul (pm_one_mul (pm_one_mul hs0 hs1) hs2) hs3) hs4) hs5) hs6
      have hcomb : (4 : ℤ) ∣ (6 + s7 - (s0 + s1 + s2 + s3 + s4 + s5 + s6)) := by
        have htot := dvd_add (dvd_add (dvd_add d01 d012) (dvd_add d0123 d01234))
          (dvd_add d012345 d0123456)
        convert htot using 1
        dsimp [s7]
        ring
      have h2s7 : (4 : ℤ) ∣ (6 + 2 * s7) := by
        rcases hs7 with h7 | h7 <;> [rw [h7]; rw [h7]] <;> norm_num
      have hsub := dvd_sub h2s7 hcomb
      convert hsub using 1
      ring
    · have hsq_pm : ∀ x : ℤ, x = 1 ∨ x = -1 → x * x = 1 := by
        rintro x (rfl | rfl) <;> norm_num
      rw [Fin.sum_univ_eight]
      change s0 * s0 + s1 * s1 + s2 * s2 + s3 * s3 + s4 * s4 + s5 * s5 + s6 * s6 + s7 * s7 = 8
      rw [hsq_pm s0 hs0, hsq_pm s1 hs1, hsq_pm s2 hs2, hsq_pm s3 hs3,
        hsq_pm s4 hs4, hsq_pm s5 hs5, hsq_pm s6 hs6, hsq_pm s7 hs7]
      norm_num

/-- Permutation action on `GolayConstructionA.IntegerWord24`. -/
def permuteIntWord (σ : Equiv.Perm (Fin 24)) (x : GolayConstructionA.IntegerWord24) :
    GolayConstructionA.IntegerWord24 :=
  fun i => x (σ.symm i)

/-- Concatenation of three `Fin 8 → ℤ` blocks into a `24`-coordinate integer word. -/
def concat3Int (u0 u1 u2 : Fin 8 → ℤ) : GolayConstructionA.IntegerWord24 :=
  fun i =>
    if h0 : i.val < 8 then u0 ⟨i.val, h0⟩
    else if h1 : i.val < 16 then u1 ⟨i.val - 8, by omega⟩
    else u2 ⟨i.val - 16, by omega⟩

private theorem concat3Int_lt8 {u0 u1 u2 : Fin 8 → ℤ} {i : Fin 24} (h : i.val < 8) :
    concat3Int u0 u1 u2 i = u0 ⟨i.val, h⟩ := by
  simp [concat3Int, h]

private theorem concat3Int_8_16 {u0 u1 u2 : Fin 8 → ℤ} {i : Fin 24}
    (h0 : ¬ i.val < 8) (h1 : i.val < 16) :
    concat3Int u0 u1 u2 i = u1 ⟨i.val - 8, by omega⟩ := by
  simp [concat3Int, h0, h1]

private theorem concat3Int_ge16 {u0 u1 u2 : Fin 8 → ℤ} {i : Fin 24}
    (h0 : ¬ i.val < 8) (h1 : ¬ i.val < 16) :
    concat3Int u0 u1 u2 i = u2 ⟨i.val - 16, by omega⟩ := by
  simp [concat3Int, h0, h1]

private def fin24To3x8 : Fin 24 ≃ Fin 3 × Fin 8 where
  toFun i := (⟨i.val / 8, by omega⟩, ⟨i.val % 8, by omega⟩)
  invFun p := ⟨8 * p.1.val + p.2.val, by omega⟩
  left_inv i := by
    ext
    dsimp
    omega
  right_inv p := by
    rcases p with ⟨b, j⟩
    ext <;> dsimp <;> omega

private theorem sum_fin24_split3 (f0 f1 f2 : Fin 8 → ℤ) :
    (∑ i : Fin 24, concat3Int f0 f1 f2 i) =
      (∑ j : Fin 8, f0 j) + (∑ j : Fin 8, f1 j) + (∑ j : Fin 8, f2 j) := by
  rw [← Equiv.sum_comp fin24To3x8.symm]
  rw [Fintype.sum_prod_type, Fin.sum_univ_three]
  have h0 : ∀ j : Fin 8, concat3Int f0 f1 f2 (fin24To3x8.symm (0, j)) = f0 j := by
    intro j
    have hj := j.isLt
    rw [concat3Int_lt8 (by dsimp [fin24To3x8]; omega)]
    congr 1; ext; dsimp [fin24To3x8]; omega
  have h1 : ∀ j : Fin 8, concat3Int f0 f1 f2 (fin24To3x8.symm (1, j)) = f1 j := by
    intro j
    have hj := j.isLt
    rw [concat3Int_8_16 (by dsimp [fin24To3x8]; omega) (by dsimp [fin24To3x8]; omega)]
    congr 1; ext; dsimp [fin24To3x8]; omega
  have h2 : ∀ j : Fin 8, concat3Int f0 f1 f2 (fin24To3x8.symm (2, j)) = f2 j := by
    intro j
    have hj := j.isLt
    rw [concat3Int_ge16 (by dsimp [fin24To3x8]; omega) (by dsimp [fin24To3x8]; omega)]
    congr 1; ext; dsimp [fin24To3x8]; omega
  simp only [h0, h1, h2]

private theorem coordinateSum_permuteIntWord_concat3Int
    (σ : Equiv.Perm (Fin 24)) (u0 u1 u2 : Fin 8 → ℤ) :
    coordinateSum (permuteIntWord σ (concat3Int u0 u1 u2)) =
      (∑ j : Fin 8, u0 j) + (∑ j : Fin 8, u1 j) + (∑ j : Fin 8, u2 j) := by
  dsimp [coordinateSum, permuteIntWord]
  rw [Equiv.sum_comp σ.symm (concat3Int u0 u1 u2)]
  exact sum_fin24_split3 u0 u1 u2

private theorem normSqNumerator_permuteIntWord_concat3Int
    (σ : Equiv.Perm (Fin 24)) (u0 u1 u2 : Fin 8 → ℤ) :
    normSqNumerator (permuteIntWord σ (concat3Int u0 u1 u2)) =
      (∑ j : Fin 8, u0 j * u0 j) + (∑ j : Fin 8, u1 j * u1 j) +
        (∑ j : Fin 8, u2 j * u2 j) := by
  dsimp [normSqNumerator, permuteIntWord]
  rw [Equiv.sum_comp σ.symm (fun i => concat3Int u0 u1 u2 i * concat3Int u0 u1 u2 i)]
  have hmul :
      (fun i : Fin 24 => concat3Int u0 u1 u2 i * concat3Int u0 u1 u2 i) =
        concat3Int (fun j => u0 j * u0 j) (fun j => u1 j * u1 j) (fun j => u2 j * u2 j) := by
    funext i
    dsimp [concat3Int]
    split_ifs <;> rfl
  rw [hmul]
  exact sum_fin24_split3 _ _ _

/-- Integral coordinate inner-product numerator on `GolayConstructionA.IntegerWord24`
(defined locally to decouple from upstream `LeechEvenIntegral`). -/
def innerNumerator (a b : GolayConstructionA.IntegerWord24) : ℤ := ∑ i, a i * b i

private theorem innerNumerator_permuteIntWord_concat3Int
    (σ : Equiv.Perm (Fin 24)) (u0 u1 u2 v0 v1 v2 : Fin 8 → ℤ) :
    innerNumerator
        (permuteIntWord σ (concat3Int u0 u1 u2))
        (permuteIntWord σ (concat3Int v0 v1 v2)) =
      (∑ j : Fin 8, u0 j * v0 j) + (∑ j : Fin 8, u1 j * v1 j) +
        (∑ j : Fin 8, u2 j * v2 j) := by
  dsimp [innerNumerator, permuteIntWord]
  rw [Equiv.sum_comp σ.symm (fun i => concat3Int u0 u1 u2 i * concat3Int v0 v1 v2 i)]
  have hmul :
      (fun i : Fin 24 => concat3Int u0 u1 u2 i * concat3Int v0 v1 v2 i) =
        concat3Int (fun j => u0 j * v0 j) (fun j => u1 j * v1 j) (fun j => u2 j * v2 j) := by
    funext i
    dsimp [concat3Int]
    split_ifs <;> rfl
  rw [hmul]
  exact sum_fin24_split3 _ _ _

private theorem e8_half_sum_even_of_even {u : Fin 8 → ℤ}
    (hsum : (4 : ℤ) ∣ ∑ j : Fin 8, u j)
    (z : Fin 8 → ℤ) (hz : ∀ j : Fin 8, u j = 2 * z j) :
    Even (∑ j : Fin 8, z j) := by
  rcases hsum with ⟨k, hk⟩
  have h2 : ∑ j : Fin 8, u j = 2 * ∑ j : Fin 8, z j := by
    calc
      ∑ j : Fin 8, u j = ∑ j : Fin 8, 2 * z j := Finset.sum_congr rfl fun j _ => hz j
      _ = 2 * ∑ j : Fin 8, z j := by rw [Finset.mul_sum]
  rw [h2] at hk
  have hz_eq : ∑ j : Fin 8, z j = 2 * k := by linarith
  exact ⟨k, by rw [hz_eq]; ring⟩

private theorem e8_half_sum_even_of_odd {u : Fin 8 → ℤ}
    (hsum : (4 : ℤ) ∣ ∑ j : Fin 8, u j)
    (z : Fin 8 → ℤ) (hz : ∀ j : Fin 8, u j = 2 * z j + 1) :
    Even (∑ j : Fin 8, z j) := by
  rcases hsum with ⟨k, hk⟩
  have h2 : ∑ j : Fin 8, u j = 2 * (∑ j : Fin 8, z j) + 8 := by
    calc
      ∑ j : Fin 8, u j = ∑ j : Fin 8, (2 * z j + 1) := Finset.sum_congr rfl fun j _ => hz j
      _ = (∑ j : Fin 8, 2 * z j) + ∑ _j : Fin 8, (1 : ℤ) := Finset.sum_add_distrib
      _ = 2 * (∑ j : Fin 8, z j) + 8 := by rw [Finset.mul_sum]; simp
  rw [h2] at hk
  have hz_eq : ∑ j : Fin 8, z j = 2 * (k - 2) := by linarith
  exact ⟨k - 2, by rw [hz_eq]; ring⟩

private theorem permuteIntWord_concat3Int_block0_mem (u : e8Lattice) :
    permuteIntWord turynPerm (concat3Int (fun j => 2 * u.1 j) 0 0) ∈ numerator := by
  rcases u.2 with ⟨hpar, hsum⟩
  rcases hpar with heven | hodd
  · choose z hz0 using heven
    have hz : ∀ j : Fin 8, u.1 j = 2 * z j := fun j => by
      have h := hz0 j; linarith
    have hsum_even : Even (∑ j : Fin 8, z j) :=
      e8_half_sum_even_of_even hsum z hz
    have hcoord : Even (coordinateSum (permuteIntWord turynPerm (concat3Int z 0 0))) := by
      rw [coordinateSum_permuteIntWord_concat3Int]
      simpa using hsum_even
    have heq :
        permuteIntWord turynPerm (concat3Int (fun j => 2 * u.1 j) 0 0) =
          evenNumerator 0 (permuteIntWord turynPerm (concat3Int z 0 0)) := by
      funext i
      dsimp [evenNumerator, permuteIntWord]
      by_cases h0 : (turynPerm.symm i).val < 8
      · rw [concat3Int_lt8 h0, concat3Int_lt8 h0, hz ⟨(turynPerm.symm i).val, h0⟩]
        simp [LeechLattice.wordLift_zero]; ring
      · by_cases h1 : (turynPerm.symm i).val < 16
        · rw [concat3Int_8_16 h0 h1, concat3Int_8_16 h0 h1]
          simp [LeechLattice.wordLift_zero]
        · rw [concat3Int_ge16 h0 h1, concat3Int_ge16 h0 h1]
          simp [LeechLattice.wordLift_zero]
    rw [heq]
    exact LeechLattice.evenNumerator_mem ExtendedBinaryGolay.codeSubmodule.zero_mem hcoord
  · choose z hz0 using hodd
    have hz : ∀ j : Fin 8, u.1 j = 2 * z j + 1 := fun j => by
      have h := hz0 j; linarith
    have hsum_even : Even (∑ j : Fin 8, z j) :=
      e8_half_sum_even_of_odd hsum z hz
    have hcoord : Even (coordinateSum (permuteIntWord turynPerm (concat3Int z 0 0))) := by
      rw [coordinateSum_permuteIntWord_concat3Int]
      simpa using hsum_even
    have heq :
        permuteIntWord turynPerm (concat3Int (fun j => 2 * u.1 j) 0 0) =
          evenNumerator frameOctad0 (permuteIntWord turynPerm (concat3Int z 0 0)) := by
      funext i
      by_cases h0 : (turynPerm.symm i).val < 8
      · have hbit : frameOctad0 i = 1 := by
          simp [frameOctad0, TurynGolayBitwordSyndrome.permuteWord,
            TurynGolayBitwordSyndrome.concat3, TurynGolayBitwordSyndrome.allOnes8, h0]
        dsimp [evenNumerator, permuteIntWord, LeechLattice.wordLift]
        rw [concat3Int_lt8 h0, concat3Int_lt8 h0, hbit]
        simp only [LeechLattice.bitLift, one_ne_zero, ↓reduceIte]
        rw [hz ⟨(turynPerm.symm i).val, h0⟩]
        ring
      · by_cases h1 : (turynPerm.symm i).val < 16
        · have hbit : frameOctad0 i = 0 := by
            simp [frameOctad0, TurynGolayBitwordSyndrome.permuteWord,
              TurynGolayBitwordSyndrome.concat3, h0, h1]
          dsimp [evenNumerator, permuteIntWord, LeechLattice.wordLift]
          rw [concat3Int_8_16 h0 h1, concat3Int_8_16 h0 h1, hbit]
          simp [LeechLattice.bitLift]
        · have hbit : frameOctad0 i = 0 := by
            simp [frameOctad0, TurynGolayBitwordSyndrome.permuteWord,
              TurynGolayBitwordSyndrome.concat3, h0, h1]
          dsimp [evenNumerator, permuteIntWord, LeechLattice.wordLift]
          rw [concat3Int_ge16 h0 h1, concat3Int_ge16 h0 h1, hbit]
          simp [LeechLattice.bitLift]
    rw [heq]
    exact LeechLattice.evenNumerator_mem
      TurynGolayBitwordSyndrome.frameOctad0_mem_codeSubmodule hcoord

private theorem permuteIntWord_concat3Int_block1_mem (u : e8Lattice) :
    permuteIntWord turynPerm (concat3Int 0 (fun j => 2 * u.1 j) 0) ∈ numerator := by
  rcases u.2 with ⟨hpar, hsum⟩
  rcases hpar with heven | hodd
  · choose z hz0 using heven
    have hz : ∀ j : Fin 8, u.1 j = 2 * z j := fun j => by
      have h := hz0 j; linarith
    have hsum_even : Even (∑ j : Fin 8, z j) :=
      e8_half_sum_even_of_even hsum z hz
    have hcoord : Even (coordinateSum (permuteIntWord turynPerm (concat3Int 0 z 0))) := by
      rw [coordinateSum_permuteIntWord_concat3Int]
      simpa using hsum_even
    have heq :
        permuteIntWord turynPerm (concat3Int 0 (fun j => 2 * u.1 j) 0) =
          evenNumerator 0 (permuteIntWord turynPerm (concat3Int 0 z 0)) := by
      funext i
      dsimp [evenNumerator, permuteIntWord]
      by_cases h0 : (turynPerm.symm i).val < 8
      · rw [concat3Int_lt8 h0, concat3Int_lt8 h0]
        simp [LeechLattice.wordLift_zero]
      · by_cases h1 : (turynPerm.symm i).val < 16
        · rw [concat3Int_8_16 h0 h1, concat3Int_8_16 h0 h1, hz ⟨(turynPerm.symm i).val - 8, by omega⟩]
          simp [LeechLattice.wordLift_zero]; ring
        · rw [concat3Int_ge16 h0 h1, concat3Int_ge16 h0 h1]
          simp [LeechLattice.wordLift_zero]
    rw [heq]
    exact LeechLattice.evenNumerator_mem ExtendedBinaryGolay.codeSubmodule.zero_mem hcoord
  · choose z hz0 using hodd
    have hz : ∀ j : Fin 8, u.1 j = 2 * z j + 1 := fun j => by
      have h := hz0 j; linarith
    have hsum_even : Even (∑ j : Fin 8, z j) :=
      e8_half_sum_even_of_odd hsum z hz
    have hcoord : Even (coordinateSum (permuteIntWord turynPerm (concat3Int 0 z 0))) := by
      rw [coordinateSum_permuteIntWord_concat3Int]
      simpa using hsum_even
    have heq :
        permuteIntWord turynPerm (concat3Int 0 (fun j => 2 * u.1 j) 0) =
          evenNumerator frameOctad1 (permuteIntWord turynPerm (concat3Int 0 z 0)) := by
      funext i
      by_cases h0 : (turynPerm.symm i).val < 8
      · have hbit : frameOctad1 i = 0 := by
          simp [frameOctad1, TurynGolayBitwordSyndrome.permuteWord,
            TurynGolayBitwordSyndrome.concat3, h0]
        dsimp [evenNumerator, permuteIntWord, LeechLattice.wordLift]
        rw [concat3Int_lt8 h0, concat3Int_lt8 h0, hbit]
        simp [LeechLattice.bitLift]
      · by_cases h1 : (turynPerm.symm i).val < 16
        · have hbit : frameOctad1 i = 1 := by
            simp [frameOctad1, TurynGolayBitwordSyndrome.permuteWord,
              TurynGolayBitwordSyndrome.concat3, TurynGolayBitwordSyndrome.allOnes8, h0, h1]
          dsimp [evenNumerator, permuteIntWord, LeechLattice.wordLift]
          rw [concat3Int_8_16 h0 h1, concat3Int_8_16 h0 h1, hbit]
          simp only [LeechLattice.bitLift, one_ne_zero, ↓reduceIte]
          rw [hz ⟨(turynPerm.symm i).val - 8, by omega⟩]
          ring
        · have hbit : frameOctad1 i = 0 := by
            simp [frameOctad1, TurynGolayBitwordSyndrome.permuteWord,
              TurynGolayBitwordSyndrome.concat3, h0, h1]
          dsimp [evenNumerator, permuteIntWord, LeechLattice.wordLift]
          rw [concat3Int_ge16 h0 h1, concat3Int_ge16 h0 h1, hbit]
          simp [LeechLattice.bitLift]
    rw [heq]
    exact LeechLattice.evenNumerator_mem
      TurynGolayBitwordSyndrome.frameOctad1_mem_codeSubmodule hcoord

private theorem permuteIntWord_concat3Int_block2_mem (u : e8Lattice) :
    permuteIntWord turynPerm (concat3Int 0 0 (fun j => 2 * u.1 j)) ∈ numerator := by
  rcases u.2 with ⟨hpar, hsum⟩
  rcases hpar with heven | hodd
  · choose z hz0 using heven
    have hz : ∀ j : Fin 8, u.1 j = 2 * z j := fun j => by
      have h := hz0 j; linarith
    have hsum_even : Even (∑ j : Fin 8, z j) :=
      e8_half_sum_even_of_even hsum z hz
    have hcoord : Even (coordinateSum (permuteIntWord turynPerm (concat3Int 0 0 z))) := by
      rw [coordinateSum_permuteIntWord_concat3Int]
      simpa using hsum_even
    have heq :
        permuteIntWord turynPerm (concat3Int 0 0 (fun j => 2 * u.1 j)) =
          evenNumerator 0 (permuteIntWord turynPerm (concat3Int 0 0 z)) := by
      funext i
      dsimp [evenNumerator, permuteIntWord]
      by_cases h0 : (turynPerm.symm i).val < 8
      · rw [concat3Int_lt8 h0, concat3Int_lt8 h0]
        simp [LeechLattice.wordLift_zero]
      · by_cases h1 : (turynPerm.symm i).val < 16
        · rw [concat3Int_8_16 h0 h1, concat3Int_8_16 h0 h1]
          simp [LeechLattice.wordLift_zero]
        · rw [concat3Int_ge16 h0 h1, concat3Int_ge16 h0 h1, hz ⟨(turynPerm.symm i).val - 16, by omega⟩]
          simp [LeechLattice.wordLift_zero]; ring
    rw [heq]
    exact LeechLattice.evenNumerator_mem ExtendedBinaryGolay.codeSubmodule.zero_mem hcoord
  · choose z hz0 using hodd
    have hz : ∀ j : Fin 8, u.1 j = 2 * z j + 1 := fun j => by
      have h := hz0 j; linarith
    have hsum_even : Even (∑ j : Fin 8, z j) :=
      e8_half_sum_even_of_odd hsum z hz
    have hcoord : Even (coordinateSum (permuteIntWord turynPerm (concat3Int 0 0 z))) := by
      rw [coordinateSum_permuteIntWord_concat3Int]
      simpa using hsum_even
    have heq :
        permuteIntWord turynPerm (concat3Int 0 0 (fun j => 2 * u.1 j)) =
          evenNumerator frameOctad2 (permuteIntWord turynPerm (concat3Int 0 0 z)) := by
      funext i
      by_cases h0 : (turynPerm.symm i).val < 8
      · have hbit : frameOctad2 i = 0 := by
          simp [frameOctad2, TurynGolayBitwordSyndrome.permuteWord,
            TurynGolayBitwordSyndrome.concat3, h0]
        dsimp [evenNumerator, permuteIntWord, LeechLattice.wordLift]
        rw [concat3Int_lt8 h0, concat3Int_lt8 h0, hbit]
        simp [LeechLattice.bitLift]
      · by_cases h1 : (turynPerm.symm i).val < 16
        · have hbit : frameOctad2 i = 0 := by
            simp [frameOctad2, TurynGolayBitwordSyndrome.permuteWord,
              TurynGolayBitwordSyndrome.concat3, h0, h1]
          dsimp [evenNumerator, permuteIntWord, LeechLattice.wordLift]
          rw [concat3Int_8_16 h0 h1, concat3Int_8_16 h0 h1, hbit]
          simp [LeechLattice.bitLift]
        · have hbit : frameOctad2 i = 1 := by
            simp [frameOctad2, TurynGolayBitwordSyndrome.permuteWord,
              TurynGolayBitwordSyndrome.concat3, TurynGolayBitwordSyndrome.allOnes8, h0, h1]
          dsimp [evenNumerator, permuteIntWord, LeechLattice.wordLift]
          rw [concat3Int_ge16 h0 h1, concat3Int_ge16 h0 h1, hbit]
          simp only [LeechLattice.bitLift, one_ne_zero, ↓reduceIte]
          rw [hz ⟨(turynPerm.symm i).val - 16, by omega⟩]
          ring
    rw [heq]
    exact LeechLattice.evenNumerator_mem
      TurynGolayBitwordSyndrome.frameOctad2_mem_codeSubmodule hcoord

/-- Embedding of `e8Lattice` onto Turyn block `0` (`frameOctad0`) inside `Λ₂₄`. -/
def e8BlockEmbed0 : e8Lattice →+ LeechLattice.numeratorAddSubgroup where
  toFun u :=
    ⟨permuteIntWord turynPerm (concat3Int (fun j => 2 * u.1 j) 0 0),
      permuteIntWord_concat3Int_block0_mem u⟩
  map_zero' := by
    ext i
    dsimp [permuteIntWord, concat3Int]
    split_ifs <;> simp
  map_add' u v := by
    ext i
    simp only [AddSubgroup.coe_add, Pi.add_apply]
    dsimp [permuteIntWord, concat3Int]
    split_ifs <;> ring

/-- Embedding of `e8Lattice` onto Turyn block `1` (`frameOctad1`) inside `Λ₂₄`. -/
def e8BlockEmbed1 : e8Lattice →+ LeechLattice.numeratorAddSubgroup where
  toFun u :=
    ⟨permuteIntWord turynPerm (concat3Int 0 (fun j => 2 * u.1 j) 0),
      permuteIntWord_concat3Int_block1_mem u⟩
  map_zero' := by
    ext i
    dsimp [permuteIntWord, concat3Int]
    split_ifs <;> simp
  map_add' u v := by
    ext i
    simp only [AddSubgroup.coe_add, Pi.add_apply]
    dsimp [permuteIntWord, concat3Int]
    split_ifs <;> ring

/-- Embedding of `e8Lattice` onto Turyn block `2` (`frameOctad2`) inside `Λ₂₄`. -/
def e8BlockEmbed2 : e8Lattice →+ LeechLattice.numeratorAddSubgroup where
  toFun u :=
    ⟨permuteIntWord turynPerm (concat3Int 0 0 (fun j => 2 * u.1 j)),
      permuteIntWord_concat3Int_block2_mem u⟩
  map_zero' := by
    ext i
    dsimp [permuteIntWord, concat3Int]
    split_ifs <;> simp
  map_add' u v := by
    ext i
    simp only [AddSubgroup.coe_add, Pi.add_apply]
    dsimp [permuteIntWord, concat3Int]
    split_ifs <;> ring

/-- `e8BlockEmbed0` multiplies squared norms by `4` (sending norm-8 `E₈` roots to norm-32 Leech
vectors, i.e. norm `4` after `1 / √8` scaling). -/
theorem e8BlockEmbed0_normSqNumerator (u : e8Lattice) :
    normSqNumerator (e8BlockEmbed0 u).1 = 4 * ∑ i : Fin 8, u.1 i * u.1 i := by
  change normSqNumerator (permuteIntWord turynPerm (concat3Int (fun j => 2 * u.1 j) 0 0)) = _
  rw [normSqNumerator_permuteIntWord_concat3Int]
  simp only [Pi.zero_apply, mul_zero, Finset.sum_const_zero, add_zero]
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  ring

/-- `e8BlockEmbed1` multiplies squared norms by `4`. -/
theorem e8BlockEmbed1_normSqNumerator (u : e8Lattice) :
    normSqNumerator (e8BlockEmbed1 u).1 = 4 * ∑ i : Fin 8, u.1 i * u.1 i := by
  change normSqNumerator (permuteIntWord turynPerm (concat3Int 0 (fun j => 2 * u.1 j) 0)) = _
  rw [normSqNumerator_permuteIntWord_concat3Int]
  simp only [Pi.zero_apply, mul_zero, Finset.sum_const_zero, zero_add, add_zero]
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  ring

/-- `e8BlockEmbed2` multiplies squared norms by `4`. -/
theorem e8BlockEmbed2_normSqNumerator (u : e8Lattice) :
    normSqNumerator (e8BlockEmbed2 u).1 = 4 * ∑ i : Fin 8, u.1 i * u.1 i := by
  change normSqNumerator (permuteIntWord turynPerm (concat3Int 0 0 (fun j => 2 * u.1 j))) = _
  rw [normSqNumerator_permuteIntWord_concat3Int]
  simp only [Pi.zero_apply, mul_zero, Finset.sum_const_zero, zero_add]
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  ring

/-- Images of the three Turyn-aligned `E₈` block embeddings are pairwise orthogonal. -/
theorem e8BlockEmbed_orthogonal (u v : e8Lattice) :
    innerNumerator (e8BlockEmbed0 u).1 (e8BlockEmbed1 v).1 = 0 ∧
    innerNumerator (e8BlockEmbed0 u).1 (e8BlockEmbed2 v).1 = 0 ∧
    innerNumerator (e8BlockEmbed1 u).1 (e8BlockEmbed2 v).1 = 0 := by
  refine ⟨?_, ?_, ?_⟩
  · change innerNumerator
      (permuteIntWord turynPerm (concat3Int (fun j => 2 * u.1 j) 0 0))
      (permuteIntWord turynPerm (concat3Int 0 (fun j => 2 * v.1 j) 0)) = 0
    rw [innerNumerator_permuteIntWord_concat3Int]
    simp
  · change innerNumerator
      (permuteIntWord turynPerm (concat3Int (fun j => 2 * u.1 j) 0 0))
      (permuteIntWord turynPerm (concat3Int 0 0 (fun j => 2 * v.1 j))) = 0
    rw [innerNumerator_permuteIntWord_concat3Int]
    simp
  · change innerNumerator
      (permuteIntWord turynPerm (concat3Int 0 (fun j => 2 * u.1 j) 0))
      (permuteIntWord turynPerm (concat3Int 0 0 (fun j => 2 * v.1 j))) = 0
    rw [innerNumerator_permuteIntWord_concat3Int]
    simp

/-- Direct-sum homomorphism `(e8Lattice × e8Lattice × e8Lattice) →+ Λ₂₄`. -/
def e8TripleEmbed :
    (e8Lattice × e8Lattice × e8Lattice) →+ LeechLattice.numeratorAddSubgroup where
  toFun t := e8BlockEmbed0 t.1 + e8BlockEmbed1 t.2.1 + e8BlockEmbed2 t.2.2
  map_zero' := by simp
  map_add' t₁ t₂ := by
    simp only [Prod.fst_add, Prod.snd_add, map_add]
    abel

private theorem e8TripleEmbed_val_eq (t : e8Lattice × e8Lattice × e8Lattice) :
    (e8TripleEmbed t).1 =
      permuteIntWord turynPerm
        (concat3Int (fun j => 2 * t.1.1 j) (fun j => 2 * t.2.1.1 j) (fun j => 2 * t.2.2.1 j)) := by
  funext i
  simp only [e8TripleEmbed, AddMonoidHom.coe_mk, ZeroHom.coe_mk, AddSubgroup.coe_add,
    Pi.add_apply]
  dsimp [e8BlockEmbed0, e8BlockEmbed1, e8BlockEmbed2, permuteIntWord, concat3Int]
  split_ifs <;> simp

/-- `e8TripleEmbed` is injective on `e8Lattice × e8Lattice × e8Lattice`. -/
theorem e8TripleEmbed_injective : Function.Injective e8TripleEmbed := by
  intro t₁ t₂ hEq
  have hval : (e8TripleEmbed t₁).1 = (e8TripleEmbed t₂).1 := congrArg Subtype.val hEq
  rw [e8TripleEmbed_val_eq, e8TripleEmbed_val_eq] at hval
  have hconc :
      concat3Int (fun j => 2 * t₁.1.1 j) (fun j => 2 * t₁.2.1.1 j) (fun j => 2 * t₁.2.2.1 j) =
        concat3Int (fun j => 2 * t₂.1.1 j) (fun j => 2 * t₂.2.1.1 j) (fun j => 2 * t₂.2.2.1 j) := by
    funext i
    have hi := congrFun hval (turynPerm i)
    simpa [permuteIntWord] using hi
  have h0 : t₁.1 = t₂.1 := by
    ext j
    have hj := congrFun hconc ⟨j.val, by omega⟩
    rw [concat3Int_lt8 j.isLt, concat3Int_lt8 j.isLt] at hj
    exact mul_left_cancel₀ (by norm_num) hj
  have h1 : t₁.2.1 = t₂.2.1 := by
    ext j
    have hj := congrFun hconc ⟨j.val + 8, by omega⟩
    have hn0 : ¬ (j.val + 8 < 8) := by omega
    have hlt16 : j.val + 8 < 16 := by omega
    rw [concat3Int_8_16 hn0 hlt16, concat3Int_8_16 hn0 hlt16] at hj
    have hsub : (⟨j.val + 8 - 8, by omega⟩ : Fin 8) = j := by
      ext; dsimp; omega
    rw [hsub] at hj
    exact mul_left_cancel₀ (by norm_num) hj
  have h2 : t₁.2.2 = t₂.2.2 := by
    ext j
    have hj := congrFun hconc ⟨j.val + 16, by omega⟩
    have hn0 : ¬ (j.val + 16 < 8) := by omega
    have hn1 : ¬ (j.val + 16 < 16) := by omega
    rw [concat3Int_ge16 hn0 hn1, concat3Int_ge16 hn0 hn1] at hj
    have hsub : (⟨j.val + 16 - 16, by omega⟩ : Fin 8) = j := by
      ext; dsimp; omega
    rw [hsub] at hj
    exact mul_left_cancel₀ (by norm_num) hj
  exact Prod.ext h0 (Prod.ext h1 h2)

/-- Pythagorean norm additivity across the three orthogonal `E₈` blocks in `Λ₂₄`. -/
theorem e8TripleEmbed_normSqNumerator (t : e8Lattice × e8Lattice × e8Lattice) :
    normSqNumerator (e8TripleEmbed t).1 =
      normSqNumerator (e8BlockEmbed0 t.1).1 +
        normSqNumerator (e8BlockEmbed1 t.2.1).1 +
        normSqNumerator (e8BlockEmbed2 t.2.2).1 := by
  rw [e8TripleEmbed_val_eq, normSqNumerator_permuteIntWord_concat3Int,
    e8BlockEmbed0_normSqNumerator, e8BlockEmbed1_normSqNumerator, e8BlockEmbed2_normSqNumerator]
  simp only [Finset.mul_sum]
  congr 1
  · congr 1
    · refine Finset.sum_congr rfl fun j _ => ?_; ring
    · refine Finset.sum_congr rfl fun j _ => ?_; ring
  · refine Finset.sum_congr rfl fun j _ => ?_; ring

end E8Embedding

/-! ## Section 3: Turyn `3 × 8` 5-Graded KKT Symmetry Closure (F6) -/

section FiveGradedClosure

open InfoGeometry.OperatorAlgebra.WeylWeightBalance
open InfoGeometry.OperatorAlgebra.PeirceSpine.ThreeHorizonHodgeDecompositionPoset
open InfoGeometry.OperatorAlgebra.PeirceSpine.ThreeHorizonIntegerFiveGradingBridge
open InfoGeometry.OperatorAlgebra.PeirceSpine.ParabolicMaurerCartanAndBruhatTransportPoset
open InfoGeometry.Canonical.RelativisticFMD5Graded

/-- Computable Turyn-aligned bijection `Fin 24 ≃ Fin 4 × Fin 6` splitting each rank-8 Turyn
block (`b = t / 8 ∈ {0, 1, 2}`) into 4 copies of a `Fin 2` horizon
(`c = (t % 8) / 2`, `s = t % 2`, `i = 2 * b + s`). -/
def turynToFiber6 : Fin 24 ≃ Fin 4 × Fin 6 where
  toFun k :=
    let t := turynPerm.symm k
    (⟨(t.val % 8) / 2, by omega⟩, ⟨2 * (t.val / 8) + t.val % 2, by omega⟩)
  invFun p :=
    turynPerm ⟨8 * (p.2.val / 2) + 2 * p.1.val + p.2.val % 2, by omega⟩
  left_inv k := by
    dsimp only
    have ht : (⟨8 * ((2 * ((turynPerm.symm k).val / 8) + (turynPerm.symm k).val % 2) / 2) +
        2 * (((turynPerm.symm k).val % 8) / 2) +
        (2 * ((turynPerm.symm k).val / 8) + (turynPerm.symm k).val % 2) % 2,
        by omega⟩ : Fin 24) = turynPerm.symm k := by
      apply Fin.ext
      dsimp
      omega
    rw [ht, Equiv.apply_symm_apply]
  right_inv p := by
    rcases p with ⟨c, i⟩
    have hsymm :
        turynPerm.symm (turynPerm ⟨8 * (i.val / 2) + 2 * c.val + i.val % 2, by omega⟩) =
          ⟨8 * (i.val / 2) + 2 * c.val + i.val % 2, by omega⟩ :=
      Equiv.symm_apply_apply _ _
    dsimp only
    simp only [hsymm]
    ext <;> dsimp <;> omega

noncomputable section

/-- Orthogonal rank-8 projector onto Turyn block `0` (`frameOctad0` / `e8BlockEmbed0`). -/
def P0_24 : Matrix (Fin 24) (Fin 24) ℝ :=
  Matrix.diagonal fun i => if (turynPerm.symm i).val < 8 then 1 else 0

/-- Orthogonal rank-8 projector onto Turyn block `1` (`frameOctad1` / `e8BlockEmbed1`). -/
def P1_24 : Matrix (Fin 24) (Fin 24) ℝ :=
  Matrix.diagonal fun i =>
    if 8 ≤ (turynPerm.symm i).val ∧ (turynPerm.symm i).val < 16 then 1 else 0

/-- Orthogonal rank-8 projector onto Turyn block `2` (`frameOctad2` / `e8BlockEmbed2`). -/
def P2_24 : Matrix (Fin 24) (Fin 24) ℝ :=
  Matrix.diagonal fun i => if 16 ≤ (turynPerm.symm i).val then 1 else 0

/-- `P0_24, P1_24, P2_24` form a complete set of three mutually orthogonal rank-8 projectors
summing to `1` in `M₂₄(ℝ)`. -/
theorem projectors_orthogonal_sum_trace :
    P0_24 * P0_24 = P0_24 ∧ P1_24 * P1_24 = P1_24 ∧ P2_24 * P2_24 = P2_24 ∧
    P0_24 * P1_24 = 0 ∧ P0_24 * P2_24 = 0 ∧ P1_24 * P2_24 = 0 ∧
    P1_24 * P0_24 = 0 ∧ P2_24 * P0_24 = 0 ∧ P2_24 * P1_24 = 0 ∧
    P0_24 + P1_24 + P2_24 = 1 ∧
    Matrix.trace P0_24 = 8 ∧ Matrix.trace P1_24 = 8 ∧ Matrix.trace P2_24 = 8 := by
  have h00 : P0_24 * P0_24 = P0_24 := by
    dsimp [P0_24]; rw [Matrix.diagonal_mul_diagonal]; congr 1; funext i; split_ifs <;> norm_num
  have h11 : P1_24 * P1_24 = P1_24 := by
    dsimp [P1_24]; rw [Matrix.diagonal_mul_diagonal]; congr 1; funext i; split_ifs <;> norm_num
  have h22 : P2_24 * P2_24 = P2_24 := by
    dsimp [P2_24]; rw [Matrix.diagonal_mul_diagonal]; congr 1; funext i; split_ifs <;> norm_num
  have h01 : P0_24 * P1_24 = 0 := by
    dsimp [P0_24, P1_24]; rw [Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_zero]
    congr 1; funext i; split_ifs <;> first | norm_num; done | omega
  have h02 : P0_24 * P2_24 = 0 := by
    dsimp [P0_24, P2_24]; rw [Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_zero]
    congr 1; funext i; split_ifs <;> first | norm_num; done | omega
  have h12 : P1_24 * P2_24 = 0 := by
    dsimp [P1_24, P2_24]; rw [Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_zero]
    congr 1; funext i; split_ifs <;> first | norm_num; done | omega
  have h10 : P1_24 * P0_24 = 0 := by
    dsimp [P1_24, P0_24]; rw [Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_zero]
    congr 1; funext i; split_ifs <;> first | norm_num; done | omega
  have h20 : P2_24 * P0_24 = 0 := by
    dsimp [P2_24, P0_24]; rw [Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_zero]
    congr 1; funext i; split_ifs <;> first | norm_num; done | omega
  have h21 : P2_24 * P1_24 = 0 := by
    dsimp [P2_24, P1_24]; rw [Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_zero]
    congr 1; funext i; split_ifs <;> first | norm_num; done | omega
  have hsum : P0_24 + P1_24 + P2_24 = 1 := by
    ext i j
    by_cases hij : i = j
    · subst hij
      simp only [Matrix.add_apply, P0_24, P1_24, P2_24, Matrix.diagonal_apply_eq,
        Matrix.one_apply_eq]
      split_ifs <;> first | norm_num; done | omega
    · simp only [Matrix.add_apply, P0_24, P1_24, P2_24, Matrix.diagonal_apply_ne _ hij,
        Matrix.one_apply_ne hij, add_zero]
  have htr0 : Matrix.trace P0_24 = 8 := by
    dsimp [P0_24]; rw [Matrix.trace_diagonal]
    rw [Equiv.sum_comp turynPerm.symm (fun j : Fin 24 => if j.val < 8 then (1 : ℝ) else 0)]
    rw [Finset.sum_boole]
    have hc : (Finset.univ.filter fun j : Fin 24 => j.val < 8).card = 8 := by decide
    rw [hc]; norm_num
  have htr1 : Matrix.trace P1_24 = 8 := by
    dsimp [P1_24]; rw [Matrix.trace_diagonal]
    rw [Equiv.sum_comp turynPerm.symm
      (fun j : Fin 24 => if 8 ≤ j.val ∧ j.val < 16 then (1 : ℝ) else 0)]
    rw [Finset.sum_boole]
    have hc : (Finset.univ.filter fun j : Fin 24 => 8 ≤ j.val ∧ j.val < 16).card = 8 := by
      decide
    rw [hc]; norm_num
  have htr2 : Matrix.trace P2_24 = 8 := by
    dsimp [P2_24]; rw [Matrix.trace_diagonal]
    rw [Equiv.sum_comp turynPerm.symm (fun j : Fin 24 => if 16 ≤ j.val then (1 : ℝ) else 0)]
    rw [Finset.sum_boole]
    have hc : (Finset.univ.filter fun j : Fin 24 => 16 ≤ j.val).card = 8 := by decide
    rw [hc]; norm_num
  exact ⟨h00, h11, h22, h01, h02, h12, h10, h20, h21, hsum, htr0, htr1, htr2⟩

/-- 24D Turyn Weyl/dilaton grading operator `P0_24 - P2_24`. -/
def dilatonOp24 : Matrix (Fin 24) (Fin 24) ℝ := P0_24 - P2_24

theorem dilatonOp24_eq : dilatonOp24 = P0_24 - P2_24 := by
  unfold dilatonOp24
  rfl

/-- Five-grade integer-weight decomposition of any operator `Z : M₂₄(ℝ)` under `dilatonOp24`
via `ThreeHorizonIntegerFiveGradingBridge`. -/
theorem turyn_five_integer_weight_decomposition (Z : Matrix (Fin 24) (Fin 24) ℝ) :
    IsWeylGrade P0_24 P2_24 (-2) (block21 P0_24 P2_24 Z) ∧
    IsWeylGrade P0_24 P2_24 (-1) (block01 P0_24 P2_24 Z + block20 P0_24 P2_24 Z) ∧
    IsWeylGrade P0_24 P2_24 0 (zeroGradeSector P0_24 P2_24 Z) ∧
    IsWeylGrade P0_24 P2_24 1 (block10 P0_24 P2_24 Z + block02 P0_24 P2_24 Z) ∧
    IsWeylGrade P0_24 P2_24 2 (block12 P0_24 P2_24 Z) ∧
    block21 P0_24 P2_24 Z + (block01 P0_24 P2_24 Z + block20 P0_24 P2_24 Z) +
      zeroGradeSector P0_24 P2_24 Z + (block10 P0_24 P2_24 Z + block02 P0_24 P2_24 Z) +
      block12 P0_24 P2_24 Z = Z := by
  rcases projectors_orthogonal_sum_trace with ⟨h00, _, h22, _, h02, _, _, h20, _⟩
  exact peirce_five_integer_weight_decomposition P0_24 P2_24 Z h00 h22 h02 h20

/-- Unital associative embedding `M₆(ℝ) →ₐ[ℝ] M₂₄(ℝ)` placing `I₄ ⊗ X` along
`turynToFiber6`. This realizes a 4-copy 5-graded KKT matrix closure inside `M₂₄(ℝ)` and does
not construct the 248-dimensional Lie algebra `e₈(8)`. -/
def embed6to24 : Matrix (Fin 6) (Fin 6) ℝ →ₐ[ℝ] Matrix (Fin 24) (Fin 24) ℝ where
  toFun X := Matrix.of fun k l =>
    if (turynToFiber6 k).1 = (turynToFiber6 l).1 then
      X (turynToFiber6 k).2 (turynToFiber6 l).2
    else 0
  map_one' := by
    ext k l
    by_cases hkl : k = l
    · subst hkl; simp [Matrix.one_apply]
    · have hne : turynToFiber6 k ≠ turynToFiber6 l := fun h => hkl (turynToFiber6.injective h)
      by_cases hf : (turynToFiber6 k).1 = (turynToFiber6 l).1
      · have hs : (turynToFiber6 k).2 ≠ (turynToFiber6 l).2 := fun hs => hne (Prod.ext hf hs)
        simp [hkl, hf, hs, Matrix.one_apply]
      · simp [hkl, hf, Matrix.one_apply]
  map_mul' X Y := by
    ext k l
    simp only [Matrix.mul_apply, Matrix.of_apply]
    rw [← Equiv.sum_comp turynToFiber6.symm, Fintype.sum_prod_type]
    simp only [Equiv.apply_symm_apply]
    by_cases hf : (turynToFiber6 k).1 = (turynToFiber6 l).1
    · simp only [hf, ↓reduceIte]
      rw [Finset.sum_eq_single (turynToFiber6 k).1]
      · simp [hf]
      · intro c _ hck
        have hlc : (turynToFiber6 l).1 ≠ c := by rw [← hf]; exact hck.symm
        simp [hlc]
      · simp
    · simp only [hf, ↓reduceIte]
      symm
      refine Finset.sum_eq_zero fun c _ => Finset.sum_eq_zero fun j _ => ?_
      by_cases hkc : (turynToFiber6 k).1 = c
      · have hcl : c ≠ (turynToFiber6 l).1 := by rw [← hkc]; exact hf
        simp [hkc, hcl]
      · simp [hkc]
  map_zero' := by
    ext k l; simp
  map_add' X Y := by
    ext k l
    by_cases hf : (turynToFiber6 k).1 = (turynToFiber6 l).1 <;> simp [hf]
  commutes' r := by
    ext k l
    simp only [Algebra.algebraMap_eq_smul_one, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul,
      Matrix.of_apply]
    by_cases hkl : k = l
    · subst hkl; simp
    · have hne : turynToFiber6 k ≠ turynToFiber6 l := fun h => hkl (turynToFiber6.injective h)
      by_cases hf : (turynToFiber6 k).1 = (turynToFiber6 l).1
      · have hs : (turynToFiber6 k).2 ≠ (turynToFiber6 l).2 := fun hs => hne (Prod.ext hf hs)
        simp [hkl, hf, hs]
      · simp [hkl, hf]

theorem embed6to24_injective : Function.Injective embed6to24 := by
  intro X Y hXY
  ext i j
  have h := congrArg (fun M : Matrix (Fin 24) (Fin 24) ℝ =>
    M (turynToFiber6.symm (0, i)) (turynToFiber6.symm (0, j))) hXY
  simpa [embed6to24] using h

private theorem dilatonDiag6_eq (j : Fin 6) :
    (![1, 1, 0, 0, -1, -1] : Fin 6 → ℝ) j =
      if j.val < 2 then 1 else if j.val < 4 then 0 else -1 := by
  fin_cases j <;> simp

theorem embed6to24_dilatonOp6 : embed6to24 dilatonOp6 = dilatonOp24 := by
  ext k l
  by_cases hkl : k = l
  · subst hkl
    simp only [embed6to24, AlgHom.coe_mk, RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk,
      Matrix.of_apply, ↓reduceIte, dilatonOp6, Matrix.diagonal_apply_eq, dilatonDiag6_eq,
      dilatonOp24, Matrix.sub_apply, P0_24, P2_24]
    dsimp [turynToFiber6]
    by_cases h8 : (turynPerm.symm k).val < 8
    · have hj : 2 * ((turynPerm.symm k).val / 8) + (turynPerm.symm k).val % 2 < 2 := by omega
      have hn16 : ¬ 16 ≤ (turynPerm.symm k).val := by omega
      simp [h8, hj, hn16]
    · by_cases h16 : (turynPerm.symm k).val < 16
      · have hj2 : ¬ 2 * ((turynPerm.symm k).val / 8) + (turynPerm.symm k).val % 2 < 2 := by
          omega
        have hj4 : 2 * ((turynPerm.symm k).val / 8) + (turynPerm.symm k).val % 2 < 4 := by
          omega
        have hn16 : ¬ 16 ≤ (turynPerm.symm k).val := by omega
        simp [h8, hj2, hj4, hn16]
      · have hj2 : ¬ 2 * ((turynPerm.symm k).val / 8) + (turynPerm.symm k).val % 2 < 2 := by
          omega
        have hj4 : ¬ 2 * ((turynPerm.symm k).val / 8) + (turynPerm.symm k).val % 2 < 4 := by
          omega
        have hge16 : 16 ≤ (turynPerm.symm k).val := by omega
        simp [h8, hj2, hj4, hge16]
  · have hne : turynToFiber6 k ≠ turynToFiber6 l := fun h => hkl (turynToFiber6.injective h)
    simp only [embed6to24, AlgHom.coe_mk, RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk,
      Matrix.of_apply, dilatonOp6, dilatonOp24, Matrix.sub_apply, P0_24, P2_24,
      Matrix.diagonal_apply_ne _ hkl, sub_self]
    split_ifs with hf
    · have hs : (turynToFiber6 k).2 ≠ (turynToFiber6 l).2 := fun hs => hne (Prod.ext hf hs)
      exact Matrix.diagonal_apply_ne _ hs
    · rfl

/-- `embed6to24` intertwines `RelativisticFMD5Graded.HasFiveGrade` in `M₆(ℝ)` with the
Turyn 5-grade `IsWeylGrade P0_24 P2_24` in `M₂₄(ℝ)`. -/
theorem embed6to24_intertwines_fiveGrade
    (g : FiveGrade) (X : Matrix (Fin 6) (Fin 6) ℝ) (hX : HasFiveGrade g X) :
    IsWeylGrade P0_24 P2_24 g.weight (embed6to24 X) := by
  change InfoGeometry.OperatorAlgebra.PeirceSpine.comm
      (H_weyl P0_24 P2_24) (embed6to24 X) = g.weight • embed6to24 X
  have hd : H_weyl P0_24 P2_24 = dilatonOp24 := rfl
  rw [hd]
  change dilatonOp24 * embed6to24 X - embed6to24 X * dilatonOp24 = g.weight • embed6to24 X
  calc
    dilatonOp24 * embed6to24 X - embed6to24 X * dilatonOp24
        = embed6to24 dilatonOp6 * embed6to24 X - embed6to24 X * embed6to24 dilatonOp6 := by
            rw [embed6to24_dilatonOp6]
    _ = embed6to24 (lieBracket6 dilatonOp6 X) := by
          rw [← map_mul, ← map_mul, ← map_sub]
          rfl
    _ = embed6to24 ((g.weight : ℝ) • X) := by rw [hX]
    _ = (g.weight : ℝ) • embed6to24 X := map_smul embed6to24 (g.weight : ℝ) X
    _ = g.weight • embed6to24 X := by ext a b; simp

/-- Non-commutativity witness inside `M₆(ℝ)`: the relativistic FMD supercharge generators
`genQ1a` and `genQ1b` do not commute. -/
theorem matrix6_noncommutative :
    ∃ A B : Matrix (Fin 6) (Fin 6) ℝ, A * B ≠ B * A := by
  refine ⟨genQ1a, genQ1b, ?_⟩
  intro hcomm
  have hw := fiveGrade_witness_brackets
  apply hw.1.2
  have hsub : lieBracket6 genQ1a genQ1b = 0 := sub_eq_zero.mpr hcomm
  rw [← hw.1.1, hsub]

/-- Non-commutativity witness inside `M₂₄(ℝ)`: the embedded relativistic FMD supercharge
generators do not commute in `embed6to24`'s image. -/
theorem embed6to24_noncommutative :
    ∃ A B : Matrix (Fin 24) (Fin 24) ℝ, A * B ≠ B * A := by
  refine ⟨embed6to24 genQ1a, embed6to24 genQ1b, ?_⟩
  intro hcomm
  have hw := fiveGrade_witness_brackets
  apply hw.1.2
  apply embed6to24_injective
  have hsub : embed6to24 genQ1a * embed6to24 genQ1b -
      embed6to24 genQ1b * embed6to24 genQ1a = 0 := sub_eq_zero.mpr hcomm
  rw [← map_mul, ← map_mul, ← map_sub] at hsub
  change embed6to24 (lieBracket6 genQ1a genQ1b) = 0 at hsub
  rw [hw.1.1] at hsub
  simpa [map_zero] using hsub

/-- Turyn-block projectors `P0_24, P1_24, P2_24` and `dilatonOp24` act with eigenvalues
`(+1, 0, -1)` on the three `E₈` block embeddings `e8BlockEmbed0..2`. -/
theorem e8BlockEmbed_projector_eigenvectors (u : e8Lattice) :
    let v0 : Fin 24 → ℝ := fun i => ((e8BlockEmbed0 u).1 i : ℝ)
    let v1 : Fin 24 → ℝ := fun i => ((e8BlockEmbed1 u).1 i : ℝ)
    let v2 : Fin 24 → ℝ := fun i => ((e8BlockEmbed2 u).1 i : ℝ)
    P0_24.mulVec v0 = v0 ∧ P1_24.mulVec v0 = 0 ∧ P2_24.mulVec v0 = 0 ∧
    P0_24.mulVec v1 = 0 ∧ P1_24.mulVec v1 = v1 ∧ P2_24.mulVec v1 = 0 ∧
    P0_24.mulVec v2 = 0 ∧ P1_24.mulVec v2 = 0 ∧ P2_24.mulVec v2 = v2 ∧
    dilatonOp24.mulVec v0 = v0 ∧ dilatonOp24.mulVec v1 = 0 ∧ dilatonOp24.mulVec v2 = -v2 := by
  intro v0 v1 v2
  have hv0_supp : ∀ i, ¬ (turynPerm.symm i).val < 8 → v0 i = 0 := by
    intro i hi
    dsimp [v0, e8BlockEmbed0, permuteIntWord, concat3Int]
    rw [dite_eq_right (fun h => absurd h hi)]
    split_ifs <;> simp
  have hv1_supp : ∀ i, ¬ (8 ≤ (turynPerm.symm i).val ∧ (turynPerm.symm i).val < 16) → v1 i = 0 := by
    intro i hi
    dsimp [v1, e8BlockEmbed1, permuteIntWord, concat3Int]
    split_ifs with h8 h16
    · simp
    · exact False.elim (hi ⟨by omega, h16⟩)
    · simp
  have hv2_supp : ∀ i, ¬ 16 ≤ (turynPerm.symm i).val → v2 i = 0 := by
    intro i hi
    dsimp [v2, e8BlockEmbed2, permuteIntWord, concat3Int]
    split_ifs with h8 h16
    · simp
    · simp
    · exact False.elim (hi (by omega))
  have hP0_v0 : P0_24.mulVec v0 = v0 := by
    ext i
    simp only [P0_24, Matrix.mulVec_diagonal]
    split_ifs with hi
    · simp
    · simp [hv0_supp i hi]
  have hP1_v0 : P1_24.mulVec v0 = 0 := by
    ext i
    simp only [P1_24, Matrix.mulVec_diagonal, Pi.zero_apply]
    split_ifs with hi
    · have hn8 : ¬ (turynPerm.symm i).val < 8 := by omega
      simp [hv0_supp i hn8]
    · simp
  have hP2_v0 : P2_24.mulVec v0 = 0 := by
    ext i
    simp only [P2_24, Matrix.mulVec_diagonal, Pi.zero_apply]
    split_ifs with hi
    · have hn8 : ¬ (turynPerm.symm i).val < 8 := by omega
      simp [hv0_supp i hn8]
    · simp
  have hP0_v1 : P0_24.mulVec v1 = 0 := by
    ext i
    simp only [P0_24, Matrix.mulVec_diagonal, Pi.zero_apply]
    split_ifs with hi
    · have hbad : ¬ (8 ≤ (turynPerm.symm i).val ∧ (turynPerm.symm i).val < 16) := by omega
      simp [hv1_supp i hbad]
    · simp
  have hP1_v1 : P1_24.mulVec v1 = v1 := by
    ext i
    simp only [P1_24, Matrix.mulVec_diagonal]
    split_ifs with hi
    · simp
    · simp [hv1_supp i hi]
  have hP2_v1 : P2_24.mulVec v1 = 0 := by
    ext i
    simp only [P2_24, Matrix.mulVec_diagonal, Pi.zero_apply]
    split_ifs with hi
    · have hbad : ¬ (8 ≤ (turynPerm.symm i).val ∧ (turynPerm.symm i).val < 16) := by omega
      simp [hv1_supp i hbad]
    · simp
  have hP0_v2 : P0_24.mulVec v2 = 0 := by
    ext i
    simp only [P0_24, Matrix.mulVec_diagonal, Pi.zero_apply]
    split_ifs with hi
    · have hbad : ¬ 16 ≤ (turynPerm.symm i).val := by omega
      simp [hv2_supp i hbad]
    · simp
  have hP1_v2 : P1_24.mulVec v2 = 0 := by
    ext i
    simp only [P1_24, Matrix.mulVec_diagonal, Pi.zero_apply]
    split_ifs with hi
    · have hbad : ¬ 16 ≤ (turynPerm.symm i).val := by omega
      simp [hv2_supp i hbad]
    · simp
  have hP2_v2 : P2_24.mulVec v2 = v2 := by
    ext i
    simp only [P2_24, Matrix.mulVec_diagonal]
    split_ifs with hi
    · simp
    · simp [hv2_supp i hi]
  refine ⟨hP0_v0, hP1_v0, hP2_v0, hP0_v1, hP1_v1, hP2_v1, hP0_v2, hP1_v2, hP2_v2, ?_, ?_, ?_⟩
  · rw [dilatonOp24_eq, Matrix.sub_mulVec, hP0_v0, hP2_v0, sub_zero]
  · rw [dilatonOp24_eq, Matrix.sub_mulVec, hP0_v1, hP2_v1, sub_zero]
  · rw [dilatonOp24_eq, Matrix.sub_mulVec, hP0_v2, hP2_v2, zero_sub]

end

end FiveGradedClosure

end InfoGeometry.Canonical.LeechTurynCRTAndFiveGradedClosure
