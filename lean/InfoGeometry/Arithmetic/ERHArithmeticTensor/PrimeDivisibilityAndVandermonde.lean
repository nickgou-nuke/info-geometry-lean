/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.NumberTheory.Padics.PadicNorm
import Mathlib.RingTheory.Coprime.Lemmas
import InfoGeometry.Canonical.VandermondeExclusionBridge
import InfoGeometry.Spectral.AbelianMaurerCartanZetaGUEBounds

/-!
# Stepanov Prime Divisibility, Vandermonde Multiplicity, 2x2 Hidden-Dependence & Product Formula

This module formalizes the finite arithmetic-geometry primitives for Milestone M1:

1. **Stepanov-style prime divisibility log bound**:
   - `stepanov_prime_power_prod_dvd`: pairwise coprime prime powers dividing `Δ : ℤ` have
     product dividing `Δ`.
   - `stepanov_prime_log_bound`, `stepanov_prime_log_bound_of_height`, and
     `stepanov_uniform_multiplicity_log_bound`: weighted prime-logarithm bounds by `log |Δ|`
     (or `log B`).
2. **Vandermonde determinant prime-multiplicity detection**:
   - Reuses `InfoGeometry.Canonical.VandermondeExclusionBridge.FiniteVandermondeExclusionWitness`
     to prove `vandermonde_pair_prod_dvd`, `vandermonde_mod_collision_dvd`, and
     `vandermonde_residue_fiber_multiplicity_dvd`.
3. **2x2 hidden-dependence matrix**:
   - `hiddenDependenceMatrix p := !![1, 1; 1, 1 + p]`, with determinant `p`, vanishing modulo `p`,
     nonzero in `ℤ` for `p > 0`, plus parametric `hiddenDependenceMatrixParam u v p`.
4. **Rational product formula multiplicative & `padicNorm` bridge**:
   - Reuses `InfoGeometry.Spectral.AbelianMaurerCartanZetaGUEBounds.rational_product_formula_log`
     (without re-proving it) to deduce `rational_product_formula_mul`,
     `padicNorm_eq_zpow_padicValNat`, `rational_product_formula_padicNorm`, and the `ℚˣ`
     specialization `rational_product_formula_padicNorm_units`.
-/

noncomputable section

namespace InfoGeometry.Arithmetic.ERHArithmeticTensor

open scoped BigOperators Matrix
open InfoGeometry.Canonical.VandermondeExclusionBridge

/-! ## 1. Stepanov-Style Prime Divisibility Log Bound -/

/-- `[kernel_verified]`: Pairwise coprime prime powers dividing an integer `Δ` have product
dividing `Δ`. -/
theorem stepanov_prime_power_prod_dvd
    (Δ : ℤ) (S : Finset Nat.Primes) (m : Nat.Primes → ℕ)
    (hdvd : ∀ p ∈ S, (p.1 : ℤ) ^ m p ∣ Δ) :
    (∏ p ∈ S, (p.1 : ℤ) ^ m p) ∣ Δ := by
  refine Finset.prod_dvd_of_coprime ?_ hdvd
  intro p _ q _ hpq
  have hpq_nat : p.1 ≠ q.1 := fun h => hpq (Subtype.ext h)
  have hcop_nat : Nat.Coprime (p.1 ^ m p) (q.1 ^ m q) :=
    ((Nat.coprime_primes p.2 q.2).2 hpq_nat).pow (m p) (m q)
  have hcop_int : IsCoprime (((p.1 ^ m p : ℕ) : ℤ)) (((q.1 ^ m q : ℕ) : ℤ)) :=
    Nat.isCoprime_iff_coprime.mpr hcop_nat
  rw [Nat.cast_pow, Nat.cast_pow] at hcop_int
  exact hcop_int

/-- `[kernel_verified]`: Stepanov prime-divisibility log bound: if `Δ ≠ 0` and `(p : ℤ) ^ m p ∣ Δ`
for all `p ∈ S`, then `∑ p ∈ S, m p * log p ≤ log |Δ|`. -/
theorem stepanov_prime_log_bound
    {Δ : ℤ} (hΔ : Δ ≠ 0) (S : Finset Nat.Primes) (m : Nat.Primes → ℕ)
    (hdvd : ∀ p ∈ S, (p.1 : ℤ) ^ m p ∣ Δ) :
    ∑ p ∈ S, (m p : ℝ) * Real.log (p.1 : ℝ) ≤ Real.log (Δ.natAbs : ℝ) := by
  have hprod_dvd_int : (∏ p ∈ S, (p.1 : ℤ) ^ m p) ∣ Δ :=
    stepanov_prime_power_prod_dvd Δ S m hdvd
  have hprod_dvd_abs : (∏ p ∈ S, (p.1 : ℤ) ^ m p).natAbs ∣ Δ.natAbs :=
    Int.natAbs_dvd_natAbs.mpr hprod_dvd_int
  have hcast_prod : (∏ p ∈ S, (p.1 : ℤ) ^ m p) = ((∏ p ∈ S, p.1 ^ m p : ℕ) : ℤ) := by
    rw [Nat.cast_prod]
    refine Finset.prod_congr rfl fun p _ => ?_
    rw [Nat.cast_pow]
  rw [hcast_prod, Int.natAbs_natCast] at hprod_dvd_abs
  have hΔ_pos_nat : 0 < Δ.natAbs := Int.natAbs_pos.mpr hΔ
  have hle_nat : ∏ p ∈ S, p.1 ^ m p ≤ Δ.natAbs := Nat.le_of_dvd hΔ_pos_nat hprod_dvd_abs
  have hle_real : (∏ p ∈ S, (p.1 : ℝ) ^ m p) ≤ (Δ.natAbs : ℝ) := by
    have h := (Nat.cast_le (α := ℝ)).mpr hle_nat
    rw [Nat.cast_prod] at h
    refine le_trans ?_ h
    refine le_of_eq (Finset.prod_congr rfl fun p _ => ?_)
    rw [Nat.cast_pow]
  have hprod_pos : (0 : ℝ) < ∏ p ∈ S, (p.1 : ℝ) ^ m p := by
    refine Finset.prod_pos fun p _ => pow_pos ?_ (m p)
    exact_mod_cast p.2.pos
  have hlog_le : Real.log (∏ p ∈ S, (p.1 : ℝ) ^ m p) ≤ Real.log (Δ.natAbs : ℝ) :=
    Real.log_le_log hprod_pos hle_real
  have hprod_ne : ∀ p ∈ S, (p.1 : ℝ) ^ m p ≠ 0 := by
    intro p _
    exact pow_ne_zero (m p) (by exact_mod_cast p.2.ne_zero)
  rw [Real.log_prod hprod_ne] at hlog_le
  have hsum_eq :
      ∑ p ∈ S, Real.log ((p.1 : ℝ) ^ m p) =
        ∑ p ∈ S, (m p : ℝ) * Real.log (p.1 : ℝ) := by
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [Real.log_pow]
  rw [hsum_eq] at hlog_le
  exact hlog_le

/-- `[kernel_verified]`: Stepanov prime-divisibility log bound under an upper height bound
`|Δ| ≤ B`. -/
theorem stepanov_prime_log_bound_of_height
    {Δ : ℤ} {B : ℝ} (hΔ : Δ ≠ 0) (hB : (Δ.natAbs : ℝ) ≤ B)
    (S : Finset Nat.Primes) (m : Nat.Primes → ℕ)
    (hdvd : ∀ p ∈ S, (p.1 : ℤ) ^ m p ∣ Δ) :
    ∑ p ∈ S, (m p : ℝ) * Real.log (p.1 : ℝ) ≤ Real.log B := by
  have hΔ_pos : (0 : ℝ) < (Δ.natAbs : ℝ) := by
    exact_mod_cast Int.natAbs_pos.mpr hΔ
  exact le_trans (stepanov_prime_log_bound hΔ S m hdvd) (Real.log_le_log hΔ_pos hB)

/-- `[kernel_verified]`: Uniform multiplicity specialization of `stepanov_prime_log_bound`:
if `m₀ ≤ m p` for every `p ∈ S`, then `m₀ * ∑ p ∈ S, log p ≤ log |Δ|`. -/
theorem stepanov_uniform_multiplicity_log_bound
    {Δ : ℤ} (hΔ : Δ ≠ 0) (S : Finset Nat.Primes) (m : Nat.Primes → ℕ) (m₀ : ℕ)
    (hdvd : ∀ p ∈ S, (p.1 : ℤ) ^ m p ∣ Δ) (hm : ∀ p ∈ S, m₀ ≤ m p) :
    (m₀ : ℝ) * ∑ p ∈ S, Real.log (p.1 : ℝ) ≤ Real.log (Δ.natAbs : ℝ) := by
  rw [Finset.mul_sum]
  have hle :
      ∑ p ∈ S, (m₀ : ℝ) * Real.log (p.1 : ℝ) ≤
        ∑ p ∈ S, (m p : ℝ) * Real.log (p.1 : ℝ) := by
    refine Finset.sum_le_sum fun p hp => ?_
    have hlog_nonneg : 0 ≤ Real.log (p.1 : ℝ) := by
      refine Real.log_nonneg ?_
      exact_mod_cast p.2.one_lt.le
    have hm_real : (m₀ : ℝ) ≤ (m p : ℝ) := Nat.cast_le.mpr (hm p hp)
    exact mul_le_mul_of_nonneg_right hm_real hlog_nonneg
  exact le_trans hle (stepanov_prime_log_bound hΔ S m hdvd)

/-! ## 2. Vandermonde Determinant Prime-Multiplicity Detection -/

/-- Helper: rewrites the upper-triangular Vandermonde pair product into a product over
`Finset.univ.filter (fun e : Fin n × Fin n => e.1 < e.2)`. -/
private theorem vandermonde_prod_eq_filter {n : ℕ} (W : Fin n → ℤ) :
    FiniteVandermondeExclusionWitness.determinant W =
      ∏ e ∈ (Finset.univ : Finset (Fin n × Fin n)).filter (fun e => e.1 < e.2),
        (W e.2 - W e.1) := by
  rw [FiniteVandermondeExclusionWitness.determinant_eq_pairwise_separation]
  have hinner :
      (∏ i : Fin n, ∏ j ∈ Finset.Ioi i, (W j - W i)) =
        ∏ i : Fin n, ∏ j : Fin n, (if i < j then W j - W i else 1) := by
    refine Finset.prod_congr rfl fun i _ => ?_
    have hIoi : Finset.Ioi i = (Finset.univ : Finset (Fin n)).filter (fun j => i < j) := by
      ext j
      simp only [Finset.mem_Ioi, Finset.mem_filter, Finset.mem_univ, true_and]
    rw [hIoi, Finset.prod_filter]
  rw [hinner, ← Finset.prod_product']
  have huniv :
      (Finset.univ : Finset (Fin n)) ×ˢ (Finset.univ : Finset (Fin n)) =
        (Finset.univ : Finset (Fin n × Fin n)) := by
    ext ⟨i, j⟩
    simp only [Finset.mem_product, Finset.mem_univ, and_self]
  rw [huniv, Finset.prod_filter]

/-- `[kernel_verified]`: Any collection `E` of strictly ordered pairs `(i, j)` with `i < j`
and `q ∣ W j - W i` contributes a factor `q ^ E.card` dividing the Vandermonde determinant. -/
theorem vandermonde_pair_prod_dvd
    {n : ℕ} (W : Fin n → ℤ) (q : ℤ) (E : Finset (Fin n × Fin n))
    (hE : ∀ e ∈ E, e.1 < e.2 ∧ q ∣ W e.2 - W e.1) :
    q ^ E.card ∣ FiniteVandermondeExclusionWitness.determinant W := by
  let P : Finset (Fin n × Fin n) :=
    (Finset.univ : Finset (Fin n × Fin n)).filter (fun e => e.1 < e.2)
  have hsub : E ⊆ P := by
    intro e he
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ e, (hE e he).1⟩
  rw [vandermonde_prod_eq_filter]
  change q ^ E.card ∣ ∏ e ∈ P, (W e.2 - W e.1)
  rw [← Finset.prod_sdiff hsub]
  have hdvd_E : q ^ E.card ∣ ∏ e ∈ E, (W e.2 - W e.1) := by
    have hconst : q ^ E.card = ∏ _e ∈ E, q := (Finset.prod_const q).symm
    rw [hconst]
    exact Finset.prod_dvd_prod_of_dvd (fun _ => q) (fun e => W e.2 - W e.1)
      fun e he => (hE e he).2
  exact dvd_mul_of_dvd_right hdvd_E (∏ e ∈ P \ E, (W e.2 - W e.1))

/-- `[kernel_verified]`: A single congruence collision `W i ≡ W j [ZMOD q]` with `i ≠ j`
forces `(q : ℤ) ∣ FiniteVandermondeExclusionWitness.determinant W`. -/
theorem vandermonde_mod_collision_dvd
    {n : ℕ} (W : Fin n → ℤ) (q : ℕ)
    (h : ∃ i j : Fin n, i ≠ j ∧ (W i : ZMod q) = (W j : ZMod q)) :
    (q : ℤ) ∣ FiniteVandermondeExclusionWitness.determinant W := by
  obtain ⟨i, j, hij, hmod⟩ := h
  rcases lt_or_gt_of_ne hij with hlt | hgt
  · have hdvd : (q : ℤ) ∣ W j - W i := by
      rw [← ZMod.intCast_zmod_eq_zero_iff_dvd, Int.cast_sub, hmod, sub_self]
    have hpair := vandermonde_pair_prod_dvd W (q : ℤ) {(i, j)} (by
      intro e he
      rw [Finset.mem_singleton] at he
      rw [he]
      exact ⟨hlt, hdvd⟩)
    rw [Finset.card_singleton, pow_one] at hpair
    exact hpair
  · have hdvd : (q : ℤ) ∣ W i - W j := by
      rw [← ZMod.intCast_zmod_eq_zero_iff_dvd, Int.cast_sub, hmod, sub_self]
    have hpair := vandermonde_pair_prod_dvd W (q : ℤ) {(j, i)} (by
      intro e he
      rw [Finset.mem_singleton] at he
      rw [he]
      exact ⟨hgt, hdvd⟩)
    rw [Finset.card_singleton, pow_one] at hpair
    exact hpair

/-- Residue fiber of indices in `Fin n` whose values `W i` map to `c : ZMod q`. -/
def fiber {n : ℕ} (W : Fin n → ℤ) (q : ℕ) (c : ZMod q) : Finset (Fin n) :=
  (Finset.univ : Finset (Fin n)).filter (fun i => (W i : ZMod q) = c)

/-- Helper: the number of strictly ordered pairs `(i, j) ∈ A ×ˢ A` with `i < j`
equals `A.card.choose 2`. -/
private theorem card_ordered_pairs_eq_choose_two {n : ℕ} (A : Finset (Fin n)) :
    ((A ×ˢ A).filter (fun e : Fin n × Fin n => e.1 < e.2)).card = A.card.choose 2 := by
  induction A using Finset.induction_on with
  | empty =>
    rw [Finset.empty_product, Finset.filter_empty, Finset.card_empty, Finset.card_empty,
      Nat.choose_zero_succ]
  | insert a s ha ih =>
    let pairs := fun t : Finset (Fin n) =>
      (t ×ˢ t).filter (fun e : Fin n × Fin n => e.1 < e.2)
    let leftPairs : Finset (Fin n × Fin n) :=
      (s.filter (fun x => x < a)).map ⟨fun x => (x, a), fun x y h => (Prod.mk.inj h).1⟩
    let rightPairs : Finset (Fin n × Fin n) :=
      (s.filter (fun x => a < x)).map ⟨fun x => (a, x), fun x y h => (Prod.mk.inj h).2⟩
    have hpart : pairs (insert a s) = pairs s ∪ (leftPairs ∪ rightPairs) := by
      ext ⟨i, j⟩
      simp only [pairs, leftPairs, rightPairs, Finset.mem_union, Finset.mem_filter,
        Finset.mem_product, Finset.mem_insert, Finset.mem_map]
      constructor
      · rintro ⟨⟨hi_eq | hi, hj_eq | hj⟩, hij⟩
        · rw [hi_eq, hj_eq] at hij
          exact absurd hij (lt_irrefl a)
        · rw [hi_eq] at hij
          right; right; exact ⟨j, ⟨hj, hij⟩, Prod.ext hi_eq.symm rfl⟩
        · rw [hj_eq] at hij
          right; left; exact ⟨i, ⟨hi, hij⟩, Prod.ext rfl hj_eq.symm⟩
        · left; exact ⟨⟨hi, hj⟩, hij⟩
      · rintro (⟨⟨hi, hj⟩, hij⟩ | ⟨x, ⟨hx, hxa⟩, hpair⟩ | ⟨x, ⟨hx, hax⟩, hpair⟩)
        · exact ⟨⟨Or.inr hi, Or.inr hj⟩, hij⟩
        · obtain ⟨rfl, rfl⟩ := Prod.mk.inj hpair
          exact ⟨⟨Or.inr hx, Or.inl rfl⟩, hxa⟩
        · obtain ⟨rfl, rfl⟩ := Prod.mk.inj hpair
          exact ⟨⟨Or.inl rfl, Or.inr hx⟩, hax⟩
    have hdisj_lr : Disjoint leftPairs rightPairs := by
      rw [Finset.disjoint_left]
      intro ⟨i, j⟩ hl hr
      simp only [leftPairs, rightPairs, Finset.mem_map, Finset.mem_filter] at hl hr
      obtain ⟨x, ⟨_, hxa⟩, hxpair⟩ := hl
      obtain ⟨y, ⟨_, _⟩, hypair⟩ := hr
      have h1 : x = i := (Prod.mk.inj hxpair).1
      have h2 : a = i := (Prod.mk.inj hypair).1
      rw [h1, ← h2] at hxa
      exact absurd hxa (lt_irrefl a)
    have hdisj_s : Disjoint (pairs s) (leftPairs ∪ rightPairs) := by
      rw [Finset.disjoint_left]
      intro ⟨i, j⟩ hs hlr
      simp only [pairs, Finset.mem_filter, Finset.mem_product] at hs
      simp only [leftPairs, rightPairs, Finset.mem_union, Finset.mem_map, Finset.mem_filter] at hlr
      rcases hlr with ⟨x, _, hpair⟩ | ⟨x, _, hpair⟩
      · have hj : a = j := (Prod.mk.inj hpair).2
        rw [← hj] at hs
        exact ha hs.1.2
      · have hi : a = i := (Prod.mk.inj hpair).1
        rw [← hi] at hs
        exact ha hs.1.1
    have hsplit_s :
        (s.filter (fun x => x < a)).card + (s.filter (fun x => a < x)).card = s.card := by
      have hfilt : s.filter (fun x => ¬ x < a) = s.filter (fun x => a < x) := by
        ext x
        simp only [Finset.mem_filter]
        constructor
        · rintro ⟨hx, hnot⟩
          have hne : x ≠ a := fun h => ha (h ▸ hx)
          exact ⟨hx, lt_of_le_of_ne (not_lt.mp hnot) hne.symm⟩
        · rintro ⟨hx, hax⟩
          exact ⟨hx, not_lt.mpr hax.le⟩
      rw [← hfilt]
      exact Finset.card_filter_add_card_filter_not (fun x => x < a)
    change (pairs (insert a s)).card = (insert a s).card.choose 2
    rw [hpart, Finset.card_union_of_disjoint hdisj_s,
      Finset.card_union_of_disjoint hdisj_lr, Finset.card_map, Finset.card_map,
      ih, hsplit_s, Finset.card_insert_of_notMem ha, Nat.choose_succ_succ,
      Nat.choose_one_right, Nat.add_comm s.card (s.card.choose 2)]

/-- `[kernel_verified]`: Residue-fiber prime-multiplicity detection for Vandermonde determinants:
every pair of indices in the same residue fiber mod `q` contributes a factor `q`, yielding
`q ^ (∑ c : ZMod q, (fiber W q c).card.choose 2) ∣ FiniteVandermondeExclusionWitness.determinant W`. -/
theorem vandermonde_residue_fiber_multiplicity_dvd
    {n : ℕ} (W : Fin n → ℤ) (q : ℕ) [NeZero q] :
    (q : ℤ) ^ (∑ c : ZMod q, (fiber W q c).card.choose 2) ∣
      FiniteVandermondeExclusionWitness.determinant W := by
  let E : Finset (Fin n × Fin n) :=
    (Finset.univ : Finset (Fin n × Fin n)).filter
      (fun e => e.1 < e.2 ∧ (W e.1 : ZMod q) = (W e.2 : ZMod q))
  let Ec : ZMod q → Finset (Fin n × Fin n) := fun c =>
    (fiber W q c ×ˢ fiber W q c).filter (fun e => e.1 < e.2)
  have hE_eq : E = (Finset.univ : Finset (ZMod q)).biUnion Ec := by
    ext ⟨i, j⟩
    simp only [E, Ec, fiber, Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.mem_biUnion, Finset.mem_product]
    constructor
    · rintro ⟨hij, hmod⟩
      exact ⟨(W i : ZMod q), ⟨⟨rfl, hmod.symm⟩, hij⟩⟩
    · rintro ⟨c, ⟨⟨hi, hj⟩, hij⟩⟩
      exact ⟨hij, hi.trans hj.symm⟩
  have hdisj :
      Set.PairwiseDisjoint (↑(Finset.univ : Finset (ZMod q)) : Set (ZMod q)) Ec := by
    intro c₁ _ c₂ _ hc
    dsimp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro e he₁ he₂
    simp only [Ec, fiber, Finset.mem_filter, Finset.mem_product, Finset.mem_univ,
      true_and] at he₁ he₂
    exact hc (he₁.1.1.symm.trans he₂.1.1)
  have hcard : E.card = ∑ c : ZMod q, (fiber W q c).card.choose 2 := by
    rw [hE_eq, Finset.card_biUnion hdisj]
    refine Finset.sum_congr rfl fun c _ => ?_
    exact card_ordered_pairs_eq_choose_two (fiber W q c)
  rw [← hcard]
  refine vandermonde_pair_prod_dvd W (q : ℤ) E ?_
  intro e he
  simp only [E, Finset.mem_filter, Finset.mem_univ, true_and] at he
  refine ⟨he.1, ?_⟩
  rw [← ZMod.intCast_zmod_eq_zero_iff_dvd, Int.cast_sub, he.2, sub_self]

/-! ## 3. 2x2 Hidden-Dependence Matrix -/

/-- `[kernel_verified]`: The `2×2` hidden-dependence matrix `[[1, 1], [1, 1 + p]]` over a
commutative ring `R`. -/
def hiddenDependenceMatrix {R : Type*} [CommRing R] (p : R) : Matrix (Fin 2) (Fin 2) R :=
  !![1, 1; 1, 1 + p]

/-- `[kernel_verified]`: Exact determinant `det !![1, 1; 1, 1 + p] = p`. -/
theorem hiddenDependenceMatrix_det {R : Type*} [CommRing R] (p : R) :
    (hiddenDependenceMatrix p).det = p := by
  rw [hiddenDependenceMatrix, Matrix.det_fin_two_of]
  ring

/-- `[kernel_verified]`: Modulo `p`, the hidden-dependence matrix has zero determinant. -/
theorem hiddenDependenceMatrix_zmod_det_zero (p : ℕ) [NeZero p] :
    (hiddenDependenceMatrix (p : ZMod p)).det = 0 := by
  rw [hiddenDependenceMatrix_det, ZMod.natCast_self]

/-- `[kernel_verified]`: Over `ℤ`, for any `p > 0`, the hidden-dependence matrix has nonzero
determinant. -/
theorem hiddenDependenceMatrix_int_det_ne_zero {p : ℕ} (hp : 0 < p) :
    (hiddenDependenceMatrix (p : ℤ)).det ≠ 0 := by
  rw [hiddenDependenceMatrix_det]
  exact Int.ofNat_ne_zero.mpr hp.ne'

/-- `[kernel_verified]`: Parametric `2×2` hidden-dependence matrix `[[u, u], [v, v + p]]`. -/
def hiddenDependenceMatrixParam {R : Type*} [CommRing R] (u v p : R) :
    Matrix (Fin 2) (Fin 2) R :=
  !![u, u; v, v + p]

/-- `[kernel_verified]`: Exact determinant `det !![u, u; v, v + p] = u * p`. -/
theorem hiddenDependenceMatrixParam_det {R : Type*} [CommRing R] (u v p : R) :
    (hiddenDependenceMatrixParam u v p).det = u * p := by
  rw [hiddenDependenceMatrixParam, Matrix.det_fin_two_of]
  ring

/-! ## 4. Rational Product Formula Multiplicative & `padicNorm` Bridge -/

/-- `[kernel_verified]`: Multiplicative rational product formula derived directly by
exponentiating `AbelianMaurerCartanZetaGUEBounds.rational_product_formula_log`. -/
theorem rational_product_formula_mul
    {q : ℚ} (hq : q ≠ 0) (S : Finset Nat.Primes)
    (hS : ∀ p : Nat.Primes, p ∉ S →
      padicValNat p.1 q.num.natAbs = 0 ∧ padicValNat p.1 q.den = 0) :
    |(q : ℝ)| *
      ∏ p ∈ S, (p.1 : ℝ) ^ ((padicValNat p.1 q.den : ℤ) - (padicValNat p.1 q.num.natAbs : ℤ)) =
        1 := by
  have hlog :=
    InfoGeometry.Spectral.AbelianMaurerCartanZetaGUEBounds.rational_product_formula_log hq S hS
  have hexp := congrArg Real.exp hlog
  rw [Real.exp_zero, Real.exp_add, Real.exp_sum] at hexp
  have hq_pos : (0 : ℝ) < |(q : ℝ)| := abs_pos.mpr (Rat.cast_ne_zero.mpr hq)
  rw [Real.exp_log hq_pos] at hexp
  have hprod :
      (∏ p ∈ S,
        Real.exp
          ((((padicValNat p.1 q.den : ℤ) - (padicValNat p.1 q.num.natAbs : ℤ) : ℤ) : ℝ) *
            Real.log (p.1 : ℝ))) =
        ∏ p ∈ S,
          (p.1 : ℝ) ^ ((padicValNat p.1 q.den : ℤ) - (padicValNat p.1 q.num.natAbs : ℤ)) := by
    refine Finset.prod_congr rfl fun p _ => ?_
    have hp_pos : (0 : ℝ) < (p.1 : ℝ) := by exact_mod_cast p.2.pos
    rw [mul_comm, ← Real.rpow_def_of_pos hp_pos, Real.rpow_intCast]
  rw [hprod] at hexp
  exact hexp

/-- `[kernel_verified]`: Exact expression for `padicNorm p q` of a nonzero rational `q` as a
power of `p` in terms of `padicValNat`. -/
theorem padicNorm_eq_zpow_padicValNat {p : ℕ} {q : ℚ} (hq : q ≠ 0) :
    padicNorm p q = (p : ℚ) ^ ((padicValNat p q.den : ℤ) - (padicValNat p q.num.natAbs : ℤ)) := by
  rw [padicNorm.eq_zpow_of_ne_zero hq, padicValRat_def, padicValInt, ← Nat.padicValNat_def,
    ← Nat.padicValNat_def, neg_sub]

/-- `[kernel_verified]`: Rational product formula in `padicNorm` coordinates:
`|q|_∞ * ∏ p ∈ S, |q|_p = 1` for any finite prime support `S` of `q`. -/
theorem rational_product_formula_padicNorm
    {q : ℚ} (hq : q ≠ 0) (S : Finset Nat.Primes)
    (hS : ∀ p : Nat.Primes, p ∉ S →
      padicValNat p.1 q.num.natAbs = 0 ∧ padicValNat p.1 q.den = 0) :
    |(q : ℝ)| * ∏ p ∈ S, (padicNorm p.1 q : ℝ) = 1 := by
  have hprod :
      (∏ p ∈ S, (padicNorm p.1 q : ℝ)) =
        ∏ p ∈ S,
          (p.1 : ℝ) ^ ((padicValNat p.1 q.den : ℤ) - (padicValNat p.1 q.num.natAbs : ℤ)) := by
    refine Finset.prod_congr rfl fun p _ => ?_
    rw [padicNorm_eq_zpow_padicValNat hq, Rat.cast_zpow, Rat.cast_natCast]
  rw [hprod]
  exact rational_product_formula_mul hq S hS

/-- `[kernel_verified]`: `ℚˣ` specialization of `rational_product_formula_padicNorm`. -/
theorem rational_product_formula_padicNorm_units
    (q : ℚˣ) (S : Finset Nat.Primes)
    (hS : ∀ p : Nat.Primes, p ∉ S →
      padicValNat p.1 (q : ℚ).num.natAbs = 0 ∧ padicValNat p.1 (q : ℚ).den = 0) :
    |((q : ℚ) : ℝ)| * ∏ p ∈ S, (padicNorm p.1 (q : ℚ) : ℝ) = 1 :=
  rational_product_formula_padicNorm q.ne_zero S hS

end InfoGeometry.Arithmetic.ERHArithmeticTensor
