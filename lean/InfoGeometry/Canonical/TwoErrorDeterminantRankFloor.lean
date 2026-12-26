/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import InfoGeometry.Arithmetic.ERHArithmeticTensor.EuclideanArithmeticTensorTriangle
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

set_option autoImplicit false
noncomputable section

namespace InfoGeometry.Canonical.TwoErrorDeterminantRankFloor

open Matrix
open scoped BigOperators

/-! ## 1. General `N × N` Integer Survival Modulo `q ≥ 2` -/

/-- Any `N × N` integer matrix congruent to `I` modulo `q ≥ 2` has determinant
congruent to `1` modulo `q`, hence nonzero determinant over `ℤ` and full rank. -/
theorem int_congr_one_det_mod (N : ℕ) (q : ℤ) (hq : 2 ≤ q)
    (Z G' : Matrix (Fin N) (Fin N) ℤ) (h : Z = 1 + q • G') :
    Z.det % q = 1 ∧ Z.det ≠ 0 := by
  have hq_nonneg : 0 ≤ q := le_trans (by norm_num) hq
  haveI : NeZero q.toNat := ⟨by omega⟩
  let φ : ℤ →+* ZMod q.toNat := Int.castRingHom (ZMod q.toNat)
  have hmap : φ.mapMatrix Z = 1 := by
    ext i j
    simp only [h, RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.add_apply,
      Matrix.smul_apply, smul_eq_mul, map_add, map_mul]
    have hq0 : φ q = 0 := by
      change ((q : ℤ) : ZMod q.toNat) = 0
      have hcast : q = (q.toNat : ℤ) := (Int.toNat_of_nonneg hq_nonneg).symm
      rw [hcast, Int.cast_natCast, ZMod.natCast_self]
    rw [hq0, zero_mul, add_zero]
    by_cases hij : i = j <;> simp [hij, Matrix.one_apply]
  have hdet_mod : (Z.det : ZMod q.toNat) = 1 := by
    have := congrArg Matrix.det hmap
    rw [← RingHom.map_det, Matrix.det_one] at this
    exact this
  have hqeq : (q.toNat : ℤ) = q := Int.toNat_of_nonneg hq_nonneg
  have hmod : Z.det % q = 1 := by
    have hdvd : (q.toNat : ℤ) ∣ Z.det - 1 := by
      exact (ZMod.intCast_zmod_eq_zero_iff_dvd (Z.det - 1) q.toNat).mp
        (by simpa [Int.cast_sub, sub_eq_zero] using hdet_mod)
    rw [hqeq] at hdvd
    obtain ⟨t, ht⟩ := hdvd
    have : Z.det = 1 + q * t := by linarith
    rw [this, Int.add_mul_emod_self_left, Int.emod_eq_of_lt (by omega) (by omega)]
  refine ⟨hmod, ?_⟩
  intro hz
  rw [hz, Int.zero_emod] at hmod
  omega

/-! ## 2. Row-by-Row Determinant Expansion & Rank Vanishing -/

/-- Partial row-by-row determinant expansion: rows in `t` are split between `A` and `B`,
while rows outside `t` remain `A + B`. -/
private theorem det_add_expand {R : Type*} [CommRing R] {r : ℕ}
    (A : Matrix (Fin r) (Fin r) R) :
    ∀ (t : Finset (Fin r)) (B : Matrix (Fin r) (Fin r) R),
      (Matrix.of fun i => if i ∈ t then A i + B i else B i).det =
        ∑ s ∈ t.powerset, (Matrix.of fun i => if i ∈ s then A i else B i).det := by
  intro t
  induction t using Finset.induction_on with
  | empty =>
    intro B
    simp [Finset.powerset_empty]
  | @insert a t ha ih =>
    intro B
    let base : Matrix (Fin r) (Fin r) R :=
      Matrix.of fun i => if i ∈ t then A i + B i else B i
    have hupd :
        (Matrix.of fun i => if i ∈ insert a t then A i + B i else B i) =
          base.updateRow a (A a + B a) := by
      ext i j
      by_cases hia : i = a
      · subst hia; simp [base, Matrix.updateRow_self]
      · simp [base, Matrix.updateRow_ne hia, Finset.mem_insert, hia]
    have hB : base.updateRow a (B a) = base := by
      ext i j
      by_cases hia : i = a
      · subst hia; simp [base, Matrix.updateRow_self, ha]
      · simp [base, Matrix.updateRow_ne hia]
    rw [hupd, Matrix.det_updateRow_add, hB, ih B]
    have hbranch :
        (base.updateRow a (A a)).det =
          ∑ s ∈ t.powerset, (Matrix.of fun i => if i ∈ insert a s then A i else B i).det := by
      let B' : Matrix (Fin r) (Fin r) R := B.updateRow a (A a)
      have hrewrite : base.updateRow a (A a) =
          Matrix.of fun i => if i ∈ t then A i + B' i else B' i := by
        ext i j
        by_cases hia : i = a
        · subst hia; simp [base, B', Matrix.updateRow_self, ha]
        · simp [base, B', Matrix.updateRow_ne hia]
      rw [hrewrite, ih B']
      apply Finset.sum_congr rfl
      intro s hs
      have has : a ∉ s := fun h => ha (Finset.mem_powerset.mp hs h)
      congr 1
      ext i j
      by_cases hia : i = a
      · subst hia; simp [B', Matrix.updateRow_self, has]
      · simp [B', Matrix.updateRow_ne hia, Finset.mem_insert, hia]
    rw [hbranch, Finset.powerset_insert,
      Finset.sum_union (Finset.disjoint_left.mpr fun s hs1 hs2 => by
        obtain ⟨u, _, rfl⟩ := Finset.mem_image.mp hs2
        exact ha (Finset.mem_powerset.mp hs1 (Finset.mem_insert_self a u))),
      Finset.sum_image (fun u hu v hv huv => by
        have hau : a ∉ u := fun h => ha (Finset.mem_powerset.mp hu h)
        have hav : a ∉ v := fun h => ha (Finset.mem_powerset.mp hv h)
        have := congrArg (fun w => w.erase a) huv
        simpa [Finset.erase_insert hau, Finset.erase_insert hav] using this),
      add_comm]

/-- Full row-by-row determinant expansion of `A + B`. -/
theorem det_add_eq_sum_finset {R : Type*} [CommRing R] {r : ℕ}
    (A B : Matrix (Fin r) (Fin r) R) :
    (A + B).det =
      ∑ s : Finset (Fin r), (Matrix.of fun i => if i ∈ s then A i else B i).det := by
  have h := det_add_expand A Finset.univ B
  have hlhs : (Matrix.of fun i => if i ∈ (Finset.univ : Finset (Fin r)) then A i + B i else B i) =
      A + B := by
    ext i j; simp
  rw [hlhs] at h
  rw [h]
  congr 1

/-- If strictly more than `Z.rank` rows of a matrix are taken from `Z`,
its determinant vanishes identically. -/
theorem det_eq_zero_of_rank_lt_card {r : ℕ}
    (Z B : Matrix (Fin r) (Fin r) ℚ) (s : Finset (Fin r)) (hs : Z.rank < s.card) :
    (Matrix.of fun i => if i ∈ s then Z i else B i).det = 0 := by
  have hs_used : Z.rank < s.card := hs
  let M : Matrix (Fin r) (Fin r) ℚ := Matrix.of fun i => if i ∈ s then Z i else B i
  let f : s → (Fin r → ℚ) := fun i => Z i.1
  have hspan_le : Submodule.span ℚ (Set.range f) ≤ Submodule.span ℚ (Set.range Z) := by
    apply Submodule.span_mono
    rintro _ ⟨i, rfl⟩
    exact ⟨i.1, rfl⟩
  have hdim_le : Module.finrank ℚ (Submodule.span ℚ (Set.range f)) ≤ Z.rank := by
    calc
      Module.finrank ℚ (Submodule.span ℚ (Set.range f))
        ≤ Module.finrank ℚ (Submodule.span ℚ (Set.range Z)) :=
            Submodule.finrank_mono hspan_le
      _ = Zᵀ.rank := by
            rw [Matrix.rank_eq_finrank_span_cols]
            rfl
      _ = Z.rank := Matrix.rank_transpose Z
  have hnotli : ¬LinearIndependent ℚ f := by
    intro hli
    have hcard : Module.finrank ℚ (Submodule.span ℚ (Set.range f)) = s.card := by
      rw [finrank_span_eq_card hli, Fintype.card_coe]
    omega
  rw [Fintype.not_linearIndependent_iff] at hnotli
  obtain ⟨c, hcsum, ⟨i₀, hi₀⟩⟩ := hnotli
  let v : Fin r → ℚ := fun i => if h : i ∈ s then c ⟨i, h⟩ else 0
  have hvne : v ≠ 0 := by
    intro hv
    have := congrFun hv i₀.1
    simp [v, i₀.2] at this
    exact hi₀ this
  have hvmul : v ᵥ* M = 0 := by
    ext j
    simp only [Matrix.vecMul, dotProduct, M, Matrix.of_apply, Pi.zero_apply]
    have hsum_eq :
        ∑ i : Fin r, v i * (if i ∈ s then Z i else B i) j =
          ∑ i : s, c i * Z i.1 j := by
      have hterm : ∀ i : Fin r,
          v i * (if i ∈ s then Z i else B i) j =
            if h : i ∈ s then c ⟨i, h⟩ * Z i j else 0 := by
        intro i
        by_cases hi : i ∈ s <;> simp [v, hi]
      simp_rw [hterm]
      rw [← Finset.sum_subset (Finset.subset_univ s) (fun i _ hi => by simp [hi])]
      rw [← Finset.sum_attach s (fun i => if h : i ∈ s then c ⟨i, h⟩ * Z i j else 0)]
      apply Finset.sum_congr rfl
      intro i _
      simp [i.2]
    rw [hsum_eq]
    have hj := congrFun hcsum j
    simpa [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, f] using hj
  by_contra hdet
  have hdetT : Mᵀ.det ≠ 0 := by simpa [Matrix.det_transpose] using hdet
  have hmul : Mᵀ *ᵥ v = 0 := by
    rw [Matrix.mulVec_transpose, hvmul]
  have hex : ∃ w : Fin r → ℚ, w ≠ 0 ∧ Mᵀ *ᵥ w = 0 := ⟨v, hvne, hmul⟩
  exact hdetT (Matrix.exists_mulVec_eq_zero_iff.mp hex)

/-! ## 3. General Dyadic Two-Error Determinant Floor -/

/-- Exact dyadic divisibility of `2^(b*k) * det(Z + G)` when `Z` has `b` binary places
and rank `k`, and `G` is divisible by `2^m`. -/
theorem two_error_det_dyadic_dvd {r b m : ℕ}
    (Z_int G_int : Matrix (Fin r) (Fin r) ℤ)
    (k : ℕ) (hk : ((2 ^ b : ℚ)⁻¹ • Z_int.map (Int.cast : ℤ → ℚ)).rank = k)
    (hkr : k ≤ r) :
    let Z : Matrix (Fin r) (Fin r) ℚ := (2 ^ b : ℚ)⁻¹ • Z_int.map Int.cast
    let G : Matrix (Fin r) (Fin r) ℚ := (2 ^ m : ℚ) • G_int.map Int.cast
    ∃ t : ℤ, (2 ^ (b * k) : ℚ) * (Z + G).det = (2 ^ (m * (r - k)) : ℚ) * (t : ℚ) := by
  intro Z G
  have hkr_used : k + (r - k) = r := Nat.add_sub_of_le hkr
  have hterm : ∀ s : Finset (Fin r),
      ∃ t : ℤ, (2 ^ (b * k) : ℚ) *
        (Matrix.of fun i => if i ∈ s then Z i else G i).det =
        (2 ^ (m * (r - k)) : ℚ) * (t : ℚ) := by
    intro s
    by_cases hs : k < s.card
    · refine ⟨0, ?_⟩
      have hlt : Z.rank < s.card := by
        change ((2 ^ b : ℚ)⁻¹ • Z_int.map (Int.cast : ℤ → ℚ)).rank < s.card
        rw [hk]; exact hs
      rw [det_eq_zero_of_rank_lt_card Z G s hlt]
      simp
    · push Not at hs
      let Mint : Matrix (Fin r) (Fin r) ℤ :=
        Matrix.of fun i => if i ∈ s then Z_int i else G_int i
      have hfactor :
          (Matrix.of fun i => if i ∈ s then Z i else G i).det =
            ((2 ^ b : ℚ)⁻¹) ^ s.card * (2 ^ m : ℚ) ^ (r - s.card) * (Mint.det : ℚ) := by
        let d : Fin r → ℚ := fun i => if i ∈ s then (2 ^ b : ℚ)⁻¹ else (2 ^ m : ℚ)
        have hdiag : (Matrix.of fun i => if i ∈ s then Z i else G i) =
            Matrix.diagonal d * Mint.map (Int.cast : ℤ → ℚ) := by
          ext i j
          by_cases hi : i ∈ s <;> simp [d, Z, G, Mint, Matrix.diagonal_mul, hi]
        have hdetmap : (Mint.map (Int.cast : ℤ → ℚ)).det = (Mint.det : ℚ) := by
          change ((Int.castRingHom ℚ).mapMatrix Mint).det = Int.castRingHom ℚ Mint.det
          exact (RingHom.map_det (Int.castRingHom ℚ) Mint).symm
        rw [hdiag, Matrix.det_mul, Matrix.det_diagonal, hdetmap]
        have hprod : ∏ i : Fin r, d i = ((2 ^ b : ℚ)⁻¹) ^ s.card * (2 ^ m : ℚ) ^ (r - s.card) := by
          rw [← Finset.prod_mul_prod_compl s]
          have h1 : ∏ i ∈ s, d i = ((2 ^ b : ℚ)⁻¹) ^ s.card := by
            rw [Finset.prod_congr rfl (fun i hi => show d i = (2 ^ b : ℚ)⁻¹ by simp [d, hi]),
              Finset.prod_const]
          have h2 : ∏ i ∈ sᶜ, d i = (2 ^ m : ℚ) ^ (r - s.card) := by
            have hcard : sᶜ.card = r - s.card := by
              rw [Finset.card_compl, Fintype.card_fin]
            rw [Finset.prod_congr rfl (fun i hi =>
                  show d i = (2 ^ m : ℚ) by simp [d, Finset.mem_compl.mp hi]),
              Finset.prod_const, hcard]
          rw [h1, h2]
        rw [hprod]
      have hle_b : b * s.card ≤ b * k := Nat.mul_le_mul_left b hs
      have hle_m : m * (r - k) ≤ m * (r - s.card) :=
        Nat.mul_le_mul_left m (Nat.sub_le_sub_left hs r)
      refine ⟨(2 ^ (b * (k - s.card)) * 2 ^ (m * (k - s.card)) : ℤ) * Mint.det, ?_⟩
      rw [hfactor]
      have h2ne : (2 : ℚ) ≠ 0 := by norm_num
      have hpow_b : (2 ^ (b * k) : ℚ) * ((2 ^ b : ℚ)⁻¹) ^ s.card =
          (2 ^ (b * (k - s.card)) : ℚ) := by
        rw [inv_pow, ← pow_mul,
          show b * k = b * s.card + b * (k - s.card) by
            rw [← mul_add, Nat.add_sub_cancel' hs],
          pow_add]
        field_simp [h2ne]
      have hpow_m : (2 ^ m : ℚ) ^ (r - s.card) =
          (2 ^ (m * (r - k)) : ℚ) * (2 ^ (m * (k - s.card)) : ℚ) := by
        rw [← pow_mul, ← pow_add]
        congr 1
        have hs_le_r : s.card ≤ r := by
          simpa using Finset.card_le_univ s
        rw [← mul_add]
        congr 1
        omega
      rw [hpow_m]
      calc
        (2 ^ (b * k) : ℚ) *
            (((2 ^ b : ℚ)⁻¹) ^ s.card *
              ((2 ^ (m * (r - k)) : ℚ) * (2 ^ (m * (k - s.card)) : ℚ)) * (Mint.det : ℚ))
          = ((2 ^ (b * k) : ℚ) * ((2 ^ b : ℚ)⁻¹) ^ s.card) *
              (2 ^ (m * (r - k)) : ℚ) * (2 ^ (m * (k - s.card)) : ℚ) * (Mint.det : ℚ) := by
              ring
        _ = (2 ^ (m * (r - k)) : ℚ) *
              (((2 ^ (b * (k - s.card)) * 2 ^ (m * (k - s.card)) : ℤ) * Mint.det : ℤ) : ℚ) := by
              rw [hpow_b]
              push_cast
              ring
  rw [det_add_eq_sum_finset, Finset.mul_sum]
  choose t ht using hterm
  refine ⟨∑ s : Finset (Fin r), t s, ?_⟩
  rw [Finset.sum_congr rfl (fun s _ => ht s), ← Finset.mul_sum]
  push_cast
  rfl

/-- **Exact Two-Error Rank Floor (no small error)**:
When `|(Z + G).det| = 1`, `Z` has `b` binary places, and `G` is divisible by `2^m`,
the rank `k = Z.rank` satisfies `m * r ≤ (m + b) * k`, i.e. `k ≥ (m / (m + b)) * r`. -/
theorem two_error_rank_floor_exact {r b m : ℕ}
    (Z_int G_int : Matrix (Fin r) (Fin r) ℤ)
    (hdet : |((2 ^ b : ℚ)⁻¹ • Z_int.map (Int.cast : ℤ → ℚ) +
              (2 ^ m : ℚ) • G_int.map (Int.cast : ℤ → ℚ)).det| = 1) :
    let k := ((2 ^ b : ℚ)⁻¹ • Z_int.map (Int.cast : ℤ → ℚ)).rank
    m * r ≤ (m + b) * k := by
  intro k
  have hkr : k ≤ r := by
    simpa [k] using Matrix.rank_le_card_height
      ((2 ^ b : ℚ)⁻¹ • Z_int.map (Int.cast : ℤ → ℚ))
  obtain ⟨t, ht⟩ := two_error_det_dyadic_dvd Z_int G_int k rfl hkr
  have habs := congrArg abs ht
  rw [abs_mul, abs_mul, hdet, mul_one,
    abs_of_pos (by positivity : (0 : ℚ) < (2 ^ (b * k) : ℚ)),
    abs_of_pos (by positivity : (0 : ℚ) < (2 ^ (m * (r - k)) : ℚ))] at habs
  have htne : t ≠ 0 := by
    intro h0
    rw [h0] at habs
    simp only [Int.cast_zero, abs_zero, mul_zero] at habs
    have hpos : (0 : ℚ) < (2 ^ (b * k) : ℚ) := by positivity
    linarith
  have ht1 : (1 : ℚ) ≤ |(t : ℚ)| := by
    have : (1 : ℤ) ≤ |t| := Int.one_le_abs htne
    exact_mod_cast this
  have hineq : (2 ^ (m * (r - k)) : ℚ) ≤ (2 ^ (b * k) : ℚ) := by
    calc
      (2 ^ (m * (r - k)) : ℚ) = (2 ^ (m * (r - k)) : ℚ) * 1 := (mul_one _).symm
      _ ≤ (2 ^ (m * (r - k)) : ℚ) * |(t : ℚ)| :=
          mul_le_mul_of_nonneg_left ht1 (by positivity)
      _ = (2 ^ (b * k) : ℚ) := habs.symm
  have hpow : m * (r - k) ≤ b * k := by
    have hnat : 2 ^ (m * (r - k)) ≤ 2 ^ (b * k) := by exact_mod_cast hineq
    exact (Nat.pow_le_pow_iff_right (by norm_num : 1 < 2)).mp hnat
  have : m * r ≤ m * k + m * (r - k) := by
    rw [← mul_add, Nat.add_sub_cancel' hkr]
  calc
    m * r ≤ m * k + m * (r - k) := this
    _ ≤ m * k + b * k := Nat.add_le_add_left hpow _
    _ = (m + b) * k := by rw [Nat.add_mul]

/-- Fractional form of the exact two-error rank floor:
`rank(Z) ≥ (m / (m + b)) * r`. -/
theorem two_error_rank_floor_ratio {r b m : ℕ} (hmb : 0 < m + b)
    (Z_int G_int : Matrix (Fin r) (Fin r) ℤ)
    (hdet : |((2 ^ b : ℚ)⁻¹ • Z_int.map (Int.cast : ℤ → ℚ) +
              (2 ^ m : ℚ) • G_int.map (Int.cast : ℤ → ℚ)).det| = 1) :
    ((m : ℝ) / ((m + b : ℕ) : ℝ)) * (r : ℝ) ≤
      ((((2 ^ b : ℚ)⁻¹ • Z_int.map (Int.cast : ℤ → ℚ)).rank : ℕ) : ℝ) := by
  have hnat : (m * r : ℝ) ≤ ((m + b) * ((2 ^ b : ℚ)⁻¹ • Z_int.map (Int.cast : ℤ → ℚ)).rank : ℝ) := by
    exact_mod_cast two_error_rank_floor_exact Z_int G_int hdet
  have hpos : (0 : ℝ) < ((m + b : ℕ) : ℝ) := by exact_mod_cast hmb
  rw [div_mul_eq_mul_div, div_le_iff₀ hpos]
  push_cast at hnat ⊢
  linear_combination hnat

/-- General two-error rank floor with a small-error determinant ceiling `0 < |(Z + G).det| ≤ C`:
`m * r - log₂ C ≤ (m + b) * rank(Z)`. -/
theorem two_error_rank_floor_with_small_error {r b m : ℕ}
    (Z_int G_int : Matrix (Fin r) (Fin r) ℤ)
    {C : ℝ} (hC : 0 < C)
    (hdet_pos : 0 < |((2 ^ b : ℚ)⁻¹ • Z_int.map (Int.cast : ℤ → ℚ) +
                      (2 ^ m : ℚ) • G_int.map (Int.cast : ℤ → ℚ)).det|)
    (hdet_le : (|((2 ^ b : ℚ)⁻¹ • Z_int.map (Int.cast : ℤ → ℚ) +
                  (2 ^ m : ℚ) • G_int.map (Int.cast : ℤ → ℚ)).det| : ℝ) ≤ C) :
    let k := ((2 ^ b : ℚ)⁻¹ • Z_int.map (Int.cast : ℤ → ℚ)).rank
    (m : ℝ) * (r : ℝ) - Real.logb 2 C ≤ ((m + b : ℕ) : ℝ) * (k : ℝ) := by
  intro k
  have hkr : k ≤ r := by
    simpa [k] using Matrix.rank_le_card_height
      ((2 ^ b : ℚ)⁻¹ • Z_int.map (Int.cast : ℤ → ℚ))
  obtain ⟨t, ht⟩ := two_error_det_dyadic_dvd Z_int G_int k rfl hkr
  have habs := congrArg abs ht
  rw [abs_mul, abs_mul,
    abs_of_pos (by positivity : (0 : ℚ) < (2 ^ (b * k) : ℚ)),
    abs_of_pos (by positivity : (0 : ℚ) < (2 ^ (m * (r - k)) : ℚ))] at habs
  have htne : t ≠ 0 := by
    intro h0
    rw [h0] at habs
    simp only [Int.cast_zero, abs_zero, mul_zero] at habs
    have hpos : (0 : ℚ) < (2 ^ (b * k) : ℚ) *
        |((2 ^ b : ℚ)⁻¹ • Z_int.map (Int.cast : ℤ → ℚ) +
          (2 ^ m : ℚ) • G_int.map (Int.cast : ℤ → ℚ)).det| :=
      mul_pos (by positivity) hdet_pos
    linarith
  have ht1 : (1 : ℝ) ≤ |(t : ℝ)| := by
    have : (1 : ℤ) ≤ |t| := Int.one_le_abs htne
    exact_mod_cast this
  have habsR : (2 : ℝ) ^ (b * k) *
      (|((2 ^ b : ℚ)⁻¹ • Z_int.map (Int.cast : ℤ → ℚ) +
         (2 ^ m : ℚ) • G_int.map (Int.cast : ℤ → ℚ)).det| : ℝ) =
      (2 : ℝ) ^ (m * (r - k)) * |(t : ℝ)| := by
    exact_mod_cast habs
  have hineq : (2 : ℝ) ^ (m * (r - k)) ≤ (2 : ℝ) ^ (b * k) * C := by
    calc
      (2 : ℝ) ^ (m * (r - k)) = (2 : ℝ) ^ (m * (r - k)) * 1 := (mul_one _).symm
      _ ≤ (2 : ℝ) ^ (m * (r - k)) * |(t : ℝ)| :=
          mul_le_mul_of_nonneg_left ht1 (by positivity)
      _ = (2 : ℝ) ^ (b * k) *
          (|((2 ^ b : ℚ)⁻¹ • Z_int.map (Int.cast : ℤ → ℚ) +
             (2 ^ m : ℚ) • G_int.map (Int.cast : ℤ → ℚ)).det| : ℝ) := habsR.symm
      _ ≤ (2 : ℝ) ^ (b * k) * C :=
          mul_le_mul_of_nonneg_left hdet_le (by positivity)
  have hlog := Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2) (by positivity) hineq
  rw [Real.logb_pow, Real.logb_self_eq_one (by norm_num : (1 : ℝ) < 2), mul_one,
    Real.logb_mul (by positivity) hC.ne',
    Real.logb_pow, Real.logb_self_eq_one (by norm_num : (1 : ℝ) < 2), mul_one] at hlog
  push_cast at hlog ⊢
  have hsub : (m : ℝ) * ((r - k : ℕ) : ℝ) = (m : ℝ) * (r : ℝ) - (m : ℝ) * (k : ℝ) := by
    rw [Nat.cast_sub hkr]; ring
  rw [hsub] at hlog
  linear_combination hlog

/-- Numeric floor benchmarks from the transcript:
`(r = 2, m = 4, b = 4) → 1 ≤ rank`, `(r = 2, m = 4, b = 0) → 2 ≤ rank`,
and `(r = 2^20, m = 20, b = 400) → 2^20 / 21 ≤ rank`. -/
theorem transcript_rank_floor_benchmarks :
    ((4 : ℝ) / (4 + 4)) * 2 = 1 ∧
    ((4 : ℝ) / (4 + 0)) * 2 = 2 ∧
    ((20 : ℝ) / (20 + 400)) * (2 ^ 20 : ℝ) = (2 ^ 20 : ℝ) / 21 := by
  norm_num

end InfoGeometry.Canonical.TwoErrorDeterminantRankFloor
