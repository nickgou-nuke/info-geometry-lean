/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Int.Basic
import Mathlib.Data.Int.ModEq
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import InfoGeometry.Canonical.OzakiIICRTExactness

set_option autoImplicit false

namespace InfoGeometry.Singular.OzakiCrtDotProductExact

open InfoGeometry.Canonical.OzakiIICRTExactness

/-!
# Finite-Sum Ozaki-II CRT Dot-Product Exact Recovery

Connects finite matrix-multiplication inner sums `∑ t : Fin K, a t * b t` directly
to the kernel-verified CRT & Garner owners in `InfoGeometry.Canonical.OzakiIICRTExactness`:
1. Symmetric-bound uniqueness `crt_exact_integer_recovery` (`2 * B < M`).
2. Finite-sum magnitude bound `abs_sum_mul_le`: `|∑ t ∈ s, a t * b t| ≤ s.card * A_max * B_max`.
3. Per-modulus inner-product congruence `sum_mul_modEq_mod`:
   `∑ t ∈ s, (a t % m) * (b t % m) ≡ ∑ t ∈ s, a t * b t [ZMOD m]`.
4. Pairwise-coprime `Finset` CRT lifting `modEq_finset_prod_of_pairwise_coprime`
   and full finite dot-product recovery `ozaki_crt_dot_product_exact`.
5. Direct Garner composition `ozaki_ii_dot_product_garner_exact` and the GB10 15-modulus
   correspondence `gb10Moduli15_mantissa53_dot_product_exact` for `K ≤ 128`.
-/

/-- Symmetric-interval modular uniqueness: any two integers `X, Y ∈ [-B, B]` satisfying
`X ≡ Y [ZMOD M]` with `2 * B < M` are identically equal. -/
theorem crt_exact_integer_recovery (X Y M B : ℤ)
    (hX_lower : -B ≤ X) (hX_upper : X ≤ B)
    (hY_lower : -B ≤ Y) (hY_upper : Y ≤ B)
    (hM_capacity : 2 * B < M)
    (hcrt : X ≡ Y [ZMOD M]) :
    X = Y := by
  have hB_nonneg : 0 ≤ B := by linarith [hX_lower, hX_upper]
  have hM_pos : 0 < M := by linarith [hB_nonneg, hM_capacity]
  have h_abs : |X| ≤ B := abs_le.mpr ⟨hX_lower, hX_upper⟩
  have h_bound : 2 * |X| < M := by linarith [h_abs, hM_capacity]
  have h_range : -M < 2 * Y ∧ 2 * Y ≤ M := by
    constructor <;> linarith [hY_lower, hY_upper, hM_capacity]
  exact (ozaki_ii_crt_exact_recovery X Y M hM_pos h_bound h_range hcrt.symm).symm

/-- Magnitude bound for a finite integer dot product over any `Finset`:
`|∑ t ∈ s, a t * b t| ≤ s.card * A_max * B_max`. -/
theorem abs_sum_mul_le {ι : Type*} [DecidableEq ι] (s : Finset ι)
    (a b : ι → ℤ) (A_max B_max : ℤ)
    (hA0 : 0 ≤ A_max) (hB0 : 0 ≤ B_max)
    (ha : ∀ t ∈ s, |a t| ≤ A_max)
    (hb : ∀ t ∈ s, |b t| ≤ B_max) :
    |∑ t ∈ s, a t * b t| ≤ (s.card : ℤ) * A_max * B_max := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert x s hx ih =>
      rw [Finset.sum_insert hx, Finset.card_insert_of_notMem hx]
      have ha_x : |a x| ≤ A_max := ha x (Finset.mem_insert_self x s)
      have hb_x : |b x| ≤ B_max := hb x (Finset.mem_insert_self x s)
      have hterm : |a x * b x| ≤ A_max * B_max := by
        rw [abs_mul]
        exact mul_le_mul ha_x hb_x (abs_nonneg (b x)) hA0
      have ih_s := ih (fun t ht => ha t (Finset.mem_insert_of_mem ht))
        (fun t ht => hb t (Finset.mem_insert_of_mem ht))
      have htri : |a x * b x + ∑ t ∈ s, a t * b t| ≤
          |a x * b x| + |∑ t ∈ s, a t * b t| := abs_add_le _ _
      push_cast
      nlinarith [hterm, ih_s, htri, hA0, hB0]

/-- Reducing each factor modulo `m` preserves the exact finite dot product modulo `m`. -/
theorem sum_mul_modEq_mod {ι : Type*} [DecidableEq ι] (s : Finset ι)
    (a b : ι → ℤ) (m : ℤ) :
    (∑ t ∈ s, (a t % m) * (b t % m)) ≡ (∑ t ∈ s, a t * b t) [ZMOD m] := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert x s hx ih =>
      rw [Finset.sum_insert hx, Finset.sum_insert hx]
      have hmul : (a x % m) * (b x % m) ≡ a x * b x [ZMOD m] :=
        (Int.mod_modEq (a x) m).mul (Int.mod_modEq (b x) m)
      exact hmul.add ih

private lemma coprime_mul_dvd_int {a b c : ℤ}
    (hcop : IsCoprime a b) (ha : a ∣ c) (hb : b ∣ c) :
    a * b ∣ c := by
  rcases hcop with ⟨u, v, huv⟩
  rcases ha with ⟨p, rfl⟩
  rcases hb with ⟨q, hq⟩
  refine ⟨u * q + v * p, ?_⟩
  calc
    a * p = (u * a + v * b) * (a * p) := by rw [huv, one_mul]
    _ = u * a * (a * p) + v * b * (a * p) := by ring
    _ = u * a * (b * q) + v * b * (a * p) := by rw [hq]
    _ = a * b * (u * q + v * p) := by ring

private lemma coprime_finset_prod_right {ι : Type*} [DecidableEq ι] (I : Finset ι)
    (m : ι → ℤ) (a : ℤ) (h : ∀ j ∈ I, IsCoprime a (m j)) :
    IsCoprime a (∏ j ∈ I, m j) := by
  induction I using Finset.induction_on with
  | empty =>
      simp
      exact ⟨0, 1, by simp⟩
  | insert j s hj ih =>
      rw [Finset.prod_insert hj]
      have h1 : IsCoprime a (m j) := h j (Finset.mem_insert_self j s)
      have h2 : IsCoprime a (∏ k ∈ s, m k) := ih (fun k hk => h k (Finset.mem_insert_of_mem hk))
      rcases h1 with ⟨u1, v1, huv1⟩
      rcases h2 with ⟨u2, v2, huv2⟩
      refine ⟨u1 * u2 * a + u1 * v2 * (∏ k ∈ s, m k) + u2 * v1 * m j, v1 * v2, ?_⟩
      calc
        (u1 * u2 * a + u1 * v2 * (∏ k ∈ s, m k) + u2 * v1 * m j) * a +
            (v1 * v2) * (m j * ∏ k ∈ s, m k)
            = (u1 * a + v1 * m j) * (u2 * a + v2 * ∏ k ∈ s, m k) := by ring
        _ = 1 * 1 := by rw [huv1, huv2]
        _ = 1 := by ring

/-- Pairwise-coprime CRT lifting across any finite modulus index set `I`. -/
theorem modEq_finset_prod_of_pairwise_coprime {ι : Type*} [DecidableEq ι]
    (I : Finset ι) (m : ι → ℤ) (X Y : ℤ)
    (hpair : (I : Set ι).Pairwise (fun i j => IsCoprime (m i) (m j)))
    (hfor : ∀ i ∈ I, X ≡ Y [ZMOD m i]) :
    X ≡ Y [ZMOD ∏ i ∈ I, m i] := by
  induction I using Finset.induction_on with
  | empty =>
      simp [Int.modEq_iff_dvd]
  | insert i s hi ih =>
      rw [Finset.prod_insert hi]
      have hhead : m i ∣ Y - X :=
        Int.modEq_iff_dvd.mp (hfor i (Finset.mem_insert_self i s))
      have htail_pair : (s : Set ι).Pairwise (fun a b => IsCoprime (m a) (m b)) :=
        hpair.mono (Finset.coe_subset.mpr (Finset.subset_insert i s))
      have htail : (∏ k ∈ s, m k) ∣ Y - X :=
        Int.modEq_iff_dvd.mp (ih htail_pair fun k hk => hfor k (Finset.mem_insert_of_mem hk))
      have hcop : IsCoprime (m i) (∏ k ∈ s, m k) :=
        coprime_finset_prod_right s m (m i) fun k hk =>
          hpair (Finset.mem_insert_self i s) (Finset.mem_insert_of_mem hk) (fun hne => hi (hne ▸ hk))
      exact Int.modEq_iff_dvd.mpr (coprime_mul_dvd_int hcop hhead htail)

/-- **Full Finite-Sum Ozaki-II CRT Recovery Theorem:**
If `a, b : Fin K → ℤ` are bounded by `A_max, B_max ≥ 0`, `m : ι → ℤ` are pairwise coprime
on `I` with total modulus product `M > 2 * K * A_max * B_max`, and `Y` lies in
`[-K*A_max*B_max, K*A_max*B_max]` and matches every per-modulus tensor-core dot product
`∑ t : Fin K, (a t % m i) * (b t % m i) ≡ Y [ZMOD m i]`, then `∑ t, a t * b t = Y`
with identically zero rounding or cancellation error. -/
theorem ozaki_crt_dot_product_exact {ι : Type*} [DecidableEq ι]
    (K : ℕ) (I : Finset ι) (m : ι → ℤ) (a b : Fin K → ℤ) (Y A_max B_max : ℤ)
    (hA0 : 0 ≤ A_max) (hB0 : 0 ≤ B_max)
    (ha : ∀ t : Fin K, |a t| ≤ A_max)
    (hb : ∀ t : Fin K, |b t| ≤ B_max)
    (hpair : (I : Set ι).Pairwise (fun i j => IsCoprime (m i) (m j)))
    (hY : |Y| ≤ (K : ℤ) * A_max * B_max)
    (hM : 2 * ((K : ℤ) * A_max * B_max) < ∏ i ∈ I, m i)
    (hmod : ∀ i ∈ I, (∑ t : Fin K, (a t % m i) * (b t % m i)) ≡ Y [ZMOD m i]) :
    ∑ t : Fin K, a t * b t = Y := by
  have hX_abs : |∑ t : Fin K, a t * b t| ≤ (K : ℤ) * A_max * B_max := by
    simpa using abs_sum_mul_le (Finset.univ : Finset (Fin K)) a b A_max B_max hA0 hB0
      (fun t _ => ha t) (fun t _ => hb t)
  have hX_bounds := abs_le.mp hX_abs
  have hY_bounds := abs_le.mp hY
  have hcrt : (∑ t : Fin K, a t * b t) ≡ Y [ZMOD ∏ i ∈ I, m i] := by
    apply modEq_finset_prod_of_pairwise_coprime I m _ Y hpair
    intro i hi
    exact (sum_mul_modEq_mod (Finset.univ : Finset (Fin K)) a b (m i)).symm.trans (hmod i hi)
  exact crt_exact_integer_recovery (∑ t : Fin K, a t * b t) Y (∏ i ∈ I, m i)
    ((K : ℤ) * A_max * B_max) hX_bounds.1 hX_bounds.2 hY_bounds.1 hY_bounds.2 hM hcrt

/-- Connects finite integer dot products directly to `garnerReconstruct` and `symmetricCenter`
in `InfoGeometry.Canonical.OzakiIICRTExactness` for any pairwise-coprime modulus list `ms`. -/
theorem ozaki_ii_dot_product_garner_exact
    (K : ℕ) (ms : List ℕ) (a b : Fin K → ℤ) (A_max B_max : ℤ)
    (hms_pos : ∀ m ∈ ms, 0 < m)
    (hms_cop : ms.Pairwise Nat.Coprime)
    (hA0 : 0 ≤ A_max) (hB0 : 0 ≤ B_max)
    (ha : ∀ t : Fin K, |a t| ≤ A_max)
    (hb : ∀ t : Fin K, |b t| ≤ B_max)
    (hM : 2 * ((K : ℤ) * A_max * B_max) < (ms.prod : ℤ)) :
    symmetricCenter ms.prod
        (garnerReconstruct ms
          (ms.map fun (m : ℕ) => (∑ t : Fin K, (a t % (m : ℤ)) * (b t % (m : ℤ))) % (m : ℤ))) =
      ∑ t : Fin K, a t * b t := by
  have hX_abs : |∑ t : Fin K, a t * b t| ≤ (K : ℤ) * A_max * B_max := by
    simpa using abs_sum_mul_le (Finset.univ : Finset (Fin K)) a b A_max B_max hA0 hB0
      (fun t _ => ha t) (fun t _ => hb t)
  have h_bound : 2 * |∑ t : Fin K, a t * b t| < (ms.prod : ℤ) := by
    linarith [hX_abs, hM]
  refine ozaki_ii_garner_exact_recovery_of_residue_congruence ms hms_pos hms_cop
    (∑ t : Fin K, a t * b t) h_bound
    (fun m => ∑ t : Fin K, (a t % (m : ℤ)) * (b t % (m : ℤ))) ?_
  intro m hm
  exact sum_mul_modEq_mod Finset.univ a b (m : ℤ)

/-- Exact GB10 15-modulus (`gb10Moduli15`) Garner recovery for any 53-bit integer dot product
of inner dimension `K ≤ 128` (`2 * K * 2^53 * 2^53 ≤ 2^114 < gb10Moduli15.prod`). -/
theorem gb10Moduli15_mantissa53_dot_product_exact
    {K : ℕ} (hK : K ≤ 128) (a b : Fin K → ℤ)
    (ha : ∀ t : Fin K, |a t| ≤ 2 ^ 53)
    (hb : ∀ t : Fin K, |b t| ≤ 2 ^ 53) :
    symmetricCenter gb10Moduli15.prod
        (garnerReconstruct gb10Moduli15
          (gb10Moduli15.map fun (m : ℕ) =>
            (∑ t : Fin K, (a t % (m : ℤ)) * (b t % (m : ℤ))) % (m : ℤ))) =
      ∑ t : Fin K, a t * b t := by
  apply ozaki_ii_dot_product_garner_exact K gb10Moduli15 a b (2 ^ 53) (2 ^ 53)
    gb10Moduli15_pos gb10Moduli15_pairwise_coprime (by norm_num) (by norm_num) ha hb
  have hK_z : (K : ℤ) ≤ 128 := by exact_mod_cast hK
  have h_prod : 2 * ((K : ℤ) * (2 ^ 53 : ℤ) * (2 ^ 53 : ℤ)) ≤ (2 ^ 114 : ℤ) := by
    have hpow : (2 : ℤ) * ((128 : ℤ) * (2 ^ 53 : ℤ) * (2 ^ 53 : ℤ)) = (2 ^ 114 : ℤ) := by
      norm_num
    nlinarith [hK_z]
  exact lt_of_le_of_lt h_prod gb10Moduli15_prod_gt_two_pow_114

end InfoGeometry.Singular.OzakiCrtDotProductExact
