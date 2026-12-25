/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Nat.GCD.BigOperators
import Mathlib.Data.Matrix.Basic
import Mathlib.Data.Matrix.Mul
import Mathlib.Data.ZMod.Basic
import Mathlib.RingTheory.Int.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import InfoGeometry.PureMath.GolayLeechNarain

/-!
# Modular Residue-Channel Descent for Split-Signature Forms and Nilpotent Shears

Pure-mathematics formalization of:
1. Two-channel Chinese Remainder Theorem congruence lifting and signed uniqueness
   for coprime moduli `m₁, m₂`.
2. Exact descent of square-zero matrices (`N * N = 0`) and orthogonal group
   elements (`gᵀ * η * g = η`) along the canonical reduction ring homomorphism
   `Int.castRingHom (ZMod m)`.
3. Modular descent of the hyperbolic Witt split-signature identity
   `‖n + w‖² - ‖n - w‖² = 4 (n · w)` in every residue channel `ZMod m`.
4. Modular descent of Conway's isotropic vector `w = (0, 1, …, 24; 70)` and
   index-2 nilpotency of its rank-1 operator `N_w(v) = ⟨w, v⟩ • w` in every
   residue channel `ZMod m`.
5. Non-commutativity witness on `Matrix (Fin 2) (Fin 2) (ZMod m)` for `1 < m`.
-/

set_option autoImplicit false

namespace InfoGeometry.PureMath.OzakiNarainLeechCRT

open InfoGeometry.PureMath.GolayLeechNarain

section CRTReconstruction

/-- Two-channel CRT congruence lifting for coprime moduli `m₁, m₂`. -/
theorem crt_two_channel_reconstruction (m₁ m₂ : ℕ) (h_coprime : Nat.Coprime m₁ m₂)
    (x y : ℤ)
    (h1 : (x : ZMod m₁) = (y : ZMod m₁))
    (h2 : (x : ZMod m₂) = (y : ZMod m₂)) :
    (x : ZMod (m₁ * m₂)) = (y : ZMod (m₁ * m₂)) := by
  have hdvd1 : (m₁ : ℤ) ∣ (x - y) := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    push_cast
    exact sub_eq_zero.mpr h1
  have hdvd2 : (m₂ : ℤ) ∣ (x - y) := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    push_cast
    exact sub_eq_zero.mpr h2
  have hcop : IsCoprime (m₁ : ℤ) (m₂ : ℤ) := Int.isCoprime_iff_nat_coprime.mpr h_coprime
  have hmul : ((m₁ * m₂ : ℕ) : ℤ) ∣ (x - y) := by
    push_cast
    exact hcop.mul_dvd hdvd1 hdvd2
  have hz : ((x - y : ℤ) : ZMod (m₁ * m₂)) = 0 :=
    (ZMod.intCast_zmod_eq_zero_iff_dvd (x - y) (m₁ * m₂)).mpr hmul
  push_cast at hz
  exact sub_eq_zero.mp hz

/-- Uniqueness of signed integer reconstruction from two coprime residue channels
    when `|x - y| < m₁ * m₂`. -/
theorem crt_signed_unique (m₁ m₂ : ℕ) (h_coprime : Nat.Coprime m₁ m₂)
    (x y : ℤ)
    (hlow : -(m₁ * m₂ : ℤ) < x - y)
    (hhigh : x - y < (m₁ * m₂ : ℤ))
    (h1 : (x : ZMod m₁) = (y : ZMod m₁))
    (h2 : (x : ZMod m₂) = (y : ZMod m₂)) :
    x = y := by
  have h12 : (x : ZMod (m₁ * m₂)) = (y : ZMod (m₁ * m₂)) :=
    crt_two_channel_reconstruction m₁ m₂ h_coprime x y h1 h2
  have hdvd : ((m₁ * m₂ : ℕ) : ℤ) ∣ (x - y) := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    push_cast
    exact sub_eq_zero.mpr h12
  push_cast at hdvd
  rcases hdvd with ⟨k, hk⟩
  have hk0 : k = 0 := by nlinarith [hlow, hhigh]
  subst hk0
  linarith

/-- General `s`-channel Chinese Remainder Theorem congruence lifting:
    if `m : Fin s → ℕ` are pairwise coprime and `x ≡ y (mod m i)` for every `i`,
    then `x ≡ y (mod ∏ i, m i)`. -/
theorem crt_fin_prod_unique : ∀ {s : ℕ} (m : Fin s → ℕ)
    (_h_coprime : ∀ i j : Fin s, i ≠ j → Nat.Coprime (m i) (m j))
    (x y : ℤ)
    (_h_all : ∀ i : Fin s, (x : ZMod (m i)) = (y : ZMod (m i))),
    (x : ZMod (∏ i : Fin s, m i)) = (y : ZMod (∏ i : Fin s, m i))
  | 0, _, _, x, y, _ => by
      rw [Fin.prod_univ_zero]
      exact Subsingleton.elim _ _
  | s + 1, m, h_coprime, x, y, h_all => by
      rw [Fin.prod_univ_succ]
      have h_tail_cop : ∀ i j : Fin s, i ≠ j → Nat.Coprime (m i.succ) (m j.succ) :=
        fun i j hij => h_coprime i.succ j.succ (Fin.succ_injective s |>.ne hij)
      have h_tail_eq : (x : ZMod (∏ i : Fin s, m i.succ)) = (y : ZMod (∏ i : Fin s, m i.succ)) :=
        crt_fin_prod_unique (fun i => m i.succ) h_tail_cop x y (fun i => h_all i.succ)
      have h_head_cop : Nat.Coprime (m 0) (∏ i : Fin s, m i.succ) :=
        Nat.coprime_prod_right_iff.mpr fun i _ =>
          h_coprime 0 i.succ (Fin.succ_ne_zero i).symm
      exact crt_two_channel_reconstruction (m 0) (∏ i : Fin s, m i.succ) h_head_cop x y
        (h_all 0) h_tail_eq

/-- Base-`2^B` dyadic digit slice `⌊X / 2^(k*B)⌋ mod 2^B` (Ozaki Scheme I band). -/
def ozakiISlice (X : ℤ) (B k : ℕ) : ℤ :=
  (X / (2 : ℤ) ^ (k * B)) % (2 : ℤ) ^ B

/-- At `B = 1` and `k = 0`, the lowest dyadic slice is the exact mod-2 bitplane. -/
theorem ozaki_i_zero_slice_is_bitplane (X : ℤ) :
    ozakiISlice X 1 0 = X % 2 := by
  simp [ozakiISlice]

end CRTReconstruction

section ModularDescent

/-- Exact descent of square-zero matrices (`N² = 0`) into every residue channel `ZMod m`. -/
theorem drazin_radical_descends_to_crt_channel {n : ℕ} (m : ℕ)
    (N : Matrix (Fin n) (Fin n) ℤ) (hN2 : N * N = 0) :
    N.map (Int.castRingHom (ZMod m)) * N.map (Int.castRingHom (ZMod m)) = 0 := by
  rw [← Matrix.map_mul, hN2]
  ext i j
  simp

/-- Exact descent of the orthogonal preservation law `gᵀ η g = η` into every residue
    channel `ZMod m` (homomorphism `O(η; ℤ) → O(η; ZMod m)`). -/
theorem narain_orthogonal_descends_to_crt_channel {n : ℕ} (m : ℕ)
    (g η : Matrix (Fin n) (Fin n) ℤ) (hg : g.transpose * η * g = η) :
    let φ := Int.castRingHom (ZMod m)
    (g.map φ).transpose * (η.map φ) * (g.map φ) = η.map φ := by
  intro φ
  have htr : (g.map φ).transpose = g.transpose.map φ := by
    ext i j
    rfl
  rw [htr, ← Matrix.map_mul, ← Matrix.map_mul, hg]

/-- Hyperbolic Witt pairing modulo `m`. -/
def wittQuadZMod (m : ℕ) {d : ℕ} (n w : Fin d → ZMod m) : ZMod m :=
  ∑ r : Fin d, n r * w r

/-- Exact descent of the split-signature identity `‖n + w‖² - ‖n - w‖² = 4 (n · w)`
    into every residue channel `ZMod m`. -/
theorem narain_split_sig_crt_channel (m : ℕ) {d : ℕ} (n w : Fin d → ℤ) :
    let n_m : Fin d → ZMod m := fun i => (n i : ZMod m)
    let w_m : Fin d → ZMod m := fun i => (w i : ZMod m)
    (∑ r : Fin d, (n_m r + w_m r) ^ 2) - (∑ r : Fin d, (n_m r - w_m r) ^ 2) =
      (4 : ZMod m) * wittQuadZMod m n_m w_m := by
  intro n_m w_m
  unfold wittQuadZMod
  rw [← Finset.sum_sub_distrib, Finset.mul_sum]
  exact Finset.sum_congr rfl fun r _ => by ring

/-- Signature `(25, 1)` bilinear pairing modulo `m` on `(ZMod m)²⁶`. -/
def lorentzMetric26ZMod (m : ℕ) (x y : Fin 26 → ZMod m) : ZMod m :=
  (∑ i : Fin 25, x (Fin.castLE (by decide) i) * y (Fin.castLE (by decide) i)) -
  x (Fin.last 25) * y (Fin.last 25)

/-- Conway's vector remains isotropic in every residue channel `ZMod m`. -/
theorem conway_weyl_vector_null_zmod (m : ℕ) :
    let w_m : Fin 26 → ZMod m := fun i => (conwayWeylVector i : ZMod m)
    lorentzMetric26ZMod m w_m w_m = 0 := by
  intro w_m
  have hcast : lorentzMetric26ZMod m w_m w_m =
      (lorentzMetric26 conwayWeylVector conwayWeylVector : ZMod m) := by
    unfold lorentzMetric26ZMod lorentzMetric26
    push_cast
    rfl
  rw [hcast, conway_weyl_vector_is_null, Int.cast_zero]

/-- Homogeneity of `lorentzMetric26ZMod` in the right argument. -/
lemma lorentz_metric26_zmod_smul_right (m : ℕ) (c : ZMod m) (x y : Fin 26 → ZMod m) :
    lorentzMetric26ZMod m x (c • y) = c * lorentzMetric26ZMod m x y := by
  unfold lorentzMetric26ZMod
  simp only [Pi.smul_apply, smul_eq_mul]
  have hsum : (∑ i : Fin 25, x (Fin.castLE (by decide) i) * (c * y (Fin.castLE (by decide) i))) =
      c * ∑ i : Fin 25, x (Fin.castLE (by decide) i) * y (Fin.castLE (by decide) i) := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by ring
  rw [hsum]
  ring

/-- Rank-1 operator `N_w(v) = ⟨w, v⟩ • w` reduced modulo `m`. -/
def nullShearOperatorZMod (m : ℕ) (v : Fin 26 → ZMod m) : Fin 26 → ZMod m :=
  let w_m : Fin 26 → ZMod m := fun i => (conwayWeylVector i : ZMod m)
  (lorentzMetric26ZMod m w_m v) • w_m

/-- Exact index-2 nilpotency of the Conway null shear in every CRT channel `ZMod m`. -/
theorem conway_null_shear_index_two_zmod (m : ℕ) (v : Fin 26 → ZMod m) :
    nullShearOperatorZMod m (nullShearOperatorZMod m v) = 0 := by
  dsimp only [nullShearOperatorZMod]
  rw [lorentz_metric26_zmod_smul_right, conway_weyl_vector_null_zmod, mul_zero, zero_smul]

/-- Non-commutativity witness on `Matrix (Fin 2) (Fin 2) (ZMod m)` for every `m > 1`. -/
theorem mat2_zmod_noncomm_witness (m : ℕ) [Fact (1 < m)] :
    ∃ A B : Matrix (Fin 2) (Fin 2) (ZMod m), A * B ≠ B * A := by
  let A : Matrix (Fin 2) (Fin 2) (ZMod m) := Matrix.of fun i j => if i = 0 ∧ j = 0 then 1 else 0
  let B : Matrix (Fin 2) (Fin 2) (ZMod m) := Matrix.of fun i j => if i = 0 ∧ j = 1 then 1 else 0
  refine ⟨A, B, ?_⟩
  intro h
  have h01 := congrArg (fun M : Matrix (Fin 2) (Fin 2) (ZMod m) => M 0 1) h
  simp [A, B, Matrix.mul_apply] at h01

/-- Concrete non-commutativity witness on `Matrix (Fin 2) (Fin 2) ℤ`. -/
theorem mat2_int_noncomm_witness :
    ∃ A B : Matrix (Fin 2) (Fin 2) ℤ, A * B ≠ B * A := by
  refine ⟨Matrix.of fun i j => if i = 0 ∧ j = 0 then 1 else 0,
          Matrix.of fun i j => if i = 0 ∧ j = 1 then 1 else 0, ?_⟩
  intro h
  have h01 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℤ => M 0 1) h
  simp [Matrix.mul_apply] at h01

end ModularDescent

#print axioms crt_two_channel_reconstruction
#print axioms crt_signed_unique
#print axioms crt_fin_prod_unique
#print axioms ozaki_i_zero_slice_is_bitplane
#print axioms drazin_radical_descends_to_crt_channel
#print axioms narain_orthogonal_descends_to_crt_channel
#print axioms narain_split_sig_crt_channel
#print axioms conway_weyl_vector_null_zmod
#print axioms conway_null_shear_index_two_zmod
#print axioms mat2_zmod_noncomm_witness

end InfoGeometry.PureMath.OzakiNarainLeechCRT
