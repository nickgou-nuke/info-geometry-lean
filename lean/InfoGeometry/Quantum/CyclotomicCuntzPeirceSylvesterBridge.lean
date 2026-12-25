/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import InfoGeometry.SuperMetriplectic.WittCyclotomicBridge
import InfoGeometry.Canonical.GrassmannianBundleCyclotomicOrientability
import InfoGeometry.Quantum.SylvesterWeylBraidBridge
import InfoGeometry.Canonical.SylvesterIwasawaKAN
import InfoGeometry.NCG.CuntzColimitKMSTiltGNS
import Mathlib.Basic.Complex.Basic
import Mathlib.Analysis.Real.Sqrt
import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots
import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Ring

/-!
# Cyclotomic Peirce Projectors, Sylvester Clock/Shift Conjugation, and Toeplitz–Cuntz Boundary

Formalizes:
1. Arbitrary `d ≥ 1` (`[NeZero d]`) cyclotomic Fourier-Peirce projectors `cyclotomicPeirceProj`
   for `U^d = 1`, proving idempotency, orthogonality, partition of unity, and spectral
   decomposition (`spectral_decomp_of_root_of_unity`).
2. Sylvester–Weyl–Schwinger clock/shift conjugation (`sylvester_shift_conjugates_peirce`)
   instantiated concretely on `SylvesterWeylBraid.clockMatrix` and `shiftMatrix` via
   `sylvester_weyl_braid_relation` and `SylvesterIwasawaKAN.IsSylvesterPair`.
3. `ToeplitzCuntzIsometricFamily` without completeness, isolating `toeplitzCuntzDefect`
   (idempotent, annihilates range, vanishes iff lifting to `InfoGeometry.NCG.CuntzSystem`).
4. `nilpotent_vs_cyclotomic_separation` (`N^d = 0` vs `U^d = 1`) and `d = 3` specialization
   `wittCyclotomic3_specializes_general` bridging to `WittCyclotomicBridge.witt_cyclotomic3_cube`.
-/

set_option autoImplicit false

namespace InfoGeometry.Quantum.CyclotomicCuntzPeirceSylvesterBridge

open scoped BigOperators
open InfoGeometry.Canonical.GrassmannianBundleCyclotomicOrientability
open InfoGeometry.Canonical.SylvesterIwasawaKAN
open InfoGeometry.SuperMetriplectic.MajoranaSouriauMetriplecticLoxodromic

section CyclotomicPeirce

/-- Power reduction modulo `d` in any monoid when `x ^ d = 1`. -/
lemma pow_mod_of_pow_eq_one {d : ℕ} [NeZero d] {M : Type*} [Monoid M]
    (x : M) (hx : x ^ d = 1) (n : ℕ) :
    x ^ n = x ^ (n % d) := by
  conv_lhs => rw [← Nat.div_add_mod n d]
  rw [pow_add, pow_mul, hx, one_pow, one_mul]

/-- `ZMod d` additive exponent law when `x ^ d = 1`. -/
lemma pow_zmod_add {d : ℕ} [NeZero d] {M : Type*} [Monoid M]
    (x : M) (hx : x ^ d = 1) (a b : ZMod d) :
    x ^ (a + b).val = x ^ a.val * x ^ b.val := by
  rw [ZMod.val_add, ← pow_mod_of_pow_eq_one x hx (a.val + b.val), pow_add]

/-- `ZMod d` multiplicative exponent law when `x ^ d = 1`. -/
lemma pow_zmod_mul {d : ℕ} [NeZero d] {M : Type*} [Monoid M]
    (x : M) (hx : x ^ d = 1) (a b : ZMod d) :
    x ^ (a * b).val = (x ^ a.val) ^ b.val := by
  rw [ZMod.val_mul, ← pow_mod_of_pow_eq_one x hx (a.val * b.val), pow_mul]

/-- `ZMod d` power of `1` reduces to `x` when `x ^ d = 1`. -/
lemma pow_zmod_one {d : ℕ} [NeZero d] {M : Type*} [Monoid M]
    (x : M) (hx : x ^ d = 1) :
    x ^ (1 : ZMod d).val = x := by
  rw [show (1 : ZMod d) = ((1 : ℕ) : ZMod d) by norm_cast, ZMod.val_natCast,
    ← pow_mod_of_pow_eq_one x hx 1, pow_one]

/-- Cyclotomic sum over `ZMod d` equals `d` at `j = 0` and `0` otherwise over a domain. -/
theorem zmod_primitiveRoot_sum {d : ℕ} [NeZero d] {R : Type*} [CommRing R] [IsDomain R]
    {ω : R} (hω : IsPrimitiveRoot ω d) (j : ZMod d) :
    (∑ m : ZMod d, ω ^ (j * m).val) = if j = 0 then (d : R) else 0 := by
  by_cases hj : j = 0
  · subst hj
    simp only [zero_mul, ZMod.val_zero, pow_zero, Finset.sum_const, Finset.card_univ,
      ZMod.card, nsmul_eq_mul, mul_one, ↓reduceIte]
  · simp only [hj, ↓reduceIte]
    have hterm : ∀ m : ZMod d, ω ^ (j * m).val = (ω ^ j.val) ^ m.val :=
      fun m => pow_zmod_mul ω hω.pow_eq_one j m
    simp_rw [hterm]
    have hrange : (∑ m : ZMod d, (ω ^ j.val) ^ m.val) =
        ∑ m ∈ Finset.range d, (ω ^ j.val) ^ m := by
      refine Finset.sum_bij (fun m _ => m.val) ?_ ?_ ?_ ?_
      · intro m _
        exact Finset.mem_range.mpr (ZMod.val_lt m)
      · intro m₁ _ m₂ _ h
        exact ZMod.val_injective d h
      · intro m hm
        refine ⟨(m : ZMod d), Finset.mem_univ _, ?_⟩
        rw [ZMod.val_natCast, Nat.mod_eq_of_lt (Finset.mem_range.mp hm)]
      · intro m _
        rfl
    rw [hrange]
    have hmul : (ω ^ j.val - 1) * (∑ m ∈ Finset.range d, (ω ^ j.val) ^ m) = 0 := by
      rw [mul_geom_sum, ← pow_mul, mul_comm j.val d, pow_mul, hω.pow_eq_one, one_pow, sub_self]
    have hne : ω ^ j.val - 1 ≠ 0 := by
      apply sub_ne_zero.mpr
      have hj0 : j.val ≠ 0 := fun h => hj (ZMod.val_injective d (by simpa using h))
      exact hω.pow_ne_one_of_pos_of_lt hj0 (ZMod.val_lt j)
    exact (mul_eq_zero.mp hmul).resolve_left hne

/-- Cyclotomic Fourier–Peirce spectral projector onto eigenspace `ω ^ k` of `U` (`U ^ d = 1`). -/
def cyclotomicPeirceProj (d : ℕ) [NeZero d] {R A : Type*} [CommRing R] [Ring A] [Algebra R A]
    [Invertible (d : R)] (ω : R) (U : A) (k : ZMod d) : A :=
  (⅟(d : R)) • ∑ m : ZMod d, (ω ^ ((-k * m).val)) • (U ^ m.val)

/-- Product of two cyclotomic Peirce projectors `P_k * P_l = δ_{k,l} P_k`. -/
theorem cyclotomicPeirceProj_mul {d : ℕ} [NeZero d] {R A : Type*} [CommRing R] [IsDomain R]
    [Ring A] [Algebra R A] [Invertible (d : R)]
    {ω : R} (hω : IsPrimitiveRoot ω d) {U : A} (hU : U ^ d = 1) (k l : ZMod d) :
    cyclotomicPeirceProj d ω U k * cyclotomicPeirceProj d ω U l =
      if k = l then cyclotomicPeirceProj d ω U k else 0 := by
  dsimp [cyclotomicPeirceProj]
  rw [smul_mul_smul_comm, Finset.sum_mul]
  have hrow : ∀ m₁ : ZMod d,
      ((ω ^ (-k * m₁).val) • U ^ m₁.val) * (∑ m₂ : ZMod d, (ω ^ (-l * m₂).val) • U ^ m₂.val) =
        ∑ r : ZMod d,
          (ω ^ (-l * r).val * ω ^ ((l - k) * m₁).val) • U ^ r.val := by
    intro m₁
    rw [Finset.mul_sum]
    have hshift :
        (∑ m₂ : ZMod d, ((ω ^ (-k * m₁).val) • U ^ m₁.val) *
            ((ω ^ (-l * m₂).val) • U ^ m₂.val)) =
          ∑ r : ZMod d, ((ω ^ (-k * m₁).val) • U ^ m₁.val) *
            ((ω ^ (-l * (r - m₁)).val) • U ^ (r - m₁).val) := by
      refine (Fintype.sum_equiv (Equiv.subRight m₁) _ _ (fun r => rfl)).symm
    rw [hshift]
    apply Finset.sum_congr rfl
    intro r _
    rw [smul_mul_smul_comm, ← pow_zmod_add U hU m₁ (r - m₁), add_sub_cancel,
      ← pow_zmod_add ω hω.pow_eq_one (-k * m₁) (-l * (r - m₁)),
      show -k * m₁ + -l * (r - m₁) = -l * r + (l - k) * m₁ by ring,
      pow_zmod_add ω hω.pow_eq_one (-l * r) ((l - k) * m₁)]
  simp_rw [hrow]
  rw [Finset.sum_comm]
  have hcol : ∀ r : ZMod d,
      (∑ m₁ : ZMod d, (ω ^ (-l * r).val * ω ^ ((l - k) * m₁).val) • U ^ r.val) =
        ((ω ^ (-l * r).val) * (∑ m₁ : ZMod d, ω ^ ((l - k) * m₁).val)) • U ^ r.val := by
    intro r
    rw [← Finset.sum_smul, Finset.mul_sum]
  simp_rw [hcol, zmod_primitiveRoot_sum hω (l - k)]
  by_cases hkl : k = l
  · subst hkl
    simp only [sub_self, ↓reduceIte, mul_comm (ω ^ (-k * _).val) (d : R)]
    have hsmul : ∀ r : ZMod d, ((d : R) * ω ^ (-k * r).val) • U ^ r.val =
        (d : R) • ((ω ^ (-k * r).val) • U ^ r.val) := fun r => mul_smul _ _ _
    simp_rw [hsmul, ← Finset.smul_sum, smul_smul, mul_assoc, invOf_mul_self, mul_one]
  · have hne : l - k ≠ 0 := sub_ne_zero.mpr (Ne.symm hkl)
    simp only [hkl, hne, ↓reduceIte, mul_zero, zero_smul, Finset.sum_const_zero, smul_zero]

/-- Each cyclotomic Peirce projector is idempotent (`P_k * P_k = P_k`). -/
theorem cyclotomicPeirceProj_idempotent {d : ℕ} [NeZero d] {R A : Type*} [CommRing R] [IsDomain R]
    [Ring A] [Algebra R A] [Invertible (d : R)]
    {ω : R} (hω : IsPrimitiveRoot ω d) {U : A} (hU : U ^ d = 1) (k : ZMod d) :
    cyclotomicPeirceProj d ω U k * cyclotomicPeirceProj d ω U k =
      cyclotomicPeirceProj d ω U k := by
  rw [cyclotomicPeirceProj_mul hω hU k k, ite_eq_left_iff]
  intro hne
  exact False.elim (hne rfl)

/-- Distinct cyclotomic Peirce projectors are mutually orthogonal (`P_k * P_l = 0`). -/
theorem cyclotomicPeirceProj_orthog {d : ℕ} [NeZero d] {R A : Type*} [CommRing R] [IsDomain R]
    [Ring A] [Algebra R A] [Invertible (d : R)]
    {ω : R} (hω : IsPrimitiveRoot ω d) {U : A} (hU : U ^ d = 1) {k l : ZMod d} (hkl : k ≠ l) :
    cyclotomicPeirceProj d ω U k * cyclotomicPeirceProj d ω U l = 0 := by
  rw [cyclotomicPeirceProj_mul hω hU k l, ite_eq_right_iff]
  intro heq
  exact False.elim (hkl heq)

/-- Completeness of cyclotomic Peirce projectors: `∑ k, P_k = 1`. -/
theorem cyclotomicPeirceProj_sum_one {d : ℕ} [NeZero d] {R A : Type*} [CommRing R] [IsDomain R]
    [Ring A] [Algebra R A] [Invertible (d : R)]
    {ω : R} (hω : IsPrimitiveRoot ω d) (U : A) :
    (∑ k : ZMod d, cyclotomicPeirceProj d ω U k) = 1 := by
  dsimp [cyclotomicPeirceProj]
  rw [← Finset.smul_sum, Finset.sum_comm]
  have hinner : ∀ m : ZMod d,
      (∑ k : ZMod d, (ω ^ (-k * m).val) • U ^ m.val) =
        (if m = 0 then (d : R) else 0) • U ^ m.val := by
    intro m
    rw [← Finset.sum_smul]
    congr 1
    have hbij : (∑ k : ZMod d, ω ^ (-k * m).val) = ∑ k : ZMod d, ω ^ (m * k).val := by
      refine Fintype.sum_equiv (Equiv.neg (ZMod d)) _ _ (fun k => ?_)
      rw [Equiv.neg_apply, mul_comm (-k) m]
    rw [hbij, zmod_primitiveRoot_sum hω m]
  simp_rw [hinner]
  rw [Finset.sum_eq_single (0 : ZMod d)]
  · simp only [↓reduceIte, ZMod.val_zero, pow_zero, smul_smul, invOf_mul_self, one_smul]
  · intro m _ hm
    simp only [hm, ↓reduceIte, zero_smul]
  · intro hmem
    exact False.elim (hmem (Finset.mem_univ 0))

/-- Spectral decomposition of a root of unity: `∑ k, ω^k • P_k = U`. -/
theorem spectral_decomp_of_root_of_unity {d : ℕ} [NeZero d] {R A : Type*} [CommRing R] [IsDomain R]
    [Ring A] [Algebra R A] [Invertible (d : R)]
    {ω : R} (hω : IsPrimitiveRoot ω d) {U : A} (hU : U ^ d = 1) :
    (∑ k : ZMod d, (ω ^ k.val) • cyclotomicPeirceProj d ω U k) = U := by
  dsimp [cyclotomicPeirceProj]
  have hsmul : ∀ k : ZMod d,
      (ω ^ k.val) • ((⅟(d : R)) • ∑ m : ZMod d, (ω ^ (-k * m).val) • U ^ m.val) =
        (⅟(d : R)) • ∑ m : ZMod d, (ω ^ ((1 - m) * k).val) • U ^ m.val := by
    intro k
    rw [smul_comm, Finset.smul_sum]
    congr 1
    apply Finset.sum_congr rfl
    intro m _
    rw [smul_smul, ← pow_zmod_add ω hω.pow_eq_one k (-k * m),
      show k + -k * m = (1 - m) * k by ring]
  simp_rw [hsmul]
  rw [← Finset.smul_sum, Finset.sum_comm]
  have hinner : ∀ m : ZMod d,
      (∑ k : ZMod d, (ω ^ ((1 - m) * k).val) • U ^ m.val) =
        (if m = 1 then (d : R) else 0) • U ^ m.val := by
    intro m
    rw [← Finset.sum_smul]
    congr 1
    rw [zmod_primitiveRoot_sum hω (1 - m)]
    by_cases hm : m = 1
    · subst hm; simp
    · have hne : (1 : ZMod d) - m ≠ 0 := sub_ne_zero.mpr (Ne.symm hm)
      simp [hm, hne]
  simp_rw [hinner]
  rw [Finset.sum_eq_single (1 : ZMod d)]
  · simp only [↓reduceIte, smul_smul, invOf_mul_self, one_smul, pow_zmod_one U hU]
  · intro m _ hm
    simp only [hm, ↓reduceIte, zero_smul]
  · intro hmem
    exact False.elim (hmem (Finset.mem_univ 1))

end CyclotomicPeirce

section SylvesterConjugation

lemma ring_sylvester_pow_left {R A : Type*} [CommRing R] [Ring A] [Algebra R A]
    {ω : R} {X Z : A} (h : Z * X = ω • (X * Z)) :
    ∀ m : ℕ, Z * X ^ m = (ω ^ m) • (X ^ m * Z)
  | 0 => by simp
  | m + 1 => by
      rw [pow_succ, ← mul_assoc, ring_sylvester_pow_left h m, smul_mul_assoc, mul_assoc, h,
        mul_smul_comm, smul_smul, ← pow_succ, mul_assoc]

lemma ring_sylvester_pow_right {R A : Type*} [CommRing R] [Ring A] [Algebra R A]
    {ω : R} {X Z : A} (h : X * Z = ω • (Z * X)) :
    ∀ m : ℕ, X ^ m * Z = (ω ^ m) • (Z * X ^ m)
  | 0 => by simp
  | m + 1 => by
      rw [pow_succ', mul_assoc, ring_sylvester_pow_right h m, mul_smul_comm, ← mul_assoc, h,
        smul_mul_assoc, smul_smul, mul_comm (ω ^ m) ω, ← pow_succ', mul_assoc]

/-- General Sylvester–Weyl–Schwinger clock/shift conjugation:
when `Z * X = ω • (X * Z)`, `Z * P_k = P_{k - 1} * Z`. -/
theorem sylvester_shift_conjugates_peirce {d : ℕ} [NeZero d] {R A : Type*}
    [CommRing R] [Ring A] [Algebra R A] [Invertible (d : R)]
    {ω : R} (hω : ω ^ d = 1) {X Z : A}
    (h_braid : Z * X = ω • (X * Z)) (k : ZMod d) :
    Z * cyclotomicPeirceProj d ω X k = cyclotomicPeirceProj d ω X (k - 1) * Z := by
  dsimp [cyclotomicPeirceProj]
  rw [mul_smul_comm, smul_mul_assoc, Finset.mul_sum, Finset.sum_mul]
  congr 1
  apply Finset.sum_congr rfl
  intro m _
  rw [mul_smul_comm, smul_mul_assoc, ring_sylvester_pow_left h_braid m.val, smul_smul,
    ← pow_zmod_add ω hω (-k * m) m, show -k * m + m = -(k - 1) * m by ring]

/-- Dual braid conjugation: when `X * Z = ω • (Z * X)`, `Z * P_k = P_{k + 1} * Z`. -/
theorem sylvester_dual_conjugates_peirce {d : ℕ} [NeZero d] {R A : Type*}
    [CommRing R] [Ring A] [Algebra R A] [Invertible (d : R)]
    {ω : R} (hω : ω ^ d = 1) {X Z : A}
    (h_braid : X * Z = ω • (Z * X)) (k : ZMod d) :
    Z * cyclotomicPeirceProj d ω X k = cyclotomicPeirceProj d ω X (k + 1) * Z := by
  dsimp [cyclotomicPeirceProj]
  rw [mul_smul_comm, smul_mul_assoc, Finset.mul_sum, Finset.sum_mul]
  congr 1
  apply Finset.sum_congr rfl
  intro m _
  rw [mul_smul_comm, smul_mul_assoc]
  have h_inv : (ω ^ (-(k + 1) * m).val) • (X ^ m.val * Z) =
      (ω ^ (-k * m).val) • (Z * X ^ m.val) := by
    rw [ring_sylvester_pow_right h_braid m.val, smul_smul,
      ← pow_zmod_add ω hω (-(k + 1) * m) m, show -(k + 1) * m + m = -k * m by ring]
  exact h_inv.symm

lemma clockMatrix_pow_eq (d : ℕ) [NeZero d] {R : Type*} [CommRing R] (ω : R) (k : ℕ) :
    SylvesterWeylBraid.clockMatrix d ω ^ k =
      Matrix.of (fun i j : ZMod d => if i = j then (ω ^ i.val) ^ k else 0) := by
  induction k with
  | zero =>
      ext i j
      simp [Matrix.one_apply]
  | succ k ih =>
      rw [pow_succ, ih]
      ext i j
      rw [Matrix.mul_apply, Finset.sum_eq_single j]
      · simp only [Matrix.of_apply, SylvesterWeylBraid.clockMatrix, ite_true]
        split_ifs with h
        · subst h; rw [pow_succ]
        · rw [zero_mul]
      · intro r _ hr
        simp only [Matrix.of_apply, SylvesterWeylBraid.clockMatrix, hr, ite_false, mul_zero]
      · intro hj
        exact False.elim (hj (Finset.mem_univ j))

theorem clockMatrix_pow_d (d : ℕ) [NeZero d] {R : Type*} [CommRing R]
    {ω : R} (hω : ω ^ d = 1) :
    SylvesterWeylBraid.clockMatrix d ω ^ d = 1 := by
  rw [clockMatrix_pow_eq]
  ext i j
  simp only [Matrix.of_apply, Matrix.one_apply]
  split_ifs with h
  · rw [← pow_mul, mul_comm i.val d, pow_mul, hω, one_pow]
  · rfl

lemma shiftMatrix_pow_eq (d : ℕ) [NeZero d] {R : Type*} [CommRing R] (k : ℕ) :
    SylvesterWeylBraid.shiftMatrix (R := R) d ^ k =
      Matrix.of (fun i j : ZMod d => if i = j + (k : ZMod d) then 1 else 0) := by
  induction k with
  | zero =>
      ext i j
      simp [Matrix.one_apply]
  | succ k ih =>
      rw [pow_succ, ih]
      ext i j
      rw [Matrix.mul_apply, Finset.sum_eq_single (j + 1)]
      · simp only [Matrix.of_apply, SylvesterWeylBraid.shiftMatrix, ite_true]
        have heq : (i = j + 1 + (k : ZMod d)) ↔ (i = j + ((k + 1 : ℕ) : ZMod d)) := by
          constructor <;> intro h <;> rw [h] <;> push_cast <;> ring
        simp only [heq]
        split_ifs <;> simp
      · intro r _ hr
        simp only [Matrix.of_apply, SylvesterWeylBraid.shiftMatrix]
        rw [ite_eq_right_iff.mpr (fun h => absurd h hr), mul_zero]
      · intro hj
        exact False.elim (hj (Finset.mem_univ (j + 1)))

theorem shiftMatrix_pow_d (d : ℕ) [NeZero d] {R : Type*} [CommRing R] :
    SylvesterWeylBraid.shiftMatrix (R := R) d ^ d = 1 := by
  rw [shiftMatrix_pow_eq]
  ext i j
  simp only [Matrix.of_apply, Matrix.one_apply, ZMod.natCast_self, add_zero]

/-- Bridge to `SylvesterIwasawaKAN.IsSylvesterPair` via `SylvesterWeylBraid.sylvester_weyl_braid_relation`. -/
theorem sylvester_clock_shift_isSylvesterPair (d : ℕ) [NeZero d] {R : Type*} [CommRing R]
    {ω : R} (hω : ω ^ d = 1) :
    IsSylvesterPair ω (SylvesterWeylBraid.shiftMatrix (R := R) d)
      (SylvesterWeylBraid.clockMatrix d ω) :=
  SylvesterWeylBraid.sylvester_weyl_braid_relation d ω hω

/-- Concrete instantiation of `sylvester_shift_conjugates_peirce` on `clockMatrix` and `shiftMatrix`:
`clockMatrix` shifts the Peirce projectors of `shiftMatrix` by `-1`. -/
theorem clockMatrix_conjugates_shiftMatrix_peirce (d : ℕ) [NeZero d] {R : Type*}
    [CommRing R] [Invertible (d : R)] {ω : R} (hω : ω ^ d = 1) (k : ZMod d) :
    SylvesterWeylBraid.clockMatrix d ω *
        cyclotomicPeirceProj d ω (SylvesterWeylBraid.shiftMatrix (R := R) d) k =
      cyclotomicPeirceProj d ω (SylvesterWeylBraid.shiftMatrix (R := R) d) (k - 1) *
        SylvesterWeylBraid.clockMatrix d ω :=
  sylvester_shift_conjugates_peirce hω (sylvester_clock_shift_isSylvesterPair d hω) k

/-- Concrete instantiation on `shiftMatrix` and `clockMatrix`:
`shiftMatrix` shifts the Peirce projectors of `clockMatrix` by `+1`. -/
theorem shiftMatrix_conjugates_clockMatrix_peirce (d : ℕ) [NeZero d] {R : Type*}
    [CommRing R] [Invertible (d : R)] {ω : R} (hω : ω ^ d = 1) (k : ZMod d) :
    SylvesterWeylBraid.shiftMatrix (R := R) d *
        cyclotomicPeirceProj d ω (SylvesterWeylBraid.clockMatrix d ω) k =
      cyclotomicPeirceProj d ω (SylvesterWeylBraid.clockMatrix d ω) (k + 1) *
        SylvesterWeylBraid.shiftMatrix (R := R) d :=
  sylvester_dual_conjugates_peirce hω (sylvester_clock_shift_isSylvesterPair d hω) k

/-- Non-commutativity witness for `d = 3` Sylvester clock and shift matrices over `ℂ`. -/
theorem sylvester3_clock_shift_noncomm :
    let ω : ℂ := ⟨-1 / 2, Real.sqrt 3 / 2⟩
    SylvesterWeylBraid.clockMatrix 3 ω * SylvesterWeylBraid.shiftMatrix (R := ℂ) 3 ≠
      SylvesterWeylBraid.shiftMatrix (R := ℂ) 3 * SylvesterWeylBraid.clockMatrix 3 ω := by
  intro ω h
  have h10 := congrArg (fun M : Matrix (ZMod 3) (ZMod 3) ℂ => M 1 0) h
  simp only [Matrix.mul_apply, SylvesterWeylBraid.clockMatrix, SylvesterWeylBraid.shiftMatrix,
    Matrix.of_apply] at h10
  rw [Finset.sum_eq_single (1 : ZMod 3), Finset.sum_eq_single (0 : ZMod 3)] at h10
  · have h10' : ω = 1 := by
      simpa [ZMod.val_one] using h10
    have him := congrArg Complex.im h10'
    norm_num [ω] at him
  · intro k _ hk
    have h0k : ¬((1 : ZMod 3) = k + 1) := by
      intro heq
      apply hk
      have heq' := congrArg (fun z : ZMod 3 => z - 1) heq
      simpa using heq'.symm
    simp [h0k]
  · intro hmem; exact False.elim (hmem (Finset.mem_univ 0))
  · intro k _ hk
    simp [hk.symm]
  · intro hmem; exact False.elim (hmem (Finset.mem_univ 1))

end SylvesterConjugation

section ToeplitzCuntzBoundary

/-- Isometric family `{S_i}_{i < d}` without Cuntz completeness (`∑ S_i S_i* = 1`).
Distinguished from `InfoGeometry.NCG.CuntzSystem` by the boundary defect projection `1 - ∑ S_i S_i*`. -/
structure ToeplitzCuntzIsometricFamily (d : ℕ) (A : Type*) [Ring A] [StarRing A] where
  S : Fin d → A
  isometry' :
    ∀ i j : Fin d, star (S i) * S j = if i = j then 1 else 0

namespace ToeplitzCuntzIsometricFamily

variable {d : ℕ} {A : Type*} [Ring A] [StarRing A] (T : ToeplitzCuntzIsometricFamily d A)

/-- Strict Toeplitz–Cuntz boundary defect `P_∂ = 1 - ∑_i S_i S_i*`. -/
def toeplitzCuntzDefect : A :=
  1 - ∑ i : Fin d, T.S i * star (T.S i)

theorem sum_range_proj_idempotent :
    (∑ i : Fin d, T.S i * star (T.S i)) * (∑ j : Fin d, T.S j * star (T.S j)) =
      ∑ i : Fin d, T.S i * star (T.S i) := by
  rw [Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.mul_sum]
  have hterm : ∀ j : Fin d,
      (T.S i * star (T.S i)) * (T.S j * star (T.S j)) =
        if i = j then T.S i * star (T.S i) else 0 := by
    intro j
    calc
      (T.S i * star (T.S i)) * (T.S j * star (T.S j))
        = T.S i * (star (T.S i) * T.S j) * star (T.S j) := by simp only [mul_assoc]
      _ = T.S i * (if i = j then (1 : A) else 0) * star (T.S j) := by rw [T.isometry' i j]
      _ = if i = j then T.S i * star (T.S i) else 0 := by
          split_ifs with h
          · subst h; rw [mul_one]
          · rw [mul_zero, zero_mul]
  simp_rw [hterm]
  simp

/-- The boundary defect `1 - ∑ S_i S_i*` is an idempotent projection. -/
theorem toeplitzCuntzDefect_idempotent :
    T.toeplitzCuntzDefect * T.toeplitzCuntzDefect = T.toeplitzCuntzDefect := by
  dsimp [toeplitzCuntzDefect]
  rw [sub_mul, one_mul, mul_sub, mul_one, T.sum_range_proj_idempotent]
  abel

/-- The boundary defect annihilates the range of every generating isometry `S_j`. -/
theorem toeplitzCuntzDefect_annihilates_range (j : Fin d) :
    T.toeplitzCuntzDefect * T.S j = 0 ∧ star (T.S j) * T.toeplitzCuntzDefect = 0 := by
  dsimp [toeplitzCuntzDefect]
  constructor
  · rw [sub_mul, one_mul, Finset.sum_mul]
    have hsum : (∑ i : Fin d, (T.S i * star (T.S i)) * T.S j) = T.S j := by
      have hterm : ∀ i : Fin d, (T.S i * star (T.S i)) * T.S j = if i = j then T.S j else 0 := by
        intro i
        rw [mul_assoc, T.isometry' i j]
        split_ifs with h
        · subst h; rw [mul_one]
        · rw [mul_zero]
      simp_rw [hterm]
      simp
    rw [hsum, sub_self]
  · rw [mul_sub, mul_one, Finset.mul_sum]
    have hsum : (∑ i : Fin d, star (T.S j) * (T.S i * star (T.S i))) = star (T.S j) := by
      have hterm : ∀ i : Fin d,
          star (T.S j) * (T.S i * star (T.S i)) = if j = i then star (T.S j) else 0 := by
        intro i
        rw [← mul_assoc, T.isometry' j i]
        split_ifs with h
        · subst h; rw [one_mul]
        · rw [zero_mul]
      simp_rw [hterm]
      simp
    rw [hsum, sub_self]

/-- Lift a defect-free Toeplitz–Cuntz family to a complete `InfoGeometry.NCG.CuntzSystem`. -/
def toCuntzSystem (h : T.toeplitzCuntzDefect = 0) :
    InfoGeometry.NCG.CuntzSystem (Fin d) A where
  S := T.S
  isometry' := T.isometry'
  completeness' := by
    dsimp [toeplitzCuntzDefect] at h
    exact (sub_eq_zero.mp h).symm

/-- Restrict any complete `CuntzSystem (Fin d) A` to a `ToeplitzCuntzIsometricFamily`. -/
def ofCuntzSystem (C : InfoGeometry.NCG.CuntzSystem (Fin d) A) :
    ToeplitzCuntzIsometricFamily d A where
  S := C.S
  isometry' := C.isometry'

/-- Exact equivalence: `toeplitzCuntzDefect = 0` iff the isometric family satisfies Cuntz completeness. -/
theorem toeplitzCuntzDefect_eq_zero_iff_cuntz :
    T.toeplitzCuntzDefect = 0 ↔ (∑ i : Fin d, T.S i * star (T.S i)) = 1 := by
  dsimp [toeplitzCuntzDefect]
  constructor
  · intro h
    exact (sub_eq_zero.mp h).symm
  · intro h
    rw [h, sub_self]

theorem ofCuntzSystem_defect_zero (C : InfoGeometry.NCG.CuntzSystem (Fin d) A) :
    (ofCuntzSystem C).toeplitzCuntzDefect = 0 := by
  rw [toeplitzCuntzDefect_eq_zero_iff_cuntz]
  exact C.completeness'

end ToeplitzCuntzIsometricFamily

private def swapMat2 : Matrix (Fin 2) (Fin 2) ℝ := !![0, 1; 1, 0]
private def projMat2 : Matrix (Fin 2) (Fin 2) ℝ := !![1, 0; 0, 0]

/-- Concrete inhabitant of `ToeplitzCuntzIsometricFamily 1 (Matrix (Fin 2) (Fin 2) ℝ)`. -/
def swapMat2Toeplitz : ToeplitzCuntzIsometricFamily 1 (Matrix (Fin 2) (Fin 2) ℝ) where
  S := fun _ => swapMat2
  isometry' := fun i j => by
    have hij : i = j := Subsingleton.elim i j
    subst hij
    simp only [↓reduceIte]
    ext r c
    fin_cases r <;> fin_cases c <;>
      simp [swapMat2, Matrix.star_apply, Matrix.mul_apply, Fin.sum_univ_two]

/-- Non-commutativity witness on `Matrix (Fin 2) (Fin 2) ℝ` pairing with `swapMat2Toeplitz`. -/
theorem swapMat2_noncomm_witness :
    swapMat2 * projMat2 ≠ projMat2 * swapMat2 := by
  intro h
  have h01 := congrFun (congrFun h 0) 1
  simp [swapMat2, projMat2, Matrix.mul_apply, Fin.sum_univ_two] at h01

/-- Separation between cyclotomic roots of identity (`U^d = 1`) and nilpotent roots of zero (`N^d = 0`). -/
theorem nilpotent_vs_cyclotomic_separation {d : ℕ} [NeZero d] {A : Type*} [Ring A] [Nontrivial A]
    (U N : A) (hU : U ^ d = 1) (hN : N ^ d = 0) :
    IsUnit U ∧ ¬IsUnit N ∧ U ≠ N := by
  have hUnitU : IsUnit U := by
    have hd : d = (d - 1) + 1 := (Nat.sub_add_cancel (Nat.pos_of_ne_zero (NeZero.ne d))).symm
    have hmul : U * U ^ (d - 1) = 1 := by
      rw [← pow_succ', ← hd, hU]
    have hmul' : U ^ (d - 1) * U = 1 := by
      rw [← pow_succ, ← hd, hU]
    exact ⟨⟨U, U ^ (d - 1), hmul, hmul'⟩, rfl⟩
  have hNotUnitN : ¬IsUnit N := by
    rintro ⟨u, rfl⟩
    have hu : ((u ^ d : Aˣ) : A) = 0 := by
      simpa [Units.val_pow_eq_pow_val] using hN
    exact Units.ne_zero (u ^ d) hu
  refine ⟨hUnitU, hNotUnitN, fun heq => hNotUnitN (heq ▸ hUnitU)⟩

/-- Primitive 3rd root of unity `ω₃ = -1/2 + (√3/2)i` in `ℂ`. -/
noncomputable def complexOmega3 : ℂ := ⟨-1 / 2, Real.sqrt 3 / 2⟩

theorem complexOmega3_isPrimitiveRoot : IsPrimitiveRoot complexOmega3 3 := by
  have hsq : complexOmega3 ^ 2 = ⟨-1 / 2, -(Real.sqrt 3 / 2)⟩ := by
    rw [sq]
    apply Complex.ext
    · simp only [complexOmega3, Complex.mul_re]
      nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]
    · simp only [complexOmega3, Complex.mul_im]
      ring
  have hcube : complexOmega3 ^ 3 = 1 := by
    rw [pow_succ, hsq]
    apply Complex.ext
    · simp only [complexOmega3, Complex.mul_re, Complex.one_re]
      nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]
    · simp only [complexOmega3, Complex.mul_im, Complex.one_im]
      ring
  refine IsPrimitiveRoot.mk_of_lt complexOmega3 (by norm_num) hcube (fun l hl0 hlt => ?_)
  interval_cases l
  · intro h1
    have hre := congrArg Complex.re h1
    norm_num [complexOmega3] at hre
  · intro h2
    have hre := congrArg Complex.re h2
    rw [hsq] at hre
    norm_num at hre

/-- `d = 3` specialization bridging `WittCyclotomicBridge.witt_cyclotomic3_cube` and
`GrassmannianBundleCyclotomicOrientability.cyclotomic3Op` into the general cyclotomic Peirce spectral decomposition. -/
theorem wittCyclotomic3_specializes_general (n : ℕ) :
    let U : Matrix (InfoGeometry.Quantum.NeutralKreinMajoranaFrame.Carrier n)
        (InfoGeometry.Quantum.NeutralKreinMajoranaFrame.Carrier n) ℂ :=
      Complex.ofRealHom.mapMatrix (cyclotomic3Op (wittAnnihilator n) (wittCreator n))
    letI : Invertible (3 : ℂ) := invertibleOfNonzero (by norm_num)
    U ^ 3 = 1 ∧
      (∑ k : ZMod 3, cyclotomicPeirceProj 3 complexOmega3 U k = 1) ∧
      (∑ k : ZMod 3, (complexOmega3 ^ k.val) • cyclotomicPeirceProj 3 complexOmega3 U k = U) := by
  intro U
  let : Invertible (3 : ℂ) := invertibleOfNonzero (by norm_num)
  have hU3 : U ^ 3 = 1 := by
    dsimp [U]
    rw [← map_pow (Complex.ofRealHom.mapMatrix), witt_cyclotomic3_cube n,
      map_one (Complex.ofRealHom.mapMatrix)]
  refine ⟨hU3, cyclotomicPeirceProj_sum_one complexOmega3_isPrimitiveRoot U,
    spectral_decomp_of_root_of_unity complexOmega3_isPrimitiveRoot hU3⟩

end ToeplitzCuntzBoundary

end InfoGeometry.Quantum.CyclotomicCuntzPeirceSylvesterBridge
