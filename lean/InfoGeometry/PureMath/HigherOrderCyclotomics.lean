/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import Mathlib.Algebra.Algebra.Basic
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Group.Idempotent
import Mathlib.Algebra.Polynomial.Basic
import Mathlib.Algebra.Polynomial.Degree.Lemmas
import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Algebra.Ring.Invertible
import Mathlib.Data.Nat.Prime.Nth
import Mathlib.Data.Nat.Totient
import Mathlib.Data.ZMod.Basic
import Mathlib.Data.ZMod.Units
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.NumberTheory.NumberField.Cyclotomic.Galois
import Mathlib.RingTheory.Polynomial.Cyclotomic.Basic
import Mathlib.RingTheory.Polynomial.Cyclotomic.Roots
import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NoncommRing
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

set_option autoImplicit false

noncomputable section

namespace InfoGeometry.PureMath.HigherOrderCyclotomics

section NPotentAndDiscreteFourierProjectors

def IsDrazinInverse {A : Type*} [Monoid A] (x d : A) (k : ℕ) : Prop :=
  x * d = d * x ∧ d * x * d = d ∧ x ^ (k + 1) * d = x ^ k

/-- General $n$-potent Peirce split (`x^n = x`, `n ≥ 2`).
    Note: using `d := x ^ (2 * n - 3)` handles ALL `n ≥ 2` uniformly (giving `d = x` for
    idempotents `n = 2`, where `x^0 = 1` would fail `d * x * d = d` when `x ≠ 1`, and
    `d = x ^ (n - 2)` for all `n ≥ 3`). -/
theorem nPotent_peirce_split {A : Type*} [Ring A] {n : ℕ} (hn : 2 ≤ n)
    {x : A} (hx : x ^ n = x) :
    let Pcore := x ^ (n - 1)
    let Pzero := 1 - x ^ (n - 1)
    IsIdempotentElem Pcore ∧ IsIdempotentElem Pzero ∧
      Pcore * Pzero = 0 ∧ Pzero * Pcore = 0 ∧
      Pcore + Pzero = 1 ∧
      x * Pcore = x ∧ x * Pzero = 0 ∧
      IsDrazinInverse x (x ^ (2 * n - 3)) 1 := by
  intro Pcore Pzero
  have hn1 : n - 1 + 1 = n := Nat.sub_add_cancel (le_trans (by decide : 1 ≤ 2) hn)
  have hxP : x * Pcore = x := by
    dsimp [Pcore]
    rw [← pow_succ', hn1, hx]
  have hpow : ∀ m : ℕ, x ^ (m + 1) * x ^ (n - 1) = x ^ (m + 1) := by
    intro m
    induction m with
    | zero => simpa using hxP
    | succ m ih => rw [pow_succ', mul_assoc, ih]
  have hPidem : IsIdempotentElem Pcore := by
    change x ^ (n - 1) * x ^ (n - 1) = x ^ (n - 1)
    have hsub : (n - 1 - 1) + 1 = n - 1 := Nat.sub_add_cancel (by omega)
    simpa only [hsub] using hpow (n - 1 - 1)
  have hZidem : IsIdempotentElem Pzero := hPidem.one_sub
  have hortho1 : Pcore * Pzero = 0 := by rw [mul_sub, mul_one, hPidem.eq, sub_self]
  have hortho2 : Pzero * Pcore = 0 := by rw [sub_mul, one_mul, hPidem.eq, sub_self]
  have hsum : Pcore + Pzero = 1 := add_sub_cancel _ _
  have hxZ : x * Pzero = 0 := by rw [mul_sub, mul_one, hxP, sub_self]
  have hpow_ge : ∀ k : ℕ, 1 ≤ k → x ^ k * x ^ (n - 1) = x ^ k := by
    intro k hk
    have hsub : (k - 1) + 1 = k := Nat.sub_add_cancel hk
    simpa only [hsub] using hpow (k - 1)
  have hD : IsDrazinInverse x (x ^ (2 * n - 3)) 1 := by
    refine ⟨?_, ?_, ?_⟩
    · rw [← pow_succ' x, pow_succ]
    · calc x ^ (2 * n - 3) * x * x ^ (2 * n - 3)
          = x ^ (2 * n - 3 + 1 + (2 * n - 3)) := by rw [← pow_succ, ← pow_add]
        _ = x ^ (2 * n - 3 + (n - 1) + (n - 1)) := by
              congr 1; omega
        _ = x ^ (2 * n - 3) * x ^ (n - 1) * x ^ (n - 1) := by
              rw [pow_add, pow_add]
        _ = x ^ (2 * n - 3) := by
              rw [hpow_ge (2 * n - 3) (by omega), hpow_ge (2 * n - 3) (by omega)]
    · calc x ^ (1 + 1) * x ^ (2 * n - 3)
          = x ^ (1 + 1 + (2 * n - 3)) := by rw [← pow_add]
        _ = x ^ (n + (n - 1)) := by congr 1; omega
        _ = x ^ n * x ^ (n - 1) := by rw [pow_add]
        _ = x * x ^ (n - 1) := by rw [hx]
        _ = x ^ 1 := by rw [hxP, pow_one]
  exact ⟨hPidem, hZidem, hortho1, hortho2, hsum, hxP, hxZ, hD⟩

theorem sixPotent_fiveCore_sector {A : Type*} [Ring A] {x : A} (hx : x ^ 6 = x) :
    let Pcore := x ^ 5
    (x * Pcore) ^ 5 = Pcore ∧ x ^ 5 * Pcore = Pcore := by
  intro Pcore
  have h := nPotent_peirce_split (by omega : 2 ≤ 6) hx
  exact ⟨by rw [h.2.2.2.2.2.1], h.1.eq⟩

def dftProj {R A : Type*} [CommRing R] {n : ℕ} [Invertible (n : R)] [Ring A] [Algebra R A]
    (ζ : R) (u : A) (k : Fin n) : A :=
  (⅟(n : R)) • ∑ j : Fin n, (ζ ^ ((n - (k : ℕ)) * (j : ℕ))) • (u ^ (j : ℕ))

private theorem zeta_geom_sum_eq_zero {R : Type*} [CommRing R] [IsDomain R]
    {ζ : R} {n : ℕ} (hζ : IsPrimitiveRoot ζ n) {m : ℕ} (hm0 : 0 < m) (hmn : m < n) :
    ∑ j : Fin n, (ζ ^ m) ^ (j : ℕ) = 0 := by
  have hne : ζ ^ m - 1 ≠ 0 := sub_ne_zero.mpr (hζ.pow_ne_one_of_pos_of_lt hm0.ne' hmn)
  have hmul : (ζ ^ m - 1) * ∑ j : Fin n, (ζ ^ m) ^ (j : ℕ) = 0 := by
    have hteles : (ζ ^ m - 1) * ∑ j : Fin n, (ζ ^ m) ^ (j : ℕ) =
        ∑ j : Fin n, ((ζ ^ m) ^ ((j : ℕ) + 1) - (ζ ^ m) ^ (j : ℕ)) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [sub_mul, one_mul, pow_succ']
    rw [hteles, Fin.sum_univ_eq_sum_range (fun j => (ζ ^ m) ^ (j + 1) - (ζ ^ m) ^ j) n,
      Finset.sum_range_sub (fun j => (ζ ^ m) ^ j) n, ← pow_mul, mul_comm m n, pow_mul,
      hζ.pow_eq_one, one_pow, pow_zero, sub_self]
  exact (mul_eq_zero.mp hmul).resolve_left hne

theorem dftProj_sum_one {R A : Type*} [CommRing R] [IsDomain R] {n : ℕ} [Invertible (n : R)]
    [Ring A] [Algebra R A] {ζ : R} (hn : 0 < n) (hζ : IsPrimitiveRoot ζ n) (u : A) :
    ∑ k : Fin n, dftProj ζ u k = 1 := by
  unfold dftProj
  rw [← Finset.smul_sum, Finset.sum_comm]
  have hzero : ∀ j : Fin n, j ≠ ⟨0, hn⟩ →
      ∑ k : Fin n, (ζ ^ ((n - (k : ℕ)) * (j : ℕ))) • u ^ (j : ℕ) = 0 := by
    intro j hj
    rw [← Finset.sum_smul]
    have hcoeff : ∑ k : Fin n, ζ ^ ((n - (k : ℕ)) * (j : ℕ)) = 0 := by
      let rev : Fin n ≃ Fin n :=
        { toFun := fun k => ⟨n - 1 - (k : ℕ), by omega⟩
          invFun := fun k => ⟨n - 1 - (k : ℕ), by omega⟩
          left_inv := fun k => Fin.ext (by dsimp only; have := k.isLt; omega)
          right_inv := fun k => Fin.ext (by dsimp only; have := k.isLt; omega) }
      have hj_pos : 0 < (j : ℕ) := Nat.pos_of_ne_zero fun h => hj (Fin.ext h)
      have hsum_j : ∑ r : Fin n, (ζ ^ (j : ℕ)) ^ (r : ℕ) = 0 :=
        zeta_geom_sum_eq_zero hζ hj_pos j.isLt
      have hterm : ∀ k : Fin n, ζ ^ ((n - (k : ℕ)) * (j : ℕ)) =
          (ζ ^ (j : ℕ)) ^ ((rev k : ℕ) + 1) := by
        intro k
        have hk : (rev k : ℕ) + 1 = n - (k : ℕ) := by dsimp [rev]; omega
        rw [hk, mul_comm, pow_mul]
      simp_rw [hterm]
      rw [Fintype.sum_equiv rev _ (fun r => (ζ ^ (j : ℕ)) ^ ((r : ℕ) + 1)) (fun _ => rfl)]
      simp_rw [pow_succ', ← Finset.mul_sum]
      rw [hsum_j, mul_zero]
    rw [hcoeff, zero_smul]
  rw [Finset.sum_eq_single ⟨0, hn⟩]
  · simp only [mul_zero, pow_zero, one_smul, Finset.sum_const, Finset.card_univ, Fintype.card_fin]
    rw [show (n • (1 : A)) = (n : R) • (1 : A) by rw [nsmul_eq_mul, mul_one,
      Algebra.smul_def, map_natCast, mul_one], smul_smul, invOf_mul_self, one_smul]
  · intro j _ hj; exact hzero j hj
  · intro h; exact absurd (Finset.mem_univ _) h

theorem dftProj_eigen {R A : Type*} [CommRing R] [IsDomain R] {n : ℕ} [Invertible (n : R)]
    [Ring A] [Algebra R A] {ζ : R} (hn : 0 < n) (hζ : IsPrimitiveRoot ζ n)
    {u : A} (hu : u ^ n = 1) (k : Fin n) :
    u * dftProj ζ u k = (ζ ^ (k : ℕ)) • dftProj ζ u k := by
  unfold dftProj
  rw [Algebra.mul_smul_comm, smul_smul, mul_comm (ζ ^ (k : ℕ)), ← smul_smul]
  congr 1
  rw [Finset.mul_sum, Finset.smul_sum]
  let succFin : Fin n ≃ Fin n :=
    { toFun := fun j => ⟨((j : ℕ) + 1) % n, Nat.mod_lt _ hn⟩
      invFun := fun j => ⟨((j : ℕ) + (n - 1)) % n, Nat.mod_lt _ hn⟩
      left_inv := fun j => Fin.ext (by
        dsimp only
        have hj := j.isLt
        by_cases h : (j : ℕ) + 1 < n
        · rw [Nat.mod_eq_of_lt h, show (j : ℕ) + 1 + (n - 1) = (j : ℕ) + n by omega,
            Nat.add_mod_right, Nat.mod_eq_of_lt hj]
        · have hj1 : (j : ℕ) + 1 = n := by omega
          rw [hj1, Nat.mod_self, zero_add, Nat.mod_eq_of_lt (by omega : n - 1 < n)]; omega)
      right_inv := fun j => Fin.ext (by
        dsimp only
        have hj := j.isLt
        by_cases hj0 : (j : ℕ) = 0
        · rw [hj0, zero_add, Nat.mod_eq_of_lt (by omega : n - 1 < n),
            show n - 1 + 1 = n by omega, Nat.mod_self]
        · have hlt : (j : ℕ) + (n - 1) = ((j : ℕ) - 1) + n := by omega
          rw [hlt, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega : (j : ℕ) - 1 < n),
            Nat.sub_add_cancel (Nat.pos_of_ne_zero hj0), Nat.mod_eq_of_lt hj]) }
  rw [← Fintype.sum_equiv succFin
    (fun j => u * ((ζ ^ ((n - (k : ℕ)) * (j : ℕ))) • u ^ (j : ℕ)))
    (fun j => (ζ ^ (k : ℕ)) • ((ζ ^ ((n - (k : ℕ)) * (j : ℕ))) • u ^ (j : ℕ))) ?_]
  intro j
  rw [Algebra.mul_smul_comm, ← pow_succ', smul_smul]
  have hu_pow : u ^ ((j : ℕ) + 1) = u ^ (succFin j : ℕ) := by
    dsimp [succFin]
    by_cases h : (j : ℕ) + 1 < n
    · rw [Nat.mod_eq_of_lt h]
    · have hj1 : (j : ℕ) + 1 = n := by have := j.isLt; omega
      rw [hj1, Nat.mod_self, pow_zero, hu]
  have hk_add : ζ ^ (k : ℕ) * ζ ^ (n - (k : ℕ)) = 1 := by
    rw [← pow_add, Nat.add_sub_cancel' (le_of_lt k.isLt), hζ.pow_eq_one]
  have hζ_pow : ζ ^ ((n - (k : ℕ)) * (j : ℕ)) =
      ζ ^ (k : ℕ) * ζ ^ ((n - (k : ℕ)) * (succFin j : ℕ)) := by
    dsimp [succFin]
    by_cases h : (j : ℕ) + 1 < n
    · rw [Nat.mod_eq_of_lt h]
      calc ζ ^ ((n - (k : ℕ)) * (j : ℕ))
          = ζ ^ ((n - (k : ℕ)) * (j : ℕ)) * (ζ ^ (k : ℕ) * ζ ^ (n - (k : ℕ))) := by
              rw [hk_add, mul_one]
        _ = ζ ^ (k : ℕ) * ζ ^ ((n - (k : ℕ)) * ((j : ℕ) + 1)) := by
              rw [← mul_assoc, mul_comm (ζ ^ _), mul_assoc, ← pow_add, mul_add, mul_one]
    · have hj1 : (j : ℕ) + 1 = n := by have := j.isLt; omega
      rw [hj1, Nat.mod_self, mul_zero, pow_zero, mul_one]
      calc ζ ^ ((n - (k : ℕ)) * (j : ℕ))
          = ζ ^ ((n - (k : ℕ)) * (j : ℕ)) * (ζ ^ (n - (k : ℕ)) * ζ ^ (k : ℕ)) := by
              rw [mul_comm (ζ ^ (n - (k : ℕ))), hk_add, mul_one]
        _ = ζ ^ ((n - (k : ℕ)) * ((j : ℕ) + 1)) * ζ ^ (k : ℕ) := by
              rw [← mul_assoc, ← pow_add, mul_add, mul_one]
        _ = ζ ^ (n * (n - (k : ℕ))) * ζ ^ (k : ℕ) := by rw [hj1, mul_comm (n - (k : ℕ)) n]
        _ = ζ ^ (k : ℕ) := by rw [pow_mul, hζ.pow_eq_one, one_pow, one_mul]
  rw [hu_pow, hζ_pow]

theorem dftProj_pow_eigen {R A : Type*} [CommRing R] [IsDomain R] {n : ℕ} [Invertible (n : R)]
    [Ring A] [Algebra R A] {ζ : R} (hn : 0 < n) (hζ : IsPrimitiveRoot ζ n)
    {u : A} (hu : u ^ n = 1) (k : Fin n) (m : ℕ) :
    u ^ m * dftProj ζ u k = (ζ ^ ((k : ℕ) * m)) • dftProj ζ u k := by
  induction m with
  | zero => simp
  | succ m ih =>
      rw [pow_succ', mul_assoc, ih, Algebra.mul_smul_comm, dftProj_eigen hn hζ hu k,
        smul_smul, ← pow_add, mul_add, mul_one, add_comm]

theorem dftProj_ortho_and_idem {R A : Type*} [CommRing R] [IsDomain R] {n : ℕ}
    [Invertible (n : R)] [Ring A] [Algebra R A] {ζ : R} (hn : 0 < n)
    (hζ : IsPrimitiveRoot ζ n) {u : A} (hu : u ^ n = 1) (l k : Fin n) :
    dftProj ζ u l * dftProj ζ u k = if l = k then dftProj ζ u k else 0 := by
  have hL : dftProj ζ u l * dftProj ζ u k =
      ((⅟(n : R)) * ∑ j : Fin n, ζ ^ ((n - (l : ℕ) + (k : ℕ)) * (j : ℕ))) • dftProj ζ u k := by
    nth_rw 1 [dftProj]
    rw [Algebra.smul_mul_assoc, Finset.sum_mul, mul_smul]
    congr 1
    rw [Finset.sum_smul]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Algebra.smul_mul_assoc, dftProj_pow_eigen hn hζ hu k (j : ℕ), smul_smul, ← pow_add,
      ← add_mul]
  rw [hL]
  by_cases hlk : l = k
  · subst hlk
    simp only [↓reduceIte]
    have hsum : (∑ j : Fin n, ζ ^ ((n - (l : ℕ) + (l : ℕ)) * (j : ℕ))) = (n : R) := by
      have hexp : ∀ j : Fin n, ζ ^ ((n - (l : ℕ) + (l : ℕ)) * (j : ℕ)) = 1 := fun j => by
        rw [Nat.sub_add_cancel (le_of_lt l.isLt), pow_mul, hζ.pow_eq_one, one_pow]
      simp only [hexp, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
    rw [hsum, invOf_mul_self, one_smul]
  · simp only [hlk, ↓reduceIte]
    let m : ℕ := (n - (l : ℕ) + (k : ℕ)) % n
    have hm_lt : m < n := Nat.mod_lt _ hn
    have hm_pos : 0 < m := by
      dsimp [m]
      refine Nat.pos_of_ne_zero fun hdvd => hlk (Fin.ext ?_)
      have h1 : n ∣ (n - (l : ℕ) + (k : ℕ)) := Nat.dvd_of_mod_eq_zero hdvd
      obtain ⟨q, hq⟩ := h1
      have hll : (l : ℕ) < n := l.isLt
      have hkk : (k : ℕ) < n := k.isLt
      have hlt : n - (l : ℕ) + (k : ℕ) < 2 * n := by omega
      have hpos : 0 < n - (l : ℕ) + (k : ℕ) := by omega
      have hq1 : q = 1 := by
        rcases q with _ | _ | q'
        · simp at hq; omega
        · rfl
        · have hle : 2 * n ≤ n * (q' + 2) := by nlinarith
          have hq' : n - (l : ℕ) + (k : ℕ) = n * (q' + 2) := hq
          omega
      rw [hq1, mul_one] at hq
      omega
    have hsum_m : (∑ j : Fin n, ζ ^ ((n - (l : ℕ) + (k : ℕ)) * (j : ℕ))) =
        ∑ j : Fin n, (ζ ^ m) ^ (j : ℕ) := by
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [← pow_mul]
      have hdiv := Nat.div_add_mod (n - (l : ℕ) + (k : ℕ)) n
      calc ζ ^ ((n - (l : ℕ) + (k : ℕ)) * (j : ℕ))
          = ζ ^ ((n * ((n - (l : ℕ) + (k : ℕ)) / n) + m) * (j : ℕ)) := by rw [hdiv]
        _ = (ζ ^ n) ^ (((n - (l : ℕ) + (k : ℕ)) / n) * (j : ℕ)) * ζ ^ (m * (j : ℕ)) := by
              rw [add_mul, pow_add, ← pow_mul]; ring_nf
        _ = ζ ^ (m * (j : ℕ)) := by rw [hζ.pow_eq_one, one_pow, one_mul]
    rw [hsum_m, zeta_geom_sum_eq_zero hζ hm_pos hm_lt, mul_zero, zero_smul]

end NPotentAndDiscreteFourierProjectors

section G2CyclotomicPoincareAndWeyl

open Polynomial

def g2PoincarePoly : Polynomial ℚ :=
  1 + 2 * X + 2 * X ^ 2 + 2 * X ^ 3 + 2 * X ^ 4 + 2 * X ^ 5 + X ^ 6

theorem cyclotomic_six_rat : cyclotomic 6 ℚ = X ^ 2 - X + 1 :=
  cyclotomic_six ℚ

theorem g2_poincare_cyclotomic_factorization :
    g2PoincarePoly = (cyclotomic 2 ℚ) ^ 2 * cyclotomic 3 ℚ * cyclotomic 6 ℚ := by
  rw [cyclotomic_two, cyclotomic_three, cyclotomic_six_rat]
  unfold g2PoincarePoly
  ring

theorem g2_weyl_order_12 :
    g2PoincarePoly.eval 1 = 12 := by
  unfold g2PoincarePoly
  simp
  norm_num

theorem g2_chevalley_order_q2 :
    (2 : ℚ) ^ 6 * g2PoincarePoly.eval 2 = 12096 := by
  unfold g2PoincarePoly
  simp
  norm_num

def g2WeylS1 : Matrix (Fin 2) (Fin 2) ℤ :=
  !![-1, 3; 0, 1]

def g2WeylS2 : Matrix (Fin 2) (Fin 2) ℤ :=
  !![1, 0; 1, -1]

theorem g2Weyl_noncomm_witness :
    g2WeylS1 * g2WeylS2 ≠ g2WeylS2 * g2WeylS1 := by
  intro h
  have h00 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℤ => M 0 0) h
  simp [g2WeylS1, g2WeylS2, Matrix.mul_apply, Fin.sum_univ_two] at h00

theorem g2Weyl_coxeter_relations :
    g2WeylS1 ^ 2 = 1 ∧ g2WeylS2 ^ 2 = 1 ∧
      (g2WeylS1 * g2WeylS2) ^ 6 = 1 ∧
      (g2WeylS1 * g2WeylS2) ^ 2 ≠ 1 ∧
      (g2WeylS1 * g2WeylS2) ^ 3 ≠ 1 := by
  have hs1 : g2WeylS1 ^ 2 = 1 := by
    rw [sq]; ext i j; fin_cases i <;> fin_cases j <;>
      simp [g2WeylS1, Matrix.mul_apply, Fin.sum_univ_two]
  have hs2 : g2WeylS2 ^ 2 = 1 := by
    rw [sq]; ext i j; fin_cases i <;> fin_cases j <;>
      simp [g2WeylS2, Matrix.mul_apply, Fin.sum_univ_two]
  have h12 : g2WeylS1 * g2WeylS2 = !![2, -3; 1, -1] := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [g2WeylS1, g2WeylS2, Matrix.mul_apply, Fin.sum_univ_two]
  have hsq : (g2WeylS1 * g2WeylS2) ^ 2 = !![1, -3; 1, -2] := by
    rw [h12, sq]; ext i j; fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_two]
  have hcube : (g2WeylS1 * g2WeylS2) ^ 3 = !![-1, 0; 0, -1] := by
    rw [pow_succ, hsq, h12]; ext i j; fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_two]
  have h6 : (g2WeylS1 * g2WeylS2) ^ 6 = 1 := by
    rw [show (6 : ℕ) = 3 * 2 by rfl, pow_mul, hcube, sq]
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_two]
  refine ⟨hs1, hs2, h6, ?_, ?_⟩
  · intro h
    have h00 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℤ => M 0 1) h
    rw [hsq] at h00
    simp at h00
  · intro h
    have h00 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℤ => M 0 0) h
    rw [hcube] at h00
    simp at h00

end G2CyclotomicPoincareAndWeyl

section FibonacciAnyonCyclotomic10

theorem phi10_implies_q5_neg_one {R : Type*} [CommRing R] {q : R}
    (hphi : q ^ 4 - q ^ 3 + q ^ 2 - q + 1 = 0) :
    q ^ 5 = -1 ∧ q ^ 10 = 1 := by
  have h5 : q ^ 5 + 1 = 0 := by
    calc q ^ 5 + 1 = (q + 1) * (q ^ 4 - q ^ 3 + q ^ 2 - q + 1) := by ring
      _ = 0 := by rw [hphi, mul_zero]
  have h5' : q ^ 5 = -1 := eq_neg_of_add_eq_zero_left h5
  refine ⟨h5', ?_⟩
  rw [show (10 : ℕ) = 5 * 2 by rfl, pow_mul, h5', neg_sq, one_pow]

theorem fibonacci_fusion_law {R : Type*} [CommRing R] {q s : R}
    (hphi : q ^ 4 - q ^ 3 + q ^ 2 - q + 1 = 0) (hs : s ^ 2 = q ^ 2 - q ^ 3) :
    s ^ 4 + s ^ 2 = 1 := by
  have h5 := (phi10_implies_q5_neg_one hphi).1
  have h6 : q ^ 6 = -q := by rw [pow_succ, h5, neg_one_mul]
  calc s ^ 4 + s ^ 2
      = (s ^ 2) ^ 2 + s ^ 2 := by ring
    _ = (q ^ 2 - q ^ 3) ^ 2 + (q ^ 2 - q ^ 3) := by rw [hs]
    _ = q ^ 4 - 2 * q ^ 5 + q ^ 6 + q ^ 2 - q ^ 3 := by ring
    _ = q ^ 4 - 2 * (-1) + (-q) + q ^ 2 - q ^ 3 := by rw [h5, h6]
    _ = (q ^ 4 - q ^ 3 + q ^ 2 - q + 1) + 1 := by ring
    _ = 1 := by rw [hphi, zero_add]

private theorem fib_hex_pos_00 {R : Type*} [CommRing R] {q s : R}
    (hphi : q ^ 4 - q ^ 3 + q ^ 2 - q + 1 = 0) (hs : s ^ 2 = q ^ 2 - q ^ 3) :
    s ^ 2 * -q * s ^ 2 + s * q ^ 3 * s = -(q ^ 2) * s ^ 2 * -(q ^ 2) := by
  have hs4 : s ^ 4 = 1 - s ^ 2 := eq_sub_of_add_eq (fibonacci_fusion_law hphi hs)
  calc s ^ 2 * -q * s ^ 2 + s * q ^ 3 * s
      = -q * s ^ 4 + q ^ 3 * s ^ 2 := by ring
    _ = -q * (1 - (q ^ 2 - q ^ 3)) + q ^ 3 * (q ^ 2 - q ^ 3) := by rw [hs4, hs]
    _ = q ^ 4 * (q ^ 2 - q ^ 3) := by linear_combination (q ^ 3 - q ^ 2 - q) * hphi
    _ = -(q ^ 2) * s ^ 2 * -(q ^ 2) := by rw [hs]; ring

private theorem fib_hex_pos_01 {R : Type*} [CommRing R] {q s : R}
    (hphi : q ^ 4 - q ^ 3 + q ^ 2 - q + 1 = 0) (hs : s ^ 2 = q ^ 2 - q ^ 3) :
    s ^ 2 * -q * s + s * q ^ 3 * -(s ^ 2) = -(q ^ 2) * s * 1 := by
  have hgoal : (q ^ 2 - q ^ 3) * (-q - q ^ 3) = -(q ^ 2) := by
    linear_combination q ^ 2 * hphi
  calc s ^ 2 * -q * s + s * q ^ 3 * -(s ^ 2)
      = s * (s ^ 2 * (-q - q ^ 3)) := by ring
    _ = s * ((q ^ 2 - q ^ 3) * (-q - q ^ 3)) := by rw [hs]
    _ = s * -(q ^ 2) := by rw [hgoal]
    _ = -(q ^ 2) * s * 1 := by ring

private theorem fib_hex_pos_11 {R : Type*} [CommRing R] {q s : R}
    (hphi : q ^ 4 - q ^ 3 + q ^ 2 - q + 1 = 0) (hs : s ^ 2 = q ^ 2 - q ^ 3) :
    s * -q * s + -(s ^ 2) * q ^ 3 * -(s ^ 2) = 1 * -(s ^ 2) * 1 := by
  have hs4 : s ^ 4 = 1 - s ^ 2 := eq_sub_of_add_eq (fibonacci_fusion_law hphi hs)
  calc s * -q * s + -(s ^ 2) * q ^ 3 * -(s ^ 2)
      = -q * s ^ 2 + q ^ 3 * s ^ 4 := by ring
    _ = -q * (q ^ 2 - q ^ 3) + q ^ 3 * (1 - (q ^ 2 - q ^ 3)) := by rw [hs4, hs]
    _ = -(q ^ 2 - q ^ 3) := by linear_combination q ^ 2 * hphi
    _ = 1 * -(s ^ 2) * 1 := by rw [hs]; ring

private theorem fib_hex_neg_00 {R : Type*} [CommRing R] {q s : R}
    (hphi : q ^ 4 - q ^ 3 + q ^ 2 - q + 1 = 0) (hs : s ^ 2 = q ^ 2 - q ^ 3) :
    s ^ 2 * q ^ 4 * s ^ 2 + s * -(q ^ 2) * s = q ^ 3 * s ^ 2 * q ^ 3 := by
  have hs4 : s ^ 4 = 1 - s ^ 2 := eq_sub_of_add_eq (fibonacci_fusion_law hphi hs)
  calc s ^ 2 * q ^ 4 * s ^ 2 + s * -(q ^ 2) * s
      = q ^ 4 * s ^ 4 - q ^ 2 * s ^ 2 := by ring
    _ = q ^ 4 * (1 - (q ^ 2 - q ^ 3)) - q ^ 2 * (q ^ 2 - q ^ 3) := by rw [hs4, hs]
    _ = q ^ 6 * (q ^ 2 - q ^ 3) := by linear_combination q ^ 5 * hphi
    _ = q ^ 3 * s ^ 2 * q ^ 3 := by rw [hs]; ring

private theorem fib_hex_neg_01 {R : Type*} [CommRing R] {q s : R}
    (hphi : q ^ 4 - q ^ 3 + q ^ 2 - q + 1 = 0) (hs : s ^ 2 = q ^ 2 - q ^ 3) :
    s ^ 2 * q ^ 4 * s + s * -(q ^ 2) * -(s ^ 2) = q ^ 3 * s * 1 := by
  have hgoal : (q ^ 2 - q ^ 3) * (q ^ 4 + q ^ 2) = q ^ 3 := by
    linear_combination -(q ^ 3) * hphi
  calc s ^ 2 * q ^ 4 * s + s * -(q ^ 2) * -(s ^ 2)
      = s * (s ^ 2 * (q ^ 4 + q ^ 2)) := by ring
    _ = s * ((q ^ 2 - q ^ 3) * (q ^ 4 + q ^ 2)) := by rw [hs]
    _ = s * q ^ 3 := by rw [hgoal]
    _ = q ^ 3 * s * 1 := by ring

private theorem fib_hex_neg_11 {R : Type*} [CommRing R] {q s : R}
    (hphi : q ^ 4 - q ^ 3 + q ^ 2 - q + 1 = 0) (hs : s ^ 2 = q ^ 2 - q ^ 3) :
    s * q ^ 4 * s + -(s ^ 2) * -(q ^ 2) * -(s ^ 2) = 1 * -(s ^ 2) * 1 := by
  have hs4 : s ^ 4 = 1 - s ^ 2 := eq_sub_of_add_eq (fibonacci_fusion_law hphi hs)
  calc s * q ^ 4 * s + -(s ^ 2) * -(q ^ 2) * -(s ^ 2)
      = q ^ 4 * s ^ 2 - q ^ 2 * s ^ 4 := by ring
    _ = q ^ 4 * (q ^ 2 - q ^ 3) - q ^ 2 * (1 - (q ^ 2 - q ^ 3)) := by rw [hs4, hs]
    _ = -(q ^ 2 - q ^ 3) := by linear_combination -(q ^ 3) * hphi
    _ = 1 * -(s ^ 2) * 1 := by rw [hs]; ring

def fibF {R : Type*} [Ring R] (s : R) : Matrix (Fin 2) (Fin 2) R :=
  !![s ^ 2, s; s, -(s ^ 2)]

def fibR {R : Type*} [Ring R] (q : R) : Matrix (Fin 2) (Fin 2) R :=
  !![-q, 0; 0, q ^ 3]

def fibRinv {R : Type*} [Ring R] (q : R) : Matrix (Fin 2) (Fin 2) R :=
  !![q ^ 4, 0; 0, -(q ^ 2)]

def fibHexD {R : Type*} [Ring R] (q : R) : Matrix (Fin 2) (Fin 2) R :=
  !![-(q ^ 2), 0; 0, 1]

def fibHexDinv {R : Type*} [Ring R] (q : R) : Matrix (Fin 2) (Fin 2) R :=
  !![q ^ 3, 0; 0, 1]

theorem fibR_mul_inv {R : Type*} [CommRing R] {q : R}
    (hphi : q ^ 4 - q ^ 3 + q ^ 2 - q + 1 = 0) :
    fibR q * fibRinv q = 1 ∧ fibHexD q * fibHexDinv q = 1 := by
  have h5 := (phi10_implies_q5_neg_one hphi).1
  have hneg5 : -(q ^ 5) = 1 := by rw [h5, neg_neg]
  refine ⟨?_, ?_⟩
  · ext i j; fin_cases i <;> fin_cases j <;>
      simp [fibR, fibRinv, Matrix.mul_apply, Fin.sum_univ_two]
    · simpa [show q * q ^ 4 = q ^ 5 by ring] using hneg5
    · simpa [show q ^ 3 * q ^ 2 = q ^ 5 by ring] using hneg5
  · ext i j; fin_cases i <;> fin_cases j <;>
      simp [fibHexD, fibHexDinv, Matrix.mul_apply, Fin.sum_univ_two]
    · simpa [show q ^ 2 * q ^ 3 = q ^ 5 by ring] using hneg5

theorem fib_pentagon_F_sq {R : Type*} [CommRing R] {q s : R}
    (hphi : q ^ 4 - q ^ 3 + q ^ 2 - q + 1 = 0) (hs : s ^ 2 = q ^ 2 - q ^ 3) :
    fibF s * fibF s = 1 := by
  have hfus := fibonacci_fusion_law hphi hs
  have h00 : s ^ 2 * s ^ 2 + s * s = 1 := by linear_combination hfus
  have h01 : s ^ 2 * s + -(s * s ^ 2) = 0 := by ring
  have h10 : s * s ^ 2 + -(s ^ 2 * s) = 0 := by ring
  have h11 : s * s + s ^ 2 * s ^ 2 = 1 := by linear_combination hfus
  ext i j
  fin_cases i <;> fin_cases j
  · simpa [fibF, Matrix.mul_apply, Fin.sum_univ_two] using h00
  · simpa [fibF, Matrix.mul_apply, Fin.sum_univ_two] using h01
  · simpa [fibF, Matrix.mul_apply, Fin.sum_univ_two] using h10
  · simpa [fibF, Matrix.mul_apply, Fin.sum_univ_two] using h11

theorem fib_hexagon_positive {R : Type*} [CommRing R] {q s : R}
    (hphi : q ^ 4 - q ^ 3 + q ^ 2 - q + 1 = 0) (hs : s ^ 2 = q ^ 2 - q ^ 3) :
    fibF s * fibR q * fibF s = fibHexD q * fibF s * fibHexD q := by
  ext i j
  fin_cases i <;> fin_cases j
  · simpa [fibF, fibR, fibHexD, Matrix.mul_apply, Fin.sum_univ_two] using
      fib_hex_pos_00 hphi hs
  · simpa [fibF, fibR, fibHexD, Matrix.mul_apply, Fin.sum_univ_two] using
      fib_hex_pos_01 hphi hs
  · simpa [fibF, fibR, fibHexD, Matrix.mul_apply, Fin.sum_univ_two,
      mul_comm, mul_left_comm, mul_assoc] using fib_hex_pos_01 hphi hs
  · simpa [fibF, fibR, fibHexD, Matrix.mul_apply, Fin.sum_univ_two] using
      fib_hex_pos_11 hphi hs

theorem fib_hexagon_negative {R : Type*} [CommRing R] {q s : R}
    (hphi : q ^ 4 - q ^ 3 + q ^ 2 - q + 1 = 0) (hs : s ^ 2 = q ^ 2 - q ^ 3) :
    fibF s * fibRinv q * fibF s = fibHexDinv q * fibF s * fibHexDinv q := by
  ext i j
  fin_cases i <;> fin_cases j
  · simpa [fibF, fibRinv, fibHexDinv, Matrix.mul_apply, Fin.sum_univ_two] using
      fib_hex_neg_00 hphi hs
  · simpa [fibF, fibRinv, fibHexDinv, Matrix.mul_apply, Fin.sum_univ_two] using
      fib_hex_neg_01 hphi hs
  · simpa [fibF, fibRinv, fibHexDinv, Matrix.mul_apply, Fin.sum_univ_two,
      mul_comm, mul_left_comm, mul_assoc] using fib_hex_neg_01 hphi hs
  · simpa [fibF, fibRinv, fibHexDinv, Matrix.mul_apply, Fin.sum_univ_two] using
      fib_hex_neg_11 hphi hs

theorem fib_matrix_noncomm_witness {R : Type*} [CommRing R] [Nontrivial R] :
    ∃ A B : Matrix (Fin 2) (Fin 2) R, A * B ≠ B * A := by
  refine ⟨!![0, 1; 0, 0], !![0, 0; 1, 0], fun h => ?_⟩
  have h00 := congrArg (fun M : Matrix (Fin 2) (Fin 2) R => M 0 0) h
  simp [Matrix.mul_apply, Fin.sum_univ_two] at h00

end FibonacciAnyonCyclotomic10

section ProfiniteBostConnesAndPrimorialTower

def cyclotomicUnitProj {m n : ℕ} (h : m ∣ n) : (ZMod n)ˣ →* (ZMod m)ˣ :=
  Units.map (ZMod.castHom h (ZMod m)).toMonoidHom

def ZHatUnits : Subgroup (∀ n : ℕ+, (ZMod n)ˣ) where
  carrier := {u | ∀ (m n : ℕ+) (h : (m : ℕ) ∣ (n : ℕ)), cyclotomicUnitProj h (u n) = u m}
  one_mem' _ _ _ := map_one _
  mul_mem' hu hv m n h := by rw [Pi.mul_apply, Pi.mul_apply, map_mul, hu m n h, hv m n h]
  inv_mem' hu m n h := by rw [Pi.inv_apply, Pi.inv_apply, map_inv, hu m n h]

theorem zHatUnits_comm (u v : ZHatUnits) : u * v = v * u := by
  apply Subtype.ext
  funext n
  exact mul_comm (u.1 n) (v.1 n)

def primorial : ℕ → ℕ
  | 0 => 1
  | k + 1 => primorial k * Nat.nth Nat.Prime k

theorem primorial_pos (k : ℕ) : 0 < primorial k := by
  induction k with
  | zero => simp [primorial]
  | succ k ih =>
      rw [primorial]
      exact mul_pos ih (Nat.nth_mem_of_infinite Nat.infinite_setOfPred_prime k).pos

theorem primorial_values :
    primorial 0 = 1 ∧ primorial 1 = 2 ∧ primorial 2 = 6 ∧ primorial 3 = 30 := by
  simp [primorial, Nat.nth_prime_zero_eq_two, Nat.nth_prime_one_eq_three,
    Nat.nth_prime_two_eq_five]

theorem primorial_eq_prod (k : ℕ) :
    primorial k = ∏ j ∈ Finset.range k, Nat.nth Nat.Prime j := by
  induction k with
  | zero => simp [primorial]
  | succ k ih => rw [primorial, ih, Finset.prod_range_succ]

theorem primorial_step_coprime (k : ℕ) :
    Nat.Coprime (primorial k) (Nat.nth Nat.Prime k) := by
  rw [primorial_eq_prod]
  refine Nat.Coprime.prod_left fun j hj => ?_
  have hlt : j < k := Finset.mem_range.mp hj
  have hpj : Nat.Prime (Nat.nth Nat.Prime j) :=
    Nat.nth_mem_of_infinite Nat.infinite_setOfPred_prime j
  have hpk : Nat.Prime (Nat.nth Nat.Prime k) :=
    Nat.nth_mem_of_infinite Nat.infinite_setOfPred_prime k
  have hlt_p : Nat.nth Nat.Prime j < Nat.nth Nat.Prime k :=
    Nat.nth_strictMono Nat.infinite_setOfPred_prime hlt
  exact hpk.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt hpj.pos hlt_p) |>.symm

def primorialUnitsCRTEquiv (k : ℕ) :
    (ZMod (primorial (k + 1)))ˣ ≃*
      (ZMod (primorial k))ˣ × (ZMod (Nat.nth Nat.Prime k))ˣ :=
  (Units.mapEquiv (ZMod.chineseRemainder (primorial_step_coprime k)).toMulEquiv).trans
    MulEquiv.prodUnits

noncomputable def ratPrimorialGalEquiv (k : ℕ) (K : Type*) [Field K] [NumberField K]
    [IsCyclotomicExtension {primorial k} ℚ K] :
    (K ≃ₐ[ℚ] K) ≃* (ZMod (primorial k))ˣ :=
  haveI : NeZero (primorial k) := ⟨(primorial_pos k).ne'⟩
  IsCyclotomicExtension.Rat.galEquivZMod (primorial k) K

end ProfiniteBostConnesAndPrimorialTower

section CyclotomicTangencyObstruction

open Polynomial

def polyDeriv (g P : Polynomial ℚ) : Polynomial ℚ :=
  g * P.derivative

theorem polyDeriv_leibniz (g P Q : Polynomial ℚ) :
    polyDeriv g (P * Q) = P * polyDeriv g Q + polyDeriv g P * Q := by
  unfold polyDeriv
  rw [derivative_mul]
  ring

def IsTangentToCyclotomicSq (g : Polynomial ℚ) (p : ℕ) : Prop :=
  ∀ P : Polynomial ℚ, cyclotomic (p ^ 2) ℚ ∣ P → cyclotomic (p ^ 2) ℚ ∣ polyDeriv g P

private theorem prime_mul_pred_ge_two {p : ℕ} (hp : Nat.Prime p) :
    2 ≤ p * (p - 1) := by
  have hp2 : 2 ≤ p := hp.two_le
  have hp1 : 1 ≤ p - 1 := by omega
  calc 2 = 2 * 1 := by norm_num
    _ ≤ p * (p - 1) := Nat.mul_le_mul hp2 hp1

theorem isTangentToCyclotomicSq_iff_dvd (g : Polynomial ℚ) {p : ℕ} (hp : Nat.Prime p) :
    IsTangentToCyclotomicSq g p ↔ cyclotomic (p ^ 2) ℚ ∣ g := by
  constructor
  · intro htan
    have hdvd : cyclotomic (p ^ 2) ℚ ∣ g * (cyclotomic (p ^ 2) ℚ).derivative :=
      htan (cyclotomic (p ^ 2) ℚ) dvd_rfl
    have hp2_pos : 0 < p ^ 2 := pow_pos hp.pos 2
    have hirr : Irreducible (cyclotomic (p ^ 2) ℚ) := cyclotomic.irreducible_rat hp2_pos
    have hdeg : (cyclotomic (p ^ 2) ℚ).natDegree = p * (p - 1) := by
      rw [natDegree_cyclotomic, Nat.totient_prime_pow hp (by norm_num : 0 < 2)]
      simp
    have hdeg_ge : 2 ≤ (cyclotomic (p ^ 2) ℚ).natDegree := by
      rw [hdeg]
      exact prime_mul_pred_ge_two hp
    have hderiv_ne : (cyclotomic (p ^ 2) ℚ).derivative ≠ 0 := by
      have hlc : (cyclotomic (p ^ 2) ℚ).Monic := cyclotomic.monic (p ^ 2) ℚ
      intro h0
      have hcoeff := congrArg (fun f : Polynomial ℚ =>
        f.coeff ((cyclotomic (p ^ 2) ℚ).natDegree - 1)) h0
      rw [coeff_derivative, coeff_zero] at hcoeff
      have hsub : (cyclotomic (p ^ 2) ℚ).natDegree - 1 + 1 =
          (cyclotomic (p ^ 2) ℚ).natDegree := Nat.sub_add_cancel (by omega)
      rw [hsub, ← Polynomial.leadingCoeff, hlc.leadingCoeff] at hcoeff
      have hnat : ((cyclotomic (p ^ 2) ℚ).natDegree : ℚ) ≠ 0 :=
        Nat.cast_ne_zero.mpr (by omega)
      have hcast : ((cyclotomic (p ^ 2) ℚ).natDegree - 1 : ℕ) + (1 : ℚ) =
          ((cyclotomic (p ^ 2) ℚ).natDegree : ℚ) := by
        exact_mod_cast hsub
      exact hnat (by simpa [hcast] using hcoeff)
    have hndvd : ¬ cyclotomic (p ^ 2) ℚ ∣ (cyclotomic (p ^ 2) ℚ).derivative := by
      intro hd
      have hle := Polynomial.natDegree_le_of_dvd hd hderiv_ne
      have hlt := Polynomial.natDegree_derivative_lt (p := cyclotomic (p ^ 2) ℚ) (by omega)
      omega
    exact (hirr.prime.dvd_or_dvd hdvd).resolve_right hndvd
  · intro hdvd P _
    exact dvd_mul_of_dvd_left hdvd P.derivative

theorem finite_cyclotomicSq_tangency_nontrivial (S : Finset ℕ) (hS : ∀ p ∈ S, Nat.Prime p) :
    ∃ g : Polynomial ℚ, g ≠ 0 ∧ ∀ p ∈ S, IsTangentToCyclotomicSq g p := by
  let g : Polynomial ℚ := ∏ p ∈ S, cyclotomic (p ^ 2) ℚ
  refine ⟨g, ?_, fun p hp => ?_⟩
  · rw [Finset.prod_ne_zero_iff]
    intro p _
    exact (cyclotomic.monic (p ^ 2) ℚ).ne_zero
  · rw [isTangentToCyclotomicSq_iff_dvd g (hS p hp)]
    exact Finset.dvd_prod_of_mem _ hp

theorem all_primes_cyclotomicSq_tangency_vanishes (g : Polynomial ℚ)
    (hall : ∀ p : ℕ, Nat.Prime p → IsTangentToCyclotomicSq g p) :
    g = 0 := by
  by_contra hg0
  obtain ⟨p, hge, hp⟩ := Nat.exists_infinite_primes (g.natDegree + 2)
  have hdvd : cyclotomic (p ^ 2) ℚ ∣ g :=
    (isTangentToCyclotomicSq_iff_dvd g hp).mp (hall p hp)
  have hle : (cyclotomic (p ^ 2) ℚ).natDegree ≤ g.natDegree :=
    Polynomial.natDegree_le_of_dvd hdvd hg0
  have hdeg : (cyclotomic (p ^ 2) ℚ).natDegree = p * (p - 1) := by
    rw [natDegree_cyclotomic, Nat.totient_prime_pow hp (by norm_num : 0 < 2)]
    simp
  have hp1 : 1 ≤ p - 1 := by have := hp.two_le; omega
  have hlt : g.natDegree < p * (p - 1) := by
    calc g.natDegree < g.natDegree + 2 := by omega
      _ ≤ p := hge
      _ = p * 1 := (mul_one p).symm
      _ ≤ p * (p - 1) := Nat.mul_le_mul_left p hp1
  omega

end CyclotomicTangencyObstruction

end InfoGeometry.PureMath.HigherOrderCyclotomics
