/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Data.Nat.Nth
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.Nat.Prime.Nth
import Mathlib.Data.ZMod.Basic
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.RingTheory.Polynomial.Cyclotomic.Basic
import Mathlib.RingTheory.Polynomial.Cyclotomic.Expand
import Mathlib.RingTheory.Polynomial.Cyclotomic.Roots
import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

set_option autoImplicit false

noncomputable section

namespace InfoGeometry.PureMath.HigherCyclotomicsUnification

open Matrix Polynomial

section NPotentAndFourierProjectors

def fourierProjector {A : Type*} [Ring A] [Algebra ℂ A]
    (ζ : ℂ) (n : ℕ) (u : A) (k : Fin n) : A :=
  ((n : ℂ)⁻¹) • ∑ j : Fin n, (ζ ^ (-((j : ℤ) * (k : ℤ)))) • u ^ (j : ℕ)

theorem fourierProjector_eigenvector {A : Type*} [Ring A] [Algebra ℂ A]
    {ζ : ℂ} {n : ℕ} (hn : 0 < n) (hζ : IsPrimitiveRoot ζ n)
    {u : A} (hu : u ^ n = 1) (k : Fin n) :
    u * fourierProjector ζ n u k = (ζ ^ (k : ℕ)) • fourierProjector ζ n u k := by
  have hζ_ne : ζ ≠ 0 := hζ.ne_zero hn.ne'
  have hζn : ζ ^ n = 1 := hζ.pow_eq_one
  unfold fourierProjector
  rw [Algebra.mul_smul_comm, smul_comm (ζ ^ (k : ℕ)) ((n : ℂ)⁻¹)]
  congr 1
  rw [Finset.mul_sum, Finset.smul_sum]
  let shift : Fin n ≃ Fin n :=
    { toFun := fun j => ⟨((j : ℕ) + 1) % n, Nat.mod_lt _ hn⟩
      invFun := fun j => ⟨((j : ℕ) + (n - 1)) % n, Nat.mod_lt _ hn⟩
      left_inv := fun j => by
        ext
        dsimp only
        rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod, Nat.add_assoc,
          show 1 + (n - 1) = n by omega, Nat.add_mod_right, Nat.mod_eq_of_lt j.isLt]
      right_inv := fun j => by
        ext
        dsimp only
        rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod, Nat.add_assoc,
          show (n - 1) + 1 = n by omega, Nat.add_mod_right, Nat.mod_eq_of_lt j.isLt] }
  refine Fintype.sum_equiv shift
    (fun j => u * ((ζ ^ (-((j : ℤ) * (k : ℤ)))) • u ^ (j : ℕ)))
    (fun j => (ζ ^ (k : ℕ)) • ((ζ ^ (-((j : ℤ) * (k : ℤ)))) • u ^ (j : ℕ))) fun j => ?_
  rw [Algebra.mul_smul_comm, ← pow_succ', smul_smul]
  by_cases hj : (j : ℕ) + 1 = n
  · have hshift0 : (shift j : ℕ) = 0 := by dsimp [shift]; rw [hj, Nat.mod_self]
    have hpow_u : u ^ ((j : ℕ) + 1) = u ^ (shift j : ℕ) := by
      rw [hshift0, hj, hu, pow_zero]
    have hζ_pow : ζ ^ (-((j : ℤ) * (k : ℤ))) =
        ζ ^ (k : ℕ) * ζ ^ (-(((shift j : ℕ) : ℤ) * (k : ℤ))) := by
      rw [hshift0]
      simp only [CharP.cast_eq_zero, zero_mul, neg_zero, zpow_zero, mul_one]
      have hjZ : ((j : ℕ) : ℤ) = (n : ℤ) - 1 := by omega
      calc ζ ^ (-((j : ℤ) * (k : ℤ)))
          = ζ ^ ((k : ℤ) + (-(k : ℤ)) * (n : ℤ)) := by congr 1; rw [hjZ]; ring
        _ = ζ ^ (k : ℤ) * (ζ ^ (n : ℤ)) ^ (-(k : ℤ)) := by
            rw [zpow_add₀ hζ_ne, ← zpow_mul, mul_comm (n : ℤ)]
        _ = ζ ^ (k : ℕ) := by
            rw [zpow_natCast, zpow_natCast, hζn, one_zpow, mul_one]
    rw [hpow_u, hζ_pow]
  · have hlt : (j : ℕ) + 1 < n := by have := j.isLt; omega
    have hshift_val : (shift j : ℕ) = (j : ℕ) + 1 := by
      dsimp [shift]; exact Nat.mod_eq_of_lt hlt
    have hζ_pow : ζ ^ (-((j : ℤ) * (k : ℤ))) =
        ζ ^ (k : ℕ) * ζ ^ (-(((shift j : ℕ) : ℤ) * (k : ℤ))) := by
      rw [hshift_val, ← zpow_natCast ζ (k : ℕ), ← zpow_add₀ hζ_ne]
      congr 1; push_cast; ring
    rw [hζ_pow, hshift_val]

private theorem geom_sum_zpow_fin {ζ : ℂ} {n : ℕ} (hn : 0 < n) (hζ : IsPrimitiveRoot ζ n)
    (m : ℤ) :
    (∑ j : Fin n, ζ ^ (m * (j : ℤ))) = if ((n : ℤ) ∣ m) then (n : ℂ) else 0 := by
  have _ : ζ ≠ 0 := hζ.ne_zero hn.ne'
  have hζn : ζ ^ n = 1 := hζ.pow_eq_one
  have hterm : ∀ j : Fin n, ζ ^ (m * (j : ℤ)) = (ζ ^ m) ^ (j : ℕ) := fun j => by
    rw [zpow_mul, zpow_natCast]
  simp_rw [hterm, Fin.sum_univ_eq_sum_range]
  split_ifs with hdiv
  · rcases hdiv with ⟨q, rfl⟩
    have h1 : ζ ^ ((n : ℤ) * q) = 1 := by
      rw [zpow_mul, zpow_natCast, hζn, one_zpow]
    simp [h1]
  · have hpow_n : (ζ ^ m) ^ n = 1 := by
      rw [← zpow_natCast, ← zpow_mul, mul_comm, zpow_mul, zpow_natCast, hζn, one_zpow]
    have hne1 : ζ ^ m ≠ 1 := fun h1 => hdiv ((hζ.zpow_eq_one_iff_dvd m).mp h1)
    have htele : (ζ ^ m - 1) * ∑ j ∈ Finset.range n, (ζ ^ m) ^ j = 0 := by
      have ht : (ζ ^ m - 1) * ∑ j ∈ Finset.range n, (ζ ^ m) ^ j =
          ∑ j ∈ Finset.range n, ((ζ ^ m) ^ (j + 1) - (ζ ^ m) ^ j) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => by rw [sub_mul, one_mul, pow_succ']
      rw [ht, Finset.sum_range_sub (fun j => (ζ ^ m) ^ j) n, hpow_n, pow_zero, sub_self]
    exact (mul_eq_zero.mp htele).resolve_left (sub_ne_zero.mpr hne1)

theorem fourierProjector_complete {A : Type*} [Ring A] [Algebra ℂ A]
    {ζ : ℂ} {n : ℕ} (hn : 0 < n) (hζ : IsPrimitiveRoot ζ n) (u : A) :
    ∑ k : Fin n, fourierProjector ζ n u k = 1 := by
  unfold fourierProjector
  rw [← Finset.smul_sum, Finset.sum_comm]
  have hinner : ∀ j : Fin n,
      (∑ k : Fin n, (ζ ^ (-((j : ℤ) * (k : ℤ)))) • u ^ (j : ℕ)) =
        if (j : ℕ) = 0 then (n : ℂ) • (1 : A) else 0 := by
    intro j
    rw [← Finset.sum_smul]
    have hsum : (∑ k : Fin n, ζ ^ (-((j : ℤ) * (k : ℤ)))) =
        if (j : ℕ) = 0 then (n : ℂ) else 0 := by
      have hrew : (∑ k : Fin n, ζ ^ (-((j : ℤ) * (k : ℤ)))) =
          ∑ k : Fin n, ζ ^ ((-(j : ℤ)) * (k : ℤ)) :=
        Finset.sum_congr rfl fun k _ => by congr 1; ring
      rw [hrew, geom_sum_zpow_fin hn hζ (-(j : ℤ))]
      have hdiv : ((n : ℤ) ∣ -(j : ℤ)) ↔ (j : ℕ) = 0 := by
        rw [dvd_neg, Int.natCast_dvd_natCast]
        exact ⟨fun hd => Nat.eq_zero_of_dvd_of_lt hd j.isLt, fun h0 => by rw [h0]; exact dvd_zero n⟩
      simp [hdiv]
    rw [hsum]
    split_ifs with hj0
    · simp [hj0]
    · simp
  simp_rw [hinner]
  rw [Finset.sum_eq_single ⟨0, hn⟩]
  · have hnC : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
    simp [smul_smul, inv_mul_cancel₀ hnC]
  · intro j _ hj
    have hj0 : (j : ℕ) ≠ 0 := fun h => hj (Fin.ext h)
    simp [hj0]
  · intro h; exact absurd (Finset.mem_univ _) h

theorem fourierProjector_mul {A : Type*} [Ring A] [Algebra ℂ A]
    {ζ : ℂ} {n : ℕ} (hn : 0 < n) (hζ : IsPrimitiveRoot ζ n)
    {u : A} (hu : u ^ n = 1) (k l : Fin n) :
    fourierProjector ζ n u l * fourierProjector ζ n u k =
      if k = l then fourierProjector ζ n u k else 0 := by
  have hζ_ne : ζ ≠ 0 := hζ.ne_zero hn.ne'
  have hpow_mul : ∀ j : ℕ, u ^ j * fourierProjector ζ n u k =
      (ζ ^ ((j : ℤ) * (k : ℤ))) • fourierProjector ζ n u k := by
    intro j
    induction j with
    | zero => simp
    | succ j ih =>
        rw [pow_succ', mul_assoc, ih, Algebra.mul_smul_comm,
          fourierProjector_eigenvector hn hζ hu k, smul_smul,
          ← zpow_natCast ζ (k : ℕ), ← zpow_add₀ hζ_ne]
        congr 2; push_cast; ring
  calc fourierProjector ζ n u l * fourierProjector ζ n u k
      = ((n : ℂ)⁻¹) • ∑ j : Fin n,
          (ζ ^ (-((j : ℤ) * (l : ℤ)))) • (u ^ (j : ℕ) * fourierProjector ζ n u k) := by
          unfold fourierProjector
          rw [Algebra.smul_mul_assoc, Finset.sum_mul]
          congr 1
          exact Finset.sum_congr rfl fun j _ => Algebra.smul_mul_assoc _ _ _
    _ = ((n : ℂ)⁻¹ * ∑ j : Fin n, ζ ^ (((k : ℤ) - (l : ℤ)) * (j : ℤ))) •
          fourierProjector ζ n u k := by
          simp_rw [hpow_mul, smul_smul, ← Finset.sum_smul, smul_smul]
          congr 2
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [← zpow_add₀ hζ_ne]
          congr 1; ring
    _ = if k = l then fourierProjector ζ n u k else 0 := by
          rw [geom_sum_zpow_fin hn hζ ((k : ℤ) - (l : ℤ))]
          have hdiv : ((n : ℤ) ∣ (k : ℤ) - (l : ℤ)) ↔ k = l := by
            constructor
            · intro hd
              have hklt : (k : ℕ) < n := k.isLt
              have hllt : (l : ℕ) < n := l.isLt
              have hlt : |(k : ℤ) - (l : ℤ)| < (n : ℤ) := by
                rw [abs_lt]; constructor <;> omega
              have h0 : (k : ℤ) - (l : ℤ) = 0 := Int.eq_zero_of_abs_lt_dvd hd hlt
              exact Fin.ext (by omega)
            · rintro rfl; simp
          simp only [hdiv]
          split_ifs with hkl
          · have hnC : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
            rw [inv_mul_cancel₀ hnC, one_smul]
          · simp

theorem nPotent_peirce_decomposition {A : Type*} [Ring A] {n : ℕ} (hn : 2 ≤ n)
    {x : A} (hx : x ^ n = x) :
    let Pnz : A := x ^ (n - 1)
    let P0 : A := 1 - x ^ (n - 1)
    let D : A := x ^ (2 * n - 3)
    P0 + Pnz = 1 ∧
      Pnz * Pnz = Pnz ∧
      P0 * P0 = P0 ∧
      Pnz * P0 = 0 ∧
      x * Pnz = x ∧
      x * P0 = 0 ∧
      x * D = D * x ∧
      D * x * D = D ∧
      x ^ 2 * D = x ∧
      x * D = Pnz := by
  intro Pnz P0 D
  have h1 : n - 1 + 1 = n := Nat.sub_add_cancel (le_trans (by decide : 1 ≤ 2) hn)
  have hxp : x * Pnz = x := by
    dsimp [Pnz]; rw [← pow_succ', h1, hx]
  have hpnz2 : Pnz * Pnz = Pnz := by
    dsimp [Pnz]
    have hexp : n - 1 + (n - 1) = n + (n - 2) := by omega
    rw [← pow_add, hexp, pow_add, hx, ← pow_succ']
    congr 1; omega
  have hp02 : P0 * P0 = P0 := by
    dsimp [P0]
    rw [sub_mul, one_mul, mul_sub, mul_one, hpnz2, sub_self, sub_zero]
  have hortho : Pnz * P0 = 0 := by
    dsimp [P0]; rw [mul_sub, mul_one, hpnz2, sub_self]
  have hx0 : x * P0 = 0 := by
    dsimp [P0]; rw [mul_sub, mul_one, hxp, sub_self]
  have hD_comm : x * D = D * x := by
    dsimp [D]; rw [← pow_succ', ← pow_succ]
  have hxD : x * D = Pnz := by
    dsimp [D, Pnz]
    calc x * x ^ (2 * n - 3) = x ^ (2 * n - 3 + 1) := (pow_succ' x _).symm
      _ = x ^ (n + (n - 2)) := by congr 1; omega
      _ = x ^ n * x ^ (n - 2) := pow_add x _ _
      _ = x * x ^ (n - 2) := by rw [hx]
      _ = x ^ (n - 2 + 1) := (pow_succ' x _).symm
      _ = x ^ (n - 1) := by congr 1; omega
  have hDxD : D * x * D = D := by
    rw [mul_assoc, hxD]
    dsimp [D, Pnz]
    calc x ^ (2 * n - 3) * x ^ (n - 1) = x ^ (2 * n - 3 + (n - 1)) := (pow_add x _ _).symm
      _ = x ^ (n + (n - 2) + (n - 2)) := by congr 1; omega
      _ = x ^ n * x ^ (n - 2) * x ^ (n - 2) := by rw [pow_add, pow_add]
      _ = x * x ^ (n - 2) * x ^ (n - 2) := by rw [hx]
      _ = x ^ (n - 2 + 1 + (n - 2)) := by rw [← pow_succ', ← pow_add]
      _ = x ^ (2 * n - 3) := by congr 1; omega
  have hx2D : x ^ 2 * D = x := by
    rw [sq, mul_assoc, hxD, hxp]
  exact ⟨by dsimp [P0, Pnz]; abel, hpnz2, hp02, hortho, hxp, hx0, hD_comm, hDxD, hx2D, hxD⟩

theorem sixPotent_fiveRoot_hull {A : Type*} [Ring A] (x : A) :
    x ^ 6 - x = x * (x ^ 5 - 1) ∧
      (x ^ 6 = x → (x ^ 5) ^ 2 = x ^ 5 ∧ x * x ^ 5 = x ∧ x ^ 5 * x = x) := by
  refine ⟨by rw [mul_sub, mul_one, ← pow_succ'], fun hx6 => ?_⟩
  have hx5 : x * x ^ 5 = x := by rw [← pow_succ', hx6]
  have h5x : x ^ 5 * x = x := by rw [← pow_succ, hx6]
  have hidem : (x ^ 5) ^ 2 = x ^ 5 := by
    rw [sq, ← pow_add, show 5 + 5 = 6 + 4 by norm_num, pow_add, hx6, ← pow_succ']
  exact ⟨hidem, hx5, h5x⟩

end NPotentAndFourierProjectors

section G2CyclotomicPoincareAndWeyl

def g2Poincare : Polynomial ℤ :=
  1 + 2 * X + 2 * X ^ 2 + 2 * X ^ 3 + 2 * X ^ 4 + 2 * X ^ 5 + X ^ 6

theorem g2Poincare_cyclotomic_factorization :
    g2Poincare =
      (Polynomial.cyclotomic 2 ℤ) ^ 2 * Polynomial.cyclotomic 3 ℤ * Polynomial.cyclotomic 6 ℤ := by
  rw [Polynomial.cyclotomic_two, Polynomial.cyclotomic_three, Polynomial.cyclotomic_six]
  unfold g2Poincare
  ring

theorem g2WeylOrder_at_one : g2Poincare.eval 1 = 12 := by
  unfold g2Poincare
  simp

def g2ChevalleyOrder (q : ℤ) : ℤ :=
  q ^ 6 * (q - 1) ^ 2 * g2Poincare.eval q

theorem g2ChevalleyOrder_two : g2ChevalleyOrder 2 = 12096 := by
  unfold g2ChevalleyOrder g2Poincare
  simp

theorem g2ChevalleyOrder_factorization (q : ℤ) :
    g2ChevalleyOrder q = q ^ 6 * (q ^ 2 - 1) * (q ^ 6 - 1) := by
  have h1 : g2Poincare.eval q = (q + 1) ^ 2 * (q ^ 2 + q + 1) * (q ^ 2 - q + 1) := by
    rw [g2Poincare_cyclotomic_factorization, Polynomial.cyclotomic_two,
      Polynomial.cyclotomic_three, Polynomial.cyclotomic_six]
    simp
  unfold g2ChevalleyOrder
  rw [h1]
  ring

def d6Length : Bool × ZMod 6 → ℕ
  | (false, r) => if r.val ≤ 3 then 2 * r.val else 2 * (6 - r.val)
  | (true, r) => if r.val = 0 then 1 else if r.val = 1 then 1 else
      if r.val = 2 then 3 else if r.val = 3 then 5 else if r.val = 4 then 5 else 3

theorem d6Length_poincare_match :
    (∑ w : Bool × ZMod 6, X ^ (d6Length w)) = g2Poincare := by
  rw [Fintype.sum_prod_type, Fintype.sum_bool]
  change (∑ r : Fin 6, X ^ d6Length (true, (r : ZMod 6))) +
      (∑ r : Fin 6, X ^ d6Length (false, (r : ZMod 6))) = g2Poincare
  have hT : ∀ r : Fin 6, d6Length (true, (r : ZMod 6)) = ![1, 1, 3, 5, 5, 3] r := by
    intro r; fin_cases r <;> rfl
  have hF : ∀ r : Fin 6, d6Length (false, (r : ZMod 6)) = ![0, 2, 4, 6, 4, 2] r := by
    intro r; fin_cases r <;> rfl
  simp only [hT, hF]
  rw [Fin.sum_univ_six, Fin.sum_univ_six]
  unfold g2Poincare
  norm_num [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons]
  ring

end G2CyclotomicPoincareAndWeyl

section FibonacciBraidedMonoidalAlgebra

section FibRing
variable {R : Type*} [CommRing R] {q s : R}

theorem fib_q_pow_five (hΦ : q ^ 4 - q ^ 3 + q ^ 2 - q + 1 = 0) :
    q ^ 5 = -1 := by
  have hmul : (q + 1) * (q ^ 4 - q ^ 3 + q ^ 2 - q + 1) = q ^ 5 + 1 := by ring
  rw [hΦ, mul_zero] at hmul
  exact eq_neg_of_add_eq_zero_left hmul.symm

def fibTau (q : R) : R := q ^ 2 - q ^ 3

theorem fibTau_golden_relation (hΦ : q ^ 4 - q ^ 3 + q ^ 2 - q + 1 = 0) :
    fibTau q ^ 2 + fibTau q = 1 := by
  have hq5 : q ^ 5 = -1 := fib_q_pow_five hΦ
  unfold fibTau
  calc (q ^ 2 - q ^ 3) ^ 2 + (q ^ 2 - q ^ 3)
      = q ^ 4 - 2 * q ^ 5 + q * q ^ 5 + q ^ 2 - q ^ 3 := by ring
    _ = q ^ 4 - 2 * (-1) + q * (-1) + q ^ 2 - q ^ 3 := by rw [hq5]
    _ = 1 + (q ^ 4 - q ^ 3 + q ^ 2 - q + 1) := by ring
    _ = 1 := by rw [hΦ, add_zero]

private theorem scalar_fib_pent_diag (hΦ : q ^ 4 - q ^ 3 + q ^ 2 - q + 1 = 0)
    (hs : s ^ 2 = q ^ 2 - q ^ 3) :
    fibTau q * fibTau q + s * s = 1 := by
  have hgold := fibTau_golden_relation hΦ
  have hs_tau : s ^ 2 = fibTau q := hs
  calc fibTau q * fibTau q + s * s = fibTau q ^ 2 + s ^ 2 := by ring
    _ = fibTau q ^ 2 + fibTau q := by rw [hs_tau]
    _ = 1 := hgold

private theorem scalar_fib_hex_00 (hs : s ^ 2 = q ^ 2 - q ^ 3) :
    -q * fibTau q * -q = fibTau q * fibTau q + s * q ^ 3 * s := by
  have hs_tau : s ^ 2 = fibTau q := hs
  have h00 : q ^ 2 * fibTau q = fibTau q ^ 2 + fibTau q * q ^ 3 := by
    unfold fibTau; ring
  calc -q * fibTau q * -q = q ^ 2 * fibTau q := by ring
    _ = fibTau q ^ 2 + fibTau q * q ^ 3 := h00
    _ = fibTau q * fibTau q + s * q ^ 3 * s := by rw [← hs_tau]; ring

private theorem scalar_fib_hex_01 (hΦ : q ^ 4 - q ^ 3 + q ^ 2 - q + 1 = 0) :
    -q * s * q ^ 3 = fibTau q * s + s * q ^ 3 * -fibTau q := by
  have h01 : -q ^ 4 * s = fibTau q * (1 - q ^ 3) * s := by
    unfold fibTau; linear_combination -(q ^ 2) * s * hΦ
  calc -q * s * q ^ 3 = -q ^ 4 * s := by ring
    _ = fibTau q * (1 - q ^ 3) * s := h01
    _ = fibTau q * s + s * q ^ 3 * -fibTau q := by ring

private theorem scalar_fib_hex_11 (hΦ : q ^ 4 - q ^ 3 + q ^ 2 - q + 1 = 0)
    (hs : s ^ 2 = q ^ 2 - q ^ 3) :
    q ^ 3 * -fibTau q * q ^ 3 = s * s + -fibTau q * q ^ 3 * -fibTau q := by
  have hs_tau : s ^ 2 = fibTau q := hs
  have h11 : -q ^ 6 * fibTau q = fibTau q + fibTau q ^ 2 * q ^ 3 := by
    unfold fibTau; linear_combination (q ^ 4 - q ^ 2) * hΦ
  calc q ^ 3 * -fibTau q * q ^ 3 = -q ^ 6 * fibTau q := by ring
    _ = fibTau q + fibTau q ^ 2 * q ^ 3 := h11
    _ = s * s + -fibTau q * q ^ 3 * -fibTau q := by rw [← hs_tau]; ring

def fibF (q s : R) : Matrix (Fin 2) (Fin 2) R :=
  !![fibTau q, s; s, -fibTau q]

def fibR (q : R) : Matrix (Fin 2) (Fin 2) R :=
  !![-q, 0; 0, q ^ 3]

def fibRinv (q : R) : Matrix (Fin 2) (Fin 2) R :=
  !![q ^ 4, 0; 0, -q ^ 2]

def fibRmid (q : R) : Matrix (Fin 2) (Fin 2) R :=
  !![1, 0; 0, q ^ 3]

def fibRmidInv (q : R) : Matrix (Fin 2) (Fin 2) R :=
  !![1, 0; 0, -q ^ 2]

theorem fibF_pentagon_sq (hΦ : q ^ 4 - q ^ 3 + q ^ 2 - q + 1 = 0)
    (hs : s ^ 2 = q ^ 2 - q ^ 3) :
    fibF q s * fibF q s = 1 := by
  ext i j
  fin_cases i <;> fin_cases j
  · simpa [fibF, Matrix.mul_apply, Fin.sum_univ_two] using scalar_fib_pent_diag hΦ hs
  · simp [fibF, Matrix.mul_apply, Fin.sum_univ_two, mul_comm]
  · simp [fibF, Matrix.mul_apply, Fin.sum_univ_two, mul_comm]
  · simpa [fibF, Matrix.mul_apply, Fin.sum_univ_two, add_comm] using scalar_fib_pent_diag hΦ hs

theorem fibR_inverse_pair (hΦ : q ^ 4 - q ^ 3 + q ^ 2 - q + 1 = 0) :
    fibR q * fibRinv q = 1 ∧ fibRinv q * fibR q = 1 ∧
      fibRmid q * fibRmidInv q = 1 ∧ fibRmidInv q * fibRmid q = 1 := by
  have hq5 : q ^ 5 = -1 := fib_q_pow_five hΦ
  refine ⟨?_, ?_, ?_, ?_⟩ <;> ext i j <;> fin_cases i <;> fin_cases j <;>
    simp [fibR, fibRinv, fibRmid, fibRmidInv, Matrix.mul_apply, Fin.sum_univ_two] <;>
    linear_combination -hq5

theorem fib_hexagon_1 (hΦ : q ^ 4 - q ^ 3 + q ^ 2 - q + 1 = 0)
    (hs : s ^ 2 = q ^ 2 - q ^ 3) :
    fibR q * fibF q s * fibR q = fibF q s * fibRmid q * fibF q s := by
  ext i j
  fin_cases i <;> fin_cases j
  · simpa [fibR, fibF, fibRmid, Matrix.mul_apply, Fin.sum_univ_two] using scalar_fib_hex_00 hs
  · simpa [fibR, fibF, fibRmid, Matrix.mul_apply, Fin.sum_univ_two] using scalar_fib_hex_01 hΦ
  · simpa [fibR, fibF, fibRmid, Matrix.mul_apply, Fin.sum_univ_two,
      mul_comm, mul_left_comm, mul_assoc] using scalar_fib_hex_01 hΦ
  · simpa [fibR, fibF, fibRmid, Matrix.mul_apply, Fin.sum_univ_two] using scalar_fib_hex_11 hΦ hs

theorem fib_hexagon_2 (hΦ : q ^ 4 - q ^ 3 + q ^ 2 - q + 1 = 0)
    (hs : s ^ 2 = q ^ 2 - q ^ 3) :
    fibRinv q * fibF q s * fibRinv q = fibF q s * fibRmidInv q * fibF q s := by
  have hF2 := fibF_pentagon_sq hΦ hs
  have hhex := fib_hexagon_1 hΦ hs
  obtain ⟨_, hR2, hM1, _⟩ := fibR_inverse_pair hΦ
  set A := fibR q * fibF q s * fibR q
  set B := fibF q s * fibRmid q * fibF q s
  set Ainv := fibRinv q * fibF q s * fibRinv q
  set Binv := fibF q s * fibRmidInv q * fibF q s
  have hAA : Ainv * A = 1 := by
    calc Ainv * A
        = fibRinv q * fibF q s * (fibRinv q * fibR q) * fibF q s * fibR q := by
            simp only [Ainv, A, Matrix.mul_assoc]
      _ = fibRinv q * (fibF q s * fibF q s) * fibR q := by
            rw [hR2, Matrix.mul_one]; simp only [Matrix.mul_assoc]
      _ = 1 := by rw [hF2, Matrix.mul_one, hR2]
  have hBB : B * Binv = 1 := by
    calc B * Binv
        = fibF q s * fibRmid q * (fibF q s * fibF q s) * fibRmidInv q * fibF q s := by
            simp only [B, Binv, Matrix.mul_assoc]
      _ = fibF q s * (fibRmid q * fibRmidInv q) * fibF q s := by
            rw [hF2, Matrix.mul_one]; simp only [Matrix.mul_assoc]
      _ = 1 := by rw [hM1, Matrix.mul_one, hF2]
  calc Ainv = Ainv * (B * Binv) := by rw [hBB, Matrix.mul_one]
    _ = Ainv * (A * Binv) := by rw [show B = A from hhex.symm]
    _ = (Ainv * A) * Binv := (Matrix.mul_assoc _ _ _).symm
    _ = Binv := by rw [hAA, Matrix.one_mul]

private theorem scalar_yb_cancel (hΦ : q ^ 4 - q ^ 3 + q ^ 2 - q + 1 = 0) :
    q ^ 3 * q ^ 3 = -q := by
  have hq5 := fib_q_pow_five hΦ
  calc q ^ 3 * q ^ 3 = q * q ^ 5 := by ring
    _ = -q := by rw [hq5]; ring

theorem fib_yang_baxter (hΦ : q ^ 4 - q ^ 3 + q ^ 2 - q + 1 = 0)
    (hs : s ^ 2 = q ^ 2 - q ^ 3) :
    let σ₁ := fibR q
    let σ₂ := fibF q s * fibR q * fibF q s
    σ₁ * σ₂ * σ₁ = σ₂ * σ₁ * σ₂ := by
  intro σ₁ σ₂
  have hF2 : fibF q s * fibF q s = 1 := fibF_pentagon_sq hΦ hs
  have hhex : fibR q * fibF q s * fibR q = fibF q s * fibRmid q * fibF q s :=
    fib_hexagon_1 hΦ hs
  have hLHS : σ₁ * σ₂ * σ₁ = fibF q s * fibRmid q * fibR q := by
    dsimp [σ₁, σ₂]
    calc fibR q * (fibF q s * fibR q * fibF q s) * fibR q
        = (fibR q * fibF q s * fibR q) * (fibF q s * fibR q) := by simp only [Matrix.mul_assoc]
      _ = (fibF q s * fibRmid q * fibF q s) * (fibF q s * fibR q) := by rw [hhex]
      _ = fibF q s * fibRmid q * (fibF q s * fibF q s) * fibR q := by
            simp only [Matrix.mul_assoc]
      _ = fibF q s * fibRmid q * fibR q := by rw [hF2, Matrix.mul_one]
  have hRHS : σ₂ * σ₁ * σ₂ = fibRmid q * fibR q * fibF q s := by
    dsimp [σ₁, σ₂]
    calc (fibF q s * fibR q * fibF q s) * fibR q * (fibF q s * fibR q * fibF q s)
        = fibF q s * (fibR q * fibF q s * fibR q) * (fibF q s * fibR q * fibF q s) := by
            simp only [Matrix.mul_assoc]
      _ = fibF q s * (fibF q s * fibRmid q * fibF q s) * (fibF q s * fibR q * fibF q s) := by
            rw [hhex]
      _ = (fibF q s * fibF q s) * fibRmid q * (fibF q s * fibF q s) * fibR q * fibF q s := by
            simp only [Matrix.mul_assoc]
      _ = fibRmid q * fibR q * fibF q s := by
            rw [hF2, Matrix.one_mul, Matrix.mul_one]
  have hyb := scalar_yb_cancel hΦ
  rw [hLHS, hRHS]
  ext i j
  fin_cases i <;> fin_cases j
  · simp [fibF, fibRmid, fibR, Matrix.mul_apply, Fin.sum_univ_two, mul_comm]
  · simp [fibF, fibRmid, fibR, Matrix.mul_apply, Fin.sum_univ_two]
    linear_combination s * hyb
  · simp [fibF, fibRmid, fibR, Matrix.mul_apply, Fin.sum_univ_two]
    linear_combination -s * hyb
  · simp [fibF, fibRmid, fibR, Matrix.mul_apply, Fin.sum_univ_two]
    calc fibTau q * q ^ 3 * q ^ 3
        = fibTau q * (q ^ 3 * q ^ 3) := by rw [mul_assoc]
      _ = q ^ 3 * q ^ 3 * fibTau q := by rw [mul_comm]

end FibRing

theorem fib_matrix_noncomm_witness {R : Type*} [CommRing R] [Nontrivial R] :
    ∃ A B : Matrix (Fin 2) (Fin 2) R, A * B ≠ B * A := by
  refine ⟨!![0, 1; 0, 0], !![0, 0; 1, 0], fun h => ?_⟩
  have h00 := congrArg (fun M : Matrix (Fin 2) (Fin 2) R => M 0 0) h
  simp [Matrix.mul_apply, Fin.sum_univ_two] at h00

end FibonacciBraidedMonoidalAlgebra

section ProfiniteBostConnesAndPrimorialTower

def primorial : ℕ → ℕ
  | 0 => 1
  | k + 1 => primorial k * Nat.nth Nat.Prime k

theorem primorial_pos (k : ℕ) : 0 < primorial k := by
  induction k with
  | zero => simp [primorial]
  | succ k ih =>
      have hp : Nat.Prime (Nat.nth Nat.Prime k) :=
        Nat.nth_mem_of_infinite Nat.infinite_setOfPred_prime k
      exact mul_pos ih hp.pos

theorem primorial_dvd_succ (k : ℕ) : primorial k ∣ primorial (k + 1) :=
  dvd_mul_right _ _

theorem primorial_small_values :
    primorial 0 = 1 ∧ primorial 1 = 2 ∧ primorial 2 = 6 ∧ primorial 3 = 30 := by
  have hp0 : Nat.nth Nat.Prime 0 = 2 := by simp [Nat.nth_prime_zero_eq_two]
  have hp1 : Nat.nth Nat.Prime 1 = 3 := by simp [Nat.nth_prime_one_eq_three]
  have hp2 : Nat.nth Nat.Prime 2 = 5 := by simp [Nat.nth_prime_two_eq_five]
  refine ⟨rfl, ?_, ?_, ?_⟩
  · simp [primorial, hp0]
  · simp [primorial, hp0, hp1]
  · simp [primorial, hp0, hp1, hp2]

def ozakiCRT {m n : ℕ} (h : m.Coprime n) : ZMod (m * n) ≃+* ZMod m × ZMod n :=
  ZMod.chineseRemainder h

def ozakiCRTUnits {m n : ℕ} (h : m.Coprime n) :
    (ZMod (m * n))ˣ ≃* (ZMod m)ˣ × (ZMod n)ˣ :=
  (Units.mapEquiv (ozakiCRT h).toMulEquiv).trans MulEquiv.prodUnits

def bostConnesUnitAction (m : ℕ) (a : (ZMod m)ˣ) (x : ZMod m) : ZMod m :=
  a.val * x

theorem bostConnes_compatible_along_tower {m n : ℕ} (hdiv : m ∣ n)
    (a : (ZMod n)ˣ) (x : ZMod n) :
    ZMod.castHom hdiv (ZMod m) (bostConnesUnitAction n a x) =
      bostConnesUnitAction m (Units.map (ZMod.castHom hdiv (ZMod m)) a)
        (ZMod.castHom hdiv (ZMod m) x) := by
  unfold bostConnesUnitAction
  rw [map_mul]
  rfl

def bostConnesRootAction {A : Type*} [CommMonoid A] (m : ℕ) (a : (ZMod m)ˣ) (ζ : A) : A :=
  ζ ^ a.val.val

theorem bostConnesRootAction_mul {A : Type*} [CommMonoid A] {m : ℕ} [NeZero m]
    {ζ : A} (hζ : ζ ^ m = 1) (a b : (ZMod m)ˣ) :
    bostConnesRootAction m a (bostConnesRootAction m b ζ) =
      bostConnesRootAction m (a * b) ζ := by
  unfold bostConnesRootAction
  rw [← pow_mul]
  have hmod : (b.val.val * a.val.val) % m = (a * b).val.val := by
    rw [Units.val_mul, ZMod.val_mul, mul_comm]
  have hdiv : (b.val.val * a.val.val) = m * ((b.val.val * a.val.val) / m) + (a * b).val.val := by
    rw [← hmod, Nat.div_add_mod]
  rw [hdiv, pow_add, pow_mul, hζ, one_pow, one_mul]

end ProfiniteBostConnesAndPrimorialTower

section PrimeSquareCyclotomicTangencyObstruction

structure PolyDerivation where
  toFun : Polynomial ℤ → Polynomial ℤ
  map_add : ∀ f g, toFun (f + g) = toFun f + toFun g
  map_const : ∀ c : ℤ, toFun (Polynomial.C c) = 0
  leibniz : ∀ f g, toFun (f * g) = toFun f * g + f * toFun g

def zeroPolyDerivation : PolyDerivation where
  toFun _ := 0
  map_add _ _ := (add_zero 0).symm
  map_const _ := rfl
  leibniz _ _ := by simp

theorem polyDerivation_eq_mul_derivative (D : PolyDerivation) (f : Polynomial ℤ) :
    D.toFun f = f.derivative * D.toFun Polynomial.X := by
  induction f using Polynomial.induction_on' with
  | add p q hp hq =>
      rw [D.map_add, Polynomial.derivative_add, add_mul, hp, hq]
  | monomial n a =>
      have hpow : ∀ k : ℕ, D.toFun (Polynomial.X ^ k) =
          (Polynomial.X ^ k).derivative * D.toFun Polynomial.X := by
        intro k
        induction k with
        | zero =>
            rw [pow_zero, show (1 : Polynomial ℤ) = Polynomial.C 1 by simp, D.map_const]
            simp
        | succ k ihk =>
            rw [pow_succ, D.leibniz, ihk, Polynomial.derivative_pow, Polynomial.derivative_X,
              mul_one]
            simp only [Polynomial.derivative_mul, Polynomial.derivative_pow,
              Polynomial.derivative_X, mul_one]
            ring
      rw [← Polynomial.C_mul_X_pow_eq_monomial, D.leibniz, D.map_const, zero_mul, zero_add,
        hpow n]
      simp [mul_assoc]

def TangentToPrimeSq (D : PolyDerivation) (p : ℕ) : Prop :=
  Polynomial.cyclotomic (p ^ 2) ℤ ∣ D.toFun (Polynomial.cyclotomic (p ^ 2) ℤ)

theorem finite_primeSq_tangent_nonzero (S : Finset ℕ) :
    ∃ D : PolyDerivation,
      (∀ p ∈ S, TangentToPrimeSq D p) ∧ D.toFun Polynomial.X ≠ 0 := by
  let g : Polynomial ℤ := ∏ p ∈ S, Polynomial.cyclotomic (p ^ 2) ℤ
  let D : PolyDerivation :=
    { toFun := fun f => f.derivative * g
      map_add := fun f₁ f₂ => by rw [Polynomial.derivative_add, add_mul]
      map_const := fun c => by simp
      leibniz := fun f₁ f₂ => by rw [Polynomial.derivative_mul]; ring }
  refine ⟨D, fun p hp => ?_, ?_⟩
  · unfold TangentToPrimeSq
    change Polynomial.cyclotomic (p ^ 2) ℤ ∣ (Polynomial.cyclotomic (p ^ 2) ℤ).derivative * g
    exact dvd_mul_of_dvd_right (Finset.dvd_prod_of_mem _ hp) _
  · change (Polynomial.X : Polynomial ℤ).derivative * g ≠ 0
    rw [Polynomial.derivative_X, one_mul]
    exact Finset.prod_ne_zero_iff.mpr fun p _ => Polynomial.cyclotomic_ne_zero (p ^ 2) ℤ

theorem all_primes_primeSq_tangent_rigid (D : PolyDerivation)
    (htang : ∀ p : ℕ, Nat.Prime p → TangentToPrimeSq D p) :
    ∀ f : Polynomial ℤ, D.toFun f = 0 := by
  let i : ℤ →+* ℚ := Int.castRingHom ℚ
  let mapQ : Polynomial ℤ →+* Polynomial ℚ := Polynomial.mapRingHom i
  let gQ : Polynomial ℚ := mapQ (D.toFun Polynomial.X)
  have hgQ_zero : gQ = 0 := by
    by_contra hne
    obtain ⟨p, hpgt, hp⟩ := Nat.exists_infinite_primes (gQ.natDegree + 2)
    have htang_p : Polynomial.cyclotomic (p ^ 2) ℤ ∣
        (Polynomial.cyclotomic (p ^ 2) ℤ).derivative * D.toFun Polynomial.X := by
      have h := htang p hp
      unfold TangentToPrimeSq at h
      rwa [polyDerivation_eq_mul_derivative D] at h
    have htang_Q : Polynomial.cyclotomic (p ^ 2) ℚ ∣
        (Polynomial.cyclotomic (p ^ 2) ℚ).derivative * gQ := by
      have hm := map_dvd mapQ htang_p
      change (Polynomial.cyclotomic (p ^ 2) ℤ).map i ∣
        ((Polynomial.cyclotomic (p ^ 2) ℤ).derivative * D.toFun Polynomial.X).map i at hm
      rw [Polynomial.map_mul, ← Polynomial.derivative_map, Polynomial.map_cyclotomic] at hm
      exact hm
    let F : Polynomial ℚ := Polynomial.cyclotomic (p ^ 2) ℚ
    have hp2_pos : 0 < p ^ 2 := pow_pos hp.pos 2
    have hirr : Irreducible F := Polynomial.cyclotomic.irreducible_rat hp2_pos
    have hF_deg : F.natDegree = p * (p - 1) := by
      rw [Polynomial.natDegree_cyclotomic, Nat.totient_prime_pow hp (by decide : 0 < 2)]
      simp
    have hdeg_ge : 2 ≤ F.natDegree := by
      rw [hF_deg]
      calc
        2 = 2 * 1 := by norm_num
        _ ≤ p * (p - 1) := Nat.mul_le_mul hp.two_le (by have := hp.two_le; omega)
    have hderiv_ne : F.derivative ≠ 0 := by
      have hlc : F.Monic := Polynomial.cyclotomic.monic (p ^ 2) ℚ
      intro h0
      have hcoeff := congrArg (fun f : Polynomial ℚ => f.coeff (F.natDegree - 1)) h0
      rw [Polynomial.coeff_derivative, Polynomial.coeff_zero] at hcoeff
      have hsub : F.natDegree - 1 + 1 = F.natDegree := Nat.sub_add_cancel (by omega)
      rw [hsub, ← Polynomial.leadingCoeff, hlc.leadingCoeff] at hcoeff
      have hcast : ((F.natDegree - 1 : ℕ) : ℚ) + 1 = (F.natDegree : ℚ) := by
        exact_mod_cast hsub
      exact (Nat.cast_ne_zero.mpr (by omega) : (F.natDegree : ℚ) ≠ 0)
        (by simpa [hcast] using hcoeff)
    have hndvd : ¬ F ∣ F.derivative := fun hd => by
      have hle := Polynomial.natDegree_le_of_dvd hd hderiv_ne
      have hlt := Polynomial.natDegree_derivative_lt (p := F) (by omega)
      omega
    have hFdvd : F ∣ gQ := (hirr.prime.dvd_or_dvd htang_Q).resolve_left hndvd
    have hdeg_le : F.natDegree ≤ gQ.natDegree := Polynomial.natDegree_le_of_dvd hFdvd hne
    have hbig : gQ.natDegree < p * (p - 1) := by
      have hp1 : 1 ≤ p - 1 := by have := hp.two_le; omega
      calc gQ.natDegree < gQ.natDegree + 2 := by omega
        _ ≤ p := hpgt
        _ = p * 1 := (mul_one p).symm
        _ ≤ p * (p - 1) := Nat.mul_le_mul_left p hp1
    omega
  intro f
  rw [polyDerivation_eq_mul_derivative D]
  have hX0 : D.toFun Polynomial.X = 0 := by
    apply Polynomial.map_injective i Int.cast_injective
    simpa [gQ, mapQ] using hgQ_zero
  rw [hX0, mul_zero]

end PrimeSquareCyclotomicTangencyObstruction

end InfoGeometry.PureMath.HigherCyclotomicsUnification
