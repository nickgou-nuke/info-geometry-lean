/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum

set_option autoImplicit false
noncomputable section

namespace InfoGeometry.Canonical.DrazinPolarizedFunctionalCalculus

open scoped BigOperators

section RadicalCalculus
variable {A : Type*} [Ring A] [Algebra ℝ A]

/-- Exponential-generating-function convolution matching `f * g`'s Taylor derivatives. -/
def leibnizConv (c₁ c₂ : ℕ → ℝ) (n : ℕ) : ℝ :=
  ∑ j ∈ Finset.range (n + 1), (Nat.choose n j : ℝ) * c₁ j * c₂ (n - j)

/-- Radical-sector evaluation of a function with Taylor derivatives `c j = f^(j)(0)`
on a Drazin radical `(N, Q)` of nilpotency index bound `k` (`N^k = 0`). -/
def radicalJetEval (c : ℕ → ℝ) (k : ℕ) (N Q : A) : A :=
  ∑ j ∈ Finset.range k, (c j / (Nat.factorial j : ℝ)) • (N ^ j * Q)

/-- Radical exponential `exp(N) Q`. -/
def radicalExp (k : ℕ) (N Q : A) : A :=
  radicalJetEval (fun _ => 1) k N Q

/-- Radical regularized exponential `exprel(N) Q = ((exp(N) - 1) / N) Q`. -/
def radicalExprel (k : ℕ) (N Q : A) : A :=
  radicalJetEval (fun j => 1 / ((j + 1 : ℕ) : ℝ)) k N Q

theorem radicalJetEval_add (c₁ c₂ : ℕ → ℝ) (k : ℕ) (N Q : A) :
    radicalJetEval c₁ k N Q + radicalJetEval c₂ k N Q =
      radicalJetEval (fun j => c₁ j + c₂ j) k N Q := by
  unfold radicalJetEval
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro j _
  rw [← add_smul, add_div]

theorem radicalJetEval_smul (a : ℝ) (c : ℕ → ℝ) (k : ℕ) (N Q : A) :
    a • radicalJetEval c k N Q = radicalJetEval (fun j => a * c j) k N Q := by
  unfold radicalJetEval
  rw [Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro j _
  rw [smul_smul, mul_div_assoc]

private theorem pow_Q_mul (N Q : A) (hQ : Q * Q = Q) (hcomm : Commute Q N) (i j : ℕ) :
    (N ^ i * Q) * (N ^ j * Q) = N ^ (i + j) * Q := by
  calc
    (N ^ i * Q) * (N ^ j * Q)
      = N ^ i * (Q * N ^ j) * Q := by simp only [mul_assoc]
    _ = N ^ i * (N ^ j * Q) * Q := by rw [(hcomm.pow_right j).eq]
    _ = (N ^ i * N ^ j) * (Q * Q) := by simp only [mul_assoc]
    _ = N ^ (i + j) * Q := by rw [← pow_add, hQ]

/-- Multiplicativity of radical-sector jet evaluation under Leibniz convolution. -/
theorem radicalJetEval_mul (c₁ c₂ : ℕ → ℝ) (k : ℕ) (N Q : A)
    (hQ : Q * Q = Q) (hcomm : Commute Q N) (hN : N ^ k = 0) :
    radicalJetEval c₁ k N Q * radicalJetEval c₂ k N Q =
      radicalJetEval (leibnizConv c₁ c₂) k N Q := by
  unfold radicalJetEval
  rw [Finset.sum_mul]
  have h1 : ∀ i ∈ Finset.range k,
      (c₁ i / (Nat.factorial i : ℝ)) • (N ^ i * Q) *
        ∑ j ∈ Finset.range k, (c₂ j / (Nat.factorial j : ℝ)) • (N ^ j * Q) =
      ∑ j ∈ Finset.range k,
        ((c₁ i / (Nat.factorial i : ℝ)) * (c₂ j / (Nat.factorial j : ℝ))) •
          (N ^ (i + j) * Q) := by
    intro i _
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    rw [Algebra.smul_mul_assoc, Algebra.mul_smul_comm, smul_smul,
      pow_Q_mul N Q hQ hcomm i j]
  rw [Finset.sum_congr rfl h1]
  have hvanish : ∀ (i j : ℕ), k ≤ i + j → N ^ (i + j) * Q = 0 := by
    intro i j hij
    obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hij
    rw [hd, pow_add, hN, zero_mul, zero_mul]
  -- Group pairs (i, j) by m = i + j < k using an antidiagonal sum
  have hlhs :
      ∑ i ∈ Finset.range k, ∑ j ∈ Finset.range k,
        ((c₁ i / (Nat.factorial i : ℝ)) * (c₂ j / (Nat.factorial j : ℝ))) •
          (N ^ (i + j) * Q) =
      ∑ m ∈ Finset.range k, ∑ i ∈ Finset.range (m + 1),
        ((c₁ i / (Nat.factorial i : ℝ)) * (c₂ (m - i) / (Nat.factorial (m - i) : ℝ))) •
          (N ^ m * Q) := by
    let f : ℕ → ℕ → A := fun i j =>
      ((c₁ i / (Nat.factorial i : ℝ)) * (c₂ j / (Nat.factorial j : ℝ))) • (N ^ (i + j) * Q)
    have hrhs_eq :
        ∑ m ∈ Finset.range k, ∑ i ∈ Finset.range (m + 1), f i (m - i) =
        ∑ p ∈ (Finset.range k ×ˢ Finset.range k).filter (fun p => p.1 + p.2 < k),
          f p.1 p.2 := by
      rw [Finset.sum_sigma']
      refine Finset.sum_bij (fun x _ => (x.2, x.1 - x.2)) ?_ ?_ ?_ ?_
      · intro x hx
        simp only [Finset.mem_sigma, Finset.mem_range] at hx
        simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range]
        omega
      · intro x₁ hx₁ x₂ hx₂ heq
        simp only [Finset.mem_sigma, Finset.mem_range] at hx₁ hx₂
        have hfst := congrArg Prod.fst heq
        have hsnd := congrArg Prod.snd heq
        cases x₁ with | mk a₁ b₁ =>
        cases x₂ with | mk a₂ b₂ =>
        simp only at hfst hsnd hx₁ hx₂ ⊢
        subst hfst
        have ha : a₁ = a₂ := by omega
        subst ha
        rfl
      · intro p hp
        simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range] at hp
        refine ⟨⟨p.1 + p.2, p.1⟩, ?_, ?_⟩
        · simp only [Finset.mem_sigma, Finset.mem_range]; omega
        · ext <;> simp
      · intro x hx
        simp only [Finset.mem_sigma, Finset.mem_range] at hx
        have : x.2 + (x.1 - x.2) = x.1 := by omega
        simp [f, this]
    have hfilt :
        ∑ i ∈ Finset.range k, ∑ j ∈ Finset.range k, f i j =
        ∑ p ∈ (Finset.range k ×ˢ Finset.range k).filter (fun p => p.1 + p.2 < k),
          f p.1 p.2 := by
      rw [← Finset.sum_product']
      symm
      apply Finset.sum_subset (Finset.filter_subset _ _)
      intro p hp hnot
      have hge : k ≤ p.1 + p.2 := by
        by_contra hlt
        exact hnot (Finset.mem_filter.mpr ⟨hp, Nat.lt_of_not_ge hlt⟩)
      simp [f, hvanish p.1 p.2 hge]
    rw [hfilt, ← hrhs_eq]
    apply Finset.sum_congr rfl
    intro m _
    apply Finset.sum_congr rfl
    intro i hi
    have hi' : i ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    simp [f, Nat.add_sub_cancel' hi']
  rw [hlhs]
  apply Finset.sum_congr rfl
  intro m _
  rw [← Finset.sum_smul]
  congr 1
  unfold leibnizConv
  simp_rw [div_eq_mul_inv]
  rw [Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro j hj
  have hj' : j ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
  have hch : (Nat.choose m j : ℝ) * (Nat.factorial j : ℝ) * (Nat.factorial (m - j) : ℝ) =
      (Nat.factorial m : ℝ) := by
    exact_mod_cast Nat.choose_mul_factorial_mul_factorial hj'
  have hfj : (Nat.factorial j : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero j)
  have hfmj : (Nat.factorial (m - j) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have hfm : (Nat.factorial m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)
  field_simp [hfj, hfmj, hfm]
  rw [← hch]
  ring

/-- Exact radical-sector regularized exponential identity:
`N * exprel(N) Q = exp(N) Q - Q`. -/
theorem mul_radicalExprel (k : ℕ) (hk : 1 ≤ k) (N Q : A) (hN : N ^ k = 0) :
    N * radicalExprel k N Q = radicalExp k N Q - Q := by
  unfold radicalExprel radicalExp radicalJetEval
  rw [Finset.mul_sum]
  have hshift :
      ∑ j ∈ Finset.range k,
        N * ((1 / ((j + 1 : ℕ) : ℝ) / (Nat.factorial j : ℝ)) • (N ^ j * Q)) =
      ∑ j ∈ Finset.range k,
        (1 / (Nat.factorial (j + 1) : ℝ)) • (N ^ (j + 1) * Q) := by
    apply Finset.sum_congr rfl
    intro j _
    rw [Algebra.mul_smul_comm]
    congr 1
    · rw [Nat.factorial_succ, Nat.cast_mul]
      field_simp
    · simp only [← mul_assoc, ← pow_succ']
  rw [hshift]
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.pos_iff_ne_zero.mp hk)
  rw [Finset.sum_range_succ, pow_succ', show N * N ^ m = N ^ (m + 1) from (pow_succ' N m).symm,
    hN, zero_mul, smul_zero, add_zero]
  rw [Finset.sum_range_succ']
  simp

end RadicalCalculus

section ArithmeticMellinJet

/-- Arithmetic Mellin response kernel `f_{p,m}(z) = exp(m log(p) (z - 1/2))`. -/
def mellinResponse (p : ℝ) (m : ℕ) (z : ℝ) : ℝ :=
  Real.exp ((m : ℝ) * Real.log p * (z - 1 / 2))

theorem hasDerivAt_mellinResponse (p : ℝ) (m : ℕ) (z : ℝ) :
    HasDerivAt (mellinResponse p m) ((m : ℝ) * Real.log p * mellinResponse p m z) z := by
  unfold mellinResponse
  have hlin : HasDerivAt (fun w : ℝ => (m : ℝ) * Real.log p * (w - 1 / 2))
      ((m : ℝ) * Real.log p) z := by
    simpa using ((hasDerivAt_id z).sub_const (1 / 2 : ℝ)).const_mul ((m : ℝ) * Real.log p)
  simpa [mul_comm] using hlin.exp

/-- Exact higher derivative formula for the arithmetic Mellin response kernel:
`f_{p,m}^(j)(ρ) = (m log p)^j * f_{p,m}(ρ)`. -/
theorem iteratedDeriv_mellinResponse (p : ℝ) (m : ℕ) :
    ∀ (j : ℕ) (ρ : ℝ),
      iteratedDeriv j (mellinResponse p m) ρ =
        ((m : ℝ) * Real.log p) ^ j * mellinResponse p m ρ
  | 0, ρ => by simp
  | j + 1, ρ => by
    rw [iteratedDeriv_succ]
    have hfun : iteratedDeriv j (mellinResponse p m) =
        fun z => ((m : ℝ) * Real.log p) ^ j * mellinResponse p m z :=
      funext (iteratedDeriv_mellinResponse p m j)
    rw [hfun]
    have hd := (hasDerivAt_mellinResponse p m ρ).const_mul (((m : ℝ) * Real.log p) ^ j)
    rw [hd.deriv]
    ring

/-- Radical jet evaluation of the arithmetic Mellin response equals its scalar
value times the radical exponential `exp((m log p) N) Q`. -/
theorem mellinResponse_radicalJet {A : Type*} [Ring A] [Algebra ℝ A]
    (p : ℝ) (m k : ℕ) (ρ : ℝ) (N Q : A) :
    radicalJetEval (fun j => iteratedDeriv j (mellinResponse p m) ρ) k N Q =
      mellinResponse p m ρ • radicalExp k (((m : ℝ) * Real.log p) • N) Q := by
  dsimp only [radicalJetEval, radicalExp]
  rw [Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro j _
  rw [iteratedDeriv_mellinResponse, smul_pow, Algebra.smul_mul_assoc,
    smul_smul, smul_smul]
  congr 1
  ring

end ArithmeticMellinJet

end InfoGeometry.Canonical.DrazinPolarizedFunctionalCalculus
