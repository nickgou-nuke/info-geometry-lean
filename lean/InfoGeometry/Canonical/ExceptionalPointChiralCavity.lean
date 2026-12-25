/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/

import InfoGeometry.Canonical.ChiralHodgeDiracDrazinBridge
import InfoGeometry.Canonical.BirmanKreinWignerSmithDelay
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Complex.Basic
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

set_option autoImplicit false

namespace InfoGeometry.Canonical.ExceptionalPointChiralCavity

open scoped BigOperators Matrix
open InfoGeometry.Canonical.ChiralHodgeDiracDrazinBridge

noncomputable section

/-! ## 0. Scalar Helpers -/

private lemma scalar_neg_one_pow_two_mul (m : ℕ) :
    (-1 : ℂ) ^ (2 * m) = 1 := by
  rw [pow_mul]
  norm_num

private lemma scalar_neg_one_pow_two_mul_add_one (m : ℕ) :
    (-1 : ℂ) ^ (2 * m + 1) = -1 := by
  rw [pow_succ', scalar_neg_one_pow_two_mul]
  norm_num

private lemma scalar_zero_add_one_add_neg_one :
    (0 : ℂ) + 1 + -1 = 0 := by
  norm_num

private lemma scalar_nat_pred_eq_zero_add (k : ℕ) :
    k - 1 = 0 + (k - 1) := by
  omega

private lemma scalar_pow_succ_neg_one_mul (j : ℕ) (c : ℂ) :
    (-1 : ℂ) ^ (j + 1) * c = -(c * (-1 : ℂ) ^ j) := by
  rw [pow_succ']
  ring

private lemma scalar_neg_one_pow_add_self (i : ℕ) :
    (-1 : ℂ) ^ i * (-1 : ℂ) ^ i = 1 := by
  rw [← pow_add, ← two_mul, scalar_neg_one_pow_two_mul]

private lemma scalar_ep_den_ne_zero (k : ℕ) {γ : ℝ} (hγ : γ ≠ 0) (x : ℝ) :
    (x : ℂ) ^ k + Complex.I * (γ : ℂ) ≠ 0 := by
  intro h
  have him := congrArg Complex.im h
  rw [← Complex.ofReal_pow] at him
  simp only [Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.I_re, Complex.I_im,
    Complex.ofReal_re, zero_mul, one_mul, zero_add, Complex.zero_im] at him
  exact hγ him

private lemma scalar_ep_num_ne_zero (k : ℕ) {γ : ℝ} (hγ : γ ≠ 0) (x : ℝ) :
    (x : ℂ) ^ k - Complex.I * (γ : ℂ) ≠ 0 := by
  intro h
  have him := congrArg Complex.im h
  rw [← Complex.ofReal_pow] at him
  simp only [Complex.sub_im, Complex.ofReal_im, Complex.mul_im, Complex.I_re, Complex.I_im,
    Complex.ofReal_re, zero_mul, one_mul, zero_add, zero_sub, Complex.zero_im, neg_eq_zero] at him
  exact hγ him

private lemma scalar_ep_prod (k : ℕ) (γ lam : ℝ) :
    ((lam : ℂ) ^ k - Complex.I * (γ : ℂ)) * ((lam : ℂ) ^ k + Complex.I * (γ : ℂ)) =
      ((lam ^ (2 * k) + γ ^ 2 : ℝ) : ℂ) := by
  calc
    ((lam : ℂ) ^ k - Complex.I * (γ : ℂ)) * ((lam : ℂ) ^ k + Complex.I * (γ : ℂ))
        = ((lam : ℂ) ^ k) ^ 2 - Complex.I ^ 2 * (γ : ℂ) ^ 2 := by ring
    _ = (lam : ℂ) ^ (2 * k) + (γ : ℂ) ^ 2 := by
          rw [← pow_mul, mul_comm k 2, Complex.I_sq]; ring
    _ = ((lam ^ (2 * k) + γ ^ 2 : ℝ) : ℂ) := by push_cast; ring

/-! ## 1. Order-`k` Hatano–Nelson Exceptional-Point Chiral Chain -/

/-- Sublattice chirality operator `Γ_{ii} = (-1)^i` on a `k`-site bipartite chain. -/
def chainChirality (k : ℕ) : Matrix (Fin k) (Fin k) ℂ :=
  Matrix.diagonal fun i : Fin k => (-1 : ℂ) ^ (i : ℕ)

/-- Forward hopping `d` from even sites `2m → 2m + 1` (exceptional point `t_L = 0, t_R = 1`). -/
def hnEvenForward (k : ℕ) : Matrix (Fin k) (Fin k) ℂ :=
  Matrix.of fun i j : Fin k => if Even (j : ℕ) ∧ (i : ℕ) = (j : ℕ) + 1 then 1 else 0

/-- Forward hopping `δ` from odd sites `2m + 1 → 2m + 2`. -/
def hnOddForward (k : ℕ) : Matrix (Fin k) (Fin k) ℂ :=
  Matrix.of fun i j : Fin k => if Odd (j : ℕ) ∧ (i : ℕ) = (j : ℕ) + 1 then 1 else 0

/-- Total Hatano–Nelson exceptional-point Dirac operator `D_EP = d + δ = ∑ E_{j+1, j}`. -/
def hnDiracEP (k : ℕ) : Matrix (Fin k) (Fin k) ℂ :=
  Matrix.of fun i j : Fin k => if (i : ℕ) = (j : ℕ) + 1 then 1 else 0

theorem hnDiracEP_eq_add (k : ℕ) :
    hnDiracEP k = hnEvenForward k + hnOddForward k := by
  ext i j
  simp only [hnDiracEP, hnEvenForward, hnOddForward, Matrix.add_apply, Matrix.of_apply]
  rcases Nat.even_or_odd (j : ℕ) with he | ho
  · have hno : ¬Odd (j : ℕ) := Nat.not_odd_iff_even.mpr he
    simp [he, hno]
  · have hne : ¬Even (j : ℕ) := Nat.not_even_iff_odd.mpr ho
    simp [ho, hne]

/-- `d² = 0` because `d` maps even sites to odd sites, where `d` acts by `0`. -/
theorem hnEvenForward_sq (k : ℕ) : hnEvenForward k * hnEvenForward k = 0 := by
  ext i j
  simp only [hnEvenForward, Matrix.mul_apply, Matrix.of_apply, Matrix.zero_apply]
  refine Finset.sum_eq_zero fun l _ => ?_
  by_cases h1 : Even (l : ℕ) ∧ (i : ℕ) = (l : ℕ) + 1
  · by_cases h2 : Even (j : ℕ) ∧ (l : ℕ) = (j : ℕ) + 1
    · exfalso
      have hodd : Odd (l : ℕ) := by rw [h2.2]; exact h2.1.add_odd odd_one
      exact (Nat.not_odd_iff_even.mpr h1.1) hodd
    · simp [h2]
  · simp [h1]

/-- `δ² = 0` because `δ` maps odd sites to even sites, where `δ` acts by `0`. -/
theorem hnOddForward_sq (k : ℕ) : hnOddForward k * hnOddForward k = 0 := by
  ext i j
  simp only [hnOddForward, Matrix.mul_apply, Matrix.of_apply, Matrix.zero_apply]
  refine Finset.sum_eq_zero fun l _ => ?_
  by_cases h1 : Odd (l : ℕ) ∧ (i : ℕ) = (l : ℕ) + 1
  · by_cases h2 : Odd (j : ℕ) ∧ (l : ℕ) = (j : ℕ) + 1
    · exfalso
      have heven : Even (l : ℕ) := by rw [h2.2]; exact h2.1.add_odd odd_one
      exact (Nat.not_even_iff_odd.mpr h1.1) heven
    · simp [h2]
  · simp [h1]

/-- Chirality involution `Γ² = I_k`. -/
theorem chainChirality_sq (k : ℕ) : chainChirality k * chainChirality k = 1 := by
  ext i j
  simp only [chainChirality, Matrix.mul_apply, Matrix.diagonal_apply, Matrix.one_apply]
  by_cases hij : i = j
  · subst hij
    rw [Finset.sum_eq_single i]
    · simp [scalar_neg_one_pow_add_self]
    · intro l _ hli; simp [hli]
    · intro hi; exact (hi (Finset.mem_univ i)).elim
  · rw [Finset.sum_eq_zero]
    · simp [hij]
    · intro l _
      by_cases hil : i = l
      · subst hil; simp [hij]
      · simp [hil]

/-- Chiral anticommutation `Γ * d = -(d * Γ)`. -/
theorem chainChirality_anticomm_even (k : ℕ) :
    chainChirality k * hnEvenForward k = -(hnEvenForward k * chainChirality k) := by
  ext i j
  simp only [chainChirality, hnEvenForward, Matrix.mul_apply, Matrix.diagonal_apply,
    Matrix.of_apply, Matrix.neg_apply]
  rw [Finset.sum_eq_single i, Finset.sum_eq_single j]
  · by_cases h : Even (j : ℕ) ∧ (i : ℕ) = (j : ℕ) + 1
    · simp only [h, ↓reduceIte]
      simpa using scalar_pow_succ_neg_one_mul (j : ℕ) 1
    · simp [h]
  · intro l _ hlj; simp [hlj]
  · intro hj; exact (hj (Finset.mem_univ j)).elim
  · intro l _ hli; simp [Ne.symm hli]
  · intro hi; exact (hi (Finset.mem_univ i)).elim

/-- Chiral anticommutation `Γ * δ = -(δ * Γ)`. -/
theorem chainChirality_anticomm_odd (k : ℕ) :
    chainChirality k * hnOddForward k = -(hnOddForward k * chainChirality k) := by
  ext i j
  simp only [chainChirality, hnOddForward, Matrix.mul_apply, Matrix.diagonal_apply,
    Matrix.of_apply, Matrix.neg_apply]
  rw [Finset.sum_eq_single i, Finset.sum_eq_single j]
  · by_cases h : Odd (j : ℕ) ∧ (i : ℕ) = (j : ℕ) + 1
    · simp only [h, ↓reduceIte]
      simpa using scalar_pow_succ_neg_one_mul (j : ℕ) 1
    · simp [h]
  · intro l _ hlj; simp [hlj]
  · intro hj; exact (hj (Finset.mem_univ j)).elim
  · intro l _ hli; simp [Ne.symm hli]
  · intro hi; exact (hi (Finset.mem_univ i)).elim

/-- Explicit matrix entries of `(hnDiracEP k)^m`: shifts site `j` to `j + m`. -/
theorem hnDiracEP_pow_apply (k m : ℕ) (i j : Fin k) :
    (hnDiracEP k ^ m) i j = if (i : ℕ) = (j : ℕ) + m then 1 else 0 := by
  induction m generalizing i j with
  | zero =>
    simp only [pow_zero, Matrix.one_apply, Nat.add_zero]
    by_cases hij : i = j
    · subst hij; simp
    · have hne : (i : ℕ) ≠ (j : ℕ) := fun h => hij (Fin.ext h)
      simp [hij, hne]
  | succ m ih =>
    rw [pow_succ', Matrix.mul_apply]
    simp_rw [ih]
    simp only [hnDiracEP, Matrix.of_apply]
    by_cases hbound : (j : ℕ) + m < k
    · let l₀ : Fin k := ⟨(j : ℕ) + m, hbound⟩
      rw [Finset.sum_eq_single l₀]
      · simp [l₀, Nat.add_assoc]
      · intro l _ hll₀
        have hne : (l : ℕ) ≠ (j : ℕ) + m := fun h => hll₀ (Fin.ext h)
        simp [hne]
      · intro hmem; exact (hmem (Finset.mem_univ l₀)).elim
    · have hfalse : ¬((i : ℕ) = (j : ℕ) + (m + 1)) := by omega
      simp only [hfalse, ↓reduceIte]
      refine Finset.sum_eq_zero fun l _ => ?_
      have hne : (l : ℕ) ≠ (j : ℕ) + m := by omega
      simp [hne]

/-- Order-`k` Jordan nilpotency: `D_EP^k = 0`. -/
theorem hnDiracEP_pow_k_zero (k : ℕ) : hnDiracEP k ^ k = 0 := by
  ext i j
  rw [hnDiracEP_pow_apply]
  have hne : ¬((i : ℕ) = (j : ℕ) + k) := by omega
  simp [hne]

/-- Order-`k` non-degeneracy: `(D_EP^(k-1))_{k-1, 0} = 1` for `k ≥ 1`. -/
theorem hnDiracEP_pow_pred_corner (k : ℕ) (hk : 1 ≤ k) :
    (hnDiracEP k ^ (k - 1)) ⟨k - 1, Nat.sub_lt hk Nat.zero_lt_one⟩ ⟨0, hk⟩ = 1 := by
  rw [hnDiracEP_pow_apply]
  exact ite_eq_left (scalar_nat_pred_eq_zero_add k)

/-- Realization of the order-`k` Hatano–Nelson exceptional-point chain as a
    `ChiralHodgeDrazin (Matrix (Fin k) (Fin k) ℂ)` datum (`ΔD = 0`, `P = 0`, `Q = I_k`). -/
def hnChiralHodgeDrazin (k : ℕ) : ChiralHodgeDrazin (Matrix (Fin k) (Fin k) ℂ) where
  d := hnEvenForward k
  δ := hnOddForward k
  Γ := chainChirality k
  d_sq := hnEvenForward_sq k
  delta_sq := hnOddForward_sq k
  gamma_sq := chainChirality_sq k
  gamma_anticomm_d := chainChirality_anticomm_even k
  gamma_anticomm_delta := chainChirality_anticomm_odd k
  ΔD := 0
  k := k
  comm_ΔD := by simp
  drazin_ΔD := by simp
  nilpotent_rad := by
    have hlap :
        hnEvenForward k * hnOddForward k + hnOddForward k * hnEvenForward k =
          hnDiracEP k * hnDiracEP k := by
      rw [hnDiracEP_eq_add, add_mul, mul_add, mul_add, hnEvenForward_sq, hnOddForward_sq,
          zero_add, add_zero]
    rw [mul_zero, sub_zero, mul_one]
    change (hnEvenForward k * hnOddForward k + hnOddForward k * hnEvenForward k) ^ k = 0
    rw [hlap, ← sq, ← pow_mul, mul_comm 2 k, pow_mul,
        hnDiracEP_pow_k_zero, zero_pow (by decide : 2 ≠ 0)]
  comm_gamma_ΔD := by simp
  comm_dirac_ΔD := by simp

/-- Topological sublattice index of the EP`_k` cavity: `Tr(Γ) = ∑_{i < k} (-1)^i`. -/
theorem hn_chiral_index_eq (k : ℕ) :
    Matrix.trace (chainChirality k) = ∑ i : Fin k, (-1 : ℂ) ^ (i : ℕ) := by
  simp [chainChirality, Matrix.trace]

/-- Even-length EP chain has zero sublattice index. -/
theorem hn_chiral_index_even (m : ℕ) :
    Matrix.trace (chainChirality (2 * m)) = 0 := by
  induction m with
  | zero => simp [chainChirality, Matrix.trace]
  | succ m ih =>
    rw [hn_chiral_index_eq] at ih ⊢
    rw [Nat.mul_succ, Fin.sum_univ_castSucc, Fin.sum_univ_castSucc]
    simp only [Fin.val_castSucc, Fin.val_last]
    have hprev : ∑ x : Fin (2 * m), (-1 : ℂ) ^ (x : ℕ) = 0 := ih
    rw [hprev, scalar_neg_one_pow_two_mul m, scalar_neg_one_pow_two_mul_add_one m]
    exact scalar_zero_add_one_add_neg_one

/-- Odd-length EP chain has unit sublattice index. -/
theorem hn_chiral_index_odd (m : ℕ) :
    Matrix.trace (chainChirality (2 * m + 1)) = 1 := by
  rw [hn_chiral_index_eq, Fin.sum_univ_castSucc]
  have heven : ∑ x : Fin (2 * m), (-1 : ℂ) ^ (x : ℕ) = 0 := by
    simpa [hn_chiral_index_eq] using hn_chiral_index_even m
  simp only [Fin.val_castSucc, Fin.val_last, heven, zero_add]
  exact scalar_neg_one_pow_two_mul m

/-- Non-commutativity witness on `Matrix (Fin 3) (Fin 3) ℂ` (`d δ = 0 ≠ E₂₀ = δ d`). -/
theorem hn_mat3_noncomm_witness :
    ∃ A B : Matrix (Fin 3) (Fin 3) ℂ, A * B ≠ B * A := by
  refine ⟨hnEvenForward 3, hnOddForward 3, ?_⟩
  intro h
  have h20 := congrFun (congrFun h 2) 0
  simp [hnEvenForward, hnOddForward, Matrix.mul_apply, Fin.sum_univ_three] at h20

/-! ## 2. Order-`k` Exceptional-Point Livšic S-Matrix & Anomalous Wigner–Smith Delay -/

/-- Order-`k` exceptional-point Livšic scattering function:
    `S_{EP_k}(λ) = (λ^k - i γ) / (λ^k + i γ)`. -/
def epLivsicSMatrix (k : ℕ) (γ lam : ℝ) : ℂ :=
  ((lam : ℂ) ^ k - Complex.I * (γ : ℂ)) / ((lam : ℂ) ^ k + Complex.I * (γ : ℂ))

/-- Birman–Krein unitarity: `‖S_{EP_k}(λ)‖ = 1` for all `λ ∈ ℝ` and nonzero coupling `γ ≠ 0`. -/
theorem epLivsicSMatrix_norm_eq_one (k : ℕ) {γ : ℝ} (hγ : γ ≠ 0) (lam : ℝ) :
    ‖epLivsicSMatrix k γ lam‖ = 1 := by
  unfold epLivsicSMatrix
  have hconj :
      starRingEnd ℂ ((lam : ℂ) ^ k + Complex.I * (γ : ℂ)) =
        (lam : ℂ) ^ k - Complex.I * (γ : ℂ) := by
    simp [sub_eq_add_neg]
  have hden_ne : (lam : ℂ) ^ k + Complex.I * (γ : ℂ) ≠ 0 :=
    scalar_ep_den_ne_zero k hγ lam
  rw [norm_div, ← hconj, Complex.norm_conj, div_self (norm_ne_zero_iff.mpr hden_ne)]

/-- Wigner–Smith time delay for an order-`k` exceptional point:
    `Q_WS(λ) = 2 k γ λ^{k-1} / (λ^{2k} + γ²)`. -/
def epWignerSmithDelay (k : ℕ) (γ lam : ℝ) : ℝ :=
  (2 * (k : ℝ) * γ * lam ^ (k - 1)) / (lam ^ (2 * k) + γ ^ 2)

/-- Exact complex derivative identity linking `epLivsicSMatrix` to `epWignerSmithDelay`:
    `-i S(λ)⁻¹ S'(λ) = Q_WS(λ)`. -/
theorem ep_wignerSmith_eq_neg_I_mul_inv_mul_deriv
    (k : ℕ) {γ : ℝ} (hγ : γ ≠ 0) (lam : ℝ) :
    -Complex.I * (epLivsicSMatrix k γ lam)⁻¹ * deriv (epLivsicSMatrix k γ) lam =
      (epWignerSmithDelay k γ lam : ℂ) := by
  let num : ℝ → ℂ := fun x => (x : ℂ) ^ k - Complex.I * (γ : ℂ)
  let den : ℝ → ℂ := fun x => (x : ℂ) ^ k + Complex.I * (γ : ℂ)
  have hden_ne : den lam ≠ 0 := scalar_ep_den_ne_zero k hγ lam
  have hnum_ne : num lam ≠ 0 := scalar_ep_num_ne_zero k hγ lam
  have hpow : HasDerivAt (fun x : ℝ => (x : ℂ) ^ k) ((k : ℂ) * (lam : ℂ) ^ (k - 1)) lam := by
    have h := (hasDerivAt_pow k lam).ofReal_comp
    convert h using 1 <;> push_cast <;> rfl
  have hnum_d : HasDerivAt num ((k : ℂ) * (lam : ℂ) ^ (k - 1)) lam := by
    simpa [num] using hpow.sub_const (Complex.I * (γ : ℂ))
  have hden_d : HasDerivAt den ((k : ℂ) * (lam : ℂ) ^ (k - 1)) lam := by
    simpa [den] using hpow.add_const (Complex.I * (γ : ℂ))
  have hS_d :
      HasDerivAt (epLivsicSMatrix k γ)
        (((k : ℂ) * (lam : ℂ) ^ (k - 1) * den lam -
            num lam * ((k : ℂ) * (lam : ℂ) ^ (k - 1))) / den lam ^ 2) lam :=
    hnum_d.div hden_d hden_ne
  rw [hS_d.deriv]
  have hS_val : epLivsicSMatrix k γ lam = num lam / den lam := rfl
  rw [hS_val, inv_div]
  have hprod : num lam * den lam = ((lam ^ (2 * k) + γ ^ 2 : ℝ) : ℂ) :=
    scalar_ep_prod k γ lam
  have hdiff : den lam - num lam = 2 * Complex.I * (γ : ℂ) := by
    dsimp only [den, num]
    ring
  unfold epWignerSmithDelay
  push_cast
  calc
    -Complex.I * (den lam / num lam) *
        (((k : ℂ) * (lam : ℂ) ^ (k - 1) * den lam -
            num lam * ((k : ℂ) * (lam : ℂ) ^ (k - 1))) / den lam ^ 2)
        = (-Complex.I * ((k : ℂ) * (lam : ℂ) ^ (k - 1) * (den lam - num lam))) /
            (num lam * den lam) := by
              field_simp [hnum_ne, hden_ne]
    _ = (-Complex.I * ((k : ℂ) * (lam : ℂ) ^ (k - 1) * (2 * Complex.I * (γ : ℂ)))) /
          ((lam ^ (2 * k) + γ ^ 2 : ℝ) : ℂ) := by
            rw [hdiff, hprod]
    _ = (2 * (k : ℂ) * (γ : ℂ) * (lam : ℂ) ^ (k - 1)) /
          ((lam : ℂ) ^ (2 * k) + (γ : ℂ) ^ 2) := by
            push_cast
            congr 1
            calc
              -Complex.I * ((k : ℂ) * (lam : ℂ) ^ (k - 1) * (2 * Complex.I * (γ : ℂ)))
                  = -(Complex.I * Complex.I) * (2 * (k : ℂ) * (γ : ℂ) * (lam : ℂ) ^ (k - 1)) := by
                      ring
              _ = 2 * (k : ℂ) * (γ : ℂ) * (lam : ℂ) ^ (k - 1) := by
                      rw [Complex.I_mul_I]; ring

/-- Anomalous zero-energy delay dichotomy:
    at `k = 1`, `Q_WS(0) = 2 / γ`; for every `k ≥ 2`, `Q_WS(0) = 0`. -/
theorem epWignerSmithDelay_zero_dichotomy {γ : ℝ} (hγ : γ ≠ 0) :
    epWignerSmithDelay 1 γ 0 = 2 / γ ∧
      ∀ k : ℕ, 2 ≤ k → epWignerSmithDelay k γ 0 = 0 := by
  refine ⟨?_, ?_⟩
  · unfold epWignerSmithDelay
    simp only [Nat.cast_one, mul_one, tsub_self, pow_zero, pow_two, mul_zero, zero_add]
    field_simp [hγ]
  · intro k hk
    unfold epWignerSmithDelay
    have hk1 : k - 1 ≠ 0 := by omega
    simp [zero_pow hk1]

/-! ## 3. Certified Non-Commutative `k × k` Jordan Resolvent & Global Non-Normality -/

section NonCommutativeJordanResolventAndNonNormality

private lemma scalar_mul_pow_succ_inv {z : ℂ} (hz : z ≠ 0) (m : ℕ) :
    z * (z ^ (m + 1))⁻¹ = (z ^ m)⁻¹ := by
  rw [pow_succ', mul_inv, ← mul_assoc, mul_inv_cancel₀ hz, one_mul]

/-- Exact finite Neumann resolvent matrix of the `k × k` exceptional-point Jordan block:
    `R(z) = ∑_{m < k} z^{-(m+1)} D_EP^m`. -/
def hnDiracEP_resolventMat (k : ℕ) (z : ℂ) : Matrix (Fin k) (Fin k) ℂ :=
  ∑ m ∈ Finset.range k, (z ^ (m + 1))⁻¹ • hnDiracEP k ^ m

/-- Right two-sided inverse law: `(z I_k - D_EP) R(z) = I_k` for every `k : ℕ` and `z ≠ 0`. -/
theorem hnDiracEP_resolvent_right (k : ℕ) {z : ℂ} (hz : z ≠ 0) :
    (z • (1 : Matrix (Fin k) (Fin k) ℂ) - hnDiracEP k) * hnDiracEP_resolventMat k z = 1 := by
  cases k with
  | zero => exact Subsingleton.elim _ _
  | succ r =>
    unfold hnDiracEP_resolventMat
    rw [sub_mul, Matrix.smul_mul, one_mul, Finset.smul_sum, Finset.mul_sum]
    have h1 :
        (∑ m ∈ Finset.range (r + 1), z • ((z ^ (m + 1))⁻¹ • hnDiracEP (r + 1) ^ m)) =
          ∑ m ∈ Finset.range (r + 1), (z ^ m)⁻¹ • hnDiracEP (r + 1) ^ m := by
      refine Finset.sum_congr rfl fun m _ => ?_
      rw [smul_smul, scalar_mul_pow_succ_inv hz m]
    have h2 :
        (∑ m ∈ Finset.range (r + 1), hnDiracEP (r + 1) * ((z ^ (m + 1))⁻¹ • hnDiracEP (r + 1) ^ m)) =
          ∑ m ∈ Finset.range (r + 1), (z ^ (m + 1))⁻¹ • hnDiracEP (r + 1) ^ (m + 1) := by
      refine Finset.sum_congr rfl fun m _ => ?_
      rw [Matrix.mul_smul, ← pow_succ']
    rw [h1, h2]
    rw [Finset.sum_range_succ' (fun m => (z ^ m)⁻¹ • hnDiracEP (r + 1) ^ m) r]
    rw [Finset.sum_range_succ (fun m => (z ^ (m + 1))⁻¹ • hnDiracEP (r + 1) ^ (m + 1)) r]
    rw [hnDiracEP_pow_k_zero (r + 1), smul_zero, add_zero, pow_zero, inv_one, one_smul,
        pow_zero, add_sub_cancel_left]

/-- Left two-sided inverse law: `R(z) (z I_k - D_EP) = I_k` for every `k : ℕ` and `z ≠ 0`. -/
theorem hnDiracEP_resolvent_left (k : ℕ) {z : ℂ} (hz : z ≠ 0) :
    hnDiracEP_resolventMat k z * (z • (1 : Matrix (Fin k) (Fin k) ℂ) - hnDiracEP k) = 1 := by
  cases k with
  | zero => exact Subsingleton.elim _ _
  | succ r =>
    unfold hnDiracEP_resolventMat
    rw [mul_sub, Matrix.mul_smul, mul_one, Finset.smul_sum, Finset.sum_mul]
    have h1 :
        (∑ m ∈ Finset.range (r + 1), z • ((z ^ (m + 1))⁻¹ • hnDiracEP (r + 1) ^ m)) =
          ∑ m ∈ Finset.range (r + 1), (z ^ m)⁻¹ • hnDiracEP (r + 1) ^ m := by
      refine Finset.sum_congr rfl fun m _ => ?_
      rw [smul_smul, scalar_mul_pow_succ_inv hz m]
    have h2 :
        (∑ m ∈ Finset.range (r + 1), ((z ^ (m + 1))⁻¹ • hnDiracEP (r + 1) ^ m) * hnDiracEP (r + 1)) =
          ∑ m ∈ Finset.range (r + 1), (z ^ (m + 1))⁻¹ • hnDiracEP (r + 1) ^ (m + 1) := by
      refine Finset.sum_congr rfl fun m _ => ?_
      rw [Matrix.smul_mul, ← pow_succ]
    rw [h1, h2]
    rw [Finset.sum_range_succ' (fun m => (z ^ m)⁻¹ • hnDiracEP (r + 1) ^ m) r]
    rw [Finset.sum_range_succ (fun m => (z ^ (m + 1))⁻¹ • hnDiracEP (r + 1) ^ (m + 1)) r]
    rw [hnDiracEP_pow_k_zero (r + 1), smul_zero, add_zero, pow_zero, inv_one, one_smul,
        pow_zero, add_sub_cancel_left]

/-- Certified two-sided matrix resolvent `InverseCertificate (pencil (hnDiracEP k) z)`. -/
def hnDiracEP_resolventCert (k : ℕ) {z : ℂ} (hz : z ≠ 0) :
    GradedSpectralResolvent.InverseCertificate
      (GradedSpectralResolvent.pencil (hnDiracEP k) z) where
  inverse := hnDiracEP_resolventMat k z
  left := hnDiracEP_resolvent_left k hz
  right := hnDiracEP_resolvent_right k hz

/-- Explicit lower-triangular Toeplitz entries of the `k × k` Jordan resolvent matrix:
    `R(z)_{i, j} = z^{-(i - j + 1)}` for `j ≤ i`, and `0` otherwise. -/
theorem hnDiracEP_resolventMat_apply (k : ℕ) (z : ℂ) (i j : Fin k) :
    hnDiracEP_resolventMat k z i j =
      if (j : ℕ) ≤ (i : ℕ) then (z ^ ((i : ℕ) - (j : ℕ) + 1))⁻¹ else 0 := by
  unfold hnDiracEP_resolventMat
  simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, hnDiracEP_pow_apply]
  by_cases hle : (j : ℕ) ≤ (i : ℕ)
  · simp only [hle, ↓reduceIte]
    have hmem : (i : ℕ) - (j : ℕ) ∈ Finset.range k := Finset.mem_range.mpr (by omega)
    rw [Finset.sum_eq_single ((i : ℕ) - (j : ℕ))]
    · have heq : (i : ℕ) = (j : ℕ) + ((i : ℕ) - (j : ℕ)) := by omega
      rw [ite_eq_left heq, mul_one]
    · intro m _ hm
      have hne : (i : ℕ) ≠ (j : ℕ) + m := by omega
      simp only [hne, ↓reduceIte, mul_zero]
    · intro hnot; exact (hnot hmem).elim
  · simp only [hle, ↓reduceIte]
    refine Finset.sum_eq_zero fun m _ => ?_
    have hne : (i : ℕ) ≠ (j : ℕ) + m := by omega
    simp only [hne, ↓reduceIte, mul_zero]

/-- Exact order-`k` exceptional-point pole derived directly from the certified `k × k`
    non-commutative matrix resolvent: `(R(z))_{k-1, 0} = z^{-k}`. -/
theorem hnDiracEP_resolvent_corner (k : ℕ) (hk : 1 ≤ k) {z : ℂ} (hz : z ≠ 0) :
    (hnDiracEP_resolventCert k hz).inverse ⟨k - 1, Nat.sub_lt hk Nat.zero_lt_one⟩ ⟨0, hk⟩ =
      (z ^ k)⁻¹ := by
  change hnDiracEP_resolventMat k z ⟨k - 1, Nat.sub_lt hk Nat.zero_lt_one⟩ ⟨0, hk⟩ = (z ^ k)⁻¹
  rw [hnDiracEP_resolventMat_apply]
  have hle : (0 : ℕ) ≤ k - 1 := Nat.zero_le _
  have hexp : k - 1 - 0 + 1 = k := by omega
  simp only [hle, ↓reduceIte, hexp]

/-- Global non-normality of the Hatano–Nelson exceptional-point Dirac operator for ALL `k ≥ 2`:
    `D_EP * D_EPᴴ ≠ D_EPᴴ * D_EP`. -/
theorem hnDiracEP_nonnormal {k : ℕ} (hk : 2 ≤ k) :
    hnDiracEP k * (hnDiracEP k)ᴴ ≠ (hnDiracEP k)ᴴ * hnDiracEP k := by
  intro h
  let i0 : Fin k := ⟨0, by omega⟩
  let i1 : Fin k := ⟨1, by omega⟩
  have h00 := congrFun (congrFun h i0) i0
  have hlhs : (hnDiracEP k * (hnDiracEP k)ᴴ) i0 i0 = 0 := by
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, hnDiracEP, Matrix.of_apply]
    refine Finset.sum_eq_zero fun l _ => ?_
    have hne : (0 : ℕ) ≠ (l : ℕ) + 1 := by omega
    simp only [i0, hne, ↓reduceIte, zero_mul]
  have hrhs : ((hnDiracEP k)ᴴ * hnDiracEP k) i0 i0 = 1 := by
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, hnDiracEP, Matrix.of_apply]
    rw [Finset.sum_eq_single i1]
    · simp only [i0, i1, Nat.zero_add, ↓reduceIte, star_one, mul_one]
    · intro l _ hl
      have hne : (l : ℕ) ≠ 0 + 1 := by
        intro heq
        exact hl (Fin.ext (by simpa [i1] using heq))
      simp only [i0, hne, ↓reduceIte, mul_zero]
    · intro hnot; exact (hnot (Finset.mem_univ i1)).elim
  rw [hlhs, hrhs] at h00
  exact zero_ne_one h00

end NonCommutativeJordanResolventAndNonNormality

end

end InfoGeometry.Canonical.ExceptionalPointChiralCavity
