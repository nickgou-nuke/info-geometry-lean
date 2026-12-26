/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Complex.Basic
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import InfoGeometry.Canonical.ChiralHodgeDiracDrazinBridge

set_option autoImplicit false

namespace InfoGeometry.Physics.ExceptionalPointChiralCavity

open Matrix Finset BigOperators

noncomputable section

section HatanoNelsonChain

/-- Sublattice chirality operator `Γ_{ii} = (-1)^i` on a `k`-site bipartite chain. -/
def chainChirality (k : ℕ) : Matrix (Fin k) (Fin k) ℂ :=
  Matrix.diagonal fun i : Fin k => (-1 : ℂ) ^ (i : ℕ)

/-- Forward hopping `d` from even sites `2m → 2m + 1` (at the exceptional point `t_L = 0, t_R = 1`). -/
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
      rcases h1 with ⟨hl_even, _⟩
      rcases h2 with ⟨hj_even, hlj⟩
      have : Odd (l : ℕ) := by rw [hlj]; exact hj_even.add_odd odd_one
      exact (Nat.not_odd_iff_even.mpr hl_even) this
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
      rcases h1 with ⟨hl_odd, _⟩
      rcases h2 with ⟨hj_odd, hlj⟩
      have : Even (l : ℕ) := by rw [hlj]; exact hj_odd.add_odd odd_one
      exact (Nat.not_even_iff_odd.mpr hl_odd) this
    · simp [h2]
  · simp [h1]

theorem chainChirality_sq (k : ℕ) : chainChirality k * chainChirality k = 1 := by
  ext i j
  simp only [chainChirality, Matrix.mul_apply, Matrix.diagonal_apply, Matrix.one_apply]
  by_cases hij : i = j
  · subst hij
    rw [Finset.sum_eq_single i]
    · simp [← pow_add, ← two_mul, pow_mul]
    · intro l _ hli; simp [hli]
    · intro hi; exact False.elim (hi (Finset.mem_univ i))
  · rw [Finset.sum_eq_zero]
    · simp [hij]
    · intro l _
      by_cases hil : i = l
      · subst hil; simp [hij]
      · simp [hil]

/-- Chiral anticommutation `Γ * d = -d * Γ`. -/
theorem chainChirality_anticomm_even (k : ℕ) :
    chainChirality k * hnEvenForward k = -hnEvenForward k * chainChirality k := by
  ext i j
  simp only [chainChirality, hnEvenForward, Matrix.mul_apply, Matrix.diagonal_apply,
    Matrix.of_apply, Matrix.neg_apply]
  rw [Finset.sum_eq_single i, Finset.sum_eq_single j]
  · by_cases h : Even (j : ℕ) ∧ (i : ℕ) = (j : ℕ) + 1
    · rcases h with ⟨he, hij⟩
      simp [he, hij, pow_succ']
    · simp [h]
  · intro l _ hlj; simp [hlj]
  · intro hj; exact False.elim (hj (Finset.mem_univ j))
  · intro l _ hli; simp [Ne.symm hli]
  · intro hi; exact False.elim (hi (Finset.mem_univ i))

/-- Chiral anticommutation `Γ * δ = -δ * Γ`. -/
theorem chainChirality_anticomm_odd (k : ℕ) :
    chainChirality k * hnOddForward k = -hnOddForward k * chainChirality k := by
  ext i j
  simp only [chainChirality, hnOddForward, Matrix.mul_apply, Matrix.diagonal_apply,
    Matrix.of_apply, Matrix.neg_apply]
  rw [Finset.sum_eq_single i, Finset.sum_eq_single j]
  · by_cases h : Odd (j : ℕ) ∧ (i : ℕ) = (j : ℕ) + 1
    · rcases h with ⟨ho, hij⟩
      simp [ho, hij, pow_succ']
    · simp [h]
  · intro l _ hlj; simp [hlj]
  · intro hj; exact False.elim (hj (Finset.mem_univ j))
  · intro l _ hli; simp [Ne.symm hli]
  · intro hi; exact False.elim (hi (Finset.mem_univ i))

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
      · simp [l₀, ih, Nat.add_assoc]
      · intro l _ hll₀
        have hne : (l : ℕ) ≠ (j : ℕ) + m := fun h => hll₀ (Fin.ext h)
        simp [hne]
      · intro hmem; exact False.elim (hmem (Finset.mem_univ l₀))
    · have hge : k ≤ (j : ℕ) + m := Nat.le_of_not_lt hbound
      have hfalse : ¬((i : ℕ) = (j : ℕ) + (m + 1)) := by omega
      simp only [hfalse, ↓reduceIte]
      refine Finset.sum_eq_zero fun l _ => ?_
      have hne : (l : ℕ) ≠ (j : ℕ) + m := by omega
      simp [hne]

/-- **Order-`k` Jordan Nilpotency (`D_EP^k = 0`):**
At the exceptional point, `D_EP` has Drazin index `k` (`P = 0`, `Q = I_k`, `N = D_EP`). -/
theorem hnDiracEP_pow_k_zero (k : ℕ) : hnDiracEP k ^ k = 0 := by
  ext i j
  rw [hnDiracEP_pow_apply]
  have : ¬((i : ℕ) = (j : ℕ) + k) := by omega
  simp [this]

/-- **Order-`k` Non-Degeneracy (`(D_EP^(k-1))_{k-1, 0} = 1 ≠ 0` for `k ≥ 1`):**
Certifies that the Drazin index is *strictly* `k` (maximal Jordan block). -/
theorem hnDiracEP_pow_pred_corner (k : ℕ) (hk : 1 ≤ k) :
    (hnDiracEP k ^ (k - 1)) ⟨k - 1, Nat.sub_lt hk Nat.zero_lt_one⟩ ⟨0, hk⟩ = 1 := by
  simp only [hnDiracEP_pow_apply, Fin.val_mk, Nat.zero_add, ↓reduceIte]

/-- **Topological Sublattice Index of the EP`_k` Cavity:**
`Tr(Γ Q) = Tr(Γ) = ∑_{i < k} (-1)^i ∈ {0, 1}` (0 for even `k`, 1 for odd `k`). -/
theorem hn_chiral_index_eq (k : ℕ) :
    Matrix.trace (chainChirality k) = ∑ i : Fin k, (-1 : ℂ) ^ (i : ℕ) := by
  unfold chainChirality Matrix.trace
  simp [Matrix.diag]

theorem hn_chiral_index_even (m : ℕ) :
    Matrix.trace (chainChirality (2 * m)) = 0 := by
  induction m with
  | zero => simp [chainChirality, Matrix.trace]
  | succ m ih =>
    rw [hn_chiral_index_eq] at ih ⊢
    have h2m : 2 * (m + 1) = (2 * m + 1) + 1 := by omega
    rw [h2m, Fin.sum_univ_castSucc, Fin.sum_univ_castSucc]
    have hprev : ∑ x : Fin (2 * m), (-1 : ℂ) ^ (x : ℕ) = 0 := ih
    simp only [Fin.val_castSucc, Fin.val_last] at hprev ⊢
    rw [hprev]
    have h1 : (-1 : ℂ) ^ (2 * m) = 1 := by rw [pow_mul]; norm_num
    have h2 : (-1 : ℂ) ^ (2 * m + 1) = -1 := by rw [pow_succ', h1]; norm_num
    rw [h1, h2]
    norm_num

theorem hn_chiral_index_odd (m : ℕ) :
    Matrix.trace (chainChirality (2 * m + 1)) = 1 := by
  rw [hn_chiral_index_eq, Fin.sum_univ_castSucc]
  have heven : ∑ x : Fin (2 * m), (-1 : ℂ) ^ (x : ℕ) = 0 := by
    simpa [hn_chiral_index_eq] using hn_chiral_index_even m
  simp only [Fin.val_castSucc, Fin.val_last, heven, zero_add]
  rw [pow_mul]; norm_num

theorem hn_noncomm_witness :
    ∃ A B : Matrix (Fin 3) (Fin 3) ℂ, A * B ≠ B * A := by
  refine ⟨hnEvenForward 3, hnOddForward 3, ?_⟩
  intro h
  have hh := congrArg (fun M : Matrix (Fin 3) (Fin 3) ℂ => M 2 0) h
  norm_num [hnEvenForward, hnOddForward, Matrix.mul_apply, Fin.sum_univ_three] at hh

end HatanoNelsonChain

section LivsicAndWignerSmithEP

/-- **Order-`k` Exceptional-Point Livšic S-Matrix:**
Coupling the `k × k` Jordan block `D_EP` across its end-to-end channel
`⟨e_{k-1}, (λI - D_EP)⁻¹ e_0⟩ = λ^{-k}` yields the exact scattering function
`S_{EP_k}(λ) = (λ^k - i γ) / (λ^k + i γ)`. -/
def epLivsicSMatrix (k : ℕ) (γ : ℝ) (lam : ℝ) : ℂ :=
  ((lam : ℂ) ^ k - Complex.I * (γ : ℂ)) / ((lam : ℂ) ^ k + Complex.I * (γ : ℂ))

/-- **Birman–Krein Unitarity (`|S_{EP_k}(λ)| = 1`):**
For all real energies `λ ∈ ℝ` and coupling `γ ∈ ℝ`, `S_{EP_k}(λ)` lies on the unit circle. -/
theorem epLivsicSMatrix_norm_eq_one (k : ℕ) (γ : ℝ) (hγ : γ ≠ 0) (lam : ℝ) :
    ‖epLivsicSMatrix k γ lam‖ = 1 := by
  unfold epLivsicSMatrix
  have hconj : starRingEnd ℂ ((lam : ℂ) ^ k + Complex.I * (γ : ℂ)) =
      (lam : ℂ) ^ k - Complex.I * (γ : ℂ) := by
    simp [sub_eq_add_neg]
  have hden_ne : (lam : ℂ) ^ k + Complex.I * (γ : ℂ) ≠ 0 := by
    intro h
    have him := congr_arg Complex.im h
    simp [← Complex.ofReal_pow] at him
    exact hγ him
  rw [norm_div, ← hconj, Complex.norm_conj, div_self (norm_ne_zero_iff.mpr hden_ne)]

/-- **Wigner–Smith Time Delay for an Order-`k` Exceptional Point:**
`Q_WS(λ) = -i S(λ)⁻¹ (dS/dλ)(λ) = 2 k γ λ^{k-1} / (λ^{2k} + γ²)`. -/
def epWignerSmithDelay (k : ℕ) (γ lam : ℝ) : ℝ :=
  (2 * (k : ℝ) * γ * lam ^ (k - 1)) / (lam ^ (2 * k) + γ ^ 2)

/-- Exact complex derivative identity linking `epLivsicSMatrix` to `epWignerSmithDelay`:
`-I * (S(λ))⁻¹ * deriv (epLivsicSMatrix k γ) λ = epWignerSmithDelay k γ lam`. -/
theorem ep_wignerSmith_eq_neg_I_mul_inv_mul_deriv
    (k : ℕ) (γ : ℝ) (hγ : γ ≠ 0) (lam : ℝ) :
    -Complex.I * (epLivsicSMatrix k γ lam)⁻¹ * deriv (epLivsicSMatrix k γ) lam =
      (epWignerSmithDelay k γ lam : ℂ) := by
  let num : ℝ → ℂ := fun x => (x : ℂ) ^ k - Complex.I * (γ : ℂ)
  let den : ℝ → ℂ := fun x => (x : ℂ) ^ k + Complex.I * (γ : ℂ)
  have hden_ne : ∀ x : ℝ, den x ≠ 0 := by
    intro x h
    have him := congr_arg Complex.im h
    simp [den, ← Complex.ofReal_pow] at him
    exact hγ him
  have hnum_ne : num lam ≠ 0 := by
    intro h
    have him := congr_arg Complex.im h
    simp [num, ← Complex.ofReal_pow] at him
    exact hγ him
  have h_ofReal : HasDerivAt (fun x : ℝ => (x : ℂ)) 1 lam :=
    (Complex.ofRealCLM.hasFDerivAt).comp_hasDerivAt lam (hasDerivAt_id' lam)
  have hpow : HasDerivAt (fun x : ℝ => (x : ℂ) ^ k) ((k : ℂ) * (lam : ℂ) ^ (k - 1)) lam := by
    convert h_ofReal.pow k using 1
    simp
  have hnum_d : HasDerivAt num ((k : ℂ) * (lam : ℂ) ^ (k - 1)) lam := by
    simpa [num] using hpow.sub_const (Complex.I * (γ : ℂ))
  have hden_d : HasDerivAt den ((k : ℂ) * (lam : ℂ) ^ (k - 1)) lam := by
    simpa [den] using hpow.add_const (Complex.I * (γ : ℂ))
  have hS_d : HasDerivAt (epLivsicSMatrix k γ)
      (((k : ℂ) * (lam : ℂ) ^ (k - 1) * den lam - num lam * ((k : ℂ) * (lam : ℂ) ^ (k - 1))) /
        den lam ^ 2) lam :=
    hnum_d.div hden_d (hden_ne lam)
  rw [hS_d.deriv]
  have hS_val : epLivsicSMatrix k γ lam = num lam / den lam := rfl
  rw [hS_val, inv_div]
  have hprod : num lam * den lam = ((lam ^ (2 * k) + γ ^ 2 : ℝ) : ℂ) := by
    dsimp [num, den]
    have hI2 : Complex.I ^ 2 = -1 := Complex.I_sq
    calc
      ((lam : ℂ) ^ k - Complex.I * (γ : ℂ)) * ((lam : ℂ) ^ k + Complex.I * (γ : ℂ))
          = ((lam : ℂ) ^ k) ^ 2 - Complex.I ^ 2 * (γ : ℂ) ^ 2 := by ring
      _ = (lam : ℂ) ^ (2 * k) + (γ : ℂ) ^ 2 := by rw [← pow_mul, mul_comm k 2, hI2]; ring
      _ = ((lam ^ (2 * k) + γ ^ 2 : ℝ) : ℂ) := by push_cast; ring
  have hprod_ne : ((lam ^ (2 * k) + γ ^ 2 : ℝ) : ℂ) ≠ 0 := by
    rw [← hprod]
    exact mul_ne_zero hnum_ne (hden_ne lam)
  unfold epWignerSmithDelay
  calc
    -Complex.I * (den lam / num lam) *
        (((k : ℂ) * (lam : ℂ) ^ (k - 1) * den lam - num lam * ((k : ℂ) * (lam : ℂ) ^ (k - 1))) /
          den lam ^ 2)
        = (-Complex.I * ((k : ℂ) * (lam : ℂ) ^ (k - 1) * (den lam - num lam))) /
            (num lam * den lam) := by
              field_simp [hnum_ne, hden_ne lam]
    _ = (-Complex.I * ((k : ℂ) * (lam : ℂ) ^ (k - 1) * (2 * Complex.I * (γ : ℂ)))) /
          ((lam ^ (2 * k) + γ ^ 2 : ℝ) : ℂ) := by
            have hdiff : den lam - num lam = 2 * Complex.I * (γ : ℂ) := by
              dsimp [den, num]; ring
            rw [hdiff, hprod]
    _ = ((2 * (k : ℝ) * γ * lam ^ (k - 1) / (lam ^ (2 * k) + γ ^ 2) : ℝ) : ℂ) := by
            have hI2 : Complex.I * Complex.I = -1 := Complex.I_mul_I
            push_cast
            congr 1
            calc
              -Complex.I * ((k : ℂ) * (lam : ℂ) ^ (k - 1) * (2 * Complex.I * (γ : ℂ)))
                  = -(Complex.I * Complex.I) * (2 * (k : ℂ) * (γ : ℂ) * (lam : ℂ) ^ (k - 1)) := by ring
              _ = 2 * (k : ℂ) * (γ : ℂ) * (lam : ℂ) ^ (k - 1) := by rw [hI2]; ring

/-- Anomalous Zero-Energy Delay Dichotomy:
• At `k = 1` (standard Breit–Wigner resonance), `Q_WS(0) = 2 / γ`.
• At an order-`k` Exceptional Point (`k ≥ 2`), `Q_WS(0) = 0` vanishes identically at `λ = 0`. -/
theorem epWignerSmithDelay_zero_dichotomy (γ : ℝ) (hγ : γ ≠ 0) :
    epWignerSmithDelay 1 γ 0 = 2 / γ ∧
      ∀ k : ℕ, 2 ≤ k → epWignerSmithDelay k γ 0 = 0 := by
  refine ⟨?_, ?_⟩
  · unfold epWignerSmithDelay
    simp [pow_two]
    field_simp [hγ]
  · intro k hk
    unfold epWignerSmithDelay
    have hk1 : k - 1 ≠ 0 := by omega
    simp [zero_pow hk1]

end LivsicAndWignerSmithEP

end

end InfoGeometry.Physics.ExceptionalPointChiralCavity
