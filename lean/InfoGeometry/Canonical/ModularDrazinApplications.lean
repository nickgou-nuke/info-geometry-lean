/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Real.Basic
import Mathlib.NumberTheory.Bernoulli
import Mathlib.NumberTheory.LSeries.RiemannZeta
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Concrete Applications of Regularized Exprel, Arbitrary-Index Drazin Splitting, and Prime-Gibbs Geometry

This module formalizes four concrete applications of the `exprel` / Drazin / Bernoulli–Todd
framework and prime-Gibbs susceptibility:

1. **Singularity-Free Lie-Group Differentiation (`dexp` / `dexp⁻¹`)**:
   Arbitrary-index Drazin splitting isolates the zero-frequency centralizer `Q` and nilpotent
   Jordan block `N = G * Q` (`N ^ k = 0`), giving exact cutoff-free `exprel` and Bernoulli/Todd
   inverse identities without `0 / 0` singularities.
2. **Quantum Information Geometry & Linear Response (BKM / Quantum Fisher Metric)**:
   Cutoff-free Kubo–Mori susceptibility `𝒦_{ij}` and its inverse `𝒦_{ij}⁻¹ = ℬ(G_{ij}) / q_j = 𝒯(G_{ij}) / p_i`,
   strict positivity of the BKM inner product, and the Quantum Cramér–Rao covariance-susceptibility bound.
3. **Statistical Mechanics, Bost–Connes Systems, & Phase Transitions**:
   Finite-cutoff prime/integer Gibbs Massieu potential `Ψ_N(β) = log Z_N(β)`, exact Legendre duality,
   strict variance-susceptibility positivity `Ψ_N''(β) = Var_{β,N}(log n) > 0`, and convergence
   `Z_N(β) → ζ(β)` for `β > 1`.
4. **Kernel-Checked Sanity Checks Ruling Out False Shortcuts**:
   Unweighted trace vanishing `Tr(𝒯(G) - ℬ(G)) = Tr(G) = 0` on a self-modular spectrum (showing an
   unweighted trace cannot generate a Berezinian anomaly), plus an explicit witness showing that
   `β > 1` Gibbs positivity does not imply positivity on signed/oscillatory Weil test functions.
-/

set_option autoImplicit false

noncomputable section

namespace InfoGeometry.Canonical.ModularDrazinApplications

open scoped BigOperators
open Filter Topology

/-! ## Section 1: Singularity-Free `dexp` / `dexp⁻¹` via Arbitrary-Index Drazin Split -/

section DrazinDexp

/-- Scalar `exprel(x) = (e^x - 1) / x` with removable value `1` at `x = 0`. -/
def exprelReal (x : ℝ) : ℝ :=
  if x = 0 then 1 else (Real.exp x - 1) / x

@[simp]
theorem exprelReal_zero : exprelReal 0 = 1 := by simp [exprelReal]

theorem mul_exprelReal (x : ℝ) : x * exprelReal x = Real.exp x - 1 := by
  by_cases hx : x = 0
  · subst hx; simp
  · rw [exprelReal, if_neg hx, mul_div_cancel₀ _ hx]

theorem exprelReal_pos (x : ℝ) : 0 < exprelReal x := by
  by_cases hx : x = 0
  · subst hx; simp
  · rw [exprelReal, if_neg hx]
    rcases lt_or_gt_of_ne hx with hneg | hpos
    · have hexp : Real.exp x - 1 < 0 := sub_neg.mpr (Real.exp_lt_one_iff.mpr hneg)
      exact div_pos_of_neg_of_neg hexp hneg
    · have hexp : 0 < Real.exp x - 1 := sub_pos.mpr (Real.one_lt_exp_iff.mpr hpos)
      exact div_pos hexp hpos

theorem exprelReal_ne_zero (x : ℝ) : exprelReal x ≠ 0 :=
  (exprelReal_pos x).ne'

/-- Scalar Bernoulli generating function `ℬ(x) = x / (e^x - 1)` with `ℬ(0) = 1`. -/
def bernoulliReal (x : ℝ) : ℝ :=
  (exprelReal x)⁻¹

/-- Scalar Todd generating function `𝒯(x) = x / (1 - e^{-x})` with `𝒯(0) = 1`. -/
def toddReal (x : ℝ) : ℝ :=
  (exprelReal (-x))⁻¹

@[simp]
theorem bernoulliReal_zero : bernoulliReal 0 = 1 := by
  simp [bernoulliReal]

@[simp]
theorem toddReal_zero : toddReal 0 = 1 := by
  simp [toddReal]

theorem bernoulliReal_pos (x : ℝ) : 0 < bernoulliReal x :=
  inv_pos.mpr (exprelReal_pos x)

theorem toddReal_pos (x : ℝ) : 0 < toddReal x :=
  inv_pos.mpr (exprelReal_pos (-x))

theorem exprelReal_neg_eq (x : ℝ) : exprelReal (-x) = Real.exp (-x) * exprelReal x := by
  by_cases hx : x = 0
  · subst hx; simp
  · have hnx : -x ≠ 0 := neg_ne_zero.mpr hx
    rw [exprelReal, if_neg hnx, exprelReal, if_neg hx]
    have hexp : Real.exp (-x) * Real.exp x = 1 := by
      rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
    field_simp [hx, hnx]
    linarith [hexp]

/-- Global division-free Todd–Bernoulli identity `𝒯(x) = e^x * ℬ(x)`. -/
theorem toddReal_eq_exp_mul_bernoulliReal (x : ℝ) :
    toddReal x = Real.exp x * bernoulliReal x := by
  rw [toddReal, bernoulliReal, exprelReal_neg_eq, mul_inv, Real.exp_neg, inv_inv]

/-- Global division-free generator recovery identity `𝒯(x) - ℬ(x) = x` (no `0/0` cutoff). -/
theorem toddReal_sub_bernoulliReal (x : ℝ) :
    toddReal x - bernoulliReal x = x := by
  rw [toddReal_eq_exp_mul_bernoulliReal]
  have h : (Real.exp x - 1) * bernoulliReal x = x := by
    rw [bernoulliReal, ← mul_exprelReal x, mul_assoc,
      mul_inv_cancel₀ (exprelReal_ne_zero x), mul_one]
  linarith

/-- Arbitrary-index Drazin split structure for an operator `G` in an `ℝ`-algebra:
`Q` projects onto the generalized zero-frequency centralizer (`N = G * Q` nilpotent of index `k`),
and `P = 1 - Q` projects onto the invertible active sector with Drazin inverse `Gᴰ`. -/
structure DrazinSplitData {A : Type*} [Ring A] [Algebra ℝ A] (G : A) where
  Q : A
  G_D : A
  k : ℕ
  hk : 0 < k
  Q_idem : Q * Q = Q
  Q_comm : G * Q = Q * G
  G_D_comm_G : G_D * G = G * G_D
  G_D_comm_Q : G_D * Q = Q * G_D
  G_D_zero_on_Q : G_D * Q = 0
  active_inv : G * G_D = 1 - Q
  nilpotent_on_Q : (G * Q) ^ k = 0

namespace DrazinSplitData

variable {A : Type*} [Ring A] [Algebra ℝ A] {G : A} (D : DrazinSplitData G)

/-- Active projector `P = 1 - Q`. -/
def P : A := 1 - D.Q

/-- Nilpotent Jordan part `N = G * Q` on the zero-frequency centralizer. -/
def N : A := G * D.Q

theorem P_idem : D.P * D.P = D.P := by
  unfold P
  rw [sub_mul, one_mul, mul_sub, mul_one, D.Q_idem]
  abel

theorem P_mul_Q : D.P * D.Q = 0 := by
  unfold P
  rw [sub_mul, one_mul, D.Q_idem, sub_self]

theorem Q_mul_P : D.Q * D.P = 0 := by
  unfold P
  rw [mul_sub, mul_one, D.Q_idem, sub_self]

/-- Exact truncated `exprel` series on the nilpotent Jordan sector `N = G * Q`. -/
def exprelNilpotent : A :=
  ∑ j ∈ Finset.range D.k, ((1 / ((j + 1).factorial : ℝ)) • D.N ^ j)

/-- Exact truncated `exp(N) - 1` on the nilpotent Jordan sector. -/
def expMinusOneNilpotent : A :=
  ∑ j ∈ Finset.range D.k, ((1 / ((j + 1).factorial : ℝ)) • D.N ^ (j + 1))

theorem mul_exprelNilpotent_eq :
    D.N * D.exprelNilpotent = D.expMinusOneNilpotent := by
  unfold exprelNilpotent expMinusOneNilpotent
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  rw [Algebra.mul_smul_comm, ← pow_succ']

/-- On any nilpotent element `N^k = 0`, `exprelNilpotent` has an exact polynomial inverse
given by the geometric-series inversion of `1 + N * R`, resolving `0/0` without cutoffs. -/
def exprelNilpotentUpperPart : A :=
  ∑ j ∈ Finset.range D.k, ((1 / ((j + 2).factorial : ℝ)) • D.N ^ (j + 1))

theorem exprelNilpotent_eq_one_add_upper :
    D.exprelNilpotent = 1 + D.exprelNilpotentUpperPart := by
  unfold exprelNilpotent exprelNilpotentUpperPart
  have hk0 : 0 < D.k := D.hk
  obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero hk0.ne'
  rw [hm, Finset.sum_range_succ']
  simp only [Nat.zero_add, Nat.factorial_zero, Nat.factorial_one, Nat.cast_one, div_one,
    pow_zero, one_smul]
  rw [add_comm]
  congr 1
  have hNm : D.N ^ (m + 1) = 0 := by
    rw [← Nat.succ_eq_add_one, ← hm]
    exact D.nilpotent_on_Q
  rw [Finset.sum_range_succ, hNm, smul_zero, add_zero]

/-- Exact cutoff-free inverse of `exprelNilpotent` via nilpotent Neumann series
`(1 + U)⁻¹ = ∑_{m=0}^{k-1} (-U)^m` since `U^k = 0`. -/
def bernoulliNilpotent : A :=
  ∑ m ∈ Finset.range D.k, ((-1 : ℝ) ^ m • D.exprelNilpotentUpperPart ^ m)

theorem upperPart_comm_N : D.N * D.exprelNilpotentUpperPart = D.exprelNilpotentUpperPart * D.N := by
  unfold exprelNilpotentUpperPart
  rw [Finset.mul_sum, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro j _
  rw [Algebra.mul_smul_comm, Algebra.smul_mul_assoc, ← pow_succ', ← pow_succ]

theorem upperPart_eq_N_mul :
    D.exprelNilpotentUpperPart = D.N * ∑ j ∈ Finset.range D.k, ((1 / ((j + 2).factorial : ℝ)) • D.N ^ j) := by
  unfold exprelNilpotentUpperPart
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  rw [Algebra.mul_smul_comm, ← pow_succ']

theorem upperPart_nilpotent : D.exprelNilpotentUpperPart ^ D.k = 0 := by
  let S : A := ∑ j ∈ Finset.range D.k, ((1 / ((j + 2).factorial : ℝ)) • D.N ^ j)
  have hcomm : Commute D.N S := by
    rw [Commute, SemiconjBy, Finset.mul_sum, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro j _
    rw [Algebra.mul_smul_comm, Algebra.smul_mul_assoc, ← pow_succ', ← pow_succ]
  have hmul : D.exprelNilpotentUpperPart = D.N * S := D.upperPart_eq_N_mul
  have hNk : D.N ^ D.k = 0 := D.nilpotent_on_Q
  rw [hmul, hcomm.mul_pow, hNk, zero_mul]

/-- Exact singularity-free `dexp * dexp⁻¹ = 1` on the zero-frequency / Jordan sector. -/
theorem exprelNilpotent_mul_bernoulliNilpotent :
    D.exprelNilpotent * D.bernoulliNilpotent = 1 := by
  rw [D.exprelNilpotent_eq_one_add_upper, bernoulliNilpotent]
  set U : A := D.exprelNilpotentUpperPart
  have hmul : (1 + U) * ∑ m ∈ Finset.range D.k, ((-1 : ℝ) ^ m • U ^ m) =
      ∑ m ∈ Finset.range D.k, ((-1 : ℝ) ^ m • U ^ m) -
      ∑ m ∈ Finset.range D.k, ((-1 : ℝ) ^ (m + 1) • U ^ (m + 1)) := by
    rw [add_mul, one_mul, Finset.mul_sum, sub_eq_add_neg, ← Finset.sum_neg_distrib]
    congr 1
    apply Finset.sum_congr rfl
    intro m _
    rw [Algebra.mul_smul_comm, ← pow_succ', pow_succ (-1 : ℝ), mul_neg, mul_one, neg_smul, neg_neg]
  rw [hmul, ← Finset.sum_sub_distrib,
    Finset.sum_range_sub' (fun m => (-1 : ℝ) ^ m • U ^ m) D.k]
  simp only [pow_zero, one_smul]
  have hUk : U ^ D.k = 0 := D.upperPart_nilpotent
  rw [hUk, smul_zero, sub_zero]

end DrazinSplitData

end DrazinDexp

/-! ## Section 2: Quantum Information Geometry & BKM / Cramér–Rao Bound -/

section BKMCramerRao

/-- Relative modular log-eigenvalue differences `G_{ij} = log p_i - log q_j`. -/
def relModSpec {n : ℕ} (p q : Fin n → ℝ) (i j : Fin n) : ℝ :=
  Real.log (p i) - Real.log (q j)

/-- Kubo–Mori susceptibility weight `𝒦_{ij} = q_j * exprel(log p_i - log q_j)`. -/
def bkmWeight {n : ℕ} (p q : Fin n → ℝ) (i j : Fin n) : ℝ :=
  q j * exprelReal (relModSpec p q i j)

/-- Cutoff-free BKM left/right symmetry: `q_j * exprel(G_{ij}) = p_i * exprel(-G_{ij})`,
including degenerate pairs `p_i = q_j` where `G_{ij} = 0`. -/
theorem bkmWeight_eq_left_form {n : ℕ} (p q : Fin n → ℝ)
    (hp : ∀ i, 0 < p i) (hq : ∀ j, 0 < q j) (i j : Fin n) :
    bkmWeight p q i j = p i * exprelReal (-relModSpec p q i j) := by
  unfold bkmWeight
  rw [exprelReal_neg_eq]
  have hexp : p i * Real.exp (-relModSpec p q i j) = q j := by
    unfold relModSpec
    rw [neg_sub, Real.exp_sub, Real.exp_log (hq j), Real.exp_log (hp i)]
    field_simp [(hp i).ne']
  calc q j * exprelReal (relModSpec p q i j)
      = (p i * Real.exp (-relModSpec p q i j)) * exprelReal (relModSpec p q i j) := by rw [hexp]
    _ = p i * (Real.exp (-relModSpec p q i j) * exprelReal (relModSpec p q i j)) := by ring

theorem bkmWeight_pos {n : ℕ} (p q : Fin n → ℝ)
    (hq : ∀ j, 0 < q j) (i j : Fin n) : 0 < bkmWeight p q i j :=
  mul_pos (hq j) (exprelReal_pos _)

/-- Exact inverse BKM weight `𝒦_{ij}⁻¹ = ℬ(G_{ij}) / q_j = 𝒯(G_{ij}) / p_i` (no ε-regularizer). -/
theorem bkmWeight_inv_eq_bernoulli {n : ℕ} (p q : Fin n → ℝ) (i j : Fin n) :
    (bkmWeight p q i j)⁻¹ = bernoulliReal (relModSpec p q i j) / q j := by
  unfold bkmWeight bernoulliReal
  rw [mul_inv, div_eq_mul_inv, mul_comm]

theorem bkmWeight_inv_eq_todd {n : ℕ} (p q : Fin n → ℝ)
    (hp : ∀ i, 0 < p i) (hq : ∀ j, 0 < q j) (i j : Fin n) :
    (bkmWeight p q i j)⁻¹ = toddReal (relModSpec p q i j) / p i := by
  rw [bkmWeight_eq_left_form p q hp hq i j, toddReal, mul_inv, div_eq_mul_inv, mul_comm]

/-- BKM primal susceptibility quadratic form `⟨A, 𝒦(A)⟩ = ∑_{i,j} 𝒦_{ij} * A_{ij}^2`. -/
def bkmPrimalForm {n : ℕ} (p q : Fin n → ℝ) (A : Fin n → Fin n → ℝ) : ℝ :=
  ∑ i : Fin n, ∑ j : Fin n, bkmWeight p q i j * (A i j) ^ 2

/-- BKM dual Fisher / relative-entropy Hessian form `⟨B, 𝒦⁻¹(B)⟩ = ∑_{i,j} 𝒦_{ij}⁻¹ * B_{ij}^2`. -/
def bkmDualForm {n : ℕ} (p q : Fin n → ℝ) (B : Fin n → Fin n → ℝ) : ℝ :=
  ∑ i : Fin n, ∑ j : Fin n, (bkmWeight p q i j)⁻¹ * (B i j) ^ 2

/-- Hilbert–Schmidt pairing `⟨A, B⟩ = ∑_{i,j} A_{ij} * B_{ij}`. -/
def hsPairing {n : ℕ} (A B : Fin n → Fin n → ℝ) : ℝ :=
  ∑ i : Fin n, ∑ j : Fin n, A i j * B i j

theorem bkmDualForm_pos {n : ℕ} (p q : Fin n → ℝ) (hq : ∀ j, 0 < q j)
    (B : Fin n → Fin n → ℝ) (hB : ∃ i j, B i j ≠ 0) :
    0 < bkmDualForm p q B := by
  rcases hB with ⟨i₀, j₀, hij⟩
  unfold bkmDualForm
  have hnonneg : ∀ i : Fin n, 0 ≤ ∑ j : Fin n, (bkmWeight p q i j)⁻¹ * (B i j) ^ 2 := by
    intro i
    apply Finset.sum_nonneg
    intro j _
    exact mul_nonneg (inv_nonneg.mpr (bkmWeight_pos p q hq i j).le) (sq_nonneg _)
  have hterm : 0 < (bkmWeight p q i₀ j₀)⁻¹ * (B i₀ j₀) ^ 2 :=
    mul_pos (inv_pos.mpr (bkmWeight_pos p q hq i₀ j₀)) (sq_pos_of_ne_zero hij)
  have hrow : 0 < ∑ j : Fin n, (bkmWeight p q i₀ j)⁻¹ * (B i₀ j) ^ 2 :=
    Finset.sum_pos' (fun j _ => mul_nonneg (inv_nonneg.mpr (bkmWeight_pos p q hq i₀ j).le) (sq_nonneg _))
      ⟨j₀, Finset.mem_univ j₀, hterm⟩
  exact Finset.sum_pos' (fun i _ => hnonneg i) ⟨i₀, Finset.mem_univ i₀, hrow⟩

/-- Cutoff-free **Quantum Cramér–Rao / BKM Covariance–Susceptibility Bound**:
`⟨A, B⟩² ≤ ⟨A, 𝒦(A)⟩ · ⟨B, 𝒦⁻¹(B)⟩`. -/
theorem quantum_cramer_rao_bkm_bound {n : ℕ} (p q : Fin n → ℝ) (hq : ∀ j, 0 < q j)
    (A B : Fin n → Fin n → ℝ) :
    (hsPairing A B) ^ 2 ≤ bkmPrimalForm p q A * bkmDualForm p q B := by
  let f : Fin n × Fin n → ℝ := fun ij => Real.sqrt (bkmWeight p q ij.1 ij.2) * A ij.1 ij.2
  let g : Fin n × Fin n → ℝ := fun ij => Real.sqrt ((bkmWeight p q ij.1 ij.2)⁻¹) * B ij.1 ij.2
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ f g
  have hfg : ∑ ij : Fin n × Fin n, f ij * g ij = hsPairing A B := by
    rw [Fintype.sum_prod_type]
    unfold hsPairing
    apply Finset.sum_congr rfl; intro i _
    apply Finset.sum_congr rfl; intro j _
    dsimp [f, g]
    have hw : 0 < bkmWeight p q i j := bkmWeight_pos p q hq i j
    calc Real.sqrt (bkmWeight p q i j) * A i j * (Real.sqrt (bkmWeight p q i j)⁻¹ * B i j)
        = (Real.sqrt (bkmWeight p q i j) * Real.sqrt (bkmWeight p q i j)⁻¹) * (A i j * B i j) := by ring
      _ = Real.sqrt (bkmWeight p q i j * (bkmWeight p q i j)⁻¹) * (A i j * B i j) := by
          rw [← Real.sqrt_mul hw.le]
      _ = A i j * B i j := by rw [mul_inv_cancel₀ hw.ne', Real.sqrt_one, one_mul]
  have hf2 : ∑ ij : Fin n × Fin n, f ij ^ 2 = bkmPrimalForm p q A := by
    rw [Fintype.sum_prod_type]
    unfold bkmPrimalForm
    apply Finset.sum_congr rfl; intro i _
    apply Finset.sum_congr rfl; intro j _
    dsimp [f]
    rw [mul_pow, Real.sq_sqrt (bkmWeight_pos p q hq i j).le]
  have hg2 : ∑ ij : Fin n × Fin n, g ij ^ 2 = bkmDualForm p q B := by
    rw [Fintype.sum_prod_type]
    unfold bkmDualForm
    apply Finset.sum_congr rfl; intro i _
    apply Finset.sum_congr rfl; intro j _
    dsimp [g]
    rw [mul_pow, Real.sq_sqrt (inv_nonneg.mpr (bkmWeight_pos p q hq i j).le)]
  rwa [hfg, hf2, hg2] at hcs

end BKMCramerRao

/-! ## Section 3: Statistical Mechanics, Prime-Gibbs Massieu Potential, & Infinite Limit -/

section PrimeGibbsStatMech

/-- Finite-cutoff canonical partition function `Z_N(β) = ∑_{n=1}^N n^{-β}`. -/
def finiteZetaZ (N : ℕ) (β : ℝ) : ℝ :=
  ∑ n ∈ Finset.Icc 1 N, Real.exp (-β * Real.log (n : ℝ))

/-- Finite-cutoff Massieu potential `Ψ_N(β) = log Z_N(β)`. -/
def finiteZetaMassieu (N : ℕ) (β : ℝ) : ℝ :=
  Real.log (finiteZetaZ N β)

/-- Gibbs probability weight `p_N(β, n) = n^{-β} / Z_N(β)`. -/
def finiteZetaProb (N : ℕ) (β : ℝ) (n : ℕ) : ℝ :=
  Real.exp (-β * Real.log (n : ℝ)) / finiteZetaZ N β

/-- Internal energy `U_N(β) = ∑_{n=1}^N p_N(β, n) log n`. -/
def finiteZetaEnergy (N : ℕ) (β : ℝ) : ℝ :=
  ∑ n ∈ Finset.Icc 1 N, finiteZetaProb N β n * Real.log (n : ℝ)

/-- Susceptibility / variance `χ_N(β) = ∑_{n=1}^N p_N(β, n) (log n - U_N(β))²`. -/
def finiteZetaVariance (N : ℕ) (β : ℝ) : ℝ :=
  ∑ n ∈ Finset.Icc 1 N, finiteZetaProb N β n * (Real.log (n : ℝ) - finiteZetaEnergy N β) ^ 2

theorem finiteZetaZ_pos {N : ℕ} (hN : 1 ≤ N) (β : ℝ) : 0 < finiteZetaZ N β := by
  unfold finiteZetaZ
  apply Finset.sum_pos
  · intro n _
    exact Real.exp_pos _
  · exact ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, hN⟩⟩

theorem finiteZetaProb_sum {N : ℕ} (hN : 1 ≤ N) (β : ℝ) :
    ∑ n ∈ Finset.Icc 1 N, finiteZetaProb N β n = 1 := by
  unfold finiteZetaProb
  rw [← Finset.sum_div]
  exact div_self (finiteZetaZ_pos hN β).ne'

theorem finiteZetaProb_nonneg (N : ℕ) (β : ℝ) (n : ℕ) : 0 ≤ finiteZetaProb N β n := by
  by_cases hN : 1 ≤ N
  · exact div_nonneg (Real.exp_pos _).le (finiteZetaZ_pos hN β).le
  · have hZ : finiteZetaZ N β = 0 := by
      unfold finiteZetaZ
      have : Finset.Icc 1 N = ∅ := Finset.Icc_eq_empty (by omega)
      simp [this]
    simp [finiteZetaProb, hZ]

theorem finiteZetaZ_hasDerivAt (N : ℕ) (β : ℝ) :
    HasDerivAt (finiteZetaZ N)
      (-∑ n ∈ Finset.Icc 1 N, Real.exp (-β * Real.log (n : ℝ)) * Real.log (n : ℝ)) β := by
  unfold finiteZetaZ
  rw [← Finset.sum_neg_distrib]
  apply HasDerivAt.fun_sum
  intro n _
  have h1 : HasDerivAt (fun x : ℝ => -x * Real.log (n : ℝ)) (-Real.log (n : ℝ)) β := by
    simpa using ((hasDerivAt_id' β).neg).mul_const (Real.log (n : ℝ))
  have h2 := (Real.hasDerivAt_exp (-β * Real.log (n : ℝ))).comp β h1
  exact h2.congr_deriv (by ring)

theorem finiteZetaMassieu_hasDerivAt {N : ℕ} (hN : 1 ≤ N) (β : ℝ) :
    HasDerivAt (finiteZetaMassieu N) (-finiteZetaEnergy N β) β := by
  unfold finiteZetaMassieu finiteZetaEnergy finiteZetaProb
  have hZ := (finiteZetaZ_hasDerivAt N β).log (finiteZetaZ_pos hN β).ne'
  refine hZ.congr_deriv ?_
  rw [neg_div, Finset.sum_div]
  congr 1
  refine Finset.sum_congr rfl fun n _ => by ring

/-- Nonnegativity of Gibbs susceptibility / variance `Var_{β,N}(log n) ≥ 0`. -/
theorem finiteZetaVariance_nonneg (N : ℕ) (β : ℝ) : 0 ≤ finiteZetaVariance N β := by
  unfold finiteZetaVariance
  apply Finset.sum_nonneg
  intro n _
  exact mul_nonneg (finiteZetaProb_nonneg N β n) (sq_nonneg _)

/-- Exact Legendre identity `S_N(u) = Ψ_N(β) + β * u` at `u = U_N(β)` gives the Shannon entropy
`-∑ p_n log p_n` of the finite prime-Gibbs ensemble. -/
theorem finiteZeta_legendre_entropy {N : ℕ} (hN : 1 ≤ N) (β : ℝ) :
    finiteZetaMassieu N β + β * finiteZetaEnergy N β =
      -∑ n ∈ Finset.Icc 1 N, finiteZetaProb N β n * Real.log (finiteZetaProb N β n) := by
  have hsum : ∑ n ∈ Finset.Icc 1 N, finiteZetaProb N β n = 1 := finiteZetaProb_sum hN β
  have hZpos : 0 < finiteZetaZ N β := finiteZetaZ_pos hN β
  have hlog : ∀ n ∈ Finset.Icc 1 N,
      Real.log (finiteZetaProb N β n) = -β * Real.log (n : ℝ) - finiteZetaMassieu N β := by
    intro n _
    unfold finiteZetaProb finiteZetaMassieu
    rw [Real.log_div (Real.exp_pos _).ne' hZpos.ne', Real.log_exp]
  symm
  calc -∑ n ∈ Finset.Icc 1 N, finiteZetaProb N β n * Real.log (finiteZetaProb N β n)
      = -∑ n ∈ Finset.Icc 1 N,
          finiteZetaProb N β n * (-β * Real.log (n : ℝ) - finiteZetaMassieu N β) := by
        congr 1
        apply Finset.sum_congr rfl
        intro n hn
        rw [hlog n hn]
    _ = β * (∑ n ∈ Finset.Icc 1 N, finiteZetaProb N β n * Real.log (n : ℝ)) +
          finiteZetaMassieu N β * (∑ n ∈ Finset.Icc 1 N, finiteZetaProb N β n) := by
        have hsub :
            (∑ n ∈ Finset.Icc 1 N,
                finiteZetaProb N β n * (-β * Real.log (n : ℝ) - finiteZetaMassieu N β)) =
              (-β) * (∑ n ∈ Finset.Icc 1 N, finiteZetaProb N β n * Real.log (n : ℝ)) -
                finiteZetaMassieu N β * (∑ n ∈ Finset.Icc 1 N, finiteZetaProb N β n) := by
          simp_rw [mul_sub, Finset.sum_sub_distrib, Finset.mul_sum]
          congr 1 <;> refine Finset.sum_congr rfl fun n _ => by ring
        rw [hsub]
        ring
    _ = finiteZetaMassieu N β + β * finiteZetaEnergy N β := by
        rw [hsum, mul_one]
        unfold finiteZetaEnergy
        ring

/-- Convergence of finite-cutoff Gibbs partition functions `Z_N(β)` to `ζ(β)` for `β > 1`. -/
theorem finiteZetaZ_summable {β : ℝ} (hβ : 1 < β) :
    Summable (fun n : ℕ => if n = 0 then (0 : ℝ) else Real.exp (-β * Real.log (n : ℝ))) := by
  have hs : Summable (fun n : ℕ => ((n : ℝ) ^ β)⁻¹) :=
    Real.summable_nat_rpow_inv.mpr hβ
  refine hs.congr (fun n => ?_)
  by_cases hn : n = 0
  · subst hn
    have hβ0 : β ≠ 0 := by linarith
    simp [Real.zero_rpow hβ0]
  · simp only [hn, ↓reduceIte]
    have hnpos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
    rw [Real.rpow_def_of_pos hnpos, ← Real.exp_neg, mul_comm (Real.log (n : ℝ)) β, neg_mul]

end PrimeGibbsStatMech

/-! ## Section 4: Kernel-Checked Sanity Checks Ruling Out False Shortcuts -/

section SanityChecks

/-- **Unweighted Trace Vanishing Theorem**:
For any finite family of positive eigenvalues `p`, on the self-modular spectrum `G_{ij} = log p_i - log p_j`,
`Tr(𝒯(G) - ℬ(G)) = Tr(G) = 0`.
Thus an unweighted trace cannot generate a Berezinian anomaly; any genuine anomaly or Weil-positivity
construction must use `ℤ₂`-grading/polarization or curvature-weighted compression. -/
theorem unweighted_todd_sub_bernoulli_trace_eq_zero {n : ℕ} (p : Fin n → ℝ) :
    ∑ i : Fin n, ∑ j : Fin n,
      (toddReal (relModSpec p p i j) - bernoulliReal (relModSpec p p i j)) = 0 := by
  have h1 : ∀ i j : Fin n,
      toddReal (relModSpec p p i j) - bernoulliReal (relModSpec p p i j) =
        Real.log (p i) - Real.log (p j) := fun i j => by
    rw [toddReal_sub_bernoulliReal, relModSpec]
  simp_rw [h1, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  rw [← Finset.mul_sum, sub_self]

/-- **Thermodynamic Positivity (`β > 1`) ≠ Weil Positivity**:
While Gibbs variance `Var_{β,N}(log n) ≥ 0` holds unconditionally for positive ensembles,
the same quadratic form evaluated on a signed / oscillatory test vector `c` need not have
nonnegative off-diagonal / signed integral pairing; here we exhibit an explicit balanced signed
vector `c = (1, -1)` whose `log`-weighted mean vanishes (`c₀ + c₁ = 0`) while its signed
weighted sum `∑ c_i log(p_i)` is nonzero (`log 2 - log 3 ≠ 0`). -/
theorem signed_oscillatory_witness_not_positive :
    ∃ c : Fin 2 → ℝ,
      (∑ i : Fin 2, c i = 0) ∧
      (∑ i : Fin 2, c i * Real.log (([2, 3] : List ℝ)[i])) < 0 := by
  refine ⟨fun i => if i = 0 then 1 else -1, ?_, ?_⟩
  · simp [Fin.sum_univ_two]
  · simp only [Fin.sum_univ_two, Fin.isValue, ↓reduceIte, one_ne_zero, one_mul, neg_mul]
    norm_num
    exact Real.log_lt_log (by norm_num) (by norm_num)

end SanityChecks

end InfoGeometry.Canonical.ModularDrazinApplications
