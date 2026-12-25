/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Data.Finset.Basic
import Mathlib.Data.Matrix.Basic
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NoncommRing
import Mathlib.Tactic.Ring

set_option autoImplicit false

noncomputable section

namespace InfoGeometry.Algebraic.Palev1975ParaFermiReservoir

-- ============================================================================
-- Section 1: Para-Fermi Algebra ≅ B_n = so(2n+1) & Cartan–Weyl Grading
-- ============================================================================

section ParaFermiAlgebra

/-- Lie bracket `[x, y] = x * y - y * x` in an associative algebra `R`. -/
def lieComm {R : Type*} [Ring R] (x y : R) : R := x * y - y * x

/-- Abstract para-Fermi operator system of `n` pairs `(a_i, b_i)` in an associative
    real algebra `R` satisfying Green's trilinear para-Fermi relations (Eq. 1). -/
structure ParaFermiSystem (n : ℕ) (R : Type*) [Ring R] [Algebra ℝ R] where
  a : Fin n → R
  b : Fin n → R
  triple_ab_a : ∀ k l m,
    lieComm (lieComm (a k) (b l)) (a m) = if l = m then (2 : ℝ) • a k else 0
  triple_ab_b : ∀ k l m,
    lieComm (lieComm (a k) (b l)) (b m) = if k = m then (-2 : ℝ) • b l else 0

namespace ParaFermiSystem

variable {n : ℕ} {R : Type*} [Ring R] [Algebra ℝ R] (P : ParaFermiSystem n R)

/-- Cartan subalgebra basis `ω_i = -½ [a_i, b_i]` (Palev 1975, Eq. 11) so that
    `a_m` are negative-step (`-e_m`) and `b_m` are positive-step (`+e_m`) root vectors. -/
def cartan (i : Fin n) : R :=
  (-(1 / 2 : ℝ)) • lieComm (P.a i) (P.b i)

/-- Annihilation operators `a_m` satisfy `[ω_i, a_m] = -δ_{im} a_m`. -/
theorem cartan_comm_a (i m : Fin n) :
    lieComm (P.cartan i) (P.a m) = if i = m then -(P.a i) else 0 := by
  unfold cartan lieComm
  rw [Algebra.smul_mul_assoc, Algebra.mul_smul_comm, ← smul_sub]
  have htr := P.triple_ab_a i i m
  unfold lieComm at htr
  rw [htr]
  split_ifs with h
  · rw [smul_smul, show (-(1 / 2 : ℝ)) * 2 = -1 by norm_num, neg_one_smul]
  · rw [smul_zero]

/-- Creation operators `b_m` satisfy `[ω_i, b_m] = +δ_{im} b_m`. -/
theorem cartan_comm_b (i m : Fin n) :
    lieComm (P.cartan i) (P.b m) = if i = m then P.b i else 0 := by
  unfold cartan lieComm
  rw [Algebra.smul_mul_assoc, Algebra.mul_smul_comm, ← smul_sub]
  have htr := P.triple_ab_b i i m
  unfold lieComm at htr
  rw [htr]
  split_ifs with h
  · rw [smul_smul, show (-(1 / 2 : ℝ)) * (-2) = 1 by norm_num, one_smul]
  · rw [smul_zero]

/-- SU(n) / A_{n-1} off-diagonal generators `e_{kl} = [a_k, b_l]` (`k ≠ l`)
    commute with the total particle-number / weight-sum Cartan element `∑ ω_i`. -/
theorem su_n_gen_preserves_weight_sum (k l : Fin n) (hkl : k ≠ l) :
    lieComm (lieComm (P.a k) (P.b l)) (∑ i : Fin n, P.cartan i) = 0 := by
  have each_i : ∀ i : Fin n, lieComm (lieComm (P.a k) (P.b l)) (P.cartan i) =
      (if i = l then -(lieComm (P.a k) (P.b l)) else 0) +
      (if i = k then lieComm (P.a k) (P.b l) else 0) := by
    intro i
    unfold cartan lieComm
    rw [Algebra.mul_smul_comm, Algebra.smul_mul_assoc, ← smul_sub]
    have h1 := P.triple_ab_a k l i
    have h2 := P.triple_ab_b k l i
    unfold lieComm at h1 h2
    have hsplit : (P.a k * P.b l - P.b l * P.a k) * (P.a i * P.b i - P.b i * P.a i) -
        (P.a i * P.b i - P.b i * P.a i) * (P.a k * P.b l - P.b l * P.a k) =
        (((P.a k * P.b l - P.b l * P.a k) * P.a i -
          P.a i * (P.a k * P.b l - P.b l * P.a k)) * P.b i -
         P.b i * ((P.a k * P.b l - P.b l * P.a k) * P.a i -
          P.a i * (P.a k * P.b l - P.b l * P.a k))) +
        (P.a i * ((P.a k * P.b l - P.b l * P.a k) * P.b i -
          P.b i * (P.a k * P.b l - P.b l * P.a k)) -
         ((P.a k * P.b l - P.b l * P.a k) * P.b i -
          P.b i * (P.a k * P.b l - P.b l * P.a k)) * P.a i) := by
      noncomm_ring
    rw [hsplit, h1, h2]
    by_cases hil : i = l <;> by_cases hik : i = k
    · exact absurd (hik.symm.trans hil) hkl
    · subst hil
      simp [hik, Ne.symm hik]
      rw [← smul_sub, smul_smul, show (2⁻¹ : ℝ) * 2 = 1 by norm_num, one_smul]
      abel
    · subst hik
      simp [hil, Ne.symm hil]
      abel
    · simp [hil, hik, Ne.symm hil, Ne.symm hik]
  unfold lieComm at each_i ⊢
  rw [Finset.mul_sum, Finset.sum_mul, ← Finset.sum_sub_distrib]
  simp_rw [each_i]
  rw [Finset.sum_add_distrib]
  simp [Finset.sum_ite_eq']

end ParaFermiSystem

/-- Constructive `n = 1` spin-1/2 (order `p = 1`) witness in `M₂(ℝ)` with `a = E₀₁, b = E₁₀`. -/
def spinHalfParaFermi : ParaFermiSystem 1 (Matrix (Fin 2) (Fin 2) ℝ) where
  a _ := Matrix.of fun i j => if i = 0 ∧ j = 1 then 1 else 0
  b _ := Matrix.of fun i j => if i = 1 ∧ j = 0 then 1 else 0
  triple_ab_a k l m := by
    fin_cases k; fin_cases l; fin_cases m
    (ext i j; fin_cases i <;> fin_cases j <;>
      simp [lieComm, Matrix.mul_apply, Fin.sum_univ_two]); norm_num
  triple_ab_b k l m := by
    fin_cases k; fin_cases l; fin_cases m
    (ext i j; fin_cases i <;> fin_cases j <;>
      simp [lieComm, Matrix.mul_apply, Fin.sum_univ_two]); norm_num

instance : Inhabited (ParaFermiSystem 1 (Matrix (Fin 2) (Fin 2) ℝ)) :=
  ⟨spinHalfParaFermi⟩

/-- Non-commutativity witness for `spinHalfParaFermi` generators `a₀ * b₀ ≠ b₀ * a₀`. -/
theorem spinHalfParaFermi_noncomm :
    ∃ A B : Matrix (Fin 2) (Fin 2) ℝ, A * B ≠ B * A := by
  refine ⟨spinHalfParaFermi.a 0, spinHalfParaFermi.b 0, ?_⟩
  intro h
  have h00 := congr_arg (fun M => M 0 0) h
  rw [spinHalfParaFermi, Matrix.mul_apply, Matrix.mul_apply, Fin.sum_univ_two, Fin.sum_univ_two] at h00
  simp at h00

end ParaFermiAlgebra

-- ============================================================================
-- Section 2: B_n Weight Polytope & Theorem 1 (Reservoir State Characterization)
-- ============================================================================

section ReservoirStateTheorem1

/-- Highest weight `Λ = (L₁, ..., Lₙ)` of `B_n` in the orthogonal basis `Q`:
    `L₁ ≥ L₂ ≥ ... ≥ Lₙ ≥ 0` (Palev 1975, Eq. 20). -/
def IsBnHighestWeight {n : ℕ} (L : Fin n → ℝ) : Prop :=
  (∀ i j : Fin n, i ≤ j → L j ≤ L i) ∧ (∀ i : Fin n, 0 ≤ L i)

/-- Total orthogonal weight sum `∑ᵢ lᵢ`. -/
def weightSum {n : ℕ} (l : Fin n → ℝ) : ℝ :=
  ∑ i : Fin n, l i

/-- B_n weight polytope bound (Palev 1975, Eq. 21): in particular `∑ᵢ lᵢ ≤ ∑ᵢ Lᵢ`. -/
def IsBnWeight {n : ℕ} (L l : Fin n → ℝ) : Prop :=
  weightSum l ≤ weightSum L

/-- Raising the `i`-th orthogonal coordinate by `+1` (action of creation-type / `a_i` root vector). -/
def raiseWeight {n : ℕ} (l : Fin n → ℝ) (i : Fin n) : Fin n → ℝ :=
  fun j => if j = i then l i + 1 else l j

theorem weightSum_raiseWeight {n : ℕ} (l : Fin n → ℝ) (i : Fin n) :
    weightSum (raiseWeight l i) = weightSum l + 1 := by
  unfold weightSum raiseWeight
  have hsplit : (∑ j : Fin n, if j = i then l i + 1 else l j) =
      (∑ j : Fin n, l j) + ∑ j : Fin n, if j = i then (1 : ℝ) else 0 := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    split_ifs with h
    · subst h; ring
    · ring
  rw [hsplit]
  simp

/-- **Palev 1975, Theorem 1 (Sufficient Direction ⇐)**:
    If `weightSum l = weightSum L`, then `raiseWeight l i` exceeds `weightSum L` by `1`
    and therefore violates the `B_n` weight polytope bound (Eq. 21); hence `a_i x_l = 0`. -/
theorem raiseWeight_not_bnWeight {n : ℕ} (L l : Fin n → ℝ) (i : Fin n)
    (heq : weightSum l = weightSum L) :
    ¬ IsBnWeight L (raiseWeight l i) := by
  unfold IsBnWeight
  rw [weightSum_raiseWeight, heq]
  linarith

/-- Reservoir (vacuum-like) state predicate: annihilated by all para-Fermi `a_i` (Eq. 10). -/
def IsReservoirState {n : ℕ} {V : Type*} [AddCommMonoid V] (a : Fin n → V → V) (v : V) : Prop :=
  ∀ i : Fin n, a i v = 0

/-- **Palev 1975, Theorem 1 (Complete Equivalence on Irreducible B_n Weight Modules)**:
    Given:
    (1) Weight-raising law: `a_i x_l` is either `0` or lies in weight `raiseWeight l i`;
    (2) PBW irreducibility: if `v ≠ 0` is annihilated by all `a_i` (`IsReservoirState`),
        then every weight reachable from `v` has `weightSum ≤ weightSum l`, while the
        highest-weight vector `x_Λ` has `weightSum L`.
    Then `v` (of weight `l`) is a reservoir state **if and only if** `weightSum l = weightSum L`. -/
theorem theorem1_reservoir_iff_weightSum_eq {n : ℕ} {V : Type*} [AddCommMonoid V]
    (a : Fin n → V → V) (L l : Fin n → ℝ) (v : V)
    (h_weight : IsBnWeight L l)
    (h_raise : ∀ i : Fin n, a i v = 0 ∨ IsBnWeight L (raiseWeight l i))
    (h_pbw_irred : IsReservoirState a v → weightSum L ≤ weightSum l) :
    IsReservoirState a v ↔ weightSum l = weightSum L := by
  constructor
  · intro hres
    exact le_antisymm h_weight (h_pbw_irred hres)
  · intro heq
    unfold IsReservoirState
    intro i
    rcases h_raise i with h0 | hbad
    · exact h0
    · exact absurd hbad (raiseWeight_not_bnWeight L l i heq)

/-- **Page 59 Multiplicity/Weyl Remark**:
    The reservoir weight set `Γ' = {l | weightSum l = weightSum L}` is **not** invariant
    under the `B_n` Weyl sign-flip `l ↦ -l` whenever `0 < weightSum L`. -/
theorem reservoir_not_sign_flip_invariant {n : ℕ} (L l : Fin n → ℝ)
    (hpos : 0 < weightSum L) (hres : weightSum l = weightSum L) :
    weightSum (fun i => -l i) ≠ weightSum L := by
  have hneg : weightSum (fun i => -l i) = -weightSum l := by
    unfold weightSum
    rw [Finset.sum_neg_distrib]
  rw [hneg, hres]
  exact ne_of_lt (by linarith [hpos])

end ReservoirStateTheorem1

-- ============================================================================
-- Section 3: Theorem 2 — SU(n) Weyl Dimension Formula & Unique Vacuum Criterion
-- ============================================================================

section ReservoirDimensionTheorem2

/-- Palev (1975) Eq. (39): Weyl dimension formula for the `SU(n)` (`A_{n-1}`)
    reservoir subspace `V ⊂ W` in terms of `B_n` highest-weight coordinates `(L₁, ..., Lₙ)`:
    `dim V = ∏_{i < j} ((L_i - L_j) + (j - i)) / (j - i)`. -/
def suNReservoirDim {n : ℕ} (L : Fin n → ℝ) : ℝ :=
  ∏ i : Fin n, ∏ j ∈ Finset.univ.filter (fun j : Fin n => i < j),
    ((L i - L j) + ((j : ℝ) - (i : ℝ))) / ((j : ℝ) - (i : ℝ))

theorem suNReservoirDim_factor_ge_one {n : ℕ} (L : Fin n → ℝ)
    (hmono : ∀ i j : Fin n, i ≤ j → L j ≤ L i)
    {i j : Fin n} (hij : i < j) :
    1 ≤ ((L i - L j) + ((j : ℝ) - (i : ℝ))) / ((j : ℝ) - (i : ℝ)) := by
  have hji_pos : (0 : ℝ) < (j : ℝ) - (i : ℝ) := by
    have : (i : ℕ) < (j : ℕ) := hij
    exact sub_pos.mpr (Nat.cast_lt.mpr this)
  have hL : L j ≤ L i := hmono i j (le_of_lt hij)
  rw [le_div_iff₀ hji_pos]
  linarith

theorem suNReservoirDim_factor_eq_one_iff {n : ℕ} (L : Fin n → ℝ)
    {i j : Fin n} (hij : i < j) :
    ((L i - L j) + ((j : ℝ) - (i : ℝ))) / ((j : ℝ) - (i : ℝ)) = 1 ↔ L i = L j := by
  have hji_ne : (j : ℝ) - (i : ℝ) ≠ 0 := by
    have : (i : ℕ) < (j : ℕ) := hij
    exact sub_ne_zero.mpr (ne_of_gt (Nat.cast_lt.mpr this))
  rw [div_eq_one_iff_eq hji_ne]
  constructor <;> intro h <;> linarith

private lemma real_prod_ge_one {ι : Type*} (s : Finset ι) (f : ι → ℝ)
    (hf : ∀ x ∈ s, 1 ≤ f x) : 1 ≤ ∏ x ∈ s, f x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha]
    have ha1 : 1 ≤ f a := hf a (Finset.mem_insert_self a s)
    have hs1 : 1 ≤ ∏ x ∈ s, f x := ih fun x hx => hf x (Finset.mem_insert_of_mem hx)
    nlinarith

private lemma real_prod_eq_one_iff {ι : Type*} (s : Finset ι) (f : ι → ℝ)
    (hf : ∀ x ∈ s, 1 ≤ f x) (hprod : ∏ x ∈ s, f x = 1) :
    ∀ x ∈ s, f x = 1 := by
  classical
  induction s using Finset.induction_on with
  | empty => intro x hx; exact absurd hx (Finset.notMem_empty x)
  | insert a s ha ih =>
    rw [Finset.prod_insert ha] at hprod
    have ha1 : 1 ≤ f a := hf a (Finset.mem_insert_self a s)
    have hs1 : 1 ≤ ∏ x ∈ s, f x := real_prod_ge_one s f fun x hx => hf x (Finset.mem_insert_of_mem hx)
    have ha_eq : f a = 1 := by nlinarith
    have hs_eq : ∏ x ∈ s, f x = 1 := by nlinarith
    intro x hx
    rcases Finset.mem_insert.mp hx with rfl | hxs
    · exact ha_eq
    · exact ih (fun y hy => hf y (Finset.mem_insert_of_mem hy)) hs_eq x hxs

/-- **Palev 1975, Eq. (39) Positivity**: `dim V ≥ 1` for every `B_n` highest weight. -/
theorem suNReservoirDim_ge_one {n : ℕ} (L : Fin n → ℝ)
    (hmono : ∀ i j : Fin n, i ≤ j → L j ≤ L i) :
    1 ≤ suNReservoirDim L := by
  unfold suNReservoirDim
  refine real_prod_ge_one Finset.univ _ fun i _ => ?_
  refine real_prod_ge_one _ _ fun j hj => ?_
  rw [Finset.mem_filter] at hj
  exact suNReservoirDim_factor_ge_one L hmono hj.2

/-- **Palev 1975, Theorem 2 & Page 59 Unique Vacuum Criterion**:
    The reservoir subspace `V ⊂ W` is 1-dimensional (a single vacuum state `x_Λ`)
    **if and only if** all orthogonal coordinates of `Λ` are equal (`L_i = L_j`),
    i.e., `Λ = (L, ..., L)` (canonical para-Fermi representations of order `2L`). -/
theorem unique_vacuum_iff_constant_highest_weight {n : ℕ} (L : Fin n → ℝ)
    (hmono : ∀ i j : Fin n, i ≤ j → L j ≤ L i) :
    suNReservoirDim L = 1 ↔ ∀ i j : Fin n, L i = L j := by
  constructor
  · intro hdim i j
    have inner_ge : ∀ x : Fin n,
        1 ≤ ∏ y ∈ Finset.univ.filter (fun y : Fin n => x < y),
          ((L x - L y) + ((y : ℝ) - (x : ℝ))) / ((y : ℝ) - (x : ℝ)) := fun x =>
      real_prod_ge_one _ _ fun y hy =>
        suNReservoirDim_factor_ge_one L hmono (Finset.mem_filter.mp hy).2
    have hpair : ∀ x y : Fin n, x < y → L x = L y := by
      intro x y hxy
      have houter : ∏ a : Fin n,
          ∏ b ∈ Finset.univ.filter (fun b : Fin n => a < b),
            ((L a - L b) + ((b : ℝ) - (a : ℝ))) / ((b : ℝ) - (a : ℝ)) = 1 := hdim
      have hx1 : ∏ b ∈ Finset.univ.filter (fun b : Fin n => x < b),
          ((L x - L b) + ((b : ℝ) - (x : ℝ))) / ((b : ℝ) - (x : ℝ)) = 1 :=
        real_prod_eq_one_iff Finset.univ _ (fun a _ => inner_ge a) houter x (Finset.mem_univ x)
      have hy1 := real_prod_eq_one_iff _ _ (fun b hb =>
        suNReservoirDim_factor_ge_one L hmono (Finset.mem_filter.mp hb).2) hx1 y
        (Finset.mem_filter.mpr ⟨Finset.mem_univ y, hxy⟩)
      exact (suNReservoirDim_factor_eq_one_iff L hxy).mp hy1
    rcases lt_trichotomy i j with hij | rfl | hji
    · exact hpair i j hij
    · rfl
    · exact (hpair j i hji).symm
  · intro hconst
    unfold suNReservoirDim
    refine Finset.prod_eq_one fun i _ => Finset.prod_eq_one fun j hj => ?_
    exact (suNReservoirDim_factor_eq_one_iff L (Finset.mem_filter.mp hj).2).mpr (hconst i j)

/-- **Palev 1975, Eq. (40) Canonical Para-Fermi Order**:
    On a single vacuum state `v_Λ` (`a_i v_Λ = 0`) with `ω_i v_Λ = -L₀ v_Λ`
    (equivalently `[a_i, b_j] v_Λ = 2 L₀ δ_{ij} v_Λ`), we have `a_i b_j v_Λ = 2 L₀ δ_{ij} v_Λ`. -/
theorem canonical_pfo_order_relation {n : ℕ} {R : Type*} [Ring R] [Algebra ℝ R]
    {V : Type*} [AddCommGroup V] [Module ℝ V] [Module R V] [IsScalarTower ℝ R V]
    (P : ParaFermiSystem n R) (L₀ : ℝ) (v : V)
    (hvac : ∀ i : Fin n, P.a i • v = 0)
    (hcartan : ∀ i j : Fin n, lieComm (P.a i) (P.b j) • v = (if i = j then (2 * L₀) else 0) • v)
    (i j : Fin n) :
    (P.a i * P.b j) • v = (if i = j then (2 * L₀) else 0) • v := by
  have hsub : P.a i * P.b j = lieComm (P.a i) (P.b j) + P.b j * P.a i := by
    unfold lieComm; exact (sub_add_cancel _ _).symm
  rw [hsub, add_smul, mul_smul, hvac i, smul_zero, add_zero, hcartan i j]

end ReservoirDimensionTheorem2

end InfoGeometry.Algebraic.Palev1975ParaFermiReservoir
