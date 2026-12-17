/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Data.Int.Interval
public import Mathlib.Order.Interval.Finset.Nat
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Projection After Variation (PAV) Sum Rules and Discrete Concave Jensen Bounds

This module formalizes two exact algebraic-analytic pillars of Projection After Variation (PAV)
and Particle-Number Projection (PNP):

1. **PAV Completeness & Exact Sum Rules**:
   - `pavExpectation`, `pavVariance`, and `IsPavDistribution` over arbitrary finite index sets
     `s : Finset ι` (including `Finset.univ` for `[Fintype ι]`).
   - Constant shift rules (`pavExpectation_const`, `pavExpectation_sub_const`), the exact energy
     residual identity (`pav_sum_rule_gap`), projected-Hamiltonian completeness
     (`pav_projected_hamiltonian_sum_rule`), variance decomposition (`pavVariance_eq`,
     `pavVariance_nonneg`), and second-moment bound (`pavExpectation_sq_le`).

2. **Discrete Concave Jensen Inequality (`E_HFB ≤ E_PNP` and `E_HFB < E_PNP`)**:
   - **Symmetric integer-grid window** `Finset.Icc (n₀ - (K : ℤ)) (n₀ + (K : ℤ))` (modeling
     symmetric particle-number mixing curves such as `⁷²Kr` `(Z' = N')`):
     `pav_symm_grid_sum`, `pav_symm_grid_weight_sum`, `pav_symm_gap_identity`,
     `pav_symm_concave_jensen_le`, and `pav_symm_concave_jensen_lt`.
   - **General asymmetric-weight discrete concavity on `ℤ`** with mean constraint `⟨N⟩ = n₀`:
     `IsDiscreteConcave`, `IsStrictDiscreteConcave`, supporting-tangent bounds
     (`discrete_concave_tangent_le`, `discrete_strict_concave_tangent_lt`), and general Jensen
     inequalities (`pav_discrete_concave_jensen_le`, `pav_discrete_concave_jensen_lt`).
-/

namespace InfoGeometry.OperatorAlgebra.PavSumRuleJensen

/-! ### 1. PAV Completeness & Exact Sum Rules -/

section PavSumRule

/-- Weighted PAV expectation `∑ i ∈ s, w i * E i`. -/
def pavExpectation {ι : Type*} (s : Finset ι) (w E : ι → ℝ) : ℝ :=
  ∑ i ∈ s, w i * E i

/-- Weighted PAV energy variance `∑ i ∈ s, w i * (E i - ⟨E⟩) ^ 2`. -/
def pavVariance {ι : Type*} (s : Finset ι) (w E : ι → ℝ) : ℝ :=
  ∑ i ∈ s, w i * (E i - pavExpectation s w E) ^ 2

/-- Normalized nonnegative PAV probability weights on `s : Finset ι`. -/
structure IsPavDistribution {ι : Type*} (s : Finset ι) (w : ι → ℝ) : Prop where
  nonneg : ∀ i ∈ s, 0 ≤ w i
  sum_eq_one : ∑ i ∈ s, w i = 1

/-- Expectation of a constant observable equals the constant when weights sum to `1`. -/
theorem pavExpectation_const {ι : Type*} (s : Finset ι) (w : ι → ℝ) (c : ℝ)
    (hw : ∑ i ∈ s, w i = 1) :
    pavExpectation s w (fun _ => c) = c := by
  unfold pavExpectation
  rw [← Finset.sum_mul, hw, one_mul]

/-- Shifting an observable by a constant shifts its PAV expectation by the same constant. -/
theorem pavExpectation_sub_const {ι : Type*} (s : Finset ι) (w E : ι → ℝ) (c : ℝ)
    (hw : ∑ i ∈ s, w i = 1) :
    ∑ i ∈ s, w i * (E i - c) = pavExpectation s w E - c := by
  calc
    ∑ i ∈ s, w i * (E i - c)
        = ∑ i ∈ s, (w i * E i - w i * c) :=
          Finset.sum_congr rfl fun i _ => mul_sub (w i) (E i) c
    _ = (∑ i ∈ s, w i * E i) - ∑ i ∈ s, w i * c := Finset.sum_sub_distrib _ _
    _ = pavExpectation s w E - c := by
          rw [← Finset.sum_mul, hw, one_mul]
          rfl

/-- Exact PAV energy residual identity: `E_ref - ⟨E⟩ = ∑ i ∈ s, w i * (E_ref - E i)`. -/
theorem pav_sum_rule_gap {ι : Type*} (s : Finset ι) (w E : ι → ℝ) (E_ref : ℝ)
    (hw : ∑ i ∈ s, w i = 1) :
    E_ref - pavExpectation s w E = ∑ i ∈ s, w i * (E_ref - E i) := by
  calc
    E_ref - pavExpectation s w E
        = (∑ i ∈ s, w i * E_ref) - ∑ i ∈ s, w i * E i := by
          rw [← Finset.sum_mul, hw, one_mul]
          rfl
    _ = ∑ i ∈ s, (w i * E_ref - w i * E i) := (Finset.sum_sub_distrib _ _).symm
    _ = ∑ i ∈ s, w i * (E_ref - E i) :=
          Finset.sum_congr rfl fun i _ => (mul_sub (w i) E_ref (E i)).symm

/-- Completeness sum rule for projected Hamiltonian components `H_proj i = w i * E i`. -/
theorem pav_projected_hamiltonian_sum_rule {ι : Type*} (s : Finset ι) (w E H_proj : ι → ℝ)
    (hproj : ∀ i ∈ s, w i * E i = H_proj i) :
    pavExpectation s w E = ∑ i ∈ s, H_proj i :=
  Finset.sum_congr rfl hproj

/-- Variance identity `Var(E) = ⟨E^2⟩ - ⟨E⟩^2` under unit weight sum. -/
theorem pavVariance_eq {ι : Type*} (s : Finset ι) (w E : ι → ℝ)
    (hw : ∑ i ∈ s, w i = 1) :
    pavVariance s w E = (∑ i ∈ s, w i * (E i) ^ 2) - (pavExpectation s w E) ^ 2 := by
  set μ := pavExpectation s w E
  have hexpand :
      pavVariance s w E =
        ∑ i ∈ s, (w i * (E i) ^ 2 - 2 * μ * (w i * E i) + μ ^ 2 * w i) := by
    refine Finset.sum_congr rfl fun i _ => ?_
    ring
  rw [hexpand, Finset.sum_add_distrib, Finset.sum_sub_distrib,
    ← Finset.mul_sum, ← Finset.mul_sum]
  have hμ : ∑ i ∈ s, w i * E i = μ := rfl
  rw [hμ, hw]
  ring

/-- Nonnegativity of PAV variance for nonnegative weights. -/
theorem pavVariance_nonneg {ι : Type*} (s : Finset ι) (w E : ι → ℝ)
    (hw : ∀ i ∈ s, 0 ≤ w i) :
    0 ≤ pavVariance s w E :=
  Finset.sum_nonneg fun i hi => mul_nonneg (hw i hi) (sq_nonneg _)

/-- Second-moment lower bound `⟨E⟩^2 ≤ ⟨E^2⟩` for any PAV distribution. -/
theorem pavExpectation_sq_le {ι : Type*} (s : Finset ι) (w E : ι → ℝ)
    (hw : IsPavDistribution s w) :
    (pavExpectation s w E) ^ 2 ≤ ∑ i ∈ s, w i * (E i) ^ 2 := by
  have hvar : 0 ≤ pavVariance s w E := pavVariance_nonneg s w E hw.nonneg
  rw [pavVariance_eq s w E hw.sum_eq_one] at hvar
  linarith

end PavSumRule

/-! ### 2. Symmetric Integer-Grid Window Discrete Jensen Inequality -/

section SymmetricWindow

private lemma Icc_int_symm_succ (n₀ : ℤ) (K : ℕ) :
    Finset.Icc (n₀ - ((K + 1 : ℕ) : ℤ)) (n₀ + ((K + 1 : ℕ) : ℤ)) =
      insert (n₀ - ((K + 1 : ℕ) : ℤ))
        (insert (n₀ + ((K + 1 : ℕ) : ℤ)) (Finset.Icc (n₀ - (K : ℤ)) (n₀ + (K : ℤ)))) := by
  ext x
  simp only [Finset.mem_insert, Finset.mem_Icc]
  omega

private lemma Icc_nat_one_succ (K : ℕ) :
    Finset.Icc (1 : ℕ) (K + 1) = insert (K + 1) (Finset.Icc (1 : ℕ) K) := by
  ext x
  simp only [Finset.mem_insert, Finset.mem_Icc]
  omega

/-- Symmetric pairing identity for weighted sums over `[n₀ - K, n₀ + K]`. -/
theorem pav_symm_grid_sum (n₀ : ℤ) (K : ℕ) (w E : ℤ → ℝ)
    (hsymm : ∀ k : ℕ, 1 ≤ k → k ≤ K → w (n₀ - (k : ℤ)) = w (n₀ + (k : ℤ))) :
    ∑ n ∈ Finset.Icc (n₀ - (K : ℤ)) (n₀ + (K : ℤ)), w n * E n =
      w n₀ * E n₀ +
        ∑ k ∈ Finset.Icc 1 K, w (n₀ + (k : ℤ)) * (E (n₀ + (k : ℤ)) + E (n₀ - (k : ℤ))) := by
  induction K with
  | zero =>
    simp
  | succ K ih =>
    have hsymmK : ∀ k : ℕ, 1 ≤ k → k ≤ K → w (n₀ - (k : ℤ)) = w (n₀ + (k : ℤ)) :=
      fun k hk1 hk2 => hsymm k hk1 (Nat.le_succ_of_le hk2)
    have hnot1 : n₀ - ((K + 1 : ℕ) : ℤ) ∉
        insert (n₀ + ((K + 1 : ℕ) : ℤ)) (Finset.Icc (n₀ - (K : ℤ)) (n₀ + (K : ℤ))) := by
      simp only [Finset.mem_insert, Finset.mem_Icc]
      omega
    have hnot2 : n₀ + ((K + 1 : ℕ) : ℤ) ∉ Finset.Icc (n₀ - (K : ℤ)) (n₀ + (K : ℤ)) := by
      simp only [Finset.mem_Icc]
      omega
    have hnot3 : K + 1 ∉ Finset.Icc (1 : ℕ) K := by
      simp only [Finset.mem_Icc]
      omega
    rw [Icc_int_symm_succ, Finset.sum_insert hnot1, Finset.sum_insert hnot2,
      ih hsymmK, Icc_nat_one_succ, Finset.sum_insert hnot3]
    have hK1 : w (n₀ - ((K + 1 : ℕ) : ℤ)) = w (n₀ + ((K + 1 : ℕ) : ℤ)) :=
      hsymm (K + 1) (Nat.succ_le_succ (Nat.zero_le K)) le_rfl
    rw [hK1]
    ring

/-- Symmetric pairing identity for total weights over `[n₀ - K, n₀ + K]`. -/
theorem pav_symm_grid_weight_sum (n₀ : ℤ) (K : ℕ) (w : ℤ → ℝ)
    (hsymm : ∀ k : ℕ, 1 ≤ k → k ≤ K → w (n₀ - (k : ℤ)) = w (n₀ + (k : ℤ))) :
    ∑ n ∈ Finset.Icc (n₀ - (K : ℤ)) (n₀ + (K : ℤ)), w n =
      w n₀ + ∑ k ∈ Finset.Icc 1 K, 2 * w (n₀ + (k : ℤ)) := by
  have h := pav_symm_grid_sum n₀ K w (fun _ => 1) hsymm
  simp only [mul_one, one_add_one_eq_two] at h
  rw [h]
  congr 1
  refine Finset.sum_congr rfl fun k _ => ?_
  ring

/-- Exact symmetric-window PAV energy gap formula in terms of second differences. -/
theorem pav_symm_gap_identity (n₀ : ℤ) (K : ℕ) (w E : ℤ → ℝ)
    (hw : ∑ n ∈ Finset.Icc (n₀ - (K : ℤ)) (n₀ + (K : ℤ)), w n = 1)
    (hsymm : ∀ k : ℕ, 1 ≤ k → k ≤ K → w (n₀ - (k : ℤ)) = w (n₀ + (k : ℤ))) :
    E n₀ - ∑ n ∈ Finset.Icc (n₀ - (K : ℤ)) (n₀ + (K : ℤ)), w n * E n =
      ∑ k ∈ Finset.Icc 1 K,
        w (n₀ + (k : ℤ)) * (2 * E n₀ - (E (n₀ + (k : ℤ)) + E (n₀ - (k : ℤ)))) := by
  have hw_sum := pav_symm_grid_weight_sum n₀ K w hsymm
  have hE_sum := pav_symm_grid_sum n₀ K w E hsymm
  have hEn0 :
      E n₀ = w n₀ * E n₀ + ∑ k ∈ Finset.Icc 1 K, w (n₀ + (k : ℤ)) * (2 * E n₀) := by
    calc
      E n₀ = (∑ n ∈ Finset.Icc (n₀ - (K : ℤ)) (n₀ + (K : ℤ)), w n) * E n₀ := by
        rw [hw, one_mul]
      _ = (w n₀ + ∑ k ∈ Finset.Icc 1 K, 2 * w (n₀ + (k : ℤ))) * E n₀ := by rw [hw_sum]
      _ = w n₀ * E n₀ + (∑ k ∈ Finset.Icc 1 K, 2 * w (n₀ + (k : ℤ))) * E n₀ :=
        add_mul _ _ _
      _ = w n₀ * E n₀ + ∑ k ∈ Finset.Icc 1 K, w (n₀ + (k : ℤ)) * (2 * E n₀) := by
        rw [Finset.sum_mul]
        congr 1
        exact Finset.sum_congr rfl fun k _ => by ring
  have hdiff :
      E n₀ - ∑ n ∈ Finset.Icc (n₀ - (K : ℤ)) (n₀ + (K : ℤ)), w n * E n =
        (w n₀ * E n₀ + ∑ k ∈ Finset.Icc 1 K, w (n₀ + (k : ℤ)) * (2 * E n₀)) -
          (w n₀ * E n₀ +
            ∑ k ∈ Finset.Icc 1 K, w (n₀ + (k : ℤ)) * (E (n₀ + (k : ℤ)) + E (n₀ - (k : ℤ)))) := by
    rw [← hEn0, hE_sum]
  rw [hdiff]
  calc
    (w n₀ * E n₀ + ∑ k ∈ Finset.Icc 1 K, w (n₀ + (k : ℤ)) * (2 * E n₀)) -
        (w n₀ * E n₀ +
          ∑ k ∈ Finset.Icc 1 K, w (n₀ + (k : ℤ)) * (E (n₀ + (k : ℤ)) + E (n₀ - (k : ℤ))))
        = (∑ k ∈ Finset.Icc 1 K, w (n₀ + (k : ℤ)) * (2 * E n₀)) -
          ∑ k ∈ Finset.Icc 1 K, w (n₀ + (k : ℤ)) * (E (n₀ + (k : ℤ)) + E (n₀ - (k : ℤ))) := by
          ring
    _ = ∑ k ∈ Finset.Icc 1 K,
          (w (n₀ + (k : ℤ)) * (2 * E n₀) -
            w (n₀ + (k : ℤ)) * (E (n₀ + (k : ℤ)) + E (n₀ - (k : ℤ)))) :=
          (Finset.sum_sub_distrib _ _).symm
    _ = ∑ k ∈ Finset.Icc 1 K,
          w (n₀ + (k : ℤ)) * (2 * E n₀ - (E (n₀ + (k : ℤ)) + E (n₀ - (k : ℤ)))) :=
          Finset.sum_congr rfl fun k _ => by ring

/-- Weak symmetric-window discrete concave Jensen inequality (`E_HFB ≤ E_PNP`). -/
theorem pav_symm_concave_jensen_le (n₀ : ℤ) (K : ℕ) (w E : ℤ → ℝ)
    (hw : IsPavDistribution (Finset.Icc (n₀ - (K : ℤ)) (n₀ + (K : ℤ))) w)
    (hsymm : ∀ k : ℕ, 1 ≤ k → k ≤ K → w (n₀ - (k : ℤ)) = w (n₀ + (k : ℤ)))
    (hconc : ∀ k ∈ Finset.Icc 1 K, E (n₀ + (k : ℤ)) + E (n₀ - (k : ℤ)) ≤ 2 * E n₀) :
    pavExpectation (Finset.Icc (n₀ - (K : ℤ)) (n₀ + (K : ℤ))) w E ≤ E n₀ := by
  have hgap := pav_symm_gap_identity n₀ K w E hw.sum_eq_one hsymm
  have hnonneg :
      0 ≤ ∑ k ∈ Finset.Icc 1 K,
        w (n₀ + (k : ℤ)) * (2 * E n₀ - (E (n₀ + (k : ℤ)) + E (n₀ - (k : ℤ)))) := by
    refine Finset.sum_nonneg fun k hk => ?_
    have hk_mem : n₀ + (k : ℤ) ∈ Finset.Icc (n₀ - (K : ℤ)) (n₀ + (K : ℤ)) := by
      simp only [Finset.mem_Icc] at hk ⊢
      omega
    exact mul_nonneg (hw.nonneg _ hk_mem) (sub_nonneg.mpr (hconc k hk))
  have hdiff : 0 ≤ E n₀ - pavExpectation (Finset.Icc (n₀ - (K : ℤ)) (n₀ + (K : ℤ))) w E := by
    unfold pavExpectation
    rw [hgap]
    exact hnonneg
  linarith

/-- Strict symmetric-window discrete concave Jensen inequality (`E_HFB < E_PNP`). -/
theorem pav_symm_concave_jensen_lt (n₀ : ℤ) (K : ℕ) (w E : ℤ → ℝ)
    (hw : IsPavDistribution (Finset.Icc (n₀ - (K : ℤ)) (n₀ + (K : ℤ))) w)
    (hsymm : ∀ k : ℕ, 1 ≤ k → k ≤ K → w (n₀ - (k : ℤ)) = w (n₀ + (k : ℤ)))
    (hconc : ∀ k ∈ Finset.Icc 1 K, E (n₀ + (k : ℤ)) + E (n₀ - (k : ℤ)) ≤ 2 * E n₀)
    (hstrict : ∃ k ∈ Finset.Icc 1 K,
      0 < w (n₀ + (k : ℤ)) ∧ E (n₀ + (k : ℤ)) + E (n₀ - (k : ℤ)) < 2 * E n₀) :
    pavExpectation (Finset.Icc (n₀ - (K : ℤ)) (n₀ + (K : ℤ))) w E < E n₀ := by
  have hgap := pav_symm_gap_identity n₀ K w E hw.sum_eq_one hsymm
  have hpos :
      0 < ∑ k ∈ Finset.Icc 1 K,
        w (n₀ + (k : ℤ)) * (2 * E n₀ - (E (n₀ + (k : ℤ)) + E (n₀ - (k : ℤ)))) := by
    refine Finset.sum_pos' (fun k hk => ?_) ?_
    · have hk_mem : n₀ + (k : ℤ) ∈ Finset.Icc (n₀ - (K : ℤ)) (n₀ + (K : ℤ)) := by
        simp only [Finset.mem_Icc] at hk ⊢
        omega
      exact mul_nonneg (hw.nonneg _ hk_mem) (sub_nonneg.mpr (hconc k hk))
    · obtain ⟨k, hk, hwpos, hlt⟩ := hstrict
      exact ⟨k, hk, mul_pos hwpos (sub_pos.mpr hlt)⟩
  have hdiff : 0 < E n₀ - pavExpectation (Finset.Icc (n₀ - (K : ℤ)) (n₀ + (K : ℤ))) w E := by
    unfold pavExpectation
    rw [hgap]
    exact hpos
  linarith

end SymmetricWindow

/-! ### 3. General Discrete Concave Jensen Inequality on `ℤ` -/

section GeneralDiscreteConcave

/-- Discrete concavity on `ℤ`: `E (n + 1) + E (n - 1) ≤ 2 * E n` for all `n : ℤ`. -/
def IsDiscreteConcave (E : ℤ → ℝ) : Prop :=
  ∀ n : ℤ, E (n + 1) + E (n - 1) ≤ 2 * E n

/-- Strict discrete concavity on `ℤ`: `E (n + 1) + E (n - 1) < 2 * E n` for all `n : ℤ`. -/
def IsStrictDiscreteConcave (E : ℤ → ℝ) : Prop :=
  ∀ n : ℤ, E (n + 1) + E (n - 1) < 2 * E n

private lemma discrete_concave_diff_above (E : ℤ → ℝ) (hconc : IsDiscreteConcave E) (a : ℤ) :
    ∀ k : ℕ, E (a + (k : ℤ) + 1) - E (a + (k : ℤ)) ≤ E (a + 1) - E a
  | 0 => by simp
  | k + 1 => by
    have ih := discrete_concave_diff_above E hconc a k
    have hc := hconc (a + (k : ℤ) + 1)
    have h1 : a + ((k + 1 : ℕ) : ℤ) + 1 = a + (k : ℤ) + 1 + 1 := by omega
    have h2 : a + ((k + 1 : ℕ) : ℤ) = a + (k : ℤ) + 1 := by omega
    have h3 : a + (k : ℤ) + 1 - 1 = a + (k : ℤ) := by omega
    rw [h1, h2]
    rw [h3] at hc
    linarith

private lemma discrete_concave_diff_below (E : ℤ → ℝ) (hconc : IsDiscreteConcave E) (b : ℤ) :
    ∀ k : ℕ, E (b + 1) - E b ≤ E (b - (k : ℤ) + 1) - E (b - (k : ℤ))
  | 0 => by simp
  | k + 1 => by
    have ih := discrete_concave_diff_below E hconc b k
    have hc := hconc (b - (k : ℤ))
    have h1 : b - ((k + 1 : ℕ) : ℤ) + 1 = b - (k : ℤ) := by omega
    have h2 : b - ((k + 1 : ℕ) : ℤ) = b - (k : ℤ) - 1 := by omega
    rw [h1, h2]
    linarith

/-- Supporting tangent upper bound for discrete concave functions on `ℤ`. -/
theorem discrete_concave_tangent_le (E : ℤ → ℝ) (n₀ : ℤ) (hconc : IsDiscreteConcave E) :
    ∀ n : ℤ, E n ≤ E n₀ + (E (n₀ + 1) - E n₀) * ((n - n₀ : ℤ) : ℝ) := by
  have h_above :
      ∀ k : ℕ, E (n₀ + (k : ℤ)) ≤ E n₀ + (E (n₀ + 1) - E n₀) * (k : ℝ) := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      have hd := discrete_concave_diff_above E hconc n₀ k
      have h1 : n₀ + ((k + 1 : ℕ) : ℤ) = n₀ + (k : ℤ) + 1 := by omega
      rw [h1, Nat.cast_add, Nat.cast_one, mul_add, mul_one]
      linarith
  have h_below :
      ∀ k : ℕ, E (n₀ - (k : ℤ)) ≤ E n₀ - (E (n₀ + 1) - E n₀) * (k : ℝ) := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      have hd := discrete_concave_diff_below E hconc n₀ (k + 1)
      have h1 : n₀ - ((k + 1 : ℕ) : ℤ) + 1 = n₀ - (k : ℤ) := by omega
      rw [h1] at hd
      have h2 : ((k + 1 : ℕ) : ℝ) = (k : ℝ) + 1 := Nat.cast_add_one k
      rw [h2, mul_add, mul_one]
      linarith
  intro n
  by_cases hn : n₀ ≤ n
  · set k : ℕ := (n - n₀).toNat
    have hk : (k : ℤ) = n - n₀ := Int.toNat_of_nonneg (by omega)
    have hn_eq : n = n₀ + (k : ℤ) := by omega
    have hcast : ((n - n₀ : ℤ) : ℝ) = (k : ℝ) := by
      rw [← hk, Int.cast_natCast]
    rw [hcast, hn_eq]
    exact h_above k
  · set k : ℕ := (n₀ - n).toNat
    have hk : (k : ℤ) = n₀ - n := Int.toNat_of_nonneg (by omega)
    have hn_eq : n = n₀ - (k : ℤ) := by omega
    have hcast : ((n - n₀ : ℤ) : ℝ) = -(k : ℝ) := by
      have hneg : n - n₀ = -(k : ℤ) := by omega
      rw [hneg, Int.cast_neg, Int.cast_natCast]
    rw [hcast, hn_eq, mul_neg, ← sub_eq_add_neg]
    exact h_below k

/-- Strict supporting tangent bound away from `n₀` for strictly discrete concave functions
on `ℤ`. -/
theorem discrete_strict_concave_tangent_lt (E : ℤ → ℝ) (n₀ : ℤ)
    (hconc : IsStrictDiscreteConcave E) :
    ∀ n : ℤ, n ≠ n₀ → E n < E n₀ + ((E (n₀ + 1) - E (n₀ - 1)) / 2) * ((n - n₀ : ℤ) : ℝ) := by
  have hweak : IsDiscreteConcave E := fun k => (hconc k).le
  have hc0 := hconc n₀
  have hm_above : E (n₀ + 1) - E n₀ < (E (n₀ + 1) - E (n₀ - 1)) / 2 := by linarith
  have hm_below : (E (n₀ + 1) - E (n₀ - 1)) / 2 < E n₀ - E (n₀ - 1) := by linarith
  have h_above_strict :
      ∀ j : ℕ,
        E (n₀ + ((j + 1 : ℕ) : ℤ)) <
          E n₀ + ((E (n₀ + 1) - E (n₀ - 1)) / 2) * ((j + 1 : ℕ) : ℝ) := by
    intro j
    induction j with
    | zero =>
      have h0z : n₀ + ((0 + 1 : ℕ) : ℤ) = n₀ + 1 := by omega
      rw [h0z, zero_add, Nat.cast_one, mul_one]
      linarith
    | succ j ih =>
      have hd := discrete_concave_diff_above E hweak n₀ (j + 1)
      have h1 : n₀ + ((j + 1 + 1 : ℕ) : ℤ) = n₀ + ((j + 1 : ℕ) : ℤ) + 1 := by omega
      rw [h1, Nat.cast_add (j + 1) 1, Nat.cast_one, mul_add, mul_one]
      linarith
  have h_below_strict :
      ∀ j : ℕ,
        E (n₀ - ((j + 1 : ℕ) : ℤ)) <
          E n₀ - ((E (n₀ + 1) - E (n₀ - 1)) / 2) * ((j + 1 : ℕ) : ℝ) := by
    intro j
    induction j with
    | zero =>
      have h0z : n₀ - ((0 + 1 : ℕ) : ℤ) = n₀ - 1 := by omega
      rw [h0z, zero_add, Nat.cast_one, mul_one]
      linarith
    | succ j ih =>
      have hd := discrete_concave_diff_below E hweak (n₀ - 1) (j + 1)
      have h1 : n₀ - 1 + 1 = n₀ := by omega
      have h2 : n₀ - 1 - ((j + 1 : ℕ) : ℤ) + 1 = n₀ - ((j + 1 : ℕ) : ℤ) := by omega
      have h3 : n₀ - 1 - ((j + 1 : ℕ) : ℤ) = n₀ - ((j + 1 + 1 : ℕ) : ℤ) := by omega
      rw [h1, h2, h3] at hd
      have h4 : ((j + 1 + 1 : ℕ) : ℝ) = ((j + 1 : ℕ) : ℝ) + 1 := Nat.cast_add_one (j + 1)
      rw [h4, mul_add, mul_one]
      linarith
  intro n hn
  rcases lt_or_gt_of_ne hn with hlt | hgt
  · set j : ℕ := (n₀ - n - 1).toNat
    have hj : (j : ℤ) = n₀ - n - 1 := Int.toNat_of_nonneg (by omega)
    have hn_eq : n = n₀ - ((j + 1 : ℕ) : ℤ) := by omega
    have hcast : ((n - n₀ : ℤ) : ℝ) = -((j + 1 : ℕ) : ℝ) := by
      have hneg : n - n₀ = -((j + 1 : ℕ) : ℤ) := by omega
      rw [hneg, Int.cast_neg, Int.cast_natCast]
    rw [hcast, hn_eq, mul_neg, ← sub_eq_add_neg]
    exact h_below_strict j
  · set j : ℕ := (n - n₀ - 1).toNat
    have hj : (j : ℤ) = n - n₀ - 1 := Int.toNat_of_nonneg (by omega)
    have hn_eq : n = n₀ + ((j + 1 : ℕ) : ℤ) := by omega
    have hcast : ((n - n₀ : ℤ) : ℝ) = ((j + 1 : ℕ) : ℝ) := by
      have hpos : n - n₀ = ((j + 1 : ℕ) : ℤ) := by omega
      rw [hpos, Int.cast_natCast]
    rw [hcast, hn_eq]
    exact h_above_strict j

private lemma pav_linear_tangent_sum {ι : Type*} (s : Finset ι) (w : ι → ℝ)
    (num : ι → ℤ) (n₀ : ℤ) (y₀ m : ℝ)
    (hsum1 : ∑ i ∈ s, w i = 1)
    (hmean : ∑ i ∈ s, w i * (num i : ℝ) = (n₀ : ℝ)) :
    ∑ i ∈ s, w i * (y₀ + m * ((num i - n₀ : ℤ) : ℝ)) = y₀ := by
  calc
    ∑ i ∈ s, w i * (y₀ + m * ((num i - n₀ : ℤ) : ℝ))
        = ∑ i ∈ s, (w i * y₀ + m * (w i * (num i : ℝ) - w i * (n₀ : ℝ))) := by
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [Int.cast_sub]
          ring
    _ = (∑ i ∈ s, w i * y₀) +
          ∑ i ∈ s, m * (w i * (num i : ℝ) - w i * (n₀ : ℝ)) :=
          Finset.sum_add_distrib
    _ = (∑ i ∈ s, w i) * y₀ +
          m * ∑ i ∈ s, (w i * (num i : ℝ) - w i * (n₀ : ℝ)) := by
          rw [← Finset.sum_mul, ← Finset.mul_sum]
    _ = 1 * y₀ +
          m * ((∑ i ∈ s, w i * (num i : ℝ)) - ∑ i ∈ s, w i * (n₀ : ℝ)) := by
          rw [hsum1, Finset.sum_sub_distrib]
    _ = y₀ := by
          rw [hmean, ← Finset.sum_mul, hsum1]
          ring

/-- General asymmetric-weight discrete concave Jensen inequality (`E_HFB ≤ E_PNP`). -/
theorem pav_discrete_concave_jensen_le {ι : Type*} (s : Finset ι) (w : ι → ℝ)
    (num : ι → ℤ) (E : ℤ → ℝ) (n₀ : ℤ)
    (hw : IsPavDistribution s w)
    (hmean : (∑ i ∈ s, w i * (num i : ℝ)) = (n₀ : ℝ))
    (hconc : IsDiscreteConcave E) :
    pavExpectation s w (fun i => E (num i)) ≤ E n₀ := by
  set m : ℝ := E (n₀ + 1) - E n₀
  have hle : ∀ i ∈ s, w i * E (num i) ≤ w i * (E n₀ + m * ((num i - n₀ : ℤ) : ℝ)) :=
    fun i hi => mul_le_mul_of_nonneg_left
      (discrete_concave_tangent_le E n₀ hconc (num i)) (hw.nonneg i hi)
  calc
    pavExpectation s w (fun i => E (num i))
        ≤ ∑ i ∈ s, w i * (E n₀ + m * ((num i - n₀ : ℤ) : ℝ)) := Finset.sum_le_sum hle
    _ = E n₀ := pav_linear_tangent_sum s w num n₀ (E n₀) m hw.sum_eq_one hmean

/-- Strict asymmetric-weight discrete concave Jensen inequality (`E_HFB < E_PNP`). -/
theorem pav_discrete_concave_jensen_lt {ι : Type*} (s : Finset ι) (w : ι → ℝ)
    (num : ι → ℤ) (E : ℤ → ℝ) (n₀ : ℤ)
    (hw : IsPavDistribution s w)
    (hmean : (∑ i ∈ s, w i * (num i : ℝ)) = (n₀ : ℝ))
    (hconc : IsStrictDiscreteConcave E)
    (hsupport : ∃ i ∈ s, 0 < w i ∧ num i ≠ n₀) :
    pavExpectation s w (fun i => E (num i)) < E n₀ := by
  set m : ℝ := (E (n₀ + 1) - E (n₀ - 1)) / 2
  have hle : ∀ i ∈ s, w i * E (num i) ≤ w i * (E n₀ + m * ((num i - n₀ : ℤ) : ℝ)) := by
    intro i hi
    refine mul_le_mul_of_nonneg_left ?_ (hw.nonneg i hi)
    by_cases hni : num i = n₀
    · rw [hni, sub_self, Int.cast_zero, mul_zero, add_zero]
    · exact (discrete_strict_concave_tangent_lt E n₀ hconc (num i) hni).le
  have hlt : ∃ i ∈ s, w i * E (num i) < w i * (E n₀ + m * ((num i - n₀ : ℤ) : ℝ)) := by
    obtain ⟨i, hi, hwpos, hni⟩ := hsupport
    exact ⟨i, hi,
      mul_lt_mul_of_pos_left (discrete_strict_concave_tangent_lt E n₀ hconc (num i) hni) hwpos⟩
  calc
    pavExpectation s w (fun i => E (num i))
        < ∑ i ∈ s, w i * (E n₀ + m * ((num i - n₀ : ℤ) : ℝ)) := Finset.sum_lt_sum hle hlt
    _ = E n₀ := pav_linear_tangent_sum s w num n₀ (E n₀) m hw.sum_eq_one hmean

end GeneralDiscreteConcave

end InfoGeometry.OperatorAlgebra.PavSumRuleJensen

end
