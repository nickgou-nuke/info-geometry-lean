/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.Card

set_option autoImplicit false

noncomputable section

/-!
# Finite spectral-weight functional

This module defines the finite pairwise-square functional used for causal
spectral weights and proves its nonnegativity and zero criterion. Its input is
an explicit real-valued list. It does not construct that list from operator
eigenvalues or establish the CFS multiplicity bounds.
-/

namespace InfoGeometry.CausalFermion.SpectralAction

open scoped BigOperators

variable {ι : Type*} [Fintype ι] [Nonempty ι]

/-- Pairwise-square form of the finite causal spectral Lagrangian. -/
def lagrangian (r : ι → ℝ) : ℝ :=
  (1 / (2 * (Fintype.card ι : ℝ))) *
    ∑ i : ι, ∑ j : ι, (r i - r j) ^ 2

theorem lagrangian_nonneg (r : ι → ℝ) : 0 ≤ lagrangian r := by
  unfold lagrangian
  have hcard : (0 : ℝ) < (Fintype.card ι : ℝ) :=
    Nat.cast_pos.mpr Fintype.card_pos
  have hden : (0 : ℝ) < 2 * (Fintype.card ι : ℝ) := mul_pos (by norm_num) hcard
  apply mul_nonneg (div_nonneg (by norm_num) hden.le)
  exact Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => sq_nonneg (r i - r j)

theorem lagrangian_eq_zero_iff (r : ι → ℝ) :
    lagrangian r = 0 ↔ ∀ i j, r i = r j := by
  constructor
  · intro h i j
    have hsum : (∑ a : ι, ∑ b : ι, (r a - r b) ^ 2) = 0 := by
      have hcard : (0 : ℝ) < (Fintype.card ι : ℝ) :=
        Nat.cast_pos.mpr Fintype.card_pos
      have hden : (0 : ℝ) < 2 * (Fintype.card ι : ℝ) := mul_pos (by norm_num) hcard
      have hcoeff : (1 / (2 * (Fintype.card ι : ℝ))) ≠ 0 :=
        div_ne_zero (by norm_num) hden.ne'
      exact (mul_eq_zero.mp (by simpa [lagrangian] using h)).resolve_left hcoeff
    have houter : (∑ b : ι, (r i - r b) ^ 2) = 0 := by
      exact (Finset.sum_eq_zero_iff_of_nonneg
        (fun a _ => Finset.sum_nonneg fun b _ => sq_nonneg (r a - r b))).mp
          hsum i (Finset.mem_univ i)
    have hterm : (r i - r j) ^ 2 = 0 := by
      exact (Finset.sum_eq_zero_iff_of_nonneg
        (fun b _ => sq_nonneg (r i - r b))).mp
          houter j (Finset.mem_univ j)
    exact sub_eq_zero.mp (sq_eq_zero_iff.mp hterm)
  · intro h
    unfold lagrangian
    apply mul_eq_zero_of_right
    apply Finset.sum_eq_zero
    intro i hi
    apply Finset.sum_eq_zero
    intro j hj
    rw [h i j]
    simp

/-- The multiplier-modified finite spectral functional. -/
def kappaLagrangian (κ : ℝ) (r : ι → ℝ) : ℝ :=
  lagrangian r + κ * (∑ i, r i) ^ 2

theorem kappaLagrangian_nonneg (κ : ℝ) (hκ : 0 ≤ κ) (r : ι → ℝ) :
    0 ≤ kappaLagrangian κ r := by
  unfold kappaLagrangian
  exact add_nonneg (lagrangian_nonneg r) (mul_nonneg hκ (sq_nonneg _))

/-- For positive κ, the multiplier-corrected finite spectral functional
vanishes exactly on the zero list. No sign assumption on the entries is
needed. -/
theorem kappaLagrangian_eq_zero_iff_all_zero
    (κ : ℝ) (hκ : 0 < κ) (r : ι → ℝ) :
    kappaLagrangian κ r = 0 ↔ ∀ i, r i = 0 := by
  constructor
  · intro htotal
    have hadd : lagrangian r + κ * (∑ i, r i) ^ 2 = 0 := by
      simpa [kappaLagrangian] using htotal
    obtain ⟨hL, hterm⟩ :=
      (add_eq_zero_iff_of_nonneg (lagrangian_nonneg r)
        (mul_nonneg hκ.le (sq_nonneg (∑ i, r i)))).mp hadd
    have hconst := (lagrangian_eq_zero_iff r).mp hL
    have hsumSq : (∑ i, r i) ^ 2 = 0 := by
      exact (mul_eq_zero.mp hterm).resolve_left hκ.ne'
    have hsum : (∑ i, r i) = 0 := sq_eq_zero_iff.mp hsumSq
    let i₀ : ι := Classical.choice (inferInstance : Nonempty ι)
    have hsum_const : (∑ i : ι, r i) = (Fintype.card ι : ℝ) * r i₀ := by
      calc
        (∑ i : ι, r i) = ∑ i : ι, r i₀ := by
          apply Finset.sum_congr rfl
          intro i hi
          exact hconst i i₀
        _ = (Fintype.card ι : ℝ) * r i₀ := by simp
    have hcard : (Fintype.card ι : ℝ) ≠ 0 := by
      exact_mod_cast Fintype.card_ne_zero
    have hi₀ : r i₀ = 0 := by
      apply (mul_eq_zero.mp ?_).resolve_left hcard
      simpa [hsum_const] using hsum
    intro i
    calc
      r i = r i₀ := hconst i i₀
      _ = 0 := hi₀
  · intro hzero
    unfold kappaLagrangian lagrangian
    simp [hzero]

/-- Equal nonzero entries annul the uncorrected variance but give a strictly
positive corrected functional for positive κ. -/
theorem kappaLagrangian_const_pos
    (κ c : ℝ) (hκ : 0 < κ) (hc : c ≠ 0) :
    0 < kappaLagrangian κ (fun _ : ι => c) := by
  rw [kappaLagrangian, (lagrangian_eq_zero_iff (fun _ : ι => c)).2
    (fun _ _ => rfl)]
  have hcardpos : 0 < (Fintype.card ι : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hprod : (Fintype.card ι : ℝ) * c ≠ 0 := mul_ne_zero hcardpos.ne' hc
  rw [show (∑ i : ι, (fun _ : ι => c) i) =
      (Fintype.card ι : ℝ) * c by simp]
  simpa using mul_pos hκ (sq_pos_iff.mpr hprod)

end InfoGeometry.CausalFermion.SpectralAction
