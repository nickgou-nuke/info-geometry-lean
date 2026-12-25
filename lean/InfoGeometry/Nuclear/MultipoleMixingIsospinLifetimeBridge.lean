/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.GroupTheory.Perm.Basic
import Mathlib.Tactic

/-!
# Multipole $E1/M2$ Mixing, Partial-Branch Lifetimes, & $N=Z$ Isospin-Zero $E1$ Cancellation

Formalizes in native Mathlib `v4.36.0`:
1. **Partial-Rate & Branching-Ratio Total Lifetimes:** Exact equivalence between total decay
   lifetime `τ_tot = (Γ_E3 + Γ_E1M2)⁻¹` and the branching formula `τ_E3 / (1 + R_branch)`,
   strict bound `τ_tot < τ_E3`, and strict antitonicity in branching ratio `R_branch`.
2. **$E1/M2$ Multipole Mixing Fraction (`δ² / (1 + δ²)`):** Non-negativity, unit upper bound `< 1`,
   evenness under sign flip `δ ↦ -δ`, unit sum `f_E1 + f_M2 = 1`, rate-ratio equivalence, and
   strict monotonicity in `|δ|`.
3. **$N=Z$ Isospin-Zero $E1$ Selection Cancellation:** Given any proton-neutron swap involution
   `P : Equiv.Perm (Fin n)` (`∀ i, P (P i) = i`), any isoscalar (`T=0`) transition density
   `ρ (P i) = ρ i`, and any isovector (`ΔT=1`) electric dipole field `D (P i) = -D i`, the exact
   total amplitude `∑ i, ρ i * D i` vanishes identically, forcing `B(E1; ΔT = 0) = 0`.
-/

namespace InfoGeometry.Nuclear.MultipoleMixingIsospinLifetimeBridge

open Finset

noncomputable section

/-! ### 1. Total Plunger Lifetime from Partial Widths & Branching Ratio -/

def tauFromRates (ΓE3 Γcomp : ℝ) : ℝ :=
  1 / (ΓE3 + Γcomp)

def tauFromBranching (τE3 Rbranch : ℝ) : ℝ :=
  τE3 / (1 + Rbranch)

theorem tauFromRates_eq_tauFromBranching {ΓE3 Γcomp : ℝ} (hΓ : ΓE3 ≠ 0) :
    tauFromRates ΓE3 Γcomp = tauFromBranching (1 / ΓE3) (Γcomp / ΓE3) := by
  unfold tauFromRates tauFromBranching
  field_simp [hΓ]

theorem tauFromBranching_pos {τE3 Rbranch : ℝ} (hτ : 0 < τE3) (hR : 0 ≤ Rbranch) :
    0 < tauFromBranching τE3 Rbranch := by
  unfold tauFromBranching
  exact div_pos hτ (by linarith [hR])

theorem tauFromBranching_lt_partial {τE3 Rbranch : ℝ} (hτ : 0 < τE3) (hR : 0 < Rbranch) :
    tauFromBranching τE3 Rbranch < τE3 := by
  unfold tauFromBranching
  exact div_lt_self hτ (by linarith [hR])

theorem tauFromBranching_strictAnti_branch {τE3 R₁ R₂ : ℝ}
    (hτ : 0 < τE3) (hR₁ : 0 ≤ R₁) (hR : R₁ < R₂) :
    tauFromBranching τE3 R₂ < tauFromBranching τE3 R₁ := by
  unfold tauFromBranching
  exact div_lt_div_of_pos_left hτ (by linarith [hR₁]) (by linarith [hR])

/-! ### 2. `E1/M2` Multipole Mixing Ratio `δ` & `M2` Character Fraction -/

/-- `M2` intensity fraction `f_M2(δ) = δ² / (1 + δ²)` in a mixed `E1 + M2` transition. -/
def m2Fraction (δ : ℝ) : ℝ :=
  δ ^ 2 / (1 + δ ^ 2)

/-- `E1` intensity fraction `f_E1(δ) = 1 / (1 + δ²)` in a mixed `E1 + M2` transition. -/
def e1Fraction (δ : ℝ) : ℝ :=
  1 / (1 + δ ^ 2)

theorem m2Fraction_nonneg (δ : ℝ) : 0 ≤ m2Fraction δ := by
  unfold m2Fraction
  exact div_nonneg (sq_nonneg δ) (by linarith [sq_nonneg δ])

theorem m2Fraction_lt_one (δ : ℝ) : m2Fraction δ < 1 := by
  unfold m2Fraction
  rw [div_lt_one (by linarith [sq_nonneg δ])]
  linarith

theorem m2Fraction_even (δ : ℝ) : m2Fraction (-δ) = m2Fraction δ := by
  unfold m2Fraction
  ring

theorem e1Fraction_add_m2Fraction (δ : ℝ) :
    e1Fraction δ + m2Fraction δ = 1 := by
  unfold e1Fraction m2Fraction
  have hpos : 1 + δ ^ 2 ≠ 0 := by linarith [sq_nonneg δ]
  field_simp [hpos]

theorem m2Fraction_from_rates {ΓE1 ΓM2 δ : ℝ} (hE1 : 0 < ΓE1) (hδ : δ ^ 2 = ΓM2 / ΓE1) :
    m2Fraction δ = ΓM2 / (ΓE1 + ΓM2) := by
  unfold m2Fraction
  rw [hδ]
  have hpos : 1 + ΓM2 / ΓE1 ≠ 0 := by
    have : 0 ≤ ΓM2 / ΓE1 := by
      rw [← hδ]
      exact sq_nonneg δ
    linarith
  field_simp [hE1.ne', hpos]

theorem m2Fraction_strictMono_abs {δ₁ δ₂ : ℝ} (habs : |δ₁| < |δ₂|) :
    m2Fraction δ₁ < m2Fraction δ₂ := by
  unfold m2Fraction
  have hsq : δ₁ ^ 2 < δ₂ ^ 2 := by
    nlinarith [abs_nonneg δ₁, abs_nonneg δ₂, sq_abs δ₁, sq_abs δ₂, habs]
  have hd₁ : 0 < 1 + δ₁ ^ 2 := by linarith [sq_nonneg δ₁]
  have hd₂ : 0 < 1 + δ₂ ^ 2 := by linarith [sq_nonneg δ₂]
  rw [div_lt_div_iff₀ hd₁ hd₂]
  linarith [hsq]

/-! ### 3. Exact `N=Z` Isospin-Zero `E1` Selection Cancellation (`ΔT = 0` Prohibition) -/

/-- Exact `N = Z` proton–neutron swap cancellation of any isoscalar-state (`ρ ∘ P = ρ`)
isovector electric dipole (`D ∘ P = -D`) transition amplitude. -/
theorem isospin_zero_e1_amplitude_vanishes {n : ℕ} (P : Equiv.Perm (Fin n))
    (ρ D : Fin n → ℝ)
    (hρ : ∀ i, ρ (P i) = ρ i)
    (hD : ∀ i, D (P i) = -D i) :
    ∑ i : Fin n, ρ i * D i = 0 := by
  have h_reidx : (∑ i : Fin n, ρ i * D i) = ∑ i : Fin n, ρ (P i) * D (P i) := by
    simpa using (Equiv.sum_comp P (fun i => ρ i * D i)).symm
  have h_neg : (∑ i : Fin n, ρ (P i) * D (P i)) = -∑ i : Fin n, ρ i * D i := by
    rw [← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro i _
    rw [hρ i, hD i]
    ring
  linarith [h_reidx, h_neg]

theorem isospin_zero_B_E1_vanishes {n : ℕ} (P : Equiv.Perm (Fin n))
    (ρ D : Fin n → ℝ)
    (hρ : ∀ i, ρ (P i) = ρ i)
    (hD : ∀ i, D (P i) = -D i) :
    (∑ i : Fin n, ρ i * D i) ^ 2 = 0 := by
  rw [isospin_zero_e1_amplitude_vanishes P ρ D hρ hD]
  ring

end

end InfoGeometry.Nuclear.MultipoleMixingIsospinLifetimeBridge
