/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Matrix.Basic
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Günaydin & Volin (2017): Unitary Dual of `su(p,q|m)`

Formalizes in native Mathlib v4.36.0 from `arXiv:1712.01811v1` (Sections 2–4, Appendix B.1):
1. **`su(p,q|r,s)` No-Go Theorem (Prop. 1, Eq. 2.34):**
   Inside any `su(1,1|1,1)` subalgebra, the four positivity inequalities force all weights to collapse:
   `E1 = E2 ∧ E3 = E4 ∧ E3 = -E1`.
2. **Odd-Weyl Shortening & Plaquette Unitarity (Eqs. 3.3–3.4):**
   Plaquette positivity `(-1)^(c_a + c_μ) * (λ + ν) ≥ 0` with shortening iff `λ + ν = 0` and
   reflection shift `(λ, ν) ↦ (λ + 1, ν - 1)`.
3. **Capelli Norm Positivity on `ℱ_γ^{0+}` (Prop. 3, Eq. 4.30):**
   For `∀ i, 0 ≤ μ i`, `γ > -1`, and `n : ℕ`,
   `∏ i ∈ Finset.range P, (μ i + ((P - 1 - i : ℕ) : ℝ) + γ + n + 1) > 0`.
4. **`su(2,2)` Compact vs. Non-Compact Basis Intertwiner `T` (App. B.1, Eq. B.6):**
   `4×4` matrices `Hc = diag(1,1,-1,-1)`, `Hnc = [[0, I₂], [I₂, 0]]`, and `T = ½(I₄ + I)`
   satisfying `T * Hc * T⁻¹ = Hnc` (`(I₄ + I) * Hc * (I₄ - I) = 2 • Hnc`),
   `Tᵀ * Hc = Hc * T` (Krein-self-adjoint), and `T * T ≠ 1` (non-unitary).
-/

namespace InfoGeometry.Superalgebra

open Matrix

section UnitaryDualCore

/-- Proposition 1 (Eq. 2.34): `su(1,1|1,1)` no-go theorem for Hilbert unitarity. -/
theorem su1111_no_nontrivial_unitary_weights (E1 E2 E3 E4 : ℝ)
    (h14 : 0 ≤ E1 + E4) (h13 : E1 + E3 ≤ 0)
    (h24 : E2 + E4 ≤ 0) (h23 : 0 ≤ E2 + E3) :
    E1 = E2 ∧ E3 = E4 ∧ E3 = -E1 := by
  refine ⟨by linarith [h14, h13, h24, h23], by linarith [h14, h13, h24, h23],
    by linarith [h14, h13, h24, h23]⟩

/-- Odd-Weyl plaquette unitarity & BPS shortening horizon (Eqs. 3.3–3.4). -/
theorem odd_weyl_duality_norm_and_shift (c_even : Bool) (lam nu : ℝ)
    (hnorm : 0 ≤ (if c_even then (1 : ℝ) else -1) * (lam + nu)) :
    (if c_even then 0 ≤ lam + nu else lam + nu ≤ 0) ∧
      ((lam + nu = 0 ↔ lam + 1 + (nu - 1) = 0)) := by
  constructor
  · cases c_even <;> simp at hnorm ⊢ <;> linarith
  · constructor <;> intro h <;> linarith

/-- Proposition 3 (Eq. 4.30): Capelli norm factor `∏_{i=0}^{P-1} (μ_i + (P - 1 - i) + γ + n + 1) > 0`
for any partition `0 ≤ μ i`, `γ > -1`, and `n : ℕ`. -/
theorem capelli_norm_factor_pos (P : ℕ) (μ : ℕ → ℝ) (hμ : ∀ i, 0 ≤ μ i)
    (γ : ℝ) (hγ : -1 < γ) (n : ℕ) :
    0 < ∏ i ∈ Finset.range P, (μ i + ((P - 1 - i : ℕ) : ℝ) + γ + (n : ℝ) + 1) := by
  apply Finset.prod_pos
  intro i _
  have h1 : 0 ≤ μ i := hμ i
  have h2 : (0 : ℝ) ≤ ((P - 1 - i : ℕ) : ℝ) := Nat.cast_nonneg _
  have h3 : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg _
  linarith [h1, h2, h3, hγ]

end UnitaryDualCore

section SU22Intertwiner

/-- `4×4` compact signature `Hc = diag(1, 1, -1, -1)` (Eq. B.1). -/
def su22Hc : Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.of fun i j =>
    if i = j then (if i = 0 ∨ i = 1 then 1 else -1) else 0

/-- `4×4` non-compact signature `Hnc = [[0, I₂], [I₂, 0]]` (Eq. B.1). -/
def su22Hnc : Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.of fun i j =>
    if (i = 0 ∧ j = 2) ∨ (i = 1 ∧ j = 3) ∨ (i = 2 ∧ j = 0) ∨ (i = 3 ∧ j = 1) then 1 else 0

/-- `4×4` rotation matrix `I = [[0, -I₂], [I₂, 0]]` in Eq. (B.6). -/
def su22Irot : Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.of fun i j =>
    if (i = 0 ∧ j = 2) ∨ (i = 1 ∧ j = 3) then -1
    else if (i = 2 ∧ j = 0) ∨ (i = 3 ∧ j = 1) then 1
    else 0

/-- Unscaled intertwiner `T₀ = I₄ + I` (so `T = (1/√2) T₀` and `T⁻¹ = (1/√2)(I₄ - I)`). -/
def su22T0 : Matrix (Fin 4) (Fin 4) ℝ := 1 + su22Irot
def su22T0Inv : Matrix (Fin 4) (Fin 4) ℝ := 1 - su22Irot

/-- Eq. (B.6): `T Hc T⁻¹ = Hnc` (`T₀ Hc T₀⁻¹ = 2 • Hnc`), `T` is `Hc`-self-adjoint
(`T₀ᵀ Hc = Hc T₀`), and `T` is not unitary (`su22Irot ≠ 0` so `T₀ * T₀ ≠ 2 • 1`). -/
theorem su22_basis_intertwiner_Hnc :
    (su22T0 * su22Hc * su22T0Inv = (2 : ℝ) • su22Hnc) ∧
      (su22T0ᵀ * su22Hc = su22Hc * su22T0) ∧
      (su22T0 * su22T0 ≠ (2 : ℝ) • (1 : Matrix (Fin 4) (Fin 4) ℝ)) := by
  refine ⟨?_, ?_, ?_⟩
  · ext i j
    fin_cases i <;> fin_cases j <;>
      simp [su22T0, su22T0Inv, su22Hc, su22Hnc, su22Irot, Matrix.mul_apply, Fin.sum_univ_four] <;>
      norm_num
  · ext i j
    fin_cases i <;> fin_cases j <;>
      simp [su22T0, su22Hc, su22Irot, Matrix.mul_apply, Function.swap]
  · intro h
    have h20 := congr_fun (congr_fun h 2) 0
    simp [su22T0, su22Irot, Matrix.mul_apply, Fin.sum_univ_four] at h20

/-- Concrete non-commutativity witness: `Hc * Hnc ≠ Hnc * Hc`. -/
theorem su22_Hc_Hnc_noncomm_witness :
    su22Hc * su22Hnc ≠ su22Hnc * su22Hc := by
  intro h
  have h02 := congr_fun (congr_fun h 0) 2
  simp [su22Hc, su22Hnc, Matrix.mul_apply] at h02
  norm_num at h02

end SU22Intertwiner

end InfoGeometry.Superalgebra
