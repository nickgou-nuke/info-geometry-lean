/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/

import InfoGeometry.Physics.ChiralHodgeDiracDrazinBridge
import Mathlib.Analysis.Complex.Basic
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NoncommRing
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Chiral–Hodge–Peirce Perturbation Bridge

This module connects `ChiralHodgeDiracDrazinBridge` to Peirce block perturbations:
1. **Odd Chiral Perturbation `(d', δ')`**:
   Given `T : ChiralHodgeDrazinTriple n ℂ`, an odd perturbation `V = d' + δ'` (`Γ V = -V Γ`)
   preserves chirality anticommutation (`Γ D_V = -D_V Γ`) and `Γ`-commutation of the perturbed
   Hodge Laplacian (`Γ Δ_V = Δ_V Γ`), as well as all four Peirce blocks
   (`P Δ_V P`, `Q Δ_V Q`, `P Δ_V Q`, `Q Δ_V P`).
2. **McKean–Singer Persistence**:
   `Tr(Γ * Δ_V) = 0` persists under arbitrary odd chiral perturbations.
3. **Finite Neumann Cavity Resolvent on `Q`**:
   For `N^k = 0` and `z ≠ 0`, `(z I - N²)⁻¹ = ∑_{j < k} z⁻¹^(j+1) • (N²)^j` is an exact
   finite polynomial resolvent with no `0/0` cutoffs.
-/

set_option autoImplicit false

noncomputable section

namespace InfoGeometry.Physics.ChiralHodgePeircePerturbationBridge

open scoped BigOperators
open Matrix InfoGeometry.Physics.ChiralHodgeDiracDrazinBridge

section ChiralPerturbation

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- An odd chiral perturbation `(d', δ')` of a `ChiralHodgeDrazinTriple`,
preserving the `ℤ₂`-grading anticommutation `Γ * V = -V * Γ`. -/
structure ChiralHodgePerturbation (T : ChiralHodgeDrazinTriple n ℂ) where
  d' : Matrix n n ℂ
  δ' : Matrix n n ℂ
  Γ_anticomm_d' : T.Γ * d' = -d' * T.Γ
  Γ_anticomm_δ' : T.Γ * δ' = -δ' * T.Γ

namespace ChiralHodgePerturbation

variable {T : ChiralHodgeDrazinTriple n ℂ} (pert : ChiralHodgePerturbation T)

/-- Total odd perturbation `V = d' + δ'`. -/
def V : Matrix n n ℂ := pert.d' + pert.δ'

/-- Perturbed Dirac operator `D_V = D + V`. -/
def D_pert : Matrix n n ℂ := T.D + pert.V

/-- Perturbed Hodge Laplacian `Δ_V = (D + V)²`. -/
def Δ_pert : Matrix n n ℂ := pert.D_pert * pert.D_pert

/-- Laplacian perturbation `W = Δ_V - Δ`. -/
def Δ_diff : Matrix n n ℂ := pert.Δ_pert - T.hodgeLaplacian

theorem Γ_anticomm_V : T.Γ * pert.V = -pert.V * T.Γ := by
  unfold V
  calc T.Γ * (pert.d' + pert.δ') = T.Γ * pert.d' + T.Γ * pert.δ' := by noncomm_ring
    _ = -pert.d' * T.Γ + -pert.δ' * T.Γ := by rw [pert.Γ_anticomm_d', pert.Γ_anticomm_δ']
    _ = -(pert.d' + pert.δ') * T.Γ := by noncomm_ring

theorem Γ_anticomm_D_pert : T.Γ * pert.D_pert = -pert.D_pert * T.Γ := by
  unfold D_pert
  calc T.Γ * (T.D + pert.V) = T.Γ * T.D + T.Γ * pert.V := by noncomm_ring
    _ = -T.D * T.Γ + -pert.V * T.Γ := by rw [T.Γ_anti_D, pert.Γ_anticomm_V]
    _ = -(T.D + pert.V) * T.Γ := by noncomm_ring

/-- `Δ_V` remains `Γ`-even, so it preserves the `ℤ₂`-graded eigenspaces of `Γ`. -/
theorem Γ_comm_Δ_pert : T.Γ * pert.Δ_pert = pert.Δ_pert * T.Γ := by
  unfold Δ_pert
  calc
    T.Γ * (pert.D_pert * pert.D_pert)
        = (T.Γ * pert.D_pert) * pert.D_pert := by rw [mul_assoc]
    _ = (-pert.D_pert * T.Γ) * pert.D_pert := by rw [pert.Γ_anticomm_D_pert]
    _ = -pert.D_pert * (T.Γ * pert.D_pert) := by rw [mul_assoc]
    _ = -pert.D_pert * (-pert.D_pert * T.Γ) := by rw [pert.Γ_anticomm_D_pert]
    _ = (pert.D_pert * pert.D_pert) * T.Γ := by noncomm_ring

private theorem Γ_comm_hodgeLaplacian :
    T.Γ * T.hodgeLaplacian = T.hodgeLaplacian * T.Γ := by
  unfold ChiralHodgeDrazinTriple.hodgeLaplacian
  calc T.Γ * (T.D * T.D) = (T.Γ * T.D) * T.D := by rw [mul_assoc]
    _ = (-T.D * T.Γ) * T.D := by rw [T.Γ_anti_D]
    _ = -T.D * (T.Γ * T.D) := by rw [mul_assoc]
    _ = -T.D * (-T.D * T.Γ) := by rw [T.Γ_anti_D]
    _ = (T.D * T.D) * T.Γ := by noncomm_ring

theorem Γ_comm_Δ_diff : T.Γ * pert.Δ_diff = pert.Δ_diff * T.Γ := by
  unfold Δ_diff
  rw [mul_sub, sub_mul, pert.Γ_comm_Δ_pert, Γ_comm_hodgeLaplacian]

/-- Every Peirce block `X Δ_V Y` (`X, Y ∈ {P, Q}`) commutes with `Γ`. -/
theorem Γ_comm_peirce_block_PP :
    T.Γ * (T.P * pert.Δ_pert * T.P) = (T.P * pert.Δ_pert * T.P) * T.Γ := by
  calc T.Γ * (T.P * pert.Δ_pert * T.P)
      = (T.Γ * T.P) * pert.Δ_pert * T.P := by simp only [mul_assoc]
    _ = (T.P * T.Γ) * pert.Δ_pert * T.P := by rw [T.Γ_comm_P]
    _ = T.P * (T.Γ * pert.Δ_pert) * T.P := by simp only [mul_assoc]
    _ = T.P * (pert.Δ_pert * T.Γ) * T.P := by rw [pert.Γ_comm_Δ_pert]
    _ = T.P * pert.Δ_pert * (T.Γ * T.P) := by simp only [mul_assoc]
    _ = (T.P * pert.Δ_pert * T.P) * T.Γ := by rw [T.Γ_comm_P]; simp only [mul_assoc]

theorem Γ_comm_peirce_block_QQ :
    T.Γ * (T.Q * pert.Δ_pert * T.Q) = (T.Q * pert.Δ_pert * T.Q) * T.Γ := by
  calc T.Γ * (T.Q * pert.Δ_pert * T.Q)
      = (T.Γ * T.Q) * pert.Δ_pert * T.Q := by simp only [mul_assoc]
    _ = (T.Q * T.Γ) * pert.Δ_pert * T.Q := by rw [T.Γ_comm_Q]
    _ = T.Q * (T.Γ * pert.Δ_pert) * T.Q := by simp only [mul_assoc]
    _ = T.Q * (pert.Δ_pert * T.Γ) * T.Q := by rw [pert.Γ_comm_Δ_pert]
    _ = T.Q * pert.Δ_pert * (T.Γ * T.Q) := by simp only [mul_assoc]
    _ = (T.Q * pert.Δ_pert * T.Q) * T.Γ := by rw [T.Γ_comm_Q]; simp only [mul_assoc]

theorem Γ_comm_peirce_block_PQ :
    T.Γ * (T.P * pert.Δ_pert * T.Q) = (T.P * pert.Δ_pert * T.Q) * T.Γ := by
  calc T.Γ * (T.P * pert.Δ_pert * T.Q)
      = (T.Γ * T.P) * pert.Δ_pert * T.Q := by simp only [mul_assoc]
    _ = (T.P * T.Γ) * pert.Δ_pert * T.Q := by rw [T.Γ_comm_P]
    _ = T.P * (T.Γ * pert.Δ_pert) * T.Q := by simp only [mul_assoc]
    _ = T.P * (pert.Δ_pert * T.Γ) * T.Q := by rw [pert.Γ_comm_Δ_pert]
    _ = T.P * pert.Δ_pert * (T.Γ * T.Q) := by simp only [mul_assoc]
    _ = (T.P * pert.Δ_pert * T.Q) * T.Γ := by rw [T.Γ_comm_Q]; simp only [mul_assoc]

theorem Γ_comm_peirce_block_QP :
    T.Γ * (T.Q * pert.Δ_pert * T.P) = (T.Q * pert.Δ_pert * T.P) * T.Γ := by
  calc T.Γ * (T.Q * pert.Δ_pert * T.P)
      = (T.Γ * T.Q) * pert.Δ_pert * T.P := by simp only [mul_assoc]
    _ = (T.Q * T.Γ) * pert.Δ_pert * T.P := by rw [T.Γ_comm_Q]
    _ = T.Q * (T.Γ * pert.Δ_pert) * T.P := by simp only [mul_assoc]
    _ = T.Q * (pert.Δ_pert * T.Γ) * T.P := by rw [pert.Γ_comm_Δ_pert]
    _ = T.Q * pert.Δ_pert * (T.Γ * T.P) := by simp only [mul_assoc]
    _ = (T.Q * pert.Δ_pert * T.P) * T.Γ := by rw [T.Γ_comm_P]; simp only [mul_assoc]

/-- McKean–Singer vanishing persists under arbitrary odd chiral perturbations:
`Tr(Γ * Δ_V) = 0`. -/
theorem supertrace_Δ_pert_zero : Matrix.trace (T.Γ * pert.Δ_pert) = 0 := by
  unfold Δ_pert
  have h1 : Matrix.trace (T.Γ * (pert.D_pert * pert.D_pert)) =
      -Matrix.trace (T.Γ * (pert.D_pert * pert.D_pert)) := by
    calc Matrix.trace (T.Γ * (pert.D_pert * pert.D_pert))
        = Matrix.trace ((T.Γ * pert.D_pert) * pert.D_pert) := by rw [Matrix.mul_assoc]
      _ = Matrix.trace ((-pert.D_pert * T.Γ) * pert.D_pert) := by rw [pert.Γ_anticomm_D_pert]
      _ = -Matrix.trace (pert.D_pert * (T.Γ * pert.D_pert)) := by
          simp only [Matrix.neg_mul, Matrix.trace_neg, Matrix.mul_assoc]
      _ = -Matrix.trace ((T.Γ * pert.D_pert) * pert.D_pert) := by
          rw [Matrix.trace_mul_comm pert.D_pert (T.Γ * pert.D_pert)]
      _ = -Matrix.trace (T.Γ * (pert.D_pert * pert.D_pert)) := by rw [Matrix.mul_assoc]
  have h2 : (2 : ℂ) * Matrix.trace (T.Γ * (pert.D_pert * pert.D_pert)) = 0 := by
    rw [two_mul]
    exact add_eq_zero_iff_eq_neg.mpr h1
  exact (mul_eq_zero.mp h2).resolve_left two_ne_zero

/-- The even and odd chiral projectors `P_even = (1 + Γ)/2` and `P_odd = (1 - Γ)/2`
compatible with the Peirce `(P, Q)` split. -/
def P_even : Matrix n n ℂ := ((1 : ℂ) / 2) • (1 + T.Γ)
def P_odd  : Matrix n n ℂ := ((1 : ℂ) / 2) • (1 - T.Γ)

/-- Relative Berezinian induced by the chiral Hodge perturbation at spectral parameter `z`:
`Ber_rel(z) = det₊((z - Δ_V)(z - Δ)⁻¹) / det₋((z - Δ_V)(z - Δ)⁻¹)`,
where `det_±` restricts to `Π_±`. -/
def chiralRelativeBerezinian
    (detEven detOdd : Matrix n n ℂ → ℂ) (z : ℂ) : ℂ :=
  detEven ((z • 1 - pert.Δ_pert) * (z • 1 - T.hodgeLaplacian)⁻¹) /
  detOdd  ((z • 1 - pert.Δ_pert) * (z • 1 - T.hodgeLaplacian)⁻¹)

end ChiralHodgePerturbation

/-- **Finite Neumann Cavity Resolvent**:
for any nilpotent radical `N` (`N^k = 0`) and `z ≠ 0`, the resolvent `(z I - N²)⁻¹` is given
by the exact finite polynomial `∑_{j < k} z⁻¹^(j+1) • (N²)^j`. -/
theorem nilpotent_laplacian_neumann_resolvent
    (T : ChiralHodgeDrazinTriple n ℂ) {z : ℂ} (hz : z ≠ 0) :
    (z • (1 : Matrix n n ℂ) - T.N ^ 2) *
        (∑ j ∈ Finset.range T.k, (z⁻¹ ^ (j + 1)) • ((T.N ^ 2) ^ j)) = 1 := by
  let M : Matrix n n ℂ := T.N ^ 2
  have hMk : M ^ T.k = 0 := by
    dsimp only [M]
    have hNk : T.N ^ T.k = 0 := T.nilpotent_radical
    rw [← pow_mul, mul_comm 2 T.k, pow_mul, hNk, zero_pow two_ne_zero]
  have hmul :
      (z • (1 : Matrix n n ℂ) - M) *
          (∑ j ∈ Finset.range T.k, (z⁻¹ ^ (j + 1)) • (M ^ j)) =
        ∑ j ∈ Finset.range T.k, (z⁻¹ ^ j) • (M ^ j) -
          ∑ j ∈ Finset.range T.k, (z⁻¹ ^ (j + 1)) • (M ^ (j + 1)) := by
    rw [sub_mul, Finset.mul_sum, Finset.mul_sum]
    congr 1
    · refine Finset.sum_congr rfl fun j _ => ?_
      rw [Matrix.smul_mul, Matrix.one_mul, smul_smul, pow_succ',
        ← mul_assoc, mul_inv_cancel₀ hz, one_mul]
    · refine Finset.sum_congr rfl fun j _ => ?_
      rw [Matrix.mul_smul, ← pow_succ']
  rw [hmul, ← Finset.sum_sub_distrib,
    Finset.sum_range_sub' (fun j => (z⁻¹ ^ j) • (M ^ j)) T.k]
  simp only [pow_zero, one_smul]
  rw [hMk, smul_zero, sub_zero]

end ChiralPerturbation

end InfoGeometry.Physics.ChiralHodgePeircePerturbationBridge
