/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/

import InfoGeometry.Canonical.ChiralHodgeDiracDrazinBridge
import Mathlib.Tactic.NormNum

set_option autoImplicit false

namespace InfoGeometry.Canonical.ChiralHodgePeircePerturbationBridge

open scoped BigOperators Matrix
open InfoGeometry.Canonical.ChiralHodgeDiracDrazinBridge

noncomputable section

section ChiralPerturbation

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- An odd chiral perturbation `(d', δ')` of a `ChiralHodgeDrazin (Matrix n n ℝ)` triple,
    preserving `Γ`-anticommutation `Γ V = -V Γ`. -/
structure ChiralHodgePerturbation (C : ChiralHodgeDrazin (Matrix n n ℝ)) where
  d' : Matrix n n ℝ
  δ' : Matrix n n ℝ
  gamma_anticomm_d' : C.Γ * d' = -(d' * C.Γ)
  gamma_anticomm_delta' : C.Γ * δ' = -(δ' * C.Γ)

namespace ChiralHodgePerturbation

variable {C : ChiralHodgeDrazin (Matrix n n ℝ)} (pert : ChiralHodgePerturbation C)

/-- Total odd perturbation `V = d' + δ'`. -/
def V : Matrix n n ℝ := pert.d' + pert.δ'

/-- Perturbed Dirac operator `D_V = D + V`. -/
def D_pert : Matrix n n ℝ := C.dirac + pert.V

/-- Perturbed Hodge Laplacian `Δ_V = (D + V)²`. -/
def Δ_pert : Matrix n n ℝ := pert.D_pert * pert.D_pert

/-- Laplacian perturbation `Δ_V - Δ`. -/
def Δ_diff : Matrix n n ℝ := pert.Δ_pert - C.laplacian

theorem gamma_anticomm_V : C.Γ * pert.V = -(pert.V * C.Γ) := by
  unfold V
  rw [mul_add, add_mul, pert.gamma_anticomm_d', pert.gamma_anticomm_delta', neg_add]

theorem gamma_anticomm_D_pert : C.Γ * pert.D_pert = -(pert.D_pert * C.Γ) := by
  unfold D_pert
  rw [mul_add, add_mul, C.gamma_anticomm_dirac, pert.gamma_anticomm_V, neg_add]

/-- `Δ_V` remains `Γ`-even: `Γ Δ_V = Δ_V Γ`. -/
theorem gamma_comm_Δ_pert : C.Γ * pert.Δ_pert = pert.Δ_pert * C.Γ := by
  unfold Δ_pert
  calc
    C.Γ * (pert.D_pert * pert.D_pert)
        = (C.Γ * pert.D_pert) * pert.D_pert := by rw [mul_assoc]
    _ = (-(pert.D_pert * C.Γ)) * pert.D_pert := by rw [pert.gamma_anticomm_D_pert]
    _ = -(pert.D_pert * (C.Γ * pert.D_pert)) := by rw [neg_mul, mul_assoc]
    _ = -(pert.D_pert * (-(pert.D_pert * C.Γ))) := by rw [pert.gamma_anticomm_D_pert]
    _ = (pert.D_pert * pert.D_pert) * C.Γ := by rw [mul_neg, neg_neg, mul_assoc]

theorem gamma_comm_Δ_diff : C.Γ * pert.Δ_diff = pert.Δ_diff * C.Γ := by
  unfold Δ_diff
  rw [mul_sub, sub_mul, pert.gamma_comm_Δ_pert, C.gamma_comm_laplacian]

/-- Every Peirce block `X Δ_V Y` (`X, Y ∈ {P, Q}`) commutes with `Γ`. -/
theorem gamma_comm_peirce_PP :
    C.Γ * (C.activeProj * pert.Δ_pert * C.activeProj) =
      (C.activeProj * pert.Δ_pert * C.activeProj) * C.Γ := by
  calc
    C.Γ * (C.activeProj * pert.Δ_pert * C.activeProj)
        = (C.Γ * C.activeProj) * pert.Δ_pert * C.activeProj := by simp only [mul_assoc]
    _ = (C.activeProj * C.Γ) * pert.Δ_pert * C.activeProj := by rw [C.gamma_comm_activeProj]
    _ = C.activeProj * (C.Γ * pert.Δ_pert) * C.activeProj := by simp only [mul_assoc]
    _ = C.activeProj * (pert.Δ_pert * C.Γ) * C.activeProj := by rw [pert.gamma_comm_Δ_pert]
    _ = C.activeProj * pert.Δ_pert * (C.Γ * C.activeProj) := by simp only [mul_assoc]
    _ = (C.activeProj * pert.Δ_pert * C.activeProj) * C.Γ := by
          rw [C.gamma_comm_activeProj]; simp only [mul_assoc]

theorem gamma_comm_peirce_QQ :
    C.Γ * (C.harmonicProj * pert.Δ_pert * C.harmonicProj) =
      (C.harmonicProj * pert.Δ_pert * C.harmonicProj) * C.Γ := by
  calc
    C.Γ * (C.harmonicProj * pert.Δ_pert * C.harmonicProj)
        = (C.Γ * C.harmonicProj) * pert.Δ_pert * C.harmonicProj := by simp only [mul_assoc]
    _ = (C.harmonicProj * C.Γ) * pert.Δ_pert * C.harmonicProj := by rw [C.gamma_comm_harmonicProj]
    _ = C.harmonicProj * (C.Γ * pert.Δ_pert) * C.harmonicProj := by simp only [mul_assoc]
    _ = C.harmonicProj * (pert.Δ_pert * C.Γ) * C.harmonicProj := by rw [pert.gamma_comm_Δ_pert]
    _ = C.harmonicProj * pert.Δ_pert * (C.Γ * C.harmonicProj) := by simp only [mul_assoc]
    _ = (C.harmonicProj * pert.Δ_pert * C.harmonicProj) * C.Γ := by
          rw [C.gamma_comm_harmonicProj]; simp only [mul_assoc]

theorem gamma_comm_peirce_PQ :
    C.Γ * (C.activeProj * pert.Δ_pert * C.harmonicProj) =
      (C.activeProj * pert.Δ_pert * C.harmonicProj) * C.Γ := by
  calc
    C.Γ * (C.activeProj * pert.Δ_pert * C.harmonicProj)
        = (C.Γ * C.activeProj) * pert.Δ_pert * C.harmonicProj := by simp only [mul_assoc]
    _ = (C.activeProj * C.Γ) * pert.Δ_pert * C.harmonicProj := by rw [C.gamma_comm_activeProj]
    _ = C.activeProj * (C.Γ * pert.Δ_pert) * C.harmonicProj := by simp only [mul_assoc]
    _ = C.activeProj * (pert.Δ_pert * C.Γ) * C.harmonicProj := by rw [pert.gamma_comm_Δ_pert]
    _ = C.activeProj * pert.Δ_pert * (C.Γ * C.harmonicProj) := by simp only [mul_assoc]
    _ = (C.activeProj * pert.Δ_pert * C.harmonicProj) * C.Γ := by
          rw [C.gamma_comm_harmonicProj]; simp only [mul_assoc]

theorem gamma_comm_peirce_QP :
    C.Γ * (C.harmonicProj * pert.Δ_pert * C.activeProj) =
      (C.harmonicProj * pert.Δ_pert * C.activeProj) * C.Γ := by
  calc
    C.Γ * (C.harmonicProj * pert.Δ_pert * C.activeProj)
        = (C.Γ * C.harmonicProj) * pert.Δ_pert * C.activeProj := by simp only [mul_assoc]
    _ = (C.harmonicProj * C.Γ) * pert.Δ_pert * C.activeProj := by rw [C.gamma_comm_harmonicProj]
    _ = C.harmonicProj * (C.Γ * pert.Δ_pert) * C.activeProj := by simp only [mul_assoc]
    _ = C.harmonicProj * (pert.Δ_pert * C.Γ) * C.activeProj := by rw [pert.gamma_comm_Δ_pert]
    _ = C.harmonicProj * pert.Δ_pert * (C.Γ * C.activeProj) := by simp only [mul_assoc]
    _ = (C.harmonicProj * pert.Δ_pert * C.activeProj) * C.Γ := by
          rw [C.gamma_comm_activeProj]; simp only [mul_assoc]

/-- McKean–Singer vanishing persists under arbitrary odd chiral perturbations: `Tr(Γ Δ_V) = 0`. -/
theorem supertrace_Δ_pert_zero : Matrix.trace (C.Γ * pert.Δ_pert) = 0 := by
  have htr : Matrix.trace (C.Γ * pert.Δ_pert) = -Matrix.trace (C.Γ * pert.Δ_pert) := by
    unfold Δ_pert
    calc
      Matrix.trace (C.Γ * (pert.D_pert * pert.D_pert))
          = Matrix.trace ((C.Γ * pert.D_pert) * pert.D_pert) := by rw [mul_assoc]
      _ = Matrix.trace ((-(pert.D_pert * C.Γ)) * pert.D_pert) := by
            rw [pert.gamma_anticomm_D_pert]
      _ = -Matrix.trace (pert.D_pert * (C.Γ * pert.D_pert)) := by
            rw [neg_mul, Matrix.trace_neg, mul_assoc]
      _ = -Matrix.trace ((C.Γ * pert.D_pert) * pert.D_pert) := by
            rw [Matrix.trace_mul_comm pert.D_pert (C.Γ * pert.D_pert)]
      _ = -Matrix.trace (C.Γ * (pert.D_pert * pert.D_pert)) := by rw [mul_assoc]
  exact add_self_eq_zero.mp (eq_neg_iff_add_eq_zero.mp htr)

/-- Even and odd chiral projectors `P₊ = (1 + Γ)/2` and `P₋ = (1 - Γ)/2`. -/
def projEven (C : ChiralHodgeDrazin (Matrix n n ℝ)) : Matrix n n ℝ :=
  ((1 : ℝ) / 2) • (1 + C.Γ)

def projOdd (C : ChiralHodgeDrazin (Matrix n n ℝ)) : Matrix n n ℝ :=
  ((1 : ℝ) / 2) • (1 - C.Γ)

theorem projEven_add_projOdd : projEven C + projOdd C = 1 := by
  unfold projEven projOdd
  rw [← smul_add]
  have hsum : (1 + C.Γ) + (1 - C.Γ) = (2 : ℝ) • (1 : Matrix n n ℝ) := by
    rw [two_smul]; abel
  rw [hsum, smul_smul]
  norm_num

theorem projEven_idempotent : projEven C * projEven C = projEven C := by
  unfold projEven
  rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul]
  have hsq : (1 + C.Γ) * (1 + C.Γ) = (2 : ℝ) • (1 + C.Γ) := by
    rw [add_mul, mul_add, mul_add, one_mul, mul_one, C.gamma_sq, two_smul]
    simp only [one_mul, mul_one, neg_smul, one_smul]
    abel
  rw [hsq, smul_smul]
  norm_num

theorem projOdd_idempotent : projOdd C * projOdd C = projOdd C := by
  unfold projOdd
  rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul]
  have hsq : (1 - C.Γ) * (1 - C.Γ) = (2 : ℝ) • (1 - C.Γ) := by
    rw [sub_mul, mul_sub, mul_sub, one_mul, mul_one, C.gamma_sq, two_smul]
    simp only [one_mul, mul_one, neg_smul, one_smul]
    abel
  rw [hsq, smul_smul]
  norm_num

theorem projEven_mul_projOdd : projEven C * projOdd C = 0 := by
  unfold projEven projOdd
  rw [Matrix.smul_mul, Matrix.mul_smul]
  have hprod : (1 + C.Γ) * (1 - C.Γ) = 0 := by
    rw [add_mul, mul_sub, mul_sub, one_mul, mul_one, C.gamma_sq]
    simp only [one_mul, mul_one, neg_smul, one_smul]
    abel
  rw [hprod, smul_zero, smul_zero]

end ChiralHodgePerturbation

/-! ## 2. Finite Neumann Polynomial Resolvent on the Nilpotent Cavity `Q` -/

/-- Exact finite Neumann polynomial resolvent on the nilpotent harmonic cavity `Q`:
    for `Q² = Q`, `N Q = Q N = N`, `N^k = 0` (`1 ≤ k`), and `z ≠ 0`,
    `(z • Q - N) * R_rad(z) = Q`. -/
theorem cavity_neumann_resolvent_eq {n : Type*} [Fintype n] [DecidableEq n]
    {Q N : Matrix n n ℝ} {k : ℕ} (hk : 1 ≤ k)
    (hQ : Q * Q = Q) (hNQ : N * Q = N) (hQN : Q * N = N) (hNk : N ^ k = 0)
    {z : ℝ} (hz : z ≠ 0) :
    (z • Q - N) * harmonicRadResolvent N Q k z = Q := by
  unfold harmonicRadResolvent
  rw [sub_mul, Finset.mul_sum, Finset.mul_sum]
  have hterm1 :
      (∑ j ∈ Finset.range k, (z • Q) * ((z ^ (j + 1))⁻¹ • (N ^ j * Q))) =
        ∑ j ∈ Finset.range k, (z ^ j)⁻¹ • (N ^ j * Q) := by
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, pow_succ', mul_inv,
        ← mul_assoc z (z⁻¹) _, mul_inv_cancel₀ hz, one_mul]
    congr 1
    cases j with
    | zero => simp [hQ]
    | succ m => rw [pow_succ', ← Matrix.mul_assoc Q, ← Matrix.mul_assoc Q, hQN]
  have hterm2 :
      (∑ j ∈ Finset.range k, N * ((z ^ (j + 1))⁻¹ • (N ^ j * Q))) =
        ∑ j ∈ Finset.range k, (z ^ (j + 1))⁻¹ • (N ^ (j + 1) * Q) := by
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Matrix.mul_smul, ← mul_assoc, ← pow_succ']
  rw [hterm1, hterm2]
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk
  rw [Finset.sum_range_succ (fun j => (z ^ (j + 1))⁻¹ • (N ^ (j + 1) * Q)) m,
      hNk, zero_mul, smul_zero, add_zero]
  rw [Finset.sum_range_succ' (fun j => (z ^ j)⁻¹ • (N ^ j * Q)) m]
  simp [sub_eq_add_neg]

/-! ## 3. Constructive Perturbation Witness & Non-Commutativity -/

/-- Zero-perturbation inhabitant of `ChiralHodgePerturbation pauliChiralHodge`. -/
def zeroPerturbation : ChiralHodgePerturbation pauliChiralHodge where
  d' := 0
  δ' := 0
  gamma_anticomm_d' := by simp
  gamma_anticomm_delta' := by simp

theorem peirce_pert_noncomm_witness :
    ∃ A B : Matrix (Fin 2) (Fin 2) ℝ, A * B ≠ B * A :=
  pauliChiralHodge_noncomm

end ChiralPerturbation

end
end InfoGeometry.Canonical.ChiralHodgePeircePerturbationBridge
