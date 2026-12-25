/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/

import InfoGeometry.OperatorAlgebra.ModularTimescaleDuality
import InfoGeometry.OperatorAlgebra.NewtonSchulzClineDrazinBridge
import InfoGeometry.Canonical.TomitaMobiusCayleyBridge
import Mathlib.Analysis.Normed.Algebra.MatrixExponential
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NoncommRing
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Modular Timescale `Matrix.exp`, `Units` vs `IsUnit`, & Drazin Singular Horizon Audit

Audits the follow-up Modular Timescale T-Duality specification while reusing
`InfoGeometry.OperatorAlgebra.ModularTimescaleDuality` (`modular_exp_neg_mul_pos`,
`modular_conj_inverts_flow`, `cayley_rational_neg_inv`),
`InfoGeometry.Canonical.TomitaMobiusCayleyBridge` (`cayleySquash`), and
`InfoGeometry.OperatorAlgebra.NewtonSchulzClineDrazinBridge` (`drazinProj`,
`drazinProj_idem`) directly without duplication:

1. **`Matrix.exp` vs `NormedSpace.exp` Typeclass Audit**:
   `Matrix n n ℝ` has no global canonical `NormedRing`/`NormedAlgebra` instance in Mathlib
   (multiple norms exist). Importing `Mathlib.Analysis.Normed.Algebra.MatrixExponential` supplies
   `Matrix.exp_add_of_commute` and `Matrix.exp_units_conj` over `NormedSpace.exp` without a
   global norm instance, while `open scoped Norms.Operator` exposes the operator-norm instance
   required by `ModularTimescaleDuality.modular_exp_neg_mul_pos` and `modular_conj_inverts_flow`.
2. **`Units` vs `IsUnit` + `cayleySquash` Delegation + Missing `IsUnit (1 - G)` Counterexample**:
   Bridges `Units`-packaged `cayleySquash` to `ModularTimescaleDuality.cayley_rational_neg_inv`
   and `Prop`-based `IsUnit`, and shows `IsUnit (1 + G)` alone is insufficient (`G = 1 : ℝ`).
3. **Drazin Singular Horizon & Large-`τ` Limit**:
   Defines `cayleyDrazin G X_D = (1 - G) * X_D`, proves `2 * X_D - (1 + G) * X_D` and
   horizon-kernel annihilation `cayleyDrazin G X_D * (1 - (1 + G) * X_D) = 0`, and proves
   `cayley_large_tau_core_reflection` (`C(τ Ω) P → -P`, NOT `Ω^D`) together with explicit
   scalar (`Ω = 2`) and index-2 nilpotent (`!![0, 1; 0, 0]`) counterexamples.
-/

noncomputable section

namespace InfoGeometry.Nuclear.ModularTimescaleCayleyDrazinAudit

open InfoGeometry.OperatorAlgebra.ModularTimescaleDuality
open InfoGeometry.OperatorAlgebra.NewtonSchulzClineDrazinBridge
open InfoGeometry.Canonical.TomitaMobiusCayleyBridge

/-! ### 1. `Matrix.exp` vs `NormedSpace.exp` Typeclass Audit -/

section MatrixExponentialAudit

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- **Matrix Modular Timescale Inversion (`exp(-τ K) * exp(+τ K) = 1`)**:
Over `Matrix n n ℝ` (which lacks a global `NormedRing`/`NormedAlgebra` instance),
`Matrix.exp_add_of_commute` from `MatrixExponential` discharges the inverse law for
`NormedSpace.exp`. -/
theorem matrix_modularExp_neg_mul_pos_eq_one (K : Matrix n n ℝ) (τ : ℝ) :
    NormedSpace.exp ((-τ) • K) * NormedSpace.exp (τ • K) = 1 := by
  have hcomm : Commute ((-τ) • K) (τ • K) := (Commute.refl K).smul_left (-τ) |>.smul_right τ
  rw [← Matrix.exp_add_of_commute ((-τ) • K) (τ • K) hcomm, ← add_smul, neg_add_cancel,
    zero_smul, NormedSpace.exp_zero]

/-- Right-to-left matrix modular timescale inversion `exp(+τ K) * exp(-τ K) = 1`. -/
theorem matrix_modularExp_pos_mul_neg_eq_one (K : Matrix n n ℝ) (τ : ℝ) :
    NormedSpace.exp (τ • K) * NormedSpace.exp ((-τ) • K) = 1 := by
  have hcomm : Commute (τ • K) ((-τ) • K) := (Commute.refl K).smul_left τ |>.smul_right (-τ)
  rw [← Matrix.exp_add_of_commute (τ • K) ((-τ) • K) hcomm, ← add_smul, add_neg_cancel,
    zero_smul, NormedSpace.exp_zero]

/-- **Matrix Tomita–Krein Conjugation (`J * exp(-τ K) * J = exp(+τ K)`)**:
Uses `Matrix.exp_units_conj` without choosing a global norm on `Matrix n n ℝ`. -/
theorem matrix_modularConj_inverts_flow (J K : Matrix n n ℝ) (τ : ℝ)
    (hJ_sq : J * J = 1) (hJK : J * K * J = -K) :
    J * NormedSpace.exp ((-τ) • K) * J = NormedSpace.exp (τ • K) := by
  let uJ : (Matrix n n ℝ)ˣ := ⟨J, J, hJ_sq, hJ_sq⟩
  have hu : (uJ : Matrix n n ℝ) = J := rfl
  have hu_inv : (↑uJ⁻¹ : Matrix n n ℝ) = J := rfl
  have hconj := Matrix.exp_units_conj uJ ((-τ) • K)
  rw [hu, hu_inv] at hconj
  rw [← hconj]
  congr 1
  calc
    J * ((-τ) • K) * J = (-τ) • (J * K * J) := by
        rw [Matrix.mul_smul, Matrix.smul_mul]
    _ = (-τ) • (-K) := by rw [hJK]
    _ = τ • K := by rw [smul_neg, neg_smul, neg_neg]

/-- Under `open scoped Norms.Operator`, `Matrix n n ℝ` acquires `[NormedRing] [NormedAlgebra ℝ]
[CompleteSpace]`, so the abstract theorems of `ModularTimescaleDuality` apply directly. -/
theorem matrix_modularExp_via_operatorNorm_scope (J K : Matrix n n ℝ) (τ : ℝ)
    (hJ_sq : J * J = 1) (hJK : J * K * J = -K) :
    NormedSpace.exp ((-τ) • K) * NormedSpace.exp (τ • K) = 1 ∧
      J * NormedSpace.exp ((-τ) • K) * J = NormedSpace.exp (τ • K) := by
  open scoped Matrix.Norms.Operator in
  exact ⟨modular_exp_neg_mul_pos K τ, modular_conj_inverts_flow J K τ hJ_sq hJK⟩

end MatrixExponentialAudit

/-! ### 2. `Units` vs `IsUnit`, `cayleySquash` Delegation, & Missing `IsUnit (1 - G)` -/

section UnitsVsIsUnitAudit

variable {B : Type*} [Ring B]

/-- **`Units`-based Rational Cayley Inverse via `cayleySquash`**:
Delegates directly to `ModularTimescaleDuality.cayley_rational_neg_inv` with no re-proof. -/
theorem cayleySquash_neg_inv_of_units (G : B) (uPlus uMinus : Bˣ)
    (hPlus : (uPlus : B) = 1 + G) (hMinus : (uMinus : B) = 1 - G) :
    cayleySquash G uPlus * cayleySquash (-G) uMinus = 1 ∧
      cayleySquash (-G) uMinus * cayleySquash G uPlus = 1 := by
  have hP_L : (↑uPlus⁻¹ : B) * (1 + G) = 1 := by
    rw [← hPlus]; exact uPlus.inv_mul
  have hP_R : (1 + G) * (↑uPlus⁻¹ : B) = 1 := by
    rw [← hPlus]; exact uPlus.mul_inv
  have hM_L : (↑uMinus⁻¹ : B) * (1 - G) = 1 := by
    rw [← hMinus]; exact uMinus.inv_mul
  have hM_R : (1 - G) * (↑uMinus⁻¹ : B) = 1 := by
    rw [← hMinus]; exact uMinus.mul_inv
  have hrat := cayley_rational_neg_inv G (↑uPlus⁻¹ : B) (↑uMinus⁻¹ : B) hP_L hP_R hM_L hM_R
  simpa [cayleySquash, sub_neg_eq_add] using hrat

/-- **`Prop`-based `IsUnit` Cayley Bridge**:
Both `IsUnit (1 + G)` and `IsUnit (1 - G)` are required; extracting `Units` via `IsUnit.unit`
uses `Classical.choice`. -/
theorem cayley_neg_inv_of_isUnit (G : B)
    (hPlus : IsUnit (1 + G)) (hMinus : IsUnit (1 - G)) :
    cayleySquash G hPlus.unit * cayleySquash (-G) hMinus.unit = 1 ∧
      cayleySquash (-G) hMinus.unit * cayleySquash G hPlus.unit = 1 :=
  cayleySquash_neg_inv_of_units G hPlus.unit hMinus.unit hPlus.unit_spec hMinus.unit_spec

/-- **Counterexample (`IsUnit (1 + G)` alone is insufficient)**:
At `G = (1 : ℝ)`, `1 + G = 2` is a unit (`uPlus`), yet `¬ IsUnit (1 - G)` (`1 - 1 = 0`),
`cayleySquash 1 uPlus = 0`, and `cayleySquash 1 uPlus` admits NO right inverse of the form
`(1 + G) * r` (nor any right inverse at all). -/
theorem cayley_missing_isUnit_minus_counterexample :
    let G : ℝ := 1
    let uPlus : ℝˣ := ⟨2, 1 / 2, by norm_num, by norm_num⟩
    (uPlus : ℝ) = 1 + G ∧
      IsUnit (1 + G) ∧
      ¬ IsUnit (1 - G) ∧
      cayleySquash G uPlus = 0 ∧
      ∀ r : ℝ, cayleySquash G uPlus * ((1 + G) * r) ≠ 1 := by
  intro G uPlus
  have hu : (uPlus : ℝ) = 1 + G := by norm_num [G, uPlus]
  have hisPlus : IsUnit (1 + G) := ⟨uPlus, hu⟩
  have hnotMinus : ¬ IsUnit (1 - G) := by
    rw [show 1 - G = (0 : ℝ) by norm_num [G]]
    exact not_isUnit_zero
  have hcay : cayleySquash G uPlus = 0 := by
    simp [cayleySquash, G]
  refine ⟨hu, hisPlus, hnotMinus, hcay, ?_⟩
  intro r
  rw [hcay, zero_mul]
  norm_num

end UnitsVsIsUnitAudit

/-! ### 3. Drazin Singular Horizon Regularization & Large-`τ` Limit -/

section DrazinHorizonAudit

variable {B : Type*} [Ring B]

/-- Drazin-regularized Cayley transform `C^D(G) := (1 - G) * X^D` where `X^D` is a Drazin
(or outer) inverse of `X = 1 + G` across the Bruhat/Cayley horizon `det(1 + G) = 0`. -/
def cayleyDrazin (G X_D : B) : B :=
  (1 - G) * X_D

/-- Identity `cayleyDrazin G X_D = 2 * X_D - (1 + G) * X_D` in any associative ring. -/
theorem cayleyDrazin_eq_two_mul_sub_proj (G X_D : B) :
    let X := 1 + G
    cayleyDrazin G X_D = 2 * X_D - X * X_D := by
  intro X
  unfold cayleyDrazin
  dsimp [X]
  rw [← one_add_one_eq_two]
  noncomm_ring

/-- **Horizon Kernel Annihilation**:
Whenever `X_D` is an outer inverse of `X = 1 + G` (`X_D * X * X_D = X_D`), `cayleyDrazin G X_D`
annihilates the horizon nilpotent projector `1 - X * X_D` (`C^D(G) (1 - X X^D) = 0`), reusing
`NewtonSchulzClineDrazinBridge.drazinProj_idem`. -/
theorem cayleyDrazin_horizon_kernel_zero (G X_D : B)
    (houter : X_D * (1 + G) * X_D = X_D) :
    let X := 1 + G
    cayleyDrazin G X_D * (1 - X * X_D) = 0 := by
  intro X
  have hidem : drazinProj X X_D * drazinProj X X_D = drazinProj X X_D :=
    drazinProj_idem houter
  have hproj : (X * X_D) * (X * X_D) = X * X_D := hidem
  rw [cayleyDrazin_eq_two_mul_sub_proj G X_D]
  calc
    (2 * X_D - X * X_D) * (1 - X * X_D)
        = 2 * (X_D - X_D * X * X_D) - (X * X_D - (X * X_D) * (X * X_D)) := by
            rw [← one_add_one_eq_two]
            noncomm_ring
    _ = 2 * (X_D - X_D) - (X * X_D - X * X_D) := by rw [houter, hproj]
    _ = 0 := by noncomm_ring

/-- Off the Bruhat horizon (`IsUnit (1 + G)`), `cayleyDrazin` reduces to `cayleySquash`. -/
theorem cayleyDrazin_eq_cayleySquash_of_unit (G X_D : B) (uPlus : Bˣ)
    (hPlus : (uPlus : B) = 1 + G) (hXD : (1 + G) * X_D = 1) :
    cayleyDrazin G X_D = cayleySquash G uPlus := by
  have hinv : X_D = (↑uPlus⁻¹ : B) := by
    calc
      X_D = (↑uPlus⁻¹ : B) * ((uPlus : B) * X_D) := by
            rw [← mul_assoc, uPlus.inv_mul, one_mul]
      _ = (↑uPlus⁻¹ : B) * ((1 + G) * X_D) := by rw [hPlus]
      _ = (↑uPlus⁻¹ : B) := by rw [hXD, mul_one]
  unfold cayleyDrazin cayleySquash
  rw [hinv]

/-- **Large-`τ` Core Reflection Theorem (`C(τ Ω) P → -P`, NOT `Ω^D`)**:
Over any `[Ring B] [Algebra ℝ B]`, for `τ ≠ 0`, Drazin core projector `P := Ω * Ω_D = Ω_D * Ω`
(`Ω_D * Ω * Ω_D = Ω_D`), and `(1 + τ • Ω) * invPlus = 1 = invPlus * (1 + τ • Ω)`, setting
`invCore := (τ • Ω) * P * invPlus` proves:
1. `P * P = P` and `Ω_D * P = Ω_D`,
2. `P * invCore = invCore` and `(P + τ⁻¹ • Ω_D) * invCore = P`,
3. `(1 - τ • Ω) * invPlus * P = (τ⁻¹ • Ω_D - P) * invCore`,
showing that on the invertible Drazin core `P`, `C(τ Ω) P = (τ⁻¹ Ω^D - P)(P + τ⁻¹ Ω^D)⁻¹ → -P`
as `τ → ∞` (reflection across `P`), rather than `Ω^D`. -/
theorem cayley_large_tau_core_reflection [Algebra ℝ B]
    (Ω Ω_D invPlus : B) (τ : ℝ) (hτ : τ ≠ 0)
    (hcomm : Ω * Ω_D = Ω_D * Ω) (houter : Ω_D * Ω * Ω_D = Ω_D)
    (hL : invPlus * (1 + τ • Ω) = 1) (hR : (1 + τ • Ω) * invPlus = 1) :
    let P := drazinProj Ω Ω_D
    let invCore := (τ • Ω) * P * invPlus
    P * P = P ∧
      Ω_D * P = Ω_D ∧
      P * invCore = invCore ∧
      (P + τ⁻¹ • Ω_D) * invCore = P ∧
      (1 - τ • Ω) * invPlus * P = (τ⁻¹ • Ω_D - P) * invCore := by
  intro P invCore
  let T : B := τ • Ω
  let S : B := τ⁻¹ • Ω_D
  have hP_idem : P * P = P := drazinProj_idem houter
  have hOD_P : Ω_D * P = Ω_D := by
    dsimp [P, drazinProj]
    rw [← mul_assoc]
    exact houter
  have hP_comm_Omega : P * Ω = Ω * P := by
    dsimp [P, drazinProj]
    calc
      (Ω * Ω_D) * Ω = Ω * (Ω_D * Ω) := by rw [mul_assoc]
      _ = Ω * (Ω * Ω_D) := by rw [← hcomm]
  have hP_comm_T : P * T = T * P := by
    dsimp [T]
    rw [Algebra.mul_smul_comm, Algebra.smul_mul_assoc, hP_comm_Omega]
  have hP_comm_onePlus : (1 + T) * P = P * (1 + T) := by
    calc
      (1 + T) * P = P + T * P := by noncomm_ring
      _ = P + P * T := by rw [hP_comm_T]
      _ = P * (1 + T) := by noncomm_ring
  have hP_comm_invPlus : P * invPlus = invPlus * P := by
    calc
      P * invPlus = (invPlus * (1 + T)) * P * invPlus := by rw [hL, one_mul]
      _ = invPlus * ((1 + T) * P) * invPlus := by noncomm_ring
      _ = invPlus * (P * (1 + T)) * invPlus := by rw [hP_comm_onePlus]
      _ = invPlus * P * ((1 + T) * invPlus) := by noncomm_ring
      _ = invPlus * P := by rw [hR, mul_one]
  have hP_invCore : P * invCore = invCore := by
    change P * (T * P * invPlus) = T * P * invPlus
    calc
      P * (T * P * invPlus) = (P * T) * P * invPlus := by noncomm_ring
      _ = (T * P) * P * invPlus := by rw [hP_comm_T]
      _ = T * (P * P) * invPlus := by noncomm_ring
      _ = T * P * invPlus := by rw [hP_idem]
  have hST : S * T = P := by
    dsimp [S, T, P, drazinProj]
    rw [Algebra.smul_mul_assoc, Algebra.mul_smul_comm, smul_smul, inv_mul_cancel₀ hτ, one_smul]
    exact hcomm.symm
  have hcore_inv : (P + S) * invCore = P := by
    change (P + S) * (T * P * invPlus) = P
    calc
      (P + S) * (T * P * invPlus)
          = (P * T * P + S * T * P) * invPlus := by noncomm_ring
      _ = (T * (P * P) + P * P) * invPlus := by rw [hP_comm_T, hST, mul_assoc T P P]
      _ = (T * P + P) * invPlus := by rw [hP_idem]
      _ = (P * T + P) * invPlus := by rw [hP_comm_T]
      _ = P * ((1 + T) * invPlus) := by noncomm_ring
      _ = P := by rw [hR, mul_one]
  have hrefl : (1 - T) * invPlus * P = (S - P) * invCore := by
    change (1 - T) * invPlus * P = (S - P) * (T * P * invPlus)
    calc
      (1 - T) * invPlus * P
          = (1 - T) * (invPlus * P) := by rw [mul_assoc]
      _ = (1 - T) * (P * invPlus) := by rw [hP_comm_invPlus]
      _ = (P - T * P) * invPlus := by noncomm_ring
      _ = (P * P - P * T * P) * invPlus := by
            conv_rhs => rw [hP_comm_T, mul_assoc T P P, hP_idem]
      _ = (S * T * P - P * T * P) * invPlus := by rw [hST]
      _ = (S - P) * (T * P * invPlus) := by noncomm_ring
  exact ⟨hP_idem, hOD_P, hP_invCore, hcore_inv, hrefl⟩

/-- **Scalar Large-`τ` Counterexample (`Ω = 2`)**:
`C(τ · 2) = (1 - 2τ)/(1 + 2τ) = -1 + 2/(1 + 2τ) → -1 ≠ 1/2 = Ω⁻¹` as `τ → ∞`, and
for all `τ ≥ 1`, `C(τ · 2) < 0 < 1/2` (hence `≠ 1/2`). -/
theorem cayley_large_tau_scalar_counterexample (τ : ℝ) (hτ : 1 ≤ τ) :
    (1 - τ * 2) * (1 + τ * 2)⁻¹ = -1 + 2 * (1 + 2 * τ)⁻¹ ∧
      (1 - τ * 2) * (1 + τ * 2)⁻¹ < 0 ∧
      (1 - τ * 2) * (1 + τ * 2)⁻¹ ≠ (1 / 2 : ℝ) := by
  have hden : 1 + 2 * τ ≠ 0 := by linarith [hτ]
  have hden_pos : 0 < 1 + τ * 2 := by linarith [hτ]
  have hneg : (1 - τ * 2) * (1 + τ * 2)⁻¹ < 0 := by
    apply mul_neg_of_neg_of_pos
    · linarith [hτ]
    · exact inv_pos.mpr hden_pos
  refine ⟨?_, hneg, ?_⟩
  · rw [show 1 + τ * 2 = 1 + 2 * τ by ring]
    field_simp [hden]
    ring
  · linarith

/-- Standard index-2 nilpotent Jordan block `Ω = !![0, 1; 0, 0]`. -/
def nilpotentJordan2 : Matrix (Fin 2) (Fin 2) ℝ :=
  !![0, 1; 0, 0]

/-- Rank-1 diagonal projector `diag(1, 0)` in `Matrix (Fin 2) (Fin 2) ℝ`. -/
def proj00_mat2 : Matrix (Fin 2) (Fin 2) ℝ :=
  !![1, 0; 0, 0]

/-- Explicit Trap T16 non-commutativity witness on `Matrix (Fin 2) (Fin 2) ℝ`. -/
theorem nilpotentJordan2_noncomm_witness :
    nilpotentJordan2 * proj00_mat2 ≠ proj00_mat2 * nilpotentJordan2 := by
  intro h
  have h01 := congrArg (fun m : Matrix (Fin 2) (Fin 2) ℝ => m 0 1) h
  norm_num [nilpotentJordan2, proj00_mat2, Matrix.mul_apply, Fin.sum_univ_two] at h01

/-- **Index-2 Nilpotent Large-`τ` Linear Divergence (`C(τ Ω) = !![1, -2τ; 0, 1]`)**:
On `Ω = !![0, 1; 0, 0]` (`Ω² = 0`, `Ω^D = 0`), `C(τ Ω)` diverges linearly as `O(τ)` in the
`(0, 1)` entry rather than converging to `Ω^D = 0` or `-P = 0`. -/
theorem cayley_large_tau_nilpotent_divergence (τ : ℝ) :
    nilpotentJordan2 * nilpotentJordan2 = 0 ∧
      (1 + τ • nilpotentJordan2) * (1 - τ • nilpotentJordan2) = 1 ∧
      (1 - τ • nilpotentJordan2) * (1 + τ • nilpotentJordan2) = 1 ∧
      ∀ uPlus : (Matrix (Fin 2) (Fin 2) ℝ)ˣ,
        (uPlus : Matrix (Fin 2) (Fin 2) ℝ) = 1 + τ • nilpotentJordan2 →
        cayleySquash (τ • nilpotentJordan2) uPlus = !![1, -2 * τ; 0, 1] := by
  have hsq : nilpotentJordan2 * nilpotentJordan2 = 0 := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      norm_num [nilpotentJordan2, Matrix.mul_apply, Fin.sum_univ_two]
  let T : Matrix (Fin 2) (Fin 2) ℝ := τ • nilpotentJordan2
  have hT_sq : T * T = 0 := by
    dsimp [T]
    rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, hsq, smul_zero]
  have hLR : (1 + τ • nilpotentJordan2) * (1 - τ • nilpotentJordan2) = 1 := by
    change (1 + T) * (1 - T) = 1
    calc
      (1 + T) * (1 - T) = 1 - T * T := by noncomm_ring
      _ = 1 := by rw [hT_sq, sub_zero]
  have hRL : (1 - τ • nilpotentJordan2) * (1 + τ • nilpotentJordan2) = 1 := by
    change (1 - T) * (1 + T) = 1
    calc
      (1 - T) * (1 + T) = 1 - T * T := by noncomm_ring
      _ = 1 := by rw [hT_sq, sub_zero]
  refine ⟨hsq, hLR, hRL, ?_⟩
  intro uPlus hu
  have hinv : (↑uPlus⁻¹ : Matrix (Fin 2) (Fin 2) ℝ) = 1 - τ • nilpotentJordan2 := by
    calc
      (↑uPlus⁻¹ : Matrix (Fin 2) (Fin 2) ℝ)
          = (↑uPlus⁻¹ : Matrix (Fin 2) (Fin 2) ℝ) *
              ((1 + τ • nilpotentJordan2) * (1 - τ • nilpotentJordan2)) := by
            rw [hLR, mul_one]
      _ = ((↑uPlus⁻¹ : Matrix (Fin 2) (Fin 2) ℝ) * (uPlus : Matrix (Fin 2) (Fin 2) ℝ)) *
            (1 - τ • nilpotentJordan2) := by rw [hu, mul_assoc]
      _ = 1 - τ • nilpotentJordan2 := by rw [uPlus.inv_mul, one_mul]
  unfold cayleySquash
  rw [hinv]
  have hprod : (1 - τ • nilpotentJordan2) * (1 - τ • nilpotentJordan2) =
      1 - (2 * τ) • nilpotentJordan2 := by
    change (1 - T) * (1 - T) = 1 - (2 * τ) • nilpotentJordan2
    calc
      (1 - T) * (1 - T) = 1 - (T + T) + T * T := by noncomm_ring
      _ = 1 - (T + T) := by rw [hT_sq, add_zero]
      _ = 1 - (2 * τ) • nilpotentJordan2 := by
            dsimp [T]
            rw [← add_smul, show τ + τ = 2 * τ by ring]
  rw [hprod]
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [nilpotentJordan2, Matrix.sub_apply, Matrix.one_apply, Matrix.smul_apply, smul_eq_mul]

end DrazinHorizonAudit

end InfoGeometry.Nuclear.ModularTimescaleCayleyDrazinAudit
