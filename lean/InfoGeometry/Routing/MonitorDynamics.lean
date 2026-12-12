/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import InfoGeometry.Core.PeirceCompressionDefect
import Mathlib.Data.Matrix.Basic
import Mathlib.Tactic

/-!
# Noncommutative Monitor Dynamics, Peirce Excursion, and Commutative Collapse

Applies `InfoGeometry.Core.PeirceCompressionDefect` to an internal state
evolution operator `T` observed through an idempotent monitor projection `P`:

1. `firstOrder_invisible_twoStep_excursion`:
   whenever a transition step `T` has zero first-order monitor shadow (`P * T * P = 0`),
   the two-step shadow `P * (T * T) * P` equals `P * T * (1 - P) * T * P` —
   traveling exclusively through the hidden complementary channel `(1 - P)`.
2. `oddParity_secondOrder_return`:
   any involutive parity operator `Z` (`Z^2 = 1`) exchanging `P` and `1 - P`
   (`P * Z = Z * (1 - P)`) has `P * Z * P = 0` at first order while returning
   full norm `P * Z * (1 - P) * Z * P = P` at second order.
3. `faithful_monitor_iff_defect_zero`:
   sequential composition of monitored transitions commutes with projection `P`
   precisely when the complementary Peirce defect vanishes.
4. `exists_noncomm_monitorDynamics` & `pauli_excursion_witness`:
   explicit `2 × 2` real matrix counterexample separating 1-step invisibility from
   2-step hidden return.
-/

namespace InfoGeometry.Routing.MonitorDynamics

open InfoGeometry.Core.PeirceCompressionDefect

section OperatorExcursion

variable {A : Type*} [Ring A]

/-- Observable shadow `P * T * P` of an operator `T` under projection `P`. -/
def shadow (P T : A) : A := P * T * P

/-- Complementary-channel return `P * T₁ * (1 - P) * T₂ * P`. -/
def excursion (P T₁ T₂ : A) : A := P * T₁ * (1 - P) * T₂ * P

/-- Two-step compression defect identity specialized from `compression_mul_defect`. -/
theorem shadow_mul_sub (P T₁ T₂ : A) (hP : P * P = P) :
    shadow P (T₁ * T₂) - shadow P T₁ * shadow P T₂ = excursion P T₁ T₂ := by
  simpa [shadow, excursion] using compression_mul_defect P T₁ T₂ hP

/-- **Peirce Hidden-Channel Return:** A step invisible to the first-order monitor
(`P * T * P = 0`) can still produce nonzero second-order return `P * (T * T) * P`,
driven purely by the omitted sector `1 - P`. -/
theorem firstOrder_invisible_twoStep_excursion (P T : A)
    (hP : P * P = P) (hInv : shadow P T = 0) :
    shadow P (T * T) = excursion P T T := by
  have h := shadow_mul_sub P T T hP
  rw [hInv, zero_mul, sub_zero] at h
  exact h

/-- **Graded Involution Second-Order Return:** An involution `Z` (`Z * Z = 1`) that
intertwines `P` with `1 - P` (`P * Z = Z * (1 - P)`) vanishes at first order
(`shadow P Z = 0`) and returns `P` through the omitted sector at second order. -/
theorem oddParity_secondOrder_return (P Z : A)
    (hP : P * P = P) (hZ : Z * Z = 1) (hSwap : P * Z = Z * (1 - P)) :
    shadow P Z = 0 ∧ excursion P Z Z = P := by
  have hQP : (1 - P) * P = 0 := by
    calc
      (1 - P) * P = P - P * P := by noncomm_ring
      _ = 0 := by rw [hP, sub_self]
  have hshad : shadow P Z = 0 := by
    calc
      P * Z * P = Z * ((1 - P) * P) := by rw [hSwap, mul_assoc]
      _ = 0 := by rw [hQP, mul_zero]
  have hQQ : (1 - P) * (1 - P) = 1 - P := by
    calc
      (1 - P) * (1 - P) = 1 - 2 • P + P * P := by noncomm_ring
      _ = 1 - P := by rw [hP, two_smul]; abel
  have hex : excursion P Z Z = P := by
    calc
      P * Z * (1 - P) * Z * P
          = (Z * (1 - P)) * (1 - P) * Z * P := by rw [hSwap]
      _ = Z * ((1 - P) * (1 - P)) * Z * P := by simp only [mul_assoc]
      _ = Z * (1 - P) * Z * P := by rw [hQQ]
      _ = (P * Z) * Z * P := by rw [← hSwap]
      _ = P * (Z * Z) * P := by simp only [mul_assoc]
      _ = P := by rw [hZ, mul_one, hP]
  exact ⟨hshad, hex⟩

/-- Faithful two-step monitor composition holds iff the complementary excursion vanishes. -/
theorem faithful_monitor_iff_excursion_zero (P T₁ T₂ : A) (hP : P * P = P) :
    shadow P (T₁ * T₂) = shadow P T₁ * shadow P T₂ ↔ excursion P T₁ T₂ = 0 := by
  rw [← sub_eq_zero, shadow_mul_sub P T₁ T₂ hP]

end OperatorExcursion

section MatrixWitness

open scoped Matrix

/-- Concrete `2 × 2` model projection onto the first coordinate (`diag(1, 0)`). -/
def proj00 : Matrix (Fin 2) (Fin 2) ℝ := !![1, 0; 0, 0]

/-- Concrete `2 × 2` Pauli bit-flip involution coupling observable and hidden sectors. -/
def pauliX : Matrix (Fin 2) (Fin 2) ℝ := !![0, 1; 1, 0]

theorem proj00_idem : proj00 * proj00 = proj00 := by
  ext i j
  fin_cases i <;> fin_cases j <;> norm_num [proj00, Matrix.mul_apply]

theorem pauliX_invol : pauliX * pauliX = (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
  ext i j
  fin_cases i <;> fin_cases j <;> norm_num [pauliX, Matrix.mul_apply]

theorem proj00_pauliX_swap : proj00 * pauliX = pauliX * (1 - proj00) := by
  ext i j
  fin_cases i <;> fin_cases j <;> norm_num [proj00, pauliX, Matrix.mul_apply]

/-- Explicit witness of first-order monitor invisibility (`shadow proj00 pauliX = 0`) paired
with full second-order hidden return (`excursion proj00 pauliX pauliX = proj00 ≠ 0`) and
non-commutativity of the monitor algebra. -/
theorem pauli_excursion_witness :
    shadow proj00 pauliX = 0 ∧
      excursion proj00 pauliX pauliX = proj00 ∧
      excursion proj00 pauliX pauliX ≠ 0 ∧
      proj00 * pauliX ≠ pauliX * proj00 := by
  have hret := oddParity_secondOrder_return proj00 pauliX proj00_idem pauliX_invol proj00_pauliX_swap
  have hne : proj00 ≠ 0 := by
    intro h
    have h00 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℝ => M 0 0) h
    norm_num [proj00] at h00
  have hnc : proj00 * pauliX ≠ pauliX * proj00 := by
    intro h
    have h01 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℝ => M 0 1) h
    norm_num [proj00, pauliX, Matrix.mul_apply] at h01
  have hExNe : excursion proj00 pauliX pauliX ≠ 0 := by
    rw [hret.2]
    exact hne
  exact ⟨hret.1, hret.2, hExNe, hnc⟩

end MatrixWitness

end InfoGeometry.Routing.MonitorDynamics
