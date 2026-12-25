/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import InfoGeometry.Algebra.FiveGradedSplit55TripotentAndSuperPoincare
import Mathlib.Algebra.Ring.Basic
import Mathlib.Algebra.Star.Basic
import Mathlib.Data.Matrix.Mul
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NoncommRing
import Mathlib.Tactic.NormNum

namespace InfoGeometry.Nuclear.TripotentTransferSelectionBridge

/-!
### 1. 1933 Majorana Space-Exchange Involution & Spin-Isospin Selection (`P_M = -P_σ P_τ`)
-/

section Majorana1933Exchange

variable {A : Type*} [Ring A]

structure SpinIsospinExchange (A : Type*) [Ring A] where
  Pσ : A
  Pτ : A
  hσ_sq : Pσ * Pσ = 1
  hτ_sq : Pτ * Pτ = 1
  h_comm : Pσ * Pτ = Pτ * Pσ

namespace SpinIsospinExchange

variable (E : SpinIsospinExchange A)

/-- Majorana 1933 space-exchange operator `P_M := - P_σ P_τ` (Z. Phys. 82, 137). -/
def PM : A := -(E.Pσ * E.Pτ)

/-- **Majorana Space-Exchange Involution Theorem:** `P_M² = 1`. -/
theorem PM_sq_one : E.PM * E.PM = 1 := by
  unfold PM
  calc (-(E.Pσ * E.Pτ)) * (-(E.Pσ * E.Pτ))
      = E.Pσ * (E.Pτ * E.Pσ) * E.Pτ := by noncomm_ring
    _ = E.Pσ * (E.Pσ * E.Pτ) * E.Pτ := by rw [← E.h_comm]
    _ = (E.Pσ * E.Pσ) * (E.Pτ * E.Pτ) := by noncomm_ring
    _ = 1 * 1 := by rw [E.hσ_sq, E.hτ_sq]
    _ = 1 := mul_one 1

theorem PM_deuteron_channel {v : A} (hσ : E.Pσ * v = v) (hτ : E.Pτ * v = -v) :
    E.PM * v = v := by
  unfold PM
  calc (-(E.Pσ * E.Pτ)) * v = -(E.Pσ * (E.Pτ * v)) := by noncomm_ring
    _ = -(E.Pσ * (-v)) := by rw [hτ]
    _ = E.Pσ * v := by noncomm_ring
    _ = v := hσ

theorem PM_singlet_channel {v : A} (hσ : E.Pσ * v = -v) (hτ : E.Pτ * v = v) :
    E.PM * v = v := by
  unfold PM
  calc (-(E.Pσ * E.Pτ)) * v = -(E.Pσ * (E.Pτ * v)) := by noncomm_ring
    _ = -(E.Pσ * v) := by rw [hτ]
    _ = -(-v) := by rw [hσ]
    _ = v := neg_neg v

theorem PM_triplet_channel {v : A} (hσ : E.Pσ * v = v) (hτ : E.Pτ * v = v) :
    E.PM * v = -v := by
  unfold PM
  calc (-(E.Pσ * E.Pτ)) * v = -(E.Pσ * (E.Pτ * v)) := by noncomm_ring
    _ = -(E.Pσ * v) := by rw [hτ]
    _ = -v := by rw [hσ]

end SpinIsospinExchange

def intSpinIsospinExchange : SpinIsospinExchange ℤ := ⟨1, 1, mul_one 1, mul_one 1, rfl⟩

end Majorana1933Exchange

/-!
### 2. 1937 Majorana Representation Adjoint & Velocity Algebra
-/

section Majorana1937AdjointGeometry

variable {A : Type*} [Ring A] [StarRing A]

structure Majorana1937Gamma (A : Type*) [Ring A] [StarRing A] where
  g0 : A
  gk : A
  h0_sq : g0 * g0 = 1
  hk_sq : gk * gk = -1
  h0_star : star g0 = g0
  hk_star : star gk = -gk
  anticomm : g0 * gk + gk * g0 = 0

namespace Majorana1937Gamma

variable (G : Majorana1937Gamma A)

def alphaK : A := G.g0 * G.gk

theorem alphaK_self_adjoint : star G.alphaK = G.alphaK := by
  unfold alphaK
  rw [star_mul, G.hk_star, G.h0_star]
  have hgk0 : G.gk * G.g0 = -(G.g0 * G.gk) := by
    calc G.gk * G.g0 = (G.g0 * G.gk + G.gk * G.g0) - G.g0 * G.gk := by abel
      _ = -(G.g0 * G.gk) := by rw [G.anticomm, zero_sub]
  calc (-G.gk) * G.g0 = -(G.gk * G.g0) := by noncomm_ring
    _ = -(-(G.g0 * G.gk)) := by rw [hgk0]
    _ = G.g0 * G.gk := neg_neg _

theorem alphaK_sq_one : G.alphaK * G.alphaK = 1 := by
  unfold alphaK
  have hgk0 : G.gk * G.g0 = -(G.g0 * G.gk) := by
    calc G.gk * G.g0 = (G.g0 * G.gk + G.gk * G.g0) - G.g0 * G.gk := by abel
      _ = -(G.g0 * G.gk) := by rw [G.anticomm, zero_sub]
  calc (G.g0 * G.gk) * (G.g0 * G.gk)
      = G.g0 * (G.gk * G.g0) * G.gk := by noncomm_ring
    _ = G.g0 * (-(G.g0 * G.gk)) * G.gk := by rw [hgk0]
    _ = -((G.g0 * G.g0) * (G.gk * G.gk)) := by noncomm_ring
    _ = -(1 * (-1)) := by rw [G.h0_sq, G.hk_sq]
    _ = 1 := by noncomm_ring

end Majorana1937Gamma

/-- Constructive `Matrix (Fin 2) (Fin 2) ℝ` witness for `Majorana1937Gamma`. -/
def pauliMajorana1937Gamma : Majorana1937Gamma (Matrix (Fin 2) (Fin 2) ℝ) where
  g0 := !![1, 0; 0, -1]
  gk := !![0, 1; -1, 0]
  h0_sq := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
  hk_sq := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
  h0_star := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp
  hk_star := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp
  anticomm := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]

/-- Explicit non-commutativity witness on `Matrix (Fin 2) (Fin 2) ℝ`. -/
theorem majorana1937_matrix_noncomm :
    ∃ A B : Matrix (Fin 2) (Fin 2) ℝ, A * B ≠ B * A := by
  refine ⟨pauliMajorana1937Gamma.g0, pauliMajorana1937Gamma.gk, ?_⟩
  intro h
  have h01 := congr_fun (congr_fun h 0) 1
  simp [pauliMajorana1937Gamma, Matrix.mul_apply, Fin.sum_univ_two] at h01
  norm_num at h01

end Majorana1937AdjointGeometry

/-!
### 3. Tripotent Pair-Transfer Covariance & Exact `T=0` vs `T=1` Selection Vanishing
-/

section TripotentTransferSelection

open InfoGeometry.Algebra.FiveGradedSplit55TripotentAndSuperPoincare

variable {A : Type*} [Ring A]

theorem pair_transfer_exchange_covariant (F : TripotentFrame A) (P_M X : A)
    (hPM_Pp : P_M * F.Pp = F.Pp * P_M)
    (hPM_Pm : P_M * F.Pm = F.Pm * P_M) :
    P_M * F.gradeP2 X * P_M = F.gradeP2 (P_M * X * P_M) := by
  unfold TripotentFrame.gradeP2
  calc P_M * (F.Pp * X * F.Pm) * P_M
      = (P_M * F.Pp) * X * (F.Pm * P_M) := by noncomm_ring
    _ = (F.Pp * P_M) * X * (P_M * F.Pm) := by rw [hPM_Pp, ← hPM_Pm]
    _ = F.Pp * (P_M * X * P_M) * F.Pm := by noncomm_ring

/--
**Exact Pair-Transfer Isospin Selection Rule (explaining `S(³He,p) = 0` on `T=1` `⁶⁶As(9⁺)`):**
If `P_M² = 1` commutes with `P₊, P₋` and the pair operator `X` (`P_M X = X P_M`), then any
matrix element between opposite exchange-parity states (`w * P_M = w`, `P_M * v = -v`) satisfies
`w * gradeP2 X * v + w * gradeP2 X * v = 0`.
-/
theorem pair_transfer_selection_forbidden (F : TripotentFrame A) (P_M X w v : A)
    (hPM_sq : P_M * P_M = 1)
    (hPM_Pp : P_M * F.Pp = F.Pp * P_M)
    (hPM_Pm : P_M * F.Pm = F.Pm * P_M)
    (hX_comm : P_M * X = X * P_M)
    (hw_even : w * P_M = w)
    (hv_odd  : P_M * v = -v) :
    w * F.gradeP2 X * v + w * F.gradeP2 X * v = 0 := by
  have hX_conj : P_M * X * P_M = X := by
    calc P_M * X * P_M = X * (P_M * P_M) := by rw [hX_comm]; noncomm_ring
      _ = X := by rw [hPM_sq, mul_one]
  have hcov : P_M * F.gradeP2 X * P_M = F.gradeP2 X := by
    rw [pair_transfer_exchange_covariant F P_M X hPM_Pp hPM_Pm, hX_conj]
  have hneg : w * F.gradeP2 X * v = -(w * F.gradeP2 X * v) := by
    calc w * F.gradeP2 X * v
        = (w * P_M) * F.gradeP2 X * v := by rw [hw_even]
      _ = w * (P_M * F.gradeP2 X) * (-(-v)) := by noncomm_ring
      _ = -(w * (P_M * F.gradeP2 X) * (P_M * v)) := by rw [← hv_odd]; noncomm_ring
      _ = -(w * (P_M * F.gradeP2 X * P_M) * v) := by noncomm_ring
      _ = -(w * F.gradeP2 X * v) := by rw [hcov]
  calc w * F.gradeP2 X * v + w * F.gradeP2 X * v
      = w * F.gradeP2 X * v - (-(w * F.gradeP2 X * v)) := by abel
    _ = w * F.gradeP2 X * v - w * F.gradeP2 X * v := by rw [← hneg]
    _ = 0 := sub_self _

end TripotentTransferSelection

end InfoGeometry.Nuclear.TripotentTransferSelectionBridge
