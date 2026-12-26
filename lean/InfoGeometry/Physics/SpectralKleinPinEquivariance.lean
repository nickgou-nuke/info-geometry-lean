/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/

import Mathlib.Analysis.Complex.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring
import InfoGeometry.Physics.RealCliffordModularSpectrum
import InfoGeometry.Physics.GradedSpectralBerezinian

set_option autoImplicit false

noncomputable section

namespace SpectralKleinPinEquivariance

open Matrix
open GradedSpectralBerezinian

/-- Swap the even and odd blocks of a balanced graded operator `D : GradedBlockOp n n`. -/
def swapBlocks {n : ℕ} (D : GradedBlockOp n n) : GradedBlockOp n n :=
  ⟨D.odd, D.even⟩

@[simp]
theorem swapBlocks_swapBlocks {n : ℕ} (D : GradedBlockOp n n) :
    swapBlocks (swapBlocks D) = D := rfl

/-- Odd block-swap negates the supertrace: `Str(K D K) = -Str(D)`. -/
theorem str_swapBlocks {n : ℕ} (D : GradedBlockOp n n) :
    (swapBlocks D).str = -D.str := by
  simp [swapBlocks, GradedBlockOp.str]

/-- Odd block-swap inverts the Berezinian: `Ber(K D K) = Ber(D)⁻¹`. -/
theorem ber_swapBlocks {n : ℕ} (D : GradedBlockOp n n) :
    (swapBlocks D).ber = (D.ber)⁻¹ := by
  simp [swapBlocks, GradedBlockOp.ber, inv_div]

/-- Conjugating even and odd blocks by invertible operators `U₀, U₁` preserves `Str` and `Ber`. -/
theorem str_conj {m n : ℕ} (D : GradedBlockOp m n)
    (U0 : Matrix (Fin m) (Fin m) ℂ) (U1 : Matrix (Fin n) (Fin n) ℂ)
    (h0 : IsUnit (Matrix.det U0)) (h1 : IsUnit (Matrix.det U1)) :
    (⟨U0 * D.even * U0⁻¹, U1 * D.odd * U1⁻¹⟩ : GradedBlockOp m n).str = D.str := by
  simp only [GradedBlockOp.str]
  have t0 : Matrix.trace (U0 * D.even * U0⁻¹) = Matrix.trace D.even := by
    rw [Matrix.trace_mul_cycle, Matrix.nonsing_inv_mul U0 h0, Matrix.one_mul]
  have t1 : Matrix.trace (U1 * D.odd * U1⁻¹) = Matrix.trace D.odd := by
    rw [Matrix.trace_mul_cycle, Matrix.nonsing_inv_mul U1 h1, Matrix.one_mul]
  rw [t0, t1]

theorem ber_conj {m n : ℕ} (D : GradedBlockOp m n)
    (U0 : Matrix (Fin m) (Fin m) ℂ) (U1 : Matrix (Fin n) (Fin n) ℂ)
    (h0 : Matrix.det U0 ≠ 0) (h1 : Matrix.det U1 ≠ 0) :
    (⟨U0 * D.even * U0⁻¹, U1 * D.odd * U1⁻¹⟩ : GradedBlockOp m n).ber = D.ber := by
  simp only [GradedBlockOp.ber, Matrix.det_mul, Matrix.det_nonsing_inv, Ring.inverse_eq_inv']
  field_simp [h0, h1]

/-- Klein–Pin parity sign `(-1)^r` on `r : ℤ` acting on the Berezinian by inversion when odd. -/
def kleinBerAct {n : ℕ} (r : ℤ) (D : GradedBlockOp n n) : GradedBlockOp n n :=
  if r % 2 = 0 then D else swapBlocks D

theorem kleinBerAct_ber {n : ℕ} (r : ℤ) (D : GradedBlockOp n n) :
    (kleinBerAct r D).ber = if r % 2 = 0 then D.ber else (D.ber)⁻¹ := by
  by_cases hr : r % 2 = 0
  · simp [kleinBerAct, hr]
  · simp [kleinBerAct, hr, ber_swapBlocks]

theorem kleinBerAct_str {n : ℕ} (r : ℤ) (D : GradedBlockOp n n) :
    (kleinBerAct r D).str = if r % 2 = 0 then D.str else -D.str := by
  by_cases hr : r % 2 = 0
  · simp [kleinBerAct, hr]
  · simp [kleinBerAct, hr, str_swapBlocks]

/-- Real Clifford grading `ε` on `ℝ^{n ⊕ n}` preserves block-diagonal operators `A ⊕ B`. -/
theorem doubledEpsilon_conj_blockDiag {n : ℕ} (A B : Matrix (Fin n) (Fin n) ℝ) :
    RealCliffordModularSpectrum.doubledEpsilon n *
      Matrix.fromBlocks A 0 0 B *
      RealCliffordModularSpectrum.doubledEpsilon n =
      Matrix.fromBlocks A 0 0 B := by
  unfold RealCliffordModularSpectrum.doubledEpsilon
  rw [Matrix.fromBlocks_multiply, Matrix.fromBlocks_multiply]
  simp

/-- Real Clifford involution `K = J * ε` swaps the two diagonal blocks of `A ⊕ B`. -/
theorem doubledK_conj_blockDiag {n : ℕ} (A B : Matrix (Fin n) (Fin n) ℝ) :
    RealCliffordModularSpectrum.doubledK n *
      Matrix.fromBlocks A 0 0 B *
      RealCliffordModularSpectrum.doubledK n =
      Matrix.fromBlocks B 0 0 A := by
  have hK : RealCliffordModularSpectrum.doubledK n = Matrix.fromBlocks 0 1 1 0 := by
    unfold RealCliffordModularSpectrum.doubledK
      RealCliffordModularSpectrum.doubledJ
      RealCliffordModularSpectrum.doubledEpsilon
    rw [Matrix.fromBlocks_multiply]
    simp
  rw [hK, Matrix.fromBlocks_multiply, Matrix.fromBlocks_multiply]
  simp

end SpectralKleinPinEquivariance
