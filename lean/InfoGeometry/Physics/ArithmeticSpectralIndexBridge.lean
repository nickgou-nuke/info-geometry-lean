/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/

import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Tactic.Ring
import InfoGeometry.Physics.GradedSpectralBerezinian
import InfoGeometry.Physics.SpectralKleinPinEquivariance

set_option autoImplicit false

noncomputable section

namespace ArithmeticSpectralIndexBridge

open Matrix
open scoped BigOperators
open GradedSpectralBerezinian

/-- Finite-dimensional supersymmetric McKean–Singer heat-kernel supertrace:
    `k₀` zero-modes in the even sector, `k₁` zero-modes in the odd sector,
    and `m` paired nonzero eigenvalues `λ : Fin m → ℂ`. -/
def susyHeatSupertrace {k₀ k₁ m : ℕ} (lam : Fin m → ℂ) (t : ℂ) : ℂ :=
  ((k₀ : ℂ) + ∑ _ : Fin m, Complex.exp (-t * lam _)) -
    ((k₁ : ℂ) + ∑ _ : Fin m, Complex.exp (-t * lam _))

/-- **McKean–Singer Cancellation Theorem**:
    Paired nonzero eigenvalues cancel identically in the supertrace, leaving the
    time-independent Witten index `k₀ - k₁`. -/
theorem susyHeatSupertrace_eq_index {k₀ k₁ m : ℕ} (lam : Fin m → ℂ) (t : ℂ) :
    susyHeatSupertrace (k₀ := k₀) (k₁ := k₁) lam t = (k₀ : ℂ) - (k₁ : ℂ) := by
  unfold susyHeatSupertrace
  ring

/-- Graded characteristic Berezinian of a paired supersymmetric spectrum:
    paired eigenvalues cancel, leaving `z^{k₀ - k₁}`. -/
theorem charBer_paired_susy_eq {k₀ k₁ m : ℕ} (lam : Fin m → ℂ) (z : ℂ)
    (hprod : ∏ i : Fin m, (z - lam i) ≠ 0) (hz : z ≠ 0) :
    (∏ _ : Fin k₀, z) * (∏ i : Fin m, (z - lam i)) /
      ((∏ _ : Fin k₁, z) * (∏ i : Fin m, (z - lam i))) =
      z ^ k₀ / z ^ k₁ := by
  simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  field_simp [hprod, hz]

/-- Spectral flow sign across `k` simple zero-crossings: `(-1)^k`. -/
def spectralFlowSign (k : ℤ) : ℤ :=
  if k % 2 = 0 then 1 else -1

@[simp]
theorem spectralFlowSign_sq (k : ℤ) : spectralFlowSign k * spectralFlowSign k = 1 := by
  by_cases hk : k % 2 = 0 <;> simp [spectralFlowSign, hk]

/-- Compatibility between Klein–Pin block-swap parity and spectral-flow sign:
    swapping blocks (`r` odd) negates the supertrace and inverts the Berezinian. -/
theorem klein_index_parity_compatibility {n : ℕ} (r : ℤ) (D : GradedBlockOp n n) :
    (SpectralKleinPinEquivariance.kleinBerAct r D).str =
      (spectralFlowSign r : ℂ) * D.str := by
  rw [SpectralKleinPinEquivariance.kleinBerAct_str]
  by_cases hr : r % 2 = 0
  · simp [spectralFlowSign, hr]
  · simp [spectralFlowSign, hr]

end ArithmeticSpectralIndexBridge
