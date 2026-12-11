/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/

import Mathlib.Data.Complex.Basic
import Mathlib.Data.Matrix.Basic
import Mathlib.Tactic

set_option autoImplicit false

/-!
# Newman--Penrose tetrad from a pair of two-component spinors

This file uses the explicit `(+---)` Pauli convention and constructs the
four complex bilinear vectors from a pair of spinors. It is finite-dimensional
algebra; it asserts no spin-group or differential-geometric transport result.
-/

namespace InfoGeometry.Canonical.TwinSpinorNewmanPenroseTetrad

open Matrix

def pauli : Fin 4 → Matrix (Fin 2) (Fin 2) ℂ
  | 0 => !![1, 0; 0, 1]
  | 1 => !![0, 1; 1, 0]
  | 2 => !![0, -Complex.I; Complex.I, 0]
  | 3 => !![1, 0; 0, -1]

def pauliBar : Fin 4 → Matrix (Fin 2) (Fin 2) ℂ
  | 0 => !![1, 0; 0, 1]
  | 1 => !![0, -1; -1, 0]
  | 2 => !![0, Complex.I; -Complex.I, 0]
  | 3 => !![-1, 0; 0, 1]

def spinFlip (Φ : Fin 2 → ℂ) : Fin 2 → ℂ :=
  ![starRingEnd ℂ (Φ 1), -starRingEnd ℂ (Φ 0)]

def ell (Ψ : Fin 2 → ℂ) (μ : Fin 4) : ℂ :=
  star Ψ ⬝ᵥ (pauli μ).mulVec Ψ

def nvec (Φ : Fin 2 → ℂ) (μ : Fin 4) : ℂ :=
  star (spinFlip Φ) ⬝ᵥ (pauli μ).mulVec (spinFlip Φ)

def mvec (Φ Ψ : Fin 2 → ℂ) (μ : Fin 4) : ℂ :=
  star Ψ ⬝ᵥ (pauli μ).mulVec (spinFlip Φ)

def mbarvec (Φ Ψ : Fin 2 → ℂ) (μ : Fin 4) : ℂ :=
  star (spinFlip Φ) ⬝ᵥ (pauli μ).mulVec Ψ

def minkDot (u v : Fin 4 → ℂ) : ℂ :=
  u 0 * v 0 - u 1 * v 1 - u 2 * v 2 - u 3 * v 3

def minkEta (μ ν : Fin 4) : ℂ :=
  if μ = ν then if μ = 0 then 1 else -1 else 0

/-- The backward Pauli current is the current of the spin-flipped spinor. -/
theorem nvec_eq_bar_current (Φ : Fin 2 → ℂ) (μ : Fin 4) :
    nvec Φ μ = star Φ ⬝ᵥ (pauliBar μ).mulVec Φ := by
  fin_cases μ <;>
    simp [nvec, spinFlip, pauli, pauliBar, dotProduct, Matrix.mulVec,
      Fin.sum_univ_two, Pi.star_apply, Complex.star_def] <;> ring

/-- The bilinear `(+---)` pairing of the four spinor-generated vectors has
the Newman--Penrose Gram matrix: all four vectors are null, the crossed
spinor products are orthogonal, and the two nonzero pairings are the spinor
overlap and its negative. -/
theorem np_inner_products (Φ Ψ : Fin 2 → ℂ) :
    minkDot (ell Ψ) (ell Ψ) = 0 ∧
    minkDot (nvec Φ) (nvec Φ) = 0 ∧
    minkDot (mvec Φ Ψ) (mvec Φ Ψ) = 0 ∧
    minkDot (mbarvec Φ Ψ) (mbarvec Φ Ψ) = 0 ∧
    minkDot (ell Ψ) (mvec Φ Ψ) = 0 ∧
    minkDot (ell Ψ) (mbarvec Φ Ψ) = 0 ∧
    minkDot (nvec Φ) (mvec Φ Ψ) = 0 ∧
    minkDot (nvec Φ) (mbarvec Φ Ψ) = 0 ∧
    minkDot (ell Ψ) (nvec Φ) =
      2 * (Complex.normSq (star Φ ⬝ᵥ Ψ) : ℂ) ∧
    minkDot (mvec Φ Ψ) (mbarvec Φ Ψ) =
      -(2 * (Complex.normSq (star Φ ⬝ᵥ Ψ) : ℂ)) := by
  have hnorm : (Complex.normSq (star Φ ⬝ᵥ Ψ) : ℂ) =
      starRingEnd ℂ (star Φ ⬝ᵥ Ψ) * (star Φ ⬝ᵥ Ψ) := by
    rw [mul_comm, Complex.mul_conj]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals
    try rw [hnorm]
    simp [minkDot, ell, nvec, mvec, mbarvec, spinFlip, pauli,
      dotProduct, Matrix.mulVec, Fin.sum_univ_two, Pi.star_apply,
      Complex.star_def, map_add, map_mul, map_neg, Complex.conj_conj,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons] <;>
    ring_nf <;> simp [Complex.I_sq] <;> ring

end InfoGeometry.Canonical.TwinSpinorNewmanPenroseTetrad
