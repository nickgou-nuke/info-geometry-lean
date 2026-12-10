/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/

import Mathlib.Data.Matrix.Basic
import Mathlib.Data.Matrix.Block
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.NoncommRing
set_option autoImplicit false

/-!
# Finite generalized HFB density blocks

This owner records the finite matrix algebra for a real generalized density
with the conventional lower-left block `κᵀ` and lower-right block `1 - ρᵀ`.
It proves the exact block expansion of its square. The identity does not by
itself identify the matrix with a point of an orthogonal Grassmannian, nor does
it prove a variational or spectral statement.

The transpose convention matters: when `κ` is skew, `κᵀ = -κ`; using
`-κᵀ` in the lower-left block changes the sign of the top-left idempotency
equation.
-/

namespace InfoGeometry.Physics.NuclearHFBGeneralizedDensity

open Matrix

variable {n : Type*} [DecidableEq n]

/-- Real generalized HFB density in the block convention
`[[ρ, κ], [κᵀ, 1 - ρᵀ]]`. -/
def generalizedDensity (ρ κ : Matrix n n ℝ) :
    Matrix (n ⊕ n) (n ⊕ n) ℝ :=
  Matrix.fromBlocks ρ κ κᵀ (1 - ρᵀ)

/-- A symmetric normal density makes the generalized HFB matrix symmetric.
The off-diagonal blocks are transposes by construction; no symmetry
assumption on `κ` is needed for this matrix-level statement. -/
theorem generalizedDensity_transpose_eq (ρ κ : Matrix n n ℝ)
    (hρ : ρᵀ = ρ) :
    (generalizedDensity ρ κ)ᵀ = generalizedDensity ρ κ := by
  rw [generalizedDensity, Matrix.fromBlocks_transpose]
  rw [hρ, Matrix.transpose_transpose, Matrix.transpose_sub,
    Matrix.transpose_one, hρ]

variable [Fintype n]

/-- Exact block multiplication for the generalized density. In particular,
the top-left correction is `κ * κᵀ`, fixing the sign needed by the usual
finite HFB projector equation. -/
theorem generalizedDensity_sq_blocks (ρ κ : Matrix n n ℝ) :
    generalizedDensity ρ κ * generalizedDensity ρ κ =
      Matrix.fromBlocks
        (ρ * ρ + κ * κᵀ)
        (ρ * κ + κ * (1 - ρᵀ))
        (κᵀ * ρ + (1 - ρᵀ) * κᵀ)
        (κᵀ * κ + (1 - ρᵀ) * (1 - ρᵀ)) := by
  simp [generalizedDensity, Matrix.fromBlocks_multiply]

/-- Idempotency of the declared generalized density is equivalent to its four
exact block equations. In particular its upper-left equation is
`ρ² + κκᵀ = ρ`; this statement keeps the transpose and block convention
explicit instead of importing additional Hermitian or Grassmannian claims. -/
theorem generalizedDensity_idempotent_iff_blocks (ρ κ : Matrix n n ℝ) :
    generalizedDensity ρ κ * generalizedDensity ρ κ = generalizedDensity ρ κ ↔
      (ρ * ρ + κ * κᵀ = ρ) ∧
      (ρ * κ + κ * (1 - ρᵀ) = κ) ∧
      (κᵀ * ρ + (1 - ρᵀ) * κᵀ = κᵀ) ∧
      (κᵀ * κ + (1 - ρᵀ) * (1 - ρᵀ) = 1 - ρᵀ) := by
  rw [generalizedDensity_sq_blocks]
  constructor
  · intro h
    have h11 := congrArg Matrix.toBlocks₁₁ h
    have h12 := congrArg Matrix.toBlocks₁₂ h
    have h21 := congrArg Matrix.toBlocks₂₁ h
    have h22 := congrArg Matrix.toBlocks₂₂ h
    simp only [Matrix.toBlocks_fromBlocks₁₁, Matrix.toBlocks_fromBlocks₁₂,
      Matrix.toBlocks_fromBlocks₂₁, Matrix.toBlocks_fromBlocks₂₂] at h11 h12 h21 h22
    exact ⟨h11, h12, h21, h22⟩
  · rintro ⟨h11, h12, h21, h22⟩
    dsimp [generalizedDensity]
    ext i j
    cases i <;> cases j <;> simp [Matrix.fromBlocks, h11, h12, h21, h22]

/-- Under the usual real HFB symmetries (`ρ` symmetric and `κ` skew), the
four block equations reduce to the two independent projector equations
`ρ² + κκᵀ = ρ` and `ρκ = κρ`. This is a finite matrix criterion; it does not
assert that every such pair comes from a chosen quasiparticle vacuum. -/
theorem generalizedDensity_idempotent_iff_projector_equations
    (ρ κ : Matrix n n ℝ) (hρ : ρᵀ = ρ) (hκ : κᵀ = -κ) :
    generalizedDensity ρ κ * generalizedDensity ρ κ = generalizedDensity ρ κ ↔
      (ρ * ρ + κ * κᵀ = ρ) ∧ (ρ * κ = κ * ρ) := by
  rw [generalizedDensity_idempotent_iff_blocks]
  constructor
  · rintro ⟨h11, h12, h21, h22⟩
    refine ⟨h11, ?_⟩
    rw [hρ] at h12
    calc
      ρ * κ = ρ * κ + κ * (1 - ρ) - κ * (1 - ρ) := by noncomm_ring
      _ = κ - κ * (1 - ρ) := by rw [h12]
      _ = κ * ρ := by noncomm_ring
  · rintro ⟨h11, hcomm⟩
    refine ⟨h11, ?_, ?_, ?_⟩
    · rw [hρ]
      rw [hcomm]
      noncomm_ring
    · rw [hρ, hκ]
      calc
        -κ * ρ + (1 - ρ) * -κ = -(κ * ρ) - κ + ρ * κ := by noncomm_ring
        _ = -(ρ * κ) - κ + ρ * κ := by rw [hcomm]
        _ = -κ := by noncomm_ring
    · rw [hρ, hκ]
      have hnorm : ρ * ρ - κ * κ = ρ := by
        calc
          ρ * ρ - κ * κ = ρ * ρ + κ * (-κ) := by noncomm_ring
          _ = ρ := by simpa [hκ] using h11
      calc
        (-κ) * κ + (1 - ρ) * (1 - ρ) =
            (ρ * ρ - κ * κ) + (1 - ρ - ρ) := by noncomm_ring
        _ = ρ + (1 - ρ - ρ) := by rw [hnorm]
        _ = 1 - ρ := by noncomm_ring

end InfoGeometry.Physics.NuclearHFBGeneralizedDensity
