/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import Mathlib
import Mathlib.LinearAlgebra.UnitaryGroup
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

set_option autoImplicit false

/-!
# Exact SO(2) semantics from the agent-lie-groups Python implementation

The upstream Python source defines `SO2.from_angle` by the standard real
rotation matrix and composes rotations by matrix multiplication. This owner
formalizes the exact real-matrix semantics: each angle gives an element of
Mathlib's special orthogonal group, and angle addition agrees with matrix
composition. No floating-point implementation or Python runtime refinement is
claimed.

Source: `Kubo-cmd/agent-lie-groups/agent_lie_groups.py`, GitHub blob
`0735547b5ee7f7d020c249e1e29563bffb48a0c8` (retrieved 2026-12-05).
-/

namespace InfoGeometry.Lie.AgentLieGroupsSO2

open Matrix

/-- The exact real rotation matrix used by the Python `SO2.from_angle`. -/
noncomputable def rotation (θ : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![Real.cos θ, -Real.sin θ; Real.sin θ, Real.cos θ]

/-- Every angle matrix belongs to the special orthogonal group. -/
theorem rotation_mem_specialOrthogonalGroup (θ : ℝ) :
    rotation θ ∈ Matrix.specialOrthogonalGroup (Fin 2) ℝ := by
  change !![Real.cos θ, -Real.sin θ; Real.sin θ, Real.cos θ] ∈
    Matrix.specialOrthogonalGroup (Fin 2) ℝ
  rw [Matrix.of_mem_specialOrthogonalGroup_fin_two_iff]
  simp

/-- The exact matrix formula for composing two agent SO(2) rotations. -/
theorem rotation_add (θ φ : ℝ) :
    rotation (θ + φ) = rotation θ * rotation φ := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [rotation, Matrix.mul_apply, Fin.sum_univ_succ, Real.cos_add, Real.sin_add] <;>
    ring

/-- The zero-angle rotation is the identity matrix. -/
@[simp] theorem rotation_zero : rotation 0 = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [rotation]

theorem rotation_two_pi : rotation (2 * Real.pi) = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [rotation, Real.cos_two_pi, Real.sin_two_pi]

/-- The angle parameterization is a monoid hom from the additive real group
(written multiplicatively) into the exact SO(2) matrix subgroup. -/
noncomputable def rotationHom : Multiplicative ℝ →*
    Matrix.specialOrthogonalGroup (Fin 2) ℝ where
  toFun θ := ⟨rotation θ.toAdd, rotation_mem_specialOrthogonalGroup θ.toAdd⟩
  map_one' := by
    apply Subtype.ext
    exact rotation_zero
  map_mul' θ φ := by
    apply Subtype.ext
    exact rotation_add θ.toAdd φ.toAdd

@[simp] theorem rotationHom_apply (θ : ℝ) :
    rotationHom (Multiplicative.ofAdd θ) =
      ⟨rotation θ, rotation_mem_specialOrthogonalGroup θ⟩ := rfl

theorem rotationHom_period_two_pi (θ : ℝ) :
    rotationHom (Multiplicative.ofAdd (θ + 2 * Real.pi)) =
      rotationHom (Multiplicative.ofAdd θ) := by
  apply Subtype.ext
  simp only [rotationHom_apply, Subtype.coe_mk, rotation_add, rotation_two_pi, mul_one]

theorem rotationHom_not_injective : ¬ Function.Injective rotationHom := by
  intro hinjective
  have hperiod :
      rotationHom (Multiplicative.ofAdd (0 : ℝ)) =
        rotationHom (Multiplicative.ofAdd (2 * Real.pi)) := by
    simp only [rotationHom_apply, rotation_zero, rotation_two_pi]
  have hangle := hinjective hperiod
  have hzero : (0 : ℝ) = 2 * Real.pi := congrArg Multiplicative.toAdd hangle
  have hpositive : (0 : ℝ) < 2 * Real.pi := by positivity
  linarith

end InfoGeometry.Lie.AgentLieGroupsSO2
