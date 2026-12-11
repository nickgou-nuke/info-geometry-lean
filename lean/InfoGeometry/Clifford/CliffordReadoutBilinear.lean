/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import InfoGeometry.Core.BilinearFormScaling
import Mathlib.LinearAlgebra.CliffordAlgebra.Basic
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Ring

/-!
# Grade-one Clifford anticommutator readouts

A real linear readout of the Clifford anticommutator restricts on the native
vector image to its value at the unit times the quadratic form's associated
bilinear form.  Nondegeneracy of that base form is a hypothesis, not a
consequence of the Clifford relation.  The zero-dimensional case is excluded
only in the theorem that detects the scalar coefficient by nondegeneracy.
-/

noncomputable section

namespace InfoGeometry.Clifford.CliffordReadoutBilinear

variable {V : Type*} [AddCommGroup V] [Module ℝ V]
  [Invertible (2 : ℝ)]

/-- Exact readout of the native grade-one Clifford anticommutator. -/
theorem gradeOne_anticommutator_readout
    (Q : QuadraticForm ℝ V) (ω : CliffordAlgebra Q →ₗ[ℝ] ℝ) (v w : V) :
    (1 / 2 : ℝ) *
        (ω (CliffordAlgebra.ι Q v * CliffordAlgebra.ι Q w) +
          ω (CliffordAlgebra.ι Q w * CliffordAlgebra.ι Q v)) =
      ω 1 * QuadraticMap.associated Q v w := by
  have hpolar : QuadraticMap.polar Q v w =
      (2 : ℝ) * QuadraticMap.associated Q v w := by
    have h := congrArg (fun B : LinearMap.BilinForm ℝ V => B v w)
      (QuadraticMap.two_nsmul_associated ℝ Q)
    simpa only [two_smul, LinearMap.add_apply,
      QuadraticMap.polarBilin_apply_apply, two_mul] using h.symm
  calc
    (1 / 2 : ℝ) *
        (ω (CliffordAlgebra.ι Q v * CliffordAlgebra.ι Q w) +
          ω (CliffordAlgebra.ι Q w * CliffordAlgebra.ι Q v)) =
        (1 / 2 : ℝ) * ω
          (CliffordAlgebra.ι Q v * CliffordAlgebra.ι Q w +
            CliffordAlgebra.ι Q w * CliffordAlgebra.ι Q v) := by
              rw [map_add]
    _ = (1 / 2 : ℝ) *
        ω (algebraMap ℝ (CliffordAlgebra Q) (QuadraticMap.polar Q v w)) := by
          rw [CliffordAlgebra.ι_mul_ι_add_swap]
    _ = (1 / 2 : ℝ) * (QuadraticMap.polar Q v w * ω 1) := by
          rw [Algebra.algebraMap_eq_smul_one, map_smul]
          rfl
    _ = ω 1 * QuadraticMap.associated Q v w := by
          rw [hpolar]
          calc
            (1 / 2 : ℝ) * (2 * QuadraticMap.associated Q v w * ω 1) =
                ((1 / 2 : ℝ) * 2) * (QuadraticMap.associated Q v w * ω 1) := by
                  simp only [mul_assoc]
            _ = ω 1 * QuadraticMap.associated Q v w := by
                  norm_num
                  exact mul_comm _ _

/-- The actual anticommutator readout, bundled as a bilinear form on the
native vector carrier.  Its values are defined by Clifford multiplication. -/
def gradeOneReadoutBilin
    (Q : QuadraticForm ℝ V) (ω : CliffordAlgebra Q →ₗ[ℝ] ℝ) :
    LinearMap.BilinForm ℝ V :=
  LinearMap.mk₂ ℝ
    (fun v w => (1 / 2 : ℝ) *
      (ω (CliffordAlgebra.ι Q v * CliffordAlgebra.ι Q w) +
        ω (CliffordAlgebra.ι Q w * CliffordAlgebra.ι Q v)))
    (by
      intro v v' w
      simp only [gradeOne_anticommutator_readout]
      simp only [map_add, LinearMap.add_apply]
      exact mul_add _ _ _)
    (by
      intro c v w
      simp only [gradeOne_anticommutator_readout]
      simp only [map_smul, LinearMap.smul_apply, smul_eq_mul]
      exact mul_left_comm _ _ _)
    (by
      intro v w w'
      simp only [gradeOne_anticommutator_readout]
      simp only [map_add]
      exact mul_add _ _ _)
    (by
      intro c v w
      simp only [gradeOne_anticommutator_readout]
      simp only [map_smul, smul_eq_mul]
      exact mul_left_comm _ _ _)

@[simp] theorem gradeOneReadoutBilin_apply
    (Q : QuadraticForm ℝ V) (ω : CliffordAlgebra Q →ₗ[ℝ] ℝ) (v w : V) :
    gradeOneReadoutBilin Q ω v w =
      (1 / 2 : ℝ) *
        (ω (CliffordAlgebra.ι Q v * CliffordAlgebra.ι Q w) +
          ω (CliffordAlgebra.ι Q w * CliffordAlgebra.ι Q v)) := rfl

/-- Equality of bundled forms, not only equality on selected generators. -/
theorem gradeOneReadoutBilin_eq_smul_associated
    (Q : QuadraticForm ℝ V) (ω : CliffordAlgebra Q →ₗ[ℝ] ℝ) :
    gradeOneReadoutBilin Q ω = ω 1 • QuadraticMap.associated Q := by
  ext v w
  exact gradeOne_anticommutator_readout Q ω v w

/-- The diagonal readout is the state unit readout times the quadratic form. -/
theorem gradeOneReadoutBilin_self
    (Q : QuadraticForm ℝ V) (ω : CliffordAlgebra Q →ₗ[ℝ] ℝ) (v : V) :
    gradeOneReadoutBilin Q ω v v = ω 1 * Q v := by
  change (1 / 2 : ℝ) *
      (ω (CliffordAlgebra.ι Q v * CliffordAlgebra.ι Q v) +
        ω (CliffordAlgebra.ι Q v * CliffordAlgebra.ι Q v)) = _
  rw [gradeOne_anticommutator_readout,
    QuadraticMap.associated_eq_self_apply ℝ Q]

/-- With a nondegenerate base form and a nontrivial vector carrier, the
restricted readout is nondegenerate exactly when the unit readout is nonzero. -/
theorem gradeOneReadoutBilin_nondegenerate_iff [Nontrivial V]
    (Q : QuadraticForm ℝ V) (hQ : (QuadraticMap.associated Q).Nondegenerate)
    (ω : CliffordAlgebra Q →ₗ[ℝ] ℝ) :
    (gradeOneReadoutBilin Q ω).Nondegenerate ↔ ω 1 ≠ 0 := by
  rw [gradeOneReadoutBilin_eq_smul_associated]
  exact InfoGeometry.Core.bilinForm_smul_nondegenerate_iff
    (QuadraticMap.associated Q) hQ (ω 1)

end InfoGeometry.Clifford.CliffordReadoutBilinear

end noncomputable section
