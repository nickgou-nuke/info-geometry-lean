/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import InfoGeometry.Canonical.SplitCayleyDicksonEquiv
import Mathlib.Algebra.Star.Unitary
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.SpecialLinearGroup
import Mathlib.Tactic.Ring

set_option autoImplicit false

/-!
# Reduced norm on the existing native split quaternion algebra

The carrier is the existing `QuaternionAlgebra ℝ (-1) 0 1`. Its Mathlib
`star` is quaternionic conjugation, and its reduced norm is the determinant
under the existing algebra equivalence to real two-by-two matrices. The norm
has signature `(2,2)`; no positivity or division-algebra instance is used.
-/

noncomputable section

namespace InfoGeometry.Canonical.SplitCayleyDicksonEquiv

/-- Reduced quadratic norm, read from the native quaternionic conjugation. -/
def reducedNorm (q : SplitQuaternion) : ℝ := (q * star q).re

theorem reducedNorm_def (q : SplitQuaternion) :
    reducedNorm q = q.re ^ 2 + q.imI ^ 2 - q.imJ ^ 2 - q.imK ^ 2 := by
  simp [reducedNorm]
  ring

@[simp] theorem reducedNorm_zero : reducedNorm 0 = 0 := by simp [reducedNorm]

@[simp] theorem reducedNorm_one : reducedNorm 1 = 1 := by simp [reducedNorm]

/-- Quaternionic conjugation supplies both scalar norm identities. -/
theorem mul_star_self (q : SplitQuaternion) :
    q * star q = algebraMap ℝ SplitQuaternion (reducedNorm q) :=
  QuaternionAlgebra.mul_star_eq_coe q

theorem star_mul_self (q : SplitQuaternion) :
    star q * q = algebraMap ℝ SplitQuaternion (reducedNorm q) := by
  rw [star_comm_self']
  exact mul_star_self q

@[simp] theorem reducedNorm_star (q : SplitQuaternion) :
    reducedNorm (star q) = reducedNorm q := by
  simp [reducedNorm_def]

@[simp] theorem reducedNorm_neg (q : SplitQuaternion) :
    reducedNorm (-q) = reducedNorm q := by
  simp [reducedNorm_def]

theorem reducedNorm_smul (r : ℝ) (q : SplitQuaternion) :
    reducedNorm (r • q) = r ^ 2 * reducedNorm q := by
  simp [reducedNorm_def]
  ring

/-- Compatibility with the previously proved matrix algebra equivalence. -/
theorem reducedNorm_eq_det (q : SplitQuaternion) :
    reducedNorm q = Matrix.det (splitQuaternionEquivMatrix q) := by
  calc
    reducedNorm q = q.re ^ 2 + q.imI ^ 2 - q.imJ ^ 2 - q.imK ^ 2 :=
      reducedNorm_def q
    _ = Matrix.det (splitQuaternionToMatrix q) :=
      (det_splitQuaternionToMatrix q).symm
    _ = Matrix.det (splitQuaternionEquivMatrix q) := rfl

theorem reducedNorm_mul (p q : SplitQuaternion) :
    reducedNorm (p * q) = reducedNorm p * reducedNorm q := by
  simp only [reducedNorm_eq_det, map_mul, Matrix.det_mul]

/-- Norm-one split quaternions are precisely Mathlib's native unitary group. -/
theorem mem_unitary_iff (q : SplitQuaternion) :
    q ∈ unitary SplitQuaternion ↔ reducedNorm q = 1 := by
  constructor
  · intro h
    have hq := congrArg QuaternionAlgebra.re h.2
    simpa [reducedNorm] using hq
  · intro h
    exact ⟨by rw [star_mul_self, h, map_one],
      by rw [mul_star_self, h, map_one]⟩

/-- The native norm-one gauge group is the full real special linear group. -/
def unitaryEquivSL2 :
    unitary SplitQuaternion ≃* Matrix.SpecialLinearGroup (Fin 2) ℝ where
  toFun u := ⟨splitQuaternionEquivMatrix u, by
    rw [← reducedNorm_eq_det]
    exact (mem_unitary_iff u).mp u.property⟩
  invFun M := ⟨splitQuaternionEquivMatrix.symm M, by
    apply (mem_unitary_iff _).mpr
    rw [reducedNorm_eq_det, splitQuaternionEquivMatrix.apply_symm_apply]
    exact M.property⟩
  left_inv u := by
    apply Subtype.ext
    exact splitQuaternionEquivMatrix.symm_apply_apply u
  right_inv M := by
    apply Subtype.ext
    exact splitQuaternionEquivMatrix.apply_symm_apply M
  map_mul' u v := by
    apply Subtype.ext
    exact map_mul splitQuaternionEquivMatrix (u : SplitQuaternion) v

@[simp] theorem unitaryEquivSL2_coe (u : unitary SplitQuaternion) :
    (unitaryEquivSL2 u : Matrix (Fin 2) (Fin 2) ℝ) = splitQuaternionEquivMatrix u := rfl

@[simp] theorem unitaryEquivSL2_symm_coe (M : Matrix.SpecialLinearGroup (Fin 2) ℝ) :
    (unitaryEquivSL2.symm M : SplitQuaternion) = splitQuaternionEquivMatrix.symm M := rfl

/-- A polynomial section of the split norm, valid at every real value. -/
def normSection (a : ℝ) : SplitQuaternion :=
  ⟨(a + 1) / 2, 0, (a - 1) / 2, 0⟩

@[simp] theorem reducedNorm_normSection (a : ℝ) :
    reducedNorm (normSection a) = a := by
  simp [reducedNorm_def, normSection]
  ring

end InfoGeometry.Canonical.SplitCayleyDicksonEquiv
