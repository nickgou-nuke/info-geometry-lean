/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
module

public import Mathlib.Analysis.Calculus.Deriv.Comp
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Calculus.FDeriv.Mul
public import Mathlib.Tactic.NoncommRing

@[expose] public section

/-!
# Operator Riccati flow in a column chart

The native inverse differentiation argument is ported from the repository's
OperatorRiccatiLogarithmicDerivative owner. The column chart is X Y⁻¹,
and its ordered polynomial differs from the row chart X⁻¹ Y.
-/

set_option autoImplicit false
noncomputable section

namespace InfoGeometry.Arithmetic.Transport

section Ring
variable {R : Type*} [Ring R]

def riccatiVelocity (a b c d z : R) : R :=
  b + a * z - z * d - z * c * z

theorem riccati_tangent (a b c d z : R) :
    riccatiVelocity a b c d z + z * (c * z + d) = a * z + b := by
  unfold riccatiVelocity
  noncomm_ring

theorem riccati_map {S : Type*} [Ring S] (f : R →+* S) (a b c d z : R) :
    f (riccatiVelocity a b c d z) =
      riccatiVelocity (f a) (f b) (f c) (f d) (f z) := by
  simp [riccatiVelocity]

end Ring

section Analysis

variable {R : Type*} [NormedRing R] [NormedAlgebra ℝ R] [CompleteSpace R]

/-- At a unit value, differentiation of Ring.inverse retains both factors
of the inverse in their prescribed order. -/
theorem inverse_curve {Y : ℝ → R} {v : R} {t : ℝ}
    (hY : HasDerivAt Y v t) (hu : IsUnit (Y t)) :
    HasDerivAt (fun s : ℝ => Ring.inverse (Y s))
      (-(Ring.inverse (Y t) * v * Ring.inverse (Y t))) t := by
  obtain ⟨u, hu⟩ := hu
  have h := (hasFDerivAt_ringInverse (𝕜 := ℝ) u).comp_hasDerivAt_of_eq t hY hu
  change HasDerivAt (fun s : ℝ => Ring.inverse (Y s))
    (-((↑u⁻¹ : R) * v * (↑u⁻¹ : R))) t at h
  have hinv : Ring.inverse (Y t) = (↑u⁻¹ : R) := by
    rw [← hu, Ring.inverse_unit]
  exact h.congr_deriv (by rw [hinv])

/-- A local derivative theorem for the actual quotient of two curves. -/
theorem riccati_derivative {X Y : ℝ → R} {a b c d : R} {t : ℝ}
    (hX : HasDerivAt X (a * X t + b * Y t) t)
    (hY : HasDerivAt Y (c * X t + d * Y t) t)
    (hu : IsUnit (Y t)) :
    HasDerivAt (fun s : ℝ => X s * Ring.inverse (Y s))
      (riccatiVelocity a b c d (X t * Ring.inverse (Y t))) t := by
  apply (hX.mul (inverse_curve hY hu)).congr_deriv
  calc
    _ = a * (X t * Ring.inverse (Y t)) + b * (Y t * Ring.inverse (Y t)) -
        (X t * Ring.inverse (Y t)) * c * (X t * Ring.inverse (Y t)) -
        (X t * Ring.inverse (Y t)) * d * (Y t * Ring.inverse (Y t)) := by
      noncomm_ring
    _ = _ := by
      rw [Ring.mul_inverse_cancel _ hu]
      unfold riccatiVelocity
      noncomm_ring

end Analysis

end InfoGeometry.Arithmetic.Transport
