/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import InfoGeometry.OperatorAlgebra.RealPhaseInnerDerivation
import Mathlib.Algebra.Lie.Basic
import Mathlib.Algebra.Star.Module
import Mathlib.Basic.Real.Star
import Mathlib.LinearAlgebra.BilinearMap

/-!
# The real phase Lie algebra of observables

For an internal phase `J`, the bracket is `-J * (x * y - y * x)` in the
original associative algebra. Its domain of closure is the centralizer already
owned by `RealPhaseInnerDerivation.phaseAlgebra`. The two observables need not
commute with each other.

If `star J = -J`, the self-adjoint part of this centralizer is closed under the
bracket. Its native real submodule carries the Lie ring and Lie algebra
constructed below. These are explicit bundled structures, so the construction
does not replace the ordinary associative commutator on the ambient algebra.

Jacobi requires only commutation with `J`. The separate assumption `J * J = -1`
makes a vanishing phase bracket equivalent to ordinary commutation. This is an
observable Lie algebra; no Poisson structure on arbitrary smooth state
functions is asserted here.
-/

noncomputable section

namespace InfoGeometry.OperatorAlgebra.RealPhaseObservableBracket

open InfoGeometry.Geometry.AssociativeGaugeConnection
open InfoGeometry.OperatorAlgebra.RealPhaseInnerDerivation

variable {A : Type*} [Ring A]

/-- The phase-twisted commutator, evaluated in the original associative algebra. -/
def phaseBracket (J x y : A) : A := -(J * (x * y - y * x))

@[simp] theorem phaseBracket_add_left (J x y z : A) :
    phaseBracket J (x + y) z = phaseBracket J x z + phaseBracket J y z := by
  unfold phaseBracket
  noncomm_ring

@[simp] theorem phaseBracket_add_right (J x y z : A) :
    phaseBracket J x (y + z) = phaseBracket J x y + phaseBracket J x z := by
  unfold phaseBracket
  noncomm_ring

@[simp] theorem phaseBracket_self (J x : A) : phaseBracket J x x = 0 := by
  simp [phaseBracket]

theorem phaseBracket_antisymm (J x y : A) :
    phaseBracket J x y = -phaseBracket J y x := by
  unfold phaseBracket
  noncomm_ring

/-- Closure uses centrality of the phase relative to the two inputs only. -/
theorem phaseBracket_commutes_phase (J x y : A)
    (hx : Commute J x) (hy : Commute J y) :
    Commute J (phaseBracket J x y) := by
  exact ((Commute.refl J).mul_right
    ((hx.mul_right hy).sub_right (hy.mul_right hx))).neg_right

/-- Moving one phase past the outer input factors a nested bracket. -/
theorem phaseBracket_nested (J x y z : A) (hx : Commute J x) :
    phaseBracket J x (phaseBracket J y z) =
      (J * J) * (x * (y * z - z * y) - (y * z - z * y) * x) := by
  have hmove : x * (J * (y * z - z * y)) = J * (x * (y * z - z * y)) := by
    rw [← mul_assoc, ← hx.eq, mul_assoc]
  unfold phaseBracket
  simp only [mul_neg, neg_mul]
  rw [hmove]
  noncomm_ring

/-- The explicit cyclic Jacobi identity retains all noncommuting products. -/
theorem phaseBracket_jacobi (J x y z : A)
    (hx : Commute J x) (hy : Commute J y) (hz : Commute J z) :
    phaseBracket J x (phaseBracket J y z) +
      phaseBracket J y (phaseBracket J z x) +
      phaseBracket J z (phaseBracket J x y) = 0 := by
  rw [phaseBracket_nested J x y z hx, phaseBracket_nested J y z x hy,
    phaseBracket_nested J z x y hz]
  noncomm_ring

/-- Jacobi in the form required by Mathlib's native `LieRing`. -/
theorem phaseBracket_leibniz (J x y z : A)
    (hx : Commute J x) (hy : Commute J y) (hz : Commute J z) :
    phaseBracket J x (phaseBracket J y z) =
      phaseBracket J (phaseBracket J x y) z +
        phaseBracket J y (phaseBracket J x z) := by
  rw [phaseBracket_antisymm J (phaseBracket J x y) z,
    phaseBracket_nested J x y z hx, phaseBracket_nested J z x y hz,
    phaseBracket_nested J y x z hy]
  noncomm_ring

/-- A genuine complex structure is invertible, so the phase cannot erase a
nonzero commutator. No commutation with `J` is needed for this equivalence. -/
theorem phaseBracket_eq_zero_iff (J x y : A) (hJ : J * J = -1) :
    phaseBracket J x y = 0 ↔ Commute x y := by
  constructor
  · intro h
    change -(J * (x * y - y * x)) = 0 at h
    have hmul := neg_eq_zero.mp h
    have hleft := congrArg (fun z : A => J * z) hmul
    rw [← mul_assoc, hJ, neg_one_mul, mul_zero, neg_eq_zero, sub_eq_zero] at hleft
    exact hleft
  · intro h
    simp [phaseBracket, h.eq]

section RealAlgebra

variable [Algebra ℝ A]

@[simp] theorem phaseBracket_smul_left (J : A) (r : ℝ) (x y : A) :
    phaseBracket J (r • x) y = r • phaseBracket J x y := by
  simp only [phaseBracket, smul_mul_assoc, mul_smul_comm, ← smul_sub, smul_neg]

@[simp] theorem phaseBracket_smul_right (J : A) (r : ℝ) (x y : A) :
    phaseBracket J x (r • y) = r • phaseBracket J x y := by
  simp only [phaseBracket, smul_mul_assoc, mul_smul_comm, ← smul_sub, smul_neg]

/-- The actual ambient bracket as a native bilinear map. -/
def phaseBracketBilin (J : A) : A →ₗ[ℝ] A →ₗ[ℝ] A :=
  LinearMap.mk₂ ℝ (phaseBracket J)
    (phaseBracket_add_left J) (phaseBracket_smul_left J)
    (phaseBracket_add_right J) (phaseBracket_smul_right J)

@[simp] theorem phaseBracketBilin_apply (J x y : A) :
    phaseBracketBilin J x y = phaseBracket J x y := rfl

/-- The bracket is the existing real phase inner derivative, with its sign
convention inherited from `generator J x = -(J * x)`. -/
theorem phaseBracket_eq_innerDerivative (J x y : A) (hy : Commute J y) :
    phaseBracket J x y = innerDerivative (R := ℝ) (generator J x) y :=
  (innerDerivative_factor J x y hy).symm

/-- The ambient evaluation agrees with the existing centralizer endomorphism. -/
theorem phaseBracket_eq_phaseDerivation (J x : A) (hx : Commute J x)
    (y : phaseAlgebra J) :
    phaseBracket J x (y : A) = (phaseDerivation J x hx y : A) := by
  exact phaseBracket_eq_innerDerivative J x (y : A)
    ((mem_phaseAlgebra_iff J (y : A)).mp y.2)

section Star

variable [StarRing A]

/-- The twisted bracket of two self-adjoint phase-preserving elements is
self-adjoint, despite their generally nonzero ordinary commutator. -/
theorem phaseBracket_selfAdjoint (J x y : A) (hJ : star J = -J)
    (hx : star x = x) (hy : star y = y)
    (hxJ : Commute J x) (hyJ : Commute J y) :
    star (phaseBracket J x y) = phaseBracket J x y := by
  simpa only [phaseBracket_eq_innerDerivative J x y hyJ] using
    innerDerivative_selfAdjoint J x y hJ hx hxJ hy

variable [StarModule ℝ A]

/-- The native real submodule of self-adjoint elements preserving the phase. -/
def observables (J : A) : Submodule ℝ A :=
  selfAdjoint.submodule ℝ A ⊓ (phaseAlgebra J).toSubmodule

theorem mem_observables_iff (J x : A) :
    x ∈ observables J ↔ star x = x ∧ Commute J x := by
  change (star x = x ∧ x ∈ phaseAlgebra J) ↔ _
  rw [mem_phaseAlgebra_iff]

/-- Restriction of the actual bilinear bracket to the self-adjoint centralizer. -/
def observableBracket (J : A) (hJ : star J = -J) :
    observables J →ₗ[ℝ] observables J →ₗ[ℝ] observables J :=
  LinearMap.mk₂ ℝ
    (fun (x y : observables J) =>
      ⟨phaseBracket J (x : A) (y : A),
        (mem_observables_iff J _).mpr
          ⟨phaseBracket_selfAdjoint J (x : A) (y : A) hJ
              ((mem_observables_iff J _).mp x.2).1
              ((mem_observables_iff J _).mp y.2).1
              ((mem_observables_iff J _).mp x.2).2
              ((mem_observables_iff J _).mp y.2).2,
            phaseBracket_commutes_phase J (x : A) (y : A)
              ((mem_observables_iff J _).mp x.2).2
              ((mem_observables_iff J _).mp y.2).2⟩⟩)
    (by
      intro x y z
      apply Subtype.ext
      exact phaseBracket_add_left J (x : A) (y : A) (z : A))
    (by
      intro r x y
      apply Subtype.ext
      exact phaseBracket_smul_left J r (x : A) (y : A))
    (by
      intro x y z
      apply Subtype.ext
      exact phaseBracket_add_right J (x : A) (y : A) (z : A))
    (by
      intro r x y
      apply Subtype.ext
      exact phaseBracket_smul_right J r (x : A) (y : A))

@[simp] theorem observableBracket_apply (J : A) (hJ : star J = -J)
    (x y : observables J) :
    (observableBracket J hJ x y : A) = phaseBracket J (x : A) (y : A) := rfl

/-- A native Lie ring on the observable submodule. Consumers can install this
bundle locally without changing the ambient algebra's commutator bracket. -/
@[instance_reducible] def observableLieRing (J : A) (hJ : star J = -J) :
    LieRing (observables J) where
  __ := (inferInstance : AddCommGroup (observables J))
  bracket x y := observableBracket J hJ x y
  add_lie x y z := by
    apply Subtype.ext
    exact phaseBracket_add_left J (x : A) (y : A) (z : A)
  lie_add x y z := by
    apply Subtype.ext
    exact phaseBracket_add_right J (x : A) (y : A) (z : A)
  lie_self x := by
    apply Subtype.ext
    exact phaseBracket_self J (x : A)
  leibniz_lie x y z := by
    apply Subtype.ext
    exact phaseBracket_leibniz J (x : A) (y : A) (z : A)
      ((mem_observables_iff J _).mp x.2).2
      ((mem_observables_iff J _).mp y.2).2
      ((mem_observables_iff J _).mp z.2).2

/-- The observable Lie bracket is compatible with the inherited real module. -/
@[instance_reducible] def observableLieAlgebra (J : A) (hJ : star J = -J) :
    @LieAlgebra ℝ (observables J) _ (observableLieRing J hJ) := by
  letI : LieRing (observables J) := observableLieRing J hJ
  exact
    { (inferInstance : Module ℝ (observables J)) with
      lie_smul := fun r x y => by
        apply Subtype.ext
        exact phaseBracket_smul_right J r (x : A) (y : A) }

end Star
end RealAlgebra

end InfoGeometry.OperatorAlgebra.RealPhaseObservableBracket
