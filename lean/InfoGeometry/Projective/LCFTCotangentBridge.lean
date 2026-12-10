/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import InfoGeometry.Clifford.LogCftMonodromy
import InfoGeometry.Twistor.RealDualTwistor
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
set_option autoImplicit false

/-!
# LCFT monodromy on a real vector space and its algebraic dual

## Theorem contract

The input is the existing `hadjiivanovMonodromy h` on `LogCftModule ℂ`, for
arbitrary `h : ℂ`. Its determinant is a nonzero exponential. Native
`Matrix.toLinearEquiv` therefore constructs an invertible complex-linear
action, and restriction of scalars gives its real-linear action. The existing
`RealDualTwistor.frameAction` then acts on the actual real algebraic dual by
precomposition with the inverse.

The two component readouts retain the original matrix and its inverse. The
lift preserves the neutral and alternating evaluation forms, intertwines the
primal/covector grading, and preserves evaluation incidence. Natural-number
iteration agrees with the existing phase-plus-Jordan winding formula.

The analytic derivation of monodromy from a logarithmic connection, an
associated bundle, and a holographic reconstruction are separate claims
outside this contract.

## Explanatory dimensional interpretation

The primal space has real dimension four; adjoining its real algebraic dual
gives an eight-dimensional hyperbolic carrier of signature `(4, 4)`. The two
Jordan coordinates remain inside the primal space. This paragraph records
the dimensional interpretation. The module proves the transport laws stated
above; it contains no dimension or signature-classification theorem.
-/

noncomputable section

namespace InfoGeometry.Projective.LCFTCotangentBridge

open InfoGeometry.Clifford.LogCftMonodromy
open InfoGeometry.Twistor.RealDualTwistor

/-- The actual LCFT matrix is invertible for every complex conformal weight. -/
theorem monodromy_det_unit (h : ℂ) :
    IsUnit (hadjiivanovMonodromy h).det := by
  rw [monodromy_is_parabolic, isUnit_iff_ne_zero]
  exact pow_ne_zero 2 (Complex.exp_ne_zero _)

/-- The existing complex matrix acting on its underlying real vector space. -/
def monodromyRealEquiv (h : ℂ) :
    LogCftModule ℂ ≃ₗ[ℝ] LogCftModule ℂ :=
  (Matrix.toLinearEquiv (Pi.basisFun ℂ (Fin 2))
    (hadjiivanovMonodromy h) (monodromy_det_unit h)).restrictScalars ℝ

/-- The inverse-dual lift of the concrete LCFT action. -/
def cotangentMonodromy (h : ℂ) :
    Carrier (LogCftModule ℂ) ≃ₗ[ℝ] Carrier (LogCftModule ℂ) :=
  frameAction (monodromyRealEquiv h)

/-- The primal component is exactly the original LCFT matrix action. -/
@[simp] theorem cotangentMonodromy_primal (h : ℂ)
    (z : Carrier (LogCftModule ℂ)) :
    (cotangentMonodromy h z).1 =
      (hadjiivanovMonodromy h).mulVec z.1 := rfl

/-- The covector evaluates on the inverse LCFT matrix, with no adjoint choice. -/
@[simp] theorem cotangentMonodromy_dual (h : ℂ)
    (z : Carrier (LogCftModule ℂ)) (v : LogCftModule ℂ) :
    (cotangentMonodromy h z).2 v =
      z.2 (((hadjiivanovMonodromy h)⁻¹).mulVec v) := rfl

/-- The concrete monodromy preserves the symmetric evaluation form. -/
theorem cotangentMonodromy_neutral (h : ℂ)
    (x y : Carrier (LogCftModule ℂ)) :
    neutralForm (cotangentMonodromy h x) (cotangentMonodromy h y) =
      neutralForm x y :=
  neutralForm_frameAction (monodromyRealEquiv h) x y

/-- The same action preserves the separately defined alternating form. -/
theorem cotangentMonodromy_symplectic (h : ℂ)
    (x y : Carrier (LogCftModule ℂ)) :
    symplecticForm (cotangentMonodromy h x) (cotangentMonodromy h y) =
      symplecticForm x y :=
  symplecticForm_frameAction (monodromyRealEquiv h) x y

/-- Intertwining the grading also intertwines its two complementary projectors. -/
theorem cotangentMonodromy_para (h : ℂ)
    (z : Carrier (LogCftModule ℂ)) :
    cotangentMonodromy h (para z) = para (cotangentMonodromy h z) := by
  apply Prod.ext
  · rfl
  · apply LinearMap.ext
    intro w
    rfl

/-- Evaluation incidence is invariant under the concrete inverse-dual action. -/
theorem cotangentMonodromy_incident (h : ℂ)
    (z : Carrier (LogCftModule ℂ)) :
    Incident (cotangentMonodromy h z) ↔ Incident z :=
  incident_frameAction (monodromyRealEquiv h) z

/-- Iterating the lift agrees with lifting the iterated invertible action. -/
theorem cotangentMonodromy_pow (h : ℂ) (n : ℕ) :
    cotangentMonodromy h ^ n = frameAction (monodromyRealEquiv h ^ n) := by
  induction n with
  | zero =>
      apply LinearEquiv.ext
      intro z
      apply Prod.ext
      · rfl
      · apply LinearMap.ext
        intro v
        rfl
  | succ n ih =>
      rw [pow_succ, ih, pow_succ]
      apply LinearEquiv.ext
      intro z
      apply Prod.ext
      · rfl
      · apply LinearMap.ext
        intro v
        rfl

/-- Every finite winding retains the full matrix power on the primal component. -/
theorem cotangentMonodromy_pow_primal (h : ℂ) (n : ℕ)
    (z : Carrier (LogCftModule ℂ)) :
    ((cotangentMonodromy h ^ n) z).1 =
      (hadjiivanovMonodromy h ^ n).mulVec z.1 := by
  induction n with
  | zero => simp
  | succ n ih =>
      rw [pow_succ', LinearEquiv.mul_apply, cotangentMonodromy_primal, ih,
        pow_succ', Matrix.mulVec_mulVec]

/-- The existing phase and nilpotent winding formula survives the dual lift. -/
theorem cotangentMonodromy_winding_primal (h : ℂ) (n : ℕ)
    (z : Carrier (LogCftModule ℂ)) :
    ((cotangentMonodromy h ^ n) z).1 =
      (lcftPhase h ^ n •
        ((1 : Matrix (Fin 2) (Fin 2) ℂ) +
          ((n : ℂ) * logShearBase) • jordanNilpotent)).mulVec z.1 := by
  rw [cotangentMonodromy_pow_primal, hadjiivanovMonodromy_pow_winding]

end InfoGeometry.Projective.LCFTCotangentBridge
