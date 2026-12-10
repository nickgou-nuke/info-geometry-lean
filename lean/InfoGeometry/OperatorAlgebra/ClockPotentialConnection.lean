/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import InfoGeometry.OperatorAlgebra.DerivationDifferentialForms
import Mathlib.Algebra.Module.LinearMap.End
set_option autoImplicit false

/-!
# An operator potential coupled to a chosen clock covector

Given a derivation Lie lane, an algebra element `μ`, and a separately chosen
scalar-valued covector `t`, construct the native one-form `Γ_x = t(x) • μ`.
The values of this one-form commute with one another because they are scalar
multiples of the same element. No centrality of `μ` or commutativity of the
coefficient algebra is assumed.

Its curvature is the alternating derivative of `μ` with the clock-bracket
term retained. For a clock annihilating direction brackets, a spatial and
unit-temporal pair reads out exactly the spatial derivative of `μ`.

This gives a precise algebraic realization available for interpreting an
operator chemical potential as a temporal connection coefficient. The clock
is explicit input, and `μ : A` can have a nonzero derivative. It is not the
external real parameter of a fixed Gibbs similarity. No thermodynamic state,
Poisson equation, charge-density law, or identification with `dμ` or a pure
Maurer--Cartan frame is asserted.

The clock is `R`-valued, so its values are constant under the `R`-linear
derivations. A clock with differentiable coefficient functions would require
additional clock-derivative terms.
-/

noncomputable section

namespace InfoGeometry.OperatorAlgebra.ClockPotentialConnection

open InfoGeometry.Algebra
open InfoGeometry.Algebra.DerivationLieLane
open InfoGeometry.OperatorAlgebra.DerivationDifferentialForms

variable {R A : Type*} [CommRing R] [Ring A] [Algebra R A]
variable (K : DerivationLieLane R A)

/-- The native operator-valued one-form obtained by coupling a potential
to an explicitly chosen scalar covector. -/
def clockPotential (t : K.L →ₗ[R] R) (μ : A) : OneForm K :=
  t.smulRight μ

@[simp] theorem clockPotential_apply (t : K.L →ₗ[R] R) (μ : A) (x : K.L) :
    clockPotential K t μ x = t x • μ := rfl

/-- A single operator potential has commuting connection values even when
it is not central in the surrounding algebra. -/
theorem clockPotential_values_commute
    (t : K.L →ₗ[R] R) (μ : A) (x y : K.L) :
    Commute (clockPotential K t μ x) (clockPotential K t μ y) := by
  change (t x • μ) * (t y • μ) = (t y • μ) * (t x • μ)
  simp only [smul_mul_assoc, mul_smul_comm, smul_smul]
  rw [mul_comm (t x) (t y)]

/-- Exact CE curvature of the constructed temporal-potential connection.
The clock-bracket term is essential for noncommuting direction fields. -/
theorem clockPotential_curvature
    (t : K.L →ₗ[R] R) (μ : A) (x y : K.L) :
    connectionCurvature K (clockPotential K t μ) x y =
      t y • K.operatorAction x μ - t x • K.operatorAction y μ -
        t ⁅x, y⁆ • μ := by
  rw [connectionCurvature_apply, (clockPotential_values_commute K t μ x y).eq,
    sub_self, add_zero]
  simp only [clockPotential_apply, map_smul]

/-- For a clock vanishing on the selected direction bracket, curvature
is the alternating potential gradient. This is a hypothesis on the clock,
not an assumption of flatness of the resulting connection. -/
theorem clockPotential_curvature_of_clock_bracket_zero
    (t : K.L →ₗ[R] R) (μ : A) (x y : K.L) (ht : t ⁅x, y⁆ = 0) :
    connectionCurvature K (clockPotential K t μ) x y =
      t y • K.operatorAction x μ - t x • K.operatorAction y μ := by
  rw [clockPotential_curvature, ht, zero_smul, sub_zero]

/-- A spatial direction and a normalized temporal direction recover the
spatial derivative of the operator potential, with the displayed orientation. -/
theorem clockPotential_spatial_temporal_curvature
    (t : K.L →ₗ[R] R) (μ : A) (x u : K.L)
    (hx : t x = 0) (hu : t u = 1) (hxu : t ⁅x, u⁆ = 0) :
    connectionCurvature K (clockPotential K t μ) x u = K.operatorAction x μ := by
  rw [clockPotential_curvature_of_clock_bracket_zero K t μ x u hxu,
    hx, hu, one_smul, zero_smul, sub_zero]

end InfoGeometry.OperatorAlgebra.ClockPotentialConnection
