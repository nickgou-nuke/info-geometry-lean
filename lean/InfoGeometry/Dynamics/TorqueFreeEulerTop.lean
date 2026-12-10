/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import Mathlib.Basic.Real.Basic
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

noncomputable section

/-!
# Algebraic invariants of the torque-free Euler top

The carrier here is the body-frame angular velocity in `ℝ × ℝ × ℝ`. We prove
that the Euler vector field is tangent to the kinetic-energy and squared-angular-
momentum level sets. These pointwise identities imply conservation along any
differentiable solution by the chain rule, but do not themselves construct such
a solution or prove an attitude-recurrence theorem.
-/

namespace InfoGeometry.Dynamics.TorqueFreeEulerTop

/-- The body-frame right-hand side of the torque-free Euler equations for
principal moments `(I₁,I₂,I₃)`. -/
def vectorField (I₁ I₂ I₃ : ℝ) (ω : ℝ × ℝ × ℝ) : ℝ × ℝ × ℝ :=
  ( ((I₂ - I₃) * ω.2.1 * ω.2.2) / I₁
  , ((I₃ - I₁) * ω.2.2 * ω.1) / I₂
  , ((I₁ - I₂) * ω.1 * ω.2.1) / I₃ )

/-- The directional derivative of the kinetic energy along the Euler vector
field, written without the inessential common factor `1/2`. -/
def energyDerivativeNumerator (I₁ I₂ I₃ : ℝ) (ω : ℝ × ℝ × ℝ) : ℝ :=
  I₁ * ω.1 * (vectorField I₁ I₂ I₃ ω).1 +
    I₂ * ω.2.1 * (vectorField I₁ I₂ I₃ ω).2.1 +
    I₃ * ω.2.2 * (vectorField I₁ I₂ I₃ ω).2.2

/-- The directional derivative of squared angular momentum along the Euler
vector field, again without a common factor `2`. -/
def angularMomentumSqDerivativeNumerator (I₁ I₂ I₃ : ℝ) (ω : ℝ × ℝ × ℝ) : ℝ :=
  I₁ ^ 2 * ω.1 * (vectorField I₁ I₂ I₃ ω).1 +
    I₂ ^ 2 * ω.2.1 * (vectorField I₁ I₂ I₃ ω).2.1 +
    I₃ ^ 2 * ω.2.2 * (vectorField I₁ I₂ I₃ ω).2.2

/-- The Euler vector field is tangent to the kinetic-energy level sets. -/
theorem energyDerivativeNumerator_eq_zero
    (I₁ I₂ I₃ : ℝ) (_h₁ : I₁ ≠ 0) (_h₂ : I₂ ≠ 0) (_h₃ : I₃ ≠ 0)
    (ω : ℝ × ℝ × ℝ) :
    energyDerivativeNumerator I₁ I₂ I₃ ω = 0 := by
  unfold energyDerivativeNumerator vectorField
  field_simp [_h₁, _h₂, _h₃]
  ring

/-- The Euler vector field is tangent to the squared-angular-momentum level
sets. -/
theorem angularMomentumSqDerivativeNumerator_eq_zero
    (I₁ I₂ I₃ : ℝ) (_h₁ : I₁ ≠ 0) (_h₂ : I₂ ≠ 0) (_h₃ : I₃ ≠ 0)
    (ω : ℝ × ℝ × ℝ) :
    angularMomentumSqDerivativeNumerator I₁ I₂ I₃ ω = 0 := by
  unfold angularMomentumSqDerivativeNumerator vectorField
  field_simp [_h₁, _h₂, _h₃]
  ring

/-- Kinetic energy with the usual factor `1/2`. -/
def kineticEnergy (I₁ I₂ I₃ : ℝ) (ω : ℝ × ℝ × ℝ) : ℝ :=
  (I₁ * ω.1 ^ 2 + I₂ * ω.2.1 ^ 2 + I₃ * ω.2.2 ^ 2) / 2

/-- Squared magnitude of angular momentum in body coordinates. -/
def angularMomentumSq (I₁ I₂ I₃ : ℝ) (ω : ℝ × ℝ × ℝ) : ℝ :=
  (I₁ * ω.1) ^ 2 + (I₂ * ω.2.1) ^ 2 + (I₃ * ω.2.2) ^ 2

/-- Along a differentiable curve in body angular-velocity coordinates, the
derivative of kinetic energy is the Euler energy-tangency numerator. This is
the chain-rule step connecting the pointwise vector-field identity above to
conservation along solutions. -/
theorem hasDerivAt_kineticEnergy_along_curve
    (I₁ I₂ I₃ : ℝ) {ω : ℝ → ℝ × ℝ × ℝ} {t : ℝ}
    (h₁ : HasDerivAt (fun s => (ω s).1) (vectorField I₁ I₂ I₃ (ω t)).1 t)
    (h₂ : HasDerivAt (fun s => (ω s).2.1) (vectorField I₁ I₂ I₃ (ω t)).2.1 t)
    (h₃ : HasDerivAt (fun s => (ω s).2.2) (vectorField I₁ I₂ I₃ (ω t)).2.2 t) :
    HasDerivAt (fun s => kineticEnergy I₁ I₂ I₃ (ω s))
      (energyDerivativeNumerator I₁ I₂ I₃ (ω t)) t := by
  have h₁sq := (h₁.pow 2).const_mul I₁
  have h₂sq := (h₂.pow 2).const_mul I₂
  have h₃sq := (h₃.pow 2).const_mul I₃
  have hsum := ((h₁sq.add h₂sq).add h₃sq).const_mul (1 / 2 : ℝ)
  convert hsum using 1 <;> (dsimp [kineticEnergy, energyDerivativeNumerator]; ring_nf)

/-- Along a differentiable curve in body angular-velocity coordinates, the
derivative of squared angular momentum is twice its tangency numerator. -/
theorem hasDerivAt_angularMomentumSq_along_curve
    (I₁ I₂ I₃ : ℝ) {ω : ℝ → ℝ × ℝ × ℝ} {t : ℝ}
    (h₁ : HasDerivAt (fun s => (ω s).1) (vectorField I₁ I₂ I₃ (ω t)).1 t)
    (h₂ : HasDerivAt (fun s => (ω s).2.1) (vectorField I₁ I₂ I₃ (ω t)).2.1 t)
    (h₃ : HasDerivAt (fun s => (ω s).2.2) (vectorField I₁ I₂ I₃ (ω t)).2.2 t) :
    HasDerivAt (fun s => angularMomentumSq I₁ I₂ I₃ (ω s))
      (2 * angularMomentumSqDerivativeNumerator I₁ I₂ I₃ (ω t)) t := by
  have h₁lin := h₁.const_mul I₁
  have h₂lin := h₂.const_mul I₂
  have h₃lin := h₃.const_mul I₃
  have h₁sq := h₁lin.pow 2
  have h₂sq := h₂lin.pow 2
  have h₃sq := h₃lin.pow 2
  have hsum := (h₁sq.add h₂sq).add h₃sq
  convert hsum using 1
  · funext s
    dsimp [angularMomentumSq]
  · dsimp [angularMomentumSqDerivativeNumerator]
    ring_nf

/-- Every differentiable solution of the torque-free Euler equations preserves
both first integrals infinitesimally. This is a local conservation theorem; it
assumes only the three derivative equations at the stated time. -/
theorem euler_solution_preserves_first_integrals_deriv
    (I₁ I₂ I₃ : ℝ) (hI₁ : I₁ ≠ 0) (hI₂ : I₂ ≠ 0) (hI₃ : I₃ ≠ 0)
    {ω : ℝ → ℝ × ℝ × ℝ} {t : ℝ}
    (h₁ : HasDerivAt (fun s => (ω s).1) (vectorField I₁ I₂ I₃ (ω t)).1 t)
    (h₂ : HasDerivAt (fun s => (ω s).2.1) (vectorField I₁ I₂ I₃ (ω t)).2.1 t)
    (h₃ : HasDerivAt (fun s => (ω s).2.2) (vectorField I₁ I₂ I₃ (ω t)).2.2 t) :
    HasDerivAt (fun s => kineticEnergy I₁ I₂ I₃ (ω s)) 0 t ∧
      HasDerivAt (fun s => angularMomentumSq I₁ I₂ I₃ (ω s)) 0 t := by
  constructor
  · have h := hasDerivAt_kineticEnergy_along_curve I₁ I₂ I₃ h₁ h₂ h₃
    rw [energyDerivativeNumerator_eq_zero I₁ I₂ I₃ hI₁ hI₂ hI₃ (ω t)] at h
    exact h
  · have h := hasDerivAt_angularMomentumSq_along_curve I₁ I₂ I₃ h₁ h₂ h₃
    rw [angularMomentumSqDerivativeNumerator_eq_zero I₁ I₂ I₃ hI₁ hI₂ hI₃ (ω t)] at h
    simpa using h

/-- A globally differentiable solution of the torque-free Euler equations
conserves kinetic energy and squared angular momentum between every pair of
times. The theorem is conditional on an actual solution curve; it proves the
conservation laws but does not construct a solution. -/
theorem euler_solution_conserves_first_integrals
    (I₁ I₂ I₃ : ℝ) (hI₁ : I₁ ≠ 0) (hI₂ : I₂ ≠ 0) (hI₃ : I₃ ≠ 0)
    (ω : ℝ → ℝ × ℝ × ℝ)
    (hsol : ∀ t,
      HasDerivAt (fun s => (ω s).1) (vectorField I₁ I₂ I₃ (ω t)).1 t ∧
      HasDerivAt (fun s => (ω s).2.1) (vectorField I₁ I₂ I₃ (ω t)).2.1 t ∧
      HasDerivAt (fun s => (ω s).2.2) (vectorField I₁ I₂ I₃ (ω t)).2.2 t)
    (s t : ℝ) :
    kineticEnergy I₁ I₂ I₃ (ω s) = kineticEnergy I₁ I₂ I₃ (ω t) ∧
      angularMomentumSq I₁ I₂ I₃ (ω s) = angularMomentumSq I₁ I₂ I₃ (ω t) := by
  have hfirst t := euler_solution_preserves_first_integrals_deriv
    I₁ I₂ I₃ hI₁ hI₂ hI₃ (hsol t).1 (hsol t).2.1 (hsol t).2.2
  have hEnergyDiff : Differentiable ℝ (fun r => kineticEnergy I₁ I₂ I₃ (ω r)) :=
    fun r => (hfirst r).1.differentiableAt
  have hEnergyDeriv r :
      deriv (fun q => kineticEnergy I₁ I₂ I₃ (ω q)) r = 0 := (hfirst r).1.deriv
  have hMomentumDiff :
      Differentiable ℝ (fun r => angularMomentumSq I₁ I₂ I₃ (ω r)) :=
    fun r => (hfirst r).2.differentiableAt
  have hMomentumDeriv r :
      deriv (fun q => angularMomentumSq I₁ I₂ I₃ (ω q)) r = 0 := (hfirst r).2.deriv
  exact ⟨is_const_of_deriv_eq_zero hEnergyDiff hEnergyDeriv s t,
    is_const_of_deriv_eq_zero hMomentumDiff hMomentumDeriv s t⟩

/-- A solution of the `(2,5,8)` torque-free Euler equations initialized at
`(ε,6,0)` remains on the two explicit quadratic levels used in the separatrix
reduction. This supplies those hypotheses from the differential equation and
initial condition, without claiming existence or uniqueness of such a curve. -/
theorem euler_solution_remains_on_initial_levels_2_5_8
    (ε : ℝ) (ω : ℝ → ℝ × ℝ × ℝ)
    (hinit : ω 0 = (ε, 6, 0))
    (hsol : ∀ t,
      HasDerivAt (fun s => (ω s).1) (vectorField 2 5 8 (ω t)).1 t ∧
      HasDerivAt (fun s => (ω s).2.1) (vectorField 2 5 8 (ω t)).2.1 t ∧
      HasDerivAt (fun s => (ω s).2.2) (vectorField 2 5 8 (ω t)).2.2 t)
    (t : ℝ) :
    kineticEnergy 2 5 8 (ω t) = 90 + ε ^ 2 ∧
      angularMomentumSq 2 5 8 (ω t) = 900 + 4 * ε ^ 2 := by
  have hconst := euler_solution_conserves_first_integrals
    2 5 8 (by norm_num) (by norm_num) (by norm_num) ω hsol 0 t
  constructor
  · calc
      kineticEnergy 2 5 8 (ω t) = kineticEnergy 2 5 8 (ω 0) := hconst.1.symm
      _ = kineticEnergy 2 5 8 (ε, 6, 0) := by rw [hinit]
      _ = 90 + ε ^ 2 := by norm_num [kineticEnergy]; ring
  · calc
      angularMomentumSq 2 5 8 (ω t) = angularMomentumSq 2 5 8 (ω 0) := hconst.2.symm
      _ = angularMomentumSq 2 5 8 (ε, 6, 0) := by rw [hinit]
      _ = 900 + 4 * ε ^ 2 := by norm_num [angularMomentumSq]; ring

/-- The energy-momentum balance `I₂ * (2E) = |L|²` implies this exact
quadratic relation between the first and third body angular-velocity
coordinates. When `0 < I₁ < I₂ < I₃`, this is the algebraic separatrix relation
through the intermediate-axis equilibrium. The identity itself is algebraic
and makes no assertion about time parametrization. -/
theorem energy_momentum_balance_quadratic_relation
    (I₁ I₂ I₃ : ℝ) (ω : ℝ × ℝ × ℝ)
    (hsep : I₂ * (2 * kineticEnergy I₁ I₂ I₃ ω) =
      angularMomentumSq I₁ I₂ I₃ ω) :
    I₁ * (I₂ - I₁) * ω.1 ^ 2 = I₃ * (I₃ - I₂) * ω.2.2 ^ 2 := by
  dsimp [kineticEnergy, angularMomentumSq] at hsep ⊢
  nlinarith [hsep]

/-- At the `(2,5,8)` intermediate-axis separatrix, the third squared body
angular-velocity coordinate is one quarter of the first. -/
theorem intermediate_axis_separatrix_2_5_8
    (ω : ℝ × ℝ × ℝ)
    (hsep : 5 * (2 * kineticEnergy 2 5 8 ω) = angularMomentumSq 2 5 8 ω) :
    ω.2.2 ^ 2 = ω.1 ^ 2 / 4 := by
  have h := energy_momentum_balance_quadratic_relation 2 5 8 ω hsep
  norm_num at h
  nlinarith [h]

/-- Exact values of the two first integrals at the proposed initial condition
for moments `(2,5,8)` and body angular velocity `(ε,6,0)`. -/
theorem initial_invariants_2_5_8 (ε : ℝ) :
    kineticEnergy 2 5 8 (ε, 6, 0) = 90 + ε ^ 2 ∧
      angularMomentumSq 2 5 8 (ε, 6, 0) = 900 + 4 * ε ^ 2 := by
  constructor <;> norm_num [kineticEnergy, angularMomentumSq] <;> ring

/-- For a nonzero perturbation in the proposed family, the conserved
`L²/(2E)` ratio lies strictly between the smallest and intermediate principal
moments. This places the reduced motion on the first-axis rotation side of
the intermediate-axis separatrix; it does not construct an orbit or its period. -/
theorem initial_ratio_between_first_and_intermediate_moments
    (ε : ℝ) (hε : ε ≠ 0) :
    2 < (900 + 4 * ε ^ 2) / (180 + 2 * ε ^ 2) ∧
      (900 + 4 * ε ^ 2) / (180 + 2 * ε ^ 2) < 5 := by
  have hden : 0 < 180 + 2 * ε ^ 2 := by positivity
  constructor
  · apply (lt_div_iff₀ hden).2
    nlinarith
  · apply (div_lt_iff₀ hden).2
    nlinarith [sq_pos_of_ne_zero hε]

/-- The linearized intermediate-axis growth-rate squared for the Euler top.
This is the square of the hyperbolic exponent obtained by linearizing the
first and third Euler equations at `(0, Ω, 0)`. -/
def intermediateAxisGrowthRateSq (I₁ I₂ I₃ Ω : ℝ) : ℝ :=
  Ω ^ 2 * ((I₃ - I₂) * (I₂ - I₁) / (I₁ * I₃))

/-- For `(I₁,I₂,I₃)=(2,5,8)` and intermediate-axis spin `Ω=6`, the squared
linear growth rate is `81/4`, hence the positive growth rate is `9/2`. -/
theorem intermediateAxisGrowthRateSq_2_5_8 :
    intermediateAxisGrowthRateSq 2 5 8 6 = (81 : ℝ) / 4 := by
  norm_num [intermediateAxisGrowthRateSq]

/-- On the common energy and angular-momentum level through `(ε,6,0)`, the
second and third squared body angular-velocity coordinates are determined by
the first. This is the algebraic reduction of the two conserved quadrics; it
does not assert that every point on the level set lies on one chosen orbit. -/
theorem remaining_coordinates_from_initial_levels
    (ε : ℝ) (ω : ℝ × ℝ × ℝ)
    (hE : kineticEnergy 2 5 8 ω = 90 + ε ^ 2)
    (hL : angularMomentumSq 2 5 8 ω = 900 + 4 * ε ^ 2) :
    ω.2.1 ^ 2 = 36 + (4 / 5 : ℝ) * (ε ^ 2 - ω.1 ^ 2) ∧
      ω.2.2 ^ 2 = (ω.1 ^ 2 - ε ^ 2) / 4 := by
  have hE' : 2 * ω.1 ^ 2 + 5 * ω.2.1 ^ 2 + 8 * ω.2.2 ^ 2 =
      180 + 2 * ε ^ 2 := by
    dsimp [kineticEnergy] at hE
    linarith
  have hL' : 4 * ω.1 ^ 2 + 25 * ω.2.1 ^ 2 + 64 * ω.2.2 ^ 2 =
      900 + 4 * ε ^ 2 := by
    dsimp [angularMomentumSq] at hL
    nlinarith
  have hω₃ : ω.2.2 ^ 2 = (ω.1 ^ 2 - ε ^ 2) / 4 := by
    nlinarith [hE', hL']
  constructor
  · nlinarith [hE', hω₃]
  · exact hω₃

/-- The invariant levels through `(ε,6,0)` place the squared coordinates in
the closed intervals needed for the reduced one-dimensional dynamics:
`ε² ≤ ω₁² ≤ 45 + ε²` and `0 ≤ ω₃² ≤ 45/4`. The bounds follow from the
level equations and nonnegativity of real squares; they describe the level set,
without asserting that a solution visits every point of these intervals. -/
theorem reduced_coordinate_closed_bounds
    (ε : ℝ) (ω : ℝ × ℝ × ℝ)
    (hE : kineticEnergy 2 5 8 ω = 90 + ε ^ 2)
    (hL : angularMomentumSq 2 5 8 ω = 900 + 4 * ε ^ 2) :
    ε ^ 2 ≤ ω.1 ^ 2 ∧ ω.1 ^ 2 ≤ 45 + ε ^ 2 ∧
      0 ≤ ω.2.2 ^ 2 ∧ ω.2.2 ^ 2 ≤ 45 / 4 ∧ 0 ≤ ω.2.1 ^ 2 := by
  have hcoords := remaining_coordinates_from_initial_levels ε ω hE hL
  refine ⟨?_, ?_, sq_nonneg _, ?_, sq_nonneg _⟩
  · nlinarith [hcoords.2, sq_nonneg ω.2.2]
  · nlinarith [hcoords.1, sq_nonneg ω.2.1]
  · nlinarith [hcoords.1, sq_nonneg ω.2.1]

/-- The first and third squared angular-velocity coordinates on the invariant
levels through `(ε, 6, 0)` satisfy this exact relation. In particular, when
`ε ≠ 0`, the first coordinate cannot vanish anywhere on the common level set.
This is a level-set consequence and does not assert trajectory existence or
periodicity. -/
theorem first_coordinate_square_and_nonzero
    (ε : ℝ) (ω : ℝ × ℝ × ℝ)
    (hE : kineticEnergy 2 5 8 ω = 90 + ε ^ 2)
    (hL : angularMomentumSq 2 5 8 ω = 900 + 4 * ε ^ 2) :
    ω.1 ^ 2 = ε ^ 2 + 4 * ω.2.2 ^ 2 ∧
      (ε ≠ 0 → ω.1 ≠ 0) := by
  have hω₃ := (remaining_coordinates_from_initial_levels ε ω hE hL).2
  constructor
  · nlinarith [hω₃]
  · intro hε hω₁
    rw [hω₁] at hω₃
    have hεsq : 0 < ε ^ 2 := sq_pos_of_ne_zero hε
    nlinarith [sq_nonneg ω.2.2]

/-- The squared derivative of `ω₁²` along the torque-free Euler vector field
has the cubic factorization forced by the two conserved levels through
`(ε,6,0)`. This is the reduced one-dimensional algebraic equation preceding
the elliptic-integral period calculation. -/
theorem first_coordinate_derivative_sq_factorization
    (ε : ℝ) (ω : ℝ × ℝ × ℝ)
    (hE : kineticEnergy 2 5 8 ω = 90 + ε ^ 2)
    (hL : angularMomentumSq 2 5 8 ω = 900 + 4 * ε ^ 2) :
    (2 * ω.1 * (vectorField 2 5 8 ω).1) ^ 2 =
      (9 / 5 : ℝ) * ω.1 ^ 2 * (ω.1 ^ 2 - ε ^ 2) *
        (45 + ε ^ 2 - ω.1 ^ 2) := by
  obtain ⟨hω₂, hω₃⟩ := remaining_coordinates_from_initial_levels ε ω hE hL
  change (2 * ω.1 * (((5 - 8) * ω.2.1 * ω.2.2) / 2)) ^ 2 = _
  have hderiv :
      (2 * ω.1 * (((5 - 8) * ω.2.1 * ω.2.2) / 2)) ^ 2 =
        9 * ω.1 ^ 2 * ω.2.1 ^ 2 * ω.2.2 ^ 2 := by
    ring
  rw [hderiv, hω₂, hω₃]
  ring

/-- Along an actual `(2,5,8)` Euler solution starting at `(ε,6,0)`, the
first coordinate squared satisfies the reduced scalar differential identity
obtained from the conserved levels. This connects the ODE to the algebraic
cubic used in a period integral; it does not infer a period from that identity. -/
theorem euler_solution_first_coordinate_reduced_law
    (ε : ℝ) (ω : ℝ → ℝ × ℝ × ℝ)
    (hinit : ω 0 = (ε, 6, 0))
    (hsol : ∀ t,
      HasDerivAt (fun s => (ω s).1) (vectorField 2 5 8 (ω t)).1 t ∧
      HasDerivAt (fun s => (ω s).2.1) (vectorField 2 5 8 (ω t)).2.1 t ∧
      HasDerivAt (fun s => (ω s).2.2) (vectorField 2 5 8 (ω t)).2.2 t)
    (t : ℝ) :
    (deriv (fun s => (ω s).1 ^ 2) t) ^ 2 =
      (9 / 5 : ℝ) * (ω t).1 ^ 2 * ((ω t).1 ^ 2 - ε ^ 2) *
        (45 + ε ^ 2 - (ω t).1 ^ 2) := by
  have hlevels := euler_solution_remains_on_initial_levels_2_5_8 ε ω hinit hsol t
  have hsq := (hsol t).1.pow 2
  have hderiv : deriv (fun s => (ω s).1 ^ 2) t =
      2 * (ω t).1 * (vectorField 2 5 8 (ω t)).1 := by
    change deriv ((fun s => (ω s).1) ^ 2) t = _
    simpa [pow_one] using hsq.deriv
  rw [hderiv]
  exact first_coordinate_derivative_sq_factorization ε (ω t) hlevels.1 hlevels.2

/-- The first coordinate of such a solution has no stationary point while its
square lies strictly between the two reduced turning values. The cubic right
side is then strictly positive, so the derivative cannot vanish. This is a
local branch fact, not a global monotonicity or period theorem. -/
theorem euler_solution_first_coordinate_no_interior_turn
    (ε : ℝ) (ω : ℝ → ℝ × ℝ × ℝ)
    (hinit : ω 0 = (ε, 6, 0))
    (hsol : ∀ t,
      HasDerivAt (fun s => (ω s).1) (vectorField 2 5 8 (ω t)).1 t ∧
      HasDerivAt (fun s => (ω s).2.1) (vectorField 2 5 8 (ω t)).2.1 t ∧
      HasDerivAt (fun s => (ω s).2.2) (vectorField 2 5 8 (ω t)).2.2 t)
    (t : ℝ)
    (hlo : ε ^ 2 < (ω t).1 ^ 2)
    (hhi : (ω t).1 ^ 2 < 45 + ε ^ 2) :
    deriv (fun s => (ω s).1 ^ 2) t ≠ 0 := by
  have hlaw := euler_solution_first_coordinate_reduced_law ε ω hinit hsol t
  have hx : 0 < (ω t).1 ^ 2 := lt_of_le_of_lt (sq_nonneg ε) hlo
  have _hlo' : 0 < (ω t).1 ^ 2 - ε ^ 2 := sub_pos.mpr hlo
  have _hhi' : 0 < 45 + ε ^ 2 - (ω t).1 ^ 2 := sub_pos.mpr hhi
  have hpositive :
      0 < (9 / 5 : ℝ) * (ω t).1 ^ 2 * ((ω t).1 ^ 2 - ε ^ 2) *
        (45 + ε ^ 2 - (ω t).1 ^ 2) := by positivity
  intro hzero
  rw [hzero] at hlaw
  rw [← hlaw] at hpositive
  norm_num at hpositive

/-- The third Euler equation, restricted to the two invariant levels through
`(ε,6,0)`, has the exact reduced-speed factorization

`(4 ω̇₃)² = (9/5) (45 - 4 ω₃²) (ε² + 4 ω₃²)`.

This is the algebraic input for the elliptic-integral period representation.
It does not assert the sign of `ω̇₃` on a particular orbit or any period
asymptotic. -/
theorem third_coordinate_derivative_sq_factorization
    (ε : ℝ) (ω : ℝ × ℝ × ℝ)
    (hE : kineticEnergy 2 5 8 ω = 90 + ε ^ 2)
    (hL : angularMomentumSq 2 5 8 ω = 900 + 4 * ε ^ 2) :
    (4 * (vectorField 2 5 8 ω).2.2) ^ 2 =
      (9 / 5 : ℝ) * (45 - 4 * ω.2.2 ^ 2) * (ε ^ 2 + 4 * ω.2.2 ^ 2) := by
  have hω₂ := (remaining_coordinates_from_initial_levels ε ω hE hL).1
  have hω₁ : ω.1 ^ 2 = ε ^ 2 + 4 * ω.2.2 ^ 2 :=
    (first_coordinate_square_and_nonzero ε ω hE hL).1
  have hω₂' : ω.2.1 ^ 2 = 36 - (16 / 5 : ℝ) * ω.2.2 ^ 2 := by
    rw [hω₁] at hω₂
    nlinarith [hω₂]
  change (4 * (((2 - 5) * ω.1 * ω.2.1) / 8)) ^ 2 = _
  have hderiv :
      (4 * (((2 - 5) * ω.1 * ω.2.1) / 8)) ^ 2 =
        (9 / 4 : ℝ) * ω.1 ^ 2 * ω.2.1 ^ 2 := by
    ring
  rw [hderiv, hω₁, hω₂']
  field_simp
  ring

end InfoGeometry.Dynamics.TorqueFreeEulerTop
