/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import InfoGeometry.OperatorAlgebra.DerivationGaugeTransport
import InfoGeometry.Geometry.CliffordConnectionCompatibility
import InfoGeometry.Algebra.NoncommutativeCovariantDiracZornSynthesis
set_option autoImplicit false

/-!
# Actual covariant derivatives in the split Pauli--Dirac square

The existing `vecOp` and `diracZornOp` are evaluated in the native algebra
`Module.End R A`, using the existing fundamental connection `D + L_Γ`.
Their curvature terms are consequently left actions of the actual
Chevalley--Eilenberg curvature, with the correction `∇_[x,y]` retained for
noncommuting direction fields. Central curvature remains visible.

A coefficient `m : A` acts by left multiplication. Its mixed commutator is
the negative left action of its adjoint covariant derivative, including
`[Γ_x, m]`. This supplies the mass-gradient blocks in the nested square.

The algebra `A` is associative and can be noncommutative. All statements
specialize to `R = ℝ`; no external complex scalar or inverse is introduced.
The displayed Pauli representation has three generator squares `(+, +, -)`
and lives in `M₂ (Module.End R A)`; the doubled operator lives in
`M₂ (M₂ (Module.End R A))`. These are algebraic operators on the regular
module, not a constructed four-dimensional Lorentz spinor bundle. A physical
stress tensor, a quantum anomaly, or a common domain for unbounded operators
requires separate data and theorems.
-/

noncomputable section

namespace InfoGeometry.OperatorAlgebra.CovariantPauliDiracBridge

open InfoGeometry.Algebra
open InfoGeometry.Algebra.DerivationLieLane
open InfoGeometry.OperatorAlgebra.DerivationDifferentialForms
open InfoGeometry.Algebra.NoncommutativeCliffordPrimitives
open InfoGeometry.Algebra.NoncommutativeCovariantDiracZornSynthesis

attribute [local instance 100] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

variable {R A : Type*} [CommRing R] [Ring A] [Algebra R A]
variable (K : DerivationLieLane R A)

private theorem fundamental_commutator_eq (Γ : OneForm K) (x y : K.L) :
    ⁅fundamentalCovariantDerivative K Γ x,
      fundamentalCovariantDerivative K Γ y⁆ =
      LinearMap.mulLeft R (connectionCurvature K Γ x y) +
        fundamentalCovariantDerivative K Γ ⁅x, y⁆ := by
  exact sub_eq_iff_eq_add.mp
    (fundamentalCovariantDerivative_commutator_eq K Γ x y)

/-- The existing split Pauli square, now evaluated on actual fundamental
connections. Each bivector coefficient retains both the curvature left
action and the correction from the bracket of the direction fields. -/
theorem pauli_square_eq_curvature_and_frame_brackets
    (Γ : OneForm K) (x₁ x₂ x₃ : K.L) :
    let nabla := fundamentalCovariantDerivative K Γ
    vecOp (nabla x₁) (nabla x₂) (nabla x₃) * vecOp (nabla x₁) (nabla x₂) (nabla x₃) =
      fiberEmbed (nabla x₁ * nabla x₁ + nabla x₂ * nabla x₂ - nabla x₃ * nabla x₃) +
        vecOp
          (LinearMap.mulLeft R (connectionCurvature K Γ x₂ x₃) + nabla ⁅x₂, x₃⁆)
          (LinearMap.mulLeft R (connectionCurvature K Γ x₃ x₁) + nabla ⁅x₃, x₁⁆)
          (-(LinearMap.mulLeft R (connectionCurvature K Γ x₁ x₂) + nabla ⁅x₁, x₂⁆)) := by
  dsimp only
  have h := (zorn_vector_product_dot_plus_cross
    (0 : Module.End R A) 0 0 0 0 0
    (fundamentalCovariantDerivative K Γ x₁)
    (fundamentalCovariantDerivative K Γ x₂)
    (fundamentalCovariantDerivative K Γ x₃)).2
  rw [fundamental_commutator_eq, fundamental_commutator_eq,
    fundamental_commutator_eq] at h
  exact h

/-- Commuting direction fields remove the frame-bracket terms, while the
connection curvature remains. Flatness of the connection is not assumed. -/
theorem pauli_square_of_commuting_directions
    (Γ : OneForm K) (x₁ x₂ x₃ : K.L)
    (h₂₃ : ⁅x₂, x₃⁆ = 0) (h₃₁ : ⁅x₃, x₁⁆ = 0) (h₁₂ : ⁅x₁, x₂⁆ = 0) :
    let nabla := fundamentalCovariantDerivative K Γ
    vecOp (nabla x₁) (nabla x₂) (nabla x₃) * vecOp (nabla x₁) (nabla x₂) (nabla x₃) =
      fiberEmbed (nabla x₁ * nabla x₁ + nabla x₂ * nabla x₂ - nabla x₃ * nabla x₃) +
        vecOp
          (LinearMap.mulLeft R (connectionCurvature K Γ x₂ x₃))
          (LinearMap.mulLeft R (connectionCurvature K Γ x₃ x₁))
          (-LinearMap.mulLeft R (connectionCurvature K Γ x₁ x₂)) := by
  simpa only [h₂₃, h₃₁, h₁₂, map_zero, add_zero] using
    pauli_square_eq_curvature_and_frame_brackets K Γ x₁ x₂ x₃

/-- Left multiplication by a noncentral mass coefficient has a commutator
with the fundamental connection equal to the negative covariant mass
gradient. This specializes the existing Clifford compatibility theorem to
the CE connection, without assuming that `m` commutes with `Γ x`. -/
theorem mass_mulLeft_commutator (Γ : OneForm K) (x : K.L) (m : A) :
    ⁅LinearMap.mulLeft R m, fundamentalCovariantDerivative K Γ x⁆ =
      -LinearMap.mulLeft R (covariantDerivative K Γ x m) := by
  have h :=
    InfoGeometry.Geometry.AssociativeGaugeConnection.covariantDerivative_mulLeft_commutator
      (K.operatorAction x) (K.operatorAction_leibniz x) (Γ x) m
  have hconnection :
      InfoGeometry.Geometry.AssociativeGaugeConnection.covariantDerivative
        (K.operatorAction x) (Γ x) = fundamentalCovariantDerivative K Γ x := by
    ext a
    rfl
  have hgradient :
      InfoGeometry.Geometry.AssociativeGaugeConnection.adjointCovariantDerivative
        (K.operatorAction x) (Γ x) m = covariantDerivative K Γ x m := by
    change K.operatorAction x m + (Γ x * m - m * Γ x) =
      K.operatorAction x m + Γ x * m - m * Γ x
    abel
  rw [hconnection, hgradient] at h
  rw [← h]
  simp only [Ring.lie_def]
  abel

/-- The mass-gradient commutator in the existing Pauli block. The entries
are covariant derivatives of `m`, not unspecified commutator placeholders. -/
theorem mass_pauli_commutator (Γ : OneForm K) (x₁ x₂ x₃ : K.L) (m : A) :
    ⁅fiberEmbed (LinearMap.mulLeft R m),
      vecOp (fundamentalCovariantDerivative K Γ x₁)
        (fundamentalCovariantDerivative K Γ x₂)
        (fundamentalCovariantDerivative K Γ x₃)⁆ =
      vecOp
        (-LinearMap.mulLeft R (covariantDerivative K Γ x₁ m))
        (-LinearMap.mulLeft R (covariantDerivative K Γ x₂ m))
        (-LinearMap.mulLeft R (covariantDerivative K Γ x₃ m)) := by
  have hblock (b D₁ D₂ D₃ : Module.End R A) :
      ⁅fiberEmbed b, vecOp D₁ D₂ D₃⁆ = vecOp ⁅b, D₁⁆ ⁅b, D₂⁆ ⁅b, D₃⁆ := by
    apply ext_fin2 <;> simp [Ring.lie_def, fiberEmbed] <;> noncomm_ring
  rw [hblock, mass_mulLeft_commutator, mass_mulLeft_commutator,
    mass_mulLeft_commutator]

/-- Squaring the existing doubled Dirac block gives the split kinetic term,
the left action of CE curvature with all frame-bracket corrections, and the
covariant mass-gradient off-diagonal blocks. The order of every coefficient
product is retained. -/
theorem dirac_square_eq_curvature_and_mass_gradient
    (Γ : OneForm K) (x₁ x₂ x₃ : K.L) (m : A) :
    let nabla := fundamentalCovariantDerivative K Γ
    let M := LinearMap.mulLeft R m
    let D := diracZornOp M (-M) (nabla x₁) (nabla x₂) (nabla x₃) (nabla x₁) (nabla x₂) (nabla x₃)
    let T := fiberEmbed (M * M + (nabla x₁ * nabla x₁ + nabla x₂ * nabla x₂ - nabla x₃ * nabla x₃)) +
      vecOp
        (LinearMap.mulLeft R (connectionCurvature K Γ x₂ x₃) + nabla ⁅x₂, x₃⁆)
        (LinearMap.mulLeft R (connectionCurvature K Γ x₃ x₁) + nabla ⁅x₃, x₁⁆)
        (-(LinearMap.mulLeft R (connectionCurvature K Γ x₁ x₂) + nabla ⁅x₁, x₂⁆))
    let G := vecOp
      (-LinearMap.mulLeft R (covariantDerivative K Γ x₁ m))
      (-LinearMap.mulLeft R (covariantDerivative K Γ x₂ m))
      (-LinearMap.mulLeft R (covariantDerivative K Γ x₃ m))
    D * D = mat2 T G (-G) T := by
  dsimp only
  have h := all_scales_inductive_covariant_dirac_zorn_wave_square
    (B := Module.End R A) 0 (LinearMap.mulLeft R m)
    (fundamentalCovariantDerivative K Γ x₁)
    (fundamentalCovariantDerivative K Γ x₂)
    (fundamentalCovariantDerivative K Γ x₃)
  dsimp only at h
  rw [fundamental_commutator_eq, fundamental_commutator_eq,
    fundamental_commutator_eq, mass_pauli_commutator] at h
  exact h

end InfoGeometry.OperatorAlgebra.CovariantPauliDiracBridge
