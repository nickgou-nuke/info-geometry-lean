/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import InfoGeometry.Thermo.RealMatrixGibbsMetriplectic
import InfoGeometry.OperatorAlgebra.RealPhaseObservableExample

/-!
# A nonzero real phase field at a Gibbs density

The normalized exponential of a self-adjoint exponent has exactly the same
commutant as the exponent. Combining this existing Gibbs theorem with the
real phase bracket identifies the stationary points of the reversible density
field, without assuming that the Hamiltonian commutes with the exponent.

The explicit four-dimensional example gives a nonzero reversible vector at
a faithful Gibbs state. This statement concerns the vector field at that
state; it does not assert existence of a solution trajectory.
-/

noncomputable section

namespace InfoGeometry.Thermo.RealMatrixGibbs

open InfoGeometry.OperatorAlgebra.RealPhaseInnerDerivation
open InfoGeometry.OperatorAlgebra.RealPhaseObservableBracket
open scoped Matrix MatrixOrder Matrix.Norms.L2Operator

variable {n : Type*} [Fintype n] [DecidableEq n] [Nonempty n]

local notation "Mat" => Matrix n n ℝ

/-- A phase-preserving self-adjoint exponent is stationary under the real
phase generator exactly when it commutes with the Hamiltonian. This
equivalence does not need the Hamiltonian to be self-adjoint or the phase to
be skew-adjoint; those hypotheses concern the adjoint type of the flow. -/
theorem phase_density_field_eq_zero_iff (J H K : Mat)
    (hK : IsSelfAdjoint K) (hJ : J * J = -1) (hJK : Commute J K) :
    matrixCommutatorCLM (generator J H) (density K) = 0 ↔ Commute H K := by
  constructor
  · intro hzero
    change generator J H * density K - density K * generator J H = 0 at hzero
    have hGρ : Commute (generator J H) (density K) := sub_eq_zero.mp hzero
    have hGK : Commute (generator J H) K :=
      ((density_commutes_iff K (generator J H) hK).mp hGρ.symm).symm
    apply (phaseBracket_eq_zero_iff J H K hJ).mp
    rw [phaseBracket_eq_innerDerivative J H K hJK]
    change generator J H * K - K * generator J H = 0
    exact sub_eq_zero.mpr hGK.eq
  · intro hHK
    have hbracket := (phaseBracket_eq_zero_iff J H K hJ).mpr hHK
    rw [phaseBracket_eq_innerDerivative J H K hJK] at hbracket
    change generator J H * K - K * generator J H = 0 at hbracket
    have hGK : Commute (generator J H) K := sub_eq_zero.mp hbracket
    have hGρ : Commute (generator J H) (density K) :=
      ((density_commutes_iff K (generator J H) hK).mpr hGK.symm).symm
    rw [matrixCommutatorCLM_apply, hGρ.eq, sub_self]

end InfoGeometry.Thermo.RealMatrixGibbs

namespace InfoGeometry.OperatorAlgebra.RealPhaseObservableExample

open InfoGeometry.OperatorAlgebra.RealPhaseInnerDerivation
open InfoGeometry.Thermo.RealMatrixGibbs
open scoped Matrix MatrixOrder Matrix.Norms.L2Operator

/-- The four-dimensional self-adjoint exponent `A` gives a Gibbs state with
a genuinely nonzero reversible density vector under the Hamiltonian `H`. -/
theorem reversible_density_field_ne_zero :
    matrixCommutatorCLM (generator J H) (density A) ≠ 0 := by
  intro hzero
  exact H_A_not_commute
    ((phase_density_field_eq_zero_iff J H A A_star J_sq J_commutes_A).mp hzero)

end InfoGeometry.OperatorAlgebra.RealPhaseObservableExample
