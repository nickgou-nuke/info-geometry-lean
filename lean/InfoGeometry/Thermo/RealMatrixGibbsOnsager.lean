/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import InfoGeometry.Thermo.RealMatrixGibbsMobilityPositivity
import InfoGeometry.OperatorAlgebra.InnerDivergenceCharge

/-! # Real commutator Onsager transport from the Gibbs exponential response

The actual continuous inner derivations act on the full real matrix algebra.
Cyclic trace computes their Hilbert--Schmidt adjoints. Composing them with
the normalized exponential response produces a symmetric nonnegative Onsager
operator, with the identity in its kernel and traceless outputs.

The divergence reuses the existing finite inner-divergence owner, with the
negative-adjoint convention. The flux is the Gibbs response to the commutator
gradient. The logarithm chain rule identifies the surprisal-driven direction
with a double-commutator heat direction. A self-adjoint generator family makes
that direction a self-adjoint, traceless matrix tangent.

No positive trajectory, Wasserstein distance, transport minimizer, continuum
spatial field, or Maxwell field equation is constructed in this owner.
-/

noncomputable section

namespace InfoGeometry.Thermo.RealMatrixGibbs

open scoped BigOperators Matrix MatrixOrder Matrix.Norms.L2Operator

attribute [local instance 100] LieRing.ofAssociativeRing

variable {n : Type*} [Fintype n] [DecidableEq n]

local notation "Mat" => Matrix n n ℝ

/-- The native continuous inner derivation on the full real matrix algebra. -/
def matrixCommutatorCLM (L : Mat) : Mat →L[ℝ] Mat :=
  ContinuousLinearMap.mul ℝ Mat L - (ContinuousLinearMap.mul ℝ Mat).flip L

@[simp] theorem matrixCommutatorCLM_apply (L A : Mat) :
    matrixCommutatorCLM L A = L * A - A * L := rfl

@[simp] theorem matrixCommutatorCLM_one (L : Mat) :
    matrixCommutatorCLM L (1 : Mat) = 0 := by
  simp only [matrixCommutatorCLM_apply, mul_one, one_mul, sub_self]

/-- The existing finite cyclic-trace theorem applies to these actual
continuous inner derivations. -/
theorem trace_matrixCommutatorCLM (L A : Mat) :
    Matrix.trace (matrixCommutatorCLM L A) = 0 := by
  simpa only [matrixCommutatorCLM_apply, Ring.lie_def] using
    InfoGeometry.OperatorAlgebra.InnerDivergenceCharge.trace_commutator L A

/-- The Hilbert--Schmidt adjoint of the commutator with L is the commutator
with its transpose. This is valid for arbitrary full real matrices. -/
theorem trace_star_matrixCommutatorCLM (L A B : Mat) :
    Matrix.trace (star A * matrixCommutatorCLM L B) =
      Matrix.trace (star (matrixCommutatorCLM (star L) A) * B) := by
  simp only [matrixCommutatorCLM_apply, star_sub, star_mul, star_star,
    sub_mul, mul_sub, Matrix.trace_sub, mul_assoc]
  rw [Matrix.trace_mul_comm L (star A * B)]
  simp only [mul_assoc]

variable {ι : Type*} [Fintype ι]

/-- A finite sum of adjoint-gradient, Gibbs mobility, and gradient
compositions. The intermediate matrix need not be self-adjoint. -/
def gibbsOnsager (K : Mat) (L : ι → Mat) : Mat →L[ℝ] Mat :=
  ∑ i, (matrixCommutatorCLM (star (L i))).comp
    ((gibbsMobility K).comp (matrixCommutatorCLM (L i)))

@[simp] theorem gibbsOnsager_apply (K : Mat) (L : ι → Mat) (A : Mat) :
    gibbsOnsager K L A =
      ∑ i, matrixCommutatorCLM (star (L i))
        (gibbsMobility K (matrixCommutatorCLM (L i) A)) := by
  simp only [gibbsOnsager, sum_apply,
    ContinuousLinearMap.comp_apply]

/-- Every output has zero trace, without symmetry assumptions on the frame. -/
theorem trace_gibbsOnsager (K : Mat) (L : ι → Mat) (A : Mat) :
    Matrix.trace (gibbsOnsager K L A) = 0 := by
  rw [gibbsOnsager_apply, Matrix.trace_sum]
  exact Finset.sum_eq_zero (fun i _ => trace_matrixCommutatorCLM _ _)

/-- Scalar normalization directions are in the kernel of the Onsager map. -/
@[simp] theorem gibbsOnsager_one (K : Mat) (L : ι → Mat) :
    gibbsOnsager K L (1 : Mat) = 0 := by
  simp only [gibbsOnsager_apply, matrixCommutatorCLM_one, map_zero,
    Finset.sum_const_zero]

/-- The Onsager quadratic form is the sum of the actual Gibbs response
forms on commutator gradients. -/
theorem trace_star_gibbsOnsager_eq_sum (K : Mat) (L : ι → Mat) (A B : Mat) :
    Matrix.trace (star A * gibbsOnsager K L B) =
      ∑ i, Matrix.trace (star (matrixCommutatorCLM (L i) A) *
        gibbsMobility K (matrixCommutatorCLM (L i) B)) := by
  rw [gibbsOnsager_apply, Finset.mul_sum, Matrix.trace_sum]
  apply Finset.sum_congr rfl
  intro i _
  simpa only [star_star] using
    trace_star_matrixCommutatorCLM (star (L i)) A
      (gibbsMobility K (matrixCommutatorCLM (L i) B))

/-- Symmetry of the actual real Onsager response. -/
theorem trace_star_gibbsOnsager_symm (K : Mat) (L : ι → Mat)
    (A B : Mat) (hK : IsSelfAdjoint K) :
    Matrix.trace (star A * gibbsOnsager K L B) =
      Matrix.trace (star B * gibbsOnsager K L A) := by
  rw [trace_star_gibbsOnsager_eq_sum, trace_star_gibbsOnsager_eq_sum]
  exact Finset.sum_congr rfl (fun i _ =>
    trace_star_gibbsMobility_symm K
      (matrixCommutatorCLM (L i) A) (matrixCommutatorCLM (L i) B) hK)

/-- Nonnegative response on the full matrix carrier, including skew forces
arising as commutators of symmetric matrices. -/
theorem trace_star_gibbsOnsager_nonneg [Nonempty n]
    (K : Mat) (L : ι → Mat) (A : Mat) (hK : IsSelfAdjoint K) :
    0 ≤ Matrix.trace (star A * gibbsOnsager K L A) := by
  rw [trace_star_gibbsOnsager_eq_sum]
  exact Finset.sum_nonneg (fun i _ =>
    trace_star_gibbsMobility_nonneg K (matrixCommutatorCLM (L i) A) hK)

/-- The bilinear trace form has the same positive value on self-adjoint
potentials, as required by the actual entropy derivative. -/
theorem trace_mul_gibbsOnsager_nonneg [Nonempty n]
    (K : Mat) (L : ι → Mat) (A : Mat)
    (hK : IsSelfAdjoint K) (hA : IsSelfAdjoint A) :
    0 ≤ Matrix.trace (A * gibbsOnsager K L A) := by
  simpa only [hA.star_eq] using trace_star_gibbsOnsager_nonneg K L A hK

/-- The finite operator flux is mobility applied to the commutator gradient. -/
def gibbsCommutatorFlux (K : Mat) (L : ι → Mat) (A : Mat) : ι → Mat :=
  fun i => gibbsMobility K (matrixCommutatorCLM (L i) A)

/-- Negative adjoint divergence, using the existing finite inner-divergence
operator rather than identifying it with spatial coordinate divergence. -/
def gibbsDivergence (L : ι → Mat) (W : ι → Mat) : Mat :=
  -InfoGeometry.OperatorAlgebra.InnerDivergenceCharge.innerDivergence
    (fun i => star (L i)) W

theorem gibbsDivergence_apply (L : ι → Mat) (W : ι → Mat) :
    gibbsDivergence L W =
      -(∑ i, matrixCommutatorCLM (star (L i)) (W i)) := by
  simp only [gibbsDivergence,
    InfoGeometry.OperatorAlgebra.InnerDivergenceCharge.innerDivergence,
    Ring.lie_def, matrixCommutatorCLM_apply]

/-- Global trace cancellation is inherited from the finite divergence owner. -/
theorem trace_gibbsDivergence (L : ι → Mat) (W : ι → Mat) :
    Matrix.trace (gibbsDivergence L W) = 0 := by
  rw [gibbsDivergence, Matrix.trace_neg,
    InfoGeometry.OperatorAlgebra.InnerDivergenceCharge.trace_innerDivergence,
    neg_zero]

/-- The constructed Onsager response is minus divergence of its flux. -/
theorem gibbsDivergence_gibbsCommutatorFlux (K : Mat) (L : ι → Mat) (A : Mat) :
    gibbsDivergence L (gibbsCommutatorFlux K L A) = -gibbsOnsager K L A := by
  rw [gibbsDivergence_apply, gibbsOnsager_apply]
  rfl

/-- Exact finite-generator continuity for the constructed constitutive flux. -/
theorem gibbsOnsager_add_divergence_flux (K : Mat) (L : ι → Mat) (A : Mat) :
    gibbsOnsager K L A +
      gibbsDivergence L (gibbsCommutatorFlux K L A) = 0 := by
  rw [gibbsDivergence_gibbsCommutatorFlux, add_neg_cancel]

/-- The native logarithm chain rule removes the state-dependent mobility
from the commutator-gradient expression. -/
theorem gibbsOnsager_log_density [Nonempty n]
    (K : Mat) (L : ι → Mat) (hK : IsSelfAdjoint K) :
    gibbsOnsager K L (CFC.log (density K)) =
      ∑ i, matrixCommutatorCLM (star (L i))
        (matrixCommutatorCLM (L i) (density K)) := by
  rw [gibbsOnsager_apply]
  apply Finset.sum_congr rfl
  intro i _
  simpa only [matrixCommutatorCLM_apply] using
    congrArg (matrixCommutatorCLM (star (L i)))
      (gibbsMobility_log_density_commutator K (L i) hK)

/-- Surprisal has the sign producing heat: O h equals the negative sum of
adjoint double commutators of the actual Gibbs density. -/
theorem gibbsOnsager_surprisal_heat [Nonempty n]
    (K : Mat) (L : ι → Mat) (hK : IsSelfAdjoint K) :
    gibbsOnsager K L (surprisal K) =
      -(∑ i, matrixCommutatorCLM (star (L i))
        (matrixCommutatorCLM (L i) (density K))) := by
  rw [surprisal, map_neg, gibbsOnsager_log_density K L hK]

omit [Fintype ι] in
/-- The actual surprisal flux is the negative density commutator. -/
theorem gibbsCommutatorFlux_surprisal [Nonempty n]
    (K : Mat) (L : ι → Mat) (hK : IsSelfAdjoint K) (i : ι) :
    gibbsCommutatorFlux K L (surprisal K) i =
      -(matrixCommutatorCLM (L i) (density K)) := by
  change gibbsMobility K (L i * surprisal K - surprisal K * L i) =
    -(L i * density K - density K * L i)
  rw [gibbsMobility_surprisal_commutator K (L i) hK]
  abel

/-- A self-adjoint frame gives an admissible self-adjoint heat tangent.
The generators need not commute with the density or with one another. -/
theorem gibbsOnsager_surprisal_isSelfAdjoint [Nonempty n]
    (K : Mat) (L : ι → Mat) (hK : IsSelfAdjoint K)
    (hL : ∀ i, IsSelfAdjoint (L i)) :
    IsSelfAdjoint (gibbsOnsager K L (surprisal K)) := by
  rw [gibbsOnsager_surprisal_heat K L hK]
  have hrho : IsSelfAdjoint (density K) :=
    (density_strictlyPositive K hK).isSelfAdjoint
  apply IsSelfAdjoint.neg
  apply isSelfAdjoint_sum Finset.univ
  intro i _
  change star (matrixCommutatorCLM (star (L i))
    (matrixCommutatorCLM (L i) (density K))) =
      matrixCommutatorCLM (star (L i))
        (matrixCommutatorCLM (L i) (density K))
  simp only [matrixCommutatorCLM_apply, star_sub, star_mul,
    (hL i).star_eq, hrho.star_eq]
  noncomm_ring

/-- An actual normalized-density curve satisfying this Onsager equation
obeys the finite-generator continuity equation with the constructed flux. -/
theorem density_continuity_of_hasDerivAt
    (K : ℝ → Mat) (L : ι → Mat) (t : ℝ)
    (hR : HasDerivAt (fun s => density (K s))
      (gibbsOnsager (K t) L (surprisal (K t))) t) :
    deriv (fun s => density (K s)) t +
      gibbsDivergence L
        (gibbsCommutatorFlux (K t) L (surprisal (K t))) = 0 := by
  rw [hR.deriv]
  exact gibbsOnsager_add_divergence_flux (K t) L (surprisal (K t))

end InfoGeometry.Thermo.RealMatrixGibbs
