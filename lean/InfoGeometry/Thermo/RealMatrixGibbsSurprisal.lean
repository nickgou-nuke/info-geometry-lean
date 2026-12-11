/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import InfoGeometry.Thermo.RealMatrixGibbs
import Mathlib.Analysis.Calculus.Deriv.Prod

/-! # The real Gibbs surprisal differential

The operator surprisal is the actual CFC logarithm of the normalized matrix
exponential. Along a self-adjoint exponent curve, its derivative is the negative
of the centered exponent variation. The Gibbs expectation of this derivative
vanishes by trace normalization.

All matrices remain on the full real matrix carrier. The exponent and its
variation need not commute. Self-adjointness restricts the curve to the domain
where the existing `log_density` theorem identifies the CFC logarithm; no
ambient derivative at non-self-adjoint perturbations is asserted.
-/

noncomputable section

namespace InfoGeometry.Thermo.RealMatrixGibbs

open scoped Matrix MatrixOrder Matrix.Norms.L2Operator

variable {n : Type*} [Fintype n] [DecidableEq n]

local notation "Mat" => Matrix n n ℝ

/-- Operator surprisal of the normalized Gibbs exponential. -/
def surprisal (K : Mat) : Mat := -CFC.log (density K)

/-- The native operator logarithm separates into the scalar Massieu part and
the original, possibly noncommuting matrix exponent. -/
theorem surprisal_eq_massieu_smul_one_sub [Nonempty n]
    (K : Mat) (hK : IsSelfAdjoint K) :
    surprisal K = massieu K • (1 : Mat) - K := by
  rw [surprisal, log_density K hK]
  abel

/-- The existing CFC entropy is the Gibbs expectation of this surprisal. -/
theorem entropy_eq_expectation_surprisal (K : Mat) :
    entropy K = expectation K (surprisal K) := by
  simp only [entropy, expectation, surprisal, mul_neg, Matrix.trace_neg]

/-- Differentiating the actual logarithm along a self-adjoint exponent curve
gives its centered matrix variation, with the surprisal sign convention. -/
theorem hasDerivAt_surprisal_curve [Nonempty n]
    (K : ℝ → Mat) (A : Mat) (t : ℝ)
    (hself : ∀ s, IsSelfAdjoint (K s))
    (hK : HasDerivAt K A t) :
    HasDerivAt (fun s => surprisal (K s))
      (expectation (K t) A • (1 : Mat) - A) t := by
  have hψ := hasDerivAt_massieu_curve K A t hK
    (partition_pos (K t) (hself t)).ne'
  have heq : (fun s => surprisal (K s)) =
      fun s => massieu (K s) • (1 : Mat) - K s := by
    funext s
    exact surprisal_eq_massieu_smul_one_sub (K s) (hself s)
  rw [heq]
  exact (hψ.smul_const (1 : Mat)).sub hK

/-- Centering has zero Gibbs expectation whenever the partition is nonzero. -/
theorem expectation_surprisal_direction_eq_zero
    (K A : Mat) (hZ : partition K ≠ 0) :
    expectation K (expectation K A • (1 : Mat) - A) = 0 := by
  change Matrix.trace
    (density K * (expectation K A • (1 : Mat) - A)) = 0
  rw [mul_sub, Matrix.mul_smul, mul_one, Matrix.trace_sub,
    Matrix.trace_smul, trace_density K hZ]
  simp only [smul_eq_mul, mul_one, expectation, sub_self]

/-- The derivative of the actual surprisal has zero expectation in the
instantaneous Gibbs state. -/
theorem expectation_deriv_surprisal_curve_eq_zero [Nonempty n]
    (K : ℝ → Mat) (A : Mat) (t : ℝ)
    (hself : ∀ s, IsSelfAdjoint (K s))
    (hK : HasDerivAt K A t) :
    expectation (K t) (deriv (fun s => surprisal (K s)) t) = 0 := by
  rw [(hasDerivAt_surprisal_curve K A t hself hK).deriv]
  exact expectation_surprisal_direction_eq_zero (K t) A
    (partition_pos (K t) (hself t)).ne'

/-- Every self-adjoint matrix direction gives a self-adjoint affine curve;
no commutation between the base exponent and the direction is required. -/
theorem hasDerivAt_surprisal_affine [Nonempty n]
    (K A : Mat) (hK : IsSelfAdjoint K) (hA : IsSelfAdjoint A) (t : ℝ) :
    HasDerivAt (fun s => surprisal (K + s • A))
      (expectation (K + t • A) A • (1 : Mat) - A) t := by
  apply hasDerivAt_surprisal_curve (fun s => K + s • A) A t
  · intro s
    exact hK.add ((IsSelfAdjoint.all s).smul hA)
  · apply hasDerivAt_pi.2
    intro i
    apply hasDerivAt_pi.2
    intro j
    change HasDerivAt (fun s : ℝ => K i j + s * A i j) (A i j) t
    simpa only [id_eq, one_mul] using
      ((hasDerivAt_id t).mul_const (A i j)).const_add (K i j)

end InfoGeometry.Thermo.RealMatrixGibbs
