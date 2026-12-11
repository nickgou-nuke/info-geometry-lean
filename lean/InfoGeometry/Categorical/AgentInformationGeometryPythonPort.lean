/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import Mathlib

set_option autoImplicit false

/-!
# Exact audit of the pinned agent-information-geometry metric claim

BUCKET 1: the equal-unit-variance Gaussian divergence specializes to an exact
rational quadratic, and a concrete triple disproves its triangle inequality.
BUCKET 2: the covariance-weighted mean update has an explicit finite matrix
contraction and an exact fixed-gradient composition law.
BUCKET 3: measure-theoretic Gaussian evaluation and runtime refinement remain
owned by their analytic and execution modules.
-/

namespace InfoGeometry.Categorical.AgentInformationGeometry.PythonPort

/-- Equal-unit-variance one-dimensional Gaussian KL in mean parameters. -/
def unitVarianceGaussianKL (mean₁ mean₂ : ℚ) : ℚ :=
  (mean₁ - mean₂) ^ 2 / 2

/-- Symmetric KL on the equal-unit-variance one-dimensional subfamily. The two
directed values coincide on this subfamily. -/
def unitVarianceSymmetricKL (mean₁ mean₂ : ℚ) : ℚ :=
  (unitVarianceGaussianKL mean₁ mean₂ +
    unitVarianceGaussianKL mean₂ mean₁) / 2

/-- The symmetric divergence equals the one-sided quadratic on equal variances.
-/
theorem unitVarianceSymmetricKL_eq (mean₁ mean₂ : ℚ) :
    unitVarianceSymmetricKL mean₁ mean₂ = (mean₁ - mean₂) ^ 2 / 2 := by
  unfold unitVarianceSymmetricKL unitVarianceGaussianKL
  have hsq : (mean₂ - mean₁) ^ 2 = (mean₁ - mean₂) ^ 2 := by ring
  rw [hsq]
  ring

/-- The equal-variance symmetric divergence is nonnegative. -/
theorem unitVarianceSymmetricKL_nonneg (mean₁ mean₂ : ℚ) :
    0 ≤ unitVarianceSymmetricKL mean₁ mean₂ := by
  rw [unitVarianceSymmetricKL_eq]
  positivity

/-- Exact values of the symmetric divergence on three equally spaced means. -/
theorem unitVarianceSymmetricKL_three_point_values :
    unitVarianceSymmetricKL 0 1 = 1 / 2 ∧
    unitVarianceSymmetricKL 1 2 = 1 / 2 ∧
    unitVarianceSymmetricKL 0 2 = 2 := by
  norm_num [unitVarianceSymmetricKL_eq]

/-- The pinned script's equal-variance symmetric KL is not a metric: this
concrete triple violates the triangle inequality. -/
theorem unitVarianceSymmetricKL_not_metric :
    ¬ ∀ x y z : ℚ,
      unitVarianceSymmetricKL x z ≤
        unitVarianceSymmetricKL x y + unitVarianceSymmetricKL y z := by
  intro h
  have h012 := h 0 1 2
  rw [unitVarianceSymmetricKL_three_point_values.2.2,
    unitVarianceSymmetricKL_three_point_values.1,
    unitVarianceSymmetricKL_three_point_values.2.1] at h012
  norm_num at h012

/-! ### Exact algebraic core of the source's mean natural-gradient update

The Python method computes `sigma @ gradient`, subtracts the learning-rate
multiple from the mean, and returns `sigma` unchanged. The functions below
formalize those operations over finite rational vectors and matrices. The
linearity theorems use Mathlib's matrix action; they do not bundle conditions
or certificates into a substitute carrier. Inversion/positive-definiteness
conditions for reaching this method from a successful SciPy Fisher calculation
are a separate source boundary.
-/

/-- Mean-direction component of the Gaussian natural gradient in the source:
the covariance matrix acts on the Euclidean mean gradient. -/
def pythonMeanNaturalGradient {d : ℕ} (covariance : Matrix (Fin d) (Fin d) ℚ)
    (gradient : Fin d → ℚ) : Fin d → ℚ :=
  covariance.mulVec gradient

/-- Exact rational result of the source's mean-only natural-gradient step.
The covariance is returned unchanged, as in the Python implementation. -/
def pythonNaturalGradientStep {d : ℕ} (learningRate : ℚ)
    (mean : Fin d → ℚ) (covariance : Matrix (Fin d) (Fin d) ℚ)
    (gradient : Fin d → ℚ) : (Fin d → ℚ) × Matrix (Fin d) (Fin d) ℚ :=
  (mean - learningRate • pythonMeanNaturalGradient covariance gradient, covariance)

/-- Coordinate formula for the source's covariance-weighted mean direction.
Each output coordinate is the finite contraction of one covariance row with
the Euclidean gradient. -/
theorem pythonMeanNaturalGradient_coordinate {d : ℕ}
    (covariance : Matrix (Fin d) (Fin d) ℚ) (gradient : Fin d → ℚ)
    (i : Fin d) :
    pythonMeanNaturalGradient covariance gradient i =
      ∑ j : Fin d, covariance i j * gradient j := by
  simp [pythonMeanNaturalGradient, Matrix.mulVec, dotProduct]

/-- Zero learning rate leaves the mean unchanged and still returns the input
covariance, by direct reduction of the source update. -/
theorem pythonNaturalGradientStep_zeroRate {d : ℕ}
    (mean gradient : Fin d → ℚ) (covariance : Matrix (Fin d) (Fin d) ℚ) :
    pythonNaturalGradientStep 0 mean covariance gradient = (mean, covariance) := by
  simp [pythonNaturalGradientStep]

/-- Two source updates with a fixed gradient compose to the update whose
learning rate is the sum of the two rates. This is the exact discrete flow
law for the linear natural-gradient direction while covariance is held fixed.
-/
theorem pythonNaturalGradientStep_compose {d : ℕ}
    (firstRate secondRate : ℚ) (mean gradient : Fin d → ℚ)
    (covariance : Matrix (Fin d) (Fin d) ℚ) :
    pythonNaturalGradientStep firstRate
        (pythonNaturalGradientStep secondRate mean covariance gradient).1
        covariance gradient =
      pythonNaturalGradientStep (firstRate + secondRate)
        mean covariance gradient := by
  apply Prod.ext
  · funext i
    simp [pythonNaturalGradientStep, Pi.sub_apply, Pi.smul_apply]
    ring
  · rfl

/-- Translating the input mean translates the updated mean by the same vector;
the matrix-action correction is independent of the mean parameter. -/
theorem pythonNaturalGradientStep_translation {d : ℕ} (learningRate : ℚ)
    (mean shift gradient : Fin d → ℚ) (covariance : Matrix (Fin d) (Fin d) ℚ) :
    pythonNaturalGradientStep learningRate (mean + shift) covariance gradient =
      ((pythonNaturalGradientStep learningRate mean covariance gradient).1 + shift,
        covariance) := by
  apply Prod.ext
  · funext i
    simp [pythonNaturalGradientStep, Pi.sub_apply, Pi.add_apply]
    ring
  · rfl

end InfoGeometry.Categorical.AgentInformationGeometry.PythonPort
