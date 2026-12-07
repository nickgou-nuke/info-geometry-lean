/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import InfoGeometry.Thermo.RealMatrixGibbsSurprisal
import Mathlib.Analysis.Calculus.Deriv.Prod

/-! # The real Gibbs exponential response and its commutator chain rule

The mobility is the normalized, genuinely noncommutative Fréchet derivative
of the matrix exponential. Its trace is expectation. The derivative of the
normalized density is this response applied to the centered exponent tangent,
or equivalently the negative response to the actual surprisal derivative.

The commutator chain rule relates this response to inner matrix derivations:
`M_K [L, log rho_K] = [L, rho_K]`. The exponent and all inserted matrices remain
on the full real matrix algebra. No common eigenbasis is required. This file
does not identify the response with a Wasserstein metric or construct an ODE.
-/

noncomputable section

namespace InfoGeometry.Thermo.RealMatrixGibbs

open MeasureTheory
open InfoGeometry.OperatorAlgebra
open scoped Matrix MatrixOrder Matrix.Norms.L2Operator Interval

variable {n : Type*} [Fintype n] [DecidableEq n]

local notation "Mat" => Matrix n n ℝ

local instance : NormedAlgebra ℚ Mat := NormedAlgebra.restrictScalars ℚ ℝ Mat

/-- Normalized noncommutative exponential response on the full real algebra. -/
def gibbsMobility (K : Mat) : Mat →L[ℝ] Mat :=
  (partition K)⁻¹ • exponentialDerivative (𝕜 := ℝ) K

@[simp] theorem gibbsMobility_apply (K A : Mat) :
    gibbsMobility K A =
      (partition K)⁻¹ • exponentialDerivative (𝕜 := ℝ) K A := rfl

/-- The response is the normalized ordered Duhamel insertion integral. -/
theorem gibbsMobility_apply_integral (K A : Mat) :
    gibbsMobility K A = (partition K)⁻¹ •
      ∫ s in (0 : ℝ)..1,
        NormedSpace.exp ((1 - s) • K) * A * NormedSpace.exp (s • K) := by
  rw [gibbsMobility_apply, exponentialDerivative_apply_eq_duhamelDerivative,
    duhamelDerivative_apply_integral]

/-- Cyclic trace turns the normalized response into Gibbs expectation. -/
theorem trace_gibbsMobility (K A : Mat) :
    Matrix.trace (gibbsMobility K A) = expectation K A := by
  simp only [gibbsMobility_apply, expectation, density, smul_mul_assoc,
    Matrix.trace_smul, trace_exponentialDerivative]

/-- The identity observable is sent to the normalized density. -/
@[simp] theorem gibbsMobility_one (K : Mat) :
    gibbsMobility K (1 : Mat) = density K := by
  change (partition K)⁻¹ • exponentialDerivative (𝕜 := ℝ) K (1 : Mat) =
    (partition K)⁻¹ • NormedSpace.exp K
  rw [exponentialDerivative_apply_of_commute K 1 (Commute.one_left K), mul_one]

/-- The exponential response intertwines generator and density commutators. -/
theorem gibbsMobility_commutator (K A : Mat) :
    gibbsMobility K (K * A - A * K) =
      density K * A - A * density K := by
  simp only [gibbsMobility_apply, exponentialDerivative_apply_commutator,
    density, smul_sub, smul_mul_assoc, mul_smul_comm]

/-- Left inner derivations obey the same normalized chain rule. -/
theorem gibbsMobility_left_commutator (K L : Mat) :
    gibbsMobility K (L * K - K * L) =
      L * density K - density K * L := by
  have hneg : L * K - K * L = -(K * L - L * K) := by abel
  rw [hneg, map_neg, gibbsMobility_commutator]
  abel

/-- The scalar normalizer drops out of the actual CFC logarithm commutator. -/
theorem gibbsMobility_log_density_commutator [Nonempty n]
    (K L : Mat) (hK : IsSelfAdjoint K) :
    gibbsMobility K
        (L * CFC.log (density K) - CFC.log (density K) * L) =
      L * density K - density K * L := by
  rw [log_density K hK]
  have hcentral :
      L * (K - massieu K • (1 : Mat)) -
          (K - massieu K • (1 : Mat)) * L = L * K - K * L := by
    simp only [mul_sub, sub_mul, mul_smul_comm, smul_mul_assoc, mul_one, one_mul]
    abel
  rw [hcentral]
  exact gibbsMobility_left_commutator K L

/-- Surprisal has the opposite sign from the density logarithm. -/
theorem gibbsMobility_surprisal_commutator [Nonempty n]
    (K L : Mat) (hK : IsSelfAdjoint K) :
    gibbsMobility K (L * surprisal K - surprisal K * L) =
      density K * L - L * density K := by
  have hneg : L * surprisal K - surprisal K * L =
      -(L * CFC.log (density K) - CFC.log (density K) * L) := by
    simp only [surprisal, mul_neg, neg_mul]
    abel
  rw [hneg, map_neg, gibbsMobility_log_density_commutator K L hK]
  abel

/-- The derivative of the constructed normalized exponential; the inserted
matrix tangent can be noncommuting and need not be self-adjoint. -/
theorem hasDerivAt_density_curve (K : ℝ → Mat) (A : Mat) (t : ℝ)
    (hK : HasDerivAt K A t) (hZ : partition (K t) ≠ 0) :
    HasDerivAt (fun s => density (K s))
      (gibbsMobility (K t) A - expectation (K t) A • density (K t)) t := by
  have hpart : HasDerivAt (fun s => partition (K s))
      (partitionDifferential (K t) A) t :=
    (hasFDerivAt_partition (K t)).comp_hasDerivAt t hK
  have hexp : HasDerivAt (fun s => NormedSpace.exp (K s))
      (exponentialDerivative (𝕜 := ℝ) (K t) A) t :=
    (hasFDerivAt_exp_noncommutative (𝕜 := ℝ) (K t)).comp_hasDerivAt t hK
  have hcoef : -partitionDifferential (K t) A / partition (K t) ^ 2 =
      -(expectation (K t) A * (partition (K t))⁻¹) := by
    rw [expectation_eq_partitionDifferential_div]
    simp only [div_eq_mul_inv, pow_two]
    ring
  apply hasDerivAt_pi.2
  intro i
  apply hasDerivAt_pi.2
  intro j
  have hexpij : HasDerivAt (fun s => NormedSpace.exp (K s) i j)
      (exponentialDerivative (𝕜 := ℝ) (K t) A i j) t :=
    hasDerivAt_pi.mp (hasDerivAt_pi.mp hexp i) j
  have hprod := (hpart.inv hZ).mul hexpij
  rw [hcoef] at hprod
  change HasDerivAt
    (fun s => (partition (K s))⁻¹ * NormedSpace.exp (K s) i j)
    ((partition (K t))⁻¹ * exponentialDerivative (𝕜 := ℝ) (K t) A i j -
      expectation (K t) A * ((partition (K t))⁻¹ * NormedSpace.exp (K t) i j)) t
  apply hprod.congr_deriv
  simp only [Pi.inv_apply]
  ring

/-- Normalization centers the exponent tangent before applying the response. -/
theorem hasDerivAt_density_curve_centered (K : ℝ → Mat) (A : Mat) (t : ℝ)
    (hK : HasDerivAt K A t) (hZ : partition (K t) ≠ 0) :
    HasDerivAt (fun s => density (K s))
      (gibbsMobility (K t) (A - expectation (K t) A • (1 : Mat))) t := by
  simpa only [map_sub, map_smul, gibbsMobility_one] using
    hasDerivAt_density_curve K A t hK hZ

/-- The centered density tangent has exactly zero trace. -/
theorem trace_gibbsMobility_centered (K A : Mat) (hZ : partition K ≠ 0) :
    Matrix.trace (gibbsMobility K (A - expectation K A • (1 : Mat))) = 0 := by
  rw [map_sub, map_smul, gibbsMobility_one, Matrix.trace_sub, Matrix.trace_smul,
    trace_gibbsMobility, trace_density K hZ]
  simp only [smul_eq_mul, mul_one, sub_self]

/-- The density derivative is minus the response to the derivative of the
actual CFC surprisal along a self-adjoint exponent curve. -/
theorem hasDerivAt_density_curve_of_surprisal [Nonempty n]
    (K : ℝ → Mat) (A : Mat) (t : ℝ)
    (hself : ∀ s, IsSelfAdjoint (K s))
    (hK : HasDerivAt K A t) :
    HasDerivAt (fun s => density (K s))
      (-(gibbsMobility (K t) (deriv (fun s => surprisal (K s)) t))) t := by
  rw [(hasDerivAt_surprisal_curve K A t hself hK).deriv,
    map_sub, map_smul, gibbsMobility_one, neg_sub]
  exact hasDerivAt_density_curve K A t hK (partition_pos (K t) (hself t)).ne'

end InfoGeometry.Thermo.RealMatrixGibbs
