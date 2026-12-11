/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import InfoGeometry.Thermo.RealMatrixGibbsMobility

/-! # Positivity of the real Gibbs exponential mobility

The mobility is the
normalized, actual noncommutative exponential differential on the full real
matrix algebra. Its Hilbert--Schmidt pairing is symmetric and nonnegative.
The proof factors the ordered Duhamel integrand as a matrix square; it does
not choose a common eigenbasis or require the inserted matrix to commute
with the exponent. These are Onsager mobility properties, not a construction
of a Wasserstein distance or of an optimal transport minimizer.
-/

noncomputable section

namespace InfoGeometry.Thermo.RealMatrixGibbs

open MeasureTheory
open InfoGeometry.OperatorAlgebra
open scoped Matrix MatrixOrder Matrix.Norms.L2Operator Interval

variable {n : Type*} [Fintype n] [DecidableEq n]

local notation "Mat" => Matrix n n ℝ

local instance : NormedAlgebra ℚ Mat := NormedAlgebra.restrictScalars ℚ ℝ Mat

/-- The Duhamel integral read through the real Hilbert--Schmidt pairing. -/
theorem trace_star_gibbsMobility_eq_integral (K A B : Mat) :
    Matrix.trace (star A * gibbsMobility K B) =
      (partition K)⁻¹ * ∫ s in (0 : ℝ)..1,
        Matrix.trace (star A *
          (NormedSpace.exp ((1 - s) • K) * B * NormedSpace.exp (s • K))) := by
  rw [gibbsMobility_apply, Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul,
    exponentialDerivative_apply_eq_duhamelDerivative, duhamelDerivative_apply_integral]
  let ell : Mat →L[ℝ] ℝ :=
    traceCLM.comp (ContinuousLinearMap.mul ℝ Mat (star A))
  have hi : IntervalIntegrable
      (fun s : ℝ => NormedSpace.exp ((1 - s) • K) * B * NormedSpace.exp (s • K))
      volume 0 1 := by
    apply Continuous.intervalIntegrable
    fun_prop
  change (partition K)⁻¹ * ell (∫ s in (0 : ℝ)..1,
      NormedSpace.exp ((1 - s) • K) * B * NormedSpace.exp (s • K)) =
    (partition K)⁻¹ * ∫ s in (0 : ℝ)..1,
      ell (NormedSpace.exp ((1 - s) • K) * B * NormedSpace.exp (s • K))
  rw [← ContinuousLinearMap.intervalIntegral_comp_comm ell hi]

/-- Every real ordered Duhamel self-pairing is a trace of a square. -/
theorem trace_star_duhamelIntegrand_nonneg
    (K A : Mat) (hK : IsSelfAdjoint K) (s : ℝ) :
    0 ≤ Matrix.trace (star A *
      (NormedSpace.exp ((1 - s) • K) * A * NormedSpace.exp (s • K))) := by
  let U := NormedSpace.exp (((1 - s) / 2) • K)
  let V := NormedSpace.exp ((s / 2) • K)
  have hUstar : star U = U := by
    dsimp [U]
    rw [NormedSpace.star_exp, star_smul, hK.star_eq, star_trivial]
  have hVstar : star V = V := by
    dsimp [V]
    rw [NormedSpace.star_exp, star_smul, hK.star_eq, star_trivial]
  have hU2 : U * U = NormedSpace.exp ((1 - s) • K) := by
    dsimp [U]
    rw [← NormedSpace.exp_add_of_commute (Commute.refl _), ← add_smul]
    congr 2
    ring
  have hV2 : V * V = NormedSpace.exp (s • K) := by
    dsimp [V]
    rw [← NormedSpace.exp_add_of_commute (Commute.refl _), ← add_smul]
    congr 2
    ring
  have hfactor :
      Matrix.trace (star A *
        (NormedSpace.exp ((1 - s) • K) * A * NormedSpace.exp (s • K))) =
      Matrix.trace (star (U * A * V) * (U * A * V)) := by
    calc
      _ = Matrix.trace ((star A * U * U * A * V) * V) := by
        rw [← hU2, ← hV2]
        congr 1
        noncomm_ring
      _ = Matrix.trace (V * (star A * U * U * A * V)) :=
        Matrix.trace_mul_comm _ _
      _ = _ := by
        simp only [star_mul, hUstar, hVstar]
        congr 1
        noncomm_ring
  rw [hfactor]
  exact (Matrix.posSemidef_conjTranspose_mul_self (U * A * V)).trace_nonneg

/-- Nonnegative exponential mobility on arbitrary real matrix insertions. -/
theorem trace_star_gibbsMobility_nonneg [Nonempty n]
    (K A : Mat) (hK : IsSelfAdjoint K) :
    0 ≤ Matrix.trace (star A * gibbsMobility K A) := by
  rw [trace_star_gibbsMobility_eq_integral]
  apply mul_nonneg (inv_nonneg.mpr (partition_pos K hK).le)
  exact intervalIntegral.integral_nonneg_of_forall (by norm_num)
    (trace_star_duhamelIntegrand_nonneg K A hK)

/-- The real Hilbert--Schmidt pairing of the ordered integrand is symmetric. -/
theorem trace_star_duhamelIntegrand_symm
    (K A B : Mat) (hK : IsSelfAdjoint K) (s : ℝ) :
    Matrix.trace (star A *
      (NormedSpace.exp ((1 - s) • K) * B * NormedSpace.exp (s • K))) =
    Matrix.trace (star B *
      (NormedSpace.exp ((1 - s) • K) * A * NormedSpace.exp (s • K))) := by
  let U := NormedSpace.exp ((1 - s) • K)
  let V := NormedSpace.exp (s • K)
  have hUstar : star U = U := by
    dsimp [U]
    rw [NormedSpace.star_exp, star_smul, hK.star_eq, star_trivial]
  have hVstar : star V = V := by
    dsimp [V]
    rw [NormedSpace.star_exp, star_smul, hK.star_eq, star_trivial]
  have htrace (X : Mat) : Matrix.trace (star X) = Matrix.trace X := by
    calc
      Matrix.trace (star X) = Matrix.trace X.conjTranspose :=
        congrArg Matrix.trace (Matrix.star_eq_conjTranspose X)
      _ = star (Matrix.trace X) := Matrix.trace_conjTranspose X
      _ = Matrix.trace X := star_trivial (Matrix.trace X)
  change Matrix.trace (star A * (U * B * V)) =
    Matrix.trace (star B * (U * A * V))
  calc
    _ = Matrix.trace (star (star A * (U * B * V))) := (htrace _).symm
    _ = Matrix.trace (V * (star B * U * A)) := by
      simp only [star_mul, star_star, hUstar, hVstar]
      congr 1
      noncomm_ring
    _ = Matrix.trace ((star B * U * A) * V) := Matrix.trace_mul_comm _ _
    _ = _ := by congr 1; noncomm_ring

/-- The actual normalized exponential differential is symmetric as a real
Hilbert--Schmidt mobility. No symmetry condition is imposed on `A` or `B`. -/
theorem trace_star_gibbsMobility_symm
    (K A B : Mat) (hK : IsSelfAdjoint K) :
    Matrix.trace (star A * gibbsMobility K B) =
      Matrix.trace (star B * gibbsMobility K A) := by
  rw [trace_star_gibbsMobility_eq_integral, trace_star_gibbsMobility_eq_integral]
  congr 1
  apply intervalIntegral.integral_congr
  intro s _
  exact trace_star_duhamelIntegrand_symm K A B hK s

end InfoGeometry.Thermo.RealMatrixGibbs
