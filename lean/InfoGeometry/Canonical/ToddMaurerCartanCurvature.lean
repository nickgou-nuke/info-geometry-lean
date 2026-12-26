/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/

import InfoGeometry.Canonical.ModularExponentialTodd

set_option autoImplicit false
noncomputable section
namespace InfoGeometry.Canonical.ToddMaurerCartanCurvature
open ModularLogarithmicMean ModularExponentialTodd FaithfulModularDrazin
open GradedModularKuboCurvature KleinEquivariantMaurerCartan
open SouriauMaurerCartanQuantization GradedSpectralResolvent KleinPinSpectralEquivariance
open Matrix

section SquareZero
variable {R : Type*} [Ring R] [Algebra ℝ R]

/-- On a square-zero logarithm the exponential is exactly 1+N, with certified
two-sided inverse 1-N. -/
def squareZeroFrame (N : R) (hN : N*N=0) : Rˣ where
  val := 1+N
  inv := 1-N
  val_inv := by rw [add_mul, one_mul, mul_sub, mul_one, hN, sub_zero]; abel
  inv_val := by rw [sub_mul, one_mul, mul_add, mul_one, hN, add_zero]; abel

theorem square_zero_logarithmic_derivative (N : R) (hN : N*N=0)
    (D : R →ₗ[ℝ] R) (hD : Leibniz D) :
    theta D (squareZeroFrame N hN) =
      D N-(1/2:ℝ) • SouriauMaurerCartanQuantization.comm N (D N) := by
  have hh : D N*N+N*D N=0 := by
    rw [← hD, hN, map_zero]
  have hneg : D N*N= -(N*D N) := eq_neg_of_add_eq_zero_left hh
  change (1-N)*D (1+N)=_
  rw [map_add, derivation_one D hD, zero_add, sub_mul, one_mul,
    SouriauMaurerCartanQuantization.comm, hneg, sub_neg_eq_add,
    ← two_smul ℝ (N*D N), smul_smul]
  norm_num

end SquareZero

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The left logarithmic derivative kernel of exp at a diagonal Hamiltonian. -/
def leftExpResponse (h : ι → ℝ) (X : Matrix ι ι ℝ) : Matrix ι ι ℝ :=
  Matrix.of fun i j => exprel (h j-h i)*X i j

def inverseLeftExpResponse (h : ι → ℝ) (X : Matrix ι ι ℝ) : Matrix ι ι ℝ :=
  Matrix.of fun i j => toddKernel (h i-h j)*X i j

theorem left_response_integral (h : ι → ℝ) (X : Matrix ι ι ℝ) (i j : ι) :
    leftExpResponse h X i j =
      ∫ t : ℝ in (0:ℝ)..1,
        (diagonal (fun i => Real.exp (-t*h i))*X*
          diagonal (fun j => Real.exp (t*h j))) i j := by
  simp only [leftExpResponse, Matrix.of_apply, Matrix.diagonal_mul, Matrix.mul_diagonal]
  rw [exprel_integral, ← intervalIntegral.integral_mul_const]
  apply intervalIntegral.integral_congr
  intro t _
  change Real.exp (t*(h j-h i))*X i j = Real.exp (-t*h i)*X i j*Real.exp (t*h j)
  rw [show t*(h j-h i) = -t*h i+t*h j by ring, Real.exp_add]
  ring

theorem todd_inverts_left_response (h : ι → ℝ) (X : Matrix ι ι ℝ) :
    inverseLeftExpResponse h (leftExpResponse h X) = X ∧
      leftExpResponse h (inverseLeftExpResponse h X) = X := by
  have hh (i j : ι) : toddKernel (h i-h j) = (exprel (h j-h i))⁻¹ := by
    unfold toddKernel bernoulliKernel
    rw [neg_sub]
  constructor <;> ext i j <;> simp [inverseLeftExpResponse,leftExpResponse,hh,← mul_assoc,
    (exprel_pos (h j-h i)).ne']

/-- Actual scalar-entry differential of an exponential diagonal frame on a
commuting ray. The integral above treats arbitrary off-diagonal directions. -/
theorem diagonal_exp_ray_derivative (h a : ι → ℝ) (t : ℝ) (i : ι) :
    HasDerivAt (fun s : ℝ => Real.exp (h i+s*a i))
      (Real.exp (h i+t*a i)*a i) t := by
  convert (((hasDerivAt_id t).mul_const (a i)).const_add (h i)).exp using 1
  <;> simp [id]

/-- Integrated Lie response carries the zero-gap sector without loss. -/
theorem left_response_zero_gap (h : ι → ℝ) (X : Matrix ι ι ℝ) (i j : ι)
    (hij : h i=h j) : leftExpResponse h X i j = X i j := by
  simp [leftExpResponse,hij]

theorem todd_curvature_difference (g : ι → ℝ) (P A B : Matrix ι ι ℝ) :
    weightedCurvature (spectralTodd g) P A B -
      weightedCurvature (spectralBernoulli g) P A B =
      weightedCurvature (diagonal g) P A B := by
  unfold weightedCurvature
  rw [← Matrix.sub_mul, spectral_todd_sub_bernoulli]

theorem todd_curvature_covariant (U : (Matrix ι ι ℝ)ˣ) (g : ι → ℝ)
    (P A B : Matrix ι ι ℝ) :
    weightedCurvature (transport U (spectralTodd g)) (transport U P) (transport U A) (transport U B) -
      weightedCurvature (transport U (spectralBernoulli g)) (transport U P) (transport U A) (transport U B) =
      transport U (weightedCurvature (diagonal g) P A B) := by
  rw [weighted_curvature_transport, weighted_curvature_transport, ← transport_sub,
    todd_curvature_difference]

theorem todd_zero_curvature_response (p : ι → ℝ)
    (A B : Matrix (Mode ι) (Mode ι) ℝ) :
    weightedCurvature (spectralTodd (gap p)) (zeroProjector p) A B =
      compressedCurvature (zeroProjector p) A B := by
  have hP : zeroProjector p * zeroProjector p = zeroProjector p := by
    rw [← generator_radical]
    exact (generatorDrazin p).radical_idempotent
  have h := compressed_left_support (zeroProjector p) A B hP
  unfold weightedCurvature
  calc
    _ = spectralTodd (gap p) * (zeroProjector p * compressedCurvature (zeroProjector p) A B) := by rw [h]
    _ = _ := by rw [← mul_assoc, todd_radical_identity, h]

variable {κ : Type*} [Fintype κ] [DecidableEq κ]

theorem graded_todd_curvature_difference (g : ι → ℝ) (g' : κ → ℝ)
    (P A B : Matrix ι ι ℝ) (Q C D : Matrix κ κ ℝ) :
    supertrace (weightedCurvature (spectralTodd g) P A B)
        (weightedCurvature (spectralTodd g') Q C D) -
      supertrace (weightedCurvature (spectralBernoulli g) P A B)
        (weightedCurvature (spectralBernoulli g') Q C D) =
      supertrace (weightedCurvature (diagonal g) P A B)
        (weightedCurvature (diagonal g') Q C D) := by
  rw [← todd_curvature_difference g, ← todd_curvature_difference g']
  unfold supertrace
  rw [Matrix.trace_sub, Matrix.trace_sub]
  abel

end InfoGeometry.Canonical.ToddMaurerCartanCurvature
