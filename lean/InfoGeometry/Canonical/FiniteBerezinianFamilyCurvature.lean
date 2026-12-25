/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import InfoGeometry.Canonical.ArithmeticModularFredholmFamily
import InfoGeometry.Canonical.KleinCircleConnectionIndex
import Mathlib.LinearAlgebra.Matrix.Trace

noncomputable section
namespace InfoGeometry.Canonical.FiniteBerezinianFamilyCurvature

open InfoGeometry.Canonical.KleinCircleConnectionIndex
open InfoGeometry.Canonical.KleinIntegralLatticeQuantization
open InfoGeometry.Canonical.KleinNativeTwistedIntegralCohomology
open InfoGeometry.Canonical.KleinBerezinianCocycle
open InfoGeometry.Canonical.KleinPresentedGroup
open InfoGeometry.Canonical.KleinPinMultiplierComparison
open InfoGeometry.Canonical.KleinGlobalBerezinianDescent
open InfoGeometry.Canonical.PrimeChernWeilBerezinianIndex
open InfoGeometry.Canonical.PrimeExponentialHessian
open InfoGeometry.Canonical.ArithmeticModularFredholmFamily
open InfoGeometry.Canonical.PrimeKleinCurvatureForms
open CategoryTheory groupCohomology
open scoped BigOperators Interval
open StrictFactor

/-- Two directional coefficients and their differentiated terms.
The degree-two trace comparison is independent of commutators. -/
def matrixCurvature {ι : Type*} [Fintype ι]
    (Ax Ay dxAy dyAx : Matrix ι ι ℝ) : Matrix ι ι ℝ :=
  dxAy - dyAx + (Ax * Ay - Ay * Ax)

theorem determinant_trace_curvature {ι : Type*} [Fintype ι]
    (Ax Ay dxAy dyAx : Matrix ι ι ℝ) :
    Matrix.trace (matrixCurvature Ax Ay dxAy dyAx) =
      Matrix.trace dxAy - Matrix.trace dyAx := by
  simp [matrixCurvature, Matrix.trace_add, Matrix.trace_sub, Matrix.trace_mul_comm Ax Ay]

theorem berezinian_supertrace_curvature {ι κ : Type*} [Fintype ι] [Fintype κ]
    (Ax Ay dA eA : Matrix ι ι ℝ) (Bx By dB eB : Matrix κ κ ℝ) :
    Matrix.trace (matrixCurvature Ax Ay dA eA) -
      Matrix.trace (matrixCurvature Bx By dB eB) =
      (Matrix.trace dA - Matrix.trace eA) - (Matrix.trace dB - Matrix.trace eB) := by
  rw [determinant_trace_curvature, determinant_trace_curvature]

/-- Sum of actual normalized circle connection profiles. The integer gauge
label is the determinant character (sum of phase weights). -/
def sumProfile {ι : Type*} [Fintype ι] (k : ι → ℤ) (S : ∀ i, SeamProfile (k i)) :
    SeamProfile (∑ i, k i) where
  coeff := fun x => ∑ i, (S i).coeff x
  slope := fun x => ∑ i, (S i).slope x
  deriv x := HasDerivAt.fun_sum (fun i _ => (S i).deriv x)
  continuousSlope := continuous_finsetSum _ (fun i _ => (S i).continuousSlope)
  affine g x := by
    simp only [SeamProfile.affine, Finset.sum_sub_distrib, ← Finset.mul_sum,
      Int.cast_sum, Finset.sum_mul]

def indexProfile {ι κ : Type*} [Fintype ι] [Fintype κ]
    (k : ι → ℤ) (l : κ → ℤ) (S : ∀ i, SeamProfile (k i)) (T : ∀ j, SeamProfile (l j)) :
    SeamProfile ((∑ i, k i)-(∑ j, l j)) :=
  relativeProfile (sumProfile k S) (sumProfile l T)

/-- The determinant phase is the sum of the kernel phases minus the
sum of the cokernel phases, at the level of real transition lifts. -/
theorem determinant_phase_character {ι κ : Type*} [Fintype ι] [Fintype κ]
    (k : ι → ℤ) (l : κ → ℤ) (g : KleinGroup) (x : Plane) :
    phaseLift ((∑ i, k i)-(∑ j, l j)) g x =
      (∑ i, phaseLift (k i) g x)-(∑ j, phaseLift (l j) g x) := by
  unfold phaseLift
  push_cast
  simp only [← Finset.sum_mul, Finset.sum_neg_distrib]
  ring

def phaseMatrix {ι : Type*} [Fintype ι] [DecidableEq ι]
    {k : ι → ℤ} (S : ∀ i, SeamProfile (k i)) (x : ℝ) : Matrix ι ι ℝ :=
  Matrix.diagonal (fun i => (S i).coeff x)

def phaseCurvatureMatrix {ι : Type*} [Fintype ι] [DecidableEq ι]
    {k : ι → ℤ} (S : ∀ i, SeamProfile (k i)) (x : ℝ) : Matrix ι ι ℝ :=
  Matrix.diagonal (fun i => (S i).slope x)

theorem phase_matrix_entry_derivative {ι : Type*} [Fintype ι] [DecidableEq ι]
    {k : ι → ℤ} (S : ∀ i, SeamProfile (k i)) (x : ℝ) (i j : ι) :
    HasDerivAt (fun t => phaseMatrix S t i j) (phaseCurvatureMatrix S x i j) x := by
  by_cases h : i = j
  · subst j
    simpa [phaseMatrix, phaseCurvatureMatrix] using (S i).deriv x
  · simpa [phaseMatrix, phaseCurvatureMatrix, Matrix.diagonal_apply_ne _ h] using
      (hasDerivAt_const x (0:ℝ))

theorem diagonal_matrix_curvature {ι : Type*} [Fintype ι] [DecidableEq ι]
    {k : ι → ℤ} (S : ∀ i, SeamProfile (k i)) (x : ℝ) :
    matrixCurvature 0 (phaseMatrix S x) (phaseCurvatureMatrix S x) 0 =
      phaseCurvatureMatrix S x := by
  simp [matrixCurvature]

theorem determinant_connection_trace {ι : Type*} [Fintype ι] [DecidableEq ι]
    (k : ι → ℤ) (S : ∀ i, SeamProfile (k i)) (x : ℝ) :
    Matrix.trace (phaseMatrix S x) = (sumProfile k S).coeff x := by
  simp [phaseMatrix, sumProfile]

theorem determinant_curvature_trace {ι : Type*} [Fintype ι] [DecidableEq ι]
    (k : ι → ℤ) (S : ∀ i, SeamProfile (k i)) (x : ℝ) :
    Matrix.trace (phaseCurvatureMatrix S x) = (sumProfile k S).slope x := by
  simp [phaseCurvatureMatrix, sumProfile]

theorem index_supertrace_curvature {ι κ : Type*} [Fintype ι] [Fintype κ]
    [DecidableEq ι] [DecidableEq κ] (k : ι → ℤ) (l : κ → ℤ)
    (S : ∀ i, SeamProfile (k i)) (T : ∀ j, SeamProfile (l j)) (x : ℝ) :
    (indexProfile k l S T).slope x =
      Matrix.trace (phaseCurvatureMatrix S x) -
        Matrix.trace (phaseCurvatureMatrix T x) := by
  rw [determinant_curvature_trace k S, determinant_curvature_trace l T]
  rfl

theorem finite_family_index_period {ι κ : Type*} [Fintype ι] [Fintype κ]
    (k : ι → ℤ) (l : κ → ℤ) (S : ∀ i, SeamProfile (k i)) (T : ∀ j, SeamProfile (l j)) :
    coverIntegral (indexProfile k l S T) =
      (2*((∑ i, k i)-(∑ j, l j)) : ℤ) := by
  rw [cover_integral_eq, torusPeriod_eq]

/-- Actual integrated supertrace, not a symbol standing for the integral. -/
theorem integrated_index_supertrace {ι κ : Type*} [Fintype ι] [Fintype κ]
    [DecidableEq ι] [DecidableEq κ] (k : ι → ℤ) (l : κ → ℤ)
    (S : ∀ i, SeamProfile (k i)) (T : ∀ j, SeamProfile (l j)) :
    -2*(∫ x in (0:ℝ)..1, Matrix.trace (phaseCurvatureMatrix S x) -
        Matrix.trace (phaseCurvatureMatrix T x)) =
      (2*((∑ i, k i)-(∑ j, l j)) : ℤ) := by
  simp_rw [← index_supertrace_curvature k l S T]
  exact finite_family_index_period k l S T

/-- Native H² for the determinant phase, and its actual binary reduction. -/
theorem finite_family_pin_class {ι κ : Type*} [Fintype ι] [Fintype κ]
    (k : ι → ℤ) (l : κ → ℤ) :
    H2π Coeff (nativePinSeam ((∑ i, k i)-(∑ j, l j))) =
      kleinClass (((∑ i, k i)-(∑ j, l j) : ℤ) : F₂) :=
  pin_seam_class _

theorem finite_family_pin_period {ι κ : Type*} [Fintype ι] [Fintype κ]
    (k : ι → ℤ) (l : κ → ℤ) (S : ∀ i, SeamProfile (k i)) (T : ∀ j, SeamProfile (l j)) :
    H2π Coeff (nativePinSeam ((∑ i, k i)-(∑ j, l j))) = 0 ↔
      ∃ z : ℤ, coverIntegral (indexProfile k l S T) = 4*(z:ℝ) := by
  rw [seam_pin_zero_iff, finite_family_index_period]
  constructor
  · intro h
    obtain ⟨z,hz⟩ := Int.dvd_of_emod_eq_zero h
    refine ⟨z, ?_⟩
    rw [hz]
    push_cast
    ring
  · rintro ⟨z,hz⟩
    have hh : 2*((∑ i, k i)-(∑ j, l j)) = 4*z := by exact_mod_cast hz
    omega

/-- Arithmetic realization of each determinant-sector phase. Finite
Fredholm rank and degree-two index are distinct and independently checked. -/
theorem arithmetic_rank_degree {m n : ℕ} (P Q R : PrimeFamily)
    (k : Fin m → ℤ) (l : Fin n → ℤ) (x : ℝ) :
    (primeFredholm R m n x).index = (m : ℤ)-n ∧
    normalizedIndex (indexProfile k l
      (fun i => primeProfile P R (k i)) (fun j => primeProfile Q R (l j))) =
      ((∑ i, k i)-(∑ j, l j) : ℤ) := by
  exact ⟨prime_fredholm_index _ _ _ _, normalized_index_eq _⟩

/-- Rank zero does not force the independently decorated phase degree
to vanish. This is not a claim about the intrinsic line of a trivial
operator family. -/
theorem rank_zero_degree_one (P Q R : PrimeFamily) (x : ℝ) :
    (primeFredholm R 1 1 x).index = 0 ∧
    normalizedIndex (indexProfile (fun _ : Fin 1 => (1:ℤ)) (fun _ : Fin 1 => (0:ℤ))
      (fun _ => primeProfile P R 1) (fun _ => primeProfile Q R 0)) = 1 := by
  constructor
  · rw [prime_fredholm_index]
    norm_num
  · rw [normalized_index_eq]
    norm_num

end InfoGeometry.Canonical.FiniteBerezinianFamilyCurvature
