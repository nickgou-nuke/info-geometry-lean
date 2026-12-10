/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import InfoGeometry.OperatorAlgebra.KadisonSchwarzAndQuantumCramerRao
import InfoGeometry.Quantum.RealWeakMeasurementCore
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Topology.Algebra.Order.Field
import Mathlib.Tactic

set_option autoImplicit false

/-!
# Real star-algebra binary weak postselection response

This file formulates a finite algebraic instrument in an associative real
star-algebra. It uses the repository's existing positive-star-functional
predicate. The input is not required to be commutative. The observable and
postselection projection are explicit hypotheses, and every branch weight is
defined from its Kraus expression.
-/

noncomputable section

namespace InfoGeometry.Quantum.RealWeakPostselection

open Filter Topology
open InfoGeometry.OperatorAlgebra.KadisonSchwarzAndQuantumCramerRao
open InfoGeometry.Quantum.RealWeakMeasurement

variable {A : Type*} [Ring A] [StarRing A] [Algebra ℝ A] [StarModule ℝ A]

/-- Positive real normalization for the two branch operators. -/
def scale (t : ℝ) : ℝ := 1 / Real.sqrt (2 * (1 + t ^ 2))

/-- The two actual Kraus branch operators for a self-adjoint involution. -/
def branchPlus (D : A) (t : ℝ) : A := scale t • (1 + t • D)

def branchMinus (D : A) (t : ℝ) : A := scale t • (1 - t • D)

/-- On finite real matrices, this branch operator is definitionally the same
as the branch constructed in the finite real matrix core. -/
theorem matrix_branchPlus_eq_core {ι : Type*} [Fintype ι] [DecidableEq ι]
    (D : Matrix ι ι ℝ) (t : ℝ) :
    branchPlus D t = RealWeakMeasurement.krausPlus D t := rfl

theorem matrix_branchMinus_eq_core {ι : Type*} [Fintype ι] [DecidableEq ι]
    (D : Matrix ι ι ℝ) (t : ℝ) :
    branchMinus D t = RealWeakMeasurement.krausMinus D t := rfl

/-- The actual postselected branch weight `ω(K* P K)`. -/
def branchWeight (ω : A →ₗ[ℝ] ℝ) (P K : A) : ℝ := ω (star K * P * K)

/-- The overlap, weak numerator, and second-order postselection coefficient. -/
def overlap (ω : A →ₗ[ℝ] ℝ) (P : A) : ℝ := ω P

def weakNumerator (ω : A →ₗ[ℝ] ℝ) (P D : A) : ℝ := ω (D * P)

def disturbanceWeight (ω : A →ₗ[ℝ] ℝ) (P D : A) : ℝ := ω (D * P * D)

/-- Conditional plus-outcome weight, normalized by the actual success weight. -/
def conditionalPlus (ω : A →ₗ[ℝ] ℝ) (P D : A) (t : ℝ) : ℝ :=
  branchWeight ω P (branchPlus D t) /
    (branchWeight ω P (branchPlus D t) + branchWeight ω P (branchMinus D t))

/-- Conditional minus-outcome weight, normalized by the actual success weight. -/
def conditionalMinus (ω : A →ₗ[ℝ] ℝ) (P D : A) (t : ℝ) : ℝ :=
  branchWeight ω P (branchMinus D t) /
    (branchWeight ω P (branchPlus D t) + branchWeight ω P (branchMinus D t))

/-- The normalized conditional signed mean of the two outcomes. -/
def conditionalMean (ω : A →ₗ[ℝ] ℝ) (P D : A) (t : ℝ) : ℝ :=
  (branchWeight ω P (branchPlus D t) - branchWeight ω P (branchMinus D t)) /
    (branchWeight ω P (branchPlus D t) + branchWeight ω P (branchMinus D t))

/-- Calibration by the first-order detector gain `2t`. -/
def calibratedMean (ω : A →ₗ[ℝ] ℝ) (P D : A) (t : ℝ) : ℝ :=
  conditionalMean ω P D t / (2 * t)

/-- The exact gain of the binary instrument before taking the weak limit. -/
def detectorGain (t : ℝ) : ℝ := 2 * t / (1 + t ^ 2)

/-- Alternative finite-strength calibration by the detector's exact gain. -/
def exactGainCalibratedMean (ω : A →ₗ[ℝ] ℝ) (P D : A) (t : ℝ) : ℝ :=
  conditionalMean ω P D t / detectorGain t

theorem scale_sq_normalized (t : ℝ) :
    (scale t) ^ 2 * (2 * (1 + t ^ 2)) = 1 := by
  have hd : 0 < 2 * (1 + t ^ 2) := by positivity
  have hs : (Real.sqrt (2 * (1 + t ^ 2))) ^ 2 = 2 * (1 + t ^ 2) :=
    Real.sq_sqrt (le_of_lt hd)
  have hn : Real.sqrt (2 * (1 + t ^ 2)) ≠ 0 := (Real.sqrt_pos.2 hd).ne'
  simp only [scale]
  field_simp
  nlinarith [hs]

theorem scale_pos (t : ℝ) : 0 < scale t := by
  apply div_pos (by norm_num)
  exact Real.sqrt_pos.2 (by positivity)

/-- The explicitly constructed two branches form a complete Kraus pair for a
self-adjoint involution. -/
theorem kraus_complete (D : A) (hDstar : star D = D)
    (hDsquared : D * D = 1) (t : ℝ) :
    star (branchPlus D t) * branchPlus D t +
      star (branchMinus D t) * branchMinus D t = 1 := by
  have hraw :
      (1 + t • D) * (1 + t • D) +
        (1 - t • D) * (1 - t • D) =
          (2 * (1 + t ^ 2)) • (1 : A) := by
    simp only [add_mul, sub_mul, mul_add, mul_sub, one_mul, mul_one,
      smul_mul_assoc, mul_smul_comm]
    rw [hDsquared]
    module
  simp only [branchPlus, branchMinus, star_smul, star_trivial,
    star_add, star_sub, star_one, hDstar, smul_mul_assoc,
    mul_smul_comm, smul_smul]
  rw [← smul_add, hraw, smul_smul, pow_two]
  have hn := scale_sq_normalized t
  have hreal : scale t * scale t * (2 * (1 + t * t)) = 1 := by
    nlinarith [hn]
  rw [hreal, one_smul]

/-- Before applying the state functional, the difference of the two measured
branches is exactly the detector gain times the Jordan product. This identity
retains the operator order and uses no commutation hypothesis on `X` and `D`. -/
theorem branchDifference_eq_gain_jordan (D X : A)
    (hDstar : star D = D) (t : ℝ) :
    star (branchPlus D t) * X * branchPlus D t -
      star (branchMinus D t) * X * branchMinus D t =
        detectorGain t • ((1 / 2 : ℝ) • (D * X + X * D)) := by
  have hplus : star (1 + t • D) = 1 + t • D := by
    simp [star_add, star_smul, star_trivial, hDstar]
  have hminus : star (1 - t • D) = 1 - t • D := by
    simp [star_sub, star_smul, star_trivial, hDstar]
  have hpoly :
      (1 + t • D) * X * (1 + t • D) -
        (1 - t • D) * X * (1 - t • D) =
          (2 * t) • (D * X + X * D) := by
    noncomm_ring
    module
  have hcoeff : (scale t) ^ 2 * (2 * t) =
      detectorGain t * (1 / 2 : ℝ) := by
    have hn := scale_sq_normalized t
    have hd : 1 + t ^ 2 ≠ 0 := by positivity
    calc
      (scale t) ^ 2 * (2 * t) =
          ((scale t) ^ 2 * (2 * (1 + t ^ 2))) *
            (t / (1 + t ^ 2)) := by field_simp [hd]
      _ = 1 * (t / (1 + t ^ 2)) := by rw [hn]
      _ = detectorGain t * (1 / 2 : ℝ) := by
        unfold detectorGain
        field_simp [hd]
  calc
    _ = (scale t) ^ 2 •
        ((1 + t • D) * X * (1 + t • D) -
          (1 - t • D) * X * (1 - t • D)) := by
      simp only [branchPlus, branchMinus, star_smul, star_trivial,
        star_add, star_sub, star_one, hDstar, smul_mul_assoc,
        mul_smul_comm, smul_smul]
      rw [← smul_sub]
      congr 1
      ring
    _ = (scale t) ^ 2 • ((2 * t) • (D * X + X * D)) := by rw [hpoly]
    _ = ((scale t) ^ 2 * (2 * t)) • (D * X + X * D) := by
      rw [smul_smul]
    _ = (detectorGain t * (1 / 2 : ℝ)) • (D * X + X * D) := by
      rw [hcoeff]
    _ = detectorGain t • ((1 / 2 : ℝ) • (D * X + X * D)) := by
      rw [smul_smul]

variable {ω : A →ₗ[ℝ] ℝ} (hω : IsPositiveStarFunctional ω)
variable {D P : A}

/-- Positivity of the second-order coefficient follows from the actual square
`(P D)* (P D)`, using the projection and observable identities. -/
theorem disturbanceWeight_nonneg
    (hω : IsPositiveStarFunctional ω)
    (hDstar : star D = D) (hPstar : star P = P) (hPid : P * P = P) :
    0 ≤ disturbanceWeight ω P D := by
  have hfactor : star (P * D) * (P * D) = D * P * D := by
    rw [star_mul, hPstar, hDstar]
    calc
      (D * P) * (P * D) = D * (P * P) * D := by noncomm_ring
      _ = D * P * D := by rw [hPid]
  rw [disturbanceWeight, ← hfactor]
  exact hω.1 (P * D)

/-- A branch weight is nonnegative when the postselection is a self-adjoint
idempotent. -/
theorem branchWeight_nonneg (K : A)
    (hω : IsPositiveStarFunctional ω)
    (hPstar : star P = P) (hPid : P * P = P) :
    0 ≤ branchWeight ω P K := by
  have hfactor : star (P * K) * (P * K) = star K * P * K := by
    rw [star_mul, hPstar]
    calc
      (star K * P) * (P * K) = star K * (P * P) * K := by noncomm_ring
      _ = star K * P * K := by rw [hPid]
  rw [branchWeight, ← hfactor]
  exact hω.1 (P * K)

/-- Star preservation identifies the two cross coefficients without commuting
the factors. -/
theorem cross_coefficients_eq (hω : IsPositiveStarFunctional ω)
    (hDstar : star D = D) (hPstar : star P = P) :
    ω (D * P) = ω (P * D) := by
  calc
    ω (D * P) = ω (star (D * P)) := (hω.2 (D * P)).symm
    _ = ω (P * D) := by rw [star_mul, hDstar, hPstar]

/-- Exact expansion of the plus branch from its actual Kraus operator. -/
theorem branchPlusWeight_eq
    (hω : IsPositiveStarFunctional ω)
    (hDstar : star D = D) (hPstar : star P = P)
    (t : ℝ) :
    branchWeight ω P (branchPlus D t) =
      (scale t) ^ 2 *
        (overlap ω P + 2 * t * weakNumerator ω P D +
          t ^ 2 * disturbanceWeight ω P D) := by
  have hcross := cross_coefficients_eq hω hDstar hPstar
  have hpoly :
      (1 + t • D) * P * (1 + t • D) =
        P + t • (D * P) + t • (P * D) + (t * t) • (D * P * D) := by
    noncomm_ring
    simp only [smul_add, smul_smul]
  have hexpand :
      star (branchPlus D t) * P * branchPlus D t =
        (scale t) ^ 2 •
          (P + t • (D * P + P * D) + t ^ 2 • (D * P * D)) := by
    simp only [branchPlus, star_smul, star_trivial, star_add, star_one,
      hDstar, smul_mul_assoc, mul_smul_comm, smul_smul, hpoly]
    simp only [smul_add, smul_smul, pow_two]
    abel_nf
  rw [branchWeight, hexpand]
  simp only [LinearMap.map_smul, LinearMap.map_add, overlap, weakNumerator,
    disturbanceWeight]
  rw [hcross]
  ring

/-- Exact expansion of the minus branch from its actual Kraus operator. -/
theorem branchMinusWeight_eq
    (hω : IsPositiveStarFunctional ω)
    (hDstar : star D = D) (hPstar : star P = P)
    (t : ℝ) :
    branchWeight ω P (branchMinus D t) =
      (scale t) ^ 2 *
        (overlap ω P - 2 * t * weakNumerator ω P D +
          t ^ 2 * disturbanceWeight ω P D) := by
  have hcross := cross_coefficients_eq hω hDstar hPstar
  have hpoly :
      (1 - t • D) * P * (1 - t • D) =
        P - t • (D * P) - t • (P * D) + (t * t) • (D * P * D) := by
    noncomm_ring
    simp only [smul_add, neg_smul]
    module
  have hexpand :
      star (branchMinus D t) * P * branchMinus D t =
        (scale t) ^ 2 •
          (P - t • (D * P + P * D) + t ^ 2 • (D * P * D)) := by
    simp only [branchMinus, star_smul, star_trivial, star_sub, star_one,
      hDstar, smul_mul_assoc, mul_smul_comm, smul_smul, hpoly]
    simp only [smul_add, smul_smul, pow_two]
    abel_nf
  rw [branchWeight, hexpand]
  simp only [LinearMap.map_smul, LinearMap.map_sub, LinearMap.map_add,
    overlap, weakNumerator, disturbanceWeight]
  rw [hcross]
  ring

/-- Sum of the actual postselected branch weights. -/
theorem branchWeight_sum
    (hω : IsPositiveStarFunctional ω)
    (hDstar : star D = D) (hPstar : star P = P)
    (t : ℝ) :
    branchWeight ω P (branchPlus D t) + branchWeight ω P (branchMinus D t) =
      (scale t) ^ 2 * 2 *
        (overlap ω P + t ^ 2 * disturbanceWeight ω P D) := by
  rw [branchPlusWeight_eq hω hDstar hPstar,
    branchMinusWeight_eq hω hDstar hPstar]
  ring

/-- Difference of the actual postselected branch weights. -/
theorem branchWeight_sub
    (hω : IsPositiveStarFunctional ω)
    (hDstar : star D = D) (hPstar : star P = P)
    (t : ℝ) :
    branchWeight ω P (branchPlus D t) - branchWeight ω P (branchMinus D t) =
      (scale t) ^ 2 * 4 * t * weakNumerator ω P D := by
  rw [branchPlusWeight_eq hω hDstar hPstar,
    branchMinusWeight_eq hω hDstar hPstar]
  ring

/-- The actual denominator is strictly positive when the bare overlap is
positive. -/
theorem branchWeight_sum_pos
    (hω : IsPositiveStarFunctional ω)
    (hDstar : star D = D) (hPstar : star P = P) (hPid : P * P = P)
    (hp : 0 < overlap ω P) (t : ℝ) :
    0 < branchWeight ω P (branchPlus D t) +
      branchWeight ω P (branchMinus D t) := by
  have hr := disturbanceWeight_nonneg hω hDstar hPstar hPid
  have hs := scale_pos t
  have hden : 0 < overlap ω P + t ^ 2 * disturbanceWeight ω P D :=
    add_pos_of_pos_of_nonneg hp (mul_nonneg (sq_nonneg t) hr)
  rw [branchWeight_sum hω hDstar hPstar]
  exact mul_pos (mul_pos (sq_pos_of_pos hs) (by norm_num)) hden

/-- The conditional plus weight is a probability. -/
theorem conditionalPlus_nonneg
    (hω : IsPositiveStarFunctional ω)
    (hDstar : star D = D) (hPstar : star P = P) (hPid : P * P = P)
    (hp : 0 < overlap ω P) (t : ℝ) :
    0 ≤ conditionalPlus ω P D t := by
  unfold conditionalPlus
  exact div_nonneg
    (branchWeight_nonneg _ hω hPstar hPid)
    (le_of_lt (branchWeight_sum_pos hω hDstar hPstar hPid hp t))

theorem conditionalPlus_le_one
    (hω : IsPositiveStarFunctional ω)
    (hDstar : star D = D) (hPstar : star P = P) (hPid : P * P = P)
    (hp : 0 < overlap ω P) (t : ℝ) :
    conditionalPlus ω P D t ≤ 1 := by
  unfold conditionalPlus
  apply (div_le_one (branchWeight_sum_pos hω hDstar hPstar hPid hp t)).2
  have hminus := branchWeight_nonneg (branchMinus D t) hω hPstar hPid
  linarith

theorem conditionalMinus_nonneg
    (hω : IsPositiveStarFunctional ω)
    (hDstar : star D = D) (hPstar : star P = P) (hPid : P * P = P)
    (hp : 0 < overlap ω P) (t : ℝ) :
    0 ≤ conditionalMinus ω P D t := by
  unfold conditionalMinus
  exact div_nonneg
    (branchWeight_nonneg _ hω hPstar hPid)
    (le_of_lt (branchWeight_sum_pos hω hDstar hPstar hPid hp t))

theorem conditionalMinus_le_one
    (hω : IsPositiveStarFunctional ω)
    (hDstar : star D = D) (hPstar : star P = P) (hPid : P * P = P)
    (hp : 0 < overlap ω P) (t : ℝ) :
    conditionalMinus ω P D t ≤ 1 := by
  unfold conditionalMinus
  apply (div_le_one (branchWeight_sum_pos hω hDstar hPstar hPid hp t)).2
  have hplus := branchWeight_nonneg (branchPlus D t) hω hPstar hPid
  linarith

theorem conditionalWeights_sum
    (hω : IsPositiveStarFunctional ω)
    (hDstar : star D = D) (hPstar : star P = P) (hPid : P * P = P)
    (hp : 0 < overlap ω P) (t : ℝ) :
    conditionalPlus ω P D t + conditionalMinus ω P D t = 1 := by
  unfold conditionalPlus conditionalMinus
  have hden := branchWeight_sum_pos hω hDstar hPstar hPid hp t
  field_simp [ne_of_gt hden]

/-- The conditional mean has the exact rational response, derived from the
actual branch expressions. -/
theorem conditionalMean_eq
    (hω : IsPositiveStarFunctional ω)
    (hDstar : star D = D) (hPstar : star P = P) (hPid : P * P = P)
    (hp : 0 < overlap ω P) (t : ℝ) :
    conditionalMean ω P D t =
      (2 * t * weakNumerator ω P D) /
        (overlap ω P + t ^ 2 * disturbanceWeight ω P D) := by
  unfold conditionalMean
  rw [branchWeight_sub hω hDstar hPstar,
    branchWeight_sum hω hDstar hPstar]
  have hs : scale t ≠ 0 := ne_of_gt (scale_pos t)
  have hd : overlap ω P + t ^ 2 * disturbanceWeight ω P D ≠ 0 :=
    ne_of_gt (add_pos_of_pos_of_nonneg hp
      (mul_nonneg (sq_nonneg t)
        (disturbanceWeight_nonneg hω hDstar hPstar hPid)))
  field_simp [hs, hd]
  ring

/-- The punctured calibrated response has the continuous rational extension at
zero; its limiting value is the two-boundary weak quotient. -/
theorem calibratedMean_tendsto
    (hω : IsPositiveStarFunctional ω)
    (hDstar : star D = D) (hPstar : star P = P) (hPid : P * P = P)
    (hp : 0 < overlap ω P) :
    Tendsto (fun t : ℝ => calibratedMean ω P D t)
      (𝓝[≠] (0 : ℝ))
      (𝓝 (weakNumerator ω P D / overlap ω P)) := by
  have hp0 : overlap ω P ≠ 0 := ne_of_gt hp
  have hmean := conditionalMean_eq hω hDstar hPstar hPid hp
  have hden : Tendsto
      (fun t : ℝ => overlap ω P + t ^ 2 * disturbanceWeight ω P D)
      (𝓝[≠] (0 : ℝ)) (𝓝 (overlap ω P)) := by
    have hcont : Continuous fun t : ℝ =>
        overlap ω P + t ^ 2 * disturbanceWeight ω P D := by fun_prop
    have hcontAt : ContinuousAt (fun t : ℝ =>
        overlap ω P + t ^ 2 * disturbanceWeight ω P D) 0 := by
      fun_prop
    convert hcontAt.tendsto.mono_left
      (nhdsWithin_le_nhds (s := ({0}ᶜ : Set ℝ))) using 1
    simp
  have hratio :=
    (tendsto_const_nhds (x := weakNumerator ω P D)).div hden hp0
  have hcal : ∀ᶠ t : ℝ in 𝓝[≠] (0 : ℝ),
      calibratedMean ω P D t =
        weakNumerator ω P D /
          (overlap ω P + t ^ 2 * disturbanceWeight ω P D) := by
    filter_upwards [self_mem_nhdsWithin] with t ht
    have ht0 : t ≠ 0 := ht
    rw [calibratedMean, hmean t]
    field_simp [ht0, ne_of_gt (add_pos_of_pos_of_nonneg hp
      (mul_nonneg (sq_nonneg t)
        (disturbanceWeight_nonneg hω hDstar hPstar hPid)))]
  exact hratio.congr' (Filter.EventuallyEq.symm hcal)

/-- Exact-gain calibration retains the finite-strength factor `1 + t²`. -/
theorem exactGainCalibratedMean_eq
    (hω : IsPositiveStarFunctional ω)
    (hDstar : star D = D) (hPstar : star P = P) (hPid : P * P = P)
    (hp : 0 < overlap ω P) {t : ℝ} (ht : t ≠ 0) :
    exactGainCalibratedMean ω P D t =
      (1 + t ^ 2) * weakNumerator ω P D /
        (overlap ω P + t ^ 2 * disturbanceWeight ω P D) := by
  rw [exactGainCalibratedMean, detectorGain,
    conditionalMean_eq hω hDstar hPstar hPid hp]
  have hden : 0 < overlap ω P + t ^ 2 * disturbanceWeight ω P D :=
    add_pos_of_pos_of_nonneg hp
      (mul_nonneg (sq_nonneg t)
        (disturbanceWeight_nonneg hω hDstar hPstar hPid))
  have hone : 1 + t ^ 2 ≠ 0 := (by positivity : 0 < 1 + t ^ 2).ne'
  field_simp [ht, hone, hden.ne']

/-- Without postselection, the exact-gain calibration recovers the ordinary
expectation at every nonzero coupling for a normalized positive functional
and a self-adjoint involution. -/
theorem exactGainCalibratedMean_unpostselected
    (hω : IsPositiveStarFunctional ω) (hω1 : ω 1 = 1)
    (hDstar : star D = D) (hDsquared : D * D = 1)
    {t : ℝ} (ht : t ≠ 0) :
    exactGainCalibratedMean ω (1 : A) D t = ω D := by
  have hp : 0 < overlap ω (1 : A) := by
    simp [overlap, hω1]
  rw [exactGainCalibratedMean_eq (D := D) (P := (1 : A))
    hω hDstar (by simp) (by simp) hp ht]
  simp only [overlap, weakNumerator, disturbanceWeight, hω1, hDsquared,
    mul_one]
  have hden : 1 + t ^ 2 ≠ 0 := (by positivity : 0 < 1 + t ^ 2).ne'
  field_simp [hden]

/-- Finite-strength bias under exact-gain calibration. -/
theorem exactGainCalibratedMean_bias
    (hω : IsPositiveStarFunctional ω)
    (hDstar : star D = D) (hPstar : star P = P) (hPid : P * P = P)
    (hp : 0 < overlap ω P) {t : ℝ} (ht : t ≠ 0) :
    exactGainCalibratedMean ω P D t -
        weakNumerator ω P D / overlap ω P =
      t ^ 2 * weakNumerator ω P D *
        (overlap ω P - disturbanceWeight ω P D) /
          (overlap ω P *
            (overlap ω P + t ^ 2 * disturbanceWeight ω P D)) := by
  rw [exactGainCalibratedMean_eq hω hDstar hPstar hPid hp ht]
  have hp0 : overlap ω P ≠ 0 := ne_of_gt hp
  have hden : 0 < overlap ω P + t ^ 2 * disturbanceWeight ω P D :=
    add_pos_of_pos_of_nonneg hp
      (mul_nonneg (sq_nonneg t)
        (disturbanceWeight_nonneg hω hDstar hPstar hPid))
  field_simp [hp0, hden.ne']
  ring

/-- The exact-gain calibration and first-order calibration have the same
punctured weak limit. -/
theorem exactGainCalibratedMean_tendsto
    (hω : IsPositiveStarFunctional ω)
    (hDstar : star D = D) (hPstar : star P = P) (hPid : P * P = P)
    (hp : 0 < overlap ω P) :
    Tendsto (fun t : ℝ => exactGainCalibratedMean ω P D t)
      (𝓝[≠] (0 : ℝ))
      (𝓝 (weakNumerator ω P D / overlap ω P)) := by
  have hbase := calibratedMean_tendsto hω hDstar hPstar hPid hp
  have hfactor : ∀ᶠ t : ℝ in 𝓝[≠] (0 : ℝ),
      exactGainCalibratedMean ω P D t =
        calibratedMean ω P D t * (1 + t ^ 2) := by
    filter_upwards [self_mem_nhdsWithin] with t ht
    have ht0 : t ≠ 0 := ht
    rw [exactGainCalibratedMean, detectorGain, calibratedMean]
    have hone : 1 + t ^ 2 ≠ 0 := (by positivity : 0 < 1 + t ^ 2).ne'
    field_simp [ht0, hone]
  have hscale : Tendsto (fun t : ℝ => 1 + t ^ 2)
      (𝓝[≠] (0 : ℝ)) (𝓝 (1 : ℝ)) := by
    have hc : ContinuousAt (fun t : ℝ => 1 + t ^ 2) 0 := by fun_prop
    convert hc.tendsto.mono_left
      (nhdsWithin_le_nhds (s := ({0}ᶜ : Set ℝ))) using 1
    norm_num
  have hprod : Tendsto
      (fun t : ℝ => calibratedMean ω P D t * (1 + t ^ 2))
      (𝓝[≠] (0 : ℝ))
      (𝓝 ((weakNumerator ω P D / overlap ω P) * 1)) := hbase.mul hscale
  have hlim : Tendsto
      (fun t : ℝ => calibratedMean ω P D t * (1 + t ^ 2))
      (𝓝[≠] (0 : ℝ))
      (𝓝 (weakNumerator ω P D / overlap ω P)) := by
    simpa using hprod
  exact hlim.congr' (Filter.EventuallyEq.symm hfactor)

end InfoGeometry.Quantum.RealWeakPostselection
