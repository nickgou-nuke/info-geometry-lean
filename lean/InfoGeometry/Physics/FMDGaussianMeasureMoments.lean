/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import InfoGeometry.Physics.NuclearFMDGaussianCoordinates
import InfoGeometry.Canonical.FMDMadelungHestenesCovariantBridge
import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.Tactic
set_option autoImplicit false

/-!
# Concrete Gaussian measure and FMD Fisher moment

This file replaces a formal second-moment assumption by the actual product
probability measure whose three independent coordinates have variance
`a_eff / 2`.  It proves the centered spatial moment and evaluates the Fisher
integral for the score of the real Gaussian envelope.  This is a finite
three-coordinate probability calculation; it does not identify this product
measure with a many-body FMD state or derive its variational dynamics.
-/

noncomputable section

namespace InfoGeometry.Physics.NuclearFMDGaussianCoordinates

local notation "Position" => (Fin 3 → ℝ)

open MeasureTheory ProbabilityTheory
open InfoGeometry.Canonical.FMDMadelungHestenesCovariantBridge
open scoped ENNReal NNReal

/-- The product Gaussian law for the real three-dimensional FMD envelope.
Each coordinate has mean `r i` and variance `a_eff / 2`. -/
def fmdGaussianMeasure (a : ℂ) (r : Position) (ha : 0 < a.re) : Measure Position :=
  Measure.pi (fun i : Fin 3 =>
    gaussianReal (r i) ⟨effectiveWidth a / 2,
      le_of_lt (by positivity [effectiveWidth_pos a ha])⟩)

/-- The product envelope measure is normalized because each coordinate law is a
Gaussian probability measure. -/
theorem fmdGaussianMeasure_isProbabilityMeasure (a : ℂ) (r : Position)
    (ha : 0 < a.re) : IsProbabilityMeasure (fmdGaussianMeasure a r ha) := by
  unfold fmdGaussianMeasure
  let μ : Fin 3 → Measure ℝ := fun i =>
    gaussianReal (r i) ⟨effectiveWidth a / 2,
      le_of_lt (by positivity [effectiveWidth_pos a ha])⟩
  have hμ : ∀ i, IsProbabilityMeasure (μ i) := by
    intro i
    dsimp [μ]
    exact instIsProbabilityMeasureGaussianReal _ _
  letI : ∀ i, IsProbabilityMeasure (μ i) := hμ
  exact Measure.pi.instIsProbabilityMeasure μ

/-- Centered second moment of a one-dimensional Gaussian equals its variance. -/
theorem integral_centered_sq_gaussianReal (μ : ℝ) (v : ℝ≥0) :
    ∫ x, (x - μ) ^ 2 ∂gaussianReal μ v = v := by
  have hmem : MemLp id 2 (gaussianReal μ v) := memLp_id_gaussianReal 2
  have hvar := variance_eq_integral hmem.aemeasurable
  rw [variance_id_gaussianReal] at hvar
  simpa [id_eq, integral_id_gaussianReal] using hvar.symm

/-- Every coordinate of `fmdGaussianMeasure` has centered second moment
`a_eff / 2`. -/
theorem integral_fmdGaussian_coordinate_sq (a : ℂ) (r : Position)
    (ha : 0 < a.re) (i : Fin 3) :
    ∫ x, (x i - r i) ^ 2 ∂fmdGaussianMeasure a r ha = effectiveWidth a / 2 := by
  let v : ℝ≥0 := ⟨effectiveWidth a / 2,
    le_of_lt (by positivity [effectiveWidth_pos a ha])⟩
  have hfun : Integrable (fun y : ℝ => (y - r i) ^ 2) (gaussianReal (r i) v) := by
    have hmem : MemLp id 2 (gaussianReal (r i) v) := memLp_id_gaussianReal 2
    have hsq := hmem.integrable_sq
    have hid := hmem.integrable (by norm_num : (1 : ℝ≥0∞) ≤ 2)
    convert (hsq.sub (hid.const_mul (2 * r i))).add
      (integrable_const ((r i) ^ 2)) using 1
    ext y
    dsimp
    ring_nf
  change ∫ x, (fun y : ℝ => (y - r i) ^ 2) (x i) ∂
      Measure.pi (fun j : Fin 3 => gaussianReal (r j) v) = _
  rw [integral_comp_eval (μ := fun j : Fin 3 => gaussianReal (r j) v)
    (i := i) hfun.aestronglyMeasurable]
  rw [integral_centered_sq_gaussianReal]
  change (effectiveWidth a / 2 : ℝ) = effectiveWidth a / 2
  rfl

/-- The centered coordinate is integrable under the corresponding product
Gaussian, for use in expectations of affine velocity fields. -/
theorem integrable_fmdGaussian_coordinate_centered (a : ℂ) (r : Position)
    (ha : 0 < a.re) (i : Fin 3) :
    Integrable (fun x : Position => x i - r i) (fmdGaussianMeasure a r ha) := by
  let v : ℝ≥0 := ⟨effectiveWidth a / 2,
    le_of_lt (by positivity [effectiveWidth_pos a ha])⟩
  have hfun : Integrable (fun y : ℝ => y - r i) (gaussianReal (r i) v) := by
    have hid : Integrable (id : ℝ → ℝ) (gaussianReal (r i) v) :=
      (memLp_id_gaussianReal 2).integrable (by norm_num)
    exact hid.sub (integrable_const (r i))
  rw [show fmdGaussianMeasure a r ha =
      Measure.pi (fun j : Fin 3 => gaussianReal (r j) v) by
        simp [fmdGaussianMeasure, v]]
  exact integrable_comp_eval (μ := fun j : Fin 3 => gaussianReal (r j) v)
    (i := i) hfun

/-- The first centered coordinate moment of the actual product Gaussian
vanishes. This is the moment needed to integrate the chirp part of the FMD
current without an abstract expectation assumption. -/
theorem integral_fmdGaussian_coordinate_centered (a : ℂ) (r : Position)
    (ha : 0 < a.re) (i : Fin 3) :
    ∫ x, (x i - r i) ∂fmdGaussianMeasure a r ha = 0 := by
  let v : ℝ≥0 := ⟨effectiveWidth a / 2,
    le_of_lt (by positivity [effectiveWidth_pos a ha])⟩
  have hfun : Integrable (fun y : ℝ => y - r i) (gaussianReal (r i) v) := by
    have hid : Integrable (id : ℝ → ℝ) (gaussianReal (r i) v) :=
      (memLp_id_gaussianReal 2).integrable (by norm_num)
    exact hid.sub (integrable_const (r i))
  have hid : Integrable (id : ℝ → ℝ) (gaussianReal (r i) v) :=
    (memLp_id_gaussianReal 2).integrable (by norm_num)
  rw [show fmdGaussianMeasure a r ha =
      Measure.pi (fun j : Fin 3 => gaussianReal (r j) v) by
        simp [fmdGaussianMeasure, v]]
  rw [integral_comp_eval (μ := fun j : Fin 3 => gaussianReal (r j) v)
    (i := i) hfun.aestronglyMeasurable]
  change ∫ x : ℝ, ((id : ℝ → ℝ) x - (fun _ : ℝ => r i) x)
      ∂gaussianReal (r i) v = 0
  rw [integral_sub hid (integrable_const (r i))]
  change (∫ x : ℝ, x ∂gaussianReal (r i) v) -
      ∫ x : ℝ, r i ∂gaussianReal (r i) v = 0
  rw [integral_id_gaussianReal]
  simp

/-- The mean FMD velocity under the concrete normalized Gaussian envelope.
When the measure center `r` differs from the packet center `rₖ`, the chirp
term contributes the corresponding displacement to the mean. -/
theorem integral_fmdGaussianVelocity_eq_displaced_mean
    (ℏ m : ℝ) (a : ℂ) (r rₖ kₖ : Position) (ha : 0 < a.re) (i : Fin 3) :
    ∫ x, fmdGaussianVelocity ℏ m a x rₖ kₖ i ∂fmdGaussianMeasure a r ha =
      (ℏ / m) * kₖ i +
        (ℏ / m) * (a.im / (a.re ^ 2 + a.im ^ 2)) * (r i - rₖ i) := by
  let μ := fmdGaussianMeasure a r ha
  let c : ℝ := ℏ / m
  let d : ℝ := a.im / (a.re ^ 2 + a.im ^ 2)
  letI : IsProbabilityMeasure μ := fmdGaussianMeasure_isProbabilityMeasure a r ha
  have hcenter := integral_fmdGaussian_coordinate_centered a r ha i
  have hcenter' : ∫ x : Position, x i - r i ∂μ = 0 := by
    simpa [μ] using hcenter
  have hlinearInt : Integrable (fun x : Position => (c * d) * (x i - rₖ i)) μ := by
    have hcoord : Integrable (fun x : Position => x i - rₖ i) μ := by
      have hbase := integrable_fmdGaussian_coordinate_centered a r ha i
      have hshift : Integrable (fun _ : Position => r i - rₖ i) μ :=
        integrable_const _
      have hpoint : (fun x : Position => x i - rₖ i) =
          fun x => (x i - r i) + (r i - rₖ i) := by
        funext x
        ring
      rw [hpoint]
      exact hbase.add hshift
    exact hcoord.const_mul (c * d)
  have hsumInt : Integrable
      (fun x : Position => c * kₖ i + (c * d) * (x i - rₖ i)) μ :=
    (integrable_const _).add hlinearInt
  have hform :
      (fun x : Position => fmdGaussianVelocity ℏ m a x rₖ kₖ i) =
      fun x => c * kₖ i + (c * d) * (x i - rₖ i) := by
    funext x
    simp [fmdGaussianVelocity, c, d]
    ring_nf
  rw [hform, integral_add (integrable_const _) hlinearInt,
    integral_const, integral_const_mul]
  have hmean : ∫ x : Position, x i - rₖ i ∂μ = r i - rₖ i := by
    have hpoint : (fun x : Position => x i - rₖ i) =
        fun x => (x i - r i) + (r i - rₖ i) := by
      funext x
      ring
    rw [hpoint, integral_add (integrable_fmdGaussian_coordinate_centered a r ha i)
      (integrable_const (r i - rₖ i)), hcenter', integral_const]
    simp [μ]
  rw [hmean]
  simp [μ, c, d, mul_assoc]

/-- Centering the actual Gaussian packet at its own position removes the chirp
displacement term, leaving the plane-wave contribution to the mean velocity. -/
theorem integral_fmdGaussianVelocity_eq_planeWave
    (ℏ m : ℝ) (a : ℂ) (rₖ kₖ : Position) (ha : 0 < a.re) (i : Fin 3) :
    ∫ x, fmdGaussianVelocity ℏ m a x rₖ kₖ i ∂fmdGaussianMeasure a rₖ ha =
      (ℏ / m) * kₖ i := by
  simpa using integral_fmdGaussianVelocity_eq_displaced_mean
    ℏ m a rₖ rₖ kₖ ha i

/-- The actual product Gaussian measure has total centered displacement moment
`E[|x-r|²] = 3 a_eff / 2`. -/
theorem integral_fmdGaussian_spatialDistanceSq (a : ℂ) (r : Position)
    (ha : 0 < a.re) :
    ∫ x, spatialDistanceSq r x ∂fmdGaussianMeasure a r ha =
      3 * effectiveWidth a / 2 := by
  let v : ℝ≥0 := ⟨effectiveWidth a / 2,
    le_of_lt (by positivity [effectiveWidth_pos a ha])⟩
  have hcoord_int (i : Fin 3) :
      Integrable (fun x : Position => (x i - r i) ^ 2)
        (Measure.pi (fun j : Fin 3 => gaussianReal (r j) v)) := by
    have hmem : MemLp id 2 (gaussianReal (r i) v) := memLp_id_gaussianReal 2
    have hsq := hmem.integrable_sq
    have hid := hmem.integrable (by norm_num : (1 : ℝ≥0∞) ≤ 2)
    have hfun : Integrable (fun y : ℝ => (y - r i) ^ 2) (gaussianReal (r i) v) := by
      convert (hsq.sub (hid.const_mul (2 * r i))).add
        (integrable_const ((r i) ^ 2)) using 1
      ext y
      dsimp
      ring_nf
    exact integrable_comp_eval (μ := fun j : Fin 3 => gaussianReal (r j) v)
      (i := i) (f := fun y : ℝ => (y - r i) ^ 2) hfun
  have hsum :
      ∫ x, (∑ i : Fin 3, (x i - r i) ^ 2)
          ∂Measure.pi (fun j : Fin 3 => gaussianReal (r j) v) =
        ∑ i : Fin 3, ∫ x, (x i - r i) ^ 2
          ∂Measure.pi (fun j : Fin 3 => gaussianReal (r j) v) := by
    simpa using integral_finsetSum Finset.univ (by
      intro i hi
      simpa using hcoord_int i)
  rw [show fmdGaussianMeasure a r ha =
        Measure.pi (fun j : Fin 3 => gaussianReal (r j) v) by
        simp [fmdGaussianMeasure, v]]
  change ∫ x, (∑ i : Fin 3, (x i - r i) ^ 2)
      ∂Measure.pi (fun j : Fin 3 => gaussianReal (r j) v) = _
  rw [hsum]
  have hcoord : ∀ i : Fin 3,
      ∫ x, (x i - r i) ^ 2
          ∂Measure.pi (fun j : Fin 3 => gaussianReal (r j) v) =
        effectiveWidth a / 2 := by
    intro i
    rw [integral_comp_eval (μ := fun j : Fin 3 => gaussianReal (r j) v)
      (i := i) ((show Integrable (fun y : ℝ => (y - r i) ^ 2)
        (gaussianReal (r i) v) from by
          have hmem : MemLp id 2 (gaussianReal (r i) v) := memLp_id_gaussianReal 2
          have hsq := hmem.integrable_sq
          have hid := hmem.integrable (by norm_num : (1 : ℝ≥0∞) ≤ 2)
          convert (hsq.sub (hid.const_mul (2 * r i))).add
            (integrable_const ((r i) ^ 2)) using 1
          ext y
          dsimp
          ring_nf)).aestronglyMeasurable]
    rw [integral_centered_sq_gaussianReal]
    change (effectiveWidth a / 2 : ℝ) = effectiveWidth a / 2
    rfl
  simp_rw [hcoord]
  norm_num [Finset.sum_const, Finset.card_fin]
  ring_nf

/-- The Fisher information of the concrete three-dimensional Gaussian envelope
is `6 / a_eff`, with the moment calculation supplied by
`integral_fmdGaussian_spatialDistanceSq`. -/
theorem integral_fmdGaussian_score_sq (a : ℂ) (r : Position)
    (ha : 0 < a.re) :
    ∫ x, fmdGaussianScoreSq a r x ∂fmdGaussianMeasure a r ha =
      6 / effectiveWidth a := by
  have hfun : (fun x : Position => fmdGaussianScoreSq a r x) =
      (4 / effectiveWidth a ^ 2) • (fun x => spatialDistanceSq r x) := by
    funext x
    rw [fmdGaussianScoreSq_eq a r x ha]
    simp [smul_eq_mul]
  rw [hfun]
  change ∫ x, (4 / effectiveWidth a ^ 2) • spatialDistanceSq r x
    ∂fmdGaussianMeasure a r ha = _
  have hscale := integral_smul (μ := fmdGaussianMeasure a r ha)
    (4 / effectiveWidth a ^ 2) (fun x : Position => spatialDistanceSq r x)
  rw [hscale, integral_fmdGaussian_spatialDistanceSq a r ha]
  have hw : effectiveWidth a ≠ 0 := (effectiveWidth_pos a ha).ne'
  simp only [smul_eq_mul]
  field_simp [hw]
  ring

end InfoGeometry.Physics.NuclearFMDGaussianCoordinates

end noncomputable section
