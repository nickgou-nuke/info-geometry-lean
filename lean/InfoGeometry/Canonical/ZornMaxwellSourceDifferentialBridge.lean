/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/

import InfoGeometry.Canonical.ZornMaxwellDifferentialBridge
import InfoGeometry.Algebra.FiniteSpinAlgebra
import InfoGeometry.Canonical.ZornMaxwellSourceReadout

set_option autoImplicit false

/-!
# Differential bridge with external Maxwell sources

This owner keeps the source `(rho, current)` external.  Gauss and Ampere are
assumptions about the chosen fields and source, while divergence--curl and
Faraday remain consequences of the finite differential carrier.
-/

namespace InfoGeometry.Canonical.ZornMaxwellSourceDifferentialBridge

open InfoGeometry.Algebra
open InfoGeometry.Algebra.ZornVec3
open InfoGeometry.Canonical.ZornFiniteVectorCalculus
open InfoGeometry.Canonical.ZornPotentialDifferentialReadout
open InfoGeometry.Canonical.ZornMaxwellComponentReadout
open InfoGeometry.Canonical.ZornMaxwellDifferentialBridge
open InfoGeometry.Canonical.ZornMaxwellSourceReadout

local notation "Vec3" => ZornVec3 ℝ

def externalGaussAmpere
    (D : DifferentialCarrier (R := ℝ))
    (scalar : ℝ) (vector : Vec3) (S : MaxwellSource) : Prop :=
  divergence D (electricReadout (potentialData D scalar vector)) = S.rho ∧
    ∀ i,
      curl D (magneticReadout (potentialData D scalar vector)) i -
        D.timeDerivative (electricReadout (potentialData D scalar vector) i) =
      S.current i

theorem time_divergence_commute
    (D : DifferentialCarrier (R := ℝ))
    (hneg : ∀ x, timeNeg D x)
    (hcomm : ∀ i x, D.spatialDerivative i (D.timeDerivative x) =
      D.timeDerivative (D.spatialDerivative i x))
    (v : Vec3) :
    D.timeDerivative (divergence D v) =
      divergence D (fun i => D.timeDerivative (v i)) := by
  have hsub (x y : ℝ) :
      D.timeDerivative (x - y) =
        D.timeDerivative x - D.timeDerivative y := by
    rw [sub_eq_add_neg, D.time_add, hneg y, sub_eq_add_neg]
  simp only [divergence, Fin.sum_univ_three]
  rw [D.time_add, D.time_add]
  simp [hcomm]

theorem externalSource_conservation
    (D : DifferentialCarrier (R := ℝ))
    (hneg : ∀ x, timeNeg D x)
    (hcomm : ∀ i x, D.spatialDerivative i (D.timeDerivative x) =
      D.timeDerivative (D.spatialDerivative i x))
    (scalar : ℝ) (vector : Vec3) (S : MaxwellSource)
    (hsource : externalGaussAmpere D scalar vector S) :
    D.timeDerivative S.rho + divergence D S.current = 0 := by
  rcases hsource with ⟨hρ, hj⟩
  have hcommDiv := time_divergence_commute D hneg hcomm
    (electricReadout (potentialData D scalar vector))
  have hcurl := divergence_curl D
    (magneticReadout (potentialData D scalar vector))
  rw [← hρ]
  rw [hcommDiv]
  have h0 := hj 0
  have h1 := hj 1
  have h2 := hj 2
  have hS : S.current = fun i =>
      curl D (magneticReadout (potentialData D scalar vector)) i -
        D.timeDerivative (electricReadout (potentialData D scalar vector) i) := by
    funext i
    fin_cases i
    · exact h0.symm
    · exact h1.symm
    · exact h2.symm
  rw [hS]
  have hspatialSub (i : Fin 3) (x y : ℝ) :
      D.spatialDerivative i (x - y) =
        D.spatialDerivative i x - D.spatialDerivative i y := by
    rw [sub_eq_add_neg, D.spatial_add, D.spatial_neg, sub_eq_add_neg]
  have hdivSub :
      divergence D (fun i =>
        curl D (magneticReadout (potentialData D scalar vector)) i -
          D.timeDerivative (electricReadout (potentialData D scalar vector) i)) =
        divergence D (curl D (magneticReadout (potentialData D scalar vector))) -
          divergence D (fun i =>
            D.timeDerivative (electricReadout (potentialData D scalar vector) i)) := by
    simp only [divergence, Fin.sum_univ_three, hspatialSub]
    ring
  rw [hdivSub, hcurl]
  ring

/-- A magnetic Gauss law and a sourced Faraday law imply conservation of the
magnetic source. This is the dual counterpart of `externalSource_conservation`;
the result is conditional on the displayed field equations and commuting
time-space derivatives. -/
theorem magneticSource_conservation
    (D : DifferentialCarrier (R := ℝ))
    (hneg : ∀ x, D.timeDerivative (-x) = -D.timeDerivative x)
    (hcomm : ∀ i x, D.spatialDerivative i (D.timeDerivative x) =
      D.timeDerivative (D.spatialDerivative i x))
    (B E J : Vec3) (rho : ℝ)
    (hGauss : divergence D B = rho)
    (hFaraday : J = fun i => -(curl D E i) - D.timeDerivative (B i)) :
    D.timeDerivative rho + divergence D J = 0 := by
  rw [← hGauss]
  have hdivDt := time_divergence_commute D hneg hcomm B
  have hdivJ : divergence D J =
      - divergence D (curl D E) - divergence D (fun i => D.timeDerivative (B i)) := by
    simp only [hFaraday, divergence, Fin.sum_univ_three]
    have hterm (i : Fin 3) (x y : ℝ) :
        D.spatialDerivative i (-x - y) =
          -D.spatialDerivative i x - D.spatialDerivative i y := by
      calc
        D.spatialDerivative i (-x - y) =
            D.spatialDerivative i (-x + -y) := by rw [sub_eq_add_neg]
        _ = D.spatialDerivative i (-x) + D.spatialDerivative i (-y) :=
          D.spatial_add i (-x) (-y)
        _ = -D.spatialDerivative i x - D.spatialDerivative i y := by
          rw [D.spatial_neg, D.spatial_neg, sub_eq_add_neg]
    rw [hterm 0, hterm 1, hterm 2]
    abel
  rw [hdivJ, divergence_curl, hdivDt]
  abel

/-- Additivity of a derivative on `ℝ` implies its negation and rational
half-scaling laws. -/
private lemma additiveReal_half (f : ℝ → ℝ)
    (hf : ∀ x y, f (x + y) = f x + f y) (x : ℝ) :
    f ((1 / 2 : ℝ) • x) = (1 / 2 : ℝ) • f x := by
  have hhalf : (1 / 2 : ℝ) • x + (1 / 2 : ℝ) • x = x := by
    change (1 / 2 : ℝ) * x + (1 / 2 : ℝ) * x = x
    ring
  have h := hf ((1 / 2 : ℝ) • x) ((1 / 2 : ℝ) • x)
  rw [hhalf] at h
  change f x = f ((1 / 2 : ℝ) • x) + f ((1 / 2 : ℝ) • x) at h
  change f ((1 / 2 : ℝ) • x) = (1 / 2 : ℝ) * f x
  linarith

/-- Separate vector-charge conservation and an axial source of size `2 * Mχ`
give the two chiral balance laws with sources `+Mχ` and `-Mχ`. Only the
additivity already present in `DifferentialCarrier` is needed for the scaling
of the chiral combinations. -/
theorem chiral_mixing_source_sink_exchange
    (D : DifferentialCarrier (R := ℝ))
    (J_V J_A : Vec3) (ρ_V ρ_A Mχ : ℝ)
    (hV : D.timeDerivative ρ_V + divergence D J_V = 0)
    (hA : D.timeDerivative ρ_A + divergence D J_A = (2 : ℝ) • Mχ) :
    D.timeDerivative ((1 / 2 : ℝ) • (ρ_V + ρ_A)) +
        divergence D (fun i => (1 / 2 : ℝ) • (J_V i + J_A i)) = Mχ ∧
      D.timeDerivative ((1 / 2 : ℝ) • (ρ_V - ρ_A)) +
        divergence D (fun i => (1 / 2 : ℝ) • (J_V i - J_A i)) = -Mχ := by
  have hdtNeg (x : ℝ) : D.timeDerivative (-x) = -D.timeDerivative x := by
    have hzero : D.timeDerivative 0 = 0 := by
      have h := D.time_add 0 0
      simp only [zero_add] at h
      linarith
    have h := D.time_add x (-x)
    rw [add_neg_cancel, hzero] at h
    linarith
  have hdtHalf (x : ℝ) : D.timeDerivative ((1 / 2 : ℝ) • x) =
      (1 / 2 : ℝ) • D.timeDerivative x :=
    additiveReal_half D.timeDerivative D.time_add x
  have hspatialHalf (i : Fin 3) (x : ℝ) :
      D.spatialDerivative i ((1 / 2 : ℝ) • x) =
        (1 / 2 : ℝ) • D.spatialDerivative i x :=
    additiveReal_half (D.spatialDerivative i) (D.spatial_add i) x
  have htimeAdd : D.timeDerivative ((1 / 2 : ℝ) • (ρ_V + ρ_A)) =
      (1 / 2 : ℝ) • (D.timeDerivative ρ_V + D.timeDerivative ρ_A) := by
    rw [hdtHalf, D.time_add]
  have htimeSub : D.timeDerivative ((1 / 2 : ℝ) • (ρ_V - ρ_A)) =
      (1 / 2 : ℝ) • (D.timeDerivative ρ_V - D.timeDerivative ρ_A) := by
    have hsub : D.timeDerivative (ρ_V - ρ_A) =
        D.timeDerivative ρ_V - D.timeDerivative ρ_A := by
      rw [sub_eq_add_neg, D.time_add, hdtNeg, sub_eq_add_neg]
    rw [hdtHalf, hsub]
  have hdivAdd : divergence D
      (fun i => (1 / 2 : ℝ) • (J_V i + J_A i)) =
      (1 / 2 : ℝ) • (divergence D J_V + divergence D J_A) := by
    simp only [divergence, Fin.sum_univ_three]
    rw [hspatialHalf, hspatialHalf, hspatialHalf,
      D.spatial_add, D.spatial_add, D.spatial_add]
    simp only [smul_add]
    abel
  have hdivSub : divergence D
      (fun i => (1 / 2 : ℝ) • (J_V i - J_A i)) =
      (1 / 2 : ℝ) • (divergence D J_V - divergence D J_A) := by
    simp only [divergence, Fin.sum_univ_three]
    have hsub (i : Fin 3) (x y : ℝ) :
        D.spatialDerivative i (x - y) =
          D.spatialDerivative i x - D.spatialDerivative i y := by
      rw [sub_eq_add_neg, D.spatial_add, D.spatial_neg, sub_eq_add_neg]
    rw [hspatialHalf, hspatialHalf, hspatialHalf,
      hsub, hsub, hsub]
    simp only [smul_sub, smul_add]
    abel
  constructor
  · rw [htimeAdd, hdivAdd, ← smul_add]
    have hgroup :
        (D.timeDerivative ρ_V + D.timeDerivative ρ_A) +
          (divergence D J_V + divergence D J_A) =
        (D.timeDerivative ρ_V + divergence D J_V) +
          (D.timeDerivative ρ_A + divergence D J_A) := by abel
    rw [hgroup, hV, hA]
    simp
  · rw [htimeSub, hdivSub, ← smul_add]
    have hgroup :
        (D.timeDerivative ρ_V - D.timeDerivative ρ_A) +
          (divergence D J_V - divergence D J_A) =
        (D.timeDerivative ρ_V + divergence D J_V) -
          (D.timeDerivative ρ_A + divergence D J_A) := by abel
    rw [hgroup, hV, hA]
    simp

theorem inducedComponents_sourceMaxwellLaws
    (D : DifferentialCarrier (R := ℝ))
    (hneg : ∀ x, timeNeg D x)
    (hcomm : ∀ i x, D.spatialDerivative i (D.timeDerivative x) =
      D.timeDerivative (D.spatialDerivative i x))
    (scalar : ℝ) (vector : Vec3) (S : MaxwellSource)
    (hsource : externalGaussAmpere D scalar vector S) :
    sourceMaxwellLaws (inducedComponents D scalar vector) S := by
  rcases hsource with ⟨hρ, hj⟩
  refine ⟨hρ, inducedComponents_divB_zero D scalar vector, ?_, ?_⟩
  · exact inducedComponents_faraday_zero D hneg hcomm scalar vector
  · intro i
    exact hj i

theorem inducedComponents_derivativeReadout_eq_sourceReadout
    (D : DifferentialCarrier (R := ℝ))
    (hneg : ∀ x, timeNeg D x)
    (hcomm : ∀ i x, D.spatialDerivative i (D.timeDerivative x) =
      D.timeDerivative (D.spatialDerivative i x))
    (scalar : ℝ) (vector : Vec3) (S : MaxwellSource)
    (hsource : externalGaussAmpere D scalar vector S) :
    derivativeReadout (inducedComponents D scalar vector) = sourceReadout S := by
  apply (derivativeReadout_eq_sourceReadout_iff
    (inducedComponents D scalar vector) S).2
  exact inducedComponents_sourceMaxwellLaws D hneg hcomm scalar vector S hsource

theorem inducedComponents_sourceMaxwellLaws_iff_externalGaussAmpere
    (D : DifferentialCarrier (R := ℝ))
    (hneg : ∀ x, timeNeg D x)
    (hcomm : ∀ i x, D.spatialDerivative i (D.timeDerivative x) =
      D.timeDerivative (D.spatialDerivative i x))
    (scalar : ℝ) (vector : Vec3) (S : MaxwellSource) :
    sourceMaxwellLaws (inducedComponents D scalar vector) S ↔
      externalGaussAmpere D scalar vector S := by
  constructor
  · rintro ⟨hρ, _, _, hj⟩
    refine ⟨hρ, ?_⟩
    intro i
    simpa [inducedComponents, ampereResidual] using hj i
  · intro hsource
    exact inducedComponents_sourceMaxwellLaws D hneg hcomm scalar vector S hsource

theorem inducedComponents_derivativeReadout_eq_sourceReadout_iff_externalGaussAmpere
    (D : DifferentialCarrier (R := ℝ))
    (hneg : ∀ x, timeNeg D x)
    (hcomm : ∀ i x, D.spatialDerivative i (D.timeDerivative x) =
      D.timeDerivative (D.spatialDerivative i x))
    (scalar : ℝ) (vector : Vec3) (S : MaxwellSource) :
    derivativeReadout (inducedComponents D scalar vector) = sourceReadout S ↔
      externalGaussAmpere D scalar vector S := by
  rw [derivativeReadout_eq_sourceReadout_iff]
  exact inducedComponents_sourceMaxwellLaws_iff_externalGaussAmpere
    D hneg hcomm scalar vector S

end InfoGeometry.Canonical.ZornMaxwellSourceDifferentialBridge
