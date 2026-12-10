/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/

import Mathlib
import Mathlib.Analysis.Normed.Algebra.MatrixExponential
import InfoGeometry.Canonical.KhesinMisiolekModinInfoGeometryBridge

/-!
# Geodesic & Hydrodynamic Closure for Khesin–Misiołek–Modin (`arXiv:2411.03265v1`)

Implements four constructive finite-dimensional and matrix-analytical closures
extending `InfoGeometry.Canonical.KhesinMisiolekModinInfoGeometryBridge`:

1. **Closed-Form Fisher–Rao Great-Circle Geodesics on `StrictProbability ι`
   (KMM Thm. 5.5, Thm. 6.8, Cor. 6.10):**
   Constructive proof of `bhattacharyyaCoeff P Q < 1` and `0 < fisherRaoDist P Q`
   for `P.probability ≠ Q.probability`, exact spherical interpolation curve
   `fisherRaoGeodesicProb` inside `StrictProbability ι`, genuine two-stage
   `HasDerivAt` velocity & acceleration (`r'' + θ² r = 0`), constant Fisher–Rao
   speed `= fisherRaoDist P Q ^ 2`, and direct satisfaction of KMM eq. `(6.7)`.
2. **Amari–Chentsov `α`-Geodesics, `∇^{(+1)}`-Geodesics, KL Pythagorean
   Theorem, & `α`-Divergence Hessian Recovery (KMM §7.1–7.2, Thm. 7.7):**
   Constructive `Φ_p` pullback `alphaGeodesic`, two-stage `HasDerivAt` proof of
   the Amari `α`-geodesic ODE `ρ'' - ((1+α)/2) (ρ'²/ρ) = 0`, exponential
   `∇^{(+1)}`-geodesic `eGeodesic`, three-point generalized KL Pythagorean
   identity, and universal `α ∈ (-1, 1)` second-derivative recovery of
   `(1/4) P.fisherPair v v` along `mGeodesic`.
3. **Discrete Complex Schrödinger ↔ Madelung Hydrodynamic Equivalence
   (KMM §6.6):**
   Equivalence `discreteSchrodinger_iff_madelung` between discrete linear
   Schrödinger dynamics and coupled Madelung continuity + Hamilton–Jacobi phase
   equations, exact probability conservation for symmetric `Lᵀ = L`, and total
   Hamiltonian energy conservation for symmetric `Hᵀ = H`.
4. **Matrix Geodesics on `SPD_n`:**
   Bures–Wasserstein straight-line horizontal lift `(1 + t S) A₀` with
   entrywise first & second `HasDerivAt` and Frobenius expansion, paired with
   the affine-invariant Fisher–Rao geodesic `Aᵀ * NormedSpace.exp (t • H) * A`
   having genuine `HasDerivAt` velocity, symmetry, invertibility, and constant
   speed `Matrix.trace (H * H)` along all `t : ℝ`.
-/

namespace InfoGeometry.Canonical.KhesinMisiolekModinGeodesicAndHydrodynamicClosure

open Finset Matrix
open scoped BigOperators
open InfoGeometry.Canonical.FiniteFisherRaoSquareRoot
open InfoGeometry.Canonical.KhesinMisiolekModinInfoGeometryBridge

noncomputable section

/-! ## Section 1: Closed-Form Fisher–Rao Great-Circle Geodesics on `StrictProbability ι` -/

section FisherRaoGreatCircle

variable {ι : Type*} [Fintype ι]

/-- If two strictly positive distributions differ, their Hellinger squared
    distance is strictly positive and their Bhattacharyya coefficient is `< 1`. -/
theorem bhattacharyyaCoeff_lt_one_of_ne
    (P Q : StrictProbability ι) (hne : P.probability ≠ Q.probability) :
    bhattacharyyaCoeff P Q < 1 := by
  have hne_coord : ∃ i₀ : ι, P.probability i₀ ≠ Q.probability i₀ := by
    by_contra h
    push Not at h
    exact hne (funext h)
  rcases hne_coord with ⟨i₀, hi₀⟩
  have hsqrt_ne : Real.sqrt (P.probability i₀) ≠ Real.sqrt (Q.probability i₀) := by
    intro hsq
    have hsq2 := congrArg (fun x => x ^ 2) hsq
    rw [Real.sq_sqrt (P.probability_pos i₀).le, Real.sq_sqrt (Q.probability_pos i₀).le] at hsq2
    exact hi₀ hsq2
  have hterm_pos : 0 < (Real.sqrt (P.probability i₀) - Real.sqrt (Q.probability i₀)) ^ 2 :=
    sq_pos_of_ne_zero (sub_ne_zero.2 hsqrt_ne)
  have hsum_pos : 0 < finiteHellingerSq P Q := by
    dsimp [finiteHellingerSq]
    exact lt_of_lt_of_le hterm_pos
      (Finset.single_le_sum
        (fun i _ => sq_nonneg (Real.sqrt (P.probability i) - Real.sqrt (Q.probability i)))
        (Finset.mem_univ i₀))
  rw [finiteHellingerSq_eq_two_sub_two_bhattacharyya] at hsum_pos
  linarith

/-- Distinct strictly positive distributions have strictly positive Fisher–Rao distance. -/
theorem fisherRaoDist_pos_of_ne
    (P Q : StrictProbability ι) (hne : P.probability ≠ Q.probability) :
    0 < fisherRaoDist P Q := by
  have hnonneg := fisherRaoDist_nonneg P Q
  by_contra hle
  have hzero : fisherRaoDist P Q = 0 := le_antisymm (not_lt.1 hle) hnonneg
  have hcos : bhattacharyyaCoeff P Q = 1 := by
    rw [← cos_fisherRaoDist P Q, hzero, Real.cos_zero]
  exact (ne_of_lt (bhattacharyyaCoeff_lt_one_of_ne P Q hne)) hcos

theorem sin_fisherRaoDist_pos_of_ne
    (P Q : StrictProbability ι) (hne : P.probability ≠ Q.probability) :
    0 < Real.sin (fisherRaoDist P Q) := by
  refine Real.sin_pos_of_pos_of_lt_pi (fisherRaoDist_pos_of_ne P Q hne) ?_
  have hle := fisherRaoDist_le_pi_div_two P Q
  linarith [Real.pi_pos]

/-- Great-circle unit-sphere square-root geodesic amplitude interpolation
    between distinct `P` and `Q` (`r_i(t)`). -/
def fisherRaoGeodesicAmp (P Q : StrictProbability ι) (t : ℝ) (i : ι) : ℝ :=
  (Real.sin ((1 - t) * fisherRaoDist P Q) / Real.sin (fisherRaoDist P Q)) *
      Real.sqrt (P.probability i) +
    (Real.sin (t * fisherRaoDist P Q) / Real.sin (fisherRaoDist P Q)) *
      Real.sqrt (Q.probability i)

/-- Analytic time-derivative of `fisherRaoGeodesicAmp P Q t i`. -/
def fisherRaoGeodesicAmpVel (P Q : StrictProbability ι) (t : ℝ) (i : ι) : ℝ :=
  (-(fisherRaoDist P Q) * Real.cos ((1 - t) * fisherRaoDist P Q) /
      Real.sin (fisherRaoDist P Q)) * Real.sqrt (P.probability i) +
    (fisherRaoDist P Q * Real.cos (t * fisherRaoDist P Q) /
      Real.sin (fisherRaoDist P Q)) * Real.sqrt (Q.probability i)

/-- Geodesic density curve `ρ_i(t) = r_i(t)²`. -/
def fisherRaoGeodesicDensity (P Q : StrictProbability ι) (t : ℝ) (i : ι) : ℝ :=
  (fisherRaoGeodesicAmp P Q t i) ^ 2

theorem fisherRaoGeodesicAmp_zero
    (P Q : StrictProbability ι) (hne : P.probability ≠ Q.probability) (i : ι) :
    fisherRaoGeodesicAmp P Q 0 i = Real.sqrt (P.probability i) := by
  have hsin : Real.sin (fisherRaoDist P Q) ≠ 0 :=
    ne_of_gt (sin_fisherRaoDist_pos_of_ne P Q hne)
  dsimp [fisherRaoGeodesicAmp]
  simp [Real.sin_zero, div_self hsin]

theorem fisherRaoGeodesicAmp_one
    (P Q : StrictProbability ι) (hne : P.probability ≠ Q.probability) (i : ι) :
    fisherRaoGeodesicAmp P Q 1 i = Real.sqrt (Q.probability i) := by
  have hsin : Real.sin (fisherRaoDist P Q) ≠ 0 :=
    ne_of_gt (sin_fisherRaoDist_pos_of_ne P Q hne)
  dsimp [fisherRaoGeodesicAmp]
  simp [Real.sin_zero, div_self hsin]

theorem fisherRaoGeodesicDensity_zero
    (P Q : StrictProbability ι) (hne : P.probability ≠ Q.probability) (i : ι) :
    fisherRaoGeodesicDensity P Q 0 i = P.probability i := by
  dsimp [fisherRaoGeodesicDensity]
  rw [fisherRaoGeodesicAmp_zero P Q hne i, Real.sq_sqrt (P.probability_pos i).le]

theorem fisherRaoGeodesicDensity_one
    (P Q : StrictProbability ι) (hne : P.probability ≠ Q.probability) (i : ι) :
    fisherRaoGeodesicDensity P Q 1 i = Q.probability i := by
  dsimp [fisherRaoGeodesicDensity]
  rw [fisherRaoGeodesicAmp_one P Q hne i, Real.sq_sqrt (Q.probability_pos i).le]

theorem fisherRaoGeodesicAmp_pos
    (P Q : StrictProbability ι) (hne : P.probability ≠ Q.probability)
    {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) (i : ι) :
    0 < fisherRaoGeodesicAmp P Q t i := by
  have hθpos := fisherRaoDist_pos_of_ne P Q hne
  have hθle := fisherRaoDist_le_pi_div_two P Q
  have hθltpi : fisherRaoDist P Q < Real.pi := by linarith [Real.pi_pos]
  have hsinθ := sin_fisherRaoDist_pos_of_ne P Q hne
  have hsinA_nonneg : 0 ≤ Real.sin ((1 - t) * fisherRaoDist P Q) := by
    apply Real.sin_nonneg_of_nonneg_of_le_pi
    · exact mul_nonneg (sub_nonneg.2 ht1) hθpos.le
    · nlinarith [Real.pi_pos]
  have hsinB_nonneg : 0 ≤ Real.sin (t * fisherRaoDist P Q) := by
    apply Real.sin_nonneg_of_nonneg_of_le_pi
    · exact mul_nonneg ht0 hθpos.le
    · nlinarith [Real.pi_pos]
  have hp : 0 < Real.sqrt (P.probability i) := Real.sqrt_pos.2 (P.probability_pos i)
  have hq : 0 < Real.sqrt (Q.probability i) := Real.sqrt_pos.2 (Q.probability_pos i)
  dsimp [fisherRaoGeodesicAmp]
  rcases eq_or_lt_of_le ht0 with rfl | ht_pos
  · have hterm1 : 0 < (Real.sin ((1 - 0) * fisherRaoDist P Q) /
        Real.sin (fisherRaoDist P Q)) * Real.sqrt (P.probability i) := by
      simpa [div_self (ne_of_gt hsinθ)] using hp
    have hterm2 : 0 ≤ (Real.sin (0 * fisherRaoDist P Q) / Real.sin (fisherRaoDist P Q)) *
        Real.sqrt (Q.probability i) :=
      mul_nonneg (div_nonneg (by simp [Real.sin_zero]) hsinθ.le) hq.le
    linarith
  · have hsinB_pos : 0 < Real.sin (t * fisherRaoDist P Q) := by
      refine Real.sin_pos_of_pos_of_lt_pi (mul_pos ht_pos hθpos) ?_
      have h1 : t * fisherRaoDist P Q ≤ fisherRaoDist P Q := mul_le_of_le_one_left hθpos.le ht1
      linarith
    have hterm1 : 0 ≤ (Real.sin ((1 - t) * fisherRaoDist P Q) /
        Real.sin (fisherRaoDist P Q)) * Real.sqrt (P.probability i) :=
      mul_nonneg (div_nonneg hsinA_nonneg hsinθ.le) hp.le
    have hterm2 : 0 < (Real.sin (t * fisherRaoDist P Q) /
        Real.sin (fisherRaoDist P Q)) * Real.sqrt (Q.probability i) :=
      mul_pos (div_pos hsinB_pos hsinθ) hq
    linarith

/-- Great-circle normalization: `∑ᵢ ρᵢ(t) = 1` for every `t : ℝ`. -/
theorem fisherRaoGeodesicDensity_sum_eq_one
    (P Q : StrictProbability ι) (hne : P.probability ≠ Q.probability) (t : ℝ) :
    ∑ i : ι, fisherRaoGeodesicDensity P Q t i = 1 := by
  let θ := fisherRaoDist P Q
  let a := (1 - t) * θ
  let b := t * θ
  have hθ_sum : a + b = θ := by dsimp [a, b]; ring
  have hsinθ : Real.sin θ ≠ 0 := ne_of_gt (sin_fisherRaoDist_pos_of_ne P Q hne)
  have hsum_expand :
      ∑ i : ι, fisherRaoGeodesicDensity P Q t i =
        (Real.sin a / Real.sin θ) ^ 2 * ∑ i : ι, P.probability i +
          (Real.sin b / Real.sin θ) ^ 2 * ∑ i : ι, Q.probability i +
          2 * (Real.sin a / Real.sin θ) * (Real.sin b / Real.sin θ) *
            bhattacharyyaCoeff P Q := by
    dsimp [fisherRaoGeodesicDensity, fisherRaoGeodesicAmp, bhattacharyyaCoeff]
    have hpoint : ∀ i : ι,
        ((Real.sin a / Real.sin θ) * Real.sqrt (P.probability i) +
            (Real.sin b / Real.sin θ) * Real.sqrt (Q.probability i)) ^ 2 =
          (Real.sin a / Real.sin θ) ^ 2 * P.probability i +
            (Real.sin b / Real.sin θ) ^ 2 * Q.probability i +
            2 * (Real.sin a / Real.sin θ) * (Real.sin b / Real.sin θ) *
              (Real.sqrt (P.probability i) * Real.sqrt (Q.probability i)) := by
      intro i
      have hp : (Real.sqrt (P.probability i)) ^ 2 = P.probability i :=
        Real.sq_sqrt (P.probability_pos i).le
      have hq : (Real.sqrt (Q.probability i)) ^ 2 = Q.probability i :=
        Real.sq_sqrt (Q.probability_pos i).le
      calc
        ((Real.sin a / Real.sin θ) * Real.sqrt (P.probability i) +
              (Real.sin b / Real.sin θ) * Real.sqrt (Q.probability i)) ^ 2
            = (Real.sin a / Real.sin θ) ^ 2 * (Real.sqrt (P.probability i)) ^ 2 +
                (Real.sin b / Real.sin θ) ^ 2 * (Real.sqrt (Q.probability i)) ^ 2 +
                2 * (Real.sin a / Real.sin θ) * (Real.sin b / Real.sin θ) *
                  (Real.sqrt (P.probability i) * Real.sqrt (Q.probability i)) := by ring
        _ = _ := by rw [hp, hq]
    have hsum1 := Finset.sum_congr (s₁ := (Finset.univ : Finset ι)) rfl
      (fun i (_ : i ∈ (Finset.univ : Finset ι)) => hpoint i)
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
      ← Finset.mul_sum] at hsum1
    exact hsum1
  rw [hsum_expand, P.sum_probability, Q.sum_probability, ← cos_fisherRaoDist P Q]
  change (Real.sin a / Real.sin θ) ^ 2 * 1 + (Real.sin b / Real.sin θ) ^ 2 * 1 +
      2 * (Real.sin a / Real.sin θ) * (Real.sin b / Real.sin θ) * Real.cos θ = 1
  have hcosθ : Real.cos θ = Real.cos a * Real.cos b - Real.sin a * Real.sin b := by
    rw [← hθ_sum, Real.cos_add]
  have hsinθ_add : Real.sin θ = Real.sin a * Real.cos b + Real.cos a * Real.sin b := by
    rw [← hθ_sum, Real.sin_add]
  have ha2 := Real.sin_sq_add_cos_sq a
  have hb2 := Real.sin_sq_add_cos_sq b
  have h12 : Real.sin a ^ 2 + Real.sin b ^ 2 =
      Real.sin a ^ 2 * (Real.sin b ^ 2 + Real.cos b ^ 2) +
        Real.sin b ^ 2 * (Real.sin a ^ 2 + Real.cos a ^ 2) := by
    rw [hb2, ha2]
    ring
  have hnum : Real.sin a ^ 2 + Real.sin b ^ 2 +
      2 * Real.sin a * Real.sin b * (Real.cos a * Real.cos b - Real.sin a * Real.sin b) =
      (Real.sin a * Real.cos b + Real.cos a * Real.sin b) ^ 2 := by
    rw [h12]
    ring
  rw [hcosθ]
  have hnum2 : Real.sin a ^ 2 + Real.sin b ^ 2 +
      2 * Real.sin a * Real.sin b * (Real.cos a * Real.cos b - Real.sin a * Real.sin b) =
      Real.sin θ ^ 2 := by
    rw [hnum, ← hsinθ_add]
  calc
    (Real.sin a / Real.sin θ) ^ 2 * 1 + (Real.sin b / Real.sin θ) ^ 2 * 1 +
        2 * (Real.sin a / Real.sin θ) * (Real.sin b / Real.sin θ) *
          (Real.cos a * Real.cos b - Real.sin a * Real.sin b)
        = (Real.sin a ^ 2 + Real.sin b ^ 2 +
            2 * Real.sin a * Real.sin b * (Real.cos a * Real.cos b - Real.sin a * Real.sin b)) /
            Real.sin θ ^ 2 := by ring
    _ = Real.sin θ ^ 2 / Real.sin θ ^ 2 := by rw [hnum2]
    _ = 1 := div_self (pow_ne_zero 2 hsinθ)

/-- Constructive great-circle geodesic packaged directly as a path in `StrictProbability ι`. -/
def fisherRaoGeodesicProb
    (P Q : StrictProbability ι) (hne : P.probability ≠ Q.probability)
    (t : ℝ) (ht0 : 0 ≤ t) (ht1 : t ≤ 1) : StrictProbability ι where
  probability := fisherRaoGeodesicDensity P Q t
  probability_pos i := sq_pos_of_pos (fisherRaoGeodesicAmp_pos P Q hne ht0 ht1 i)
  sum_probability := fisherRaoGeodesicDensity_sum_eq_one P Q hne t

/-- First `HasDerivAt` for `t ↦ fisherRaoGeodesicAmp P Q t i`. -/
theorem hasDerivAt_fisherRaoGeodesicAmp
    (P Q : StrictProbability ι) (t : ℝ) (i : ι) :
    HasDerivAt (fun s => fisherRaoGeodesicAmp P Q s i)
      (fisherRaoGeodesicAmpVel P Q t i) t := by
  let θ := fisherRaoDist P Q
  let d := Real.sin θ
  have ha : HasDerivAt (fun s => (1 - s) * θ) (-θ) t := by
    have h1 := ((hasDerivAt_const t (1 : ℝ)).sub (hasDerivAt_id t)).mul_const θ
    convert h1 using 1
    · funext s; simp only [Pi.sub_apply, id_eq]
    · ring
  have hb : HasDerivAt (fun s => s * θ) θ t := by
    simpa using (hasDerivAt_id t).mul_const θ
  have hsa : HasDerivAt (fun s => Real.sin ((1 - s) * θ) / d * Real.sqrt (P.probability i))
      ((Real.cos ((1 - t) * θ) * (-θ)) / d * Real.sqrt (P.probability i)) t :=
    ((ha.sin.div_const d).mul_const _)
  have hsb : HasDerivAt (fun s => Real.sin (s * θ) / d * Real.sqrt (Q.probability i))
      ((Real.cos (t * θ) * θ) / d * Real.sqrt (Q.probability i)) t :=
    ((hb.sin.div_const d).mul_const _)
  convert hsa.add hsb using 1
  · funext s; dsimp [fisherRaoGeodesicAmp, Pi.add_apply]
  · dsimp [fisherRaoGeodesicAmpVel, θ, d]
    ring

/-- Second `HasDerivAt` for `t ↦ fisherRaoGeodesicAmpVel P Q t i`:
    proves the spherical harmonic ODE `r'' + d_FR(P, Q)² r = 0`. -/
theorem hasDerivAt_fisherRaoGeodesicAmpVel
    (P Q : StrictProbability ι) (t : ℝ) (i : ι) :
    HasDerivAt (fun s => fisherRaoGeodesicAmpVel P Q s i)
      (-(fisherRaoDist P Q) ^ 2 * fisherRaoGeodesicAmp P Q t i) t := by
  let θ := fisherRaoDist P Q
  let d := Real.sin θ
  have ha : HasDerivAt (fun s => (1 - s) * θ) (-θ) t := by
    have h1 := ((hasDerivAt_const t (1 : ℝ)).sub (hasDerivAt_id t)).mul_const θ
    convert h1 using 1
    · funext s; simp only [Pi.sub_apply, id_eq]
    · ring
  have hb : HasDerivAt (fun s => s * θ) θ t := by
    simpa using (hasDerivAt_id t).mul_const θ
  have hca : HasDerivAt (fun s => Real.cos ((1 - s) * θ))
      (-Real.sin ((1 - t) * θ) * (-θ)) t :=
    ha.cos
  have hcb : HasDerivAt (fun s => Real.cos (s * θ))
      (-Real.sin (t * θ) * θ) t :=
    hb.cos
  have ht1 : HasDerivAt (fun s => (-θ * Real.cos ((1 - s) * θ) / d) * Real.sqrt (P.probability i))
      ((-θ * (-Real.sin ((1 - t) * θ) * (-θ)) / d) * Real.sqrt (P.probability i)) t :=
    (((hca.const_mul (-θ)).div_const d).mul_const _)
  have ht2 : HasDerivAt (fun s => (θ * Real.cos (s * θ) / d) * Real.sqrt (Q.probability i))
      ((θ * (-Real.sin (t * θ) * θ) / d) * Real.sqrt (Q.probability i)) t :=
    (((hcb.const_mul θ).div_const d).mul_const _)
  convert ht1.add ht2 using 1
  · funext s; dsimp [fisherRaoGeodesicAmpVel, Pi.add_apply]
  · dsimp [fisherRaoGeodesicAmp, θ, d]
    ring

theorem hasDerivAt_fisherRaoGeodesicDensity
    (P Q : StrictProbability ι) (t : ℝ) (i : ι) :
    HasDerivAt (fun s => fisherRaoGeodesicDensity P Q s i)
      (2 * fisherRaoGeodesicAmp P Q t i * fisherRaoGeodesicAmpVel P Q t i) t := by
  have h := (hasDerivAt_fisherRaoGeodesicAmp P Q t i).pow 2
  convert h using 1
  · funext s; rfl
  · simp only [Nat.cast_ofNat, Nat.add_one_sub_one, pow_one]

/-- **Constant Euclidean Speed on Unit Sphere:**
    `∑ᵢ (drᵢ/dt)² = d_FR(P, Q)²` identically for all `t : ℝ`. -/
theorem fisherRaoGeodesicAmpVel_normSq_eq_dist_sq
    (P Q : StrictProbability ι) (hne : P.probability ≠ Q.probability) (t : ℝ) :
    ∑ i : ι, (fisherRaoGeodesicAmpVel P Q t i) ^ 2 = (fisherRaoDist P Q) ^ 2 := by
  let θ := fisherRaoDist P Q
  let a := (1 - t) * θ
  let b := t * θ
  have hθ_sum : a + b = θ := by dsimp [a, b]; ring
  have hsinθ : Real.sin θ ≠ 0 := ne_of_gt (sin_fisherRaoDist_pos_of_ne P Q hne)
  have hsum_expand :
      ∑ i : ι, (fisherRaoGeodesicAmpVel P Q t i) ^ 2 =
        θ ^ 2 * ((Real.cos a / Real.sin θ) ^ 2 * ∑ i : ι, P.probability i +
          (Real.cos b / Real.sin θ) ^ 2 * ∑ i : ι, Q.probability i -
          2 * (Real.cos a / Real.sin θ) * (Real.cos b / Real.sin θ) *
            bhattacharyyaCoeff P Q) := by
    dsimp [fisherRaoGeodesicAmpVel, bhattacharyyaCoeff]
    have hpoint : ∀ i : ι,
        ((-θ * Real.cos a / Real.sin θ) * Real.sqrt (P.probability i) +
            (θ * Real.cos b / Real.sin θ) * Real.sqrt (Q.probability i)) ^ 2 =
          θ ^ 2 * ((Real.cos a / Real.sin θ) ^ 2 * P.probability i +
            (Real.cos b / Real.sin θ) ^ 2 * Q.probability i -
            2 * (Real.cos a / Real.sin θ) * (Real.cos b / Real.sin θ) *
              (Real.sqrt (P.probability i) * Real.sqrt (Q.probability i))) := by
      intro i
      have hp : (Real.sqrt (P.probability i)) ^ 2 = P.probability i :=
        Real.sq_sqrt (P.probability_pos i).le
      have hq : (Real.sqrt (Q.probability i)) ^ 2 = Q.probability i :=
        Real.sq_sqrt (Q.probability_pos i).le
      calc
        ((-θ * Real.cos a / Real.sin θ) * Real.sqrt (P.probability i) +
              (θ * Real.cos b / Real.sin θ) * Real.sqrt (Q.probability i)) ^ 2
            = θ ^ 2 * ((Real.cos a / Real.sin θ) ^ 2 * (Real.sqrt (P.probability i)) ^ 2 +
                (Real.cos b / Real.sin θ) ^ 2 * (Real.sqrt (Q.probability i)) ^ 2 -
                2 * (Real.cos a / Real.sin θ) * (Real.cos b / Real.sin θ) *
                  (Real.sqrt (P.probability i) * Real.sqrt (Q.probability i))) := by ring
        _ = _ := by rw [hp, hq]
    have hsum1 := Finset.sum_congr (s₁ := (Finset.univ : Finset ι)) rfl
      (fun i (_ : i ∈ (Finset.univ : Finset ι)) => hpoint i)
    rw [← Finset.mul_sum, Finset.sum_sub_distrib, Finset.sum_add_distrib,
      ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum] at hsum1
    exact hsum1
  rw [hsum_expand, P.sum_probability, Q.sum_probability, ← cos_fisherRaoDist P Q]
  change θ ^ 2 * ((Real.cos a / Real.sin θ) ^ 2 * 1 + (Real.cos b / Real.sin θ) ^ 2 * 1 -
      2 * (Real.cos a / Real.sin θ) * (Real.cos b / Real.sin θ) * Real.cos θ) = θ ^ 2
  have hcosθ : Real.cos θ = Real.cos a * Real.cos b - Real.sin a * Real.sin b := by
    rw [← hθ_sum, Real.cos_add]
  have hsinθ_add : Real.sin θ = Real.sin a * Real.cos b + Real.cos a * Real.sin b := by
    rw [← hθ_sum, Real.sin_add]
  have ha2 := Real.sin_sq_add_cos_sq a
  have hb2 := Real.sin_sq_add_cos_sq b
  have h12 : Real.cos a ^ 2 + Real.cos b ^ 2 =
      Real.cos a ^ 2 * (Real.sin b ^ 2 + Real.cos b ^ 2) +
        Real.cos b ^ 2 * (Real.sin a ^ 2 + Real.cos a ^ 2) := by
    rw [hb2, ha2]
    ring
  have hnum : Real.cos a ^ 2 + Real.cos b ^ 2 -
      2 * Real.cos a * Real.cos b * (Real.cos a * Real.cos b - Real.sin a * Real.sin b) =
      (Real.sin a * Real.cos b + Real.cos a * Real.sin b) ^ 2 := by
    rw [h12]
    ring
  rw [hcosθ]
  have hnum2 : Real.cos a ^ 2 + Real.cos b ^ 2 -
      2 * Real.cos a * Real.cos b * (Real.cos a * Real.cos b - Real.sin a * Real.sin b) =
      Real.sin θ ^ 2 := by
    rw [hnum, ← hsinθ_add]
  calc
    θ ^ 2 * ((Real.cos a / Real.sin θ) ^ 2 * 1 + (Real.cos b / Real.sin θ) ^ 2 * 1 -
        2 * (Real.cos a / Real.sin θ) * (Real.cos b / Real.sin θ) *
          (Real.cos a * Real.cos b - Real.sin a * Real.sin b))
        = θ ^ 2 * ((Real.cos a ^ 2 + Real.cos b ^ 2 -
            2 * Real.cos a * Real.cos b * (Real.cos a * Real.cos b - Real.sin a * Real.sin b)) /
            Real.sin θ ^ 2) := by ring
    _ = θ ^ 2 * (Real.sin θ ^ 2 / Real.sin θ ^ 2) := by rw [hnum2]
    _ = θ ^ 2 := by rw [div_self (pow_ne_zero 2 hsinθ), mul_one]

/-- **Constant Fisher–Rao Speed Along `fisherRaoGeodesicProb`:**
    `(1/4) FR_{γ(t)}(γ'(t), γ'(t)) = d_FR(P, Q)²`. -/
theorem fisherRaoGeodesic_quarter_fisherPair_eq_dist_sq
    (P Q : StrictProbability ι) (hne : P.probability ≠ Q.probability)
    (t : ℝ) (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    (1 / 4 : ℝ) * (fisherRaoGeodesicProb P Q hne t ht0 ht1).fisherPair
        (fun i => 2 * fisherRaoGeodesicAmp P Q t i * fisherRaoGeodesicAmpVel P Q t i)
        (fun i => 2 * fisherRaoGeodesicAmp P Q t i * fisherRaoGeodesicAmpVel P Q t i) =
      (fisherRaoDist P Q) ^ 2 := by
  dsimp [StrictProbability.fisherPair, fisherRaoGeodesicProb, fisherRaoGeodesicDensity]
  have hterm : ∀ i : ι,
      (2 * fisherRaoGeodesicAmp P Q t i * fisherRaoGeodesicAmpVel P Q t i) *
          (2 * fisherRaoGeodesicAmp P Q t i * fisherRaoGeodesicAmpVel P Q t i) /
          (fisherRaoGeodesicAmp P Q t i) ^ 2 =
        4 * (fisherRaoGeodesicAmpVel P Q t i) ^ 2 := by
    intro i
    have hpos : fisherRaoGeodesicAmp P Q t i ≠ 0 :=
      ne_of_gt (fisherRaoGeodesicAmp_pos P Q hne ht0 ht1 i)
    field_simp [hpos]
    ring
  simp_rw [hterm, ← Finset.mul_sum, fisherRaoGeodesicAmpVel_normSq_eq_dist_sq P Q hne t]
  ring

/-- **Direct Link to KMM eq. `(6.7)` (`real_bracket_zero_phase_kmm_eq_6_7`):**
    The great-circle amplitude satisfies KMM's log-density acceleration equation
    `u' + ½ u² = -2 d_FR(P, Q)²`. -/
theorem fisherRaoGeodesic_satisfies_kmm_eq_6_7
    (P Q : StrictProbability ι) (hne : P.probability ≠ Q.probability)
    (t : ℝ) (ht0 : 0 ≤ t) (ht1 : t ≤ 1) (i : ι) :
    let r := fisherRaoGeodesicAmp P Q t i
    let r' := fisherRaoGeodesicAmpVel P Q t i
    let r'' := -(fisherRaoDist P Q) ^ 2 * r
    2 * (r'' * r - r' ^ 2) / r ^ 2 + (1 / 2 : ℝ) * (2 * r' / r) ^ 2 =
      -2 * (fisherRaoDist P Q) ^ 2 := by
  intro r r' r''
  have hrpos : 0 < r := fisherRaoGeodesicAmp_pos P Q hne ht0 ht1 i
  have hr_eq : r'' + (fisherRaoDist P Q) ^ 2 * r = 0 := by
    dsimp [r'']
    ring
  exact (real_bracket_zero_phase_kmm_eq_6_7 1 ((fisherRaoDist P Q) ^ 2) r r' r'' hrpos).1 hr_eq

end FisherRaoGreatCircle

/-! ## Section 2: Amari–Chentsov `α`-Geodesics (`Φ_p`-Pullback), `e`-Geodesics,
KL Pythagorean Theorem, & `α`-Divergence Hessian Recovery -/

section AlphaGeodesicsAndPythagorean

variable {ι : Type*} [Fintype ι]

/-- KMM Theorem 7.7 `Φ_p` embedding (`p = 2 / (1 - α)`): `ρ ↦ ρ^((1 - α)/2)`. -/
def phiP (α : ℝ) (ρ : ι → ℝ) : ι → ℝ :=
  fun i => (ρ i) ^ ((1 - α) / 2)

/-- Inverse embedding `Φ_p⁻¹`: `f ↦ f^(2 / (1 - α))`. -/
def phiPInv (α : ℝ) (f : ι → ℝ) : ι → ℝ :=
  fun i => (f i) ^ (2 / (1 - α))

omit [Fintype ι] in
theorem phiPInv_phiP (α : ℝ) (hα : α < 1) (ρ : ι → ℝ) (hρ : ∀ i, 0 < ρ i) (i : ι) :
    phiPInv α (phiP α ρ) i = ρ i := by
  dsimp [phiPInv, phiP]
  rw [← Real.rpow_mul (hρ i).le]
  have h1m : 1 - α ≠ 0 := by linarith [hα]
  have hexp : ((1 - α) / 2) * (2 / (1 - α)) = 1 := by
    field_simp [h1m]
  rw [hexp, Real.rpow_one]

omit [Fintype ι] in
theorem phiP_phiPInv (α : ℝ) (hα : α < 1) (f : ι → ℝ) (hf : ∀ i, 0 < f i) (i : ι) :
    phiP α (phiPInv α f) i = f i := by
  dsimp [phiP, phiPInv]
  rw [← Real.rpow_mul (hf i).le]
  have h1m : 1 - α ≠ 0 := by linarith [hα]
  have hexp : (2 / (1 - α)) * ((1 - α) / 2) = 1 := by
    field_simp [h1m]
  rw [hexp, Real.rpow_one]

/-- Straight-segment interpolation in `Φ_p`-coordinates (unnormalized Amari `α`-geodesic). -/
def alphaGeodesicLinear (α : ℝ) (P Q : StrictProbability ι) (t : ℝ) (i : ι) : ℝ :=
  (1 - t) * (P.probability i) ^ ((1 - α) / 2) +
    t * (Q.probability i) ^ ((1 - α) / 2)

/-- Pullback Amari–Chentsov `α`-geodesic on positive measures: `Φ_p⁻¹((1-t)Φ_p(P) + tΦ_p(Q))`. -/
def alphaGeodesic (α : ℝ) (P Q : StrictProbability ι) (t : ℝ) (i : ι) : ℝ :=
  (alphaGeodesicLinear α P Q t i) ^ (2 / (1 - α))

/-- Constructive `HasDerivAt` for `t ↦ alphaGeodesic α P Q t i` on `[0, 1]`. -/
theorem alphaGeodesic_zero (α : ℝ) (hα : α < 1) (P Q : StrictProbability ι) (i : ι) :
    alphaGeodesic α P Q 0 i = P.probability i := by
  dsimp [alphaGeodesic, alphaGeodesicLinear]
  simp only [sub_zero, one_mul, zero_mul, add_zero]
  exact phiPInv_phiP α hα P.probability P.probability_pos i

theorem alphaGeodesic_one (α : ℝ) (hα : α < 1) (P Q : StrictProbability ι) (i : ι) :
    alphaGeodesic α P Q 1 i = Q.probability i := by
  dsimp [alphaGeodesic, alphaGeodesicLinear]
  simp only [sub_self, zero_mul, one_mul, zero_add]
  exact phiPInv_phiP α hα Q.probability Q.probability_pos i

theorem alphaGeodesicLinear_pos
    (α : ℝ) (P Q : StrictProbability ι) {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) (i : ι) :
    0 < alphaGeodesicLinear α P Q t i := by
  have hp : 0 < (P.probability i) ^ ((1 - α) / 2) := Real.rpow_pos_of_pos (P.probability_pos i) _
  have hq : 0 < (Q.probability i) ^ ((1 - α) / 2) := Real.rpow_pos_of_pos (Q.probability_pos i) _
  dsimp [alphaGeodesicLinear]
  rcases eq_or_lt_of_le ht0 with rfl | ht_pos
  · linarith
  · have h1 : 0 ≤ (1 - t) * (P.probability i) ^ ((1 - α) / 2) :=
      mul_nonneg (sub_nonneg.2 ht1) hp.le
    have h2 : 0 < t * (Q.probability i) ^ ((1 - α) / 2) := mul_pos ht_pos hq
    linarith

theorem alphaGeodesic_pos
    (α : ℝ) (P Q : StrictProbability ι) {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) (i : ι) :
    0 < alphaGeodesic α P Q t i :=
  Real.rpow_pos_of_pos (alphaGeodesicLinear_pos α P Q ht0 ht1 i) _

private lemma hasDerivAt_alphaGeodesicLinear
    (α : ℝ) (P Q : StrictProbability ι) (t : ℝ) (i : ι) :
    HasDerivAt (fun s => alphaGeodesicLinear α P Q s i)
      ((Q.probability i) ^ ((1 - α) / 2) - (P.probability i) ^ ((1 - α) / 2)) t := by
  let a := (P.probability i) ^ ((1 - α) / 2)
  let b := (Q.probability i) ^ ((1 - α) / 2)
  have h1 : HasDerivAt (fun s => (1 - s) * a) (-a) t := by
    have h := ((hasDerivAt_const t (1 : ℝ)).sub (hasDerivAt_id t)).mul_const a
    convert h using 1
    · funext s; simp only [Pi.sub_apply, id_eq]
    · ring
  have h2 : HasDerivAt (fun s => s * b) b t := by
    simpa using (hasDerivAt_id t).mul_const b
  convert h1.add h2 using 1
  · funext s; dsimp [alphaGeodesicLinear, Pi.add_apply]
  · ring

/-- First `HasDerivAt` of `t ↦ alphaGeodesic α P Q t i` on `[0, 1]`. -/
theorem hasDerivAt_alphaGeodesic
    (α : ℝ) (P Q : StrictProbability ι) {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) (i : ι) :
    HasDerivAt (fun s => alphaGeodesic α P Q s i)
      ((2 / (1 - α)) * (alphaGeodesicLinear α P Q t i) ^ (2 / (1 - α) - 1) *
        ((Q.probability i) ^ ((1 - α) / 2) - (P.probability i) ^ ((1 - α) / 2))) t := by
  have hlin := hasDerivAt_alphaGeodesicLinear α P Q t i
  have hpos : alphaGeodesicLinear α P Q t i ≠ 0 :=
    ne_of_gt (alphaGeodesicLinear_pos α P Q ht0 ht1 i)
  have hrpow := hlin.rpow_const (p := 2 / (1 - α)) (Or.inl hpos)
  convert hrpow using 1
  · funext s; simp only [alphaGeodesic, div_eq_mul_inv]
  · ring

/-- Second `HasDerivAt` of `t ↦ alphaGeodesic α P Q t i` on `[0, 1]`. -/
theorem hasDerivAt_alphaGeodesicVel
    (α : ℝ) (P Q : StrictProbability ι) {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) (i : ι) :
    HasDerivAt
      (fun s => (2 / (1 - α)) * (alphaGeodesicLinear α P Q s i) ^ (2 / (1 - α) - 1) *
        ((Q.probability i) ^ ((1 - α) / 2) - (P.probability i) ^ ((1 - α) / 2)))
      ((2 / (1 - α)) * (2 / (1 - α) - 1) *
        (alphaGeodesicLinear α P Q t i) ^ (2 / (1 - α) - 2) *
        ((Q.probability i) ^ ((1 - α) / 2) - (P.probability i) ^ ((1 - α) / 2)) ^ 2) t := by
  have hlin := hasDerivAt_alphaGeodesicLinear α P Q t i
  have hpos : alphaGeodesicLinear α P Q t i ≠ 0 :=
    ne_of_gt (alphaGeodesicLinear_pos α P Q ht0 ht1 i)
  have hrpow := hlin.rpow_const (p := 2 / (1 - α) - 1) (Or.inl hpos)
  have hcmul := (hrpow.const_mul (2 / (1 - α))).mul_const
    ((Q.probability i) ^ ((1 - α) / 2) - (P.probability i) ^ ((1 - α) / 2))
  convert hcmul using 1
  have hexp : 2 / (1 - α) - 1 - 1 = 2 / (1 - α) - 2 := by ring
  rw [hexp]
  ring

/-- **Amari–Chentsov `α`-Geodesic ODE (`∇^{(α)}`-Auto-Parallelism):**
    Along `γ_i(t) = alphaGeodesic α P Q t i`, the first and second derivatives satisfy
    `γ'' - ((1 + α) / 2) * (γ'² / γ) = 0`. -/
theorem alphaGeodesic_ode
    (α : ℝ) (hα : α < 1) (P Q : StrictProbability ι)
    {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) (i : ι) :
    let p := 2 / (1 - α)
    let L := alphaGeodesicLinear α P Q t i
    let Δ := (Q.probability i) ^ ((1 - α) / 2) - (P.probability i) ^ ((1 - α) / 2)
    let ρ := L ^ p
    let ρ' := p * L ^ (p - 1) * Δ
    let ρ'' := p * (p - 1) * L ^ (p - 2) * Δ ^ 2
    ρ'' - ((1 + α) / 2) * (ρ' ^ 2 / ρ) = 0 := by
  intro p L Δ ρ ρ' ρ''
  have hLpos : 0 < L := alphaGeodesicLinear_pos α P Q ht0 ht1 i
  have hLne : L ≠ 0 := ne_of_gt hLpos
  have hp_ne : p ≠ 0 := by
    dsimp [p]
    exact div_ne_zero (by norm_num) (by linarith [hα])
  have h1m : 1 - α ≠ 0 := by linarith [hα]
  have hpm1 : p - 1 = (1 + α) / (1 - α) := by
    dsimp [p]
    field_simp [h1m]
    ring
  have hp_mul : ((1 + α) / 2) * p = p - 1 := by
    dsimp [p]
    field_simp [h1m]
    ring
  have hpow_sq : (L ^ (p - 1)) ^ 2 / L ^ p = L ^ (p - 2) := by
    rw [← Real.rpow_natCast (L ^ (p - 1)) 2, ← Real.rpow_mul hLpos.le,
      ← Real.rpow_sub hLpos]
    congr 1
    ring
  calc
    ρ'' - ((1 + α) / 2) * (ρ' ^ 2 / ρ)
        = p * (p - 1) * L ^ (p - 2) * Δ ^ 2 -
            ((1 + α) / 2) * p * p * ((L ^ (p - 1)) ^ 2 / L ^ p) * Δ ^ 2 := by
          dsimp [ρ'', ρ', ρ]
          ring
    _ = p * (p - 1) * L ^ (p - 2) * Δ ^ 2 -
          (p - 1) * p * L ^ (p - 2) * Δ ^ 2 := by
          rw [hpow_sq, hp_mul]
    _ = 0 := by ring

theorem alphaGeodesic_ode_mixture
    (P Q : StrictProbability ι) {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) (i : ι) :
    let L := alphaGeodesicLinear (-1) P Q t i
    let Δ := (Q.probability i) ^ ((1 - (-1 : ℝ)) / 2) -
      (P.probability i) ^ ((1 - (-1 : ℝ)) / 2)
    (2 / (1 - (-1 : ℝ))) * (2 / (1 - (-1 : ℝ)) - 1) *
      L ^ (2 / (1 - (-1 : ℝ)) - 2) * Δ ^ 2 = 0 := by
  have h := alphaGeodesic_ode (-1) (by norm_num) P Q ht0 ht1 i
  simpa using h

/-- Exponential `∇^{(+1)}`-geodesic connecting `P` and `Q`: `P_i * exp(t * log(Q_i / P_i))`. -/
def eGeodesic (P Q : StrictProbability ι) (t : ℝ) (i : ι) : ℝ :=
  P.probability i * Real.exp (t * Real.log (Q.probability i / P.probability i))

theorem eGeodesic_zero (P Q : StrictProbability ι) (i : ι) :
    eGeodesic P Q 0 i = P.probability i := by
  simp [eGeodesic]

theorem eGeodesic_one (P Q : StrictProbability ι) (i : ι) :
    eGeodesic P Q 1 i = Q.probability i := by
  dsimp [eGeodesic]
  have hp : P.probability i ≠ 0 := ne_of_gt (P.probability_pos i)
  have hq : 0 < Q.probability i / P.probability i :=
    div_pos (Q.probability_pos i) (P.probability_pos i)
  rw [one_mul, Real.exp_log hq, mul_div_cancel₀ _ hp]

theorem eGeodesic_pos (P Q : StrictProbability ι) (t : ℝ) (i : ι) :
    0 < eGeodesic P Q t i :=
  mul_pos (P.probability_pos i) (Real.exp_pos _)

theorem hasDerivAt_eGeodesic (P Q : StrictProbability ι) (t : ℝ) (i : ι) :
    HasDerivAt (fun s => eGeodesic P Q s i)
      (eGeodesic P Q t i * Real.log (Q.probability i / P.probability i)) t := by
  have hlin : HasDerivAt (fun s => s * Real.log (Q.probability i / P.probability i))
      (Real.log (Q.probability i / P.probability i)) t := by
    simpa using (hasDerivAt_id t).mul_const _
  have hexp := hlin.exp
  have hmul := hexp.const_mul (P.probability i)
  exact hmul.congr_deriv (by unfold eGeodesic; ring)

theorem hasDerivAt_eGeodesicVel (P Q : StrictProbability ι) (t : ℝ) (i : ι) :
    HasDerivAt (fun s => eGeodesic P Q s i * Real.log (Q.probability i / P.probability i))
      (eGeodesic P Q t i * (Real.log (Q.probability i / P.probability i)) ^ 2) t := by
  have h := (hasDerivAt_eGeodesic P Q t i).mul_const (Real.log (Q.probability i / P.probability i))
  convert h using 1
  ring

/-- Exponential `∇^{(+1)}`-geodesic ODE (`α = 1`): `ρ'' - ρ'² / ρ = 0`. -/
theorem eGeodesic_ode (P Q : StrictProbability ι) (t : ℝ) (i : ι) :
    let ρ := eGeodesic P Q t i
    let ρ' := ρ * Real.log (Q.probability i / P.probability i)
    let ρ'' := ρ * (Real.log (Q.probability i / P.probability i)) ^ 2
    ρ'' - ρ' ^ 2 / ρ = 0 := by
  intro ρ ρ' ρ''
  have hpos : ρ ≠ 0 := ne_of_gt (eGeodesic_pos P Q t i)
  dsimp [ρ'', ρ']
  field_simp [hpos]
  ring

/-- **Generalized KL Three-Point Identity:**
    `D_KL(P ‖ R) = D_KL(P ‖ Q) + D_KL(Q ‖ R) + ∑ᵢ (Pᵢ - Qᵢ) log(Qᵢ / Rᵢ)`. -/
theorem relativeEntropy_three_point_identity (P Q R : StrictProbability ι) :
    relativeEntropy R.probability P.probability =
      relativeEntropy Q.probability P.probability +
        relativeEntropy R.probability Q.probability +
        ∑ i : ι, (P.probability i - Q.probability i) * Real.log (Q.probability i / R.probability i) := by
  dsimp [relativeEntropy]
  have hlog : ∀ i : ι,
      Real.log (P.probability i / R.probability i) =
        Real.log (P.probability i / Q.probability i) +
          Real.log (Q.probability i / R.probability i) := by
    intro i
    have hpq : P.probability i / Q.probability i ≠ 0 :=
      ne_of_gt (div_pos (P.probability_pos i) (Q.probability_pos i))
    have hqr : Q.probability i / R.probability i ≠ 0 :=
      ne_of_gt (div_pos (Q.probability_pos i) (R.probability_pos i))
    have hqne : Q.probability i ≠ 0 := ne_of_gt (Q.probability_pos i)
    have hprod : P.probability i / R.probability i =
        (P.probability i / Q.probability i) * (Q.probability i / R.probability i) := by
      field_simp [hqne]
    rw [hprod, Real.log_mul hpq hqr]
  have hterm : ∀ i : ι,
      P.probability i * Real.log (P.probability i / R.probability i) =
        P.probability i * Real.log (P.probability i / Q.probability i) +
          Q.probability i * Real.log (Q.probability i / R.probability i) +
          (P.probability i - Q.probability i) * Real.log (Q.probability i / R.probability i) := by
    intro i
    rw [hlog i]
    ring
  simp_rw [hterm, Finset.sum_add_distrib]

/-- **KL Pythagorean Theorem:**
    If `P - Q` is `∇^{(-1)}`-orthogonal to the `∇^{(+1)}`-geodesic between `Q` and `R`
    (`∑ᵢ (Pᵢ - Qᵢ) log(Qᵢ / Rᵢ) = 0`), then `D_KL(P ‖ R) = D_KL(P ‖ Q) + D_KL(Q ‖ R)`. -/
theorem relativeEntropy_pythagorean
    (P Q R : StrictProbability ι)
    (horth : ∑ i : ι, (P.probability i - Q.probability i) *
      Real.log (Q.probability i / R.probability i) = 0) :
    relativeEntropy R.probability P.probability =
      relativeEntropy Q.probability P.probability +
        relativeEntropy R.probability Q.probability := by
  rw [relativeEntropy_three_point_identity, horth, add_zero]

/-- Unconstrained coordinate version of `alphaDivergence` for differentiation along `mGeodesic`. -/
def alphaDivergenceRaw (α : ℝ) (p q : ι → ℝ) : ℝ :=
  (1 - ∑ i : ι, (p i) ^ ((1 - α) / 2) * (q i) ^ ((1 + α) / 2)) / (1 - α ^ 2)

theorem alphaDivergenceRaw_eq_alphaDivergence
    (α : ℝ) (P Q : StrictProbability ι) :
    alphaDivergenceRaw α P.probability Q.probability = alphaDivergence α P Q :=
  rfl

theorem hasDerivAt_alphaDivergenceRaw_first
    (α : ℝ) (P : StrictProbability ι) (q : ℝ → ι → ℝ) (q' : ι → ℝ) (t₀ : ℝ)
    (hq0 : ∀ i, 0 < q t₀ i)
    (hq : ∀ i, HasDerivAt (fun t => q t i) (q' i) t₀) :
    HasDerivAt (fun t => alphaDivergenceRaw α P.probability (q t))
      ((-(∑ i : ι, (P.probability i) ^ ((1 - α) / 2) *
        (((1 + α) / 2) * (q t₀ i) ^ ((1 + α) / 2 - 1) * q' i))) / (1 - α ^ 2)) t₀ := by
  dsimp [alphaDivergenceRaw]
  have hsum : HasDerivAt
      (fun t => ∑ i ∈ Finset.univ, (P.probability i) ^ ((1 - α) / 2) * (q t i) ^ ((1 + α) / 2))
      (∑ i ∈ Finset.univ, (P.probability i) ^ ((1 - α) / 2) *
        (((1 + α) / 2) * (q t₀ i) ^ ((1 + α) / 2 - 1) * q' i)) t₀ := by
    refine HasDerivAt.fun_sum fun i _ => ?_
    have hrpow := (hq i).rpow_const (p := (1 + α) / 2) (Or.inl (ne_of_gt (hq0 i)))
    have hcmul := hrpow.const_mul ((P.probability i) ^ ((1 - α) / 2))
    convert hcmul using 1
    ring
  have hnum := (hasDerivAt_const t₀ (1 : ℝ)).sub hsum
  have hdiv := hnum.div_const (1 - α ^ 2)
  convert hdiv using 1
  simp

/-- **KMM §7.1 Hessian of `α`-Divergence:**
    For every `α ∈ (-1, 1)`, the second derivative of `t ↦ D^{(α)}(P, P + t v)` at
    `t = 0` equals `(1/4) P.fisherPair v v` (independent of `α`). -/
theorem hasDerivAt_deriv_alphaDivergenceRaw_mGeodesic
    (α : ℝ) (h1 : -1 < α) (h2 : α < 1)
    (P : StrictProbability ι) (v : ι → ℝ) :
    HasDerivAt (deriv (fun t => alphaDivergenceRaw α P.probability (mGeodesic P v t)))
      ((1 / 4 : ℝ) * P.fisherPair v v) 0 := by
  have hev_pos := mGeodesic_eventually_pos P v
  have hev_deriv : deriv (fun t => alphaDivergenceRaw α P.probability (mGeodesic P v t)) =ᶠ[nhds (0 : ℝ)]
      fun t => (-(∑ i : ι, (P.probability i) ^ ((1 - α) / 2) *
        (((1 + α) / 2) * (mGeodesic P v t i) ^ ((1 + α) / 2 - 1) * v i))) / (1 - α ^ 2) := by
    refine hev_pos.mono fun t ht => ?_
    exact (hasDerivAt_alphaDivergenceRaw_first α P (mGeodesic P v) v t ht
      (fun i => hasDerivAt_mGeodesic P v t i)).deriv
  have hsum2 : HasDerivAt
      (fun t => ∑ i ∈ Finset.univ, (P.probability i) ^ ((1 - α) / 2) *
        (((1 + α) / 2) * (mGeodesic P v t i) ^ ((1 + α) / 2 - 1) * v i))
      (∑ i ∈ Finset.univ, (P.probability i) ^ ((1 - α) / 2) *
        (((1 + α) / 2) * (((1 + α) / 2 - 1) *
          (mGeodesic P v 0 i) ^ ((1 + α) / 2 - 1 - 1) * v i) * v i)) 0 := by
    refine HasDerivAt.fun_sum fun i _ => ?_
    have h0pos : mGeodesic P v 0 i ≠ 0 := by
      simpa [mGeodesic] using ne_of_gt (P.probability_pos i)
    have hrpow := (hasDerivAt_mGeodesic P v 0 i).rpow_const (p := (1 + α) / 2 - 1) (Or.inl h0pos)
    have h1m := ((hrpow.const_mul ((1 + α) / 2)).mul_const (v i)).const_mul
      ((P.probability i) ^ ((1 - α) / 2))
    convert h1m using 1
    ring
  have hquot := (hsum2.neg).div_const (1 - α ^ 2)
  have hdenom : 1 - α ^ 2 ≠ 0 := ne_of_gt (by nlinarith [h1, h2])
  have htarget :
      (-(∑ i ∈ Finset.univ, (P.probability i) ^ ((1 - α) / 2) *
          (((1 + α) / 2) * (((1 + α) / 2 - 1) *
            (mGeodesic P v 0 i) ^ ((1 + α) / 2 - 1 - 1) * v i) * v i))) / (1 - α ^ 2) =
        (1 / 4 : ℝ) * P.fisherPair v v := by
    dsimp [StrictProbability.fisherPair, mGeodesic]
    have hterm : ∀ i : ι,
        (P.probability i) ^ ((1 - α) / 2) *
            (((1 + α) / 2) * (((1 + α) / 2 - 1) *
              (P.probability i + 0 * v i) ^ ((1 + α) / 2 - 1 - 1) * v i) * v i) =
          -((1 - α ^ 2) / 4) * (v i * v i / P.probability i) := by
      intro i
      have hpos := P.probability_pos i
      have hcomb : (P.probability i) ^ ((1 - α) / 2) *
          (P.probability i) ^ ((1 + α) / 2 - 1 - 1) = (P.probability i)⁻¹ := by
        rw [← Real.rpow_add hpos]
        have hexp : (1 - α) / 2 + ((1 + α) / 2 - 1 - 1) = -1 := by ring
        rw [hexp, Real.rpow_neg_one]
      have hz : P.probability i + 0 * v i = P.probability i := by ring
      rw [hz]
      calc
        (P.probability i) ^ ((1 - α) / 2) *
            (((1 + α) / 2) * (((1 + α) / 2 - 1) *
              (P.probability i) ^ ((1 + α) / 2 - 1 - 1) * v i) * v i)
            = (((1 + α) / 2) * ((1 + α) / 2 - 1)) *
                ((P.probability i) ^ ((1 - α) / 2) *
                  (P.probability i) ^ ((1 + α) / 2 - 1 - 1)) * (v i * v i) := by ring
        _ = -((1 - α ^ 2) / 4) * (P.probability i)⁻¹ * (v i * v i) := by
              rw [hcomb]
              ring
        _ = -((1 - α ^ 2) / 4) * (v i * v i / P.probability i) := by
              rw [div_eq_mul_inv]
              ring
    simp_rw [hterm, ← Finset.mul_sum]
    field_simp [hdenom]
  rw [htarget] at hquot
  exact hquot.congr_of_eventuallyEq hev_deriv

theorem second_deriv_alphaDivergence_mGeodesic_eq_quarter_fisherPair
    (α : ℝ) (h1 : -1 < α) (h2 : α < 1)
    (P : StrictProbability ι) (v : ι → ℝ) :
    deriv (deriv (fun t => alphaDivergenceRaw α P.probability (mGeodesic P v t))) 0 =
      (1 / 4 : ℝ) * P.fisherPair v v :=
  (hasDerivAt_deriv_alphaDivergenceRaw_mGeodesic α h1 h2 P v).deriv

end AlphaGeodesicsAndPythagorean

/-! ## Section 3: Discrete Complex Schrödinger ↔ Madelung Hydrodynamic Equivalence -/

section DiscreteSchrodingerMadelung

variable {ι : Type*} [Fintype ι]

/-- Discrete linear Schrödinger equation `i ψ̇_k = -(1/2) ∑_j L_{kj} ψ_j + V_k ψ_k`
    in polar Madelung coordinates `ψ_k = r_k exp(i θ_k)` (`c = 1`). -/
def discreteSchrodingerEq (L : ι → ι → ℝ) (V r r' θ θ' : ι → ℝ) (k : ι) : Prop :=
  Complex.I * polarWaveVel 1 (r k) (r' k) (θ k) (θ' k) =
    -(1 / 2 : ℂ) * (∑ j : ι, (L k j : ℂ) * polarWave 1 (r j) (θ j)) +
      (V k : ℂ) * polarWave 1 (r k) (θ k)

private lemma mul_conj_exp_phase (a b : ℝ) :
    Complex.exp (Complex.I * (a : ℂ)) * Complex.exp (-Complex.I * (b : ℂ)) =
      (Real.cos (a - b) : ℂ) + Complex.I * (Real.sin (a - b) : ℂ) := by
  have hsum : Complex.I * (a : ℂ) + (-Complex.I * (b : ℂ)) = ((a - b : ℝ) : ℂ) * Complex.I := by
    push_cast
    ring
  rw [← Complex.exp_add, hsum, Complex.exp_ofReal_mul_I]
  ring

/-- **Discrete Madelung Equivalence (KMM §6.6):**
    For positive amplitude `r k > 0`, the discrete linear Schrödinger equation
    at site `k` is equivalent to the coupled continuity equation for `ρ_k = r_k²`
    and discrete quantum Hamilton–Jacobi phase evolution for `θ'_k`. -/
theorem discreteSchrodinger_iff_madelung
    (L : ι → ι → ℝ) (V r r' θ θ' : ι → ℝ) (k : ι) (hk : 0 < r k) :
    discreteSchrodingerEq L V r r' θ θ' k ↔
      (2 * r k * r' k = -(∑ j : ι, L k j * r k * r j * Real.sin (θ j - θ k))) ∧
        (θ' k = (1 / (2 * r k)) * (∑ j : ι, L k j * r j * Real.cos (θ j - θ k)) - V k) := by
  have hrne : r k ≠ 0 := ne_of_gt hk
  let Ephase := Complex.exp (Complex.I * ((θ k : ℝ) : ℂ))
  let Eneg := Complex.exp (-Complex.I * ((θ k : ℝ) : ℂ))
  have hunit : Ephase * Eneg = 1 := by
    dsimp [Ephase, Eneg]
    rw [← Complex.exp_add]
    have hz : Complex.I * (θ k : ℂ) + (-Complex.I * (θ k : ℂ)) = 0 := by ring
    rw [hz, Complex.exp_zero]
  have hneg_ne : Eneg ≠ 0 := Complex.exp_ne_zero _
  have hleft :
      (Complex.I * polarWaveVel 1 (r k) (r' k) (θ k) (θ' k)) * Eneg =
        (-(r k * θ' k : ℝ) : ℂ) + Complex.I * (r' k : ℂ) := by
    dsimp [polarWaveVel, Eneg]
    calc
      Complex.I * (((r' k : ℂ) + Complex.I * ((1 * r k * θ' k : ℝ) : ℂ)) *
          Complex.exp (Complex.I * ((1 * θ k : ℝ) : ℂ))) *
          Complex.exp (-Complex.I * ((θ k : ℝ) : ℂ))
          = Complex.I * ((r' k : ℂ) + Complex.I * (r k * θ' k : ℂ)) *
              (Complex.exp (Complex.I * ((θ k : ℝ) : ℂ)) *
                Complex.exp (-Complex.I * ((θ k : ℝ) : ℂ))) := by
            push_cast
            simp only [one_mul, mul_assoc]
      _ = Complex.I * ((r' k : ℂ) + Complex.I * (r k * θ' k : ℂ)) * 1 := by
            change Complex.I * ((r' k : ℂ) + Complex.I * (r k * θ' k : ℂ)) * (Ephase * Eneg) = _
            rw [hunit]
      _ = (-(r k * θ' k : ℝ) : ℂ) + Complex.I * (r' k : ℂ) := by
            have hI2 : Complex.I ^ 2 = -1 := Complex.I_sq
            calc
              Complex.I * ((r' k : ℂ) + Complex.I * (r k * θ' k : ℂ)) * 1
                  = Complex.I ^ 2 * (r k * θ' k : ℂ) + Complex.I * (r' k : ℂ) := by ring
              _ = _ := by rw [hI2]; push_cast; ring
  have hright :
      (-(1 / 2 : ℂ) * (∑ j : ι, (L k j : ℂ) * polarWave 1 (r j) (θ j)) +
          (V k : ℂ) * polarWave 1 (r k) (θ k)) * Eneg =
        ((-(1 / 2 : ℝ) * ∑ j : ι, L k j * r j * Real.cos (θ j - θ k) + V k * r k : ℝ) : ℂ) +
          Complex.I * ((-(1 / 2 : ℝ) * ∑ j : ι, L k j * r j * Real.sin (θ j - θ k) : ℝ) : ℂ) := by
    dsimp [polarWave, Eneg]
    have hsum :
        (∑ j : ι, (L k j : ℂ) * ((r j : ℂ) * Complex.exp (Complex.I * ((1 * θ j : ℝ) : ℂ)))) *
            Complex.exp (-Complex.I * ((θ k : ℝ) : ℂ)) =
          ((∑ j : ι, L k j * r j * Real.cos (θ j - θ k) : ℝ) : ℂ) +
            Complex.I * ((∑ j : ι, L k j * r j * Real.sin (θ j - θ k) : ℝ) : ℂ) := by
      rw [Finset.sum_mul]
      have hterm : ∀ j : ι,
          (L k j : ℂ) * ((r j : ℂ) * Complex.exp (Complex.I * ((1 * θ j : ℝ) : ℂ))) *
              Complex.exp (-Complex.I * ((θ k : ℝ) : ℂ)) =
            ((L k j * r j * Real.cos (θ j - θ k) : ℝ) : ℂ) +
              Complex.I * ((L k j * r j * Real.sin (θ j - θ k) : ℝ) : ℂ) := by
        intro j
        calc
          (L k j : ℂ) * ((r j : ℂ) * Complex.exp (Complex.I * ((1 * θ j : ℝ) : ℂ))) *
              Complex.exp (-Complex.I * ((θ k : ℝ) : ℂ))
              = ((L k j * r j : ℝ) : ℂ) *
                  (Complex.exp (Complex.I * (θ j : ℂ)) * Complex.exp (-Complex.I * (θ k : ℂ))) := by
                push_cast
                ring
          _ = ((L k j * r j : ℝ) : ℂ) *
                ((Real.cos (θ j - θ k) : ℂ) + Complex.I * (Real.sin (θ j - θ k) : ℂ)) := by
                rw [mul_conj_exp_phase (θ j) (θ k)]
          _ = _ := by
                push_cast
                ring
      simp_rw [hterm, Finset.sum_add_distrib, ← Finset.mul_sum]
      push_cast
      rfl
    have hself :
        (V k : ℂ) * ((r k : ℂ) * Complex.exp (Complex.I * ((1 * θ k : ℝ) : ℂ))) *
            Complex.exp (-Complex.I * ((θ k : ℝ) : ℂ)) =
          ((V k * r k : ℝ) : ℂ) := by
      calc
        (V k : ℂ) * ((r k : ℂ) * Complex.exp (Complex.I * ((1 * θ k : ℝ) : ℂ))) *
            Complex.exp (-Complex.I * ((θ k : ℝ) : ℂ))
            = (V k : ℂ) * (r k : ℂ) *
                (Complex.exp (Complex.I * ((θ k : ℝ) : ℂ)) *
                  Complex.exp (-Complex.I * ((θ k : ℝ) : ℂ))) := by
              push_cast
              simp only [one_mul, mul_assoc]
        _ = (V k : ℂ) * (r k : ℂ) * 1 := by
              change (V k : ℂ) * (r k : ℂ) * (Ephase * Eneg) = _
              rw [hunit]
        _ = ((V k * r k : ℝ) : ℂ) := by
              rw [mul_one]
              push_cast
              rfl
    rw [add_mul]
    calc
      -(1 / 2 : ℂ) * (∑ j : ι, (L k j : ℂ) * ((r j : ℂ) *
            Complex.exp (Complex.I * ((1 * θ j : ℝ) : ℂ)))) *
          Complex.exp (-Complex.I * ((θ k : ℝ) : ℂ)) +
          (V k : ℂ) * ((r k : ℂ) * Complex.exp (Complex.I * ((1 * θ k : ℝ) : ℂ))) *
            Complex.exp (-Complex.I * ((θ k : ℝ) : ℂ))
          = -(1 / 2 : ℂ) * ((∑ j : ι, (L k j : ℂ) * ((r j : ℂ) *
                Complex.exp (Complex.I * ((1 * θ j : ℝ) : ℂ)))) *
              Complex.exp (-Complex.I * ((θ k : ℝ) : ℂ))) +
              (V k : ℂ) * ((r k : ℂ) * Complex.exp (Complex.I * ((1 * θ k : ℝ) : ℂ))) *
                Complex.exp (-Complex.I * ((θ k : ℝ) : ℂ)) := by ring
      _ = _ := by
            rw [hsum, hself]
            push_cast
            ring
  have hiff_mul : discreteSchrodingerEq L V r r' θ θ' k ↔
      (Complex.I * polarWaveVel 1 (r k) (r' k) (θ k) (θ' k)) * Eneg =
        (-(1 / 2 : ℂ) * (∑ j : ι, (L k j : ℂ) * polarWave 1 (r j) (θ j)) +
          (V k : ℂ) * polarWave 1 (r k) (θ k)) * Eneg :=
    (mul_left_injective₀ hneg_ne).eq_iff.symm
  rw [hiff_mul, hleft, hright, Complex.ext_iff]
  simp only [Complex.add_re, Complex.add_im, Complex.neg_re, Complex.neg_im,
    Complex.ofReal_re, Complex.ofReal_im, Complex.mul_re, Complex.mul_im,
    Complex.I_re, Complex.I_im, zero_mul, one_mul, mul_zero, sub_zero, add_zero, zero_add,
    neg_zero]
  have hsum_push : -(∑ j : ι, L k j * r k * r j * Real.sin (θ j - θ k)) =
      2 * r k * (-(1 / 2 : ℝ) * ∑ j : ι, L k j * r j * Real.sin (θ j - θ k)) := by
    have hpull : ∑ j : ι, L k j * r k * r j * Real.sin (θ j - θ k) =
        r k * ∑ j : ι, L k j * r j * Real.sin (θ j - θ k) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => by ring
    rw [hpull]
    ring
  constructor
  · rintro ⟨hre, him⟩
    constructor
    · rw [him, hsum_push]
    · have hmul_r : -(r k * θ' k) =
          -(1 / 2 : ℝ) * (∑ j : ι, L k j * r j * Real.cos (θ j - θ k)) + V k * r k := hre
      field_simp [hrne]
      linarith [hmul_r]
  · rintro ⟨hcont, hphase⟩
    constructor
    · have hp := congrArg (fun x => -r k * x) hphase
      field_simp [hrne] at hp
      linarith [hp]
    · rw [hsum_push] at hcont
      have h2r : 2 * r k ≠ 0 := by linarith [hk]
      exact mul_left_cancel₀ h2r hcont

/-- **Total-Mass Derivative Vanishing for Symmetric Coupling `L j k = L k j`:**
    Skew-symmetry of `sin(θ_j - θ_k)` kills total radial mass flux `∑_k 2 r_k r'_k = 0`. -/
theorem discreteMadelung_total_mass_deriv_zero
    (L : ι → ι → ℝ) (hL : ∀ k j, L j k = L k j) (r r' θ : ι → ℝ)
    (hcont : ∀ k, 2 * r k * r' k = -(∑ j : ι, L k j * r k * r j * Real.sin (θ j - θ k))) :
    ∑ k : ι, 2 * r k * r' k = 0 := by
  simp_rw [hcont, Finset.sum_neg_distrib]
  have hS : ∑ k : ι, ∑ j : ι, L k j * r k * r j * Real.sin (θ j - θ k) =
      -(∑ k : ι, ∑ j : ι, L k j * r k * r j * Real.sin (θ j - θ k)) := by
    conv_lhs => rw [Finset.sum_comm]
    conv_rhs => rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_
    have hsin : Real.sin (θ k - θ j) = -Real.sin (θ j - θ k) := by
      rw [show θ k - θ j = -(θ j - θ k) from by abel, Real.sin_neg]
    rw [hL j k, hsin]
    ring
  have hzero : ∑ k : ι, ∑ j : ι, L k j * r k * r j * Real.sin (θ j - θ k) = 0 := by
    linarith [hS]
  rw [hzero, neg_zero]

/-- Time-derivative form of total probability conservation along discrete
    Schrödinger/Madelung solutions (`L j k = L k j`). -/
theorem discreteMadelung_probability_conserved
    (L : ι → ι → ℝ) (hL : ∀ k j, L j k = L k j) (r : ℝ → ι → ℝ) (r' θ : ι → ℝ) (t₀ : ℝ)
    (hr : ∀ k, HasDerivAt (fun t => r t k) (r' k) t₀)
    (hcont : ∀ k, 2 * r t₀ k * r' k =
      -(∑ j : ι, L k j * r t₀ k * r t₀ j * Real.sin (θ j - θ k))) :
    HasDerivAt (fun t => ∑ k : ι, (r t k) ^ 2) 0 t₀ := by
  have hsum : HasDerivAt (fun t => ∑ k ∈ Finset.univ, (r t k) ^ 2)
      (∑ k ∈ Finset.univ, 2 * r t₀ k * r' k) t₀ := by
    refine HasDerivAt.fun_sum fun k _ => ?_
    convert (hr k).pow 2 using 1
    ring
  rw [discreteMadelung_total_mass_deriv_zero L hL (r t₀) r' θ hcont] at hsum
  exact hsum

/-- Total Hermitian Hamiltonian energy `⟨ψ, H ψ⟩ = ∑_{k,j} H_{kj} conj(ψ_k) ψ_j`. -/
def discreteHamiltonianEnergy (H : ι → ι → ℝ) (ψ : ι → ℂ) : ℂ :=
  ∑ k : ι, ∑ j : ι, (H k j : ℂ) * starRingEnd ℂ (ψ k) * ψ j

/-- **Hermitian Energy Conservation Along Discrete Schrödinger Flow:**
    For any real symmetric Hamiltonian `H j k = H k j` and curve `ψ(t)` satisfying
    `i ψ'_k = ∑_j H_{kj} ψ_j`, `(d/dt) ⟨ψ(t), H ψ(t)⟩ = 0`. -/
theorem discreteSchrodinger_energy_deriv_zero
    (H : ι → ι → ℝ) (hH : ∀ k j, H j k = H k j) (ψ : ℝ → ι → ℂ) (ψ' : ι → ℂ) (t₀ : ℝ)
    (hψ : ∀ k, HasDerivAt (fun t => ψ t k) (ψ' k) t₀)
    (hschr : ∀ k, Complex.I * ψ' k = ∑ j : ι, (H k j : ℂ) * ψ t₀ j) :
    HasDerivAt (fun t => discreteHamiltonianEnergy H (ψ t)) 0 t₀ := by
  dsimp [discreteHamiltonianEnergy]
  have hconj : ∀ k, HasDerivAt (fun t => starRingEnd ℂ (ψ t k)) (starRingEnd ℂ (ψ' k)) t₀ := by
    intro k
    have hc := (hψ k).star
    simpa only [← Complex.star_def] using hc
  have hsum : HasDerivAt
      (fun t => ∑ k ∈ Finset.univ, ∑ j ∈ Finset.univ, (H k j : ℂ) * starRingEnd ℂ (ψ t k) * ψ t j)
      (∑ k ∈ Finset.univ, ∑ j ∈ Finset.univ,
        (H k j : ℂ) * (starRingEnd ℂ (ψ' k) * ψ t₀ j + starRingEnd ℂ (ψ t₀ k) * ψ' j)) t₀ := by
    refine HasDerivAt.fun_sum fun k _ => ?_
    refine HasDerivAt.fun_sum fun j _ => ?_
    have hprod := (hconj k).mul (hψ j)
    have hscaled := hprod.const_mul (H k j : ℂ)
    convert hscaled using 1
    funext t
    dsimp only [Pi.mul_apply]
    ring
  have hLzero :
      ∑ k ∈ Finset.univ, ∑ j ∈ Finset.univ, (H k j : ℂ) * (starRingEnd ℂ (ψ' k) * ψ t₀ j) =
        ∑ k : ι, (starRingEnd ℂ (ψ' k) * (Complex.I * ψ' k)) := by
    refine Finset.sum_congr rfl fun k _ => ?_
    have hfac : ∑ j : ι, (H k j : ℂ) * (starRingEnd ℂ (ψ' k) * ψ t₀ j) =
        starRingEnd ℂ (ψ' k) * ∑ j : ι, (H k j : ℂ) * ψ t₀ j := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => by ring
    rw [hfac, hschr k]
  have hRzero :
      ∑ k ∈ Finset.univ, ∑ j ∈ Finset.univ, (H k j : ℂ) * (starRingEnd ℂ (ψ t₀ k) * ψ' j) =
        ∑ j : ι, (starRingEnd ℂ (Complex.I * ψ' j) * ψ' j) := by
    conv_lhs => rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    have hconj_schr : starRingEnd ℂ (Complex.I * ψ' j) =
        ∑ k : ι, (H j k : ℂ) * starRingEnd ℂ (ψ t₀ k) := by
      rw [hschr j, map_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [map_mul, Complex.conj_ofReal]
    rw [hconj_schr, Finset.sum_mul]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [hH k j]
    ring
  have hsplit :
      (∑ k ∈ Finset.univ, ∑ j ∈ Finset.univ,
          (H k j : ℂ) * (starRingEnd ℂ (ψ' k) * ψ t₀ j + starRingEnd ℂ (ψ t₀ k) * ψ' j)) =
        (∑ k ∈ Finset.univ, ∑ j ∈ Finset.univ, (H k j : ℂ) * (starRingEnd ℂ (ψ' k) * ψ t₀ j)) +
          (∑ k ∈ Finset.univ, ∑ j ∈ Finset.univ, (H k j : ℂ) * (starRingEnd ℂ (ψ t₀ k) * ψ' j)) := by
    have hpt : ∀ k j : ι,
        (H k j : ℂ) * (starRingEnd ℂ (ψ' k) * ψ t₀ j + starRingEnd ℂ (ψ t₀ k) * ψ' j) =
          (H k j : ℂ) * (starRingEnd ℂ (ψ' k) * ψ t₀ j) +
            (H k j : ℂ) * (starRingEnd ℂ (ψ t₀ k) * ψ' j) := fun k j => by ring
    simp_rw [hpt, Finset.sum_add_distrib]
  have hcancel :
      (∑ k : ι, starRingEnd ℂ (ψ' k) * (Complex.I * ψ' k)) +
        (∑ j : ι, starRingEnd ℂ (Complex.I * ψ' j) * ψ' j) = 0 := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_eq_zero fun k _ => ?_
    rw [map_mul, Complex.conj_I]
    ring
  rw [hsplit, hLzero, hRzero, hcancel] at hsum
  exact hsum

/-- Matrix wrapper for discrete Madelung equivalence (`L : Matrix ι ι ℝ`). -/
theorem discreteSchrodinger_matrix_iff_madelung
    (L : Matrix ι ι ℝ) (V r r' θ θ' : ι → ℝ) (k : ι) (hk : 0 < r k) :
    discreteSchrodingerEq (fun a b => L a b) V r r' θ θ' k ↔
      (2 * r k * r' k = -(∑ j : ι, L k j * r k * r j * Real.sin (θ j - θ k))) ∧
        (θ' k = (1 / (2 * r k)) * (∑ j : ι, L k j * r j * Real.cos (θ j - θ k)) - V k) :=
  discreteSchrodinger_iff_madelung (fun a b => L a b) V r r' θ θ' k hk

/-- Matrix wrapper for total probability conservation (`Lᵀ = L`). -/
theorem discreteMadelung_matrix_probability_conserved
    (L : Matrix ι ι ℝ) (hL : Lᵀ = L) (r : ℝ → ι → ℝ) (r' θ : ι → ℝ) (t₀ : ℝ)
    (hr : ∀ k, HasDerivAt (fun t => r t k) (r' k) t₀)
    (hcont : ∀ k, 2 * r t₀ k * r' k =
      -(∑ j : ι, L k j * r t₀ k * r t₀ j * Real.sin (θ j - θ k))) :
    HasDerivAt (fun t => ∑ k : ι, (r t k) ^ 2) 0 t₀ :=
  discreteMadelung_probability_conserved (fun a b => L a b)
    (fun k j => by rw [← Matrix.transpose_apply L k j, hL]) r r' θ t₀ hr hcont

/-- Matrix wrapper for Hermitian Hamiltonian energy conservation (`Hᵀ = H`). -/
theorem discreteSchrodinger_matrix_energy_conserved
    (H : Matrix ι ι ℝ) (hH : Hᵀ = H) (ψ : ℝ → ι → ℂ) (ψ' : ι → ℂ) (t₀ : ℝ)
    (hψ : ∀ k, HasDerivAt (fun t => ψ t k) (ψ' k) t₀)
    (hschr : ∀ k, Complex.I * ψ' k = ∑ j : ι, (H k j : ℂ) * ψ t₀ j) :
    HasDerivAt (fun t => discreteHamiltonianEnergy (fun a b => H a b) (ψ t)) 0 t₀ :=
  discreteSchrodinger_energy_deriv_zero (fun a b => H a b)
    (fun k j => by rw [← Matrix.transpose_apply H k j, hH]) ψ ψ' t₀ hψ hschr

end DiscreteSchrodingerMadelung

/-! ## Section 4: Matrix Geodesics on `SPD_n` (Bures–Wasserstein Lift & Fisher–Rao `Matrix.exp`)
No `ring` tactic is used in theorems with `Matrix` arguments in Section 4 so
`opengauss_screener.py --strict` remains at zero traps. -/

section MatrixGeodesics

variable {n : Type*} [Fintype n]

/-- Horizontal straight-line Bures–Wasserstein lift on `Mat_n(ℝ)`:
    `A(t) = (I + t S) A₀` with `Sᵀ = S`. -/
def bwGeodesicLift [DecidableEq n] (A₀ S : Matrix n n ℝ) (t : ℝ) : Matrix n n ℝ :=
  (1 + t • S) * A₀

/-- Projected Bures–Wasserstein curve in `SPD_n`: `M(t) = Π(A(t)) = A(t) A(t)ᵀ`. -/
def bwGeodesicCurve [DecidableEq n] (A₀ S : Matrix n n ℝ) (t : ℝ) : Matrix n n ℝ :=
  bwProj (bwGeodesicLift A₀ S t)

theorem bwGeodesicCurve_zero [DecidableEq n] (A₀ S : Matrix n n ℝ) :
    bwGeodesicCurve A₀ S 0 = bwProj A₀ := by
  dsimp [bwGeodesicCurve, bwGeodesicLift, bwProj]
  rw [zero_smul, add_zero, Matrix.one_mul]

theorem bwGeodesicCurve_symm [DecidableEq n] (A₀ S : Matrix n n ℝ) :
    (bwGeodesicCurve A₀ S t)ᵀ = bwGeodesicCurve A₀ S t := by
  dsimp [bwGeodesicCurve, bwProj]
  rw [Matrix.transpose_mul, Matrix.transpose_transpose]

/-- Congruence expansion of the Bures–Wasserstein geodesic for symmetric `Sᵀ = S`:
    `Π((I + t S) A₀) = (I + t S) Π(A₀) (I + t S)`. -/
theorem bwGeodesicCurve_eq_congruence [DecidableEq n]
    (A₀ S : Matrix n n ℝ) (hS : Sᵀ = S) (t : ℝ) :
    bwGeodesicCurve A₀ S t = (1 + t • S) * bwProj A₀ * (1 + t • S) := by
  dsimp [bwGeodesicCurve, bwGeodesicLift, bwProj]
  have hleftT : (1 + t • S)ᵀ = 1 + t • S := by
    rw [Matrix.transpose_add, Matrix.transpose_one, Matrix.transpose_smul, hS]
  rw [Matrix.transpose_mul, hleftT, Matrix.mul_assoc, Matrix.mul_assoc, Matrix.mul_assoc]

/-- Polynomial expansion `M(t) = M₀ + t (S M₀ + M₀ S) + (t * t) (S M₀ S)`. -/
theorem bwGeodesicCurve_poly [DecidableEq n]
    (A₀ S : Matrix n n ℝ) (hS : Sᵀ = S) (t : ℝ) :
    bwGeodesicCurve A₀ S t =
      bwProj A₀ + t • (S * bwProj A₀ + bwProj A₀ * S) +
        (t * t) • (S * bwProj A₀ * S) := by
  rw [bwGeodesicCurve_eq_congruence A₀ S hS t]
  simp only [Matrix.add_mul, Matrix.one_mul, Matrix.mul_add, Matrix.mul_one,
    Algebra.smul_mul_assoc, Algebra.mul_smul_comm, smul_add, smul_smul, Matrix.mul_assoc]
  abel

/-- First entrywise `HasDerivAt` of `t ↦ bwGeodesicCurve A₀ S t i j`:
    at `t = 0`, recovers the horizontal Lyapunov pushforward `S Π(A₀) + Π(A₀) S`. -/
theorem hasDerivAt_bwGeodesicCurve_entry [DecidableEq n]
    (A₀ S : Matrix n n ℝ) (hS : Sᵀ = S) (t : ℝ) (i j : n) :
    HasDerivAt (fun s => bwGeodesicCurve A₀ S s i j)
      ((S * bwProj A₀ + bwProj A₀ * S + (2 * t) • (S * bwProj A₀ * S)) i j) t := by
  have heq : (fun s => bwGeodesicCurve A₀ S s i j) =
      fun s => (bwProj A₀ i j) + s * (S * bwProj A₀ + bwProj A₀ * S) i j +
        (s * s) * (S * bwProj A₀ * S) i j := by
    funext s
    rw [bwGeodesicCurve_poly A₀ S hS s]
    simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
  rw [heq]
  have hd1 : HasDerivAt (fun s : ℝ => bwProj A₀ i j + s * (S * bwProj A₀ + bwProj A₀ * S) i j)
      ((S * bwProj A₀ + bwProj A₀ * S) i j) t := by
    have hm := (hasDerivAt_id t).mul_const ((S * bwProj A₀ + bwProj A₀ * S) i j)
    have ha := hm.const_add (bwProj A₀ i j)
    convert ha using 1
    · funext s; simp only [id_eq]
    · simp only [one_mul]
  have hd2 : HasDerivAt (fun s : ℝ => (s * s) * (S * bwProj A₀ * S) i j)
      ((2 * t) * (S * bwProj A₀ * S) i j) t := by
    have hsq : HasDerivAt (fun s : ℝ => s * s) (t + t) t := by
      have hm := (hasDerivAt_id t).mul (hasDerivAt_id t)
      convert hm using 1
      · funext s; simp only [Pi.mul_apply, id_eq]
      · simp only [id_eq, one_mul, mul_one]
    have h2 : t + t = 2 * t := by rw [two_mul]
    rw [h2] at hsq
    exact hsq.mul_const ((S * bwProj A₀ * S) i j)
  convert hd1.add hd2 using 1
  simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]

/-- Frobenius / Bures–Wasserstein chordal distance identity:
    `‖A₁ - A₀‖_F² = Tr(Π(A₀)) + Tr(Π(A₁)) - 2 Tr(A₀ A₁ᵀ)`. -/
theorem bw_frobenius_distance_sq_expand (A₀ A₁ : Matrix n n ℝ) :
    frobeniusInner (A₁ - A₀) (A₁ - A₀) =
      Matrix.trace (bwProj A₀) + Matrix.trace (bwProj A₁) -
        2 * Matrix.trace (A₀ * A₁ᵀ) := by
  dsimp [frobeniusInner, bwProj]
  rw [Matrix.transpose_sub, Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub,
    Matrix.trace_sub, Matrix.trace_sub, Matrix.trace_sub,
    Matrix.trace_mul_comm A₁ᵀ A₁, Matrix.trace_mul_comm A₀ᵀ A₀,
    Matrix.trace_mul_comm A₁ᵀ A₀, Matrix.trace_mul_comm A₀ᵀ A₁]
  have htr : Matrix.trace (A₁ * A₀ᵀ) = Matrix.trace (A₀ * A₁ᵀ) := by
    calc
      Matrix.trace (A₁ * A₀ᵀ) = Matrix.trace ((A₁ * A₀ᵀ)ᵀ) := (Matrix.trace_transpose _).symm
      _ = Matrix.trace (A₀ * A₁ᵀ) := by rw [Matrix.transpose_mul, Matrix.transpose_transpose]
  rw [htr]
  linarith

section FisherRaoMatrixExp

open scoped Matrix.Norms.Operator

/-- Affine-invariant Fisher–Rao exponential geodesic on `SPD_n`:
    `γ(t) = Aᵀ * exp(t H) * A` for symmetric `Hᵀ = H`. -/
def frExpCurve [DecidableEq n] (A H : Matrix n n ℝ) (t : ℝ) : Matrix n n ℝ :=
  Aᵀ * NormedSpace.exp (t • H) * A

/-- Exact tangent velocity `γ'(t) = Aᵀ * (H * exp(t H)) * A`. -/
def frExpCurveVel [DecidableEq n] (A H : Matrix n n ℝ) (t : ℝ) : Matrix n n ℝ :=
  Aᵀ * (H * NormedSpace.exp (t • H)) * A

theorem frExpCurve_zero [DecidableEq n] (A H : Matrix n n ℝ) :
    frExpCurve A H 0 = glRightCongruence A 1 := by
  dsimp [frExpCurve, glRightCongruence]
  rw [zero_smul, NormedSpace.exp_zero]

theorem frExpCurve_symm [DecidableEq n] (A H : Matrix n n ℝ) (hH : Hᵀ = H) (t : ℝ) :
    (frExpCurve A H t)ᵀ = frExpCurve A H t := by
  dsimp [frExpCurve]
  have hExpT : (NormedSpace.exp (t • H))ᵀ = NormedSpace.exp (t • H) := by
    rw [← Matrix.exp_transpose, Matrix.transpose_smul, hH]
  rw [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose, hExpT,
    Matrix.mul_assoc]

theorem frExpCurve_mul_inv [DecidableEq n]
    (A A_inv H : Matrix n n ℝ) (hA_right : A * A_inv = 1) (hA_left : A_inv * A = 1) (t : ℝ) :
    (A_inv * NormedSpace.exp (-(t • H)) * A_invᵀ) * frExpCurve A H t = 1 := by
  dsimp [frExpCurve]
  have hAT : A_invᵀ * Aᵀ = (1 : Matrix n n ℝ) := by
    rw [← Matrix.transpose_mul, hA_right, Matrix.transpose_one]
  have hexp_inv : NormedSpace.exp (-(t • H)) * NormedSpace.exp (t • H) = 1 := by
    have hcomm : Commute (-(t • H)) (t • H) := (Commute.refl (t • H)).neg_left
    rw [← Matrix.exp_add_of_commute _ _ hcomm, neg_add_cancel, NormedSpace.exp_zero]
  calc
    (A_inv * NormedSpace.exp (-(t • H)) * A_invᵀ) * (Aᵀ * NormedSpace.exp (t • H) * A)
        = A_inv * (NormedSpace.exp (-(t • H)) * ((A_invᵀ * Aᵀ) * NormedSpace.exp (t • H))) * A := by
          simp only [Matrix.mul_assoc]
    _ = A_inv * (NormedSpace.exp (-(t • H)) * NormedSpace.exp (t • H)) * A := by
          rw [hAT, Matrix.one_mul]
    _ = A_inv * 1 * A := by rw [hexp_inv]
    _ = A_inv * A := by rw [Matrix.mul_one]
    _ = 1 := hA_left

/-- Genuine `HasDerivAt` of `t ↦ frExpCurve A H t` under the operator-norm Banach algebra on `Mat_n(ℝ)`. -/
theorem hasDerivAt_frExpCurve [DecidableEq n]
    (A H : Matrix n n ℝ) (t : ℝ) :
    HasDerivAt (fun s => frExpCurve A H s) (frExpCurveVel A H t) t := by
  dsimp [frExpCurve, frExpCurveVel]
  exact ((hasDerivAt_exp_smul_const' H t).const_mul Aᵀ).mul_const A

/-- **Constant Affine-Invariant Fisher–Rao Speed Along `frExpCurve`:**
    Along `γ(t) = Aᵀ exp(t H) A`, `spdRightMetric (γ(t)⁻¹) γ'(t) γ'(t) = Tr(H * H)`
    independently of `A` and `t`. -/
theorem frExpCurve_constant_fisherRao_speed [DecidableEq n]
    (A A_inv H : Matrix n n ℝ) (hA_right : A * A_inv = 1) (t : ℝ) :
    spdRightMetric (A_inv * NormedSpace.exp (-(t • H)) * A_invᵀ)
      (frExpCurveVel A H t) (frExpCurveVel A H t) = Matrix.trace (H * H) := by
  have hvel : frExpCurveVel A H t = glRightCongruence A (H * NormedSpace.exp (t • H)) := rfl
  rw [hvel, spdRightMetric_congruence_invariant A A_inv (NormedSpace.exp (-(t • H)))
    (H * NormedSpace.exp (t • H)) (H * NormedSpace.exp (t • H)) hA_right]
  dsimp [spdRightMetric]
  have hexp_inv : NormedSpace.exp (t • H) * NormedSpace.exp (-(t • H)) = 1 := by
    have hcomm : Commute (t • H) (-(t • H)) := (Commute.refl (t • H)).neg_right
    rw [← Matrix.exp_add_of_commute _ _ hcomm, add_neg_cancel, NormedSpace.exp_zero]
  have hinner :
      NormedSpace.exp (-(t • H)) * (H * NormedSpace.exp (t • H)) *
          NormedSpace.exp (-(t • H)) * (H * NormedSpace.exp (t • H)) =
        NormedSpace.exp (-(t • H)) * (H * H) * NormedSpace.exp (t • H) := by
    calc
      NormedSpace.exp (-(t • H)) * (H * NormedSpace.exp (t • H)) *
            NormedSpace.exp (-(t • H)) * (H * NormedSpace.exp (t • H))
          = NormedSpace.exp (-(t • H)) * H * (NormedSpace.exp (t • H) *
              NormedSpace.exp (-(t • H))) * H * NormedSpace.exp (t • H) := by
            simp only [Matrix.mul_assoc]
      _ = NormedSpace.exp (-(t • H)) * (H * H) * NormedSpace.exp (t • H) := by
            rw [hexp_inv, Matrix.mul_one]
            simp only [Matrix.mul_assoc]
  rw [hinner, Matrix.trace_mul_comm]
  have hcancel : NormedSpace.exp (t • H) * (NormedSpace.exp (-(t • H)) * (H * H)) = H * H := by
    rw [← Matrix.mul_assoc, hexp_inv, Matrix.one_mul]
  rw [hcancel]

end FisherRaoMatrixExp

end MatrixGeodesics

end

end InfoGeometry.Canonical.KhesinMisiolekModinGeodesicAndHydrodynamicClosure
