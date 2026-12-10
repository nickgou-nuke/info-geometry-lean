/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import Mathlib.Basic.Complex.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import InfoGeometry.Analysis.BipolarLogDifferential
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

/-!
# Dilaton, Plücker intercept, log-étale forms, and Voronoi geometry

This owner proves the exact algebraic and coordinate identities behind the
projective-information synthesis.  It does **not** prove the Riemann
Hypothesis: the critical-line equivalences are coordinate facts about a
complex number, not statements about zeros of `ζ`.

The existing repository owners already prove:
- logit = 2·rapidity (`AitchisonRapidityApollonian`),
- Fisher coefficient in probability coordinates (`FisherRaoAitchisonKan`),
- Voronoi distance and Cayley critical-line/unit-circle equivalences
  (`CayleyCriticalLineCircleBridge`).

This file adds only the missing exact identities, with no wrapper or duplicated
capstone.
-/

noncomputable section

namespace InfoGeometry.Canonical.DilatonPluckerLogEtaleBridge

/-! ## 1. Euler dilaton defect and the Plücker Legendre intercept -/

/-- Affine chord `y(x) = p·x - z*`. -/
def affineChord (p z_star x : ℝ) : ℝ := p * x - z_star

/-- Euler dilation of a linear chord: `D(y)(x) = x·p`. -/
def eulerDilation (p x : ℝ) : ℝ := x * p

theorem euler_dilaton_defect_equals_plucker_legendre_intercept
    (p z_star x x₁ y₁ x₂ y₂ : ℝ) (hdx : x₂ - x₁ ≠ 0)
    (hp : p = (y₂ - y₁) / (x₂ - x₁)) :
    (eulerDilation p x - affineChord p z_star x = z_star) ∧
    (x₁ * p - y₁ = (x₁ * y₂ - x₂ * y₁) / (x₂ - x₁)) := by
  constructor
  · unfold eulerDilation affineChord
    ring
  · rw [hp]
    field_simp [hdx]
    ring

/-! ## 2. Dilaton eigenvalue and the critical-line coordinate fact -/

/-- The scalar displacement coordinate `s - 1/2`.

This definition records an algebraic coordinate only; it does not define a
differential operator or assert that a function is its eigenvector. -/
def dilatonEigenvalue (s : ℂ) : ℂ := s - (1 / 2 : ℂ)

theorem dilaton_eigenvalue_critical_line_iff (s : ℂ) :
    ((dilatonEigenvalue s).re = 0 ↔ s.re = 1 / 2) ∧
    (s.im ≠ 0 →
      (((dilatonEigenvalue s) ^ 2).im = 0 ∧ ((dilatonEigenvalue s) ^ 2).re ≤ 0 ↔
        s.re = 1 / 2)) := by
  have hRe : (dilatonEigenvalue s).re = s.re - 1 / 2 := by
    simp [dilatonEigenvalue]
  refine ⟨by rw [hRe, sub_eq_zero], ?_⟩
  intro him
  constructor
  · rintro ⟨him0, _⟩
    have hs : ((s - (1 / 2 : ℂ)) ^ 2).im = 2 * (s.re - 1 / 2) * s.im := by
      rw [sq, Complex.mul_im]
      simp
      ring
    rw [show (dilatonEigenvalue s) ^ 2 = (s - (1 / 2 : ℂ)) ^ 2 by rfl] at him0
    rw [hs] at him0
    have hmul : 2 * (s.re - 1 / 2) = 0 := by
      rcases mul_eq_zero.mp him0 with h | h
      · exact h
      · exact False.elim (him h)
    linarith
  · intro hhalf
    have him2 : ((dilatonEigenvalue s) ^ 2).im = 0 := by
      rw [show (dilatonEigenvalue s) ^ 2 = (s - (1 / 2 : ℂ)) ^ 2 by rfl]
      rw [sq, Complex.mul_im]
      simp [hhalf]
    have hre2 : ((dilatonEigenvalue s) ^ 2).re ≤ 0 := by
      rw [show (dilatonEigenvalue s) ^ 2 = (s - (1 / 2 : ℂ)) ^ 2 by rfl]
      rw [sq, Complex.mul_re]
      simp [hhalf, mul_self_nonneg]
    exact ⟨him2, hre2⟩

/-! ## 3. Grothendieck log-étale forms and the logit density -/

variable {K : Type*} [Field K]

def logEtaleOmega0 (s : K) : K := s⁻¹

def logEtaleOmega1 (s : K) : K := (s - 1)⁻¹

def logitDensity (s : K) : K := (s * (1 - s))⁻¹

theorem logEtale_coefficients_eq_bipolar_dlog
    (s : ℂ) (hs : s ∈ InfoGeometry.Analysis.BipolarCrossRatioLog.punctured01) :
    logEtaleOmega0 s - logEtaleOmega1 s =
      InfoGeometry.Analysis.BipolarLogDifferential.dlog01 s := by
  rw [InfoGeometry.Analysis.BipolarLogDifferential.dlog01_eq_one_div_mul hs]
  unfold logEtaleOmega0 logEtaleOmega1
  rcases hs with ⟨hs0, hs1⟩
  have h1s : 1 - s ≠ 0 := sub_ne_zero.mpr hs1.symm
  field_simp [hs0, hs1, h1s]
  ring

/-! ## 4. Reflection of log-form coefficients -/

theorem functional_reflection_swaps_log_form_coefficients (s : K) :
    (-logEtaleOmega0 (1 - s) = logEtaleOmega1 s) ∧
    (-logEtaleOmega1 (1 - s) = logEtaleOmega0 s) := by
  constructor
  · unfold logEtaleOmega0 logEtaleOmega1
    rw [neg_inv, neg_sub]
  · unfold logEtaleOmega0 logEtaleOmega1
    have hsub : 1 - s - 1 = -s := by ring
    rw [hsub]
    rw [neg_inv, neg_neg]

end InfoGeometry.Canonical.DilatonPluckerLogEtaleBridge
