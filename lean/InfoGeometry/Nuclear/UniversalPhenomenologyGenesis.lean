/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import InfoGeometry.Algebra.FiveGradedSplit55TripotentAndSuperPoincare
import Mathlib.Algebra.Ring.Basic
import Mathlib.Algebra.Star.Basic
import Mathlib.Data.Int.Basic
import Mathlib.Tactic.Abel
import Mathlib.Tactic.NoncommRing
import Mathlib.Tactic.Ring

set_option autoImplicit false

namespace InfoGeometry.Nuclear.UniversalPhenomenologyGenesis

/-!
# The Universal Genesis of Nuclear Spectra from 5-Graded Super-Grassmannian Geometry

This module formalizes the unified origin of all nuclear observables from a single
5-graded tripotent frame `TripotentFrame`:
1. Grade 0: Core ground-state energy, B(E2), B(M1), B(E1) transitions
2. Grade +1: Single-nucleon transfer amplitudes (d,p), (³He,d)
3. Grade +2: Two-nucleon pair transfer cross-sections (t,p), (³He,p)
4. Grade -1: Single-nucleon knockout amplitudes (p,d), (d,³He)
5. Grade -2: Two-nucleon pair removal cross-sections (p,t), (p,³He)
-/

open InfoGeometry.Algebra.FiveGradedSplit55TripotentAndSuperPoincare

section UniversalPhenomenology

variable {A : Type*} [Ring A]

/-- 5-tuple of all nuclear spectroscopic transition channels. -/
structure NuclearSpectrumMultiplet (A : Type*) where
  pairRemoval    : A  -- Δq = -2: (p,t), (p,³He)
  singleKnockout : A  -- Δq = -1: (p,d), (d,³He)
  electromagnetic : A -- Δq =  0: B(E2), B(M1), B(E1)
  singleAddition : A  -- Δq = +1: (d,p), (³He,d)
  pairAddition   : A  -- Δq = +2: (t,p), (³He,p)

instance [Zero A] : Inhabited (NuclearSpectrumMultiplet A) where
  default := ⟨0, 0, 0, 0, 0⟩

def zeroMultiplet : NuclearSpectrumMultiplet ℤ := ⟨0, 0, 0, 0, 0⟩

/-- Canonical generation of the complete nuclear spectrum multiplet from a single operator `X`. -/
def generateSpectrum (F : TripotentFrame A) (X : A) : NuclearSpectrumMultiplet A :=
  ⟨F.gradeM2 X, F.gradeM1 X, F.grade0 X, F.gradeP1 X, F.gradeP2 X⟩

theorem generateSpectrum_sum (F : TripotentFrame A) (X : A) :
    (generateSpectrum F X).pairRemoval +
    (generateSpectrum F X).singleKnockout +
    (generateSpectrum F X).electromagnetic +
    (generateSpectrum F X).singleAddition +
    (generateSpectrum F X).pairAddition = X := by
  unfold generateSpectrum
  unfold TripotentFrame.gradeM2 TripotentFrame.gradeM1 TripotentFrame.grade0
    TripotentFrame.gradeP1 TripotentFrame.gradeP2 TripotentFrame.P0
  noncomm_ring

theorem generateSpectrum_orthog_cross (F : TripotentFrame A) (X : A) :
    (generateSpectrum F X).pairAddition * (generateSpectrum F X).singleAddition = 0 ∧
    (generateSpectrum F X).pairAddition * (generateSpectrum F X).pairAddition = 0 ∧
    (generateSpectrum F X).singleAddition * (generateSpectrum F X).pairAddition = 0 := by
  unfold generateSpectrum TripotentFrame.gradeP2 TripotentFrame.gradeP1
  have hmp : F.Pm * F.Pp = 0 := F.hmp
  have hPmP0 : F.Pm * F.P0 = 0 := F.Pm_P0
  have hP0Pp : F.P0 * F.Pp = 0 := F.P0_Pp
  refine ⟨?_, ?_, ?_⟩
  · calc (F.Pp * X * F.Pm) * (F.Pp * X * F.P0 + F.P0 * X * F.Pm)
        = F.Pp * X * (F.Pm * F.Pp) * X * F.P0 +
          F.Pp * X * (F.Pm * F.P0) * X * F.Pm := by noncomm_ring
      _ = 0 := by rw [hmp, hPmP0]; simp
  · calc (F.Pp * X * F.Pm) * (F.Pp * X * F.Pm)
        = F.Pp * X * (F.Pm * F.Pp) * X * F.Pm := by noncomm_ring
      _ = 0 := by rw [hmp]; simp
  · calc (F.Pp * X * F.P0 + F.P0 * X * F.Pm) * (F.Pp * X * F.Pm)
        = F.Pp * X * (F.P0 * F.Pp) * X * F.Pm +
          F.P0 * X * (F.Pm * F.Pp) * X * F.Pm := by noncomm_ring
      _ = 0 := by rw [hP0Pp, hmp]; simp

end UniversalPhenomenology

section QuantumMassFormula

variable {R : Type*} [CommRing R]

/-- Parabolic 5-graded mass/energy trajectory: `E(q) = E₀ + q * μ + q² * C_pair`. -/
def parabolicMassFormula (E₀ μ C_pair : R) (q : ℤ) : R :=
  E₀ + (q : R) * μ + (q : R) ^ 2 * C_pair

theorem parabolic_mass_spacing_odd_even (E₀ μ C_pair : R) :
    parabolicMassFormula E₀ μ C_pair 2 - 2 * parabolicMassFormula E₀ μ C_pair 1 +
      parabolicMassFormula E₀ μ C_pair 0 = 2 * C_pair := by
  unfold parabolicMassFormula
  push_cast
  ring

theorem parabolic_mass_mirror_symmetry (E₀ C_pair : R) (q : ℤ) :
    parabolicMassFormula E₀ 0 C_pair q = parabolicMassFormula E₀ 0 C_pair (-q) := by
  unfold parabolicMassFormula
  push_cast
  ring

end QuantumMassFormula

end InfoGeometry.Nuclear.UniversalPhenomenologyGenesis
