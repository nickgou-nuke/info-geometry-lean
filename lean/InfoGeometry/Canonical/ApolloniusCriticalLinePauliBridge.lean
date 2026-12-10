/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import Mathlib.Tactic
import InfoGeometry.Algebra.FiniteSpinAlgebra
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import InfoGeometry.Arithmetic.ZetaCoordinateSymmetry
import InfoGeometry.Canonical.HestenesPauliSheetBridge

/-!
# Apollonius critical-line / circular Pauli bridge

This file records the elementary, theorem-honest bridge between the marked
pair `0, 1` and the circular Pauli ladder.  It makes no claim about zeta
zeros or the Riemann hypothesis.
-/

noncomputable section

namespace InfoGeometry.Canonical.ApolloniusCriticalLinePauliBridge

open InfoGeometry.Arithmetic.ZetaCoordinateSymmetry
open InfoGeometry.Canonical.HestenesPauliSheetBridge

def distSqZero (s : ℂ) : ℝ := s.re ^ 2 + s.im ^ 2

def distSqOne (s : ℂ) : ℝ := (s.re - 1) ^ 2 + s.im ^ 2

def apolloniusBalance (s : ℂ) : ℝ := distSqZero s - distSqOne s

theorem apolloniusBalance_eq_two_re_sub_one (s : ℂ) :
    apolloniusBalance s = 2 * s.re - 1 := by
  unfold apolloniusBalance distSqZero distSqOne
  ring

/-- Half the signed squared-distance difference from the marked pair `0, 1`
is exactly the real-part displacement from the perpendicular bisector. This
is a Euclidean coordinate identity and makes no claim about zeta zeros. -/
theorem voronoiPotentialDiff_eq_re_displacement (s : ℂ) :
    apolloniusBalance s / 2 = s.re - 1 / 2 := by
  rw [apolloniusBalance_eq_two_re_sub_one]
  ring

/-- The two open Voronoi cells of the marked points `0` and `1` are the left
and right half-planes of their perpendicular bisector. -/
theorem voronoi_distance_ordering (s : ℂ) :
    (distSqOne s < distSqZero s ↔ 1 / 2 < s.re) ∧
    (distSqZero s < distSqOne s ↔ s.re < 1 / 2) := by
  have h := apolloniusBalance_eq_two_re_sub_one s
  constructor
  · constructor
    · intro hlt
      have hpos : 0 < apolloniusBalance s := sub_pos.mpr hlt
      rw [h] at hpos
      linarith
    · intro hgt
      have hpos : 0 < 2 * s.re - 1 := by linarith
      have hpos' : 0 < apolloniusBalance s := by rw [h]; exact hpos
      exact sub_pos.mp hpos'
  · constructor
    · intro hlt
      have hneg : apolloniusBalance s < 0 := sub_neg.mpr hlt
      rw [h] at hneg
      linarith
    · intro hlt
      have hneg : 2 * s.re - 1 < 0 := by linarith
      have hneg' : apolloniusBalance s < 0 := by rw [h]; exact hneg
      exact sub_neg.mp hneg'

theorem equidistant_zero_one_iff_criticalLine (s : ℂ) :
    distSqZero s = distSqOne s ↔ CriticalLine s := by
  rw [criticalLine_iff_re_eq_half]
  unfold distSqZero distSqOne
  constructor <;> intro h <;> nlinarith

theorem apolloniusBalance_eq_zero_iff_criticalLine (s : ℂ) :
    apolloniusBalance s = 0 ↔ CriticalLine s := by
  rw [apolloniusBalance_eq_two_re_sub_one, criticalLine_iff_re_eq_half]
  constructor <;> intro h <;> linarith

def apolloniusRatioSq (s : ℂ) : ℝ := distSqZero s / distSqOne s

theorem distSqOne_pos_of_criticalLine {s : ℂ} (hs : CriticalLine s) :
    0 < distSqOne s := by
  rw [criticalLine_iff_re_eq_half] at hs
  unfold distSqOne
  rw [hs]
  have him : 0 ≤ s.im ^ 2 := sq_nonneg s.im
  nlinarith

theorem apolloniusRatioSq_eq_one_of_criticalLine {s : ℂ}
    (hs : CriticalLine s) : apolloniusRatioSq s = 1 := by
  have heq : distSqZero s = distSqOne s :=
    (equidistant_zero_one_iff_criticalLine s).2 hs
  have hne : distSqOne s ≠ 0 := ne_of_gt (distSqOne_pos_of_criticalLine hs)
  unfold apolloniusRatioSq
  rw [heq]
  exact div_self hne

def apolloniusLogPotential (s : ℂ) : ℝ := Real.log (apolloniusRatioSq s)

theorem apolloniusLogPotential_eq_zero_of_criticalLine {s : ℂ}
    (hs : CriticalLine s) : apolloniusLogPotential s = 0 := by
  unfold apolloniusLogPotential
  rw [apolloniusRatioSq_eq_one_of_criticalLine hs]
  exact Real.log_one

def matrixCommutator (A B : M2C) : M2C := A * B - B * A

theorem circular_commutator :
    matrixCommutator circularPlus circularMinus = hestenesParity := by
  unfold matrixCommutator
  rw [circularPlus_mul_circularMinus, circularMinus_mul_circularPlus]
  ext i j <;> fin_cases i <;> fin_cases j <;>
    simp [hestenesScalar, hestenesParity,
      InfoGeometry.Canonical.ChiralStokesPauliBasis.sheetIdentity,
      InfoGeometry.Canonical.ChiralStokesPauliBasis.sheetParity,
      Matrix.smul_apply, Matrix.add_apply, Matrix.sub_apply,
      Matrix.one_apply] <;> ring

theorem parity_circularPlus_commutator :
    matrixCommutator hestenesParity circularPlus = (2 : ℂ) • circularPlus := by
  rw [circularPlus_eq_sigmaPlus]
  ext i j <;> fin_cases i <;> fin_cases j <;>
    simp [matrixCommutator, hestenesParity,
      InfoGeometry.Canonical.ChiralStokesPauliBasis.sheetParity,
      InfoGeometry.Canonical.TwoSheetThreeColorWeyl.sigmaPlus,
      Matrix.mul_apply, Fin.sum_univ_two, Matrix.smul_apply] <;> ring

theorem parity_circularMinus_commutator :
    matrixCommutator hestenesParity circularMinus = (-2 : ℂ) • circularMinus := by
  rw [circularMinus_eq_sigmaMinus]
  ext i j <;> fin_cases i <;> fin_cases j <;>
    simp [matrixCommutator, hestenesParity,
      InfoGeometry.Canonical.ChiralStokesPauliBasis.sheetParity,
      InfoGeometry.Canonical.TwoSheetThreeColorWeyl.sigmaMinus,
      Matrix.mul_apply, Fin.sum_univ_two, Matrix.smul_apply] <;> ring

theorem apollonius_pauli_exact_packet (s : ℂ) :
    (distSqZero s = distSqOne s ↔ CriticalLine s) ∧
    matrixCommutator circularPlus circularMinus = hestenesParity ∧
    circularPlus * circularMinus + circularMinus * circularPlus = hestenesScalar := by
  exact ⟨equidistant_zero_one_iff_criticalLine s,
    circular_commutator, circular_anticommutator⟩

end InfoGeometry.Canonical.ApolloniusCriticalLinePauliBridge
