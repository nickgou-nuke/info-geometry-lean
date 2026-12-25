/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import InfoGeometry.Projective.Quadrics.PluckerKlein
import Mathlib.Tactic

/-!
# Euclidean Hodge star on bivectors
Coordinates are ordered (01,02,03,12,13,23) in the oriented orthonormal
basis of R⁴. This is the Euclidean star, with square +1 on 2-forms.
-/
noncomputable section
namespace InfoGeometry.ChiralPlabic
open InfoGeometry.Projective.Quadrics.PluckerKlein

abbrev Bivector := Fin 6 → ℝ

def euclideanStar (p : Bivector) : Bivector
  | 0 => p 5
  | 1 => -p 4
  | 2 => p 3
  | 3 => p 2
  | 4 => -p 1
  | _ => p 0

def bivInner (p q : Bivector) : ℝ := ∑ i, p i * q i

def kleinValue (p : Bivector) : ℝ :=
  p 0 * p 5 - p 1 * p 4 + p 2 * p 3

def selfDual (p : Bivector) : Bivector := (1 / 2 : ℝ) • (p + euclideanStar p)
def antiSelfDual (p : Bivector) : Bivector := (1 / 2 : ℝ) • (p - euclideanStar p)

theorem euclideanStar_sq (p : Bivector) : euclideanStar (euclideanStar p) = p := by
  ext i
  fin_cases i <;> simp [euclideanStar]

theorem star_pairing (p : Bivector) : bivInner p (euclideanStar p) = 2 * kleinValue p := by
  simp [bivInner, euclideanStar, kleinValue, Fin.sum_univ_succ]
  ring

theorem dual_parts_sum (p : Bivector) : selfDual p + antiSelfDual p = p := by
  ext i
  simp [selfDual, antiSelfDual]
  ring

theorem star_selfDual (p : Bivector) : euclideanStar (selfDual p) = selfDual p := by
  ext i
  fin_cases i <;> simp [euclideanStar, selfDual] <;> ring

theorem star_antiSelfDual (p : Bivector) : euclideanStar (antiSelfDual p) = -antiSelfDual p := by
  ext i
  fin_cases i <;> simp [euclideanStar, antiSelfDual] <;> ring

theorem dual_parts_orthogonal (p : Bivector) : bivInner (selfDual p) (antiSelfDual p) = 0 := by
  simp [bivInner, selfDual, antiSelfDual, euclideanStar, Fin.sum_univ_succ]
  ring

theorem klein_norm_difference (p : Bivector) :
    bivInner (selfDual p) (selfDual p) - bivInner (antiSelfDual p) (antiSelfDual p) =
      2 * kleinValue p := by
  simp [bivInner, selfDual, antiSelfDual, euclideanStar, kleinValue, Fin.sum_univ_succ]
  ring

def pluckerBiv (x y : Fin 4 → ℝ) : Bivector :=
  ![pluckerCoord x y 0 1, pluckerCoord x y 0 2, pluckerCoord x y 0 3,
    pluckerCoord x y 1 2, pluckerCoord x y 1 3, pluckerCoord x y 2 3]

theorem pluckerBiv_klein (x y : Fin 4 → ℝ) : kleinValue (pluckerBiv x y) = 0 := by
  exact plucker_klein_relation x y

theorem pluckerBiv_balanced (x y : Fin 4 → ℝ) :
    bivInner (selfDual (pluckerBiv x y)) (selfDual (pluckerBiv x y)) =
      bivInner (antiSelfDual (pluckerBiv x y)) (antiSelfDual (pluckerBiv x y)) := by
  have h := klein_norm_difference (pluckerBiv x y)
  rw [pluckerBiv_klein, mul_zero] at h
  exact sub_eq_zero.mp h

end InfoGeometry.ChiralPlabic
