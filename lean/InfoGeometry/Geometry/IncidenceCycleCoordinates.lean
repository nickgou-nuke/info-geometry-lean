/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import InfoGeometry.Geometry.IncidenceTripleRatio
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.FinCases

/-!
# Normalization and logarithms of the incidence cycles

With all six off-diagonal entries nonzero, row and column rescaling puts
a diagonal-free matrix into a canonical form. The one remaining entry
is the triple ratio. On the positive chart its logarithm is the alternating
sum of the six edge logarithms.
-/

namespace InfoGeometry.Geometry.IncidenceCycleCoordinates

open Matrix
open InfoGeometry.Geometry.IncidenceTripleRatio

variable {K : Type*} [Field K]

/-- Five entries on the connected spanning path are set to one. -/
def normalForm (t : K) : Matrix (Fin 3) (Fin 3) K :=
  !![0, 1, 1; 1, 0, t; 1, 1, 0]

/-- Gauge fixed by holding row zero unchanged. -/
def rowGauge (C : Matrix (Fin 3) (Fin 3) K) : Fin 3 → K :=
  ![1, C 0 1 * C 2 0 / (C 1 0 * C 2 1), C 0 1 / C 2 1]

def colGauge (C : Matrix (Fin 3) (Fin 3) K) : Fin 3 → K :=
  ![C 2 1 / (C 0 1 * C 2 0), (C 0 1)⁻¹, (C 0 2)⁻¹]

theorem rowGauge_ne_zero (C : Matrix (Fin 3) (Fin 3) K)
    (h : ∀ i j, i ≠ j → C i j ≠ 0) (i : Fin 3) : rowGauge C i ≠ 0 := by
  fin_cases i
  · exact one_ne_zero
  · exact div_ne_zero (mul_ne_zero (h 0 1 (by decide)) (h 2 0 (by decide)))
      (mul_ne_zero (h 1 0 (by decide)) (h 2 1 (by decide)))
  · exact div_ne_zero (h 0 1 (by decide)) (h 2 1 (by decide))

theorem colGauge_ne_zero (C : Matrix (Fin 3) (Fin 3) K)
    (h : ∀ i j, i ≠ j → C i j ≠ 0) (i : Fin 3) : colGauge C i ≠ 0 := by
  fin_cases i
  · exact div_ne_zero (h 2 1 (by decide))
      (mul_ne_zero (h 0 1 (by decide)) (h 2 0 (by decide)))
  · exact inv_ne_zero (h 0 1 (by decide))
  · exact inv_ne_zero (h 0 2 (by decide))

/-- An explicit row and column gauge sends the pairing matrix to its representative. -/
theorem normalize (C : Matrix (Fin 3) (Fin 3) K)
    (hd : ∀ i, C i i = 0) (h : ∀ i j, i ≠ j → C i j ≠ 0) :
    diagonal (rowGauge C) * C * diagonal (colGauge C) = normalForm (ratio C) := by
  have h01 := h 0 1 (by decide)
  have h02 := h 0 2 (by decide)
  have h10 := h 1 0 (by decide)
  have h20 := h 2 0 (by decide)
  have h21 := h 2 1 (by decide)
  ext i j
  rw [mul_diagonal, diagonal_mul]
  fin_cases i <;> fin_cases j <;>
    simp [rowGauge, colGauge, normalForm, ratio, forward, reverse, hd,
      Matrix.of_apply] <;>
    field_simp [h01, h02, h10, h20, h21]

@[simp] theorem ratio_normalForm (t : K) : ratio (normalForm t) = t := by
  simp [ratio, forward, reverse, normalForm, Matrix.of_apply]

/-- Passing to the canonical representative twice gives the same result. -/
theorem normalForm_idempotent (C : Matrix (Fin 3) (Fin 3) K) :
    normalForm (ratio (normalForm (ratio C))) = normalForm (ratio C) := by
  rw [ratio_normalForm]

/-- Equal ratios characterize equality of the two explicitly normalized matrices. -/
theorem normalized_eq_iff (C D : Matrix (Fin 3) (Fin 3) K)
    (hdC : ∀ i, C i i = 0) (hdD : ∀ i, D i i = 0)
    (hC : ∀ i j, i ≠ j → C i j ≠ 0) (hD : ∀ i j, i ≠ j → D i j ≠ 0) :
    diagonal (rowGauge C) * C * diagonal (colGauge C) =
      diagonal (rowGauge D) * D * diagonal (colGauge D) ↔ ratio C = ratio D := by
  rw [normalize C hdC hC, normalize D hdD hD]
  constructor
  · intro he
    simpa only [ratio_normalForm] using congrArg ratio he
  · exact congrArg normalForm

/-- The two product orders have different (0,2) entries for distinct parameters. -/
theorem normalForms_do_not_commute (s t : K) (hst : s ≠ t) :
    normalForm s * normalForm t ≠ normalForm t * normalForm s := by
  intro hm
  have he := congrArg (fun M : Matrix (Fin 3) (Fin 3) K => M 0 2) hm
  apply hst
  simpa [normalForm, Matrix.mul_apply, Fin.sum_univ_three] using he.symm

section Positive

/-- Directed log ratio on the positive chart. -/
noncomputable def logCycle (C : Matrix (Fin 3) (Fin 3) ℝ) : ℝ := Real.log (ratio C)

theorem cycles_pos (C : Matrix (Fin 3) (Fin 3) ℝ)
    (h : ∀ i j, i ≠ j → 0 < C i j) : 0 < forward C ∧ 0 < reverse C :=
  ⟨mul_pos (mul_pos (h 0 1 (by decide)) (h 1 2 (by decide))) (h 2 0 (by decide)),
   mul_pos (mul_pos (h 0 2 (by decide)) (h 2 1 (by decide))) (h 1 0 (by decide))⟩

theorem det_pos (C : Matrix (Fin 3) (Fin 3) ℝ)
    (hd : ∀ i, C i i = 0) (h : ∀ i j, i ≠ j → 0 < C i j) : 0 < C.det := by
  rw [det_eq_cycles C hd]
  exact add_pos (cycles_pos C h).1 (cycles_pos C h).2

theorem logCycle_transpose (C : Matrix (Fin 3) (Fin 3) ℝ) :
    logCycle C.transpose = -logCycle C := by
  rw [logCycle, ratio_transpose, Real.log_inv, logCycle]

theorem logCycle_rescale (C : Matrix (Fin 3) (Fin 3) ℝ) (r c : Fin 3 → ℝ)
    (hr : ∀ i, r i ≠ 0) (hc : ∀ i, c i ≠ 0) :
    logCycle (diagonal r * C * diagonal c) = logCycle C := by
  rw [logCycle, ratio_rescale C r c hr hc, logCycle]

theorem logCycle_eq_signed_sum (C : Matrix (Fin 3) (Fin 3) ℝ)
    (h : ∀ i j, i ≠ j → 0 < C i j) :
    logCycle C = Real.log (C 0 1) + Real.log (C 1 2) + Real.log (C 2 0) -
      (Real.log (C 0 2) + Real.log (C 2 1) + Real.log (C 1 0)) := by
  obtain ⟨hf, hb⟩ := cycles_pos C h
  have h01 := (h 0 1 (by decide)).ne'
  have h02 := (h 0 2 (by decide)).ne'
  have h12 := (h 1 2 (by decide)).ne'
  have h21 := (h 2 1 (by decide)).ne'
  rw [logCycle, ratio, Real.log_div hf.ne' hb.ne', forward, reverse,
    Real.log_mul (mul_ne_zero h01 h12) (h 2 0 (by decide)).ne',
    Real.log_mul (mul_ne_zero h02 h21) (h 1 0 (by decide)).ne',
    Real.log_mul h01 h12, Real.log_mul h02 h21]

theorem logCycle_eq_zero_iff (C : Matrix (Fin 3) (Fin 3) ℝ)
    (h : ∀ i j, i ≠ j → 0 < C i j) : logCycle C = 0 ↔ forward C = reverse C := by
  obtain ⟨hf, hb⟩ := cycles_pos C h
  constructor
  · intro he
    exact (div_eq_one_iff_eq hb.ne').mp (Real.eq_one_of_pos_of_log_eq_zero (div_pos hf hb) he)
  · intro he
    rw [logCycle, ratio, he, div_self hb.ne', Real.log_one]

end Positive

end InfoGeometry.Geometry.IncidenceCycleCoordinates
