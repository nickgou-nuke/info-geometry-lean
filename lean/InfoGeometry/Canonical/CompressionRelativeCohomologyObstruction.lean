/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/

import InfoGeometry.OperatorAlgebra.PeirceCompressionCurvature
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# A real matrix obstruction to compression horizontality

The ordered compression is the existing `compressedGram`. An explicit
skew-symmetric direction and an explicit symmetric direction are both tangent
to the rank-one projector, but their reverse alternating compression has trace
`-2`. Consequently this trace does not vanish whenever the first argument is
skew-symmetric.

The last identity records the finite trace primitive's sign directly as a
matrix identity. No relative cohomology structure or global symmetric space
is introduced.
-/

noncomputable section

namespace InfoGeometry.Canonical.CompressionRelativeCohomologyObstruction

open InfoGeometry.OperatorAlgebra.PeirceCompressionCurvature

abbrev Mat₂ := Matrix (Fin 2) (Fin 2) ℝ

/-- Projection onto the first real coordinate. -/
def P : Mat₂ := !![1, 0; 0, 0]

/-- A real skew-symmetric, trace-zero direction. -/
def J : Mat₂ := !![0, 1; -1, 0]

/-- A real symmetric, trace-zero direction. -/
def S : Mat₂ := !![0, 1; 1, 0]

/-- The two concrete directions do not commute under native matrix multiplication. -/
theorem J_mul_S_ne_S_mul_J : J * S ≠ S * J := by
  intro h
  have h00 := congrArg (fun M : Mat₂ => M 0 0) h
  norm_num [J, S, Matrix.mul_apply, Fin.sum_univ_two] at h00

theorem P_idempotent : P * P = P := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [P, Matrix.mul_apply, Fin.sum_univ_two]

theorem P_transpose : P.transpose = P := by
  ext i j
  fin_cases i <;> fin_cases j <;> norm_num [P, Matrix.transpose_apply]

theorem J_transpose : J.transpose = -J := by
  ext i j
  fin_cases i <;> fin_cases j <;> norm_num [J, Matrix.transpose_apply]

theorem J_trace : Matrix.trace J = 0 := by
  norm_num [J, Matrix.trace, Fin.sum_univ_two]

theorem S_transpose : S.transpose = S := by
  ext i j
  fin_cases i <;> fin_cases j <;> norm_num [S, Matrix.transpose_apply]

theorem S_trace : Matrix.trace S = 0 := by
  norm_num [S, Matrix.trace, Fin.sum_univ_two]

theorem J_tangent : P * J + J * P = J := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [P, J, Matrix.mul_apply, Fin.sum_univ_two]

theorem S_tangent : P * S + S * P = S := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [P, S, Matrix.mul_apply, Fin.sum_univ_two]

/-- The native compression reads the two ordered off-diagonal entries. -/
theorem compressedGram_coordinates (X Y : Mat₂) :
    compressedGram P X Y = !![X 0 1 * Y 1 0, 0; 0, 0] := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp only [compressedGram, Matrix.mul_apply, Fin.sum_univ_two, Matrix.sub_apply,
      Matrix.one_apply] <;> norm_num [P]

theorem compressedGram_S_J : compressedGram P S J = -P := by
  rw [compressedGram_coordinates]
  ext i j
  fin_cases i <;> fin_cases j <;> norm_num [P, S, J]

theorem compressedGram_J_S : compressedGram P J S = P := by
  rw [compressedGram_coordinates]
  ext i j
  fin_cases i <;> fin_cases j <;> norm_num [P, S, J]

theorem trace_reverseGram_J_S :
    Matrix.trace (compressedGram P S J - compressedGram P J S) = -2 := by
  rw [compressedGram_S_J, compressedGram_J_S]
  norm_num [P, Matrix.trace, Fin.sum_univ_two]

theorem trace_P_mul (X : Mat₂) : Matrix.trace (P * X) = X 0 0 := by
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Fin.sum_univ_two]
  simp [P]

theorem trace_P_J : Matrix.trace (P * J) = 0 := by
  rw [trace_P_mul]
  norm_num [J]

/-- Skew-symmetry of the first input does not imply horizontality. -/
theorem not_horizontal_on_skew :
    ¬ (∀ X Y : Mat₂, X.transpose = -X →
      Matrix.trace (compressedGram P Y X - compressedGram P X Y) = 0) := by
  intro h
  have hzero := h J S J_transpose
  rw [trace_reverseGram_J_S] at hzero
  norm_num at hzero

/-- The reverse ordered trace equals the negative compressed commutator trace
for all real two-by-two matrices, with no tangent assumptions. -/
theorem trace_reverseGram_eq_neg_trace_commutator (X Y : Mat₂) :
    Matrix.trace (compressedGram P Y X - compressedGram P X Y) =
      -Matrix.trace (P * (X * Y - Y * X)) := by
  rw [compressedGram_coordinates Y X, compressedGram_coordinates X Y,
    trace_P_mul]
  simp [Matrix.trace, Matrix.mul_apply, Fin.sum_univ_two]
  ring

end InfoGeometry.Canonical.CompressionRelativeCohomologyObstruction
