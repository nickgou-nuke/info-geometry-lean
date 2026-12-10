/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import Mathlib.Data.Matrix.Basic
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Data.Fin.Basic
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# Exact planar strain–vorticity interaction

For a symmetric two-dimensional matrix and a skew matrix, the Jordan product
is the trace of the symmetric factor times the skew factor. Thus it vanishes
for trace-free strain. This is a finite matrix identity, not a statement of
the two-dimensional Euler regularity theorem.
-/

namespace InfoGeometry.Analysis.PlanarStrainVorticity

open Matrix

section GenericRing

variable {R : Type*} [CommRing R]

/-- A general symmetric two by two matrix with diagonal entries `a` and `d`. -/
def planarStrain (a b d : R) : Matrix (Fin 2) (Fin 2) R :=
  Matrix.of fun i j => if i = 0 then (if j = 0 then a else b) else (if j = 0 then b else d)

/-- A skew two by two matrix with upper-right entry `-w`. -/
def planarVorticity (w : R) : Matrix (Fin 2) (Fin 2) R :=
  Matrix.of fun i j => if i = 0 then (if j = 0 then 0 else -w) else (if j = 0 then w else 0)

/-- In dimension two, the strain–vorticity anticommutator is the trace of the
strain times the vorticity matrix. -/
theorem planar_anticommutator_eq_trace_smul (a b d w : R) :
    planarStrain a b d * planarVorticity w +
        planarVorticity w * planarStrain a b d =
      Matrix.trace (planarStrain a b d) • planarVorticity w := by
  have htrace : Matrix.trace (planarStrain a b d) = a + d := by
    simp [Matrix.trace, planarStrain, Fin.sum_univ_two]
  rw [htrace]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [planarStrain, planarVorticity, Matrix.mul_apply,
      Fin.sum_univ_two] <;> ring

/-- Trace-free planar strain has zero strain–vorticity anticommutator. -/
theorem planar_anticommutator_eq_zero_of_trace_zero
    (a b d w : R) (htrace : a + d = 0) :
    planarStrain a b d * planarVorticity w +
        planarVorticity w * planarStrain a b d = 0 := by
  rw [planar_anticommutator_eq_trace_smul]
  rw [show Matrix.trace (planarStrain a b d) = a + d by
    simp [Matrix.trace, planarStrain, Fin.sum_univ_two], htrace]
  simp

end GenericRing

/-- Planar strain and vorticity do not commute over any nontrivial commutative ring. -/
theorem planarStrain_planarVorticity_noncommute {R : Type*} [CommRing R] [Nontrivial R] :
    ∃ S W : Matrix (Fin 2) (Fin 2) R, S * W ≠ W * S := by
  refine ⟨planarStrain 1 0 0, planarVorticity 1, ?_⟩
  intro h
  have h01 := congrArg (fun M => M 0 1) h
  simp [planarStrain, planarVorticity, Matrix.mul_apply] at h01

end InfoGeometry.Analysis.PlanarStrainVorticity
