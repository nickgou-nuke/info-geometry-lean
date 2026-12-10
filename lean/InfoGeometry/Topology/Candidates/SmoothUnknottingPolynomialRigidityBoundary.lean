/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import InfoGeometry.Tessellation.NilpotentFlow
import Mathlib.Algebra.Polynomial.Basic
import Mathlib.Tactic

set_option autoImplicit false

/-!
# A nilpotent boundary for polynomial trace rigidity

Over a domain, a product of polynomials equal to a nonzero constant forces
both factors to be constant. Over a ring with nonzero square-zero elements,
that conclusion fails: `1 + C e * X` has inverse `1 - C e * X` and is
nonconstant. This candidate records the boundary explicitly, using the
repository's existing square-zero unit constructor. It is not used to weaken
the field hypotheses of the figure-eight rigidity theorem.
-/

namespace InfoGeometry.Topology.Candidates.SmoothUnknottingPolynomialRigidityBoundary

open Polynomial

variable {R : Type*} [CommRing R]

/-- A nonzero square-zero coefficient produces a nonconstant polynomial unit. -/
theorem exists_nonconstant_polynomial_unit_of_square_zero
    {e : R} (he : e ≠ 0) (he2 : e ^ 2 = 0) :
    ∃ p : R[X], IsUnit p ∧ ∀ c : R, p ≠ C c := by
  let n : R[X] := C e * X
  have hn : n * n = 0 := by
    have hC : C e * C e = 0 := by
      rw [← C_mul, ← pow_two, he2]
      simp
    dsimp [n]
    calc
      (C e * X) * (C e * X) = (C e * C e) * (X * X) := by ring
      _ = 0 := by rw [hC]; simp
  let u := InfoGeometry.Tessellation.oneAddSquareZeroUnit n hn
  refine ⟨1 + n, ⟨u, rfl⟩, ?_⟩
  intro c hc
  apply he
  have hzero := congrArg (fun q : R[X] => q.eval 0) hc
  have hone := congrArg (fun q : R[X] => q.eval 1) hc
  have hzero' : (1 : R) = c := by simpa [n] using hzero
  have hone' : (1 : R) + e = c := by simpa [n] using hone
  have hconst : (1 : R) + e = 1 := hone'.trans hzero'.symm
  simpa using hconst

/-- Concrete witness over `ZMod 4`: the nonconstant polynomial `1 + 2X` is a
unit with inverse `1 - 2X`. -/
theorem zmod4_nonconstant_polynomial_unit :
    ∃ p : (ZMod 4)[X], IsUnit p ∧ ∀ c : ZMod 4, p ≠ C c := by
  exact exists_nonconstant_polynomial_unit_of_square_zero
    (R := ZMod 4) (e := 2) (by decide) (by decide)

end InfoGeometry.Topology.Candidates.SmoothUnknottingPolynomialRigidityBoundary
