/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/

import Mathlib.LinearAlgebra.Matrix.Rank

/-!
# Finite Hankel-window rank bounds

This module proves the finite-dimensional factorization bound for sampled
Hankel windows. It does not identify infinite Hankel rank with minimal linear
realization dimension; that theorem requires additional sequence-level
construction and compatibility results.
-/

namespace Omega.POM

/-- The rectangular finite Hankel window sampled from a scalar sequence. -/
def hankelWindow {k : Type*} [Field k] (a : ℕ → k) (rows cols : ℕ) :
    Matrix (Fin rows) (Fin cols) k :=
  fun i j => a (i.1 + j.1)

/-- A sampled Hankel window factors through a finite intermediate coordinate
space of the specified width. -/
def hankelWindowFactorsThrough {k : Type*} [Field k]
    (a : ℕ → k) (rows cols width : ℕ) : Prop :=
  ∃ left : Matrix (Fin rows) (Fin width) k,
    ∃ right : Matrix (Fin width) (Fin cols) k,
      hankelWindow a rows cols = left * right

/-- Any factorization of a finite Hankel window through width `d` bounds its
matrix rank by `d`. This is a finite-window statement; it makes no claim about
the rank or minimal realization dimension of the infinite Hankel operator. -/
theorem hankelWindow_rank_le_factor_width {k : Type*} [Field k]
    (a : ℕ → k) (rows cols width : ℕ)
    (hfactor : hankelWindowFactorsThrough a rows cols width) :
    (hankelWindow a rows cols).rank ≤ width := by
  rcases hfactor with ⟨left, right, hwindow⟩
  rw [hwindow]
  exact (Matrix.rank_mul_le_left left right).trans (Matrix.rank_le_width left)

end Omega.POM

#print axioms Omega.POM.hankelWindow_rank_le_factor_width
