/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import InfoGeometry.Algebra.Cl11OSp12
import Mathlib.LinearAlgebra.CliffordAlgebra.Contraction

set_option autoImplicit false

/-!
# Counterexample audit for the conditional `osp` closure surface

This file records a concrete failure of `OSpSuperchargeClosure` for the unit
choices of its two Clifford-algebra parameters. The local CAR theorem makes
the left side equal to `1`, whereas the stated target is `2`. Thus the
conditional readback theorem in `Cl11OSp12` does not establish that closure
from the Clifford relations.
-/

namespace InfoGeometry.Algebra.Cl11OSp12CounterexampleAudit

open InfoGeometry.Algebra.Cl11OSp12

theorem unit_parameters_do_not_satisfy_OSpSuperchargeClosure :
    ¬ OSpSuperchargeClosure (1 : CliffordAlgebra q11) 1 := by
  intro h
  change Gplus 1 1 * Gminus 1 1 + Gminus 1 1 * Gplus 1 1 = 2 * 1 * 1 at h
  dsimp [Gplus, Gminus] at h
  simp only [one_mul, mul_one] at h
  rw [anticomm_bbdag] at h
  haveI : Nontrivial (CliffordAlgebra q11) :=
    (CliffordAlgebra.equivExterior q11).symm.injective.nontrivial
  have hone : (1 : CliffordAlgebra q11) = 1 + 1 := by
    calc
      (1 : CliffordAlgebra q11) = 2 := h
      _ = 1 + 1 := by norm_num
  have hcancel : (1 : CliffordAlgebra q11) + 0 = 1 + 1 := by
    calc
      (1 : CliffordAlgebra q11) + 0 = 1 := add_zero _
      _ = 1 + 1 := hone
  have h01 : (0 : CliffordAlgebra q11) = 1 := add_left_cancel hcancel
  exact zero_ne_one h01

end InfoGeometry.Algebra.Cl11OSp12CounterexampleAudit
