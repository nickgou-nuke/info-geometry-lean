/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/

import Mathlib.Tactic
import Mathlib.Data.Int.Basic
set_option autoImplicit false

set_option maxHeartbeats 400000

open Int

namespace InfoGeometry.Algebra

namespace Su4Irrep

/-- Baryon number: A = n14 + n24 + n34 + n44 -/
def baryonNumber (n14 n24 n34 n44 : Nat) : Nat :=
  n14 + n24 + n34 + n44

/-- Quadratic Casimir eigenvalue ⟨C₂⟩ for U(4) irrep, equation (6) from arxiv 2611.30958:
    ⟨C₂⟩ = n14(n14+3) + n24(n24+1) + n34(n34-1) + n44(n44-3)
-/
def casimir2 (n14 n24 n34 n44 : Nat) : Nat :=
  n14 * (n14 + 3) + n24 * (n24 + 1) + n34 * (n34 - 1) + n44 * (n44 - 3)

/-- The cubic Casimir eigenvalue ⟨C₃⟩ for U(4) irrep, equation (7) from arxiv 2611.30958 -/
def casimir3 (n14 n24 n34 n44 : Nat) : Int :=
  (n14 : ℤ) * 9 - (n24 : ℤ) - (n34 : ℤ) * 5 - (n44 : ℤ) * 3 -
  (n14 : ℤ) * ((n24 : ℤ) + (n34 : ℤ) + (n44 : ℤ)) -
  (n24 : ℤ) * ((n34 : ℤ) + (n44 : ℤ)) - (n34 : ℤ) * (n44 : ℤ) +
  6 * (n14 : ℤ) + 3 * (n24 : ℤ) - 3 * (n44 : ℤ)

/-- Wigner Dynkin label P for U(4) irrep from n14 n24 n34 n44 -/
def wigner_P (n14 n24 n34 n44 : Nat) : ℤ :=
  ((n14 : ℤ) + (n24 : ℤ) - (n34 : ℤ) - (n44 : ℤ)) / 2

/-- Wigner Dynkin label P′ for U(4) irrep from n14 n24 n34 n44 -/
def wigner_P' (n14 n24 n34 n44 : Nat) : ℤ :=
  ((n14 : ℤ) - (n24 : ℤ) + (n34 : ℤ) - (n44 : ℤ)) / 2

/-- Wigner Dynkin label P″ for U(4) irrep from n14 n24 n34 n44 -/
def wigner_P'' (n14 n24 n34 n44 : Nat) : ℤ :=
  ((n14 : ℤ) - (n24 : ℤ) - (n34 : ℤ) + (n44 : ℤ)) / 2

/-- Draayer Dynkin label P for U(4) irrep from n14 n24 n34 n44 -/
def draayer_P (n14 n24 n34 n44 : Nat) : ℤ :=
  (n14 : ℤ) - (n24 : ℤ)

/-- Draayer Dynkin label P′ for U(4) irrep from n14 n24 n34 n44 -/
def draayer_P' (n14 n24 n34 n44 : Nat) : ℤ :=
  (n24 : ℤ) - (n34 : ℤ)

/-- Draayer Dynkin label P″ for U(4) irrep from n14 n24 n34 n44 -/
def draayer_P'' (n14 n24 n34 n44 : Nat) : ℤ :=
  (n34 : ℤ) - (n44 : ℤ)

/-- Verify: quadratic Casimir 2 definition by reflexivity -/
theorem casimir2_def (n14 n24 n34 n44 : Nat) :
  casimir2 n14 n24 n34 n44 = n14 * (n14 + 3) + n24 * (n24 + 1) + n34 * (n34 - 1) + n44 * (n44 - 3) := rfl

/-- Verify: cubic Casimir 3 definition by reflexivity -/
theorem casimir3_def (n14 n24 n34 n44 : Nat) :
  casimir3 n14 n24 n34 n44 = (n14 : ℤ) * 9 - (n24 : ℤ) - (n34 : ℤ) * 5 - (n44 : ℤ) * 3 -
    (n14 : ℤ) * ((n24 : ℤ) + (n34 : ℤ) + (n44 : ℤ)) -
    (n24 : ℤ) * ((n34 : ℤ) + (n44 : ℤ)) - (n34 : ℤ) * (n44 : ℤ) +
    6 * (n14 : ℤ) + 3 * (n24 : ℤ) - 3 * (n44 : ℤ) := rfl

/-- Example: Wigner P for [1,1,0,0] = (1+1-0-0)/2 = 1 -/
theorem wigner_P_ex_1100 : wigner_P 1 1 0 0 = 1 := by norm_num [wigner_P]

/-- Example: Draayer P for [1,1,0,0] = 1 - 1 = 0 -/
theorem draayer_P_ex_1100 : draayer_P 1 1 0 0 = 0 := by simp [draayer_P]

/-- Example: Wigner P for [2,1,0,0] = (2+1-0-0)/2 = 1 -/
theorem wigner_P_ex_2100 : wigner_P 2 1 0 0 = 1 := by norm_num [wigner_P]

/-- Example: baryon number for U(4) irrep [1,1,0,0] = 2 -/
theorem baryon_ex_1100 : baryonNumber 1 1 0 0 = 2 := by norm_num [baryonNumber]

/-- Example: quadratic Casimir for U(4) irrep [1,1,0,0] = 1*4 + 1*2 + 0*(-1) + 0*(-3) = 6 -/
theorem casimir2_ex_1100 : casimir2 1 1 0 0 = 6 := by norm_num [casimir2]

/-- Example: quadratic Casimir for U(4) irrep [2,1,0,0] = 2*5 + 1*2 + 0*(-1) + 0*(-3) = 12 -/
theorem casimir2_ex_2100 : casimir2 2 1 0 0 = 12 := by norm_num [casimir2]

end Su4Irrep

end InfoGeometry.Algebra
