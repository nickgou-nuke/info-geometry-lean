/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import Mathlib

set_option autoImplicit false

namespace InfoGeometry.Canonical.ExponentialRemainderBregman

/-- The elementary convexity remainder of the exponential,
`e^x - 1 - x >= 0`; this is the scalar inequality that lifts (by spectral
calculus) to positivity of Araki relative entropy. -/
theorem exp_sub_one_sub_self_nonneg (x : ℝ) :
    0 ≤ Real.exp x - 1 - x := by
  have h := Real.add_one_le_exp x
  linarith

/-- The nonnegative quadratic kernel `(e^x - 1 - x) / x^2 >= 0`, whose
symmetrization across eigenvalue ratios produces the BKM logarithmic mean. -/
theorem exp_remainder_kernel_nonneg (x : ℝ) :
    0 ≤ (Real.exp x - 1 - x) / x ^ 2 := by
  apply div_nonneg (exp_sub_one_sub_self_nonneg x) (sq_nonneg x)

/-- The Bregman remainder of the exponential generator,
`e^y - e^x - e^x (y - x) >= 0`, is nonnegative by convexity of `exp`.  This is
the exact three-term (`0th`, `1st`, remainder) structure whose trace gives
Araki relative entropy. -/
theorem exp_bregman_nonneg (x y : ℝ) :
    0 ≤ Real.exp y - Real.exp x - Real.exp x * (y - x) := by
  have h := exp_sub_one_sub_self_nonneg (y - x)
  have hexp : 0 ≤ Real.exp x := (Real.exp_pos x).le
  have heq : Real.exp y = Real.exp x * Real.exp (y - x) := by
    rw [← Real.exp_add]
    congr 1
    ring
  rw [heq]
  have hfactor :
      Real.exp x * Real.exp (y - x) - Real.exp x - Real.exp x * (y - x) =
        Real.exp x * (Real.exp (y - x) - 1 - (y - x)) := by
    ring
  rw [hfactor]
  exact mul_nonneg hexp h

/-- Vanishing of the remainder at first order: the Bregman remainder and its
gradient in `y` vanish at `y = x`, so the leading term is quadratic. -/
theorem exp_bregman_self (x : ℝ) :
    Real.exp x - Real.exp x - Real.exp x * (x - x) = 0 := by
  ring

end InfoGeometry.Canonical.ExponentialRemainderBregman