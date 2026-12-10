/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import Omega.Zeta.SyncKernelPalindrome
set_option autoImplicit false

/-!
Candidate repair near the unsupported `syncKernel_perron_root` seed.

This file states only an exact algebraic fact about the concrete integer
polynomial `syncPolyS2`; it makes no claim that this polynomial is a kernel
characteristic polynomial or that its roots are Perron eigenvalues.
-/

namespace Omega.Zeta.Candidates

private theorem syncPolyS2_cubic_factor_ne_zero (w : ℤ) :
    w ^ 3 - w ^ 2 + w + 1 ≠ 0 := by
  intro h
  let q : ℤ := w / 3
  let r : ℤ := w % 3
  have hw : w = 3 * q + r := by
    dsimp [q, r]
    omega
  have hr : r = 0 ∨ r = 1 ∨ r = 2 := by
    dsimp [r]
    omega
  rcases hr with hr | hr | hr
  · have hform : w ^ 3 - w ^ 2 + w + 1 =
        3 * (9 * q ^ 3 - 3 * q ^ 2 + q) + 1 := by rw [hw, hr]; ring
    rw [h] at hform
    omega
  · have hform : w ^ 3 - w ^ 2 + w + 1 =
        3 * (9 * q ^ 3 + 6 * q ^ 2 + 2 * q) + 2 := by rw [hw, hr]; ring
    rw [h] at hform
    omega
  · have hform : w ^ 3 - w ^ 2 + w + 1 =
        3 * (9 * q ^ 3 + 15 * q ^ 2 + 9 * q + 2) + 1 := by rw [hw, hr]; ring
    rw [h] at hform
    omega

private theorem three_mul_sub_one_ne_zero (w : ℤ) : 3 * w - 1 ≠ 0 := by
  omega

/-- Exact integer roots of the concrete polynomial from `SyncKernelPalindrome`.
    This is a polynomial-root theorem, with no spectral interpretation claimed. -/
theorem syncPolyS2_integer_roots_iff (w : ℤ) :
    Omega.Zeta.syncPolyS2 w = 0 ↔ w = 1 ∨ w = -1 := by
  constructor
  · intro h
    rw [Omega.Zeta.syncPolyS2_eq_factored] at h
    unfold Omega.Zeta.syncPolyS2_factored at h
    rcases mul_eq_zero.mp h with hprod | hcubic
    · rcases mul_eq_zero.mp hprod with hab | hthird
      · rcases mul_eq_zero.mp hab with hpos | hneg
        · exact Or.inl (sub_eq_zero.mp hpos)
        · exact Or.inr (by omega)
      · exact False.elim (three_mul_sub_one_ne_zero w hthird)
    · exact False.elim (syncPolyS2_cubic_factor_ne_zero w hcubic)
  · rintro (rfl | rfl) <;> norm_num [Omega.Zeta.syncPolyS2]

end Omega.Zeta.Candidates
