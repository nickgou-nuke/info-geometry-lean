/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
module

public import InfoGeometry.Restored436.Digit436.Incidence
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv

@[expose] public section

/-!
# Mixed variation of the real logarithm

On either component of the real nonzero locus, Real.log computes the
logarithm of absolute value. The two variations are independent.
-/

set_option autoImplicit false
namespace InfoGeometry.Arithmetic.Incidence

variable {ι : Type*} [Fintype ι]

/-- The algebraic pairing is the mixed derivative on representatives. -/
theorem mixed_log (z w u v : ι → ℝ) (h : dotProduct z w ≠ 0) :
    HasDerivAt (fun t : ℝ => deriv (fun s : ℝ =>
      Real.log (dotProduct (z + s • u) (w + t • v))) 0) (mixed z w h u v) 0 := by
  have hd (r : ι → ℝ) : HasDerivAt (fun t : ℝ => dotProduct r (w + t • v))
      (dotProduct r v) 0 := by
    simpa [dotProduct_add, dotProduct_smul, smul_eq_mul] using
      (((hasDerivAt_id' (0 : ℝ)).mul_const (dotProduct r v)).const_add (dotProduct r w))
  have h₀ : dotProduct z (w + (0 : ℝ) • v) ≠ 0 := by simpa
  have dq : HasDerivAt (fun t : ℝ => dotProduct u (w + t • v) / dotProduct z (w + t • v))
      (mixed z w h u v) 0 := by
    simpa [mixed] using (hd u).fun_div (hd z) h₀
  apply dq.congr_of_eventuallyEq
  filter_upwards [(hd z).continuousAt.eventually_ne h₀] with t ht
  have ds : HasDerivAt (fun s : ℝ => dotProduct (z + s • u) (w + t • v))
      (dotProduct u (w + t • v)) 0 := by
    simpa only [add_dotProduct, smul_dotProduct, smul_eq_mul, one_mul] using
      (((hasDerivAt_id' (0 : ℝ)).mul_const (dotProduct u (w + t • v))).const_add
        (dotProduct z (w + t • v)))
  simpa using (ds.log (by simpa using ht)).deriv

end InfoGeometry.Arithmetic.Incidence
