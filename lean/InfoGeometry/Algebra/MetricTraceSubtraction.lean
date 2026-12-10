/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import Mathlib.Data.Matrix.Basic
set_option autoImplicit false

open scoped BigOperators

namespace InfoGeometry.Algebra.MetricTraceSubtraction

/-- A covariant tensor obtained by subtracting a scalar multiple of a metric. -/
def traceAdjustedTensor {A ι : Type*} [CommRing A]
    (g Q : ι → ι → A) (c s : A) (i j : ι) : A :=
  Q i j - c * g i j * s

/-- Contracting a metric-subtracted tensor changes the trace by the contracted
metric dimension. The diagonal metric contraction identity is explicit. -/
theorem weighted_trace_adjustment {A ι : Type*} [CommRing A]
    [Fintype ι] [DecidableEq ι]
    (ε : ι → A) (g Q : ι → ι → A) (c s : A)
    (hmetric : ∀ i j, ε i * g i j = if i = j then 1 else 0) :
    (∑ i, ε i * traceAdjustedTensor g Q c s i i) =
      (∑ i, ε i * Q i i) - (Fintype.card ι : A) * c * s := by
  unfold traceAdjustedTensor
  simp_rw [mul_sub]
  rw [Finset.sum_sub_distrib]
  congr 1
  calc
    (∑ i, ε i * (c * g i i * s)) = ∑ i, c * s := by
      apply Finset.sum_congr rfl
      intro i hi
      calc
        ε i * (c * g i i * s) = (ε i * g i i) * (c * s) := by ring
        _ = c * s := by
          rw [hmetric i i]
          simp
    _ = (Fintype.card ι : A) * c * s := by
      simp [Finset.sum_const, nsmul_eq_mul]
      ring

end InfoGeometry.Algebra.MetricTraceSubtraction
