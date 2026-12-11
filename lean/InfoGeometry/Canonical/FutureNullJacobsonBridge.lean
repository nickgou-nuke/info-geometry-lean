/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/

import InfoGeometry.Geometry.RealMinkowskiCausalOrder
import InfoGeometry.Canonical.JacobsonMongeAmpereBridge

set_option autoImplicit false

/-!
# Future-null data as input to Jacobson's null-cone theorem

This module connects two existing finite-dimensional carriers: the closed
future causal cone on `Fin 4 → ℝ` and the null quadratic form used by
`jacobson_null_cone_proportionality`. Agreement of two symmetric forms on the
future-directed null cone suffices, because the quadratic evaluations are
unchanged by reversing a null vector.

This is a classical null-cone implication. It does not construct gravitational
null initial data, a reduced symplectic phase space, a quantum representation,
or a physical-state constraint kernel.
-/

noncomputable section

namespace InfoGeometry.Canonical.FutureNullJacobsonBridge

open InfoGeometry.Geometry.RealMinkowskiCausalOrder
open InfoGeometry.Canonical.JacobsonMongeAmpereBridge
open InfoGeometry.Canonical.RealPauliPfaffianKernel

private theorem minkowskiQuad_eq_intervalSq (k : Fin 4 → ℝ) :
    minkowskiQuad k = intervalSq (k 0) (k 1) (k 2) (k 3) := rfl

private theorem quadraticForm_neg (A : Matrix (Fin 4) (Fin 4) ℝ)
    (k : Fin 4 → ℝ) :
    dotProduct (-k) (A.mulVec (-k)) = dotProduct k (A.mulVec k) := by
  rw [Matrix.mulVec_neg]
  simp [dotProduct]

private theorem minkowskiMetric4_quadratic_eval (k : Fin 4 → ℝ) :
    dotProduct k (minkowskiMetric4.mulVec k) = minkowskiQuad k := by
  simp [minkowskiMetric4, minkowskiQuad, Matrix.mulVec, dotProduct,
    Fin.sum_univ_four, pow_two]
  ring_nf

/-- A concrete sharpness witness: the zero form and the Minkowski form agree
    on every null vector, but are unequal and have different traces. Thus the
    trace normalization in the uniqueness theorem supplies genuinely needed
    information rather than a proof wrapper. -/
theorem null_data_without_trace_does_not_determine_form :
    ∃ A B : Matrix (Fin 4) (Fin 4) ℝ,
      A.IsSymm ∧ B.IsSymm ∧
      (∀ k : Fin 4 → ℝ, minkowskiQuad k = 0 →
        dotProduct k (A.mulVec k) = dotProduct k (B.mulVec k)) ∧
      A ≠ B ∧ Matrix.trace A ≠ Matrix.trace B := by
  refine ⟨minkowskiMetric4, 0, ?_, ?_, ?_, ?_, ?_⟩
  · ext i j
    fin_cases i <;> fin_cases j <;> simp [minkowskiMetric4]
  · exact Matrix.isSymm_zero
  · intro k hk
    rw [minkowskiMetric4_quadratic_eval, hk]
    simp
  · intro h
    have h00 := congrFun (congrFun h 0) 0
    norm_num [minkowskiMetric4] at h00
  · norm_num [minkowskiMetric4, Matrix.trace, Fin.sum_univ_succ]

/-- Agreement on every closed-future null vector extends to every null vector.
    The zero-time case is covered by the closed cone, so the statement includes
    the cone apex without a punctured-cone exception. -/
theorem agreement_on_future_null_implies_agreement_on_all_null
    (A B : Matrix (Fin 4) (Fin 4) ℝ)
    (hFuture : ∀ k : Fin 4 → ℝ,
      FutureCausal k → intervalSq (k 0) (k 1) (k 2) (k 3) = 0 →
      dotProduct k (A.mulVec k) = dotProduct k (B.mulVec k)) :
    ∀ k : Fin 4 → ℝ, minkowskiQuad k = 0 →
      dotProduct k (A.mulVec k) = dotProduct k (B.mulVec k) := by
  intro k hk
  have hinterval : intervalSq (k 0) (k 1) (k 2) (k 3) = 0 := by
    rw [← minkowskiQuad_eq_intervalSq]
    exact hk
  by_cases htime : 0 ≤ k 0
  · apply hFuture k
    · exact ⟨htime, le_of_eq hinterval.symm⟩
    · exact hinterval
  · have hnegtime : 0 ≤ (-k) 0 := by simp; linarith
    have hneginterval : intervalSq ((-k) 0) ((-k) 1) ((-k) 2) ((-k) 3) = 0 := by
      simpa [intervalSq] using hinterval
    have hneg := hFuture (-k) ⟨hnegtime, le_of_eq hneginterval.symm⟩ hneginterval
    simpa only [quadraticForm_neg A k, quadraticForm_neg B k] using hneg

/-- Jacobson's finite-dimensional null-cone proportionality conclusion follows
    from data on the repository's closed future null cone. -/
theorem jacobson_proportionality_of_future_null_data
    (A B : Matrix (Fin 4) (Fin 4) ℝ)
    (hA : A.IsSymm) (hB : B.IsSymm)
    (hFuture : ∀ k : Fin 4 → ℝ,
      FutureCausal k → intervalSq (k 0) (k 1) (k 2) (k 3) = 0 →
      dotProduct k (A.mulVec k) = dotProduct k (B.mulVec k)) :
    A = B + (A 0 0 - B 0 0) • minkowskiMetric4 := by
  apply jacobson_null_cone_proportionality A B hA hB
  exact agreement_on_future_null_implies_agreement_on_all_null A B hFuture

/-- Trace normalization eliminates the conformal scalar from an already
    established Jacobson proportionality conclusion. This is the precise
    dependency needed by the synthesis graph. -/
theorem trace_normalization_of_jacobson_proportionality
    (A B : Matrix (Fin 4) (Fin 4) ℝ)
    (hprop : A = B + (A 0 0 - B 0 0) • minkowskiMetric4)
    (htrace : Matrix.trace A = Matrix.trace B) : A = B := by
  have heta : Matrix.trace minkowskiMetric4 = -2 := by
    norm_num [minkowskiMetric4, Matrix.trace, Fin.sum_univ_succ]
  have htr : Matrix.trace A = Matrix.trace B +
      (A 0 0 - B 0 0) * Matrix.trace minkowskiMetric4 := by
    calc
      Matrix.trace A = Matrix.trace (B + (A 0 0 - B 0 0) • minkowskiMetric4) :=
        congrArg Matrix.trace hprop
      _ = Matrix.trace B + (A 0 0 - B 0 0) * Matrix.trace minkowskiMetric4 := by
        simp [Matrix.trace_add, Matrix.trace_smul]
  have hc : A 0 0 - B 0 0 = 0 := by
    rw [heta, htrace] at htr
    linarith
  rw [hprop, hc, zero_smul, add_zero]

/-- Future-directed null data plus equal coordinate traces determines the
    symmetric form exactly. The result remains finite-dimensional form
    uniqueness, not a derivation of gravitational dynamics. -/
theorem jacobson_equality_of_future_null_data_of_trace_eq
    (A B : Matrix (Fin 4) (Fin 4) ℝ)
    (hA : A.IsSymm) (hB : B.IsSymm)
    (hFuture : ∀ k : Fin 4 → ℝ,
      FutureCausal k → intervalSq (k 0) (k 1) (k 2) (k 3) = 0 →
      dotProduct k (A.mulVec k) = dotProduct k (B.mulVec k))
    (htrace : Matrix.trace A = Matrix.trace B) : A = B := by
  have hprop := jacobson_proportionality_of_future_null_data A B hA hB hFuture
  exact trace_normalization_of_jacobson_proportionality A B hprop htrace

end InfoGeometry.Canonical.FutureNullJacobsonBridge
