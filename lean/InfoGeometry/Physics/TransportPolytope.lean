/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import InfoGeometry.Physics.SinkhornPositiveConvergence
import Mathlib.Analysis.Convex.Basic
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Order.Filter.Extr

/-!
# Rectangular couplings and conditional attention

Use the same plans, marginal maps and generalized KL as the alternating
projection theorems. A transport row has prescribed mass. Dividing by that
mass converts it to a probability vector. No dimension equality is assumed.
-/

noncomputable section
open scoped BigOperators
namespace InfoGeometry.Physics.AmariSinkhornAlternatingProjections

variable {I J : Type*} [Fintype I] [Fintype J]

/-- Closed feasible set, including boundary plans with zero entries. -/
def transportPolytope (a : I → ℝ) (b : J → ℝ) : Set (TransportPlan I J) :=
  {P | (∀ i j, 0 ≤ P i j) ∧ (∀ i, rowMass P i = a i) ∧ ∀ j, colMass P j = b j}

theorem transport_total_mass {P : TransportPlan I J} {a : I → ℝ} {b : J → ℝ}
    (h : P ∈ transportPolytope a b) : ∑ i, a i = ∑ j, b j := by
  calc
    ∑ i, a i = ∑ i, ∑ j, P i j := Finset.sum_congr rfl fun i _ => (h.2.1 i).symm
    _ = ∑ j, ∑ i, P i j := Finset.sum_comm
    _ = ∑ j, b j := Finset.sum_congr rfl fun j _ => h.2.2 j

/-- A plan with both marginals equal to one forces equal cardinalities. -/
theorem unit_transport_card_eq {P : TransportPlan I J}
    (h : P ∈ transportPolytope (fun _ => 1) (fun _ => 1)) :
    Fintype.card I = Fintype.card J := by
  simpa using transport_total_mass h

theorem transportPolytope_convex (a : I → ℝ) (b : J → ℝ) :
    Convex ℝ (transportPolytope a b) := by
  intro P hP Q hQ s t hs ht hst
  refine ⟨fun i j => add_nonneg (mul_nonneg hs (hP.1 i j)) (mul_nonneg ht (hQ.1 i j)), ?_, ?_⟩
  · intro i
    change ∑ j, (s * P i j + t * Q i j) = a i
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
    change s * rowMass P i + t * rowMass Q i = a i
    rw [hP.2.1, hQ.2.1, ← add_mul, hst, one_mul]
  · intro j
    change ∑ i, (s * P i j + t * Q i j) = b j
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
    change s * colMass P j + t * colMass Q j = b j
    rw [hP.2.2, hQ.2.2, ← add_mul, hst, one_mul]

theorem transportPolytope_isClosed (a : I → ℝ) (b : J → ℝ) :
    IsClosed (transportPolytope a b) := by
  simp only [transportPolytope, Set.ofPred_and, Set.ofPred_forall]
  refine IsClosed.inter (isClosed_iInter fun i => isClosed_iInter fun j => ?_)
    (IsClosed.inter (isClosed_iInter fun i => isClosed_eq (continuous_rowMass i) continuous_const)
      (isClosed_iInter fun j => isClosed_eq (continuous_colMass j) continuous_const))
  exact isClosed_le continuous_const ((continuous_apply j).comp (continuous_apply i))

theorem transportPolytope_isCompact (a : I → ℝ) (b : J → ℝ) :
    IsCompact (transportPolytope a b) := by
  have box : IsCompact (Set.Icc (0 : TransportPlan I J) (fun i _ => a i)) := isCompact_Icc
  apply box.of_isClosed_subset (transportPolytope_isClosed a b)
  intro P hP
  refine ⟨hP.1, ?_⟩
  intro i j
  change P i j ≤ a i
  rw [← hP.2.1 i]
  exact Finset.single_le_sum (fun k _ => hP.1 i k) (Finset.mem_univ j)

/-- Attention obtained by conditioning on the query token. -/
def conditionalWeights (a : I → ℝ) (P : TransportPlan I J) : TransportPlan I J :=
  fun i j => P i j / a i

theorem conditionalWeights_iff (P : TransportPlan I J) (a : I → ℝ) (b : J → ℝ)
    (ha : ∀ i, 0 < a i) :
    P ∈ transportPolytope a b ↔
      (∀ i j, 0 ≤ conditionalWeights a P i j) ∧
      (∀ i, rowMass (conditionalWeights a P) i = 1) ∧
      ∀ j, ∑ i, a i * conditionalWeights a P i j = b j := by
  have restore (i : I) (j : J) : a i * conditionalWeights a P i j = P i j :=
    mul_div_cancel₀ _ (ha i).ne'
  have mass (i : I) : rowMass (conditionalWeights a P) i = rowMass P i / a i := by
    simp only [rowMass, conditionalWeights, Finset.sum_div]
  constructor
  · intro h
    refine ⟨fun i j => div_nonneg (h.1 i j) (ha i).le, ?_, ?_⟩
    · intro i
      rw [mass, h.2.1, div_self (ha i).ne']
    · intro j
      simp only [restore]
      exact h.2.2 j
  · rintro ⟨hp, hr, hc⟩
    refine ⟨?_, ?_, ?_⟩
    · intro i j
      rw [← restore i j]
      exact mul_nonneg (ha i).le (hp i j)
    · intro i
      exact (div_eq_one_iff_eq (ha i).ne').mp ((mass i).symm.trans (hr i))
    · intro j
      simpa only [restore, colMass] using hc j

/-- Normalizing positive traces gives unit mass even for different token counts. -/
def traceMarginal {D : Type*} [Fintype D] (Q : I → Matrix D D ℝ) : I → ℝ :=
  fun i => Matrix.trace (Q i) / ∑ k, Matrix.trace (Q k)

section Trace
variable {D : Type*} [Fintype D] [Nonempty I]

theorem traceMarginal_pos (Q : I → Matrix D D ℝ) (hq : ∀ i, 0 < Matrix.trace (Q i))
    (i : I) : 0 < traceMarginal Q i :=
  div_pos (hq i) (Finset.sum_pos (fun k _ => hq k) Finset.univ_nonempty)

theorem sum_traceMarginal (Q : I → Matrix D D ℝ) (hq : ∀ i, 0 < Matrix.trace (Q i)) :
    ∑ i, traceMarginal Q i = 1 := by
  unfold traceMarginal
  rw [← Finset.sum_div]
  exact div_self (Finset.sum_pos (fun i _ => hq i) Finset.univ_nonempty).ne'

end Trace

/-- A trace-one value for each key gives a trace-one mixture conditional on
the query. The corresponding unconditioned output carries the query mass. -/
theorem conditional_value_traces {D : Type*} [Fintype D]
    (V : J → Matrix D D ℝ) (hV : ∀ j, Matrix.trace (V j) = 1)
    {P : TransportPlan I J} {a : I → ℝ} {b : J → ℝ}
    (hP : P ∈ transportPolytope a b) (ha : ∀ i, 0 < a i) (i : I) :
    Matrix.trace (∑ j, P i j • V j) = a i ∧
    Matrix.trace (∑ j, conditionalWeights a P i j • V j) = 1 := by
  have hw := (conditionalWeights_iff P a b ha).mp hP
  simp only [Matrix.trace_sum, Matrix.trace_smul, hV, smul_eq_mul, mul_one]
  exact ⟨hP.2.1 i, hw.2.1 i⟩

/-- Summing the mass-weighted outputs preserves the full input ensemble. -/
theorem sum_mass_values {D : Type*} (V : J → Matrix D D ℝ)
    {P : TransportPlan I J} {a : I → ℝ} {b : J → ℝ}
    (hP : P ∈ transportPolytope a b) :
    (∑ i, ∑ j, P i j • V j) = ∑ j, b j • V j := by
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j _
  rw [← Finset.sum_smul]
  exact congrArg (fun t : ℝ => t • V j) (hP.2.2 j)

end InfoGeometry.Physics.AmariSinkhornAlternatingProjections
