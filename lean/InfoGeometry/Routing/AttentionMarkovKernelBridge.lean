/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import Mathlib
import InfoGeometry.Routing.AttentionPolytope
import InfoGeometry.QuantumContext.FiniteMarkovTransitionKernel
set_option autoImplicit false

/-!
# Attention routes as finite Markov transitions

The route law in `AttentionPolytope` and the row PMF used by the finite
Markov-kernel owner are two constructions of the same one-step distribution.
This bridge identifies them by their exact probabilities, then reuses the
existing transition-kernel atom theorem. It is a finite-state statement.
-/

noncomputable section

namespace InfoGeometry.Routing.AttentionMarkovKernelBridge

open InfoGeometry.Routing.AttentionPolytope
open InfoGeometry.QuantumContext.FiniteMarkovTransitionKernel
open Matrix

variable {n : ℕ}

local instance : MeasurableSpace (Fin n) := ⊤
local instance : MeasurableSingletonClass (Fin n) := inferInstance

/-- A square attention matrix is a member of Mathlib's row-stochastic monoid. -/
theorem mem_rowStochastic_of_mem_attentionPolytope
    (A : Matrix (Fin n) (Fin n) ℝ)
    (hA : A ∈ attentionPolytope n n) :
    A ∈ Matrix.rowStochastic ℝ (Fin n) := by
  rw [Matrix.mem_rowStochastic_iff_sum]
  exact hA

/-- The law of a random complete attention route, as a PMF on routes. -/
def routePMF (A : Matrix (Fin n) (Fin n) ℝ) (hA : A ∈ attentionPolytope n n) :
    PMF (Fin n → Fin n) :=
  PMF.ofFintype (fun f => ENNReal.ofReal (routeWeight A f)) (by
    rw [← ENNReal.ofReal_sum_of_nonneg (fun f _ => routeWeight_nonneg A hA.1 f),
      routeWeight_sum_one A hA.2]
    norm_num)

/-- Evaluating the route law at a fixed state recovers the matrix entry. -/
theorem routePMF_eval_apply (A : Matrix (Fin n) (Fin n) ℝ)
    (hA : A ∈ attentionPolytope n n) (i j : Fin n) :
    (routePMF A hA).map (fun f => f i) j = ENNReal.ofReal (A i j) := by
  classical
  have h := routeWeight_marginal A hA.2 i j
  simp only [DeterministicArgmaxAttention.deterministicAttention] at h
  have hnonneg : ∀ a : Fin n → Fin n, a ∈ Finset.univ →
      0 ≤ (@ite ℝ (j = a i) (Classical.propDecidable _) (routeWeight A a) 0) := fun a _ => by
    by_cases hh : j = a i <;> simp [hh, routeWeight_nonneg A hA.1 a]
  rw [PMF.map_apply]
  simp only [routePMF, PMF.ofFintype_apply, tsum_fintype]
  refine (Finset.sum_congr rfl
    (f := fun a : Fin n → Fin n =>
      @ite ENNReal (j = a i) (Classical.propDecidable _) (ENNReal.ofReal (routeWeight A a)) 0)
    (g := fun a : Fin n → Fin n =>
      ENNReal.ofReal (@ite ℝ (j = a i) (Classical.propDecidable _) (routeWeight A a) 0))
    fun a _ => ?_).trans ?_
  · by_cases hh : j = a i <;> simp [hh, ENNReal.ofReal_zero]
  · rw [← ENNReal.ofReal_sum_of_nonneg (s := Finset.univ)
      (f := fun a : Fin n → Fin n =>
        @ite ℝ (j = a i) (Classical.propDecidable _) (routeWeight A a) 0) hnonneg]
    rw [← h]
    congr 1
    exact Finset.sum_congr rfl fun a _ => by
      by_cases hh : j = a i <;> simp [hh]

/-- The PMF obtained by evaluating a random complete attention route at a
fixed state is exactly the canonical row PMF of the same stochastic matrix. -/
theorem routePMF_eval_eq_rowPMF
    (A : Matrix (Fin n) (Fin n) ℝ)
    (hA : A ∈ attentionPolytope n n) (i : Fin n) :
    (routePMF A hA).map (fun f => f i) =
      rowPMF A (mem_rowStochastic_of_mem_attentionPolytope A hA) i := by
  ext j
  rw [routePMF_eval_apply]
  simp [rowPMF]

/-- At every state, the existing Markov kernel measure is exactly the measure
of the output law of a sampled complete attention route. This is equality on
all measurable events, not only equality of singleton probabilities. -/
theorem transitionKernel_eq_routePMF_toMeasure
    (A : Matrix (Fin n) (Fin n) ℝ)
    (hA : A ∈ attentionPolytope n n) (i : Fin n) :
    transitionKernel A (mem_rowStochastic_of_mem_attentionPolytope A hA) i =
      ((routePMF A hA).map (fun f => f i)).toMeasure := by
  change (rowPMF A (mem_rowStochastic_of_mem_attentionPolytope A hA) i).toMeasure = _
  exact congrArg PMF.toMeasure (routePMF_eval_eq_rowPMF A hA i).symm

/-- Every singleton transition probability in the existing Markov kernel is
the corresponding marginal of the random-route law. -/
theorem transitionKernel_singleton_eq_routePMF_eval
    (A : Matrix (Fin n) (Fin n) ℝ)
    (hA : A ∈ attentionPolytope n n) (i j : Fin n) :
    transitionKernel A (mem_rowStochastic_of_mem_attentionPolytope A hA) i {j} =
      ((routePMF A hA).map (fun f => f i)) j := by
  rw [transitionKernel_singleton, routePMF_eval_apply]

end InfoGeometry.Routing.AttentionMarkovKernelBridge
