/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import InfoGeometry.Physics.SinkhornPythagorean
import Mathlib.Analysis.Convex.Birkhoff

/-!
# Unit marginals and the classical Birkhoff theorem

For square attention with uniform probability marginals, the stochastic
matrix is the conditional kernel, which is the coupling multiplied by the
token count. Birkhoff's coefficients apply to this matrix.
-/

noncomputable section
open scoped BigOperators Topology
namespace InfoGeometry.Physics.AmariSinkhornAlternatingProjections

variable {N : Type*} [Fintype N] [DecidableEq N]

theorem unit_transport_iff (P : Matrix N N ℝ) :
    P ∈ transportPolytope (fun _ => 1) (fun _ => 1) ↔ P ∈ doublyStochastic ℝ N :=
  mem_doublyStochastic_iff_sum.symm

theorem uniform_attention_bistochastic [Nonempty N] (P : TransportPlan N N)
    (hP : P ∈ transportPolytope (fun _ => (Fintype.card N : ℝ)⁻¹)
      (fun _ => (Fintype.card N : ℝ)⁻¹)) :
    (Matrix.of (conditionalWeights (fun _ => (Fintype.card N : ℝ)⁻¹) P)) ∈
      doublyStochastic ℝ N := by
  have hn : (Fintype.card N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hg : 0 < (Fintype.card N : ℝ)⁻¹ := inv_pos.mpr (Nat.cast_pos.mpr Fintype.card_pos)
  apply mem_doublyStochastic_iff_sum.mpr
  refine ⟨fun i j => div_nonneg (hP.1 i j) hg.le, ?_, ?_⟩
  · intro i
    change (∑ j, P i j / (Fintype.card N : ℝ)⁻¹) = 1
    rw [← Finset.sum_div, show ∑ j, P i j = _ from hP.2.1 i, div_self (inv_ne_zero hn)]
  · intro j
    change (∑ i, P i j / (Fintype.card N : ℝ)⁻¹) = 1
    rw [← Finset.sum_div, show ∑ i, P i j = _ from hP.2.2 j, div_self (inv_ne_zero hn)]

/-- The log-iteration limit yields a classical mixture for its conditional
matrix. No representation of quantum channels by random unitaries is used. -/
theorem uniform_log_limit_perm_mixture [Nonempty N] (s : TransportPlan N N) :
    let a : N → ℝ := fun _ => (Fintype.card N : ℝ)⁻¹
    ∃ Q ∈ transportPolytope a a,
      Filter.Tendsto (logIterate s a a) Filter.atTop (𝓝 Q) ∧
      ∃ w : Equiv.Perm N → ℝ, (∀ σ, 0 ≤ w σ) ∧ ∑ σ, w σ = 1 ∧
        ∑ σ, w σ • σ.permMatrix ℝ = Matrix.of (conditionalWeights a Q) := by
  intro a
  have ha : ∀ i, 0 < a i := fun _ => inv_pos.mpr (Nat.cast_pos.mpr Fintype.card_pos)
  obtain ⟨Q, hQ, ht, _⟩ := log_projection s a a ha ha rfl
  exact ⟨Q, hQ, ht, exists_eq_sum_perm_of_mem_doublyStochastic
    (uniform_attention_bistochastic Q hQ)⟩

end InfoGeometry.Physics.AmariSinkhornAlternatingProjections
