/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import InfoGeometry.Physics.SinkhornPositiveConvergence
import InfoGeometry.Physics.SinkhornRelativeEntropyProjection
import InfoGeometry.Thermodynamics.SinkhornBirkhoffGibbsBridge

/-!
# Entropic transport for rectangular attention

Use the cost C = −score and the dimensionless log kernel −C/ε. The energy
uses x log x = 0 at x = 0. A positive Gibbs scaling and a nonnegative
competitor with matching marginals differ in energy by exactly ε times KL.
-/

noncomputable section
open Filter
open scoped Topology
namespace InfoGeometry.BalancedAttention
open InfoGeometry.Physics.AmariSinkhornAlternatingProjections
open InfoGeometry.Thermodynamics.SinkhornBirkhoff

variable {I J : Type*} [Fintype I] [Fintype J]

/-- Linear transport cost for arbitrary finite query and key sets. -/
def linearCost (C P : TransportPlan I J) : ℝ :=
  ∑ i, ∑ j, C i j * P i j

/-- Negative Shannon entropy without a normalization of the total mass. -/
def negEntropy (P : TransportPlan I J) : ℝ :=
  ∑ i, ∑ j, P i j * Real.log (P i j)

/-- The regularized primal objective, with no temperature folded into the score. -/
def freeEnergy (E : RegularizationParam) (C P : TransportPlan I J) : ℝ :=
  linearCost C P + E.eps * negEntropy P

/-- Expressing the primal objective by generalized KL requires both mass terms. -/
theorem freeEnergy_eq_matrixKL (E : RegularizationParam) (C P : TransportPlan I J) :
    freeEnergy E C P = E.eps * (matrixKL P (gibbsKernel E C) +
      (∑ i, ∑ j, P i j) - ∑ i, ∑ j, gibbsKernel E C i j) := by
  rw [matrixKL_eq_sum_logRatio]
  have h (i : I) (j : J) :
      E.eps * (P i j * Real.log (P i j / gibbsKernel E C i j)) =
        C i j * P i j + E.eps * (P i j * Real.log (P i j)) := by
    by_cases hp : P i j = 0
    · simp [hp]
    rw [Real.log_div hp (gibbsKernel_ne_zero E C i j), gibbsKernel, Real.log_exp]
    field_simp [E.eps_ne_zero]
    <;> ring
  rw [show ∀ a b c : ℝ, a - b + c + b - c = a from fun a b c => by ring]
  simp only [freeEnergy, linearCost, negEntropy, Finset.mul_sum, h, Finset.sum_add_distrib]

/-- A feasible Gibbs scaling gives an exact energy certificate even at the
boundary of the transportation polytope. -/
theorem freeEnergy_gap (E : RegularizationParam) (C : TransportPlan I J)
    (S : ScalingPotentials I J) (P : TransportPlan I J)
    (hr : ∀ i, rowMass P i = rowMass (sinkhornCoupling E C S) i)
    (hc : ∀ j, colMass P j = colMass (sinkhornCoupling E C S) j) :
    freeEnergy E C P - freeEnergy E C (sinkhornCoupling E C S) =
      E.eps * matrixKL P (sinkhornCoupling E C S) := by
  have hmass : (∑ i, ∑ j, P i j) = ∑ i, ∑ j, sinkhornCoupling E C S i j :=
    Finset.sum_congr rfl fun i _ => hr i
  have hkl : matrixKL P (gibbsKernel E C) = matrixKL P (sinkhornCoupling E C S) +
      matrixKL (sinkhornCoupling E C S) (gibbsKernel E C) :=
    matrixKL_pythagorean_of_scaling P (gibbsKernel E C) S.u S.v
      (gibbsKernel_pos E C) S.u_pos S.v_pos hr hc
  rw [freeEnergy_eq_matrixKL, freeEnergy_eq_matrixKL, hkl, hmass]
  ring

theorem freeEnergy_minimal (E : RegularizationParam) (C : TransportPlan I J)
    (S : ScalingPotentials I J) (P : TransportPlan I J) (hp : ∀ i j, 0 ≤ P i j)
    (hr : ∀ i, rowMass P i = rowMass (sinkhornCoupling E C S) i)
    (hc : ∀ j, colMass P j = colMass (sinkhornCoupling E C S) j) :
    freeEnergy E C (sinkhornCoupling E C S) ≤ freeEnergy E C P ∧
      (freeEnergy E C P = freeEnergy E C (sinkhornCoupling E C S) ↔
        P = sinkhornCoupling E C S) := by
  have hg := freeEnergy_gap E C S P hr hc
  constructor
  · rw [← sub_nonneg, hg]
    exact mul_nonneg E.eps_pos.le (matrixKL_nonneg P _ hp (sinkhornCoupling_pos E C S))
  · rw [← sub_eq_zero, hg, mul_eq_zero, or_iff_right E.eps_ne_zero]
    exact matrixKL_eq_zero_iff P _ hp (sinkhornCoupling_pos E C S)

/-- Existence, convergence and uniqueness of the *plan*. The factors have a
reciprocal scaling freedom. The margins need not have total mass one. -/
theorem exists_entropic_limit [Nonempty I] [Nonempty J]
    (E : RegularizationParam) (C : TransportPlan I J) (a : I → ℝ) (b : J → ℝ)
    (ha : ∀ i, 0 < a i) (hb : ∀ j, 0 < b j) (hm : ∑ i, a i = ∑ j, b j) :
    ∃ S : ScalingPotentials I J,
      (∀ i, rowMass (sinkhornCoupling E C S) i = a i) ∧
      (∀ j, colMass (sinkhornCoupling E C S) j = b j) ∧
      Tendsto (sinkhornIterates (gibbsKernel E C) a b) atTop (𝓝 (sinkhornCoupling E C S)) ∧
      ∀ P : TransportPlan I J, (∀ i j, 0 ≤ P i j) →
        (∀ i, rowMass P i = a i) → (∀ j, colMass P j = b j) →
        freeEnergy E C (sinkhornCoupling E C S) ≤ freeEnergy E C P ∧
          (freeEnergy E C P = freeEnergy E C (sinkhornCoupling E C S) ↔
            P = sinkhornCoupling E C S) := by
  obtain ⟨u, v, hu, hv, hr, hc, ht⟩ :=
    exists_sinkhorn_limit (gibbsKernel E C) a b (gibbsKernel_pos E C) ha hb hm
  refine ⟨⟨u, v, hu, hv⟩, hr, hc, ht, ?_⟩
  intro P hp hra hcb
  exact freeEnergy_minimal E C ⟨u, v, hu, hv⟩ P hp
    (fun i => (hra i).trans (hr i).symm) (fun j => (hcb j).trans (hc j).symm)

/-- A joint table defines a mass-preserving kernel on input columns when
each column mass is positive. The prescribed input law maps to the row law. -/
theorem conditional_transport (P : TransportPlan I J) (a : I → ℝ) (b : J → ℝ)
    (hp : ∀ i j, 0 ≤ P i j) (hr : ∀ i, rowMass P i = a i)
    (hc : ∀ j, colMass P j = b j) (hb : ∀ j, 0 < b j) :
    (∀ i j, 0 ≤ P i j / b j) ∧ (∀ j, ∑ i, P i j / b j = 1) ∧
      (∀ i, ∑ j, P i j / b j * b j = a i) := by
  refine ⟨fun i j => div_nonneg (hp i j) (hb j).le, ?_, ?_⟩
  · intro j
    rw [← Finset.sum_div, show ∑ i, P i j = b j from hc j, div_self (hb j).ne']
  · intro i
    exact (Finset.sum_congr rfl fun j _ => div_mul_cancel₀ (P i j) (hb j).ne').trans (hr i)

end InfoGeometry.BalancedAttention
