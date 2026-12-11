/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import InfoGeometry.CausalFermion.FiniteComplexKernel

set_option autoImplicit false

/-!
# Finite weighted causal-action analogue

Integrates the already-defined finite complex closed-chain `κ`-Lagrangian over
a finite set of sites with explicit weights. Nonnegativity is a hypothesis of
the corresponding positivity theorem. This is a finite
double sum, not a measure-theoretic CFS action or a theorem about its
minimizers.
-/

namespace InfoGeometry.CausalFermion

open scoped BigOperators

/-- Finite weighted double-sum action analogue built from pointwise closed-chain
Lagrangians. The point family supplies an evaluation matrix at each site. -/
noncomputable def finiteDiscreteCausalAction (n : ℕ) {M H : Type*}
    [Fintype M] [DecidableEq M] [Fintype H] [DecidableEq H]
    (κ : ℝ) (η : Matrix (Fin (2 * n)) (Fin (2 * n)) ℂ)
    (E : M → Matrix (Fin (2 * n)) H ℂ) (w : M → ℝ) : ℝ :=
  ∑ x : M, ∑ y : M,
    (w x * w y) * finiteClosedChainKappaLagrangian n κ η (E x) (E y)

theorem finiteDiscreteCausalAction_nonneg (n : ℕ) {M H : Type*}
    [Fintype M] [DecidableEq M] [Fintype H] [DecidableEq H]
    (κ : ℝ) (hκ : 0 ≤ κ) (hn : 0 < n)
    (η : Matrix (Fin (2 * n)) (Fin (2 * n)) ℂ)
    (E : M → Matrix (Fin (2 * n)) H ℂ) (w : M → ℝ)
    (hw : ∀ x, 0 ≤ w x) :
    0 ≤ finiteDiscreteCausalAction n κ η E w := by
  unfold finiteDiscreteCausalAction
  apply Finset.sum_nonneg
  intro x hx
  apply Finset.sum_nonneg
  intro y hy
  apply mul_nonneg
  · exact mul_nonneg (hw x) (hw y)
  · exact finiteClosedChainKappaLagrangian_nonneg n κ hκ hn η (E x) (E y)

theorem finiteDiscreteCausalAction_zeroWeights (n : ℕ) {M H : Type*}
    [Fintype M] [DecidableEq M] [Fintype H] [DecidableEq H]
    (κ : ℝ) (η : Matrix (Fin (2 * n)) (Fin (2 * n)) ℂ)
    (E : M → Matrix (Fin (2 * n)) H ℂ) :
    finiteDiscreteCausalAction n κ η E (fun _ => 0) = 0 := by
  simp [finiteDiscreteCausalAction]

theorem finiteDiscreteCausalAction_scaleWeights (n : ℕ) {M H : Type*}
    [Fintype M] [DecidableEq M] [Fintype H] [DecidableEq H]
    (κ c : ℝ) (η : Matrix (Fin (2 * n)) (Fin (2 * n)) ℂ)
    (E : M → Matrix (Fin (2 * n)) H ℂ) (w : M → ℝ) :
    finiteDiscreteCausalAction n κ η E (fun x => c * w x) =
      c ^ 2 * finiteDiscreteCausalAction n κ η E w := by
  unfold finiteDiscreteCausalAction
  calc
    ∑ x : M, ∑ y : M,
        (c * w x * (c * w y)) *
          finiteClosedChainKappaLagrangian n κ η (E x) (E y) =
      ∑ x : M, c ^ 2 *
        ∑ y : M, (w x * w y) *
          finiteClosedChainKappaLagrangian n κ η (E x) (E y) := by
        apply Finset.sum_congr rfl
        intro x hx
        calc
          ∑ y : M, (c * w x * (c * w y)) *
              finiteClosedChainKappaLagrangian n κ η (E x) (E y) =
            ∑ y : M, c ^ 2 * ((w x * w y) *
              finiteClosedChainKappaLagrangian n κ η (E x) (E y)) := by
              apply Finset.sum_congr rfl
              intro y hy
              simp [pow_two, mul_assoc, mul_comm, mul_left_comm]
          _ = c ^ 2 * ∑ y : M, (w x * w y) *
              finiteClosedChainKappaLagrangian n κ η (E x) (E y) := by
              rw [← Finset.mul_sum]
    _ = c ^ 2 *
        ∑ x : M, ∑ y : M, (w x * w y) *
          finiteClosedChainKappaLagrangian n κ η (E x) (E y) := by
        rw [← Finset.mul_sum]

end InfoGeometry.CausalFermion
