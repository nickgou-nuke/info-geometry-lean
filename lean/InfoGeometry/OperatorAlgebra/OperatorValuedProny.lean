/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Module.LinearMap.End
import Mathlib.Tactic.Ring
set_option autoImplicit false

/-!
# Operator-valued Prony annihilation

Main–Mandelshtam–Wunner–Taylor use harmonic inversion to extract frequencies
from finite exponential signals. This owner states the exact algebraic
annihilation step for signals whose amplitudes are arbitrary endomorphisms;
the amplitudes need not commute. It does not assert that a zeta-prime signal
is finite or that this recurrence alone reconstructs the infinite zero set.
-/

open scoped BigOperators

namespace InfoGeometry.OperatorAlgebra.OperatorValuedProny

universe u

variable {K V ι : Type*} [Field K] [AddCommGroup V] [Module K V]
  [Fintype ι]

/-- A finite exponential signal with operator amplitudes in `End_K(V)`. -/
def moment (A : ι → Module.End K V) (z : ι → K) (m : ℕ) : Module.End K V :=
  ∑ j : ι, (z j) ^ m • A j

/-- A scalar polynomial vanishing at each spectral parameter annihilates every
shifted moment of the associated finite operator-valued exponential signal. -/
theorem annihilating_recurrence
    (A : ι → Module.End K V) (z : ι → K) (q : Polynomial K)
    (hq : ∀ j : ι, q.eval (z j) = 0) (m : ℕ) :
    ∑ ℓ ∈ q.support, q.coeff ℓ • moment A z (m + ℓ) = 0 := by
  classical
  unfold moment
  simp_rw [Finset.smul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_eq_zero
  intro j hj
  have hfactor :
      ∑ ℓ ∈ q.support, q.coeff ℓ • ((z j) ^ (m + ℓ) • A j) =
        ((z j) ^ m * q.eval (z j)) • A j := by
    calc
      _ = ∑ ℓ ∈ q.support, (q.coeff ℓ * (z j) ^ (m + ℓ)) • A j := by
        apply Finset.sum_congr rfl
        intro ℓ hℓ
        simp only [smul_smul]
      _ = (∑ ℓ ∈ q.support, q.coeff ℓ * (z j) ^ (m + ℓ)) • A j := by
        rw [Finset.sum_smul]
      _ = ((z j) ^ m * q.eval (z j)) • A j := by
        congr 1
        have hEval : q.eval (z j) =
            ∑ ℓ ∈ q.support, q.coeff ℓ * (z j) ^ ℓ := by
          rw [Polynomial.eval_eq_sum, Polynomial.sum_def]
        calc
          _ = (z j) ^ m * (∑ ℓ ∈ q.support, q.coeff ℓ * (z j) ^ ℓ) := by
            rw [Finset.mul_sum]
            apply Finset.sum_congr rfl
            intro ℓ hℓ
            rw [pow_add, mul_left_comm]
          _ = _ := by rw [← hEval]
  rw [hfactor, hq j, mul_zero, zero_smul]

/-- The monic polynomial with roots `z j` annihilates the corresponding
operator-valued exponential moments. -/
theorem product_polynomial_annihilates
    (A : ι → Module.End K V) (z : ι → K) (m : ℕ) :
    ∑ ℓ ∈ (∏ j : ι, (Polynomial.X - Polynomial.C (z j))).support,
      (∏ j : ι, (Polynomial.X - Polynomial.C (z j))).coeff ℓ •
        moment A z (m + ℓ) = 0 := by
  apply annihilating_recurrence A z
  intro j
  rw [Polynomial.eval_prod]
  exact Finset.prod_eq_zero (Finset.mem_univ j) (by simp)

end InfoGeometry.OperatorAlgebra.OperatorValuedProny
