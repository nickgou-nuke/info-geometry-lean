/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import Mathlib
import InfoGeometry.Canonical.SinkhornFoundation
import Mathlib.Analysis.SpecialFunctions.Log.Basic
set_option autoImplicit false

/-!
# Finite Sinkhorn scaling as a Gibbs/attention distribution on matrix cells

For a strictly positive finite kernel, positive diagonal scaling is represented
exactly by adding row and column potentials to its log-kernel. Normalizing the
resulting cell weights gives a finite Gibbs (softmax) distribution. This is a
finite algebraic identification only: it does not assert that a Sinkhorn iterate
is bistochastic, or identify its dynamics with a neural attention algorithm.
-/

open scoped BigOperators

namespace InfoGeometry.Canonical.SinkhornAttentionLogitBridge

open InfoGeometry.Canonical.MoE

variable {n : ℕ}

/-- The additive cell logit corresponding to row/column scaling of `K`. -/
noncomputable def cellLogit (K : Coupling n) (u v : Fin n → ℝ) (i j : Fin n) : ℝ :=
  u i + Real.log (K i j) + v j

/-- Exponentiated cell weights of the additive logit model. -/
noncomputable def cellWeight (K : Coupling n) (u v : Fin n → ℝ)
    (i j : Fin n) : ℝ :=
  Real.exp (cellLogit K u v i j)

/-- The finite partition function over all row/column cells. -/
noncomputable def cellPartition (K : Coupling n) (u v : Fin n → ℝ) : ℝ :=
  ∑ i : Fin n, ∑ j : Fin n, cellWeight K u v i j

/-- The normalized Gibbs distribution on the finite set of matrix cells. -/
noncomputable def cellAttention (K : Coupling n) (u v : Fin n → ℝ)
    (i j : Fin n) : ℝ :=
  cellWeight K u v i j / cellPartition K u v

/-- Adding row and column potentials in log coordinates is exactly positive
left/right diagonal scaling entrywise. -/
theorem exp_cellLogit_eq_diagonalScaling
    (K : Coupling n) (u v : Fin n → ℝ)
    (hK : ∀ i j, 0 < K i j) (i j : Fin n) :
    cellWeight K u v i j = Real.exp (u i) * K i j * Real.exp (v j) := by
  unfold cellWeight cellLogit
  rw [Real.exp_add, Real.exp_add, Real.exp_log (hK i j)]

/-- The logit partition function is the total mass of the diagonally scaled
kernel. -/
theorem cellPartition_eq_sum_diagonalScaling
    (K : Coupling n) (u v : Fin n → ℝ)
    (hK : ∀ i j, 0 < K i j) :
    cellPartition K u v =
      ∑ i : Fin n, ∑ j : Fin n,
        Real.exp (u i) * K i j * Real.exp (v j) := by
  unfold cellPartition
  congr 1
  ext i
  congr 1
  ext j
  exact exp_cellLogit_eq_diagonalScaling K u v hK i j

/-- The cell attention distribution is the diagonally scaled kernel divided by
its global partition function. -/
theorem cellAttention_eq_normalized_diagonalScaling
    (K : Coupling n) (u v : Fin n → ℝ)
    (hK : ∀ i j, 0 < K i j) (i j : Fin n) :
    cellAttention K u v i j =
      (Real.exp (u i) * K i j * Real.exp (v j)) /
        (∑ r : Fin n, ∑ s : Fin n,
          Real.exp (u r) * K r s * Real.exp (v s)) := by
  unfold cellAttention
  rw [exp_cellLogit_eq_diagonalScaling K u v hK,
    cellPartition_eq_sum_diagonalScaling K u v hK]

/-- The normalized finite cell weights sum to one whenever the kernel is
strictly positive. -/
theorem cellAttention_sum_one
    [NeZero n] (K : Coupling n) (u v : Fin n → ℝ) :
    ∑ i : Fin n, ∑ j : Fin n, cellAttention K u v i j = 1 := by
  unfold cellAttention
  have hpart : 0 < cellPartition K u v := by
    unfold cellPartition
    apply Finset.sum_pos
    · intro i _
      apply Finset.sum_pos
      · intro j _
        unfold cellWeight cellLogit
        exact Real.exp_pos _
      · exact Finset.univ_nonempty
    · exact Finset.univ_nonempty
  simp only [← Finset.sum_div]
  change cellPartition K u v / cellPartition K u v = 1
  exact div_self hpart.ne'

end InfoGeometry.Canonical.SinkhornAttentionLogitBridge
