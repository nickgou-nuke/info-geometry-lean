/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
module

public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.LinearAlgebra.Matrix.Trace

@[expose] public section

/-!
# Rectangular Kraus congruences and Sinkhorn scaling

The input index is `J` and the output index is `I`. Transpose is the adjoint
over the reals. The general scaling identities retain the order of all matrix
products. Only the matrix-unit family reduces to a classical kernel here.
The marginal equations characterize exact updates with nonzero denominators.
They supply no assertion that every Kraus family has an exact balancing.
-/

noncomputable section

namespace InfoGeometry.Quantum.KrausSinkhorn

open Matrix

variable {I J R : Type*}

/-- A real rectangular Kraus sum from matrices on `J` to matrices on `I`. -/
def push [Fintype R] [Fintype J] (A : R → Matrix I J ℝ) (X : Matrix J J ℝ) :
    Matrix I I ℝ :=
  ∑ r, A r * X * (A r)ᵀ

/-- The adjoint acts on output observables. -/
def pull [Fintype R] [Fintype I] (A : R → Matrix I J ℝ) (Y : Matrix I I ℝ) :
    Matrix J J ℝ :=
  push (fun r => (A r)ᵀ) Y

variable [Fintype I] [Fintype J]

section General
variable [Fintype R]

theorem trace_pairing (A : R → Matrix I J ℝ) (X : Matrix J J ℝ) (Y : Matrix I I ℝ) :
    trace (push A X * Y) = trace (X * pull A Y) := by
  simp only [pull, push, transpose_transpose, Matrix.sum_mul, Matrix.mul_sum, trace_sum]
  apply Finset.sum_congr rfl
  intro r _
  simp only [Matrix.mul_assoc]
  rw [trace_mul_comm (A r)]
  simp only [Matrix.mul_assoc]

/-- Left and right multipliers need not be symmetric or commute. -/
def reweight (A : R → Matrix I J ℝ) (L : Matrix I I ℝ) (B : Matrix J J ℝ) :
    R → Matrix I J ℝ :=
  fun r => L * A r * B

theorem push_reweight (A : R → Matrix I J ℝ) (L : Matrix I I ℝ) (B X : Matrix J J ℝ) :
    push (reweight A L B) X = L * push A (B * X * Bᵀ) * Lᵀ := by
  rw [push, push, Matrix.mul_sum, Matrix.sum_mul]
  refine Finset.sum_congr rfl fun r _ => ?_
  simp only [reweight, transpose_mul, Matrix.mul_assoc]

theorem pull_reweight (A : R → Matrix I J ℝ) (L : Matrix I I ℝ) (B : Matrix J J ℝ)
    (Y : Matrix I I ℝ) :
    pull (reweight A L B) Y = Bᵀ * pull A (Lᵀ * Y * L) * B := by
  simp only [pull, push, reweight, transpose_mul, transpose_transpose, Matrix.mul_sum,
    Matrix.sum_mul, Matrix.mul_assoc]

variable [DecidableEq I] [DecidableEq J]

theorem trace_preserving (A : R → Matrix I J ℝ) (h : pull A 1 = 1) (X : Matrix J J ℝ) :
    trace (push A X) = trace X := by
  simpa only [h, Matrix.mul_one] using trace_pairing A X 1

/-- Any rectangular family with the two prescribed diagonal marginals
must have equal target masses. -/
theorem equal_mass (A : R → Matrix I J ℝ) (a : I → ℝ) (b : J → ℝ)
    (ha : push A 1 = diagonal a) (hb : pull A 1 = diagonal b) :
    ∑ i, a i = ∑ j, b j := by
  simpa only [ha, hb, Matrix.mul_one, Matrix.one_mul, trace_diagonal] using
    trace_pairing A 1 1

/-- Literal unitality and trace preservation force equal dimensions. -/
theorem card_eq_of_unital_trace_preserving (A : R → Matrix I J ℝ)
    (hI : push A 1 = 1) (hTP : ∀ X, trace (push A X) = trace X) :
    Fintype.card I = Fintype.card J := by
  have h := hTP 1
  rw [hI, trace_one, trace_one] at h
  exact Nat.cast_injective h

/-- A scalar output at the identity has exactly the rectangular dimension ratio. -/
theorem scalar_target_of_trace_preserving [Nonempty I] (A : R → Matrix I J ℝ) (c : ℝ)
    (hI : push A 1 = c • (1 : Matrix I I ℝ)) (hTP : ∀ X, trace (push A X) = trace X) :
    c = (Fintype.card J : ℝ) / Fintype.card I := by
  have h := hTP 1
  rw [hI, trace_smul, smul_eq_mul, trace_one, trace_one] at h
  exact (eq_div_iff (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)).2 h

end General

variable [DecidableEq I] [DecidableEq J]

/-- One real transition amplitude for each pair of indices. -/
def transition (K : Matrix I J ℝ) (p : I × J) : Matrix I J ℝ :=
  single p.1 p.2 (Real.sqrt (K p.1 p.2))

/-- Arbitrary input coherences vanish under the matrix-unit Kraus sum. -/
theorem push_transition (K : Matrix I J ℝ) (hK : ∀ i j, 0 ≤ K i j) (X : Matrix J J ℝ) :
    push (transition K) X = diagonal (fun i => ∑ j, K i j * X j j) := by
  rw [push, Fintype.sum_prod_type, ← sum_single_eq_diagonal]
  apply Finset.sum_congr rfl
  intro i _
  calc
    _ = ∑ j, single i i (K i j * X j j) := by
      apply Finset.sum_congr rfl
      intro j _
      simp only [transition, transpose_single, single_mul_mul_single]
      rw [mul_right_comm, Real.mul_self_sqrt (hK i j)]
    _ = _ := (map_sum (singleAddMonoidHom i i) (fun j => K i j * X j j) Finset.univ).symm

theorem pull_transition (K : Matrix I J ℝ) (hK : ∀ i j, 0 ≤ K i j) (Y : Matrix I I ℝ) :
    pull (transition K) Y = diagonal (fun j => ∑ i, K i j * Y i i) := by
  have h := push_transition Kᵀ (fun j i => hK i j) Y
  rw [pull, push, Fintype.sum_prod_type, Finset.sum_comm]
  rw [push, Fintype.sum_prod_type] at h
  simpa only [transition, transpose_single, transpose_apply] using h

/-- A diagonal multiplier for congruence by the square root of a scaling. -/
def root (u : I → ℝ) : Matrix I I ℝ := diagonal fun i => Real.sqrt (u i)

theorem reweight_transition (K : Matrix I J ℝ) (u : I → ℝ) (v : J → ℝ)
    (hu : ∀ i, 0 ≤ u i) (hv : ∀ j, 0 ≤ v j) :
    reweight (transition K) (root u) (root v) =
      transition (diagonal u * K * diagonal v) := by
  funext p
  rcases p with ⟨i, j⟩
  ext s t
  simp only [reweight, root, transition, mul_diagonal, diagonal_mul, single_apply]
  by_cases h : i = s ∧ j = t
  · rw [if_pos h, if_pos h, ← h.1, ← h.2, Real.sqrt_mul' _ (hv j), Real.sqrt_mul (hu i)]
  · rw [if_neg h, if_neg h, mul_zero, zero_mul]

private theorem root_transpose (u : I → ℝ) : (root u)ᵀ = root u :=
  diagonal_transpose _

private theorem root_sandwich (u d : I → ℝ) (hu : ∀ i, 0 ≤ u i) :
    root u * diagonal d * root u = diagonal (fun i => u i * d i) := by
  rw [root, diagonal_mul_diagonal, diagonal_mul_diagonal]
  apply congrArg diagonal
  funext i
  rw [mul_right_comm, Real.mul_self_sqrt (hu i)]

private theorem root_square (u : I → ℝ) (hu : ∀ i, 0 ≤ u i) :
    root u * root u = diagonal u := by
  rw [root, diagonal_mul_diagonal]
  exact congrArg diagonal (funext fun i => Real.mul_self_sqrt (hu i))

/-- The left congruence enforces exactly the prescribed row marginal
when and only when the row multiplier is the classical Sinkhorn quotient. -/
theorem row_update_iff (K : Matrix I J ℝ) (u : I → ℝ) (v : J → ℝ) (a : I → ℝ)
    (hK : ∀ i j, 0 ≤ K i j) (hu : ∀ i, 0 ≤ u i) (hv : ∀ j, 0 ≤ v j)
    (hrow : ∀ i, (∑ j, K i j * v j) ≠ 0) :
    push (reweight (transition K) (root u) (root v)) 1 = diagonal a ↔
      ∀ i, u i = a i / ∑ j, K i j * v j := by
  rw [push_reweight, Matrix.mul_one, root_transpose v, root_transpose u, root_square v hv,
    push_transition K hK, root_sandwich u _ hu, diagonal_injective.eq_iff, funext_iff]
  simp only [diagonal_apply_eq]
  exact forall_congr' fun i => (eq_div_iff (hrow i)).symm

/-- The adjoint congruence similarly determines the column multiplier.
The row multiplier here can be the output of the preceding row update. -/
theorem col_update_iff (K : Matrix I J ℝ) (u : I → ℝ) (v : J → ℝ) (b : J → ℝ)
    (hK : ∀ i j, 0 ≤ K i j) (hu : ∀ i, 0 ≤ u i) (hv : ∀ j, 0 ≤ v j)
    (hcol : ∀ j, (∑ i, K i j * u i) ≠ 0) :
    pull (reweight (transition K) (root u) (root v)) 1 = diagonal b ↔
      ∀ j, v j = b j / ∑ i, K i j * u i := by
  rw [pull_reweight, Matrix.mul_one, root_transpose u, root_transpose v, root_square u hu,
    pull_transition K hK, root_sandwich v _ hv, diagonal_injective.eq_iff, funext_iff]
  simp only [diagonal_apply_eq]
  exact forall_congr' fun j => (eq_div_iff (hcol j)).symm

end InfoGeometry.Quantum.KrausSinkhorn

end
