/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
module

public import Mathlib.Algebra.Algebra.Basic
public import Mathlib.Algebra.Module.LinearMap.Defs
public import Mathlib.Data.Matrix.Basic
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NoncommRing
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Rotational Invariants of the Full 3x3 Quadrupole Tensor & Peirce Inter-Subshell Splitting

This module formalizes the exact algebraic geometry underlying the full 3x3 nuclear quadrupole
tensor classification (`full_quadrupole_tensor.jl`), resolving orientation sign-flip ambiguities
in `Q₂₀(z)` and proving the noncommutative Peirce inter-subshell decomposition theorem:

1. **Orthogonal Rotation Invariants of Symmetric 3x3 Tensors (`Matrix (Fin 3) (Fin 3) R`)**:
   - `quadNormSq T = Tr(T * T)` and `quadDet T = det T` (which determine `Q_tot` and triaxiality
     `γ = (1/3) arccos(4 det T / Q_tot³)`) are strictly invariant under orthogonal frame
     rotations `T ↦ O * T * Oᵀ` (`quadNormSq_conj_orthog`, `quadDet_conj_orthog`,
     `trace_conj_orthog`, `isSymm_conj_orthog`).
2. **Exact 90° Orientation Sign-Flip Theorem (`rot90X`, `axialTensor`)**:
   - Rotating an axial oblate/prolate quadrupole tensor `diag(q, q, -2q)` by `rot90X` flips the
     laboratory `z`-projection `(2, 2)` entry from `-2q` to `+q` (explaining why `+q` along `z`
     can represent a rotated axial oblate shape) while preserving `quadNormSq`, `quadDet`, and
     tracelessness identically.
3. **Peirce Inter-Subshell Quadrupole Decomposition (`[Ring A]`)**:
   - Over an arbitrary noncommutative ring `[Ring A]` with finite orthogonal idempotent shell
     projectors `P : ι → A` (`∑ a, P a = 1`, `P a * P b = δ_ab P a`) and cyclic trace `τ`,
     `τ (Q * ρ)` splits into an intra-subshell diagonal sum and an inter-subshell coherence sum
     `∑ a, ∑ b ≠ a, τ ((P a * Q * P b) * (P b * ρ * P a))`, showing that intra-subshell
     truncation matches the full expectation value iff inter-subshell coherence vanishes.
-/

namespace InfoGeometry.Physics.QuadrupoleTensorInvariants

open scoped BigOperators Matrix
open Finset Matrix

section MatrixInvariants

variable {R : Type*} [CommRing R]

/-- Squared Frobenius / rotational norm `Tr(T * T)` proportional to `Q_tot²`. -/
def quadNormSq (T : Matrix (Fin 3) (Fin 3) R) : R :=
  Matrix.trace (T * T)

/-- Cubic determinant invariant `det T` governing Bohr triaxiality `cos(3γ)`. -/
def quadDet (T : Matrix (Fin 3) (Fin 3) R) : R :=
  Matrix.det T

theorem trace_conj_orthog (O T : Matrix (Fin 3) (Fin 3) R)
    (hOtO : Oᵀ * O = 1) :
    Matrix.trace (O * T * Oᵀ) = Matrix.trace T := by
  calc
    Matrix.trace (O * T * Oᵀ) = Matrix.trace (O * (T * Oᵀ)) := by rw [Matrix.mul_assoc]
    _ = Matrix.trace ((T * Oᵀ) * O) := Matrix.trace_mul_comm O (T * Oᵀ)
    _ = Matrix.trace (T * (Oᵀ * O)) := by rw [Matrix.mul_assoc]
    _ = Matrix.trace T := by rw [hOtO, Matrix.mul_one]

theorem quadNormSq_conj_orthog (O T : Matrix (Fin 3) (Fin 3) R)
    (hOtO : Oᵀ * O = 1) :
    quadNormSq (O * T * Oᵀ) = quadNormSq T := by
  unfold quadNormSq
  have hmul : (O * T * Oᵀ) * (O * T * Oᵀ) = O * (T * T) * Oᵀ := by
    calc
      (O * T * Oᵀ) * (O * T * Oᵀ)
          = O * T * (Oᵀ * O) * T * Oᵀ := by simp only [Matrix.mul_assoc]
      _ = O * T * 1 * T * Oᵀ := by rw [hOtO]
      _ = O * (T * T) * Oᵀ := by simp only [Matrix.mul_one, Matrix.mul_assoc]
  rw [hmul]
  exact trace_conj_orthog O (T * T) hOtO

theorem quadDet_conj_orthog (O T : Matrix (Fin 3) (Fin 3) R)
    (hOOt : O * Oᵀ = 1) :
    quadDet (O * T * Oᵀ) = quadDet T := by
  unfold quadDet
  rw [Matrix.det_mul, Matrix.det_mul]
  calc
    O.det * T.det * Oᵀ.det = (O.det * Oᵀ.det) * T.det := by rw [mul_right_comm]
    _ = (O * Oᵀ).det * T.det := by rw [← Matrix.det_mul]
    _ = T.det := by rw [hOOt, Matrix.det_one, one_mul]

theorem isSymm_conj_orthog (O T : Matrix (Fin 3) (Fin 3) R)
    (hT : Tᵀ = T) :
    (O * T * Oᵀ)ᵀ = O * T * Oᵀ := by
  rw [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose, hT, Matrix.mul_assoc]

/-- 90-degree rotation around the x-axis sending the z-axis onto the y-axis. -/
def rot90X : Matrix (Fin 3) (Fin 3) R :=
  !![1, 0, 0; 0, 0, -1; 0, 1, 0]

theorem rot90X_mul_transpose :
    (rot90X (R := R)) * (rot90X (R := R))ᵀ = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [rot90X, Matrix.mul_apply, Fin.sum_univ_three]

theorem rot90X_transpose_mul :
    (rot90X (R := R))ᵀ * (rot90X (R := R)) = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [rot90X, Matrix.mul_apply, Fin.sum_univ_three]

/-- 90-degree rotation around the y-axis sending the x-axis onto the negative z-axis. -/
def rot90Y : Matrix (Fin 3) (Fin 3) R :=
  !![0, 0, 1; 0, 1, 0; -1, 0, 0]

/-- 3D spatial rotations do not commute: `rot90X * rot90Y ≠ rot90Y * rot90X` over any nontrivial ring. -/
theorem rot90X_mul_rot90Y_ne [Nontrivial R] :
    (rot90X : Matrix (Fin 3) (Fin 3) R) * rot90Y ≠
      (rot90Y : Matrix (Fin 3) (Fin 3) R) * rot90X := by
  intro h
  have h01 := congrArg (fun M : Matrix (Fin 3) (Fin 3) R => M 0 1) h
  have hleft :
      ((rot90X : Matrix (Fin 3) (Fin 3) R) * (rot90Y : Matrix (Fin 3) (Fin 3) R)) 0 1 = 0 := by
    simp [rot90X, rot90Y, Matrix.mul_apply, Fin.sum_univ_three]
  have hright :
      ((rot90Y : Matrix (Fin 3) (Fin 3) R) * (rot90X : Matrix (Fin 3) (Fin 3) R)) 0 1 = 1 := by
    simp [rot90X, rot90Y, Matrix.mul_apply, Fin.sum_univ_three]
  rw [hleft, hright] at h01
  exact zero_ne_one h01

/-- Traceless axial quadrupole tensor `diag(q, q, -2q)` in its principal frame. -/
def axialTensor (q : R) : Matrix (Fin 3) (Fin 3) R :=
  Matrix.diagonal ![q, q, -(2 * q)]

theorem axialTensor_trace (q : R) :
    Matrix.trace (axialTensor q) = 0 := by
  simp [axialTensor, Matrix.trace, Fin.sum_univ_three]
  ring

theorem axialTensor_zz (q : R) :
    axialTensor q 2 2 = -(2 * q) := by
  simp [axialTensor]

theorem axialTensor_rot90X_zz (q : R) :
    ((rot90X (R := R)) * axialTensor q * (rot90X (R := R))ᵀ) 2 2 = q := by
  simp [rot90X, axialTensor, Matrix.mul_apply, Matrix.vecMul_apply_eq_sum, Fin.sum_univ_three]

theorem axialTensor_rot90X_invariants (q : R) :
    quadNormSq (rot90X * axialTensor q * rot90Xᵀ) = quadNormSq (axialTensor q) ∧
    quadDet (rot90X * axialTensor q * rot90Xᵀ) = quadDet (axialTensor q) ∧
    Matrix.trace (rot90X * axialTensor q * rot90Xᵀ) = 0 := by
  refine ⟨quadNormSq_conj_orthog rot90X (axialTensor q) rot90X_transpose_mul,
    quadDet_conj_orthog rot90X (axialTensor q) rot90X_mul_transpose, ?_⟩
  rw [trace_conj_orthog rot90X (axialTensor q) rot90X_transpose_mul, axialTensor_trace]

end MatrixInvariants

section PeirceInterSubshell

variable {A M ι : Type*} [Ring A] [AddCommMonoid M] [Fintype ι] [DecidableEq ι]

/-- Finite orthogonal idempotent partition (e.g. nuclear subshells `1f_{7/2}, 2p_{3/2}, 1f_{5/2}, 2p_{1/2}, 0g_{9/2}`). -/
structure ShellPeircePartition (A ι : Type*) [Ring A] [Fintype ι] [DecidableEq ι] where
  proj : ι → A
  complete : ∑ a : ι, proj a = 1
  orthog : ∀ a b : ι, proj a * proj b = if a = b then proj a else 0

namespace ShellPeircePartition

theorem idem (P : ShellPeircePartition A ι) (a : ι) : P.proj a * P.proj a = P.proj a := by
  simpa using P.orthog a a

theorem mul_ne (P : ShellPeircePartition A ι) {a b : ι} (hab : a ≠ b) : P.proj a * P.proj b = 0 := by
  simpa [hab] using P.orthog a b

/-- Intra-subshell projection of an operator `Q`: `∑ a, P_a * Q * P_a`. -/
def intraSubshell (P : ShellPeircePartition A ι) (Q : A) : A :=
  ∑ a : ι, P.proj a * Q * P.proj a

/-- Inter-subshell off-diagonal coherence of `Q`: `∑ a, ∑ b ≠ a, P_a * Q * P_b`. -/
def interSubshell (P : ShellPeircePartition A ι) (Q : A) : A :=
  ∑ a : ι, ∑ b ∈ Finset.univ.erase a, P.proj a * Q * P.proj b

theorem intra_add_inter_eq (P : ShellPeircePartition A ι) (Q : A) :
    P.intraSubshell Q + P.interSubshell Q = Q := by
  unfold intraSubshell interSubshell
  have hrow : ∀ a : ι,
      P.proj a * Q * P.proj a + ∑ b ∈ Finset.univ.erase a, P.proj a * Q * P.proj b =
        ∑ b : ι, P.proj a * Q * P.proj b := fun a =>
    Finset.add_sum_erase Finset.univ (fun b => P.proj a * Q * P.proj b) (Finset.mem_univ a)
  calc
    (∑ a : ι, P.proj a * Q * P.proj a) + (∑ a : ι, ∑ b ∈ Finset.univ.erase a, P.proj a * Q * P.proj b)
        = ∑ a : ι, (P.proj a * Q * P.proj a + ∑ b ∈ Finset.univ.erase a, P.proj a * Q * P.proj b) := by
            rw [← Finset.sum_add_distrib]
    _ = ∑ a : ι, ∑ b : ι, P.proj a * Q * P.proj b := by
            refine Finset.sum_congr rfl fun a _ => hrow a
    _ = ∑ a : ι, P.proj a * Q * (∑ b : ι, P.proj b) := by
            refine Finset.sum_congr rfl fun a _ => by rw [← Finset.mul_sum]
    _ = (∑ a : ι, P.proj a) * Q := by
            simp only [P.complete, mul_one, ← Finset.sum_mul]
    _ = Q := by rw [P.complete, one_mul]

/-- Exact Peirce block trace identity: `τ ((P a * Q * P b) * ρ) = τ ((P a * Q * P b) * (P b * ρ * P a))`. -/
theorem trace_peirce_block_mul (P : ShellPeircePartition A ι)
    (τ : A →+ M) (htrace : ∀ x y : A, τ (x * y) = τ (y * x)) (Q ρ : A) (a b : ι) :
    τ ((P.proj a * Q * P.proj b) * ρ) = τ ((P.proj a * Q * P.proj b) * (P.proj b * ρ * P.proj a)) := by
  calc
    τ ((P.proj a * Q * P.proj b) * ρ)
        = τ ((P.proj a * (P.proj a * Q * P.proj b * P.proj b)) * ρ) := by
            have hid : P.proj a * (P.proj a * Q * P.proj b * P.proj b) = P.proj a * Q * P.proj b := by
              calc
                P.proj a * (P.proj a * Q * P.proj b * P.proj b)
                    = (P.proj a * P.proj a) * Q * (P.proj b * P.proj b) := by noncomm_ring
                _ = P.proj a * Q * P.proj b := by rw [P.idem a, P.idem b]
            rw [hid]
    _ = τ ((P.proj a * Q * P.proj b) * (P.proj b * ρ * P.proj a)) := by
            calc
              τ ((P.proj a * (P.proj a * Q * P.proj b * P.proj b)) * ρ)
                  = τ (P.proj a * ((P.proj a * Q * P.proj b) * (P.proj b * ρ))) := by
                      congr 1; noncomm_ring
              _ = τ (((P.proj a * Q * P.proj b) * (P.proj b * ρ)) * P.proj a) :=
                      htrace (P.proj a) _
              _ = τ ((P.proj a * Q * P.proj b) * (P.proj b * ρ * P.proj a)) := by
                      congr 1; noncomm_ring

/-- **Peirce Inter-Subshell Quadrupole Decomposition Theorem**:
    `τ(Q ρ)` decomposes into intra-subshell expectations plus inter-subshell spin-orbit/pairing coherence. -/
theorem trace_quad_peirce_split (P : ShellPeircePartition A ι)
    (τ : A →+ M) (htrace : ∀ x y : A, τ (x * y) = τ (y * x)) (Q ρ : A) :
    τ (Q * ρ) =
      (∑ a : ι, τ ((P.proj a * Q * P.proj a) * (P.proj a * ρ * P.proj a))) +
      (∑ a : ι, ∑ b ∈ Finset.univ.erase a, τ ((P.proj a * Q * P.proj b) * (P.proj b * ρ * P.proj a))) := by
  have h1 : Q * ρ = P.intraSubshell Q * ρ + P.interSubshell Q * ρ := by
    rw [← add_mul, P.intra_add_inter_eq]
  rw [h1, map_add]
  congr 1
  · unfold intraSubshell
    rw [Finset.sum_mul, map_sum]
    refine Finset.sum_congr rfl fun a _ => P.trace_peirce_block_mul τ htrace Q ρ a a
  · unfold interSubshell
    rw [Finset.sum_mul, map_sum]
    refine Finset.sum_congr rfl fun a _ => by
      rw [Finset.sum_mul, map_sum]
      refine Finset.sum_congr rfl fun b _ => P.trace_peirce_block_mul τ htrace Q ρ a b

end ShellPeircePartition

section Cancellation

variable {G : Type*} [AddCommGroup G]

/-- Intra-subshell quadrupole truncation equals full `τ(Q ρ)` iff the inter-subshell coherence vanishes. -/
theorem trace_intra_eq_full_iff (P : ShellPeircePartition A ι)
    (τ : A →+ G) (htrace : ∀ x y : A, τ (x * y) = τ (y * x)) (Q ρ : A) :
    τ (P.intraSubshell Q * ρ) = τ (Q * ρ) ↔
      (∑ a : ι, ∑ b ∈ Finset.univ.erase a, τ ((P.proj a * Q * P.proj b) * (P.proj b * ρ * P.proj a))) = 0 := by
  have hsplit := P.trace_quad_peirce_split τ htrace Q ρ
  have hintra : τ (P.intraSubshell Q * ρ) =
      ∑ a : ι, τ ((P.proj a * Q * P.proj a) * (P.proj a * ρ * P.proj a)) := by
    unfold ShellPeircePartition.intraSubshell
    rw [Finset.sum_mul, map_sum]
    refine Finset.sum_congr rfl fun a _ => P.trace_peirce_block_mul τ htrace Q ρ a a
  rw [hsplit, hintra]
  constructor
  · intro h
    have := sub_eq_zero.mpr h.symm
    simpa [add_sub_cancel_left] using this
  · intro h
    rw [h, add_zero]

end Cancellation

end PeirceInterSubshell

end InfoGeometry.Physics.QuadrupoleTensorInvariants
