/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import InfoGeometry.QuantumContext.MatrixGNS
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.LinearAlgebra.Isomorphisms

/-!
# Finite corpus GNS space, including unseen contexts

Index the complete finite set of derivations or contexts by `ι`. A nonnegative
weight function gives a positive functional on the full real matrix algebra.
The vector for an observable is the matrix with its columns scaled by the
square roots of their weights. The resulting Hilbert subspace realizes the
quotient by the existing `MatrixGNS.gnsLeftIdeal`. A word event is a
projection on contexts, and its squared orbit norm is the total event mass.
-/

noncomputable section

namespace InfoGeometry.QuantumContext.CorpusGNS

open MatrixGNS

variable {ι : Type*} [Fintype ι] (w : ι → ℝ)

/-- Coordinates are ordered by input context, then by output context. -/
def orbit : Matrix ι ι ℝ →ₗ[ℝ] EuclideanSpace ℝ (ι × ι) where
  toFun A := WithLp.toLp 2 fun ij => Real.sqrt (w ij.1) * A ij.2 ij.1
  map_add' A B := by
    apply PiLp.ext
    intro ij
    exact mul_add (Real.sqrt (w ij.1)) (A ij.2 ij.1) (B ij.2 ij.1)
  map_smul' c A := by
    apply PiLp.ext
    intro ij
    exact mul_left_comm (Real.sqrt (w ij.1)) c (A ij.2 ij.1)

/-- The actual cyclic subspace, which can be proper when some weights vanish. -/
abbrev Space := ↥(LinearMap.range (orbit w))

theorem space_complete : CompleteSpace (Space w) :=
  FiniteDimensional.complete ℝ (Space w)

/-- Canonical class map into the Hilbert realization of the quotient. -/
def ket : Matrix ι ι ℝ →ₗ[ℝ] Space w := (orbit w).rangeRestrict

omit [Fintype ι] in
theorem ket_surjective : Function.Surjective (ket w) :=
  (orbit w).surjective_rangeRestrict

/-- The first isomorphism theorem identifies the null quotient with this space. -/
def quotientEquiv : (Matrix ι ι ℝ ⧸ LinearMap.ker (ket w)) ≃ₗ[ℝ] Space w :=
  (ket w).quotKerEquivOfSurjective (ket_surjective w)

omit [Fintype ι] in
theorem quotientEquiv_mk (A : Matrix ι ι ℝ) :
    quotientEquiv w (Submodule.Quotient.mk A) = ket w A :=
  LinearMap.quotKerEquivOfSurjective_apply_mk (ket w) (ket_surjective w) A

variable [DecidableEq ι]

theorem ket_inner (hw : ∀ i, 0 ≤ w i) (A B : Matrix ι ι ℝ) :
    inner ℝ (ket w A) (ket w B) = gnsInner (Matrix.diagonal w) A B := by
  change inner ℝ (orbit w A) (orbit w B) = _
  rw [PiLp.inner_apply, Fintype.sum_prod_type, gnsInner_eq_trace, diagonal_trace_mul]
  apply Finset.sum_congr rfl
  intro i _
  rw [Matrix.mul_apply, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  rw [Real.inner_apply]
  change Real.sqrt (w i) * A j i * (Real.sqrt (w i) * B j i) = w i * (A j i * B j i)
  rw [mul_mul_mul_comm, Real.mul_self_sqrt (hw i)]

/-- The algebraic and Hilbert null contexts agree, including at zero weights. -/
theorem mem_ker_iff (hw : ∀ i, 0 ≤ w i) (A : Matrix ι ι ℝ) :
    A ∈ LinearMap.ker (ket w) ↔ gnsLeftIdeal (Matrix.diagonal w) A := by
  rw [LinearMap.mem_ker, gnsLeftIdeal, ← ket_inner w hw, inner_self_eq_zero]

theorem ket_eq_zero_iff (hw : ∀ i, 0 ≤ w i) (A : Matrix ι ι ℝ) :
    ket w A = 0 ↔ ∀ i, 0 < w i → ∀ j, A j i = 0 := by
  rw [← LinearMap.mem_ker, mem_ker_iff w hw, gnsLeftIdeal_diagonal_iff w hw]

variable (hw : ∀ i, 0 ≤ w i)

private def onQuotient (A : Matrix ι ι ℝ) :
    (Matrix ι ι ℝ ⧸ LinearMap.ker (ket w)) →ₗ[ℝ] Space w :=
  (LinearMap.ker (ket w)).liftQ ((ket w).comp (LinearMap.mulLeft ℝ A)) (by
    intro B hB
    change A * B ∈ LinearMap.ker (ket w)
    exact (mem_ker_iff w hw _).mpr
      (gnsLeftIdeal_mul_left w hw B A ((mem_ker_iff w hw B).mp hB)))

private def act (A : Matrix ι ι ℝ) : Module.End ℝ (Space w) :=
  (onQuotient w hw A).comp (quotientEquiv w).symm.toLinearMap

private theorem act_ket (A B : Matrix ι ι ℝ) :
    act w hw A (ket w B) = ket w (A * B) := by
  change onQuotient w hw A ((quotientEquiv w).symm (ket w B)) = _
  rw [← quotientEquiv_mk w B, LinearEquiv.symm_apply_apply]
  rfl

/-- Left multiplication descends to an algebra representation on the cyclic space. -/
def left : Matrix ι ι ℝ →ₐ[ℝ] Module.End ℝ (Space w) where
  toFun := act w hw
  map_one' := by
    apply LinearMap.ext
    intro x
    obtain ⟨B, rfl⟩ := ket_surjective w x
    change act w hw 1 (ket w B) = ket w B
    rw [act_ket, one_mul]
  map_mul' A B := by
    apply LinearMap.ext
    intro x
    obtain ⟨C, rfl⟩ := ket_surjective w x
    change act w hw (A * B) (ket w C) = act w hw A (act w hw B (ket w C))
    rw [act_ket, act_ket, act_ket, mul_assoc]
  map_zero' := by
    apply LinearMap.ext
    intro x
    obtain ⟨B, rfl⟩ := ket_surjective w x
    change act w hw 0 (ket w B) = 0
    rw [act_ket, zero_mul, map_zero]
  map_add' A B := by
    apply LinearMap.ext
    intro x
    obtain ⟨C, rfl⟩ := ket_surjective w x
    change act w hw (A + B) (ket w C) = act w hw A (ket w C) + act w hw B (ket w C)
    rw [act_ket, act_ket, act_ket, add_mul, map_add]
  commutes' r := by
    apply LinearMap.ext
    intro x
    obtain ⟨B, rfl⟩ := ket_surjective w x
    change act w hw (algebraMap ℝ (Matrix ι ι ℝ) r) (ket w B) = r • ket w B
    rw [act_ket, Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul, map_smul]

@[simp] theorem left_ket (A B : Matrix ι ι ℝ) :
    left w hw A (ket w B) = ket w (A * B) :=
  act_ket w hw A B

theorem left_adjoint (A : Matrix ι ι ℝ) (x y : Space w) :
    inner ℝ (left w hw A x) y = inner ℝ x (left w hw A.transpose y) := by
  obtain ⟨B, rfl⟩ := ket_surjective w x
  obtain ⟨C, rfl⟩ := ket_surjective w y
  rw [left_ket, left_ket, ket_inner w hw, ket_inner w hw, gnsInner_eq_trace,
    gnsInner_eq_trace, Matrix.transpose_mul, Matrix.mul_assoc B.transpose]

/-- The class of the identity has squared norm equal to total corpus mass. -/
def vacuum : Space w := ket w (1 : Matrix ι ι ℝ)

@[simp] theorem left_vacuum (A : Matrix ι ι ℝ) :
    left w hw A (vacuum w) = ket w A := by
  rw [vacuum, left_ket, mul_one]

theorem cyclic : Function.Surjective (fun A => left w hw A (vacuum w)) := by
  intro x
  obtain ⟨B, rfl⟩ := ket_surjective w x
  exact ⟨B, left_vacuum w hw B⟩

theorem expectation (A : Matrix ι ι ℝ) :
    inner ℝ (vacuum w) (left w hw A (vacuum w)) = ∑ i, w i * A i i := by
  rw [vacuum, left_ket, ket_inner w hw]
  exact (gns_expectation_reproduction (Matrix.diagonal w) A).trans (diagonal_trace_mul w A)

theorem vacuum_mass (hn : ∀ i, 0 ≤ w i) : ‖vacuum w‖ ^ 2 = ∑ i, w i := by
  simpa only [map_one, Module.End.one_apply, real_inner_self_eq_norm_sq, Matrix.one_apply_eq,
    mul_one] using expectation w hn 1

variable {α : Type*} [DecidableEq α]

/-- Project onto the derivations that produce the given observable word. -/
def wordProjector (obs : ι → α) (a : α) : Matrix ι ι ℝ :=
  Matrix.diagonal fun i => if obs i = a then 1 else 0

theorem wordProjector_sq (obs : ι → α) (a : α) :
    wordProjector obs a * wordProjector obs a = wordProjector obs a := by
  unfold wordProjector
  rw [Matrix.diagonal_mul_diagonal]
  apply congrArg Matrix.diagonal
  funext i
  by_cases h : obs i = a <;> simp [h]

/-- Coarse word mass sums over the hidden derivation labels, including ties. -/
theorem word_mass (hn : ∀ i, 0 ≤ w i) (obs : ι → α) (a : α) :
    ‖ket w (wordProjector obs a)‖ ^ 2 = ∑ i, if obs i = a then w i else 0 := by
  have hT : (wordProjector obs a).transpose = wordProjector obs a :=
    Matrix.diagonal_transpose _
  rw [← real_inner_self_eq_norm_sq, ket_inner w hn, gnsInner_eq_trace, hT,
    wordProjector_sq, diagonal_trace_mul]
  apply Finset.sum_congr rfl
  intro i _
  rw [wordProjector, Matrix.diagonal_apply_eq]
  by_cases h : obs i = a <;> simp [h]

end InfoGeometry.QuantumContext.CorpusGNS
