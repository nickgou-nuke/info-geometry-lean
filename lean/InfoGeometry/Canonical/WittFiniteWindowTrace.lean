/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Finsupp.Basic
import InfoGeometry.Canonical.WittFiniteRankCocycleBridge
set_option autoImplicit false

/-!
# Finite-window diagonal traces on the integer Finsupp carrier

This is an algebraic finite sum on `ℤ →₀ R`; it is not Mathlib's ambient
infinite-dimensional `LinearMap.trace`.  The theorem below records the exact
support condition needed for independence of the chosen finite window.
-/

namespace InfoGeometry.Canonical.WittFiniteWindowTrace

open scoped BigOperators

/-- Sum of diagonal coefficients of a linear endomorphism on a finite window. -/
noncomputable def finDiagTrace {R : Type*} [CommRing R]
    (F : (ℤ →₀ R) →ₗ[R] (ℤ →₀ R)) (S : Finset ℤ) : R :=
  ∑ k ∈ S, F (Finsupp.single k 1) k

/-- Coordinate expansion of a finitely supported vector over a chosen window. -/
noncomputable def windowVector {R : Type*} [CommRing R] (S : Finset ℤ)
    (v : ℤ →₀ R) : ℤ →₀ R :=
  ∑ i ∈ S, v i • Finsupp.single i 1

/-- If the support lies in the window, the finite coordinate expansion is the
original Finsupp vector. -/
theorem windowVector_eq_of_support {R : Type*} [CommRing R]
    (S : Finset ℤ) (v : ℤ →₀ R) (hS : v.support ⊆ S) :
    windowVector S v = v := by
  unfold windowVector
  simp only [Finsupp.smul_single_one]
  calc
    (∑ i ∈ S, Finsupp.single i (v i)) =
        ∑ i ∈ v.support, Finsupp.single i (v i) := by
      symm
      apply Finset.sum_subset hS
      intro i hi hnot
      have hzero : v i = 0 := Finsupp.notMem_support_iff.mp hnot
      simp [hzero]
    _ = v := v.sum_single

/-- Enlarging a window by indices where the diagonal coefficient vanishes does
not change the finite diagonal sum. -/
theorem finDiagTrace_window_independent {R : Type*} [CommRing R]
    (F : (ℤ →₀ R) →ₗ[R] (ℤ →₀ R)) (S₁ S₂ : Finset ℤ)
    (hsub : S₁ ⊆ S₂)
    (hzero : ∀ k ∈ S₂ \ S₁, F (Finsupp.single k 1) k = 0) :
    finDiagTrace F S₁ = finDiagTrace F S₂ := by
  unfold finDiagTrace
  apply Finset.sum_subset hsub
  intro k hk hnot
  exact hzero k (Finset.mem_sdiff.mpr ⟨hk, hnot⟩)

/-- Cyclicity of a finite matrix contraction by `Finset.sum_comm`, the
finite-sum identity underlying finite-window commutator traces. -/
theorem finiteWindow_matrix_trace_mul_comm {R α : Type*} [CommRing R]
    [DecidableEq α]
    (S : Finset α) (A B : α → α → R) :
    (∑ i ∈ S, ∑ j ∈ S, A i j * B j i) =
      ∑ i ∈ S, ∑ j ∈ S, B i j * A j i := by
  calc
    (∑ i ∈ S, ∑ j ∈ S, A i j * B j i) =
        ∑ i ∈ S, ∑ j ∈ S, B j i * A i j := by
      apply Finset.sum_congr rfl
      intro i hi
      apply Finset.sum_congr rfl
      intro j hj
      exact mul_comm _ _
    _ = ∑ i ∈ S, ∑ j ∈ S, B i j * A j i := by
      rw [Finset.sum_comm]

/-- A finite-window trace of a composition is the corresponding finite matrix
contraction whenever the inner map sends each window basis vector back into the
window. -/
theorem finDiagTrace_comp_eq_double_sum {R : Type*} [CommRing R]
    (F G : (ℤ →₀ R) →ₗ[R] (ℤ →₀ R)) (S : Finset ℤ)
    (hG : ∀ k ∈ S, (G (Finsupp.single k 1)).support ⊆ S) :
    finDiagTrace (F.comp G) S =
      ∑ k ∈ S, ∑ j ∈ S,
        G (Finsupp.single k 1) j * F (Finsupp.single j 1) k := by
  unfold finDiagTrace
  apply Finset.sum_congr rfl
  intro k hk
  have hexpand : G (Finsupp.single k 1) =
      ∑ j ∈ S, (G (Finsupp.single k 1)) j • Finsupp.single j 1 := by
    simpa [windowVector] using
      (windowVector_eq_of_support S (G (Finsupp.single k 1)) (hG k hk)).symm
  change F (G (Finsupp.single k 1)) k = _
  conv_lhs => rw [hexpand]
  rw [map_sum]
  rw [Finsupp.finsetSum_apply]
  change (∑ j ∈ S,
      (F ((G (Finsupp.single k 1)) j • Finsupp.single j 1)) k) = _
  apply Finset.sum_congr rfl
  intro j hj
  rw [← Finsupp.smul_single_one, map_smul]
  simp [Finsupp.smul_apply]

/-- Cyclicity for endomorphisms preserving a finite coordinate window of
`ℤ →₀ R`. This is the operator form of the finite `sum_comm` contraction
identity. The module's axiom audit is reported separately from this finite-sum
argument. -/
theorem finDiagTrace_comp_comm {R : Type*} [CommRing R]
    (F G : (ℤ →₀ R) →ₗ[R] (ℤ →₀ R)) (S : Finset ℤ)
    (hF : ∀ k ∈ S, (F (Finsupp.single k 1)).support ⊆ S)
    (hG : ∀ k ∈ S, (G (Finsupp.single k 1)).support ⊆ S) :
    finDiagTrace (F.comp G) S = finDiagTrace (G.comp F) S := by
  rw [finDiagTrace_comp_eq_double_sum F G S hG,
    finDiagTrace_comp_eq_double_sum G F S hF]
  exact finiteWindow_matrix_trace_mul_comm S
    (fun i j => G (Finsupp.single i 1) j)
    (fun i j => F (Finsupp.single i 1) j)

/-- The diagonal trace of a commutator vanishes for two endomorphisms that
preserve the chosen finite coordinate window. -/
theorem finDiagTrace_commutator_eq_zero {R : Type*} [CommRing R]
    (F G : (ℤ →₀ R) →ₗ[R] (ℤ →₀ R)) (S : Finset ℤ)
    (hF : ∀ k ∈ S, (F (Finsupp.single k 1)).support ⊆ S)
    (hG : ∀ k ∈ S, (G (Finsupp.single k 1)).support ⊆ S) :
    finDiagTrace (F.comp G - G.comp F) S = 0 := by
  simp only [finDiagTrace, LinearMap.sub_apply, Finsupp.sub_apply]
  rw [Finset.sum_sub_distrib]
  have hcyc := finDiagTrace_comp_comm F G S hF hG
  unfold finDiagTrace at hcyc
  exact sub_eq_zero.mpr hcyc

/-- The repository's Witt half-density convention gives the positive mode-2
coefficient `((2^3 - 2) / 12) = 1/2`. This records the sign used by the native
owner, rather than importing a sign from a different curvature convention. -/
theorem mode_two_boundary_trace_is_positive_half :
    InfoGeometry.OperatorAlgebra.WittHalfDensitySea.modeTrace 2 (-2) = (1 / 2 : ℚ) := by
  rw [InfoGeometry.OperatorAlgebra.WittHalfDensitySea.modeTrace_opposite]
  norm_num

theorem mode_two_boundary_cocycle_is_positive_half :
    InfoGeometry.OperatorAlgebra.WittHalfDensitySea.boundaryCocycleBilin
      (VirasoroProject.WittAlgebra.lgen ℚ 2)
      (VirasoroProject.WittAlgebra.lgen ℚ (-2)) = (1 / 2 : ℚ) := by
  rw [InfoGeometry.OperatorAlgebra.WittHalfDensitySea.boundaryCocycleBilin_lgen,
    mode_two_boundary_trace_is_positive_half]

/-- These hypothesized scalar equations are inconsistent over any nontrivial
ring in which `2` is invertible. This is only an arithmetic implication; it
does not assert that a coefficient of a Witt coboundary satisfies either
hypothesis. The displayed sign is the proposed negative-half convention; the
native Witt owner separately proves the positive-half value above. -/
theorem two_mode_coboundary_equations_inconsistent {R : Type*} [Ring R]
    [Nontrivial R] [Invertible (2 : R)] (b : R)
    (h₁ : (2 : R) * b = 0)
    (h₂ : (4 : R) * b = -(⅟ (2 : R))) : False := by
  have h₄ : (4 : R) * b = 0 := by
    calc
      (4 : R) * b = ((2 : R) * 2) * b := by norm_num
      _ = (2 : R) * ((2 : R) * b) := by rw [mul_assoc]
      _ = 0 := by rw [h₁]; simp
  have hi : ⅟ (2 : R) = 0 := by
    rw [h₄] at h₂
    exact (neg_eq_zero.mp h₂.symm)
  have hone : (1 : R) = 0 := by
    calc
      (1 : R) = (2 : R) * ⅟ (2 : R) := (mul_invOf_self (2 : R)).symm
      _ = 0 := by rw [hi]; simp
  exact one_ne_zero hone

/-- The same scalar obstruction with the sign actually used by the native
half-density Witt owner. -/
theorem two_mode_coboundary_equations_positive_inconsistent {R : Type*} [Ring R]
    [Nontrivial R] [Invertible (2 : R)] (b : R)
    (h₁ : (2 : R) * b = 0)
    (h₂ : (4 : R) * b = ⅟ (2 : R)) : False := by
  have h₄ : (4 : R) * b = 0 := by
    calc
      (4 : R) * b = ((2 : R) * 2) * b := by norm_num
      _ = (2 : R) * ((2 : R) * b) := by rw [mul_assoc]
      _ = 0 := by rw [h₁]; simp
  have hi : ⅟ (2 : R) = 0 := by
    rw [h₄] at h₂
    exact h₂.symm
  have hone : (1 : R) = 0 := by
    calc
      (1 : R) = (2 : R) * ⅟ (2 : R) := (mul_invOf_self (2 : R)).symm
      _ = 0 := by rw [hi]; simp
  exact one_ne_zero hone

end InfoGeometry.Canonical.WittFiniteWindowTrace

#print axioms InfoGeometry.Canonical.WittFiniteWindowTrace.finDiagTrace_window_independent
#print axioms InfoGeometry.Canonical.WittFiniteWindowTrace.finDiagTrace_comp_comm
#print axioms InfoGeometry.Canonical.WittFiniteWindowTrace.finDiagTrace_commutator_eq_zero
#print axioms InfoGeometry.Canonical.WittFiniteWindowTrace.finiteWindow_matrix_trace_mul_comm
#print axioms InfoGeometry.Canonical.WittFiniteWindowTrace.mode_two_boundary_cocycle_is_positive_half
#print axioms InfoGeometry.Canonical.WittFiniteWindowTrace.two_mode_coboundary_equations_inconsistent
#print axioms InfoGeometry.Canonical.WittFiniteWindowTrace.two_mode_coboundary_equations_positive_inconsistent
