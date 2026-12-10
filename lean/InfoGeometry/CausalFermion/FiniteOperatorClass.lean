/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.LinearAlgebra.Matrix.Rank

set_option autoImplicit false

noncomputable section

/-!
# Finite-dimensional causal-fermion operator class

This is the finite-dimensional complex Hilbert-space operator class from the
CFS definition: Hermitian matrices with at most `n` positive and at most `n`
negative eigenvalues, counted with multiplicity by Mathlib's spectral list.
Finite-dimensional matrices are automatically finite-rank. This module does
not identify a particular evaluation map or universal measure with a physical
spacetime construction.
-/

namespace InfoGeometry.CausalFermion

open scoped BigOperators

variable {d : ℕ} [DecidableEq (Fin d)]

/-- Number of positive eigenvalues, counted with multiplicity by the spectral list. -/
def positiveInertia (A : Matrix (Fin d) (Fin d) ℂ) (hA : A.IsHermitian) : ℕ :=
  Fintype.card {i : Fin d // 0 < hA.eigenvalues i}

/-- Number of negative eigenvalues, counted with multiplicity by the spectral list. -/
def negativeInertia (A : Matrix (Fin d) (Fin d) ℂ) (hA : A.IsHermitian) : ℕ :=
  Fintype.card {i : Fin d // hA.eigenvalues i < 0}

/-- The finite-dimensional CFS operator-class predicate with spin dimension bound `n`. -/
def admissibleOperator (n : ℕ) (A : Matrix (Fin d) (Fin d) ℂ) : Prop :=
  ∃ hA : A.IsHermitian,
    positiveInertia A hA ≤ n ∧ negativeInertia A hA ≤ n

/-- The carrier of finite-dimensional CFS operators with spin dimension bound `n`. -/
def FiniteCFSOperator (n d : ℕ) :=
  {A : Matrix (Fin d) (Fin d) ℂ // admissibleOperator n A}

theorem rank_le_twice_spinDimension
    (n : ℕ) (A : Matrix (Fin d) (Fin d) ℂ) (hA : admissibleOperator n A) :
    A.rank ≤ 2 * n := by
  classical
  obtain ⟨hHerm, hpos, hneg⟩ := hA
  rw [hHerm.rank_eq_card_non_zero_eigs]
  have hsplit (i : Fin d) : hHerm.eigenvalues i ≠ 0 ↔
      (0 < hHerm.eigenvalues i ∨ hHerm.eigenvalues i < 0) := by
    constructor
    · intro h
      rcases lt_or_gt_of_ne h with hneg | hpos
      · exact Or.inr hneg
      · exact Or.inl hpos
    · rintro (hpos | hneg) hzero <;> simp_all
  have hdis : Disjoint (fun i : Fin d => 0 < hHerm.eigenvalues i)
      (fun i => hHerm.eigenvalues i < 0) := by
    exact Pi.disjoint_iff.mpr fun i => Prop.disjoint_iff.mpr (by
      intro h
      exact (not_lt_of_gt h.1) h.2)
  calc
    Fintype.card {i // hHerm.eigenvalues i ≠ 0} =
        Fintype.card {i // 0 < hHerm.eigenvalues i ∨ hHerm.eigenvalues i < 0} :=
      Fintype.card_congr (Equiv.subtypeEquivRight hsplit)
    _ = positiveInertia A hHerm + negativeInertia A hHerm :=
      Fintype.card_subtype_or_disjoint _ _ hdis
    _ ≤ n + n := Nat.add_le_add hpos hneg
    _ = 2 * n := by omega

theorem zero_admissibleOperator (n : ℕ) :
    admissibleOperator (d := d) n (0 : Matrix (Fin d) (Fin d) ℂ) := by
  let h0 : (0 : Matrix (Fin d) (Fin d) ℂ).IsHermitian := by
    simp [Matrix.IsHermitian]
  have heig : h0.eigenvalues = 0 := h0.eigenvalues_eq_zero_iff.mpr rfl
  refine ⟨h0, ?_, ?_⟩
  · simp [positiveInertia, heig]
  · simp [negativeInertia, heig]

/-- A concrete inhabitant of the finite CFS operator class: the zero operator. -/
def zeroFiniteCFSOperator (n d : ℕ) : FiniteCFSOperator n d :=
  ⟨0, zero_admissibleOperator n⟩

end InfoGeometry.CausalFermion
