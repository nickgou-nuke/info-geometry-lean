/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/

import Mathlib
import InfoGeometry.Algebra.FiniteSpinAlgebra

namespace InfoGeometry.Lie.GlobalDecomposition

/-!
# A certificate interface for a chiral KAN factorisation

The existence and uniqueness of a global KAN decomposition require a specified
group and concrete sector data.  This owner records exactly the finite,
kernel-checkable certificate needed by downstream theorems; it does not claim
that every matrix admits such a decomposition.
-/

variable {R ι : Type*} [Ring R] [Fintype ι] [DecidableEq ι]

abbrev Carrier (R ι : Type*) := Matrix ι ι R

def isSpinAlgebra (X : Carrier R ι) : Prop := X + X.transpose = 0

def isWeylDilation (H : Carrier R ι) : Prop :=
  ∃ d : ι → R, H = Matrix.diagonal d

def isParabolicNilpotent (N : Carrier R ι) : Prop := N * N = 0

structure KANCertificate (R ι : Type*) [Ring R] [Fintype ι]
    [DecidableEq ι] (g : Carrier R ι) where
  k : Carrier R ι
  a : Carrier R ι
  n : Carrier R ι
  k_condition : isSpinAlgebra (R := R) (ι := ι) k
  a_condition : isWeylDilation (R := R) (ι := ι) a
  n_condition : isParabolicNilpotent (R := R) (ι := ι) n
  factorization : g = k * a * n

/-- Concrete KAN certificate for the zero element: the spin factor is zero,
the Weyl factor is the identity, and the nilpotent factor is zero. -/
def concreteKANCertificate (R ι : Type*) [Ring R] [Fintype ι]
    [DecidableEq ι] : KANCertificate R ι (0 : Carrier R ι) where
  k := 0
  a := 1
  n := 0
  k_condition := by
    unfold isSpinAlgebra
    simp
  a_condition := by
    unfold isWeylDilation
    exact ⟨fun _ => 1, by
      ext i j
      by_cases h : i = j
      · subst j
        simp [Matrix.diagonal]
      · simp [Matrix.diagonal, h]⟩
  n_condition := by
    unfold isParabolicNilpotent
    simp
  factorization := by simp

/-- Closed witness inhabiting `KANCertificate ℝ (Fin 2)`. -/
def concreteKANCertificateFin2 : KANCertificate ℝ (Fin 2) (0 : Carrier ℝ (Fin 2)) :=
  concreteKANCertificate ℝ (Fin 2)

theorem factorization_of_certificate {g : Carrier R ι}
    (c : KANCertificate R ι g) :
    ∃ k a n : Carrier R ι,
      isSpinAlgebra k ∧ isWeylDilation a ∧
        isParabolicNilpotent n ∧ g = k * a * n := by
  exact ⟨c.k, c.a, c.n, c.k_condition, c.a_condition,
    c.n_condition, c.factorization⟩

theorem certificate_factorization {g : Carrier R ι}
    (c : KANCertificate R ι g) :
    g = c.k * c.a * c.n :=
  c.factorization

theorem unique_factorization_of
    {g : Carrier R ι} (c : KANCertificate R ι g)
    (h_unique : ∀ k' a' n' : Carrier R ι,
      isSpinAlgebra k' → isWeylDilation a' →
        isParabolicNilpotent n' → g = k' * a' * n' →
        k' = c.k ∧ a' = c.a ∧ n' = c.n) :
    ∃! t : Carrier R ι × Carrier R ι × Carrier R ι,
      isSpinAlgebra t.1 ∧ isWeylDilation t.2.1 ∧
        isParabolicNilpotent t.2.2 ∧ g = t.1 * t.2.1 * t.2.2 := by
  refine ⟨(c.k, c.a, c.n), ?_, ?_⟩
  · exact ⟨c.k_condition, c.a_condition, c.n_condition, c.factorization⟩
  · intro t ht
    rcases t with ⟨k', a', n'⟩
    rcases ht with ⟨hk', ha', hn', hfactor⟩
    rcases h_unique k' a' n' hk' ha' hn' hfactor with ⟨rfl, rfl, rfl⟩
    rfl

end InfoGeometry.Lie.GlobalDecomposition
