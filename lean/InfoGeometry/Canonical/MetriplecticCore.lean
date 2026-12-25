/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import Mathlib.Tactic
import InfoGeometry.Algebra.FiniteSpinAlgebra

/-!
# InfoGeometry.Canonical.MetriplecticCore

Finite metriplectic core:

* skew Poisson bracket lane,
* symmetric metric bracket lane,
* unified Leibniz bracket,
* first/second-law style structural readbacks.
-/

namespace InfoGeometry.Canonical.MetriplecticCore

/-- Ring commutator lane (Poisson-style finite algebraic seed). -/
def commutator {A : Type*} [Ring A] (x y : A) : A :=
  x * y - y * x

/-- Ring anticommutator lane (metric-style finite algebraic seed). -/
def anticommutator {A : Type*} [Ring A] (x y : A) : A :=
  x * y + y * x

theorem commutator_skew {A : Type*} [Ring A] (x y : A) :
    commutator x y = -commutator y x := by
  unfold commutator
  simp [sub_eq_add_neg]

theorem anticommutator_symm {A : Type*} [Ring A] (x y : A) :
    anticommutator x y = anticommutator y x := by
  unfold anticommutator
  simp [add_comm]

structure MetriplecticSystem (A : Type*) [Ring A] where
  poisson : A → A → A
  poisson_skew : ∀ x y, poisson x y = -poisson y x
  metric : A → A → A
  metric_symm : ∀ x y, metric x y = metric y x
  Hamiltonian : A
  Entropy : A
  hamiltonian_conserved : ∀ x, metric x Hamiltonian = 0
  entropy_casimir : ∀ x, poisson x Entropy = 0

namespace MetriplecticSystem

variable {A : Type*} [Ring A] (M : MetriplecticSystem A)

/-- Unified metriplectic Leibniz bracket. -/
def leibniz (x y : A) : A :=
  M.poisson x y + M.metric x y

/-- Hamiltonian is in the kernel of the metric bracket (left form). -/
theorem metric_H_zero (x : A) :
    M.metric x M.Hamiltonian = 0 :=
  M.hamiltonian_conserved x

/-- Hamiltonian is also in the kernel of the metric bracket (right form). -/
theorem metric_H_zero_right (x : A) :
    M.metric M.Hamiltonian x = 0 := by
  rw [M.metric_symm, M.hamiltonian_conserved]

/-- Entropy is a Casimir of the Poisson bracket (left form). -/
theorem poisson_entropy_zero (x : A) :
    M.poisson x M.Entropy = 0 :=
  M.entropy_casimir x

/-- Entropy is a Casimir of the Poisson bracket (right form). -/
theorem poisson_entropy_zero_right (x : A) :
    M.poisson M.Entropy x = 0 := by
  have h := M.poisson_skew x M.Entropy
  rw [M.entropy_casimir x] at h
  have : -M.poisson M.Entropy x = (0 : A) := h.symm
  exact neg_eq_zero.mp this

/-- First-law style readback: zero metric leakage of Hamiltonian. -/
theorem leibniz_H_H_eq_zero
    (h_poisson_diag : M.poisson M.Hamiltonian M.Hamiltonian = 0) :
    M.leibniz M.Hamiltonian M.Hamiltonian = 0 := by
  unfold leibniz
  rw [h_poisson_diag, M.metric_H_zero]
  simp

/--
Second-law style decomposition:
`[S,H]_L = {S,H} + ((S,H))`, where the Poisson part can be eliminated
when `S` is a right-Casimir witness.
-/
theorem leibniz_entropy_H_decompose :
    M.leibniz M.Entropy M.Hamiltonian
      = M.poisson M.Entropy M.Hamiltonian + M.metric M.Entropy M.Hamiltonian := by
  rfl

/-- Casimir specialization: if `poisson Entropy Hamiltonian = 0`, only metric remains. -/
theorem leibniz_entropy_H_eq_metric
    (h_casimir_right : M.poisson M.Entropy M.Hamiltonian = 0) :
    M.leibniz M.Entropy M.Hamiltonian = M.metric M.Entropy M.Hamiltonian := by
  unfold leibniz
  rw [h_casimir_right, zero_add]

/-- Right-Casimir specialization pointwise in the second argument. -/
theorem leibniz_entropy_eq_metric_right
    (h_casimir_right : ∀ x, M.poisson M.Entropy x = 0) :
    ∀ x, M.leibniz M.Entropy x = M.metric M.Entropy x := by
  intro x
  unfold leibniz
  rw [h_casimir_right x, zero_add]

/-- Energy conservation for the sum argument, assuming the two brackets are
additive in that argument. The Poisson diagonal and the metric Casimir
hypotheses are explicit because the owner structure does not postulate
additivity or alternation. -/
theorem leibniz_energy_conservation
    (h_poisson_add : ∀ x y z, M.poisson x (y + z) = M.poisson x y + M.poisson x z)
    (h_metric_add : ∀ x y z, M.metric x (y + z) = M.metric x y + M.metric x z)
    (h_poisson_diag : M.poisson M.Hamiltonian M.Hamiltonian = 0) :
    M.leibniz M.Hamiltonian (M.Hamiltonian + M.Entropy) = 0 := by
  unfold leibniz
  rw [h_poisson_add, h_metric_add, h_poisson_diag,
    M.entropy_casimir M.Hamiltonian]
  have hmetricHH : M.metric M.Hamiltonian M.Hamiltonian = 0 :=
    M.hamiltonian_conserved M.Hamiltonian
  have hmetricHS : M.metric M.Hamiltonian M.Entropy = 0 := by
    rw [M.metric_symm]
    exact M.hamiltonian_conserved M.Entropy
  simp [hmetricHH, hmetricHS]

/-- The Poisson contribution to the entropy direction vanishes exactly.
Thus any nonzero entropy production in a combined bracket must come from the
symmetric bracket term. -/
theorem poisson_entropy_H_zero :
    M.poisson M.Entropy M.Hamiltonian = 0 :=
  M.poisson_entropy_zero_right M.Hamiltonian

/-- Entropy production for an additive metriplectic bracket is precisely its
diagonal metric term. This is the algebraic identity behind monotonicity; the
nonnegativity premise is kept separate from the bracket axioms. -/
theorem leibniz_entropy_production
    (h_poisson_add : ∀ x y z, M.poisson x (y + z) = M.poisson x y + M.poisson x z)
    (h_metric_add : ∀ x y z, M.metric x (y + z) = M.metric x y + M.metric x z)
    (h_entropy_diag : M.poisson M.Entropy M.Entropy = 0) :
    M.leibniz M.Entropy (M.Hamiltonian + M.Entropy) =
      M.metric M.Entropy M.Entropy := by
  unfold leibniz
  rw [h_poisson_add, h_metric_add, M.poisson_entropy_zero_right,
    h_entropy_diag]
  have hmetricSH : M.metric M.Entropy M.Hamiltonian = 0 :=
    M.hamiltonian_conserved M.Entropy
  simp [hmetricSH]

/-- Monotonicity follows from the entropy-production identity and an explicit
positive-semidefinite diagonal hypothesis. -/
theorem leibniz_entropy_monotone [Preorder A]
    (h_poisson_add : ∀ x y z, M.poisson x (y + z) = M.poisson x y + M.poisson x z)
    (h_metric_add : ∀ x y z, M.metric x (y + z) = M.metric x y + M.metric x z)
    (h_entropy_diag : M.poisson M.Entropy M.Entropy = 0)
    (h_metric_psd : 0 ≤ M.metric M.Entropy M.Entropy) :
    0 ≤ M.leibniz M.Entropy (M.Hamiltonian + M.Entropy) := by
  rw [M.leibniz_entropy_production h_poisson_add h_metric_add h_entropy_diag]
  exact h_metric_psd

theorem entropy_eq_hamiltonian_collapses_channels
    (hSH : M.Entropy = M.Hamiltonian) :
    (∀ x, M.poisson x M.Hamiltonian = 0) ∧
    (∀ x, M.metric x M.Hamiltonian = 0) := by
  constructor
  · intro x
    rw [← hSH]
    exact M.poisson_entropy_zero x
  · intro x
    exact M.hamiltonian_conserved x

/-- A nonzero Poisson response excludes identifying entropy and Hamiltonian. -/
theorem entropy_ne_hamiltonian_of_poisson_response
    (x : A) (h_response : M.poisson x M.Hamiltonian ≠ 0) :
    M.Entropy ≠ M.Hamiltonian := by
  intro hSH
  exact h_response ((M.entropy_eq_hamiltonian_collapses_channels hSH).1 x)

/-- A nonzero metric response excludes identifying entropy and Hamiltonian. -/
theorem entropy_ne_hamiltonian_of_metric_response
    (x : A) (h_response : M.metric x M.Hamiltonian ≠ 0) :
    M.Entropy ≠ M.Hamiltonian := by
  intro hSH
  exact h_response ((M.entropy_eq_hamiltonian_collapses_channels hSH).2 x)

theorem metriplectic_summary
    (h_poisson_diag : M.poisson M.Hamiltonian M.Hamiltonian = 0) :
    (∀ x, M.metric x M.Hamiltonian = 0) ∧
    (∀ x, M.metric M.Hamiltonian x = 0) ∧
    (∀ x, M.poisson x M.Entropy = 0) ∧
    (∀ x, M.poisson M.Entropy x = 0) ∧
    M.leibniz M.Hamiltonian M.Hamiltonian = 0 ∧
    (∀ x, M.leibniz M.Entropy x = M.metric M.Entropy x) := by
  constructor
  · intro x
    exact M.metric_H_zero x
  · constructor
    · intro x
      exact M.metric_H_zero_right x
    · constructor
      · intro x
        exact M.poisson_entropy_zero x
      · constructor
        · intro x
          exact M.poisson_entropy_zero_right x
        · constructor
          · exact M.leibniz_H_H_eq_zero h_poisson_diag
          · intro x
            exact M.leibniz_entropy_eq_metric_right M.poisson_entropy_zero_right x

end MetriplecticSystem

/--
Canonical finite metriplectic package from commutator/anticommutator lanes,
parameterized by explicit Hamiltonian-kernel and entropy-Casimir witnesses.
-/
def commutatorAnticommutatorSystem
    {A : Type*} [Ring A]
    (H S : A)
    (hHmetric : ∀ x : A, anticommutator x H = 0)
    (hScasimir : ∀ x : A, commutator x S = 0) :
    MetriplecticSystem A where
  poisson := commutator
  poisson_skew := commutator_skew
  metric := anticommutator
  metric_symm := anticommutator_symm
  Hamiltonian := H
  Entropy := S
  hamiltonian_conserved := hHmetric
  entropy_casimir := hScasimir

end InfoGeometry.Canonical.MetriplecticCore
