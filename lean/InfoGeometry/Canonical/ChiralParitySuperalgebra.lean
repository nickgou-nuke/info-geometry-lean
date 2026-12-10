/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import Mathlib.Tactic
import InfoGeometry.Algebra.FiniteSpinAlgebra
import InfoGeometry.Canonical.OperatorGradedAdjointLift

/-!
# Odd--odd closure in a graded operator ring

This file records the associative-ring identity needed for the odd part of a
graded operator algebra.  It does not introduce a spacetime model or a
central extension.

1. **Odd operators**: `Q` and `Q'` anticommute with the chosen grading `Γ`.
2. **Odd--odd closure**: their anticommutator commutes with `Γ`.
   Centrality is not asserted; it requires additional hypotheses.
-/

variable {A : Type*} [Ring A]
variable (Γ : A)

namespace NoncommutativeGeometry

/-- A Chiral Parity Supercharge is mathematically an Odd operator. -/
class IsChiralSupercharge (Γ Q : A) : Prop where
  is_odd : isOdd Γ Q

def chiralMatΓ : Matrix (Fin 2) (Fin 2) ℤ := !![1, 0; 0, -1]
def chiralMatQ : Matrix (Fin 2) (Fin 2) ℤ := !![0, 1; 1, 0]

/-- Constructive witness showing `IsChiralSupercharge` is non-vacuously inhabited on `2 × 2` matrices. -/
def chiralSuperchargeWitness : IsChiralSupercharge chiralMatΓ chiralMatQ where
  is_odd := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [isOdd, chiralMatΓ, chiralMatQ, Matrix.mul_apply, Fin.sum_univ_two]

/-- Explicit non-commutativity witness for `Matrix (Fin 2) (Fin 2) ℤ` (T16). -/
theorem chiralSupercharge_matrix_noncomm :
    chiralMatΓ * chiralMatQ ≠ chiralMatQ * chiralMatΓ := by
  intro h
  have h01 := congr_fun (congr_fun h 0) 1
  simp [chiralMatΓ, chiralMatQ, Matrix.mul_apply, Fin.sum_univ_two] at h01

/-- The odd--odd anticommutator in the associative operator ring. -/
def anticomm (X Y : A) : A := X * Y + Y * X

/--
The Fundamental Theorem of the Lie Superalgebra:
The anticommutator of any two supercharges (Odd) is necessarily a bosonic (Even) operator.
-/
theorem superalgebra_closure (Q Q' : A)
    [hQ : IsChiralSupercharge Γ Q] [hQ' : IsChiralSupercharge Γ Q'] :
    isEven Γ (anticomm Q Q') := by
  unfold anticomm isEven
  -- `isOdd` gives Γ * Q = -(Q * Γ), and similarly for Q'.
  have h1 : Γ * Q = - (Q * Γ) := by
    calc
      Γ * Q = Γ * Q + Q * Γ - Q * Γ := by rw [add_sub_cancel_right]
      _ = 0 - Q * Γ := by rw [hQ.is_odd]
      _ = - (Q * Γ) := by rw [zero_sub]

  have h2 : Γ * Q' = - (Q' * Γ) := by
    calc
      Γ * Q' = Γ * Q' + Q' * Γ - Q' * Γ := by rw [add_sub_cancel_right]
      _ = 0 - Q' * Γ := by rw [hQ'.is_odd]
      _ = - (Q' * Γ) := by rw [zero_sub]

  calc
    Γ * (Q * Q' + Q' * Q)
      = Γ * (Q * Q') + Γ * (Q' * Q) := mul_add Γ (Q * Q') (Q' * Q)
    _ = (Γ * Q) * Q' + (Γ * Q') * Q := by simp only [mul_assoc]
    _ = (- (Q * Γ)) * Q' + (- (Q' * Γ)) * Q := by rw [h1, h2]
    _ = - ((Q * Γ) * Q') + - ((Q' * Γ) * Q) := by simp only [neg_mul]
    _ = - (Q * (Γ * Q')) - (Q' * (Γ * Q)) := by simp only [mul_assoc, sub_eq_add_neg]
    _ = - (Q * (- (Q' * Γ))) - (Q' * (- (Q * Γ))) := by rw [h1, h2]
    _ = - (- (Q * (Q' * Γ))) - (- (Q' * (Q * Γ))) := by simp only [mul_neg]
    _ = Q * (Q' * Γ) + Q' * (Q * Γ) := by simp only [neg_neg, sub_neg_eq_add]
    _ = (Q * Q') * Γ + (Q' * Q) * Γ := by simp only [mul_assoc]
    _ = (Q * Q' + Q' * Q) * Γ := (add_mul (Q * Q') (Q' * Q) Γ).symm

end NoncommutativeGeometry

/-! ## Directed adjoint supercharges in an orthogonal two-corner split

The results below are purely algebraic. They formalize the directed Peirce
corner identities and idempotence defects without claiming positivity,
functional calculus, a Fredholm index, or a Morse/instanton interpretation.
-/

namespace NoncommutativeGeometry

section DirectedSupercharge

variable {A : Type*} [Ring A] [StarRing A]

/-- The projectors are an orthogonal resolution of the identity. -/
def IsOrthogonalParitySplit (p₀ p₁ : A) : Prop :=
  p₀ * p₀ = p₀ ∧ p₁ * p₁ = p₁ ∧ p₀ * p₁ = 0 ∧ p₁ * p₀ = 0 ∧
    p₀ + p₁ = 1 ∧ star p₀ = p₀ ∧ star p₁ = p₁

/-- A directed odd charge has source corner `p₀` and target corner `p₁`. -/
def IsDirectedCharge (p₀ p₁ q : A) : Prop := q = p₁ * q * p₀

/-- The four Peirce corner annihilation/absorption identities for a directed odd charge. -/
theorem directed_charge_corner_laws (p₀ p₁ q : A)
    (hs : IsOrthogonalParitySplit p₀ p₁)
    (hq : IsDirectedCharge p₀ p₁ q) :
    p₀ * q = 0 ∧ q * p₁ = 0 ∧ p₁ * q = q ∧ q * p₀ = q := by
  rcases hs with ⟨hp₀₂, hp₁₂, hp₀₁, hp₁₀, _, _, _⟩
  refine ⟨?_, ?_, ?_, ?_⟩
  · calc
      p₀ * q = p₀ * (p₁ * q * p₀) := by conv_lhs => rhs; rw [hq]
      _ = (p₀ * p₁) * q * p₀ := by noncomm_ring
      _ = 0 := by rw [hp₀₁]; noncomm_ring
  · calc
      q * p₁ = (p₁ * q * p₀) * p₁ := by conv_lhs => lhs; rw [hq]
      _ = p₁ * q * (p₀ * p₁) := by noncomm_ring
      _ = 0 := by rw [hp₀₁]; noncomm_ring
  · calc
      p₁ * q = p₁ * (p₁ * q * p₀) := by conv_lhs => rhs; rw [hq]
      _ = (p₁ * p₁) * q * p₀ := by noncomm_ring
      _ = p₁ * q * p₀ := by rw [hp₁₂]
      _ = q := hq.symm
  · calc
      q * p₀ = (p₁ * q * p₀) * p₀ := by conv_lhs => lhs; rw [hq]
      _ = p₁ * q * (p₀ * p₀) := by noncomm_ring
      _ = p₁ * q * p₀ := by rw [hp₀₂]
      _ = q := hq.symm

/-- The adjoint of the directed charge lies in the reverse corner. -/
theorem adjoint_mem_reverse_corner (p₀ p₁ q : A)
    (hs : IsOrthogonalParitySplit p₀ p₁)
    (hq : IsDirectedCharge p₀ p₁ q) :
    star q = p₀ * star q * p₁ := by
  rcases hs with ⟨_, _, _, _, _, hp₀, hp₁⟩
  conv_lhs => rw [hq, star_mul, star_mul, hp₀, hp₁, ← mul_assoc]

/-- A directed charge and its adjoint are square-zero. -/
theorem directed_charge_squares_zero (p₀ p₁ q : A)
    (hs : IsOrthogonalParitySplit p₀ p₁)
    (hq : IsDirectedCharge p₀ p₁ q) :
    q * q = 0 ∧ star q * star q = 0 := by
  have hqdag : IsDirectedCharge p₁ p₀ (star q) :=
    adjoint_mem_reverse_corner p₀ p₁ q hs hq
  rcases directed_charge_corner_laws p₀ p₁ q hs hq with ⟨_, hqp₁, _, _⟩
  rcases hs with ⟨hp₀₂, hp₁₂, hp₀₁, hp₁₀, hsum, hp₀, hp₁⟩
  have hs' : IsOrthogonalParitySplit p₁ p₀ :=
    ⟨hp₁₂, hp₀₂, hp₁₀, hp₀₁, by rw [add_comm]; exact hsum, hp₁, hp₀⟩
  rcases directed_charge_corner_laws p₁ p₀ (star q) hs' hqdag with ⟨_, hqdp₀, _, _⟩
  constructor
  · calc
      q * q = q * (p₁ * q * p₀) := by conv_lhs => rhs; rw [hq]
      _ = (q * p₁) * q * p₀ := by noncomm_ring
      _ = 0 := by rw [hqp₁]; noncomm_ring
  · calc
      star q * star q = star q * (p₀ * star q * p₁) := by conv_lhs => rhs; rw [hqdag]
      _ = (star q * p₀) * star q * p₁ := by noncomm_ring
      _ = 0 := by rw [hqdp₀]; noncomm_ring

/-- The algebraic supersymmetric Hamiltonian `{q†, q}`. -/
def directedHamiltonian (q : A) : A := star q * q + q * star q

/-- The ordinary commutator of the directed adjoint pair is the Hamiltonian
weighted by the parity difference `p₀ - p₁`. -/
theorem directed_commutator_eq_hamiltonian_mul_parity (p₀ p₁ q : A)
    (hs : IsOrthogonalParitySplit p₀ p₁)
    (hq : IsDirectedCharge p₀ p₁ q) :
    star q * q - q * star q = directedHamiltonian q * (p₀ - p₁) := by
  have hqdag : IsDirectedCharge p₁ p₀ (star q) :=
    adjoint_mem_reverse_corner p₀ p₁ q hs hq
  rcases directed_charge_corner_laws p₀ p₁ q hs hq with ⟨_, hqp₁, _, hqp₀⟩
  rcases hs with ⟨hp₀₂, hp₁₂, hp₀₁, hp₁₀, hsum, hp₀, hp₁⟩
  have hs' : IsOrthogonalParitySplit p₁ p₀ :=
    ⟨hp₁₂, hp₀₂, hp₁₀, hp₀₁, by rw [add_comm]; exact hsum, hp₁, hp₀⟩
  rcases directed_charge_corner_laws p₁ p₀ (star q) hs' hqdag with ⟨_, hqdp₀, _, hqdp₁⟩
  unfold directedHamiltonian
  symm
  calc
    (star q * q + q * star q) * (p₀ - p₁) =
        star q * (q * p₀) - star q * (q * p₁) + q * (star q * p₀) - q * (star q * p₁) := by
      noncomm_ring
    _ = star q * q - star q * 0 + q * 0 - q * star q := by rw [hqp₀, hqp₁, hqdp₀, hqdp₁]
    _ = star q * q - q * star q := by noncomm_ring

/-- The superselection-even part of a directed odd charge vanishes. -/
theorem evenPart_directed_charge_eq_zero (p₀ p₁ q : A)
    (hs : IsOrthogonalParitySplit p₀ p₁)
    (hq : IsDirectedCharge p₀ p₁ q) :
    p₀ * q * p₀ + p₁ * q * p₁ = 0 := by
  rcases directed_charge_corner_laws p₀ p₁ q hs hq with ⟨hp₀q, hqp₁, _, _⟩
  rw [hp₀q, zero_mul, mul_assoc, hqp₁, mul_zero, add_zero]

/-- The adjoint charge has the same vanishing even projection. -/
theorem evenPart_adjoint_directed_charge_eq_zero (p₀ p₁ q : A)
    (hs : IsOrthogonalParitySplit p₀ p₁)
    (hq : IsDirectedCharge p₀ p₁ q) :
    p₀ * star q * p₀ + p₁ * star q * p₁ = 0 := by
  have hqdag : IsDirectedCharge p₁ p₀ (star q) :=
    adjoint_mem_reverse_corner p₀ p₁ q hs hq
  rcases hs with ⟨hp₀₂, hp₁₂, hp₀₁, hp₁₀, hsum, hp₀, hp₁⟩
  have hs' : IsOrthogonalParitySplit p₁ p₀ :=
    ⟨hp₁₂, hp₀₂, hp₁₀, hp₀₁, by rw [add_comm]; exact hsum, hp₁, hp₀⟩
  rcases directed_charge_corner_laws p₁ p₀ (star q) hs' hqdag with ⟨hp₁qd, hqdp₀, _, _⟩
  rw [mul_assoc, hqdp₀, mul_zero, hp₁qd, zero_mul, add_zero]

/-- Adding a directed nilpotent charge to its source projection gives an
idempotent (generally oblique) operator. -/
theorem source_tilt_idempotent (p₀ p₁ q : A)
    (hs : IsOrthogonalParitySplit p₀ p₁)
    (hq : IsDirectedCharge p₀ p₁ q) :
    (p₀ + q) * (p₀ + q) = p₀ + q := by
  rcases directed_charge_corner_laws p₀ p₁ q hs hq with ⟨hp₀q, _, _, hqp₀⟩
  have hqsq := (directed_charge_squares_zero p₀ p₁ q hs hq).1
  rcases hs with ⟨hp₀₂, _, _, _, _, _, _⟩
  calc
    (p₀ + q) * (p₀ + q) = p₀ * p₀ + p₀ * q + q * p₀ + q * q := by noncomm_ring
    _ = p₀ + 0 + q + 0 := by rw [hp₀₂, hp₀q, hqp₀, hqsq]
    _ = p₀ + q := by simp

/-- Hermitian completion of the oblique tilt has exact idempotence defect equal
to the anticommutator Hamiltonian. -/
theorem hermitian_tilt_defect (p₀ p₁ q : A)
    (hs : IsOrthogonalParitySplit p₀ p₁)
    (hq : IsDirectedCharge p₀ p₁ q) :
    (p₀ + q + star q) * (p₀ + q + star q) - (p₀ + q + star q) =
      directedHamiltonian q := by
  have hqdag : IsDirectedCharge p₁ p₀ (star q) :=
    adjoint_mem_reverse_corner p₀ p₁ q hs hq
  rcases directed_charge_corner_laws p₀ p₁ q hs hq with ⟨hp₀q, _, _, hqp₀⟩
  obtain ⟨hq2, hqd2⟩ := directed_charge_squares_zero p₀ p₁ q hs hq
  rcases hs with ⟨hp₀₂, hp₁₂, hp₀₁, hp₁₀, hsum, hp₀, hp₁⟩
  have hs' : IsOrthogonalParitySplit p₁ p₀ :=
    ⟨hp₁₂, hp₀₂, hp₁₀, hp₀₁, by rw [add_comm]; exact hsum, hp₁, hp₀⟩
  rcases directed_charge_corner_laws p₁ p₀ (star q) hs' hqdag with ⟨_, hqdp₀, hp₀qd, _⟩
  unfold directedHamiltonian
  calc
    (p₀ + q + star q) * (p₀ + q + star q) - (p₀ + q + star q) =
        p₀ * p₀ + p₀ * q + p₀ * star q + q * p₀ + q * q + q * star q +
          star q * p₀ + star q * q + star q * star q - (p₀ + q + star q) := by
      noncomm_ring
    _ = p₀ + 0 + star q + q + 0 + q * star q + 0 + star q * q + 0 - (p₀ + q + star q) := by
      rw [hp₀₂, hp₀q, hp₀qd, hqp₀, hq2, hqdp₀, hqd2]
    _ = star q * q + q * star q := by noncomm_ring

end DirectedSupercharge

end NoncommutativeGeometry
