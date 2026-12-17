/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import Mathlib.Tactic
import InfoGeometry.Clifford.RealDiracMassExtensions
import InfoGeometry.Canonical.DrinfeldAssociatorShuffleBridge
import Mathlib.RingTheory.AlgebraicIndependent.Basic
import Mathlib.Algebra.MvPolynomial.Basic

/-!
# Ordered Pauli Independence and Quantum-Plane Monomials

Establishes the noncommutative analogue of rational algebraic independence
for the scaled real Pauli generators `u • sigmaZ` and `v • sigmaX`:

1. `(v • sigmaX) * (u • sigmaZ) = -((u • sigmaZ) * (v • sigmaX))`
   and `(u • sigmaZ) * (v • sigmaX) = (u * v) • massJ`.
2. Rational linear functional `row0Sum M := M 0 0 + M 0 1` extracts the
   scalar monomial `row0Sum ((u • sigmaZ) ^ m * (v • sigmaX) ^ n) = u ^ m * v ^ n`.
3. `ordered_independent`: `AlgebraicIndependent ℚ ![u, v]` implies
   `LinearIndependent ℚ (fun d : Fin 2 →₀ ℕ => (u • sigmaZ) ^ d 0 * (v • sigmaX) ^ d 1)`.
4. `ordered_independent_exp_pi`: conditional specialization to `e, π`.
-/

noncomputable section

namespace InfoGeometry.Clifford.OrderedPauliIndependence

open InfoGeometry.Clifford.RealDiracMassExtensions
open InfoGeometry.Canonical.DrinfeldAssociatorShuffleBridge

/-- Scaled real Pauli matrices satisfy the `q = -1` quantum-plane relation `V U + U V = 0`. -/
theorem scaled_pauli_anticomm (u v : ℝ) :
    (v • sigmaX) * (u • sigmaZ) = -((u • sigmaZ) * (v • sigmaX)) := by
  have hXZ : sigmaX * sigmaZ = -(sigmaZ * sigmaX) :=
    eq_neg_of_add_eq_zero_left
      (by rw [add_comm]; exact pauli_real_relations.2.2.2.2.2.2.1)
  rw [smul_mul_smul_comm, smul_mul_smul_comm, mul_comm v u, hXZ, smul_neg]

/-- The ordered product `(u • sigmaZ) * (v • sigmaX)` recovers the scaled internal complex
structure `(u * v) • massJ`. -/
theorem scaled_pauli_mul_eq_massJ (u v : ℝ) :
    (u • sigmaZ) * (v • sigmaX) = (u * v) • massJ := by
  have hZX : sigmaZ * sigmaX = massJ := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      norm_num [sigmaZ, sigmaX, massJ, Matrix.mul_apply, Fin.sum_univ_two]
  rw [smul_mul_smul_comm, hZX]

/-- First-row coordinate sum `M ↦ M 0 0 + M 0 1`, linear over `ℚ` (and `ℝ`). -/
def row0Sum : Mat2R →ₗ[ℚ] ℝ where
  toFun M := M 0 0 + M 0 1
  map_add' A B := by simp only [Matrix.add_apply]; ring
  map_smul' q A := by simp only [Matrix.smul_apply, RingHom.id_apply, smul_add]

private theorem row0_sigmaZ_pow :
    ∀ m : ℕ, (sigmaZ ^ m) 0 0 = 1 ∧ (sigmaZ ^ m) 0 1 = 0
  | 0 => by simp
  | m + 1 => by
    obtain ⟨h0, h1⟩ := row0_sigmaZ_pow m
    rw [pow_succ', Matrix.mul_apply, Fin.sum_univ_two, Matrix.mul_apply, Fin.sum_univ_two]
    have hs00 : sigmaZ 0 0 = 1 := by norm_num [sigmaZ]
    have hs01 : sigmaZ 0 1 = 0 := by norm_num [sigmaZ]
    have hs10 : sigmaZ 1 0 = 0 := by norm_num [sigmaZ]
    have hs11 : sigmaZ 1 1 = -1 := by norm_num [sigmaZ]
    simp [hs00, hs01, hs10, hs11] at *
    exact ⟨h0, h1⟩

private theorem row0_sigmaX_pow :
    ∀ n : ℕ, (sigmaX ^ n) 0 0 + (sigmaX ^ n) 0 1 = 1 ∧
      (sigmaX ^ n) 1 0 + (sigmaX ^ n) 1 1 = 1
  | 0 => by simp
  | n + 1 => by
    obtain ⟨h0, h1⟩ := row0_sigmaX_pow n
    rw [pow_succ, Matrix.mul_apply, Fin.sum_univ_two, Matrix.mul_apply, Fin.sum_univ_two,
      Matrix.mul_apply, Fin.sum_univ_two, Matrix.mul_apply, Fin.sum_univ_two]
    have hx00 : sigmaX 0 0 = 0 := by norm_num [sigmaX]
    have hx01 : sigmaX 0 1 = 1 := by norm_num [sigmaX]
    have hx10 : sigmaX 1 0 = 1 := by norm_num [sigmaX]
    have hx11 : sigmaX 1 1 = 0 := by norm_num [sigmaX]
    simp [hx00, hx01, hx10, hx11]
    constructor <;> linarith

/-- Evaluating `row0Sum` on the ordered monomial `(u • sigmaZ)^m * (v • sigmaX)^n`
extracts `u^m * v^n` identically. -/
theorem row0Sum_ordered_monomial (u v : ℝ) (m n : ℕ) :
    row0Sum ((u • sigmaZ) ^ m * (v • sigmaX) ^ n) = u ^ m * v ^ n := by
  rw [smul_pow, smul_pow, smul_mul_smul_comm]
  have h1 : row0Sum (sigmaZ ^ m * sigmaX ^ n) = 1 := by
    dsimp [row0Sum]
    obtain ⟨hz0, hz1⟩ := row0_sigmaZ_pow m
    obtain ⟨hx0, _⟩ := row0_sigmaX_pow n
    rw [Matrix.mul_apply, Fin.sum_univ_two, Matrix.mul_apply, Fin.sum_univ_two, hz0, hz1]
    linarith
  simp only [row0Sum, LinearMap.coe_mk, AddHom.coe_mk, Matrix.smul_apply, smul_eq_mul] at h1 ⊢
  rw [← mul_add, h1, mul_one]

/-- Rational algebraic independence of `u, v : ℝ` lifts to `ℚ`-linear independence
of the ordered quantum-plane monomials `(u • sigmaZ)^m * (v • sigmaX)^n`. -/
theorem ordered_independent {u v : ℝ} (h : AlgebraicIndependent ℚ ![u, v]) :
    LinearIndependent ℚ
      (fun d : Fin 2 →₀ ℕ => (u • sigmaZ) ^ d 0 * (v • sigmaX) ^ d 1) := by
  rw [linearIndependent_iff']
  intro s c hc d hd
  have hsum : ∑ e ∈ s, (c e : ℝ) * (u ^ e 0 * v ^ e 1) = 0 := by
    have h0 := congrArg row0Sum hc
    rw [map_zero, map_sum] at h0
    refine Eq.trans ?_ h0
    refine Finset.sum_congr rfl fun e _ => ?_
    rw [map_smul, row0Sum_ordered_monomial, Algebra.smul_def, eq_ratCast]
  let p : MvPolynomial (Fin 2) ℚ := ∑ e ∈ s, MvPolynomial.monomial e (c e)
  have hp : MvPolynomial.aeval ![u, v] p = 0 := by
    rw [map_sum]
    refine (Finset.sum_congr rfl fun e _ => ?_).trans hsum
    rw [MvPolynomial.aeval_monomial, eq_ratCast, Finsupp.prod]
    have hsupp : e.support ⊆ ({0, 1} : Finset (Fin 2)) := fun i _ => by fin_cases i <;> simp
    rw [Finset.prod_subset hsupp (fun i _ hi => by simp [Finsupp.notMem_support_iff.mp hi])]
    simp [Matrix.cons_val_zero, Matrix.cons_val_one]
  have hp0 : p = 0 := (algebraicIndependent_iff_injective_aeval.mp h) (hp.trans (map_zero _).symm)
  have hcoeff := congrArg (MvPolynomial.coeffAddMonoidHom d) hp0
  rw [map_zero, map_sum] at hcoeff
  simpa [p, MvPolynomial.coeff_monomial, hd] using hcoeff

/-- Conditional noncommutative specialization to Euler's number `e` and `π`,
explicitly parametrized by the external Schanuel scalar independence hypothesis. -/
theorem ordered_independent_exp_pi
    (h : AlgebraicIndependent ℚ ![Real.exp 1, Real.pi]) :
    LinearIndependent ℚ
      (fun d : Fin 2 →₀ ℕ =>
        (Real.exp 1 • sigmaZ) ^ d 0 * (Real.pi • sigmaX) ^ d 1) :=
  ordered_independent h

/-- Compatibility name for the ordered Pauli product identity. -/
theorem scaled_product (u v : ℝ) :
    (u • sigmaZ) * (v • sigmaX) = (u * v) • massJ :=
  scaled_pauli_mul_eq_massJ u v

/-- Compatibility name for the scaled Pauli anticommutation identity. -/
theorem scaled_anticommute (u v : ℝ) :
    (v • sigmaX) * (u • sigmaZ) = -((u • sigmaZ) * (v • sigmaX)) :=
  scaled_pauli_anticomm u v

/-- The antisymmetric degree-two tensor coefficient is the real complex
structure, with its orientation and scale stated explicitly. -/
theorem degree_two_phase (u v c : ℝ) :
    degreeTwoTensor (u • sigmaZ) (v • sigmaX) c (-c) =
      (2 * c * u * v) • massJ := by
  rw [degreeTwoTensor_eq_commutator _ _ _ _ (add_neg_cancel _)]
  unfold lieBracket InfoGeometry.Canonical.KZLogarithmicConnection.bracket
  rw [scaled_pauli_anticomm, scaled_pauli_mul_eq_massJ, sub_neg_eq_add,
    smul_add, smul_smul, ← add_smul]
  congr 1
  ring

/-- Historical functional name for the current first-row coordinate sum. -/
abbrev firstRow : Mat2R →ₗ[ℚ] ℝ := row0Sum

/-- The first-row functional evaluates an ordered scaled Pauli monomial as a
scalar monomial. -/
theorem eval_ordered (u v : ℝ) (m n : ℕ) :
    firstRow ((u • sigmaZ) ^ m * (v • sigmaX) ^ n) = u ^ m * v ^ n :=
  row0Sum_ordered_monomial u v m n

/-- Conditional specialization of the independence result to `exp 1` and `π`.
The algebraic-independence premise remains explicit. -/
theorem e_pi_ordered (h : AlgebraicIndependent ℚ ![Real.exp 1, Real.pi]) :
    LinearIndependent ℚ (fun d : Fin 2 →₀ ℕ =>
      (Real.exp 1 • sigmaZ) ^ d 0 * (Real.pi • sigmaX) ^ d 1) :=
  ordered_independent_exp_pi h

end InfoGeometry.Clifford.OrderedPauliIndependence
