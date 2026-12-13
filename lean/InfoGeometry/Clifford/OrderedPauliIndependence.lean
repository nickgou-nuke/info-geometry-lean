/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import InfoGeometry.Clifford.RealDiracMassExtensions
import InfoGeometry.Canonical.DrinfeldAssociatorShuffleBridge
import Mathlib.RingTheory.MvPolynomial.Basic
import Mathlib.RingTheory.AlgebraicIndependent.Basic

/-!
# A noncommuting lift of algebraically independent scalars

The input is the usual Mathlib predicate, with no external transcendence
library imported. The two real matrices anticommute. After moving all Z
factors to the left, all distinct ordered monomials are independent over ℚ.
-/

noncomputable section

namespace InfoGeometry.Clifford.OrderedPauliIndependence

open Matrix InfoGeometry.Clifford.RealDiracMassExtensions
open InfoGeometry.Canonical.DrinfeldAssociatorShuffleBridge

theorem scaled_product (u v : ℝ) :
    (u • sigmaZ) * (v • sigmaX) = (u*v) • massJ := by
  have h : sigmaZ * sigmaX = massJ := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      norm_num [sigmaZ, sigmaX, massJ, Matrix.mul_apply, Fin.sum_univ_two]
  rw [smul_mul_assoc, mul_smul_comm, h, smul_smul]

theorem scaled_anticommute (u v : ℝ) :
    (v • sigmaX) * (u • sigmaZ) = -((u • sigmaZ) * (v • sigmaX)) := by
  have h : sigmaZ * sigmaX + sigmaX * sigmaZ = 0 :=
    pauli_real_relations.2.2.2.2.2.2.1
  rw [smul_mul_assoc, mul_smul_comm, smul_smul, smul_mul_assoc,
    mul_smul_comm, smul_smul, mul_comm v u, eq_neg_of_add_eq_zero_right h, smul_neg]

/-- The antisymmetric two-letter component selects the real complex structure.
This computes the matrix factor for arbitrary opposite coefficients. -/
theorem degree_two_phase (u v c : ℝ) :
    degreeTwoTensor (u • sigmaZ) (v • sigmaX) c (-c) =
      (2*c*u*v) • massJ := by
  rw [degreeTwoTensor_eq_commutator _ _ _ _ (add_neg_cancel _)]
  unfold lieBracket InfoGeometry.Canonical.KZLogarithmicConnection.bracket
  rw [scaled_anticommute, scaled_product, sub_neg_eq_add, smul_add, smul_smul,
    ← add_smul]
  congr 1
  ring

/-- A rational linear functional. Its behaviour depends on the order of
the two generators and does not define an algebra homomorphism. -/
def firstRow : Mat2R →ₗ[ℚ] ℝ where
  toFun M := M 0 0 + M 0 1
  map_add' M N := by simp [add_add_add_comm]
  map_smul' q M := by simp [smul_add]

private theorem eval_ordered (u v : ℝ) (m n : ℕ) :
    firstRow ((u • sigmaZ) ^ m * (v • sigmaX) ^ n) = u^m * v^n := by
  have row (M : Mat2R) : firstRow M = M 0 0 + M 0 1 := rfl
  have left (M : Mat2R) : firstRow ((u • sigmaZ) * M) = u * firstRow M := by
    simp only [row, Matrix.mul_apply, Fin.sum_univ_two]
    simp [sigmaZ, mul_add]
  have right (M : Mat2R) : firstRow (M * (v • sigmaX)) = firstRow M * v := by
    simp [row, sigmaX, Matrix.mul_apply, Fin.sum_univ_two, add_mul, add_comm]
  induction m with
  | zero =>
    simp only [pow_zero, one_mul]
    induction n with
    | zero => simp [row]
    | succ n ih => rw [pow_succ, right, ih, pow_succ]
  | succ m ih => rw [pow_succ' _ m, mul_assoc, left, ih, ← mul_assoc, ← pow_succ']

/-- The anticommutation relation does not cause any rational linear
dependence between distinct normal forms. Both exponents range over ℕ. -/
theorem ordered_independent {u v : ℝ} (h : AlgebraicIndependent ℚ ![u,v]) :
    LinearIndependent ℚ (fun d : Fin 2 →₀ ℕ =>
      (u • sigmaZ) ^ d 0 * (v • sigmaX) ^ d 1) := by
  apply LinearIndependent.of_comp firstRow
  let ev : MvPolynomial (Fin 2) ℚ →ₐ[ℚ] ℝ := MvPolynomial.aeval ![u,v]
  have he : Function.Injective ev.toLinearMap := h
  have hi := (MvPolynomial.basisMonomials (Fin 2) ℚ).linearIndependent.map'
    ev.toLinearMap (LinearMap.ker_eq_bot_of_injective he)
  convert hi using 1
  funext d
  rw [Function.comp_apply, eval_ordered, Function.comp_apply, MvPolynomial.coe_basisMonomials]
  change _ = MvPolynomial.aeval ![u,v] (MvPolynomial.monomial d (1 : ℚ))
  rw [MvPolynomial.aeval_monomial, map_one (algebraMap ℚ ℝ), one_mul, Finsupp.prod_fintype _ _ (by simp),
    Fin.prod_univ_two]
  rfl

/-- The external scalar input is explicit, so the module is independent of
any particular construction of an arithmetic transcendence theorem. -/
theorem e_pi_ordered (h : AlgebraicIndependent ℚ ![Real.exp 1, Real.pi]) :
    LinearIndependent ℚ (fun d : Fin 2 →₀ ℕ =>
      (Real.exp 1 • sigmaZ) ^ d 0 * (Real.pi • sigmaX) ^ d 1) :=
  ordered_independent h

end InfoGeometry.Clifford.OrderedPauliIndependence
