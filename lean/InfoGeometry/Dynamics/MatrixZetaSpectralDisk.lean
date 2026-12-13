/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import InfoGeometry.Dynamics.DynamicalZetaFunction
import InfoGeometry.OperatorAlgebra.FiniteMatrixNoncommutativeWitness
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
import Mathlib.LinearAlgebra.Matrix.Charpoly.Eigs

/-!
# The spectral disk of the two-dimensional trace zeta

The trace radius in `matrix_zeta_identity_prop` can include a pole. The
replacement below uses both roots, counted with multiplicity. It applies to
non-normal matrices, including a single nontrivial Jordan block.
-/

namespace InfoGeometry.Dynamics.DynamicalZetaFunction

open Matrix Polynomial

/-- Opposite eigenvalues cancel in the first trace. At 1/2 the determinant
is zero and no complex exponential can equal it, even for a totalized sum. -/
theorem trace_radius_counterexample :
    ¬ matrix_zeta_identity_prop (!![2, 0; 0, -2] : Matrix (Fin 2) (Fin 2) ℂ) := by
  intro h
  have he := h (1 / 2) (by
    norm_num [Matrix.trace, Fin.sum_univ_two, norm_div])
  have hd : (1 - (1 / 2 : ℂ) • (!![2, 0; 0, -2] :
      Matrix (Fin 2) (Fin 2) ℂ)).det = 0 := by
    norm_num [Matrix.det_fin_two]
  rw [hd] at he
  exact Complex.exp_ne_zero _ he.symm

/-- The determinant denominator is the evaluation of Mathlib's reverse
characteristic polynomial in every finite dimension. -/
theorem eval_reverse_charpoly {ι R : Type*} [Fintype ι] [DecidableEq ι]
    [CommRing R] (M : Matrix ι ι R) (z : R) :
    M.charpoly.reverse.eval z = (1 - z • M).det := by
  rw [Matrix.reverse_charpoly, Matrix.charpolyRev, ← coe_evalRingHom, RingHom.map_det]
  congr 1
  ext i j
  by_cases h : i = j <;> simp [h] <;> exact mul_comm _ _

open InfoGeometry.OperatorAlgebra.FiniteMatrixNoncommutativeWitness

/-- Over any nontrivial commutative coefficient ring, two distinct products
of matrix units have identical determinant readouts at every scalar. -/
theorem noncommuting_same_denominator {R : Type*} [CommRing R] [Nontrivial R] :
    ∃ A B : Matrix (Fin 2) (Fin 2) R, A * B ≠ B * A ∧
      ∀ z : R, (1 - z • (A * B)).det = (1 - z • (B * A)).det := by
  refine ⟨matrixUnit01Over, matrixUnit10Over,
    matrix_units_noncommute_of_nontrivial, fun z => ?_⟩
  rw [← eval_reverse_charpoly, ← eval_reverse_charpoly, Matrix.charpoly_mul_comm]

section Algebra

variable {R : Type*} [CommRing R] (M : Matrix (Fin 2) (Fin 2) R)

/-- The same determinant defines the reversed characteristic polynomial
at every scalar, including zero. -/
theorem det_one_sub_smul_two (z : R) :
    (1 - z • M).det = 1 - M.trace * z + M.det * z ^ 2 := by
  simp [Matrix.det_fin_two, Matrix.trace, Fin.sum_univ_two]
  ring

theorem trace_power_two_step [Nontrivial R] (k : ℕ) :
    (M ^ (k + 2)).trace =
      M.trace * (M ^ (k + 1)).trace - M.det * (M ^ k).trace := by
  have h := M.aeval_self_charpoly
  rw [Matrix.charpoly_fin_two, map_add, map_sub, map_pow, aeval_X, map_mul, aeval_X,
      aeval_C, aeval_C, Algebra.algebraMap_eq_smul_one,
      Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul] at h
  have hc : M ^ 2 = M.trace • M - M.det • (1 : Matrix (Fin 2) (Fin 2) R) := by
    exact sub_eq_zero.mp (by rw [sub_sub_eq_add_sub, add_sub_right_comm]; exact h)
  rw [pow_add, hc, mul_sub, mul_smul_comm, mul_smul_comm, mul_one,
    Matrix.trace_sub, Matrix.trace_smul, Matrix.trace_smul, pow_succ]
  rfl

/-- Vieta data suffice. No choice of eigenbasis is needed. -/
theorem trace_pow_of_vieta [Nontrivial R] {a b : R}
    (ht : M.trace = a + b) (hd : M.det = a * b) (k : ℕ) :
    (M ^ k).trace = a ^ k + b ^ k := by
  induction k using Nat.twoStepInduction with
  | zero => simp [Matrix.trace, one_add_one_eq_two]
  | one => simpa using ht
  | more k ih ih' =>
    rw [trace_power_two_step, ht, hd, ih, ih']
    simp only [pow_add, pow_one]
    ring

end Algebra

/-- Convergence and the determinant formula on the open spectral disk. -/
theorem matrix_zeta_spectral_disk (M : Matrix (Fin 2) (Fin 2) ℂ) (z : ℂ)
    (hz : ∀ a ∈ M.charpoly.roots, ‖z * a‖ < 1) :
    Summable (fun k : ℕ => (z ^ (k + 1) / (k + 1 : ℂ)) * (M ^ (k + 1)).trace) ∧
    (1 - z • M).det =
      Complex.exp (- ∑' k : ℕ, (z ^ (k + 1) / (k + 1 : ℂ)) * (M ^ (k + 1)).trace) := by
  have hc : M.charpoly.roots.card = 2 := by
    rw [(IsAlgClosed.splits M.charpoly).natDegree_eq_card_roots.symm,
      Matrix.charpoly_natDegree_eq_dim, Fintype.card_fin]
  obtain ⟨a, b, hab⟩ := Multiset.card_eq_two.mp hc
  have ht : M.trace = a + b := by rw [M.trace_eq_sum_roots_charpoly, hab]; simp
  have hd : M.det = a * b := by rw [M.det_eq_prod_roots_charpoly, hab]; simp
  have ha := hz a (by simp [hab])
  have hb := hz b (by simp [hab])
  have hs : HasSum (fun k : ℕ => (z ^ (k + 1) / (k + 1 : ℂ)) * (M ^ (k + 1)).trace)
      (-Complex.log (1 - z*a) + -Complex.log (1 - z*b)) := by
    refine ((Complex.hasSum_taylorSeries_neg_log' ha).add
      (Complex.hasSum_taylorSeries_neg_log' hb)).congr_fun ?_
    intro k
    simp only [trace_pow_of_vieta M ht hd, mul_pow]
    ring
  have hne (x : ℂ) (hx : ‖x‖ < 1) : 1 - x ≠ 0 := by
    intro h
    rw [← sub_eq_zero.mp h, norm_one] at hx
    exact lt_irrefl _ hx
  refine ⟨hs.summable, ?_⟩
  rw [hs.tsum_eq, neg_add, neg_neg, neg_neg, Complex.exp_add,
    Complex.exp_log (hne _ ha), Complex.exp_log (hne _ hb), det_one_sub_smul_two, ht, hd]
  ring

end InfoGeometry.Dynamics.DynamicalZetaFunction
