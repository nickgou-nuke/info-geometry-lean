/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import Mathlib.Tactic
import InfoGeometry.Dynamics.DynamicalZetaFunction
import InfoGeometry.OperatorAlgebra.FiniteMatrixNoncommutativeWitness
import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import Mathlib.LinearAlgebra.Matrix.Charpoly.Eigs

/-!
# Spectral-Disk Matrix Zeta Identity and Counterexample to Trace-Bound Premise

Audits and repairs `DynamicalZetaFunction.matrix_zeta_identity_prop`:

1. `trace_radius_counterexample`: exhibits `M = !![(2 : ℂ), 0; 0, -2]` and
   `z = 1 / 2` satisfying `‖z‖ < 1 / max 1 ‖M.trace‖` while `det (1 - z • M) = 0 ≠ exp _`.
2. `det_one_sub_smul_fin2`: `det (1 - z • M) = 1 - z * tr M + z^2 * det M`.
3. `trace_pow_eq_sum_roots`: `tr (M ^ k) = λ₁ ^ k + λ₂ ^ k` via 2×2 Cayley--Hamilton.
4. `det_one_sub_smul_eq_exp_neg_tsum_trace`: proved replacement under the genuine
   spectral-disk condition `‖z * λ₁‖ < 1` and `‖z * λ₂‖ < 1`.
-/

noncomputable section

namespace InfoGeometry.Dynamics.MatrixZetaSpectralDisk

open InfoGeometry.Dynamics.DynamicalZetaFunction

section Counterexample

private def counterM : Matrix (Fin 2) (Fin 2) ℂ :=
  !![(2 : ℂ), 0; 0, -2]

/-- The repository's original trace-only radius `‖z‖ < 1 / max 1 ‖tr L‖`
is insufficient for `det (I - z L) = exp (-∑ z^k / k * tr (L^k))`:
traceless `!![2, 0; 0, -2]` at `z = 1/2` satisfies the radius bound yet has `det = 0`. -/
theorem trace_radius_counterexample :
    ¬ matrix_zeta_identity_prop counterM := by
  intro hprop
  have htrace : counterM.trace = 0 := by
    simp [counterM, Matrix.trace, Fin.sum_univ_two]
  have hz_bound : ‖(1 / 2 : ℂ)‖ < 1 / max 1 ‖counterM.trace‖ := by
    rw [htrace, norm_zero, max_eq_left (by norm_num : (0 : ℝ) ≤ 1), div_one]
    norm_num
  have heq := hprop (1 / 2 : ℂ) hz_bound
  have hdet : ((1 : Matrix (Fin 2) (Fin 2) ℂ) - (1 / 2 : ℂ) • counterM).det = 0 := by
    rw [Matrix.det_fin_two]
    norm_num [counterM]
  rw [hdet] at heq
  exact Complex.exp_ne_zero _ heq.symm

end Counterexample

section SpectralDiskDetZeta

/-- General finite-dimensional reversed characteristic polynomial evaluation:
`M.charpoly.reverse.eval z = det (1 - z • M)` over any `CommRing`. -/
theorem eval_reverse_charpoly {n : Type*} [Fintype n] [DecidableEq n]
    {R : Type*} [CommRing R] (M : Matrix n n R) (z : R) :
    M.charpoly.reverse.eval z = (1 - z • M).det := by
  rw [M.reverse_charpoly, Matrix.charpolyRev, ← Polynomial.coe_evalRingHom, RingHom.map_det]
  congr 1
  ext i j
  simp only [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.sub_apply, Matrix.one_apply,
    Matrix.smul_apply, smul_eq_mul, Polynomial.coe_evalRingHom, map_sub]
  split_ifs <;> (simp; ring)

/-- Noncommuting products can have the same determinant denominator at every
parameter: the two opposite matrix units provide a uniform witness over every
nontrivial commutative coefficient ring. -/
theorem noncommuting_same_denominator {R : Type*} [CommRing R] [Nontrivial R] :
    ∃ A B : Matrix (Fin 2) (Fin 2) R, A * B ≠ B * A ∧
      ∀ z : R, (1 - z • (A * B)).det = (1 - z • (B * A)).det := by
  refine ⟨InfoGeometry.OperatorAlgebra.FiniteMatrixNoncommutativeWitness.matrixUnit01Over,
    InfoGeometry.OperatorAlgebra.FiniteMatrixNoncommutativeWitness.matrixUnit10Over,
    InfoGeometry.OperatorAlgebra.FiniteMatrixNoncommutativeWitness.matrix_units_noncommute_of_nontrivial,
    fun z => ?_⟩
  rw [← eval_reverse_charpoly, ← eval_reverse_charpoly, Matrix.charpoly_mul_comm]

/-- Exact reversed-characteristic-polynomial determinant for any 2×2 matrix over a `CommRing`. -/
theorem det_one_sub_smul_fin2 {R : Type*} [CommRing R]
    (M : Matrix (Fin 2) (Fin 2) R) (z : R) :
    (1 - z • M).det = 1 - z * M.trace + z ^ 2 * M.det := by
  rw [Matrix.det_fin_two, Matrix.det_fin_two]
  simp only [Matrix.sub_apply, Matrix.one_apply, Matrix.smul_apply, smul_eq_mul,
    Matrix.trace, Fin.sum_univ_two, Fin.isValue]
  norm_num
  ring

/-- Direct 2×2 Cayley--Hamilton identity `M^2 = tr(M) • M - det(M) • 1`. -/
theorem cayley_hamilton_fin2 {R : Type*} [CommRing R]
    (M : Matrix (Fin 2) (Fin 2) R) :
    M ^ 2 = M.trace • M - M.det • (1 : Matrix (Fin 2) (Fin 2) R) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [sq, Matrix.mul_apply, Fin.sum_univ_two, Matrix.trace, Matrix.det_fin_two] <;>
    ring

/-- For a two-by-two matrix over a commutative ring, Cayley--Hamilton gives a
second-order recurrence for the traces of its powers. -/
theorem trace_power_two_step {R : Type*} [CommRing R] (M : Matrix (Fin 2) (Fin 2) R)
    (k : ℕ) :
    (M ^ (k + 2)).trace =
      M.trace * (M ^ (k + 1)).trace - M.det * (M ^ k).trace := by
  calc
    (M ^ (k + 2)).trace = (M ^ 2 * M ^ k).trace := by
      rw [← pow_add, Nat.add_comm]
    _ = ((M.trace • M - M.det • (1 : Matrix (Fin 2) (Fin 2) R)) * M ^ k).trace := by
      rw [cayley_hamilton_fin2]
    _ = (M.trace • (M * M ^ k) - M.det • M ^ k).trace := by
      rw [sub_mul, smul_mul_assoc, smul_mul_assoc, one_mul]
    _ = M.trace * (M ^ (k + 1)).trace - M.det * (M ^ k).trace := by
      rw [Matrix.trace_sub, Matrix.trace_smul, Matrix.trace_smul, smul_eq_mul,
        smul_eq_mul, ← pow_succ']

/-- In any commutative coefficient ring, trace powers of a two-by-two matrix
are determined by its trace and determinant (the two-root Vieta recurrence). -/
theorem trace_pow_of_vieta {R : Type*} [CommRing R]
    (M : Matrix (Fin 2) (Fin 2) R) {a b : R}
    (ht : M.trace = a + b) (hd : M.det = a * b) (k : ℕ) :
    (M ^ k).trace = a ^ k + b ^ k := by
  induction k using Nat.twoStepInduction with
  | zero => simp [Matrix.trace]; ring
  | one => simpa using ht
  | more k ih ih' =>
      rw [trace_power_two_step, ht, hd, ih, ih']
      simp only [pow_add, pow_one]
      ring

/-- Power-trace identity `tr (M ^ k) = l₁ ^ k + l₂ ^ k` for characteristic roots `l₁, l₂`
(including repeated / defective Jordan cases). -/
theorem trace_pow_eq_sum_roots (M : Matrix (Fin 2) (Fin 2) ℂ)
    {l₁ l₂ : ℂ} (hsum : l₁ + l₂ = M.trace) (hprod : l₁ * l₂ = M.det) :
    ∀ k : ℕ, (M ^ k).trace = l₁ ^ k + l₂ ^ k := by
  intro k
  exact trace_pow_of_vieta M hsum.symm hprod.symm k

/-- Spectral-disk matrix zeta determinant identity for arbitrary complex 2×2 matrices:
whenever `‖z * l₁‖ < 1` and `‖z * l₂‖ < 1`,
`det (1 - z • M) = exp (- ∑' k, (z ^ (k + 1) / (k + 1)) * tr (M ^ (k + 1)))`. -/
theorem det_one_sub_smul_eq_exp_neg_tsum_trace (M : Matrix (Fin 2) (Fin 2) ℂ)
    {l₁ l₂ z : ℂ} (hsum : l₁ + l₂ = M.trace) (hprod : l₁ * l₂ = M.det)
    (h₁ : ‖z * l₁‖ < 1) (h₂ : ‖z * l₂‖ < 1) :
    (1 - z • M).det =
      Complex.exp
        (- ∑' k : ℕ, (z ^ (k + 1) / (k + 1 : ℂ)) * (M ^ (k + 1)).trace) := by
  have hs₁ := Complex.hasSum_taylorSeries_neg_log' h₁
  have hs₂ := Complex.hasSum_taylorSeries_neg_log' h₂
  have hadd : HasSum
      (fun k : ℕ =>
        (z ^ (k + 1) / (k + 1 : ℂ)) * (M ^ (k + 1)).trace)
      (-Complex.log (1 - z * l₁) + -Complex.log (1 - z * l₂)) := by
    refine (hs₁.add hs₂).congr_fun fun k => ?_
    rw [trace_pow_eq_sum_roots M hsum hprod (k + 1)]
    rw [mul_pow, mul_pow]
    ring
  rw [hadd.tsum_eq, neg_add, neg_neg, neg_neg, Complex.exp_add]
  have hne₁ : 1 - z * l₁ ≠ 0 := by
    intro h0
    have heq : z * l₁ = 1 := (sub_eq_zero.mp h0).symm
    rw [heq, norm_one] at h₁
    exact lt_irrefl _ h₁
  have hne₂ : 1 - z * l₂ ≠ 0 := by
    intro h0
    have heq : z * l₂ = 1 := (sub_eq_zero.mp h0).symm
    rw [heq, norm_one] at h₂
    exact lt_irrefl _ h₂
  rw [Complex.exp_log hne₁, Complex.exp_log hne₂, det_one_sub_smul_fin2, ← hsum, ← hprod]
  ring

/-- Spectral-disk matrix zeta identity stated directly using the characteristic
roots of `M`; roots are counted with multiplicity by Mathlib's multiset API. -/
theorem matrix_zeta_spectral_disk (M : Matrix (Fin 2) (Fin 2) ℂ) (z : ℂ)
    (hz : ∀ a ∈ M.charpoly.roots, ‖z * a‖ < 1) :
    Summable (fun k : ℕ =>
      (z ^ (k + 1) / (k + 1 : ℂ)) * (M ^ (k + 1)).trace) ∧
    (1 - z • M).det = Complex.exp
      (- ∑' k : ℕ, (z ^ (k + 1) / (k + 1 : ℂ)) * (M ^ (k + 1)).trace) := by
  have hc : M.charpoly.roots.card = 2 := by
    rw [(IsAlgClosed.splits M.charpoly).natDegree_eq_card_roots.symm,
      Matrix.charpoly_natDegree_eq_dim, Fintype.card_fin]
  obtain ⟨a, b, hab⟩ := Multiset.card_eq_two.mp hc
  have hsum : M.trace = a + b := by
    rw [M.trace_eq_sum_roots_charpoly, hab]
    simp
  have hprod : M.det = a * b := by
    rw [M.det_eq_prod_roots_charpoly, hab]
    simp
  have ha := hz a (by simp [hab])
  have hb := hz b (by simp [hab])
  have hseries : HasSum
      (fun k : ℕ => (z ^ (k + 1) / (k + 1 : ℂ)) * (M ^ (k + 1)).trace)
      (-Complex.log (1 - z * a) + -Complex.log (1 - z * b)) := by
    refine ((Complex.hasSum_taylorSeries_neg_log' ha).add
      (Complex.hasSum_taylorSeries_neg_log' hb)).congr_fun ?_
    intro k
    rw [trace_pow_eq_sum_roots M hsum.symm hprod.symm (k + 1)]
    simp only [mul_pow]
    ring
  have hne (x : ℂ) (hx : ‖x‖ < 1) : 1 - x ≠ 0 := by
    intro h
    rw [← sub_eq_zero.mp h, norm_one] at hx
    exact (lt_irrefl 1) hx
  refine ⟨hseries.summable, ?_⟩
  rw [hseries.tsum_eq, neg_add, neg_neg, neg_neg, Complex.exp_add,
    Complex.exp_log (hne _ ha), Complex.exp_log (hne _ hb),
    det_one_sub_smul_fin2, hsum, hprod]
  ring

end SpectralDiskDetZeta

end InfoGeometry.Dynamics.MatrixZetaSpectralDisk

/-! Compatibility names retained from the earlier `DynamicalZetaFunction` API.
The proofs live in `MatrixZetaSpectralDisk`; these declarations preserve the old
namespace while exposing the more general `CommRing` results above. -/

namespace InfoGeometry.Dynamics.DynamicalZetaFunction

open Matrix

theorem trace_radius_counterexample :
    ¬ matrix_zeta_identity_prop (!![(2 : ℂ), 0; 0, -2] : Matrix (Fin 2) (Fin 2) ℂ) :=
  InfoGeometry.Dynamics.MatrixZetaSpectralDisk.trace_radius_counterexample

theorem eval_reverse_charpoly {ι R : Type*} [Fintype ι] [DecidableEq ι]
    [CommRing R] (M : Matrix ι ι R) (z : R) :
    M.charpoly.reverse.eval z = (1 - z • M).det :=
  InfoGeometry.Dynamics.MatrixZetaSpectralDisk.eval_reverse_charpoly M z

theorem noncommuting_same_denominator {R : Type*} [CommRing R] [Nontrivial R] :
    ∃ A B : Matrix (Fin 2) (Fin 2) R, A * B ≠ B * A ∧
      ∀ z : R, (1 - z • (A * B)).det = (1 - z • (B * A)).det :=
  InfoGeometry.Dynamics.MatrixZetaSpectralDisk.noncommuting_same_denominator

section Algebra

variable {R : Type*} [CommRing R] (M : Matrix (Fin 2) (Fin 2) R)

theorem det_one_sub_smul_two (z : R) :
    (1 - z • M).det = 1 - M.trace * z + M.det * z ^ 2 := by
  rw [InfoGeometry.Dynamics.MatrixZetaSpectralDisk.det_one_sub_smul_fin2 M z]
  ring

theorem trace_power_two_step (k : ℕ) :
    (M ^ (k + 2)).trace =
      M.trace * (M ^ (k + 1)).trace - M.det * (M ^ k).trace :=
  InfoGeometry.Dynamics.MatrixZetaSpectralDisk.trace_power_two_step M k

theorem trace_pow_of_vieta {a b : R}
    (ht : M.trace = a + b) (hd : M.det = a * b) (k : ℕ) :
    (M ^ k).trace = a ^ k + b ^ k :=
  InfoGeometry.Dynamics.MatrixZetaSpectralDisk.trace_pow_of_vieta M ht hd k

end Algebra

theorem matrix_zeta_spectral_disk (M : Matrix (Fin 2) (Fin 2) ℂ) (z : ℂ)
    (hz : ∀ a ∈ M.charpoly.roots, ‖z * a‖ < 1) :
    Summable (fun k : ℕ =>
      (z ^ (k + 1) / (k + 1 : ℂ)) * (M ^ (k + 1)).trace) ∧
    (1 - z • M).det = Complex.exp
      (- ∑' k : ℕ, (z ^ (k + 1) / (k + 1 : ℂ)) * (M ^ (k + 1)).trace) :=
  InfoGeometry.Dynamics.MatrixZetaSpectralDisk.matrix_zeta_spectral_disk M z hz

end InfoGeometry.Dynamics.DynamicalZetaFunction
