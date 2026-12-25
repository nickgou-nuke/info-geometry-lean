/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
module

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Analysis.Convex.DoublyStochasticMatrix
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Basic.Complex.BigOperators
public import Mathlib.LinearAlgebra.Matrix.ConjTranspose
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Two distinct obstructions in dimension three

The Werner–Holevo map has three explicit normalized Kraus operators. The
sum in `channel_eq_kraus` is the action used by `Quantum.Choi.krausMap`.
The excluded sum uses `Quantum.Choi.unitaryMixtureChannel_real` conventions,
with nonnegative weights of total one. Only the right inverse law is needed.

The proof tests the symmetric coordinates of the Choi matrix on matrix
units. Nonnegativity forces every positive-weight operator to be skew
under *ordinary transpose*, which contradicts invertibility in odd dimension.
A separate one-coordinate row intersection obstructs a single unitary
realization of the classical transition matrix.
-/

noncomputable section

namespace InfoGeometry.Quantum.WernerHolevo

open Matrix

local notation "M₃" => Matrix (Fin 3) (Fin 3) ℂ

/-- The qutrit Werner–Holevo channel, extended to all complex matrices. -/
def channel (X : M₃) : M₃ :=
  (1 / 2 : ℂ) • (X.trace • (1 : M₃) - Xᵀ)

theorem channel_one : channel 1 = 1 := by
  apply Matrix.ext
  intro i j
  norm_num [channel, Matrix.one_apply]
  <;> split <;> norm_num

theorem trace_channel (X : M₃) : (channel X).trace = X.trace := by
  simp only [channel, Matrix.trace_smul, Matrix.trace_sub, Matrix.trace_one,
    Matrix.trace_transpose, Fintype.card_fin, smul_eq_mul]
  push_cast
  ring

/-- The three skew matrix units before normalization. -/
def skewBasis : Fin 3 → M₃ :=
  ![single 0 1 1 - single 1 0 1, single 0 2 1 - single 2 0 1,
    single 1 2 1 - single 2 1 1]

/-- The coefficient is the real square root of one half. -/
def kraus (k : Fin 3) : M₃ :=
  (Real.sqrt (1 / 2 : ℝ) : ℂ) • skewBasis k

/-- An explicit finite Kraus certificate on all inputs, including coherences. -/
theorem channel_eq_kraus (X : M₃) :
    channel X = ∑ k, kraus k * X * (kraus k)ᴴ := by
  have hs : star (Real.sqrt (1 / 2 : ℝ) : ℂ) = (Real.sqrt (1 / 2 : ℝ) : ℂ) := by
    rw [Complex.star_def, Complex.conj_ofReal]
  have hc : (Real.sqrt (1 / 2 : ℝ) : ℂ) * (Real.sqrt (1 / 2 : ℝ) : ℂ) = 1 / 2 := by
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num)]
    norm_num
  simp only [kraus, Matrix.conjTranspose_smul, hs, Matrix.smul_mul, Matrix.mul_smul,
    smul_smul, hc, Fin.sum_univ_three]
  apply Matrix.ext
  intro i j
  fin_cases i <;> fin_cases j <;>
    simp [channel, skewBasis, Matrix.trace_fin_three, Matrix.one_apply,
      Matrix.conjTranspose_sub, sub_mul, mul_sub, Matrix.single_apply] <;> ring

private theorem sandwich_unit (U : M₃) (i j r s : Fin 3) :
    (U * single j s (1 : ℂ) * Uᴴ) i r = U i j * star (U r s) := by
  rw [Matrix.mul_apply, Finset.sum_eq_single s]
  · simp
  · intro k _ hks
    rw [Matrix.mul_single_apply_of_ne _ j s i k hks, zero_mul]
  · simp

/-- The symmetric part of each coefficient has zero mean square.
The identity itself does not need positivity or unitarity. -/
theorem symmetric_energy_zero {ι : Type*} [Fintype ι] (p : ι → ℝ) (U : ι → M₃)
    (h : ∀ X, channel X = ∑ k, (p k : ℂ) • (U k * X * (U k)ᴴ))
    (i j : Fin 3) :
    ∑ k, p k * Complex.normSq (U k i j + U k j i) = 0 := by
  have hb (a b c d : Fin 3) :
      (∑ k, (p k : ℂ) * (U k a b * star (U k c d))) =
        channel (single b d 1) a c := by
    rw [h]
    simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, sandwich_unit]
  have hn (z : ℂ) : (Complex.normSq z : ℂ) = z * star z := by
    rw [Complex.star_def, Complex.mul_conj]
  apply Complex.ofReal_injective
  rw [Complex.ofReal_sum, Complex.ofReal_zero]
  simp only [Complex.ofReal_mul, hn, star_add, add_mul, mul_add, Finset.sum_add_distrib]
  simp only [hb]
  by_cases hij : i = j
  · subst j
    simp [channel]
  · simp [channel, Matrix.one_apply, Matrix.single_apply, hij, Ne.symm hij] <;> ring

/-- No finite probability distribution over unitary conjugations realizes
the channel. The quantifier over inputs is the full matrix algebra. -/
theorem not_mixed_unitary {ι : Type*} [Fintype ι] (p : ι → ℝ)
    (hp : ∀ k, 0 ≤ p k) (ht : ∑ k, p k = 1) (U : ι → M₃)
    (hU : ∀ k, U k * (U k)ᴴ = 1) :
    ¬ ∀ X, channel X = ∑ k, (p k : ℂ) • (U k * X * (U k)ᴴ) := by
  intro h
  have hne : (∑ k, p k) ≠ 0 := by rw [ht]; exact one_ne_zero
  obtain ⟨k, _, hk⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne
  have hskew : (U k)ᵀ = -U k := by
    apply Matrix.ext
    intro i j
    have hz := symmetric_energy_zero p U h j i
    have ht' := (Finset.sum_eq_zero_iff_of_nonneg
      (fun l _ => mul_nonneg (hp l) (Complex.normSq_nonneg (U l j i + U l i j)))).mp
        hz k (Finset.mem_univ k)
    exact eq_neg_of_add_eq_zero_left (Complex.normSq_eq_zero.mp
      ((mul_eq_zero.mp ht').resolve_left hk))
  have hu := congrArg Matrix.det (hU k)
  rw [Matrix.det_mul, Matrix.det_one] at hu
  have hd := congrArg Matrix.det hskew
  rw [Matrix.det_transpose, Matrix.det_neg, Fintype.card_fin] at hd
  have hmul := congrArg (fun z => z * ((U k)ᴴ).det) hd
  rw [mul_assoc, hu] at hmul
  norm_num at hmul

/-- Classical transition weights seen by reading only the diagonal outputs. -/
def shadow : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun i j => if i = j then 0 else 1 / 2

theorem channel_diagonal (i j : Fin 3) :
    channel (single j j 1) i i = (shadow i j : ℂ) := by
  by_cases h : i = j
  · subst j; simp [channel, shadow]
  · simp [channel, shadow, h, Ne.symm h, Matrix.single_apply]

theorem shadow_doubly_stochastic : shadow ∈ doublyStochastic ℝ (Fin 3) := by
  rw [mem_doublyStochastic_iff_sum]
  refine ⟨?_, ?_, ?_⟩
  · intro i j
    by_cases h : i = j <;> norm_num [shadow, h]
  · intro i
    fin_cases i <;> norm_num [shadow, Fin.sum_univ_three]
  · intro j
    fin_cases j <;> norm_num [shadow, Fin.sum_univ_three]

/-- Rows zero and one would overlap in exactly one nonzero coordinate. -/
theorem shadow_not_unistochastic (U : M₃) (hU : U * Uᴴ = 1) :
    ¬ ∀ i j, Complex.normSq (U i j) = shadow i j := by
  intro h
  have hz (i) : U i i = 0 := Complex.normSq_eq_zero.mp (by rw [h]; simp [shadow])
  have hn (i j) (hij : i ≠ j) : U i j ≠ 0 :=
    Complex.normSq_pos.mp (by rw [h]; norm_num [shadow, hij])
  have h01 : (U * Uᴴ) 0 1 = 0 := by rw [hU]; norm_num [Matrix.one_apply]
  rw [Matrix.mul_apply, Fin.sum_univ_three] at h01
  simp only [Matrix.conjTranspose_apply, hz, star_zero, zero_mul, mul_zero, zero_add] at h01
  exact mul_ne_zero (hn 0 2 (by decide)) (star_ne_zero.mpr (hn 1 2 (by decide))) h01

end InfoGeometry.Quantum.WernerHolevo

end
