/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/

import InfoGeometry.Orthogonal.O55WittLeviAndCompactSubalgebras
import InfoGeometry.Orthogonal.O55SubgroupsAndComplexObstruction
import Mathlib.Algebra.Lie.Basic
import Mathlib.Algebra.Lie.Subalgebra
import Mathlib.Algebra.Lie.SkewAdjoint
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.Tactic.FinCases

/-!
# Real-Form Signature Obstruction: `so(5) ⊕ so(5)` vs. Compact `su(3)`

This module formalizes Boundary Invariant 1 (the real-form signature obstruction) on top of
`InfoGeometry.Orthogonal.O55WittLeviAndCompactSubalgebras` and
`InfoGeometry.Orthogonal.O55SubgroupsAndComplexObstruction`:

1. **Structure of `su(3)` (`suLieSubalgebra 3`):**
   Explicit 8-generator Cartan–Weyl / Gell-Mann decomposition over `ℝ`, proof of perfectness
   (`su3_perfect`: `[su(3), su(3)] = su(3)`) and simplicity (`su3_simple_ideal_dichotomy`).
2. **Centralizer Upper Bound in `so(5)` (`so5Lie`):**
   Every nonzero `J ∈ so5Lie` has `3 ≤ finrank (range (ad J))` (`so5_ad_range_finrank_ge_three`),
   so by rank-nullity (`finrank so5Lie = 10`) its centralizer satisfies
   `finrank (ker (ad J)) ≤ 7` (`so5_centralizer_finrank_le_seven`).
3. **Non-Embedding Obstructions (`su(3) ⊬ so(5)` and `su(3) ⊬ so(5) ⊕ so(5)`):**
   Using the `ad`-invariant positive-definite Frobenius inner product `so5_traceInner`, any
   injective Lie homomorphism `su(3) →ₗ⁅ℝ⁆ so(5)` would leave a 2D orthogonal complement `W`
   on which `su(3)` acts by `so5_traceInner`-skew endomorphisms. Orthonormalizing `W` directly on
   `W →ₗ[ℝ] W` shows those skew endomorphisms are abelian, forcing `[f(su(3)), J] = 0` for
   `0 ≠ J ∈ W` and contradicting `8 ≤ 7` (`no_injective_su3_in_so5`). Simplicity then yields
   `no_injective_su3_in_so5_prod_so5` and `no_injective_su3_in_compactKSubalgebra`.
4. **Sharp 6D Real Representation, Weyl Obstruction, and Carrier Dimensions:**
   Constructs the faithful 6D real representation `su3_to_so6 : su(3) →ₗ⁅ℝ⁆ so(6)` (`6 > 5`),
   proves `|W(A₂)| = 6 ∤ 8 = |W(B₂)|` (`weyl_A2_not_dvd_weyl_B2`), and packages the exact
   real-dimension separation among split `so(5,5)` (`45`), compact `k` (`20`), noncompact `p`
   (`25`), complexified `sl(5,ℂ)` (`48` over `ℝ`, containing `su(3) × su(2) × u(1)` of dim `12`),
   and Clifford spinor algebra `Cl(5,5) ≃ M₃₂(ℝ)` (`1024`).
-/

set_option autoImplicit false

noncomputable section

namespace InfoGeometry.Synthesis.SO55RealFormSU3Obstruction

open Matrix
open InfoGeometry.Orthogonal.O55WittLeviAndCompactSubalgebras
open InfoGeometry.Orthogonal.O55SubgroupsAndComplexObstruction
open InfoGeometry.Orthogonal.O55RelativisticSubalgebras

attribute [local instance 100] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

section NoncommutativityWitnesses

private theorem matrix_single01_mul_ne {n : ℕ} {K : Type*} [Semiring K] [Nontrivial K]
    (h0 : 0 < n) (h1 : 1 < n) :
    Matrix.single (⟨0, h0⟩ : Fin n) (⟨1, h1⟩ : Fin n) (1 : K) *
      Matrix.single (⟨1, h1⟩ : Fin n) (⟨0, h0⟩ : Fin n) (1 : K) ≠
    Matrix.single (⟨1, h1⟩ : Fin n) (⟨0, h0⟩ : Fin n) (1 : K) *
      Matrix.single (⟨0, h0⟩ : Fin n) (⟨1, h1⟩ : Fin n) (1 : K) := by
  intro h
  have h00 := congrFun (congrFun h (⟨0, h0⟩ : Fin n)) (⟨0, h0⟩ : Fin n)
  have hne : (⟨1, h1⟩ : Fin n) ≠ ⟨0, h0⟩ := by simp [Fin.ext_iff]
  simp only [Matrix.mul_apply, Matrix.single_apply, hne, false_and, and_false, ite_false,
    mul_zero, Finset.sum_const_zero, true_and, and_true] at h00
  rw [Finset.sum_eq_single (⟨1, h1⟩ : Fin n)] at h00
  · simp only [ite_true, mul_one] at h00
    exact one_ne_zero h00
  · intro x _ hx
    simp [hx.symm]
  · intro hm
    exact absurd (Finset.mem_univ (⟨1, h1⟩ : Fin n)) hm

theorem mat3C_noncomm_witness : ∃ A B : Matrix (Fin 3) (Fin 3) ℂ, A * B ≠ B * A :=
  ⟨Matrix.single 0 1 1, Matrix.single 1 0 1, matrix_single01_mul_ne (by decide) (by decide)⟩

theorem mat5R_noncomm_witness : ∃ A B : Matrix (Fin 5) (Fin 5) ℝ, A * B ≠ B * A :=
  ⟨Matrix.single 0 1 1, Matrix.single 1 0 1, matrix_single01_mul_ne (by decide) (by decide)⟩

theorem mat5C_noncomm_witness : ∃ A B : Matrix (Fin 5) (Fin 5) ℂ, A * B ≠ B * A :=
  ⟨Matrix.single 0 1 1, Matrix.single 1 0 1, matrix_single01_mul_ne (by decide) (by decide)⟩

theorem mat6R_noncomm_witness : ∃ A B : Matrix (Fin 6) (Fin 6) ℝ, A * B ≠ B * A :=
  ⟨Matrix.single 0 1 1, Matrix.single 1 0 1, matrix_single01_mul_ne (by decide) (by decide)⟩

theorem mat32R_noncomm_witness : ∃ A B : Matrix (Fin 32) (Fin 32) ℝ, A * B ≠ B * A :=
  ⟨Matrix.single 0 1 1, Matrix.single 1 0 1, matrix_single01_mul_ne (by decide) (by decide)⟩

end NoncommutativityWitnesses

section SU3Structure

/-- Real skew-symmetric generator `E_{ab} - E_{ba}` in `su(3)` for `a ≠ b`. -/
def suR (a b : Fin 3) (hab : a ≠ b) : suLieSubalgebra 3 :=
  ⟨Matrix.single a b (1 : ℂ) - Matrix.single b a (1 : ℂ), by
    refine ⟨?_, ?_⟩
    · ext i j
      fin_cases a <;> fin_cases b <;> first | exact absurd rfl hab |
        (fin_cases i <;> fin_cases j <;> simp)
    · change ∑ i : Fin 3, (Matrix.single a b (1 : ℂ) - Matrix.single b a (1 : ℂ)) i i = 0
      fin_cases a <;> fin_cases b <;> first | exact absurd rfl hab |
        (rw [Fin.sum_univ_three]; simp)⟩

/-- Imaginary symmetric off-diagonal generator `i (E_{ab} + E_{ba})` in `su(3)` for `a ≠ b`. -/
def suS (a b : Fin 3) (hab : a ≠ b) : suLieSubalgebra 3 :=
  ⟨Matrix.single a b Complex.I + Matrix.single b a Complex.I, by
    refine ⟨?_, ?_⟩
    · ext i j
      fin_cases a <;> fin_cases b <;> first | exact absurd rfl hab |
        (fin_cases i <;> fin_cases j <;> simp [Complex.conj_I])
    · change ∑ i : Fin 3, (Matrix.single a b Complex.I + Matrix.single b a Complex.I) i i = 0
      fin_cases a <;> fin_cases b <;> first | exact absurd rfl hab |
        (rw [Fin.sum_univ_three]; simp)⟩

/-- Diagonal Cartan generator `i (E_{aa} - E_{bb})` in `su(3)` for `a ≠ b`. -/
def suH (a b : Fin 3) (hab : a ≠ b) : suLieSubalgebra 3 :=
  ⟨Matrix.single a a Complex.I - Matrix.single b b Complex.I, by
    refine ⟨?_, ?_⟩
    · ext i j
      fin_cases a <;> fin_cases b <;> first | exact absurd rfl hab |
        (fin_cases i <;> fin_cases j <;> simp [Complex.conj_I])
    · change ∑ i : Fin 3, (Matrix.single a a Complex.I - Matrix.single b b Complex.I) i i = 0
      fin_cases a <;> fin_cases b <;> first | exact absurd rfl hab |
        (rw [Fin.sum_univ_three]; simp)⟩

private theorem suR_swap {a b : Fin 3} (hab : a ≠ b) :
    suR b a hab.symm = -suR a b hab := by
  apply Subtype.ext; ext i j
  simp [suR, Matrix.sub_apply]

private theorem lie_suH_suR {a b : Fin 3} (hab : a ≠ b) :
    ⁅suH a b hab, suR a b hab⁆ = (2 : ℝ) • suS a b hab := by
  apply Subtype.ext; ext i j
  change ((suH a b hab).1 * (suR a b hab).1 - (suR a b hab).1 * (suH a b hab).1) i j = _
  fin_cases a <;> fin_cases b <;> first | exact absurd rfl hab |
    (fin_cases i <;> fin_cases j <;>
      simp [suH, suR, suS, Matrix.sub_apply, Matrix.mul_apply, Matrix.single_apply,
        Complex.real_smul, Complex.ext_iff] <;> norm_num)

private theorem lie_suH_suS {a b : Fin 3} (hab : a ≠ b) :
    ⁅suH a b hab, suS a b hab⁆ = (-2 : ℝ) • suR a b hab := by
  apply Subtype.ext; ext i j
  change ((suH a b hab).1 * (suS a b hab).1 - (suS a b hab).1 * (suH a b hab).1) i j = _
  fin_cases a <;> fin_cases b <;> first | exact absurd rfl hab |
    (fin_cases i <;> fin_cases j <;>
      simp [suH, suR, suS, Matrix.sub_apply, Matrix.mul_apply, Matrix.single_apply,
        Complex.real_smul, Complex.ext_iff] <;> norm_num)

private theorem lie_suR_suS {a b : Fin 3} (hab : a ≠ b) :
    ⁅suR a b hab, suS a b hab⁆ = (2 : ℝ) • suH a b hab := by
  apply Subtype.ext; ext i j
  change ((suR a b hab).1 * (suS a b hab).1 - (suS a b hab).1 * (suR a b hab).1) i j = _
  fin_cases a <;> fin_cases b <;> first | exact absurd rfl hab |
    (fin_cases i <;> fin_cases j <;>
      simp [suH, suR, suS, Matrix.sub_apply, Matrix.mul_apply, Matrix.single_apply,
        Complex.real_smul, Complex.ext_iff] <;> norm_num)

private theorem lie_suR_suR {a b c : Fin 3} (hab : a ≠ b) (hbc : b ≠ c) (hac : a ≠ c) :
    ⁅suR a b hab, suR b c hbc⁆ = suR a c hac := by
  apply Subtype.ext; ext i j
  change ((suR a b hab).1 * (suR b c hbc).1 - (suR b c hbc).1 * (suR a b hab).1) i j = _
  fin_cases a <;> fin_cases b <;> fin_cases c <;>
    first | exact absurd rfl hab | exact absurd rfl hbc | exact absurd rfl hac |
      (fin_cases i <;> fin_cases j <;>
        simp [suR, Matrix.sub_apply, Matrix.mul_apply, Matrix.single_apply])

private theorem su3_eq_sum_generators (X : suLieSubalgebra 3) :
    X =
      (X.1 0 1).re • suR 0 1 (by decide) +
      (X.1 0 2).re • suR 0 2 (by decide) +
      (X.1 1 2).re • suR 1 2 (by decide) +
      (X.1 0 1).im • suS 0 1 (by decide) +
      (X.1 0 2).im • suS 0 2 (by decide) +
      (X.1 1 2).im • suS 1 2 (by decide) +
      (X.1 0 0).im • suH 0 1 (by decide) -
      (X.1 2 2).im • suH 1 2 (by decide) := by
  have hH : ∀ i j : Fin 3, star (X.1 j i) = -X.1 i j := fun i j =>
    congrFun (congrFun X.2.1 i) j
  have h00_re : (X.1 0 0).re = 0 := by
    have := congrArg Complex.re (hH 0 0)
    simp only [Complex.star_def, Complex.conj_re, Complex.neg_re] at this
    linarith
  have h11_re : (X.1 1 1).re = 0 := by
    have := congrArg Complex.re (hH 1 1)
    simp only [Complex.star_def, Complex.conj_re, Complex.neg_re] at this
    linarith
  have h22_re : (X.1 2 2).re = 0 := by
    have := congrArg Complex.re (hH 2 2)
    simp only [Complex.star_def, Complex.conj_re, Complex.neg_re] at this
    linarith
  have htr_im : (X.1 0 0).im + (X.1 1 1).im + (X.1 2 2).im = 0 := by
    have htr := congrArg Complex.im X.2.2
    simpa [Matrix.trace, Matrix.diag, Fin.sum_univ_three, add_assoc] using htr
  have h10 : X.1 1 0 = -star (X.1 0 1) := by
    calc X.1 1 0 = -(-X.1 1 0) := (neg_neg _).symm
      _ = -star (X.1 0 1) := congrArg Neg.neg (hH 1 0).symm
  have h20 : X.1 2 0 = -star (X.1 0 2) := by
    calc X.1 2 0 = -(-X.1 2 0) := (neg_neg _).symm
      _ = -star (X.1 0 2) := congrArg Neg.neg (hH 2 0).symm
  have h21 : X.1 2 1 = -star (X.1 1 2) := by
    calc X.1 2 1 = -(-X.1 2 1) := (neg_neg _).symm
      _ = -star (X.1 1 2) := congrArg Neg.neg (hH 2 1).symm
  apply Subtype.ext; ext i j
  fin_cases i <;> fin_cases j <;>
    simp [suR, suS, suH, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply,
      Complex.real_smul, Complex.ext_iff,
      h00_re, h11_re, h22_re, h10, h20, h21]; linarith

/-- `su(3)` is perfect: `[su(3), su(3)] = su(3)`. -/
theorem su3_perfect :
    (⁅(⊤ : LieIdeal ℝ (suLieSubalgebra 3)), (⊤ : LieIdeal ℝ (suLieSubalgebra 3))⁆ :
      LieIdeal ℝ (suLieSubalgebra 3)) = ⊤ := by
  rw [eq_top_iff]
  intro X _
  let D : LieIdeal ℝ (suLieSubalgebra 3) :=
    ⁅(⊤ : LieIdeal ℝ (suLieSubalgebra 3)), (⊤ : LieIdeal ℝ (suLieSubalgebra 3))⁆
  have hR : ∀ {a b : Fin 3} (hab : a ≠ b), suR a b hab ∈ D := fun {a b} hab => by
    have h := lie_suH_suS hab
    have hm : (-2 : ℝ) • suR a b hab ∈ D := by
      rw [← h]
      exact LieSubmodule.lie_mem_lie Submodule.mem_top Submodule.mem_top
    have hs : suR a b hab = (-(1 / 2 : ℝ)) • ((-2 : ℝ) • suR a b hab) := by
      rw [smul_smul]; norm_num
    rw [hs]
    exact D.smul_mem _ hm
  have hS : ∀ {a b : Fin 3} (hab : a ≠ b), suS a b hab ∈ D := fun {a b} hab => by
    have h := lie_suH_suR hab
    have hm : (2 : ℝ) • suS a b hab ∈ D := by
      rw [← h]
      exact LieSubmodule.lie_mem_lie Submodule.mem_top Submodule.mem_top
    have hs : suS a b hab = (1 / 2 : ℝ) • ((2 : ℝ) • suS a b hab) := by
      rw [smul_smul]; norm_num
    rw [hs]
    exact D.smul_mem _ hm
  have hH : ∀ {a b : Fin 3} (hab : a ≠ b), suH a b hab ∈ D := fun {a b} hab => by
    have h := lie_suR_suS hab
    have hm : (2 : ℝ) • suH a b hab ∈ D := by
      rw [← h]
      exact LieSubmodule.lie_mem_lie Submodule.mem_top Submodule.mem_top
    have hs : suH a b hab = (1 / 2 : ℝ) • ((2 : ℝ) • suH a b hab) := by
      rw [smul_smul]; norm_num
    rw [hs]
    exact D.smul_mem _ hm
  rw [su3_eq_sum_generators X]
  refine D.sub_mem (D.add_mem (D.add_mem (D.add_mem (D.add_mem (D.add_mem (D.add_mem
    (D.smul_mem _ (hR (by decide))) (D.smul_mem _ (hR (by decide))))
    (D.smul_mem _ (hR (by decide)))) (D.smul_mem _ (hS (by decide))))
    (D.smul_mem _ (hS (by decide)))) (D.smul_mem _ (hS (by decide))))
    (D.smul_mem _ (hH (by decide)))) (D.smul_mem _ (hH (by decide)))

/-- Every Lie algebra homomorphism from `su(3)` into an abelian Lie algebra is zero. -/
theorem su3_hom_abelian_eq_zero {L : Type*} [LieRing L] [LieAlgebra ℝ L] [IsLieAbelian L]
    (φ : suLieSubalgebra 3 →ₗ⁅ℝ⁆ L) : φ = 0 := by
  have hR : ∀ {a b : Fin 3} (hab : a ≠ b), φ (suR a b hab) = 0 := fun hab => by
    have h := congrArg φ (lie_suH_suS hab)
    rw [LieHom.map_lie, trivial_lie_zero, map_smul] at h
    exact (smul_eq_zero.mp h.symm).resolve_left (by norm_num)
  have hS : ∀ {a b : Fin 3} (hab : a ≠ b), φ (suS a b hab) = 0 := fun hab => by
    have h := congrArg φ (lie_suH_suR hab)
    rw [LieHom.map_lie, trivial_lie_zero, map_smul] at h
    exact (smul_eq_zero.mp h.symm).resolve_left (by norm_num)
  have hH : ∀ {a b : Fin 3} (hab : a ≠ b), φ (suH a b hab) = 0 := fun hab => by
    have h := congrArg φ (lie_suR_suS hab)
    rw [LieHom.map_lie, trivial_lie_zero, map_smul] at h
    exact (smul_eq_zero.mp h.symm).resolve_left (by norm_num)
  ext X
  change φ X = 0
  rw [su3_eq_sum_generators X, map_sub, map_add, map_add, map_add, map_add,
    map_add, map_add, map_smul, map_smul, map_smul, map_smul, map_smul,
    map_smul, map_smul, map_smul, hR, hR, hR, hS, hS, hS, hH, hH]
  simp

private theorem lie_suH_entry {a b : Fin 3} (hab : a ≠ b) (Y : suLieSubalgebra 3) (i j : Fin 3) :
    ⁅suH a b hab, Y⁆.1 i j =
      (((if i = a then (1 : ℝ) else if i = b then -1 else 0) -
        (if j = a then (1 : ℝ) else if j = b then -1 else 0) : ℝ) : ℂ) *
        Complex.I * Y.1 i j := by
  change ((suH a b hab).1 * Y.1 - Y.1 * (suH a b hab).1) i j = _
  simp only [Matrix.sub_apply, Matrix.mul_apply, suH, Matrix.single_apply,
    sub_mul, mul_sub]
  have hLa : ∑ k : Fin 3, (if a = i ∧ a = k then Complex.I else 0) * Y.1 k j =
      if i = a then Complex.I * Y.1 a j else 0 := by
    by_cases hi : i = a
    · rw [hi, Finset.sum_eq_single a]
      · simp
      · intro k _ hk; simp [hk.symm]
      · intro hm; exact absurd (Finset.mem_univ a) hm
    · simp [hi, Ne.symm hi]
  have hLb : ∑ k : Fin 3, (if b = i ∧ b = k then Complex.I else 0) * Y.1 k j =
      if i = b then Complex.I * Y.1 b j else 0 := by
    by_cases hi : i = b
    · rw [hi, Finset.sum_eq_single b]
      · simp
      · intro k _ hk; simp [hk.symm]
      · intro hm; exact absurd (Finset.mem_univ b) hm
    · simp [hi, Ne.symm hi]
  have hRa : ∑ k : Fin 3, Y.1 i k * (if a = k ∧ a = j then Complex.I else 0) =
      if j = a then Y.1 i a * Complex.I else 0 := by
    by_cases hj : j = a
    · rw [hj, Finset.sum_eq_single a]
      · simp
      · intro k _ hk; simp [hk.symm]
      · intro hm; exact absurd (Finset.mem_univ a) hm
    · simp [hj, Ne.symm hj]
  have hRb : ∑ k : Fin 3, Y.1 i k * (if b = k ∧ b = j then Complex.I else 0) =
      if j = b then Y.1 i b * Complex.I else 0 := by
    by_cases hj : j = b
    · rw [hj, Finset.sum_eq_single b]
      · simp
      · intro k _ hk; simp [hk.symm]
      · intro hm; exact absurd (Finset.mem_univ b) hm
    · simp [hj, Ne.symm hj]
  rw [hLa, hLb, hRa, hRb]
  fin_cases a <;> fin_cases b <;> first | exact absurd rfl hab |
    (fin_cases i <;> fin_cases j <;> simp <;> ring)

private theorem su3_third_index {a b : Fin 3} (hab : a ≠ b) :
    ∃ c : Fin 3, a ≠ c ∧ b ≠ c := by
  fin_cases a <;> fin_cases b
  · exact absurd rfl hab
  · exact ⟨2, by simp [Fin.ext_iff], by simp [Fin.ext_iff]⟩
  · exact ⟨1, by simp [Fin.ext_iff], by simp [Fin.ext_iff]⟩
  · exact ⟨2, by simp [Fin.ext_iff], by simp [Fin.ext_iff]⟩
  · exact absurd rfl hab
  · exact ⟨0, by simp [Fin.ext_iff], by simp [Fin.ext_iff]⟩
  · exact ⟨1, by simp [Fin.ext_iff], by simp [Fin.ext_iff]⟩
  · exact ⟨0, by simp [Fin.ext_iff], by simp [Fin.ext_iff]⟩
  · exact absurd rfl hab

private theorem fin3_exhaustive {a b c : Fin 3} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (x : Fin 3) : x = a ∨ x = b ∨ x = c := by
  have ha := a.2
  have hb := b.2
  have hc := c.2
  have hx := x.2
  simp only [Fin.ext_iff] at hab hac hbc ⊢
  omega

private theorem complex_cubic_I (χ : ℝ) (y : ℂ) :
    (χ : ℂ) * Complex.I * y +
      (χ : ℂ) * Complex.I * ((χ : ℂ) * Complex.I * ((χ : ℂ) * Complex.I * y)) =
      ((χ - χ ^ 3 : ℝ) : ℂ) * Complex.I * y := by
  have hI3 : Complex.I * Complex.I * Complex.I = -Complex.I := by
    rw [Complex.I_mul_I, neg_one_mul]
  calc (χ : ℂ) * Complex.I * y +
        (χ : ℂ) * Complex.I * ((χ : ℂ) * Complex.I * ((χ : ℂ) * Complex.I * y))
      = (χ : ℂ) * Complex.I * y +
          (χ : ℂ) ^ 3 * (Complex.I * Complex.I * Complex.I) * y := by ring
    _ = (χ : ℂ) * Complex.I * y + (χ : ℂ) ^ 3 * (-Complex.I) * y := by rw [hI3]
    _ = ((χ - χ ^ 3 : ℝ) : ℂ) * Complex.I * y := by push_cast; ring

private theorem su3_root_cubic_cases (a b i j : Fin 3) (hab : a ≠ b) :
    let χ : ℝ := (if i = a then 1 else if i = b then -1 else 0) -
      (if j = a then 1 else if j = b then -1 else 0)
    χ - χ ^ 3 = if i = a ∧ j = b then -6 else if i = b ∧ j = a then 6 else 0 := by
  fin_cases a <;> fin_cases b <;> first | exact absurd rfl hab |
    (fin_cases i <;> fin_cases j <;> norm_num)

private theorem su3_isolate_ab_entry {a b : Fin 3} (hab : a ≠ b) (Y : suLieSubalgebra 3) :
    let H := suH a b hab
    let Z₁ : suLieSubalgebra 3 := ⁅H, Y⁆
    let W : suLieSubalgebra 3 := Z₁ + ⁅H, ⁅H, Z₁⁆⁆
    ∀ i j : Fin 3,
      W.1 i j =
        if i = a ∧ j = b then (-6 : ℂ) * Complex.I * Y.1 a b
        else if i = b ∧ j = a then (6 : ℂ) * Complex.I * Y.1 b a
        else 0 := by
  intro H Z₁ W i j
  let χ : ℝ := (if i = a then 1 else if i = b then -1 else 0) -
    (if j = a then 1 else if j = b then -1 else 0)
  have h1 : Z₁.1 i j = (χ : ℂ) * Complex.I * Y.1 i j := by
    dsimp only [Z₁, H, χ]; exact lie_suH_entry hab Y i j
  have h2 : ⁅H, Z₁⁆.1 i j = (χ : ℂ) * Complex.I * Z₁.1 i j := by
    dsimp only [H, χ]; exact lie_suH_entry hab Z₁ i j
  have h3 : ⁅H, ⁅H, Z₁⁆⁆.1 i j = (χ : ℂ) * Complex.I * ⁅H, Z₁⁆.1 i j := by
    dsimp only [H, χ]; exact lie_suH_entry hab ⁅H, Z₁⁆ i j
  change Z₁.1 i j + ⁅H, ⁅H, Z₁⁆⁆.1 i j = _
  rw [h3, h2, h1, complex_cubic_I, su3_root_cubic_cases a b i j hab]
  by_cases h12 : i = a ∧ j = b
  · rcases h12 with ⟨rfl, rfl⟩
    simp [mul_assoc]
  · by_cases h21 : i = b ∧ j = a
    · rcases h21 with ⟨rfl, rfl⟩
      simp [h12, mul_assoc]
    · simp [h12, h21]

private theorem real_combo_coeff1 (r s : ℝ) : r * r - s / 2 * (-2 * s) = r ^ 2 + s ^ 2 := by ring
private theorem real_combo_coeff2 (r s : ℝ) : r * s - s / 2 * (2 * r) = 0 := by ring

private theorem suR_mem_ideal_of_combo (I : LieIdeal ℝ (suLieSubalgebra 3))
    {a b : Fin 3} (hab : a ≠ b) (W : suLieSubalgebra 3) (hWI : W ∈ I) (r s : ℝ)
    (hW_eq : W = r • suR a b hab + s • suS a b hab) (hrs : r ^ 2 + s ^ 2 ≠ 0) :
    suR a b hab ∈ I := by
  let W' : suLieSubalgebra 3 := ⁅suH a b hab, W⁆
  have hW'I : W' ∈ I := LieSubmodule.lie_mem I hWI
  have hW'_eq : W' = (-2 * s) • suR a b hab + (2 * r) • suS a b hab := by
    dsimp only [W']
    rw [hW_eq, lie_add, lie_smul, lie_smul, lie_suH_suR hab, lie_suH_suS hab,
      smul_smul, smul_smul, add_comm, mul_comm s (-2), mul_comm r 2]
  have hcomb : r • W - (s / 2) • W' = (r ^ 2 + s ^ 2) • suR a b hab := by
    rw [hW_eq, hW'_eq, smul_add, smul_add, smul_smul, smul_smul, smul_smul, smul_smul]
    have h1 : (r * r - s / 2 * (-2 * s)) • suR a b hab = (r ^ 2 + s ^ 2) • suR a b hab := by
      rw [real_combo_coeff1]
    have h2 : (r * s - s / 2 * (2 * r)) • suS a b hab = 0 := by
      rw [real_combo_coeff2, zero_smul]
    calc (r * r) • suR a b hab + (r * s) • suS a b hab -
          ((s / 2 * (-2 * s)) • suR a b hab + (s / 2 * (2 * r)) • suS a b hab)
        = ((r * r) • suR a b hab - (s / 2 * (-2 * s)) • suR a b hab) +
          ((r * s) • suS a b hab - (s / 2 * (2 * r)) • suS a b hab) := by abel
      _ = (r * r - s / 2 * (-2 * s)) • suR a b hab +
          (r * s - s / 2 * (2 * r)) • suS a b hab := by rw [sub_smul, sub_smul]
      _ = (r ^ 2 + s ^ 2) • suR a b hab := by rw [h1, h2, add_zero]
  have hcomb_mem : (r ^ 2 + s ^ 2) • suR a b hab ∈ I := by
    rw [← hcomb]
    exact I.sub_mem (I.smul_mem r hWI) (I.smul_mem (s / 2) hW'I)
  have hs : suR a b hab = (1 / (r ^ 2 + s ^ 2)) • ((r ^ 2 + s ^ 2) • suR a b hab) := by
    rw [smul_smul, one_div, inv_mul_cancel₀ hrs, one_smul]
  rw [hs]
  exact I.smul_mem _ hcomb_mem

/-- Simplicity of `su(3)`: every Lie ideal of `suLieSubalgebra 3` is `⊥` or `⊤`. -/
theorem su3_simple_ideal_dichotomy (I : LieIdeal ℝ (suLieSubalgebra 3)) : I = ⊥ ∨ I = ⊤ := by
  by_cases hI : I = ⊥
  · exact Or.inl hI
  · right
    rw [eq_top_iff]
    obtain ⟨X, hXI, hX0⟩ : ∃ X ∈ I, X ≠ 0 := by
      by_contra h
      push Not at h
      apply hI
      rw [eq_bot_iff]
      intro X hX
      exact (h X hX).symm ▸ (⊥ : LieIdeal ℝ (suLieSubalgebra 3)).zero_mem
    -- Step 1: produce `Y ∈ I` with a nonzero off-diagonal entry `Y.1 a b ≠ 0` (`a ≠ b`).
    obtain ⟨Y, hYI, a, b, hab, hYab⟩ :
        ∃ Y ∈ I, ∃ a b : Fin 3, a ≠ b ∧ Y.1 a b ≠ 0 := by
      by_cases hoff : ∃ a b : Fin 3, a ≠ b ∧ X.1 a b ≠ 0
      · exact ⟨X, hXI, hoff⟩
      · push Not at hoff
        have hdiag_ne : ∃ a b : Fin 3, a ≠ b ∧ X.1 a a ≠ X.1 b b := by
          have hex : ∃ a : Fin 3, X.1 a a ≠ 0 := by
            by_contra h
            push Not at h
            apply hX0
            apply Subtype.ext; ext i j
            by_cases hij : i = j
            · subst hij; exact h i
            · exact hoff i j hij
          rcases hex with ⟨a, ha⟩
          by_contra h
          push Not at h
          have htr : Matrix.trace X.1 = 0 := X.2.2
          have hsum : ∑ i : Fin 3, X.1 i i = 3 * X.1 a a := by
            have hall : ∀ i : Fin 3, X.1 i i = X.1 a a := fun i => by
              by_cases hia : a = i
              · rw [hia]
              · exact (h a i hia).symm
            simp [hall]
          change ∑ i : Fin 3, X.1 i i = 0 at htr
          rw [hsum] at htr
          exact ha ((mul_eq_zero.mp htr).resolve_left (by norm_num))
        rcases hdiag_ne with ⟨a, b, hab, hdiff⟩
        refine ⟨⁅X, suR a b hab⁆, ?_, a, b, hab, ?_⟩
        · have h1 : ⁅suR a b hab, X⁆ ∈ I := LieSubmodule.lie_mem I hXI
          rw [← lie_skew] at h1
          have h2 := I.neg_mem h1
          simpa using h2
        · change (X.1 * (suR a b hab).1 - (suR a b hab).1 * X.1) a b ≠ 0
          have hXa : ∀ k : Fin 3, k ≠ a → X.1 a k = 0 := fun k hk => hoff a k hk.symm
          have hXb : ∀ k : Fin 3, k ≠ b → X.1 k b = 0 := fun k hk => hoff k b hk
          have h1 : (X.1 * (suR a b hab).1) a b = X.1 a a := by
            rw [Matrix.mul_apply, Finset.sum_eq_single a]
            · simp [suR, hab]
            · intro k _ hk; simp [hXa k hk]
            · intro hm; exact absurd (Finset.mem_univ a) hm
          have h2 : ((suR a b hab).1 * X.1) a b = X.1 b b := by
            rw [Matrix.mul_apply, Finset.sum_eq_single b]
            · simp [suR, hab.symm]
            · intro k _ hk; simp [hXb k hk]
            · intro hm; exact absurd (Finset.mem_univ b) hm
          rw [Matrix.sub_apply, h1, h2]
          exact sub_ne_zero.mpr hdiff
    -- Step 2: isolate the `(a, b)` root space via `Z₁ + [H_{ab}, [H_{ab}, Z₁]]`.
    let H := suH a b hab
    let Z₁ : suLieSubalgebra 3 := ⁅H, Y⁆
    let W : suLieSubalgebra 3 := Z₁ + ⁅H, ⁅H, Z₁⁆⁆
    have hZ₁I : Z₁ ∈ I := LieSubmodule.lie_mem I hYI
    have hWI : W ∈ I := I.add_mem hZ₁I (LieSubmodule.lie_mem I (LieSubmodule.lie_mem I hZ₁I))
    have hW_entry := su3_isolate_ab_entry hab Y
    change ∀ i j : Fin 3, W.1 i j =
      if i = a ∧ j = b then (-6 : ℂ) * Complex.I * Y.1 a b
      else if i = b ∧ j = a then (6 : ℂ) * Complex.I * Y.1 b a
      else 0 at hW_entry
    let r : ℝ := (W.1 a b).re
    let s : ℝ := (W.1 a b).im
    have hW_eq : W = r • suR a b hab + s • suS a b hab := by
      have hWba : W.1 b a = -star (W.1 a b) := by
        calc W.1 b a = star (star (W.1 b a)) := (star_star _).symm
          _ = star (-W.1 a b) := congrArg star (congrFun (congrFun W.2.1 a) b)
          _ = -star (W.1 a b) := star_neg _
      apply Subtype.ext; ext i j
      rw [hW_entry i j]
      by_cases hi1 : i = a ∧ j = b
      · rcases hi1 with ⟨hia, hjb⟩
        rw [hia, hjb]
        simp only [ite_true, AddMemClass.coe_add, SetLike.val_smul, Matrix.add_apply,
          Matrix.smul_apply, suR, suS, Matrix.sub_apply, Matrix.single_apply,
          Complex.real_smul, hab, hab.symm, and_self, ite_false,
          sub_zero, add_zero, mul_one]
        have hW_ab' : (-6 : ℂ) * Complex.I * Y.1 a b = W.1 a b := by
          have h := (hW_entry a b).symm
          simpa [hab] using h
        rw [hW_ab']
        exact (Complex.re_add_im (W.1 a b)).symm
      · by_cases hi2 : i = b ∧ j = a
        · rcases hi2 with ⟨hib, hja⟩
          rw [hib, hja]
          simp only [ite_false, ite_true, AddMemClass.coe_add, SetLike.val_smul,
            Matrix.add_apply, Matrix.smul_apply, suR, suS, Matrix.sub_apply, Matrix.single_apply,
            Complex.real_smul, hab, hab.symm, and_self,
            zero_sub, zero_add]
          have hW_ba' : (6 : ℂ) * Complex.I * Y.1 b a = W.1 b a := by
            have h := (hW_entry b a).symm
            simpa [hab.symm] using h
          rw [hW_ba', hWba]
          simp [r, s, Complex.ext_iff]
        · have hne1 : ¬(a = i ∧ b = j) := fun ⟨h1, h2⟩ => hi1 ⟨h1.symm, h2.symm⟩
          have hne2 : ¬(b = i ∧ a = j) := fun ⟨h1, h2⟩ => hi2 ⟨h1.symm, h2.symm⟩
          simp [hi1, hi2, hne1, hne2, suR, suS]
    have hWab_ne : W.1 a b ≠ 0 := by
      rw [hW_entry a b]
      simp [hYab]
    have hrs_pos : r ^ 2 + s ^ 2 ≠ 0 := by
      intro h0
      have hr0 : r = 0 := by nlinarith [sq_nonneg r, sq_nonneg s]
      have hs0 : s = 0 := by nlinarith [sq_nonneg r, sq_nonneg s]
      apply hWab_ne
      exact Complex.ext hr0 hs0
    -- Step 3: deduce `suR a b hab ∈ I`, then propagate to all 8 generators.
    have hR_ab : suR a b hab ∈ I := suR_mem_ideal_of_combo I hab W hWI r s hW_eq hrs_pos
    have hR_pair : ∀ {x y : Fin 3} (hxy : x ≠ y), suR x y hxy ∈ I →
        suS x y hxy ∈ I ∧ suH x y hxy ∈ I := by
      intro x y hxy hxR
      have hS_xy : suS x y hxy ∈ I := by
        have hm : (2 : ℝ) • suS x y hxy ∈ I := by
          rw [← lie_suH_suR hxy]
          exact LieSubmodule.lie_mem I hxR
        rw [show suS x y hxy = (1 / 2 : ℝ) • ((2 : ℝ) • suS x y hxy) by
          rw [smul_smul]; norm_num]
        exact I.smul_mem _ hm
      have hH_xy : suH x y hxy ∈ I := by
        have hm : (2 : ℝ) • suH x y hxy ∈ I := by
          rw [← lie_suR_suS hxy]
          exact LieSubmodule.lie_mem I hS_xy
        rw [show suH x y hxy = (1 / 2 : ℝ) • ((2 : ℝ) • suH x y hxy) by
          rw [smul_smul]; norm_num]
        exact I.smul_mem _ hm
      exact ⟨hS_xy, hH_xy⟩
    obtain ⟨c, hac, hbc⟩ := su3_third_index hab
    have hR_ac : suR a c hac ∈ I := by
      rw [← lie_suR_suR hab hbc hac, ← lie_skew]
      exact I.neg_mem (LieSubmodule.lie_mem I hR_ab)
    have hR_bc : suR b c hbc ∈ I := by
      have h1 : ⁅suR b a hab.symm, suR a c hac⁆ = suR b c hbc :=
        lie_suR_suR hab.symm hac hbc
      rw [suR_swap hab, neg_lie] at h1
      rw [← h1]
      exact I.neg_mem (LieSubmodule.lie_mem I hR_ac)
    have hR_all : ∀ x y : Fin 3, ∀ hxy : x ≠ y, suR x y hxy ∈ I := fun x y hxy => by
      have hba : suR b a hab.symm ∈ I := by rw [suR_swap hab]; exact I.neg_mem hR_ab
      have hca : suR c a hac.symm ∈ I := by rw [suR_swap hac]; exact I.neg_mem hR_ac
      have hcb : suR c b hbc.symm ∈ I := by rw [suR_swap hbc]; exact I.neg_mem hR_bc
      rcases fin3_exhaustive hab hac hbc x with rfl | rfl | rfl <;>
        rcases fin3_exhaustive hab hac hbc y with rfl | rfl | rfl
      · exact absurd rfl hxy
      · exact hR_ab
      · exact hR_ac
      · exact hba
      · exact absurd rfl hxy
      · exact hR_bc
      · exact hca
      · exact hcb
      · exact absurd rfl hxy
    have hS_all : ∀ x y : Fin 3, ∀ hxy : x ≠ y, suS x y hxy ∈ I :=
      fun x y hxy => (hR_pair hxy (hR_all x y hxy)).1
    have hH_all : ∀ x y : Fin 3, ∀ hxy : x ≠ y, suH x y hxy ∈ I :=
      fun x y hxy => (hR_pair hxy (hR_all x y hxy)).2
    intro Z _
    rw [su3_eq_sum_generators Z]
    exact I.sub_mem (I.add_mem (I.add_mem (I.add_mem (I.add_mem (I.add_mem (I.add_mem
      (I.smul_mem _ (hR_all 0 1 (by decide))) (I.smul_mem _ (hR_all 0 2 (by decide))))
      (I.smul_mem _ (hR_all 1 2 (by decide)))) (I.smul_mem _ (hS_all 0 1 (by decide))))
      (I.smul_mem _ (hS_all 0 2 (by decide)))) (I.smul_mem _ (hS_all 1 2 (by decide))))
      (I.smul_mem _ (hH_all 0 1 (by decide)))) (I.smul_mem _ (hH_all 1 2 (by decide)))

end SU3Structure

section SO5CentralizerAndInner

private def so5Elem (a b : Fin 5) : so5Lie :=
  ⟨Matrix.single a b (1 : ℝ) - Matrix.single b a (1 : ℝ), by
    rw [mem_skewAdjoint_iff_add_eq_zero, Matrix.mul_one, Matrix.one_mul]
    ext i j
    simp [Matrix.add_apply, Matrix.single_apply]⟩

/-- For any nonzero `J ∈ so5Lie`, the range of `ad J` has dimension at least `3`. -/
theorem so5_ad_range_finrank_ge_three {J : so5Lie} (hJ : J ≠ 0) :
    3 ≤ Module.finrank ℝ (LinearMap.range (LieAlgebra.ad ℝ so5Lie J)) := by
  obtain ⟨i, j, hij_nz⟩ : ∃ i j : Fin 5, J.1 i j ≠ 0 := by
    by_contra h
    push Not at h
    apply hJ
    apply Subtype.ext; ext a b
    exact h a b
  have hskew : J.1ᵀ = -J.1 := by
    have h := (mem_skewAdjoint_iff_add_eq_zero (1 : Matrix (Fin 5) (Fin 5) ℝ) J.1).mp J.2
    simp only [Matrix.mul_one, Matrix.one_mul] at h
    exact eq_neg_of_add_eq_zero_left h
  have hdiag : ∀ a : Fin 5, J.1 a a = 0 := fun a => by
    have h0 := (mem_skewAdjoint_iff_add_eq_zero (1 : Matrix (Fin 5) (Fin 5) ℝ) J.1).mp J.2
    simp only [Matrix.mul_one, Matrix.one_mul] at h0
    exact add_self_eq_zero.mp (congrFun (congrFun h0 a) a)
  have hij : i ≠ j := by
    intro heq
    subst heq
    exact hij_nz (hdiag i)
  let S : Finset (Fin 5) := (Finset.univ.erase i).erase j
  have hS_card : S.card = 3 := by
    have hj_mem : j ∈ Finset.univ.erase i := Finset.mem_erase.mpr ⟨hij.symm, Finset.mem_univ j⟩
    rw [Finset.card_erase_of_mem hj_mem, Finset.card_erase_of_mem (Finset.mem_univ i),
      Finset.card_univ, Fintype.card_fin]
  let v : S → LinearMap.range (LieAlgebra.ad ℝ so5Lie J) := fun k =>
    ⟨(LieAlgebra.ad ℝ so5Lie J) (so5Elem i k.1), ⟨so5Elem i k.1, rfl⟩⟩
  have hv_entry : ∀ (k k' : S),
      ((v k).1.1 j k'.1) = if k = k' then -J.1 i j else 0 := fun k k' => by
    have hki : k.1 ≠ i := (Finset.mem_erase.mp (Finset.mem_erase.mp k.2).2).1
    have hkj : k.1 ≠ j := (Finset.mem_erase.mp k.2).1
    have hk'i : k'.1 ≠ i := (Finset.mem_erase.mp (Finset.mem_erase.mp k'.2).2).1
    have hji : J.1 j i = -J.1 i j := by
      have := congrFun (congrFun hskew i) j
      simp only [Matrix.transpose_apply, Matrix.neg_apply] at this
      linarith
    change (J.1 * (so5Elem i k.1).1 - (so5Elem i k.1).1 * J.1) j k'.1 = _
    have h1 : (J.1 * (so5Elem i k.1).1) j k'.1 = if k = k' then J.1 j i else 0 := by
      rw [Matrix.mul_apply]
      by_cases hkk' : k = k'
      · subst hkk'
        rw [Finset.sum_eq_single i]
        · simp [so5Elem, hki, hki.symm]
        · intro m _ hm
          simp [so5Elem, hm.symm, hki.symm]
        · intro hm; exact absurd (Finset.mem_univ i) hm
      · simp only [hkk', ite_false]
        exact Finset.sum_eq_zero fun m _ => by
          have hne : k.1 ≠ k'.1 := fun h => hkk' (Subtype.ext h)
          simp [so5Elem, hne, hk'i.symm]
    have h2 : ((so5Elem i k.1).1 * J.1) j k'.1 = 0 := by
      rw [Matrix.mul_apply]
      exact Finset.sum_eq_zero fun m _ => by
        simp [so5Elem, hij, hkj]
    rw [Matrix.sub_apply, h1, h2, sub_zero, hji]
  have hv_lin : LinearIndependent ℝ v := by
    rw [Fintype.linearIndependent_iff]
    intro c hc k'
    have hsum := congrArg (fun Z : LinearMap.range (LieAlgebra.ad ℝ so5Lie J) => Z.1.1 j k'.1) hc
    have hcoe : (∑ k : S, c k • v k).1.1 = ∑ k : S, c k • (v k).1.1 := by
      have hm : (∑ k : S, c k • v k).1 = ∑ k : S, c k • (v k).1 :=
        map_sum (LinearMap.range (LieAlgebra.ad ℝ so5Lie J)).subtype _ _
      rw [hm]
      change ((skewAdjointMatricesLieSubalgebra (1 : Matrix (Fin 5) (Fin 5) ℝ)).toSubmodule.subtype
        (∑ k : S, c k • (v k).1)) = _
      rw [map_sum]
      rfl
    rw [hcoe, Matrix.sum_apply] at hsum
    simp only [Matrix.smul_apply, smul_eq_mul, hv_entry] at hsum
    rw [Finset.sum_eq_single k'] at hsum
    · simp only [ite_true] at hsum
      exact (mul_eq_zero.mp hsum).resolve_right (neg_ne_zero.mpr hij_nz)
    · intro k _ hkk'
      simp [hkk']
    · intro hm
      exact absurd (Finset.mem_univ k') hm
  have hle := hv_lin.fintype_card_le_finrank
  rwa [Fintype.card_coe, hS_card] at hle

/-- For any nonzero `J ∈ so5Lie`, the centralizer `ker (ad J)` has dimension at most `7`. -/
theorem so5_centralizer_finrank_le_seven {J : so5Lie} (hJ : J ≠ 0) :
    Module.finrank ℝ (LinearMap.ker (LieAlgebra.ad ℝ so5Lie J)) ≤ 7 := by
  have hnd := LinearMap.finrank_range_add_finrank_ker (LieAlgebra.ad ℝ so5Lie J)
  rw [finrank_skewAdjoint_one_5] at hnd
  have h3 := so5_ad_range_finrank_ge_three hJ
  omega

/-- Frobenius trace inner product on `so5Lie`: `⟨A, B⟩ = Tr(Aᵀ B)`. -/
def so5_traceInner (A B : so5Lie) : ℝ :=
  Matrix.trace (A.1ᵀ * B.1)

theorem so5_traceInner_eq_sum (A B : so5Lie) :
    so5_traceInner A B = ∑ i : Fin 5, ∑ j : Fin 5, A.1 i j * B.1 i j := by
  unfold so5_traceInner
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.transpose_apply]
  exact Finset.sum_comm

theorem so5_traceInner_symm (A B : so5Lie) :
    so5_traceInner A B = so5_traceInner B A := by
  simp only [so5_traceInner_eq_sum]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => mul_comm _ _

theorem so5_traceInner_add_left (A B C : so5Lie) :
    so5_traceInner (A + B) C = so5_traceInner A C + so5_traceInner B C := by
  simp only [so5_traceInner_eq_sum, AddMemClass.coe_add, Matrix.add_apply, add_mul,
    Finset.sum_add_distrib]

theorem so5_traceInner_add_right (A B C : so5Lie) :
    so5_traceInner A (B + C) = so5_traceInner A B + so5_traceInner A C := by
  simp only [so5_traceInner_eq_sum, AddMemClass.coe_add, Matrix.add_apply, mul_add,
    Finset.sum_add_distrib]

theorem so5_traceInner_smul_left (c : ℝ) (A B : so5Lie) :
    so5_traceInner (c • A) B = c * so5_traceInner A B := by
  simp only [so5_traceInner_eq_sum, SetLike.val_smul, Matrix.smul_apply, smul_eq_mul,
    mul_assoc, ← Finset.mul_sum]

theorem so5_traceInner_smul_right (c : ℝ) (A B : so5Lie) :
    so5_traceInner A (c • B) = c * so5_traceInner A B := by
  rw [so5_traceInner_symm, so5_traceInner_smul_left, so5_traceInner_symm]

theorem so5_traceInner_neg_left (A B : so5Lie) :
    so5_traceInner (-A) B = -so5_traceInner A B := by
  simpa using so5_traceInner_smul_left (-1) A B

theorem so5_traceInner_neg_right (A B : so5Lie) :
    so5_traceInner A (-B) = -so5_traceInner A B := by
  simpa using so5_traceInner_smul_right (-1) A B

theorem so5_traceInner_sub_left (A B C : so5Lie) :
    so5_traceInner (A - B) C = so5_traceInner A C - so5_traceInner B C := by
  rw [sub_eq_add_neg, so5_traceInner_add_left, so5_traceInner_neg_left, ← sub_eq_add_neg]

theorem so5_traceInner_sub_right (A B C : so5Lie) :
    so5_traceInner A (B - C) = so5_traceInner A B - so5_traceInner A C := by
  rw [sub_eq_add_neg, so5_traceInner_add_right, so5_traceInner_neg_right, ← sub_eq_add_neg]

theorem so5_traceInner_self_nonneg (A : so5Lie) : 0 ≤ so5_traceInner A A := by
  rw [so5_traceInner_eq_sum]
  exact Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => mul_self_nonneg (A.1 i j)

theorem so5_traceInner_self_eq_zero_iff (A : so5Lie) :
    so5_traceInner A A = 0 ↔ A = 0 := by
  constructor
  · intro h
    rw [so5_traceInner_eq_sum] at h
    have hrow : ∀ i ∈ (Finset.univ : Finset (Fin 5)), ∑ j : Fin 5, A.1 i j * A.1 i j = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg (fun i _ =>
        Finset.sum_nonneg fun j _ => mul_self_nonneg (A.1 i j))).mp h
    apply Subtype.ext; ext i j
    have hent : A.1 i j * A.1 i j = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg (fun k _ => mul_self_nonneg (A.1 i k))).mp
        (hrow i (Finset.mem_univ i)) j (Finset.mem_univ j)
    exact mul_self_eq_zero.mp hent
  · intro h
    subst h
    simp [so5_traceInner_eq_sum]

private theorem so5Lie_transpose_eq_neg (A : so5Lie) : A.1ᵀ = -A.1 := by
  have h := (mem_skewAdjoint_iff_add_eq_zero (1 : Matrix (Fin 5) (Fin 5) ℝ) A.1).mp A.2
  simp only [Matrix.mul_one, Matrix.one_mul] at h
  exact eq_neg_of_add_eq_zero_left h

theorem so5_traceInner_ad_skew (X A B : so5Lie) :
    so5_traceInner ⁅X, A⁆ B = -so5_traceInner A ⁅X, B⁆ := by
  unfold so5_traceInner
  rw [so5Lie_transpose_eq_neg ⁅X, A⁆, so5Lie_transpose_eq_neg A]
  change Matrix.trace ((-(X.1 * A.1 - A.1 * X.1)) * B.1) =
    -Matrix.trace ((-A.1) * (X.1 * B.1 - B.1 * X.1))
  rw [Matrix.neg_mul, Matrix.neg_mul, Matrix.trace_neg, Matrix.trace_neg, neg_neg,
    Matrix.sub_mul, Matrix.mul_sub, Matrix.trace_sub, Matrix.trace_sub,
    mul_assoc X.1 A.1 B.1, Matrix.trace_mul_comm X.1 (A.1 * B.1), ← mul_assoc A.1 B.1 X.1,
    ← mul_assoc A.1 X.1 B.1, neg_sub]

end SO5CentralizerAndInner

section RealFormObstruction

private theorem span_coords_of_orthonormal {W : Submodule ℝ so5Lie}
    {e₀ e₁ : W} (he₀ : so5_traceInner e₀.1 e₀.1 = 1)
    (he₁ : so5_traceInner e₁.1 e₁.1 = 1) (he₀₁ : so5_traceInner e₀.1 e₁.1 = 0)
    (a b : ℝ) (w : W) (hw : w = a • e₀ + b • e₁) :
    w = so5_traceInner e₀.1 w.1 • e₀ + so5_traceInner e₁.1 w.1 • e₁ := by
  have h0 : so5_traceInner e₀.1 w.1 = a := by
    rw [hw, Submodule.coe_add, SetLike.val_smul, SetLike.val_smul,
      so5_traceInner_add_right, so5_traceInner_smul_right, so5_traceInner_smul_right,
      he₀, he₀₁, mul_one, mul_zero, add_zero]
  have h1 : so5_traceInner e₁.1 w.1 = b := by
    rw [hw, Submodule.coe_add, SetLike.val_smul, SetLike.val_smul,
      so5_traceInner_add_right, so5_traceInner_smul_right, so5_traceInner_smul_right,
      so5_traceInner_symm e₁.1 e₀.1, he₀₁, he₁, mul_zero, mul_one, zero_add]
  rw [h0, h1]
  exact hw

private theorem smul_combo_reassoc {M : Type*} [AddCommGroup M] [Module ℝ M]
    (a b c d k : ℝ) (e₀ e₁ : M) :
    a • (b • e₀) + c • (d • e₁ + k • e₀) =
      (a * b + c * k) • e₀ + (c * d) • e₁ := by
  module

private theorem orthonormal_basis_of_finBasis {W : Submodule ℝ so5Lie}
    (b : Module.Basis (Fin 2) ℝ W) :
    ∃ e₀ e₁ : W,
      so5_traceInner e₀.1 e₀.1 = 1 ∧
      so5_traceInner e₁.1 e₁.1 = 1 ∧
      so5_traceInner e₀.1 e₁.1 = 0 ∧
      ∀ w : W, w = so5_traceInner e₀.1 w.1 • e₀ + so5_traceInner e₁.1 w.1 • e₁ := by
  let u₀ : W := b 0
  let u₁ : W := b 1
  have hu₀_ne : u₀ ≠ 0 := b.ne_zero 0
  have hu₀_pos : 0 < so5_traceInner u₀.1 u₀.1 := by
    refine lt_of_le_of_ne (so5_traceInner_self_nonneg u₀.1) (Ne.symm ?_)
    intro h0
    exact hu₀_ne (Subtype.ext ((so5_traceInner_self_eq_zero_iff u₀.1).mp h0))
  let s₀ : ℝ := Real.sqrt (so5_traceInner u₀.1 u₀.1)
  have hs₀_pos : 0 < s₀ := Real.sqrt_pos.mpr hu₀_pos
  have hs₀_sq : s₀ * s₀ = so5_traceInner u₀.1 u₀.1 := Real.mul_self_sqrt hu₀_pos.le
  let e₀ : W := (1 / s₀) • u₀
  have he₀_norm : so5_traceInner e₀.1 e₀.1 = 1 := by
    change so5_traceInner ((1 / s₀) • u₀.1) ((1 / s₀) • u₀.1) = 1
    rw [so5_traceInner_smul_left, so5_traceInner_smul_right, ← mul_assoc, ← hs₀_sq]
    field_simp [hs₀_pos.ne']
  let u₁' : W := u₁ - so5_traceInner e₀.1 u₁.1 • e₀
  let α : ℝ := so5_traceInner e₀.1 u₁.1 * (1 / s₀)
  have hu₁'_ne : u₁' ≠ 0 := by
    intro h0
    have hu₁_eq : u₁ = α • u₀ := by
      have h1 : u₁ = so5_traceInner e₀.1 u₁.1 • e₀ := sub_eq_zero.mp h0
      dsimp only [e₀] at h1
      rw [h1, smul_smul]
    have hli := linearIndependent_iff'.mp b.linearIndependent Finset.univ
      (fun i => if i = 0 then -α else 1)
    have hsum : (∑ i : Fin 2, (if i = 0 then -α else (1 : ℝ)) • b i) = 0 := by
      rw [Fin.sum_univ_two]
      change (-α) • u₀ + (1 : ℝ) • u₁ = 0
      rw [one_smul, hu₁_eq, ← add_smul, neg_add_cancel, zero_smul]
    have h1eq := hli hsum 1 (Finset.mem_univ 1)
    norm_num at h1eq
  have hu₁'_pos : 0 < so5_traceInner u₁'.1 u₁'.1 := by
    refine lt_of_le_of_ne (so5_traceInner_self_nonneg u₁'.1) (Ne.symm ?_)
    intro h0
    exact hu₁'_ne (Subtype.ext ((so5_traceInner_self_eq_zero_iff u₁'.1).mp h0))
  let s₁ : ℝ := Real.sqrt (so5_traceInner u₁'.1 u₁'.1)
  have hs₁_pos : 0 < s₁ := Real.sqrt_pos.mpr hu₁'_pos
  have hs₁_sq : s₁ * s₁ = so5_traceInner u₁'.1 u₁'.1 := Real.mul_self_sqrt hu₁'_pos.le
  let e₁ : W := (1 / s₁) • u₁'
  have he₁_norm : so5_traceInner e₁.1 e₁.1 = 1 := by
    change so5_traceInner ((1 / s₁) • u₁'.1) ((1 / s₁) • u₁'.1) = 1
    rw [so5_traceInner_smul_left, so5_traceInner_smul_right, ← mul_assoc, ← hs₁_sq]
    field_simp [hs₁_pos.ne']
  have he₀₁ : so5_traceInner e₀.1 e₁.1 = 0 := by
    change so5_traceInner e₀.1 ((1 / s₁) • (u₁.1 - so5_traceInner e₀.1 u₁.1 • e₀.1)) = 0
    rw [so5_traceInner_smul_right, so5_traceInner_sub_right, so5_traceInner_smul_right,
      he₀_norm, mul_one, sub_self, mul_zero]
  have hu0_eq : u₀ = s₀ • e₀ := by
    dsimp only [e₀]
    rw [smul_smul, mul_one_div, div_self hs₀_pos.ne', one_smul]
  have hu1_eq : u₁ = s₁ • e₁ + so5_traceInner e₀.1 u₁.1 • e₀ := by
    dsimp only [e₁, u₁']
    rw [smul_smul, mul_one_div, div_self hs₁_pos.ne', one_smul, sub_add_cancel]
  refine ⟨e₀, e₁, he₀_norm, he₁_norm, he₀₁, fun w => ?_⟩
  have hb : w = b.repr w 0 • u₀ + b.repr w 1 • u₁ := by
    have h := (b.sum_repr w).symm
    rw [Fin.sum_univ_two] at h
    exact h
  have hw_eq : w = (b.repr w 0 * s₀ + b.repr w 1 * so5_traceInner e₀.1 u₁.1) • e₀ +
      (b.repr w 1 * s₁) • e₁ := by
    calc w = b.repr w 0 • u₀ + b.repr w 1 • u₁ := hb
      _ = b.repr w 0 • (s₀ • e₀) +
          b.repr w 1 • (s₁ • e₁ + so5_traceInner e₀.1 u₁.1 • e₀) := by
        nth_rw 1 [hu0_eq, hu1_eq]
      _ = (b.repr w 0 * s₀ + b.repr w 1 * so5_traceInner e₀.1 u₁.1) • e₀ +
          (b.repr w 1 * s₁) • e₁ := smul_combo_reassoc _ _ _ _ _ e₀ e₁
  exact span_coords_of_orthonormal he₀_norm he₁_norm he₀₁ _ _ w hw_eq

private def skewEndOfSubmodule (W : Submodule ℝ so5Lie) : LieSubalgebra ℝ (Module.End ℝ W) where
  carrier := { T : W →ₗ[ℝ] W |
    ∀ u v : W, so5_traceInner (T u).1 v.1 = -so5_traceInner u.1 (T v).1 }
  zero_mem' := fun u v => by simp [so5_traceInner_eq_sum]
  add_mem' := fun {T₁ T₂} h₁ h₂ u v => by
    simp only [LinearMap.add_apply, Submodule.coe_add]
    rw [so5_traceInner_add_left, so5_traceInner_add_right, h₁ u v, h₂ u v, neg_add]
  smul_mem' := fun c {T} hT u v => by
    simp only [LinearMap.smul_apply, SetLike.val_smul]
    rw [so5_traceInner_smul_left, so5_traceInner_smul_right, hT u v, mul_neg]
  lie_mem' := fun {T₁ T₂} h₁ h₂ u v => by
    change so5_traceInner ((T₁ * T₂ - T₂ * T₁) u).1 v.1 =
      -so5_traceInner u.1 ((T₁ * T₂ - T₂ * T₁) v).1
    simp only [LinearMap.sub_apply, mul_apply_eq_comp, Submodule.coe_sub]
    rw [so5_traceInner_sub_left, so5_traceInner_sub_right, h₁ (T₂ u) v, h₂ u (T₁ v),
      h₂ (T₁ u) v, h₁ u (T₂ v), neg_neg, neg_neg, neg_sub]

private theorem skew2_comm_scalar (x y : ℝ) {M : Type*} [AddCommGroup M] [Module ℝ M] (v : M) :
    (x * (-y)) • v - (y * (-x)) • v = 0 := by
  rw [mul_neg, mul_comm x y, ← mul_neg, sub_self]

private theorem skew2_comm_scalar' (x y : ℝ) {M : Type*} [AddCommGroup M] [Module ℝ M] (v : M) :
    ((-x) * y) • v - ((-y) * x) • v = 0 := by
  rw [neg_mul, mul_comm x y, ← neg_mul, sub_self]

private theorem skew2_comm_end {M : Type*} [AddCommGroup M] [Module ℝ M]
    (F G : M →ₗ[ℝ] M) (e₀ e₁ : M) (a₁ a₂ : ℝ)
    (hF0 : F e₀ = a₁ • e₁) (hF1 : F e₁ = (-a₁) • e₀)
    (hG0 : G e₀ = a₂ • e₁) (hG1 : G e₁ = (-a₂) • e₀)
    (c₀ c₁ : ℝ) (w : M) (hw : w = c₀ • e₀ + c₁ • e₁) :
    (F * G - G * F) w = 0 := by
  have he0 : F (G e₀) - G (F e₀) = 0 := by
    rw [hG0, hF0, map_smul, map_smul, hF1, hG1, smul_smul, smul_smul]
    exact skew2_comm_scalar a₂ a₁ e₀
  have he1 : F (G e₁) - G (F e₁) = 0 := by
    rw [hG1, hF1, map_smul, map_smul, hF0, hG0, smul_smul, smul_smul]
    exact skew2_comm_scalar' a₂ a₁ e₁
  rw [LinearMap.sub_apply, mul_apply_eq_comp, mul_apply_eq_comp, hw]
  simp only [map_add, map_smul]
  calc c₀ • F (G e₀) + c₁ • F (G e₁) - (c₀ • G (F e₀) + c₁ • G (F e₁))
      = c₀ • (F (G e₀) - G (F e₀)) + c₁ • (F (G e₁) - G (F e₁)) := by module
    _ = 0 := by rw [he0, he1, smul_zero, smul_zero, add_zero]

private theorem skewEndOfSubmodule_abelian (W : Submodule ℝ so5Lie) (e₀ e₁ : W)
    (hspan : ∀ w : W, w = so5_traceInner e₀.1 w.1 • e₀ + so5_traceInner e₁.1 w.1 • e₁) :
    IsLieAbelian (skewEndOfSubmodule W) := ⟨fun T₁ T₂ => by
  apply Subtype.ext
  apply LinearMap.ext
  intro w
  have hdiag0 : ∀ T ∈ skewEndOfSubmodule W, ∀ u : W, so5_traceInner u.1 (T u).1 = 0 :=
    fun T hT u => by
      have h := hT u u
      rw [so5_traceInner_symm (T u).1 u.1] at h
      linarith
  have hT_e0 : ∀ T : skewEndOfSubmodule W, T.1 e₀ = so5_traceInner e₁.1 (T.1 e₀).1 • e₁ :=
    fun T => by
      have h := hspan (T.1 e₀)
      have hz := hdiag0 T.1 T.2 e₀
      rw [hz, zero_smul, zero_add] at h
      exact h
  have hT_e1 : ∀ T : skewEndOfSubmodule W, T.1 e₁ = (-so5_traceInner e₁.1 (T.1 e₀).1) • e₀ :=
    fun T => by
      have h := hspan (T.1 e₁)
      have hz := hdiag0 T.1 T.2 e₁
      have hsym : so5_traceInner e₀.1 (T.1 e₁).1 = -so5_traceInner e₁.1 (T.1 e₀).1 := by
        rw [so5_traceInner_symm e₀.1 (T.1 e₁).1, T.2 e₁ e₀]
      rw [hz, zero_smul, add_zero, hsym] at h
      exact h
  exact skew2_comm_end T₁.1 T₂.1 e₀ e₁ _ _ (hT_e0 T₁) (hT_e1 T₁) (hT_e0 T₂) (hT_e1 T₂)
    _ _ w (hspan w)⟩

/-- There is no injective Lie algebra homomorphism `su(3) →ₗ⁅ℝ⁆ so(5)`. -/
theorem no_injective_su3_in_so5 :
    ¬ ∃ f : suLieSubalgebra 3 →ₗ⁅ℝ⁆ so5Lie, Function.Injective f := by
  rintro ⟨f, hf⟩
  let W : Submodule ℝ so5Lie :=
    { carrier := { J : so5Lie | ∀ X : suLieSubalgebra 3, so5_traceInner (f X) J = 0 }
      zero_mem' := fun X => by simp [so5_traceInner_eq_sum]
      add_mem' := fun {A B} hA hB X => by rw [so5_traceInner_add_right, hA X, hB X, add_zero]
      smul_mem' := fun c {A} hA X => by rw [so5_traceInner_smul_right, hA X, mul_zero] }
  let orthMap : so5Lie →ₗ[ℝ] (suLieSubalgebra 3 →ₗ[ℝ] ℝ) :=
    { toFun := fun J =>
        { toFun := fun X => so5_traceInner (f X) J
          map_add' := fun X Y => by rw [map_add, so5_traceInner_add_left]
          map_smul' := fun c X => by rw [map_smul, so5_traceInner_smul_left]; rfl }
      map_add' := fun A B => by ext X; exact so5_traceInner_add_right (f X) A B
      map_smul' := fun c A => by ext X; exact so5_traceInner_smul_right c (f X) A }
  have hkerW : LinearMap.ker orthMap = W := by
    ext J
    simp [LinearMap.mem_ker, LinearMap.ext_iff, orthMap, W]
  have hW_ge2 : 2 ≤ Module.finrank ℝ W := by
    have hnd := LinearMap.finrank_range_add_finrank_ker orthMap
    rw [hkerW, finrank_skewAdjoint_one_5] at hnd
    have hrange_le : Module.finrank ℝ (LinearMap.range orthMap) ≤ 8 := by
      have hle := Submodule.finrank_le (LinearMap.range orthMap)
      rw [Module.finrank_linearMap, finrank_suLieSubalgebra_3, Module.finrank_self, mul_one] at hle
      exact hle
    omega
  have hdisj : Disjoint (LinearMap.range f.toLinearMap) W := by
    rw [Submodule.disjoint_def]
    intro J hJf hJW
    rcases hJf with ⟨X, rfl⟩
    exact (so5_traceInner_self_eq_zero_iff (f X)).mp (hJW X)
  have hW_eq2 : Module.finrank ℝ W = 2 := by
    have hsum_le : Module.finrank ℝ (LinearMap.range f.toLinearMap) + Module.finrank ℝ W ≤ 10 := by
      rw [← Submodule.finrank_sup_add_finrank_inf_eq (LinearMap.range f.toLinearMap) W,
        hdisj.eq_bot, finrank_bot, add_zero]
      have hle := Submodule.finrank_le (LinearMap.range f.toLinearMap ⊔ W)
      rwa [finrank_skewAdjoint_one_5] at hle
    have hfr : Module.finrank ℝ (LinearMap.range f.toLinearMap) = 8 := by
      rw [← LinearEquiv.finrank_eq (LinearEquiv.ofInjective f.toLinearMap hf),
        finrank_suLieSubalgebra_3]
    omega
  obtain ⟨e₀, e₁, he₀, he₁, _, hspan⟩ :=
    orthonormal_basis_of_finBasis (Module.finBasisOfFinrankEq ℝ W hW_eq2)
  let _instAb : IsLieAbelian (skewEndOfSubmodule W) := skewEndOfSubmodule_abelian W e₀ e₁ hspan
  have hW_inv : ∀ (X : suLieSubalgebra 3) (w : W), ⁅f X, w.1⁆ ∈ W := fun X w Y => by
    have h1 := so5_traceInner_ad_skew (f X) (f Y) w.1
    rw [← LieHom.map_lie] at h1
    have hneg := w.2 ⁅X, Y⁆
    linarith
  let adW : suLieSubalgebra 3 →ₗ⁅ℝ⁆ skewEndOfSubmodule W :=
    { toFun := fun X =>
        ⟨{ toFun := fun w => ⟨⁅f X, w.1⁆, hW_inv X w⟩
           map_add' := fun u v => Subtype.ext (lie_add (f X) u.1 v.1)
           map_smul' := fun c u => Subtype.ext (lie_smul c (f X) u.1) },
         fun u v => so5_traceInner_ad_skew (f X) u.1 v.1⟩
      map_add' := fun X Y => by
        apply Subtype.ext; apply LinearMap.ext; intro w; apply Subtype.ext
        change ⁅f (X + Y), w.1⁆ = ⁅f X, w.1⁆ + ⁅f Y, w.1⁆
        rw [map_add, add_lie]
      map_smul' := fun c X => by
        apply Subtype.ext; apply LinearMap.ext; intro w; apply Subtype.ext
        change ⁅f (c • X), w.1⁆ = c • ⁅f X, w.1⁆
        rw [map_smul, smul_lie]
      map_lie' := fun {X Y} => by
        apply Subtype.ext; apply LinearMap.ext; intro w; apply Subtype.ext
        change ⁅f ⁅X, Y⁆, w.1⁆ = ⁅f X, ⁅f Y, w.1⁆⁆ - ⁅f Y, ⁅f X, w.1⁆⁆
        rw [LieHom.map_lie, lie_lie] }
  have hadW_zero := su3_hom_abelian_eq_zero adW
  have he0_ne : e₀.1 ≠ 0 := by
    intro h0
    have hnorm := he₀
    rw [h0, (so5_traceInner_self_eq_zero_iff 0).mpr rfl] at hnorm
    norm_num at hnorm
  have hle_ker : LinearMap.range f.toLinearMap ≤ LinearMap.ker (LieAlgebra.ad ℝ so5Lie e₀.1) := by
    rintro _ ⟨X, rfl⟩
    change ⁅e₀.1, f X⁆ = 0
    have hzero : (adW X).1 e₀ = 0 := by
      rw [hadW_zero]
      rfl
    have hcomm : ⁅f X, e₀.1⁆ = 0 := congrArg Subtype.val hzero
    rw [← lie_skew, hcomm, neg_zero]
  have h8_le := Submodule.finrank_mono hle_ker
  have hfr : Module.finrank ℝ (LinearMap.range f.toLinearMap) = 8 := by
    rw [← LinearEquiv.finrank_eq (LinearEquiv.ofInjective f.toLinearMap hf),
      finrank_suLieSubalgebra_3]
  have hle7 := so5_centralizer_finrank_le_seven he0_ne
  omega

/-- There is no injective Lie algebra homomorphism `su(3) →ₗ⁅ℝ⁆ so(5) × so(5)`. -/
theorem no_injective_su3_in_so5_prod_so5 :
    ¬ ∃ f : suLieSubalgebra 3 →ₗ⁅ℝ⁆ (so5Lie × so5Lie), Function.Injective f := by
  rintro ⟨f, hf⟩
  let f₁ : suLieSubalgebra 3 →ₗ⁅ℝ⁆ so5Lie := (LieHom.fst ℝ so5Lie so5Lie).comp f
  let f₂ : suLieSubalgebra 3 →ₗ⁅ℝ⁆ so5Lie := (LieHom.snd ℝ so5Lie so5Lie).comp f
  rcases su3_simple_ideal_dichotomy f₁.ker with hbot | htop
  · apply no_injective_su3_in_so5
    refine ⟨f₁, ?_⟩
    rw [injective_iff_map_eq_zero]
    intro X hX
    have hmem : X ∈ f₁.ker := hX
    rw [hbot] at hmem
    exact hmem
  · apply no_injective_su3_in_so5
    refine ⟨f₂, ?_⟩
    rw [injective_iff_map_eq_zero]
    intro X hX2
    have hX1 : f₁ X = 0 := by
      change X ∈ f₁.ker
      rw [htop]
      exact Submodule.mem_top
    apply hf
    rw [map_zero]
    exact Prod.ext hX1 hX2

/-- There is no injective Lie algebra homomorphism `su(3) →ₗ⁅ℝ⁆ compactKSubalgebra`. -/
theorem no_injective_su3_in_compactKSubalgebra :
    ¬ ∃ f : suLieSubalgebra 3 →ₗ⁅ℝ⁆ compactKSubalgebra, Function.Injective f := by
  rintro ⟨f, hf⟩
  apply no_injective_su3_in_so5_prod_so5
  exact ⟨compactK_equiv_so5_prod_so5.toLieHom.comp f,
    compactK_equiv_so5_prod_so5.injective.comp hf⟩

end RealFormObstruction

section SixDimFaithfulAndWeyl

/-- Realification `M₃(ℂ) → M₆(ℝ)` sending each complex entry `x + i y` to the `2×2` real block
`[[x, -y], [y, x]]`. -/
def realifyMat3C (Z : Matrix (Fin 3) (Fin 3) ℂ) : Matrix (Fin 6) (Fin 6) ℝ :=
  Matrix.of fun i j =>
    let a : Fin 3 := ⟨i.1 / 2, by omega⟩
    let b : Fin 3 := ⟨j.1 / 2, by omega⟩
    if i.1 % 2 = 0 then
      if j.1 % 2 = 0 then (Z a b).re else -(Z a b).im
    else
      if j.1 % 2 = 0 then (Z a b).im else (Z a b).re

private theorem realifyMat3C_add (Z W : Matrix (Fin 3) (Fin 3) ℂ) :
    realifyMat3C (Z + W) = realifyMat3C Z + realifyMat3C W := by
  ext i j
  simp only [realifyMat3C, Matrix.of_apply, Matrix.add_apply, Complex.add_re, Complex.add_im]
  split_ifs <;> ring

private theorem realifyMat3C_smul (c : ℝ) (Z : Matrix (Fin 3) (Fin 3) ℂ) :
    realifyMat3C (c • Z) = c • realifyMat3C Z := by
  ext i j
  simp only [realifyMat3C, Matrix.of_apply, Matrix.smul_apply, Complex.real_smul,
    Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, smul_eq_mul]
  split_ifs <;> ring

private theorem realifyMat3C_mul (Z W : Matrix (Fin 3) (Fin 3) ℂ) :
    realifyMat3C (Z * W) = realifyMat3C Z * realifyMat3C W := by
  ext i j
  let a : Fin 3 := ⟨i.1 / 2, by omega⟩
  let b : Fin 3 := ⟨j.1 / 2, by omega⟩
  have hsum : ∀ f : Fin 6 → ℝ, ∑ k : Fin 6, f k =
      ∑ c : Fin 3, (f ⟨2 * c.1, by omega⟩ + f ⟨2 * c.1 + 1, by omega⟩) := fun f => by
    rw [Fin.sum_univ_six, Fin.sum_univ_three]
    have h0 : (⟨2 * (0 : Fin 3).1, by omega⟩ : Fin 6) = 0 := rfl
    have h1 : (⟨2 * (0 : Fin 3).1 + 1, by omega⟩ : Fin 6) = 1 := rfl
    have h2 : (⟨2 * (1 : Fin 3).1, by omega⟩ : Fin 6) = 2 := rfl
    have h3 : (⟨2 * (1 : Fin 3).1 + 1, by omega⟩ : Fin 6) = 3 := rfl
    have h4 : (⟨2 * (2 : Fin 3).1, by omega⟩ : Fin 6) = 4 := rfl
    have h5 : (⟨2 * (2 : Fin 3).1 + 1, by omega⟩ : Fin 6) = 5 := rfl
    rw [h0, h1, h2, h3, h4, h5]
    abel
  rw [Matrix.mul_apply, hsum]
  have hterm : ∀ c : Fin 3,
      realifyMat3C Z i ⟨2 * c.1, by omega⟩ * realifyMat3C W ⟨2 * c.1, by omega⟩ j +
        realifyMat3C Z i ⟨2 * c.1 + 1, by omega⟩ * realifyMat3C W ⟨2 * c.1 + 1, by omega⟩ j =
      if i.1 % 2 = 0 then
        if j.1 % 2 = 0 then (Z a c * W c b).re else -(Z a c * W c b).im
      else
        if j.1 % 2 = 0 then (Z a c * W c b).im else (Z a c * W c b).re := by
    intro c
    have hc0 : (⟨(2 * c.1) / 2, by omega⟩ : Fin 3) = c := Fin.ext (by dsimp; omega)
    have hc1 : (⟨(2 * c.1 + 1) / 2, by omega⟩ : Fin 3) = c := Fin.ext (by dsimp; omega)
    have hm0 : (2 * c.1) % 2 = 0 := by omega
    have hm1 : (2 * c.1 + 1) % 2 ≠ 0 := by omega
    simp only [realifyMat3C, Matrix.of_apply, hc0, hc1, hm0, hm1, ite_true, ite_false]
    by_cases hi : i.1 % 2 = 0 <;> by_cases hj : j.1 % 2 = 0 <;>
      simp [hi, hj, Complex.mul_re, Complex.mul_im, a, b] <;> ring
  simp_rw [hterm]
  by_cases hi : i.1 % 2 = 0 <;> by_cases hj : j.1 % 2 = 0
  · simp [realifyMat3C, Matrix.of_apply, hi, hj, a, b, Matrix.mul_apply, Complex.re_sum]
  · simp only [realifyMat3C, Matrix.of_apply, hi, hj, ite_true, ite_false, a, b,
      Matrix.mul_apply, Complex.im_sum]
    rw [Finset.sum_neg_distrib]
  · simp [realifyMat3C, Matrix.of_apply, hi, hj, a, b, Matrix.mul_apply, Complex.im_sum]
  · simp [realifyMat3C, Matrix.of_apply, hi, hj, a, b, Matrix.mul_apply, Complex.re_sum]

/-- Faithful 6-dimensional real orthogonal representation `su(3) →ₗ⁅ℝ⁆ so(6)` (`6 > 5`). -/
def su3_to_so6 :
    suLieSubalgebra 3 →ₗ⁅ℝ⁆ skewAdjointMatricesLieSubalgebra (1 : Matrix (Fin 6) (Fin 6) ℝ) where
  toFun X := ⟨realifyMat3C X.1, by
    rw [mem_skewAdjoint_iff_add_eq_zero, Matrix.mul_one, Matrix.one_mul]
    ext i j
    have hX := congrFun (congrFun X.2.1 ⟨j.1 / 2, by omega⟩) ⟨i.1 / 2, by omega⟩
    simp only [Matrix.conjTranspose_apply, Matrix.neg_apply, Complex.star_def,
      Complex.ext_iff, Complex.conj_re, Complex.conj_im, Complex.neg_re, Complex.neg_im] at hX
    simp only [Matrix.add_apply, Matrix.transpose_apply, Matrix.zero_apply,
      realifyMat3C, Matrix.of_apply]
    by_cases hi : i.1 % 2 = 0 <;> by_cases hj : j.1 % 2 = 0 <;>
      simp [hi, hj, hX.1, hX.2]; linarith⟩
  map_add' X Y := by apply Subtype.ext; exact realifyMat3C_add X.1 Y.1
  map_smul' c X := by apply Subtype.ext; exact realifyMat3C_smul c X.1
  map_lie' {X Y} := by
    apply Subtype.ext
    change realifyMat3C (X.1 * Y.1 - Y.1 * X.1) =
      realifyMat3C X.1 * realifyMat3C Y.1 - realifyMat3C Y.1 * realifyMat3C X.1
    rw [show X.1 * Y.1 - Y.1 * X.1 = X.1 * Y.1 + (-1 : ℝ) • (Y.1 * X.1) by
      rw [neg_smul, one_smul, sub_eq_add_neg]]
    rw [realifyMat3C_add, realifyMat3C_smul, realifyMat3C_mul, realifyMat3C_mul,
      neg_smul, one_smul, sub_eq_add_neg]

theorem su3_to_so6_injective : Function.Injective su3_to_so6 := by
  intro X Y hXY
  apply Subtype.ext; ext a b
  have hM := congrArg Subtype.val hXY
  have h00 := congrFun (congrFun hM ⟨2 * a.1, by omega⟩) ⟨2 * b.1, by omega⟩
  have h10 := congrFun (congrFun hM ⟨2 * a.1 + 1, by omega⟩) ⟨2 * b.1, by omega⟩
  have ha0 : (⟨(2 * a.1) / 2, by omega⟩ : Fin 3) = a := Fin.ext (by dsimp; omega)
  have ha1 : (⟨(2 * a.1 + 1) / 2, by omega⟩ : Fin 3) = a := Fin.ext (by dsimp; omega)
  have hb0 : (⟨(2 * b.1) / 2, by omega⟩ : Fin 3) = b := Fin.ext (by dsimp; omega)
  have hm0a : (2 * a.1) % 2 = 0 := by omega
  have hm1a : (2 * a.1 + 1) % 2 ≠ 0 := by omega
  have hm0b : (2 * b.1) % 2 = 0 := by omega
  simp only [su3_to_so6, LieHom.coe_mk, realifyMat3C, Matrix.of_apply, ha0, ha1, hb0,
    hm0a, hm1a, hm0b, ite_true, ite_false] at h00 h10
  exact Complex.ext h00 h10

/-- Weyl group order obstruction: `|W(A₂)| = 3! = 6` does not divide `|W(B₂)| = 2² · 2! = 8`
(while `|W(B₅)| = 3840`). -/
theorem weyl_A2_not_dvd_weyl_B2 :
    Nat.factorial 3 = 6 ∧
    2 ^ 2 * Nat.factorial 2 = 8 ∧
    ¬ (Nat.factorial 3 ∣ 2 ^ 2 * Nat.factorial 2) ∧
    Fintype.card WeylB5 = 3840 := by
  refine ⟨by decide, by decide, by decide, weylB5_card⟩

theorem finrank_sl5ComplexAsRealLieSubalgebra :
    Module.finrank ℝ sl5ComplexAsRealLieSubalgebra = 48 := by
  let trMap : Matrix (Fin 5) (Fin 5) ℂ →ₗ[ℝ] ℂ :=
    { toFun := Matrix.trace
      map_add' := Matrix.trace_add
      map_smul' := fun c A => by
        change Matrix.trace (c • A) = c • Matrix.trace A
        rw [Matrix.trace_smul] }
  have hker : LinearMap.ker trMap = sl5ComplexAsRealLieSubalgebra.toSubmodule := by
    ext A
    simp [trMap, sl5ComplexAsRealLieSubalgebra]
  have hsurj : LinearMap.range trMap = ⊤ := by
    rw [Submodule.eq_top_iff']
    intro z
    refine ⟨Matrix.single 0 0 z, ?_⟩
    simp [trMap, Matrix.trace, Matrix.diag, Matrix.single_apply]
  have hnd := LinearMap.finrank_range_add_finrank_ker trMap
  rw [hker, hsurj, finrank_top, Complex.finrank_real_complex, Module.finrank_matrix,
    Complex.finrank_real_complex, Fintype.card_fin] at hnd
  change 2 + Module.finrank ℝ sl5ComplexAsRealLieSubalgebra = 50 at hnd
  omega

/-- Carrier separation among real split `so(5,5)`, compact `k = so(5) ⊕ so(5)`,
noncompact `p`, complexified `sl(5,ℂ)` containing `su(3) × su(2) × u(1)`, and Clifford `Cl(5,5) ≃ M₃₂(ℝ)`. -/
theorem real_split_vs_complex_vs_clifford_carriers :
    Module.finrank ℝ so55Witt55Lie = 45 ∧
    Module.finrank ℝ compactKSubalgebra = 20 ∧
    Module.finrank ℝ noncompactPSubmodule = 25 ∧
    Module.finrank ℝ (suLieSubalgebra 3 × suLieSubalgebra 2 × ℝ) = 12 ∧
    Function.Injective su3_su2_u1_in_sl5C ∧
    Module.finrank ℝ sl5ComplexAsRealLieSubalgebra = 48 ∧
    Nonempty (InfoGeometry.Clifford.Clifford55.Cl55 ≃ₐ[ℝ] Matrix (Fin 32) (Fin 32) ℝ) ∧
    Module.finrank ℝ (Matrix (Fin 32) (Fin 32) ℝ) = 1024 ∧
    Function.Injective so55ToMat32LieHom := by
  refine ⟨witt_three_grading_finrank.1, finrank_compactKSubalgebra, finrank_noncompactPSubmodule,
    ?_, su3_su2_u1_in_sl5C_injective, finrank_sl5ComplexAsRealLieSubalgebra,
    ⟨cl55EquivMat32Bridge⟩, ?_, so55ToMat32LieHom_injective⟩
  · rw [Module.finrank_prod, Module.finrank_prod, finrank_suLieSubalgebra_3,
      finrank_suLieSubalgebra_2, Module.finrank_self]
  · rw [Module.finrank_matrix, Module.finrank_self, Fintype.card_fin]

end SixDimFaithfulAndWeyl

#print axioms su3_perfect
#print axioms su3_simple_ideal_dichotomy
#print axioms so5_ad_range_finrank_ge_three
#print axioms so5_centralizer_finrank_le_seven
#print axioms no_injective_su3_in_so5
#print axioms no_injective_su3_in_so5_prod_so5
#print axioms no_injective_su3_in_compactKSubalgebra
#print axioms su3_to_so6_injective
#print axioms weyl_A2_not_dvd_weyl_B2
#print axioms real_split_vs_complex_vs_clifford_carriers

end InfoGeometry.Synthesis.SO55RealFormSU3Obstruction
