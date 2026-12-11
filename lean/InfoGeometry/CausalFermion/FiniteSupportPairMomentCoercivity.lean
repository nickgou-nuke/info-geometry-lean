/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import InfoGeometry.CausalFermion.FiniteTraceConstrainedMeasureMinimizer
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Basic.Complex.BigOperators

set_option autoImplicit false

noncomputable section

/-!
# Finite-support coercivity from the pair-spectral moment

For a finite family of admissible Hermitian matrices with nonnegative source
weights, the squared weighted realified Frobenius moment is bounded by the
finite CFS pair-spectral moment, with the explicit ambient real coordinate
dimension `2*d^2`. The proof realifies matrix entries, identifies coordinate
inner products with the real part of the ordered trace pairing, and uses the
pointwise characteristic-root bound from
`FiniteTraceConstrainedMeasureMinimizer`.

This is a finite-support estimate. It does not prove tightness or existence of
a minimizer over the full admissible-operator subtype.
-/

namespace InfoGeometry.CausalFermion

open scoped BigOperators

variable {n d : ℕ}

def matrixEntryRealCoordinate (A : Matrix (Fin d) (Fin d) ℂ)
    (k : (Fin d × Fin d) × Bool) : ℝ :=
  let z := A k.1.1 k.1.2
  if k.2 then z.im else z.re

theorem matrixEntryRealCoordinate_dot_eq_trace_re
    (A B : Matrix (Fin d) (Fin d) ℂ) (hB : B.IsHermitian) :
    (∑ k : (Fin d × Fin d) × Bool,
      matrixEntryRealCoordinate A k * matrixEntryRealCoordinate B k) =
      (Matrix.trace (A * B)).re := by
  classical
  have hentry (i j : Fin d) : B j i = star (B i j) := by
    exact (hB.apply j i).symm
  have hcoord :
      (∑ k : (Fin d × Fin d) × Bool,
        matrixEntryRealCoordinate A k * matrixEntryRealCoordinate B k) =
        Finset.univ.sum (fun i : Fin d => Finset.univ.sum (fun j : Fin d =>
          (A i j).re * (B i j).re + (A i j).im * (B i j).im)) := by
    simp only [Fintype.sum_prod_type, Fintype.sum_bool,
      matrixEntryRealCoordinate]
    refine Finset.sum_congr rfl fun i _ => ?_
    refine Finset.sum_congr rfl fun j _ => ?_
    simp
    ring
  have hmul (z w : ℂ) :
      (z * star w).re = z.re * w.re + z.im * w.im := by
    simp [Complex.mul_re, Complex.conj_re, Complex.conj_im]
  rw [hcoord]
  calc
    Finset.univ.sum (fun i : Fin d => Finset.univ.sum (fun j : Fin d =>
        (A i j).re * (B i j).re + (A i j).im * (B i j).im)) =
      Finset.univ.sum (fun i : Fin d => Finset.univ.sum (fun j : Fin d =>
        (A i j * star (B i j)).re)) := by
        refine Finset.sum_congr rfl fun i _ => ?_
        refine Finset.sum_congr rfl fun j _ => ?_
        exact (hmul (A i j) (B i j)).symm
    _ = Finset.univ.sum (fun i : Fin d => Finset.univ.sum (fun j : Fin d =>
        (A i j * B j i).re)) := by
        refine Finset.sum_congr rfl fun i _ => ?_
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [hentry i j]
    _ = (Matrix.trace (A * B)).re := by
        simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply,
          Complex.re_sum]

def finiteWeightedGramMatrix {α ι : Type*} [Fintype α]
    (w : α → ℝ) (v : α → ι → ℝ) (i j : ι) : ℝ :=
  ∑ a, w a * v a i * v a j

theorem weightedSecondMoment_sq_le_card_mul_gramFrobeniusSq
    {α ι : Type*} [Fintype α] [Fintype ι] [DecidableEq ι]
    (w : α → ℝ) (v : α → ι → ℝ) :
    (∑ a, w a * ∑ i, (v a i) ^ 2) ^ 2 ≤
      (Fintype.card ι : ℝ) *
        ∑ i, ∑ j, (finiteWeightedGramMatrix w v i j) ^ 2 := by
  classical
  let C : ι → ι → ℝ := finiteWeightedGramMatrix w v
  have hmoment : (∑ a, w a * ∑ i, (v a i) ^ 2) = ∑ i, C i i := by
    calc
      (∑ a, w a * ∑ i, (v a i) ^ 2) =
          ∑ a, ∑ i, w a * (v a i) ^ 2 := by
        apply Finset.sum_congr rfl
        intro a ha
        rw [Finset.mul_sum]
      _ = ∑ i, ∑ a, w a * (v a i) ^ 2 := Finset.sum_comm
      _ = ∑ i, C i i := by
        apply Finset.sum_congr rfl
        intro i hi
        apply Finset.sum_congr rfl
        intro a ha
        ring
  have hdiag : (∑ i, C i i ^ 2) ≤ ∑ i, ∑ j, C i j ^ 2 := by
    apply Finset.sum_le_sum
    intro i hi
    exact Finset.single_le_sum (fun j hj => sq_nonneg (C i j))
      (Finset.mem_univ i)
  calc
    (∑ a, w a * ∑ i, (v a i) ^ 2) ^ 2 = (∑ i, C i i) ^ 2 := by
      rw [hmoment]
    _ ≤ (Fintype.card ι : ℝ) * ∑ i, C i i ^ 2 := by
      simpa using
        (sq_sum_le_card_mul_sum_sq (s := (Finset.univ : Finset ι))
          (f := fun i => C i i))
    _ ≤ (Fintype.card ι : ℝ) * ∑ i, ∑ j, C i j ^ 2 := by
      exact mul_le_mul_of_nonneg_left hdiag (Nat.cast_nonneg _)

theorem gramMatrix_frobeniusSq_eq_pairwise_dotSq
    {α ι : Type*} [Fintype α] [Fintype ι] [DecidableEq ι]
    (w : α → ℝ) (v : α → ι → ℝ) :
    (∑ i, ∑ j, (finiteWeightedGramMatrix w v i j) ^ 2) =
      ∑ a, ∑ b, (w a * w b) * (∑ i, v a i * v b i) ^ 2 := by
  classical
  unfold finiteWeightedGramMatrix
  calc
    (∑ i, ∑ j, (∑ a, w a * v a i * v a j) ^ 2) =
        ∑ i, ∑ j, ∑ a, ∑ b,
          (w a * v a i * v a j) * (w b * v b i * v b j) := by
      apply Finset.sum_congr rfl
      intro i hi
      apply Finset.sum_congr rfl
      intro j hj
      rw [pow_two, Finset.sum_mul]
      simp only [Finset.mul_sum]
    _ = ∑ i, ∑ a, ∑ j, ∑ b,
          (w a * v a i * v a j) * (w b * v b i * v b j) := by
      apply Finset.sum_congr rfl
      intro i hi
      exact Finset.sum_comm
    _ = ∑ a, ∑ i, ∑ j, ∑ b,
          (w a * v a i * v a j) * (w b * v b i * v b j) := by
      exact Finset.sum_comm
    _ = ∑ a, ∑ i, ∑ b, ∑ j,
          (w a * v a i * v a j) * (w b * v b i * v b j) := by
      apply Finset.sum_congr rfl
      intro a ha
      apply Finset.sum_congr rfl
      intro i hi
      exact Finset.sum_comm
    _ = ∑ a, ∑ b, ∑ i, ∑ j,
          (w a * v a i * v a j) * (w b * v b i * v b j) := by
      apply Finset.sum_congr rfl
      intro a ha
      exact Finset.sum_comm
    _ = ∑ a, ∑ b,
          (w a * w b) * (∑ i, v a i * v b i) ^ 2 := by
      apply Finset.sum_congr rfl
      intro a ha
      apply Finset.sum_congr rfl
      intro b hb
      calc
        (∑ i, ∑ j,
          (w a * v a i * v a j) * (w b * v b i * v b j)) =
            ∑ i, ∑ j,
              (w a * w b) * ((v a i * v b i) * (v a j * v b j)) := by
          apply Finset.sum_congr rfl
          intro i hi
          apply Finset.sum_congr rfl
          intro j hj
          ring
        _ = (w a * w b) * (∑ i, v a i * v b i) ^ 2 := by
          simp_rw [← Finset.mul_sum]
          rw [← Finset.sum_mul, pow_two]

def finiteCFSOperatorRealCoordinates (A : FiniteCFSOperator n d) :
    (Fin d × Fin d) × Bool → ℝ :=
  matrixEntryRealCoordinate A.1

noncomputable def finiteCFSOperatorRealifiedFrobeniusSq
    (A : FiniteCFSOperator n d) : ℝ :=
  ∑ k : (Fin d × Fin d) × Bool,
    (finiteCFSOperatorRealCoordinates A k) ^ 2

theorem finiteCFSOperatorRealifiedFrobeniusSq_nonneg
    (A : FiniteCFSOperator n d) :
    0 ≤ finiteCFSOperatorRealifiedFrobeniusSq A := by
  unfold finiteCFSOperatorRealifiedFrobeniusSq
  exact Finset.sum_nonneg fun k _ => sq_nonneg _

theorem finiteCFSOperatorCoordinateDot_sq_le_pairSpectralWeight_sq
    (A B : FiniteCFSOperator n d) :
    (∑ k : (Fin d × Fin d) × Bool,
      finiteCFSOperatorRealCoordinates A k *
        finiteCFSOperatorRealCoordinates B k) ^ 2 ≤
      (finiteCFSOperatorPairSpectralWeight A B) ^ 2 := by
  obtain ⟨hA, _, _⟩ := A.2
  obtain ⟨hB, _, _⟩ := B.2
  change (∑ k : (Fin d × Fin d) × Bool,
      matrixEntryRealCoordinate A.1 k * matrixEntryRealCoordinate B.1 k) ^ 2 ≤ _
  rw [matrixEntryRealCoordinate_dot_eq_trace_re A.1 B.1 hB]
  have hre :
      ((Matrix.trace (A.1 * B.1)).re) ^ 2 ≤
        ‖Matrix.trace (A.1 * B.1)‖ ^ 2 := by
    have h := Complex.re_sq_le_normSq (Matrix.trace (A.1 * B.1))
    rw [Complex.normSq_eq_norm_sq] at h
    simpa [pow_two] using h
  exact le_trans hre
    (trace_mul_norm_sq_le_finiteCFSOperatorPairSpectralWeight_sq A B)

theorem finiteCFSFiniteSupportRealifiedFrobeniusMoment_sq_le_pairSpectralMoment
    {M : Type*} [Fintype M]
    (sites : M → FiniteCFSOperator n d) (w : M → ℝ)
    (hw : ∀ x, 0 ≤ w x) :
    (∑ x : M, w x *
        finiteCFSOperatorRealifiedFrobeniusSq (sites x)) ^ 2 ≤
      (2 * (d : ℝ) ^ 2) *
        finiteCFSFiniteSupportPairSpectralMoment sites w := by
  classical
  let K := (Fin d × Fin d) × Bool
  let v : M → K → ℝ := fun x => finiteCFSOperatorRealCoordinates (sites x)
  have hcov := weightedSecondMoment_sq_le_card_mul_gramFrobeniusSq
    (w := w) (v := v)
  have hcovEq := gramMatrix_frobeniusSq_eq_pairwise_dotSq
    (w := w) (v := v)
  have hpairs :
      (∑ x : M, ∑ y : M,
        (w x * w y) *
          (∑ k : K, v x k * v y k) ^ 2) ≤
        finiteCFSFiniteSupportPairSpectralMoment sites w := by
    unfold finiteCFSFiniteSupportPairSpectralMoment
    apply Finset.sum_le_sum
    intro x hx
    apply Finset.sum_le_sum
    intro y hy
    exact mul_le_mul_of_nonneg_left
      (finiteCFSOperatorCoordinateDot_sq_le_pairSpectralWeight_sq
        (sites x) (sites y))
      (mul_nonneg (hw x) (hw y))
  have hcard :
      (Fintype.card K : ℝ) = 2 * (d : ℝ) ^ 2 := by
    simp [K, Fintype.card_prod, Fintype.card_fin, pow_two]
    ring
  calc
    (∑ x : M, w x *
        finiteCFSOperatorRealifiedFrobeniusSq (sites x)) ^ 2 =
      (∑ x : M, w x * ∑ k : K, (v x k) ^ 2) ^ 2 := by
        rfl
    _ ≤ (Fintype.card K : ℝ) *
        (∑ k : K, ∑ l : K,
          (finiteWeightedGramMatrix w v k l) ^ 2) := hcov
    _ = (Fintype.card K : ℝ) *
        (∑ x : M, ∑ y : M,
          (w x * w y) * (∑ k : K, v x k * v y k) ^ 2) := by
        rw [hcovEq]
    _ ≤ (Fintype.card K : ℝ) *
        finiteCFSFiniteSupportPairSpectralMoment sites w := by
        exact mul_le_mul_of_nonneg_left hpairs (Nat.cast_nonneg _)
    _ = (2 * (d : ℝ) ^ 2) *
        finiteCFSFiniteSupportPairSpectralMoment sites w := by
        rw [hcard]

/-- Source weight lying outside a realified-Frobenius ball. This is a finite
empirical tail, not a measure-theoretic tightness predicate. -/
noncomputable def finiteCFSFiniteSupportFrobeniusTail
    {M : Type*} [Fintype M]
    (sites : M → FiniteCFSOperator n d) (w : M → ℝ) (R : ℝ) : ℝ :=
  ∑ x : M,
    if R ^ 2 < finiteCFSOperatorRealifiedFrobeniusSq (sites x)
    then w x else 0

/-- A pair-spectral moment bound gives an explicit Markov tail bound for every
finite source family. The constant `2*d^2` is the real coordinate dimension.
This estimate is a finite-support precursor to tightness; no limit of measures
is asserted here. -/
theorem finiteCFSFiniteSupportFrobeniusTail_le_sqrt_pairMoment
    {M : Type*} [Fintype M]
    (sites : M → FiniteCFSOperator n d) (w : M → ℝ) (R bound : ℝ)
    (hw : ∀ x, 0 ≤ w x)
    (hbound : finiteCFSFiniteSupportPairSpectralMoment sites w ≤ bound)
    (hR : 0 < R) :
    finiteCFSFiniteSupportFrobeniusTail sites w R ≤
      Real.sqrt ((2 * (d : ℝ) ^ 2) * bound) / R ^ 2 := by
  let moment : ℝ :=
    ∑ x : M, w x * finiteCFSOperatorRealifiedFrobeniusSq (sites x)
  have hmoment_nonneg : 0 ≤ moment := by
    dsimp [moment]
    apply Finset.sum_nonneg
    intro x hx
    exact mul_nonneg (hw x)
      (finiteCFSOperatorRealifiedFrobeniusSq_nonneg (sites x))
  have hpair_nonneg :
      0 ≤ finiteCFSFiniteSupportPairSpectralMoment sites w :=
    finiteCFSFiniteSupportPairSpectralMoment_nonneg sites w hw
  have hbound_nonneg : 0 ≤ bound := le_trans hpair_nonneg hbound
  have hdim_nonneg : 0 ≤ (2 * (d : ℝ) ^ 2) := by positivity
  have hmoment_sq :=
    finiteCFSFiniteSupportRealifiedFrobeniusMoment_sq_le_pairSpectralMoment
      sites w hw
  have hmoment_sq_bound : moment ^ 2 ≤ (2 * (d : ℝ) ^ 2) * bound := by
    exact le_trans hmoment_sq
      (mul_le_mul_of_nonneg_left hbound hdim_nonneg)
  have hroot_sq :
      (Real.sqrt ((2 * (d : ℝ) ^ 2) * bound)) ^ 2 =
        (2 * (d : ℝ) ^ 2) * bound :=
    Real.sq_sqrt (mul_nonneg hdim_nonneg hbound_nonneg)
  have hmoment_bound :
      moment ≤ Real.sqrt ((2 * (d : ℝ) ^ 2) * bound) := by
    nlinarith [hmoment_nonneg, Real.sqrt_nonneg
      ((2 * (d : ℝ) ^ 2) * bound), hmoment_sq_bound, hroot_sq]
  have hR2 : 0 < R ^ 2 := sq_pos_of_pos hR
  have htailMoment :
      R ^ 2 * finiteCFSFiniteSupportFrobeniusTail sites w R ≤ moment := by
    dsimp [moment, finiteCFSFiniteSupportFrobeniusTail]
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro x hx
    by_cases h : R ^ 2 < finiteCFSOperatorRealifiedFrobeniusSq (sites x)
    · simp [h]
      calc
        R ^ 2 * w x = w x * R ^ 2 := mul_comm _ _
        _ ≤ w x * finiteCFSOperatorRealifiedFrobeniusSq (sites x) :=
          mul_le_mul_of_nonneg_left (le_of_lt h) (hw x)
    · simp [h]
      exact mul_nonneg (hw x)
        (finiteCFSOperatorRealifiedFrobeniusSq_nonneg (sites x))
  have htail_le_moment_div :
      finiteCFSFiniteSupportFrobeniusTail sites w R ≤ moment / R ^ 2 :=
    (le_div_iff₀ hR2).2 (by
      calc
        finiteCFSFiniteSupportFrobeniusTail sites w R * R ^ 2 =
            R ^ 2 * finiteCFSFiniteSupportFrobeniusTail sites w R :=
              mul_comm _ _
        _ ≤ moment := htailMoment)
  exact le_trans htail_le_moment_div
    (div_le_div_of_nonneg_right hmoment_bound hR2.le)

end InfoGeometry.CausalFermion
