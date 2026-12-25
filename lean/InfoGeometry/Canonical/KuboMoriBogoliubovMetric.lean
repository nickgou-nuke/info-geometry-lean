/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import InfoGeometry.Algebra.FiniteSpinAlgebra
import Mathlib.Data.Matrix.Basic
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Data.Finset.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
set_option autoImplicit false


noncomputable section

open Real Finset Matrix intervalIntegral MeasureTheory

namespace KuboMoriBogoliubov

/-- Faithful Quantum Density State ρ = diag(p₁, ..., pₙ) with strictly positive eigenvalues p_i > 0. -/
structure FaithfulDensityState (n : Type*) [Fintype n] [DecidableEq n] where
  eigenvalues : n → ℝ
  p_pos : ∀ i, 0 < eigenvalues i
  p_sum : ∑ i : n, eigenvalues i = 1

namespace FaithfulDensityState

variable {n : Type*} [Fintype n] [DecidableEq n] (rho : FaithfulDensityState n)

/-- Logarithmic Mean Weight c(p_i, p_j) for Kubo-Mori-Bogoliubov Metric.
    c(p_i, p_j) = (p_i - p_j) / (ln p_i - ln p_j) for p_i ≠ p_j, and p_i for p_i = p_j. -/
def bkmWeight (i j : n) : ℝ :=
  if rho.eigenvalues i = rho.eigenvalues j then
    rho.eigenvalues i
  else
    (rho.eigenvalues i - rho.eigenvalues j) / (Real.log (rho.eigenvalues i) - Real.log (rho.eigenvalues j))

/-- **Theorem**: BKM Weight Symmetry: c(p_i, p_j) = c(p_j, p_i). -/
theorem bkm_weight_symmetric (i j : n) :
    rho.bkmWeight i j = rho.bkmWeight j i := by
  dsimp [bkmWeight]
  by_cases h : rho.eigenvalues i = rho.eigenvalues j
  · have h_rev : rho.eigenvalues j = rho.eigenvalues i := h.symm
    rw [ite_eq_left h, ite_eq_left h_rev, h]
  · have h_rev : ¬(rho.eigenvalues j = rho.eigenvalues i) := fun h_eq => h h_eq.symm
    rw [ite_eq_right h, ite_eq_right h_rev]
    have h_num : rho.eigenvalues i - rho.eigenvalues j = - (rho.eigenvalues j - rho.eigenvalues i) := by ring
    have h_den : Real.log (rho.eigenvalues i) - Real.log (rho.eigenvalues j) = - (Real.log (rho.eigenvalues j) - Real.log (rho.eigenvalues i)) := by ring
    rw [h_num, h_den, neg_div_neg_eq]

/-- Faithfulness makes every logarithmic-mean coefficient strictly positive,
including the off-diagonal spectral coefficients. -/
theorem bkm_weight_pos (i j : n) : 0 < rho.bkmWeight i j := by
  by_cases h : rho.eigenvalues i = rho.eigenvalues j
  · dsimp [bkmWeight]
    rw [ite_eq_left h]
    exact rho.p_pos i
  · dsimp [bkmWeight]
    rw [ite_eq_right h]
    rcases lt_or_gt_of_ne h with h_lt | h_gt
    · exact div_pos_of_neg_of_neg
        (sub_neg.mpr h_lt)
        (sub_neg.mpr (Real.log_lt_log (rho.p_pos i) h_lt))
    · exact div_pos
        (sub_pos.mpr h_gt)
        (sub_pos.mpr (Real.log_lt_log (rho.p_pos j) h_gt))

/-- The BKM spectral coefficient is the exact Euclidean-strip average of the
interpolated faithful eigenvalues, including the coincident-eigenvalue case. -/
theorem bkm_weight_eq_interval_average (i j : n) :
    rho.bkmWeight i j =
      ∫ s in (0 : ℝ)..1,
        Real.exp ((1 - s) * Real.log (rho.eigenvalues i) +
          s * Real.log (rho.eigenvalues j)) := by
  let p := rho.eigenvalues i
  let q := rho.eigenvalues j
  have hp : 0 < p := rho.p_pos i
  have hq : 0 < q := rho.p_pos j
  by_cases hpq : p = q
  · rw [show rho.bkmWeight i j = p by
      simp [FaithfulDensityState.bkmWeight, p, q, hpq]]
    have hfun : (fun s : ℝ =>
        Real.exp ((1 - s) * Real.log p + s * Real.log q)) = fun _ => p := by
      funext s
      have hexp : (1 - s) * Real.log p + s * Real.log q = Real.log p := by
        rw [hpq]
        ring
      rw [hexp, Real.exp_log hp]
    rw [hfun, intervalIntegral.integral_const]
    simp
  · have hlog : Real.log p ≠ Real.log q := by
      intro heq
      exact hpq (Real.log_injOn_pos (Set.mem_Ioi.mpr hp)
        (Set.mem_Ioi.mpr hq) heq)
    have hintegrand (s : ℝ) :
        Real.exp ((1 - s) * Real.log p + s * Real.log q) =
          p * Real.exp ((Real.log q - Real.log p) * s) := by
      rw [show (1 - s) * Real.log p + s * Real.log q =
          Real.log p + (Real.log q - Real.log p) * s by ring,
        Real.exp_add, Real.exp_log hp]
    let c := Real.log q - Real.log p
    have hc : c ≠ 0 := sub_ne_zero.mpr (Ne.symm hlog)
    have hexpIntegral :
        (∫ s in (0 : ℝ)..1, Real.exp (c * s)) =
          (Real.exp c - 1) / c := by
      rw [intervalIntegral.integral_comp_mul_left (f := Real.exp) hc]
      rw [integral_exp]
      dsimp [c]
      field_simp [hc]
      simp [sub_eq_add_neg, add_comm]
    have hIntegral :
        (∫ s in (0 : ℝ)..1,
          Real.exp ((1 - s) * Real.log p + s * Real.log q)) =
          p * ((Real.exp c - 1) / c) := by
      calc
        (∫ s in (0 : ℝ)..1,
            Real.exp ((1 - s) * Real.log p + s * Real.log q)) =
            ∫ s in (0 : ℝ)..1, p * Real.exp (c * s) := by
              apply intervalIntegral.integral_congr
              intro s hs
              simpa [c] using hintegrand s
        _ = p * (∫ s in (0 : ℝ)..1, Real.exp (c * s)) := by
              rw [intervalIntegral.integral_const_mul]
        _ = p * ((Real.exp c - 1) / c) := by rw [hexpIntegral]
    have hbkm : rho.bkmWeight i j = (q - p) / c := by
      unfold FaithfulDensityState.bkmWeight
      rw [ite_eq_right hpq]
      change (p - q) / (Real.log p - Real.log q) = (q - p) / c
      have hden : Real.log p - Real.log q ≠ 0 := sub_ne_zero.mpr hlog
      rw [show c = Real.log q - Real.log p by rfl]
      field_simp [hden]
      ring
    rw [hbkm]
    change (q - p) / c =
      ∫ s in (0 : ℝ)..1,
        Real.exp ((1 - s) * Real.log p + s * Real.log q)
    rw [hIntegral]
    rw [show c = Real.log q - Real.log p by rfl, Real.exp_sub,
      Real.exp_log hq, Real.exp_log hp]
    field_simp [hc, hp.ne']

/-- Spectral KMS-strip correlation for two real observables in a faithful
diagonal state. -/
def modularStripCorrelation (A B : Matrix n n ℝ) (s : ℝ) : ℝ :=
  ∑ i : n, ∑ j : n,
    Real.exp ((1 - s) * Real.log (rho.eigenvalues i) +
      s * Real.log (rho.eigenvalues j)) * A i j * B j i

/-- The diagonal density matrix of the faithful finite state. -/
def densityMatrix : Matrix n n ℝ := Matrix.diagonal rho.eigenvalues

/-- At the lower strip edge, the spectral correlation is `Tr(ρ A B)`. -/
theorem modularStripCorrelation_zero (A B : Matrix n n ℝ) :
    rho.modularStripCorrelation A B 0 =
      Matrix.trace (rho.densityMatrix * A * B) := by
  simp [modularStripCorrelation, densityMatrix, Matrix.trace, Matrix.mul_apply,
    Matrix.diagonal_apply, Real.exp_log (rho.p_pos _)]

/-- At the upper strip edge, the spectral correlation is `Tr(ρ B A)`. -/
theorem modularStripCorrelation_one (A B : Matrix n n ℝ) :
    rho.modularStripCorrelation A B 1 =
      Matrix.trace (rho.densityMatrix * B * A) := by
  simp [modularStripCorrelation, densityMatrix, Matrix.trace, Matrix.mul_apply,
    Matrix.diagonal_apply, Real.exp_log (rho.p_pos _)]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i hi
  apply Finset.sum_congr rfl
  intro j hj
  ring

/-- The finite faithful-state strip satisfies the KMS reflection identity:
reversing the observables reflects the strip parameter about its midpoint. -/
theorem modularStripCorrelation_reflection (A B : Matrix n n ℝ) (s : ℝ) :
    rho.modularStripCorrelation A B s =
      rho.modularStripCorrelation B A (1 - s) := by
  unfold modularStripCorrelation
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j hj
  apply Finset.sum_congr rfl
  intro i hi
  have hexp :
      (1 - s) * Real.log (rho.eigenvalues i) +
          s * Real.log (rho.eigenvalues j) =
        (1 - (1 - s)) * Real.log (rho.eigenvalues j) +
          (1 - s) * Real.log (rho.eigenvalues i) := by
    rw [sub_sub_cancel, add_comm]
  rw [hexp]
  simp only [mul_left_comm, mul_comm]

/-- At the midpoint of the finite KMS strip, each spectral coefficient is
the geometric mean of the corresponding faithful eigenvalues. -/
theorem modularStripCorrelation_half (A B : Matrix n n ℝ) :
    rho.modularStripCorrelation A B (1 / 2) =
      ∑ i : n, ∑ j : n,
        Real.sqrt (rho.eigenvalues i * rho.eigenvalues j) * A i j * B j i := by
  unfold modularStripCorrelation
  apply Finset.sum_congr rfl
  intro i hi
  apply Finset.sum_congr rfl
  intro j hj
  have hmid :
      (1 - (1 / 2 : ℝ)) * Real.log (rho.eigenvalues i) +
          (1 / 2 : ℝ) * Real.log (rho.eigenvalues j) =
        Real.log (Real.sqrt (rho.eigenvalues i * rho.eigenvalues j)) := by
    rw [Real.log_sqrt (le_of_lt (mul_pos (rho.p_pos i) (rho.p_pos j)))]
    rw [Real.log_mul (ne_of_gt (rho.p_pos i)) (ne_of_gt (rho.p_pos j))]
    ring
  rw [hmid, Real.exp_log (Real.sqrt_pos.mpr
    (mul_pos (rho.p_pos i) (rho.p_pos j)))]

/-- The positive square root of the diagonal faithful density matrix. -/
def densitySqrtMatrix : Matrix n n ℝ :=
  Matrix.diagonal (fun i => Real.sqrt (rho.eigenvalues i))

/-- The midpoint of the finite KMS strip is the symmetric density-sandwich
pairing `Tr(ρ^(1/2) A ρ^(1/2) B)`. -/
theorem modularStripCorrelation_half_eq_density_sandwich
    (A B : Matrix n n ℝ) :
    rho.modularStripCorrelation A B (1 / 2) =
      Matrix.trace (rho.densitySqrtMatrix * A * rho.densitySqrtMatrix * B) := by
  rw [rho.modularStripCorrelation_half]
  simp [densitySqrtMatrix, Matrix.trace, Matrix.diagonal,
    Matrix.mul_apply]
  apply Finset.sum_congr rfl
  intro i hi
  apply Finset.sum_congr rfl
  intro j hj
  rw [Real.sqrt_mul (le_of_lt (rho.p_pos i))]
  ring

/-- Integrating the finite spectral KMS-strip correlation gives the BKM
pairing with the corresponding ordered matrix entries. -/
theorem modularStripCorrelation_interval_integral (A B : Matrix n n ℝ) :
    (∫ s in (0 : ℝ)..1, rho.modularStripCorrelation A B s) =
      ∑ i : n, ∑ j : n, A i j * B j i * rho.bkmWeight i j := by
  have hterm (i j : n) : IntervalIntegrable
      (fun s : ℝ => Real.exp ((1 - s) * Real.log (rho.eigenvalues i) +
        s * Real.log (rho.eigenvalues j)) * A i j * B j i) volume 0 1 := by
    have hc : Continuous (fun s : ℝ =>
        Real.exp ((1 - s) * Real.log (rho.eigenvalues i) +
          s * Real.log (rho.eigenvalues j)) * A i j * B j i) := by fun_prop
    exact hc.continuousOn.intervalIntegrable
  have hinner (i : n) : IntervalIntegrable
      (fun s : ℝ => ∑ j : n,
        Real.exp ((1 - s) * Real.log (rho.eigenvalues i) +
          s * Real.log (rho.eigenvalues j)) * A i j * B j i) volume 0 1 := by
    have hc : Continuous (fun s : ℝ => ∑ j : n,
        Real.exp ((1 - s) * Real.log (rho.eigenvalues i) +
          s * Real.log (rho.eigenvalues j)) * A i j * B j i) := by fun_prop
    exact hc.continuousOn.intervalIntegrable
  unfold modularStripCorrelation
  rw [intervalIntegral.integral_finsetSum (μ := volume) (a := 0) (b := 1)
    (s := Finset.univ) (fun i hi => hinner i)]
  apply Finset.sum_congr rfl
  intro i hi
  rw [intervalIntegral.integral_finsetSum (μ := volume) (a := 0) (b := 1)
    (s := Finset.univ) (fun j hj => hterm i j)]
  rw [Finset.sum_congr rfl]
  intro j hj
  calc
    (∫ s in (0 : ℝ)..1,
        Real.exp ((1 - s) * Real.log (rho.eigenvalues i) +
          s * Real.log (rho.eigenvalues j)) * A i j * B j i) =
        (A i j * B j i) *
          ∫ s in (0 : ℝ)..1,
            Real.exp ((1 - s) * Real.log (rho.eigenvalues i) +
              s * Real.log (rho.eigenvalues j)) := by
      rw [show (fun s : ℝ =>
          Real.exp ((1 - s) * Real.log (rho.eigenvalues i) +
            s * Real.log (rho.eigenvalues j)) * A i j * B j i) =
          fun s => (A i j * B j i) *
            Real.exp ((1 - s) * Real.log (rho.eigenvalues i) +
              s * Real.log (rho.eigenvalues j)) by
            funext s
            ring]
      rw [intervalIntegral.integral_const_mul]
    _ = A i j * B j i * rho.bkmWeight i j := by
      rw [← rho.bkm_weight_eq_interval_average i j]

/-- Genuine Kubo-Mori-Bogoliubov (BKM) Inner Product on Matrix Operators:
    <A, B>_{BKM, ρ} = ∑_{i, j} A_ji * B_ji * c(p_i, p_j). -/
def bkmInnerProduct (A B : Matrix n n ℝ) : ℝ :=
  ∑ i : n, ∑ j : n, A j i * B j i * rho.bkmWeight i j

/-- The finite KMS-strip average and the full-matrix BKM pairing agree for
arbitrary real observables when the first strip observable is transposed. The
transpose matches the repository's entry-order convention in `bkmInnerProduct`;
no symmetry or commutation hypothesis on either observable is needed. -/
theorem modularStripCorrelation_transpose_eq_bkmInnerProduct
    (A B : Matrix n n ℝ) :
    (∫ s in (0 : ℝ)..1, rho.modularStripCorrelation A.transpose B s) =
      rho.bkmInnerProduct A B := by
  rw [rho.modularStripCorrelation_interval_integral]
  unfold bkmInnerProduct
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  simp only [Matrix.transpose_apply]

/-- For a symmetric first observable, the spectral strip average is the
repository's BKM pairing convention. -/
theorem modularStripCorrelation_eq_bkmInnerProduct
    (A B : Matrix n n ℝ) (hA : Aᵀ = A) :
    (∫ s in (0 : ℝ)..1, rho.modularStripCorrelation A B s) =
      rho.bkmInnerProduct A B := by
  simpa [hA] using rho.modularStripCorrelation_transpose_eq_bkmInnerProduct A B

/-- **Theorem**: Genuine BKM Metric Symmetry: <A, B>_{BKM, ρ} = <B, A>_{BKM, ρ}. -/
theorem bkm_metric_symmetry (A B : Matrix n n ℝ) :
    rho.bkmInnerProduct A B = rho.bkmInnerProduct B A := by
  dsimp [bkmInnerProduct]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  rw [rho.bkm_weight_symmetric i j]
  calc
    A j i * B j i * rho.bkmWeight j i =
        (A j i * B j i) * rho.bkmWeight j i := by rw [mul_assoc]
    _ = (B j i * A j i) * rho.bkmWeight j i := by rw [mul_comm (A j i) (B j i)]
    _ = B j i * A j i * rho.bkmWeight j i := by rw [mul_assoc]

/-- The BKM quadratic form is nonnegative on every real matrix observable. -/
theorem bkm_metric_pos_semidef (A : Matrix n n ℝ) :
    0 ≤ rho.bkmInnerProduct A A := by
  dsimp [bkmInnerProduct]
  apply Finset.sum_nonneg
  intro i _
  apply Finset.sum_nonneg
  intro j _
  have h_sq : 0 ≤ (A j i) ^ 2 := sq_nonneg (A j i)
  have h_prod : A j i * A j i * rho.bkmWeight i j = (A j i) ^ 2 * rho.bkmWeight i j := by ring
  rw [h_prod]
  exact mul_nonneg h_sq (le_of_lt (rho.bkm_weight_pos i j))

/-- Strict positive definiteness of the faithful-state BKM form on all matrix
observables: zero quadratic form forces every matrix entry to vanish. -/
theorem bkm_metric_pos_def (A : Matrix n n ℝ) :
    rho.bkmInnerProduct A A = 0 ↔ A = 0 := by
  constructor
  · intro hzero
    by_contra hA
    have h_entry : ∃ i j, A j i ≠ 0 := by
      by_contra h
      push Not at h
      apply hA
      ext i j
      exact h j i
    obtain ⟨i₀, j₀, h_entry⟩ := h_entry
    have h_inner_nonneg (i : n) :
        0 ≤ ∑ j, A j i * A j i * rho.bkmWeight i j := by
      apply Finset.sum_nonneg
      intro j _
      have h_prod : A j i * A j i * rho.bkmWeight i j =
          (A j i) ^ 2 * rho.bkmWeight i j := by ring
      rw [h_prod]
      exact mul_nonneg (sq_nonneg _) (le_of_lt (rho.bkm_weight_pos i j))
    have h_inner_pos :
        0 < ∑ j, A j i₀ * A j i₀ * rho.bkmWeight i₀ j := by
      apply Finset.sum_pos'
      · intro j _
        have h_prod : A j i₀ * A j i₀ * rho.bkmWeight i₀ j =
            (A j i₀) ^ 2 * rho.bkmWeight i₀ j := by ring
        rw [h_prod]
        exact mul_nonneg (sq_nonneg _) (le_of_lt (rho.bkm_weight_pos i₀ j))
      · have h_prod : A j₀ i₀ * A j₀ i₀ * rho.bkmWeight i₀ j₀ =
            (A j₀ i₀) ^ 2 * rho.bkmWeight i₀ j₀ := by ring
        refine ⟨j₀, Finset.mem_univ _, ?_⟩
        rw [h_prod]
        exact mul_pos (sq_pos_of_ne_zero h_entry) (rho.bkm_weight_pos i₀ j₀)
    have h_total_pos :
        0 < ∑ i, ∑ j, A j i * A j i * rho.bkmWeight i j := by
      apply Finset.sum_pos'
      · intro i _
        exact h_inner_nonneg i
      · exact ⟨i₀, Finset.mem_univ _, h_inner_pos⟩
    dsimp [bkmInnerProduct] at hzero
    exact (ne_of_gt h_total_pos) hzero
  · rintro rfl
    simp [bkmInnerProduct]

end FaithfulDensityState

section FaithfulDensityInhabitant
set_option autoImplicit false

/-- Pure faithful density witness on the single state `Unit`. -/
instance : Inhabited (FaithfulDensityState Unit) where
  default :=
    { eigenvalues _ := 1
      p_pos _ := one_pos
      p_sum := by simp }

end FaithfulDensityInhabitant

end KuboMoriBogoliubov
