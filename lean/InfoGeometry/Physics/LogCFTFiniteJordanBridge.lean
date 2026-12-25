/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/

import InfoGeometry.Physics.LogCFT
import InfoGeometry.Algebra.FiniteSpinAlgebra
import InfoGeometry.Clifford.LogCftMonodromy
import InfoGeometry.Clifford.DiscreteMoebiusGroup
import InfoGeometry.LogJordanKreinCore
import InfoGeometry.Physics.LogCFTJordanShear
import Mathlib.Tactic

/-!
# Finite logarithmic-CFT Jordan and unipotent-flow identities

This is the finite-dimensional algebraic bridge for a logarithmic partner.
It reuses `InfoGeometry.Physics.LogCFT` and records only identities of the
explicit two-dimensional matrix block.  No scaling-limit or continuum CFT
statement is asserted.
-/

namespace InfoGeometry.Physics

variable {R : Type*} [Ring R]

/-- The physics `L0` owner and the Clifford logarithmic-cell owner are the
same finite matrix carrier. -/
theorem L0_eq_virasoroL0Cell (h : R) :
    L0 h = InfoGeometry.Clifford.LogCftMonodromy.virasoroL0Cell h := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [L0, N_log,
      InfoGeometry.Clifford.LogCftMonodromy.virasoroL0Cell,
      InfoGeometry.Clifford.LogCftMonodromy.upperJordan,
      Matrix.add_apply, Matrix.smul_apply]

/-- The nilpotent part of `L0` is recovered by subtracting its scalar weight. -/
theorem L0_sub_scalar_eq_N_log (h : R) :
    L0 h - h • (1 : Matrix (Fin 2) (Fin 2) R) = N_log := by
  simp [L0, sub_eq_add_neg, add_assoc]

/-- The centered finite scaling operator has square-zero deviation. -/
theorem L0_centered_sq_zero (h : R) :
    (L0 h - h • (1 : Matrix (Fin 2) (Fin 2) R)) ^ 2 = 0 := by
  rw [L0_sub_scalar_eq_N_log]
  simpa [pow_two] using N_log_sq_zero (R := R)

/-! A repeated characteristic root gives a square-zero centered matrix in
dimension two.  The hypotheses are stated as trace and determinant identities;
no spectral or physical interpretation is built into them. -/

/-- The standard nilpotent part of a size-two Jordan block. -/
def jordanNilpotent2 {K : Type*} [Zero K] [One K] : Matrix (Fin 2) (Fin 2) K :=
  !![0, 1; 0, 0]

/-- Trace `2λ` and determinant `λ²` force the deviation from `λ I` to square to zero. -/
theorem repeatedRoot_centered_sq_zero {K : Type*} [CommRing K]
    (M : Matrix (Fin 2) (Fin 2) K) (lam : K)
    (htrace : M.trace = lam + lam) (hdet : M.det = lam * lam) :
    (M - lam • (1 : Matrix (Fin 2) (Fin 2) K)) ^ 2 = 0 := by
  let a := M 0 0
  let b := M 0 1
  let c := M 1 0
  let d := M 1 1
  have htr : a + d = lam + lam := by
    simpa [a, d, Matrix.trace, Fin.sum_univ_two] using htrace
  have hdet' : a * d - b * c = lam * lam := by
    simpa [a, b, c, d, Matrix.det_fin_two] using hdet
  have h00 : (a - lam) * (a - lam) + b * c = 0 := by
    linear_combination a * htr - hdet'
  have h01 : (a - lam) * b + b * (d - lam) = 0 := by
    linear_combination b * htr
  have h10 : c * (a - lam) + (d - lam) * c = 0 := by
    linear_combination c * htr
  have h11 : c * b + (d - lam) * (d - lam) = 0 := by
    linear_combination d * htr - hdet'
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [pow_two, Matrix.mul_apply, Fin.sum_univ_two, Matrix.sub_apply,
      Matrix.smul_apply, Matrix.one_apply, a, b, c, d, h00, h01, h10, h11]

/-- A nonzero square-zero `2 × 2` matrix has an explicit Jordan basis.  The
columns of `P` are `N e_j` and `e_j`; `det P ≠ 0` certifies that this is a basis. -/
theorem squareZero_fin2_has_jordan_basis {K : Type*} [Field K]
    (N : Matrix (Fin 2) (Fin 2) K) (hN : N ^ 2 = 0) (hNne : N ≠ 0) :
    ∃ P : Matrix (Fin 2) (Fin 2) K,
      P.det ≠ 0 ∧ N * P = P * jordanNilpotent2 := by
  let a := N 0 0
  let b := N 0 1
  let c := N 1 0
  let d := N 1 1
  have h00 : a * a + b * c = 0 := by
    have h := congrArg (fun Q : Matrix (Fin 2) (Fin 2) K => Q 0 0) hN
    simpa [a, b, c, pow_two, Matrix.mul_apply, Fin.sum_univ_two] using h
  have h01 : a * b + b * d = 0 := by
    have h := congrArg (fun Q : Matrix (Fin 2) (Fin 2) K => Q 0 1) hN
    simpa [a, b, d, pow_two, Matrix.mul_apply, Fin.sum_univ_two] using h
  have h10 : c * a + d * c = 0 := by
    have h := congrArg (fun Q : Matrix (Fin 2) (Fin 2) K => Q 1 0) hN
    simpa [a, c, d, pow_two, Matrix.mul_apply, Fin.sum_univ_two] using h
  have h11 : c * b + d * d = 0 := by
    have h := congrArg (fun Q : Matrix (Fin 2) (Fin 2) K => Q 1 1) hN
    simpa [b, c, d, pow_two, Matrix.mul_apply, Fin.sum_univ_two] using h
  have hbc : b ≠ 0 ∨ c ≠ 0 := by
    by_contra h
    push Not at h
    have ha2 : a * a = 0 := by simpa [h.1, h.2] using h00
    have hd2 : d * d = 0 := by simpa [h.1, h.2] using h11
    have ha : a = 0 := mul_self_eq_zero.mp ha2
    have hd : d = 0 := mul_self_eq_zero.mp hd2
    apply hNne
    ext i j
    fin_cases i <;> fin_cases j <;> simp [a, b, c, d, ha, hd, h.1, h.2]
  rcases hbc with hb | hc
  · let P : Matrix (Fin 2) (Fin 2) K := !![b, 0; d, 1]
    refine ⟨P, ?_, ?_⟩
    · rw [Matrix.det_fin_two]
      simpa [P] using hb
    · ext i j
      fin_cases i <;> fin_cases j <;>
        simp [P, jordanNilpotent2, Matrix.mul_apply, Fin.sum_univ_two,
          a, b, c, d, h01, h11]
  · let P : Matrix (Fin 2) (Fin 2) K := !![a, 1; c, 0]
    refine ⟨P, ?_, ?_⟩
    · rw [Matrix.det_fin_two]
      simpa [P] using (neg_ne_zero.mpr hc)
    · ext i j
      fin_cases i <;> fin_cases j <;>
        simp [P, jordanNilpotent2, Matrix.mul_apply, Fin.sum_univ_two,
          a, b, c, d, h00, h10]

/-- A non-scalar `2 × 2` matrix with a repeated characteristic root is
similar, by an explicitly invertible basis matrix, to the size-two Jordan
nilpotent after subtracting the repeated root. -/
theorem repeatedRoot_nonScalar_has_jordan_basis {K : Type*} [Field K]
    (M : Matrix (Fin 2) (Fin 2) K) (lam : K)
    (htrace : M.trace = lam + lam) (hdet : M.det = lam * lam)
    (hscalar : M ≠ lam • (1 : Matrix (Fin 2) (Fin 2) K)) :
    ∃ P : Matrix (Fin 2) (Fin 2) K,
      P.det ≠ 0 ∧
      (M - lam • (1 : Matrix (Fin 2) (Fin 2) K)) * P = P * jordanNilpotent2 := by
  have hN2 := repeatedRoot_centered_sq_zero M lam htrace hdet
  have hNne : M - lam • (1 : Matrix (Fin 2) (Fin 2) K) ≠ 0 := by
    intro h
    apply hscalar
    exact sub_eq_zero.mp h
  exact squareZero_fin2_has_jordan_basis
    (M - lam • (1 : Matrix (Fin 2) (Fin 2) K)) hN2 hNne

/-- The finite logarithmic flow generated by the Jordan nilpotent. -/
def logCFTUnipotentFlow (t : R) : Matrix (Fin 2) (Fin 2) R :=
  (1 : Matrix (Fin 2) (Fin 2) R) + t • N_log

/-! The complex analytic owner and this finite flow owner have the same
explicit rank-two carrier. -/
theorem complex_logCFTUnipotentFlow_eq_jordanShear (t : ℂ) :
    logCFTUnipotentFlow t =
      InfoGeometry.Physics.LogCFTJordanShear.unipotentShear t := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [logCFTUnipotentFlow,
      InfoGeometry.Physics.LogCFTJordanShear.unipotentShear,
      N_log, InfoGeometry.Physics.LogCFTJordanShear.nilpotentN,
      Matrix.add_apply]

theorem complex_logCFTUnipotentFlow_eq_exp (t : ℂ) :
    logCFTUnipotentFlow t =
      NormedSpace.exp (t • N_log) := by
  have hN : N_log =
      InfoGeometry.Physics.LogCFTJordanShear.nilpotentN := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [N_log, InfoGeometry.Physics.LogCFTJordanShear.nilpotentN]
  rw [hN, InfoGeometry.Physics.LogCFTJordanShear.exp_scaledNilpotent]
  exact complex_logCFTUnipotentFlow_eq_jordanShear t

theorem logCFTUnipotentFlow_zero :
    logCFTUnipotentFlow (0 : R) = 1 := by
  simp [logCFTUnipotentFlow]

theorem logCFTUnipotentFlow_add (s t : R) :
    logCFTUnipotentFlow (s + t) =
      logCFTUnipotentFlow s * logCFTUnipotentFlow t := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [logCFTUnipotentFlow, N_log, Matrix.mul_apply,
      Fin.sum_univ_two]
  abel

theorem logCFTUnipotentFlow_inverse (t : R) :
    logCFTUnipotentFlow t * logCFTUnipotentFlow (-t) = 1 := by
  have h := logCFTUnipotentFlow_add t (-t)
  simpa [logCFTUnipotentFlow_zero, neg_smul] using h.symm

theorem logCFTUnipotentFlow_pow (t : R) (n : ℕ) :
    logCFTUnipotentFlow t ^ n = logCFTUnipotentFlow (n • t) := by
  induction n with
  | zero =>
      simp [logCFTUnipotentFlow_zero]
  | succ n ih =>
      rw [pow_succ, ih, ← logCFTUnipotentFlow_add, succ_nsmul]

theorem logCFTUnipotentFlow_apply (t : R) :
    logCFTUnipotentFlow t = !![1, t; 0, 1] := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [logCFTUnipotentFlow, N_log, Matrix.add_apply]

/-! The unipotent flow is the centered `L0` flow: the conformal weight is
separated from the nilpotent logarithmic partner direction. -/
theorem logCFTUnipotentFlow_eq_centered_L0_flow (h t : R) :
    logCFTUnipotentFlow t =
      (1 : Matrix (Fin 2) (Fin 2) R) +
        t • (L0 h - h • (1 : Matrix (Fin 2) (Fin 2) R)) := by
  rw [L0_sub_scalar_eq_N_log]
  rfl

/-! The real finite clock is read on the existing complex affine chart by
the canonical parabolic Möbius action. -/
theorem real_logCFT_projective_shear (t : ℝ) (z : ℂ) :
    InfoGeometry.Clifford.DiscreteMoebiusGroup.moebiusAction
        (InfoGeometry.Clifford.MonodromyFlowAdapter.lcftParabolicFlowStep (t : ℂ)) z =
      z + (t : ℂ) := by
  exact InfoGeometry.Clifford.DiscreteMoebiusGroup.moebius_monodromy_flow_action
    (t : ℂ) z

/-! The real Krein owner uses the same finite Jordan carrier. -/
theorem real_L0_eq_logJordanKreinCore_L (h : ℝ) :
    L0 h = InfoGeometry.LogJordanKreinCore.L h := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [L0, N_log, InfoGeometry.LogJordanKreinCore.L,
      InfoGeometry.LogJordanKreinCore.scalarMatrix,
      InfoGeometry.LogJordanKreinCore.N, Matrix.add_apply,
      Matrix.smul_apply]

theorem real_logCFT_detector_trace (t h : ℝ) :
    Matrix.trace
        (InfoGeometry.LogJordanKreinCore.N.transpose *
          (Real.exp (t * h) •
            (1 + t • InfoGeometry.LogJordanKreinCore.N))) =
      t * Real.exp (t * h) := by
  exact InfoGeometry.LogJordanKreinCore.detector_trace_jordanCell t h

theorem real_logCFT_parity_trace_zero (t h : ℝ) :
    Matrix.trace
        (InfoGeometry.LogJordanKreinCore.χ *
          (Real.exp (t * h) •
            (1 + t • InfoGeometry.LogJordanKreinCore.N))) = 0 := by
  exact InfoGeometry.LogJordanKreinCore.parity_trace_jordanCell t h

end InfoGeometry.Physics

private theorem noncomm_witness_mat_2_K {K : Type*} [Ring K] [Nontrivial K] :
    ∃ X Y : Matrix (Fin 2) (Fin 2) K, X * Y ≠ Y * X := by
  let X : Matrix (Fin 2) (Fin 2) K := Matrix.of fun i j => if i = 0 ∧ j = 1 then 1 else 0
  let Y : Matrix (Fin 2) (Fin 2) K := Matrix.of fun i j => if i = 1 ∧ j = 0 then 1 else 0
  refine ⟨X, Y, ?_⟩
  intro h
  have h00 : (X * Y) 0 0 = (Y * X) 0 0 := congrArg (fun M : Matrix (Fin 2) (Fin 2) K => M 0 0) h
  rw [Matrix.mul_apply, Matrix.mul_apply] at h00
  have h1 : (∑ k : Fin 2, X 0 k * Y k 0) = 1 := by
    rw [Finset.sum_eq_single (1 : Fin 2)]
    · simp [X, Y]
    · intro k _ hk; simp [X, Y, hk]
    · intro hmem; exact (hmem (Finset.mem_univ _)).elim
  have h0 : (∑ k : Fin 2, Y 0 k * X k 0) = 0 := by
    simp [X, Y]
  rw [h1, h0] at h00
  exact one_ne_zero h00

private theorem noncomm_witness_mat_2_R {R : Type*} [Ring R] [Nontrivial R] :
    ∃ X Y : Matrix (Fin 2) (Fin 2) R, X * Y ≠ Y * X := by
  let X : Matrix (Fin 2) (Fin 2) R := Matrix.of fun i j => if i = 0 ∧ j = 1 then 1 else 0
  let Y : Matrix (Fin 2) (Fin 2) R := Matrix.of fun i j => if i = 1 ∧ j = 0 then 1 else 0
  refine ⟨X, Y, ?_⟩
  intro h
  have h00 : (X * Y) 0 0 = (Y * X) 0 0 := congrArg (fun M : Matrix (Fin 2) (Fin 2) R => M 0 0) h
  rw [Matrix.mul_apply, Matrix.mul_apply] at h00
  have h1 : (∑ k : Fin 2, X 0 k * Y k 0) = 1 := by
    rw [Finset.sum_eq_single (1 : Fin 2)]
    · simp [X, Y]
    · intro k _ hk; simp [X, Y, hk]
    · intro hmem; exact (hmem (Finset.mem_univ _)).elim
  have h0 : (∑ k : Fin 2, Y 0 k * X k 0) = 0 := by
    simp [X, Y]
  rw [h1, h0] at h00
  exact one_ne_zero h00
