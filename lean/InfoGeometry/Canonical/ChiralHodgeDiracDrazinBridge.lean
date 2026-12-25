/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/

import Mathlib.Basic.Real.Basic
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.SchurComplement
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.NumberTheory.Bernoulli
import Mathlib.Tactic.Abel
import Mathlib.Tactic.NormNum

set_option autoImplicit false

namespace InfoGeometry.Canonical.ChiralHodgeDiracDrazinBridge

open scoped BigOperators Matrix

noncomputable section

/-! ## 1. Abstract Chiral–Hodge–Dirac Algebra `(d, δ, Γ)` -/

/-- Abstract Chiral–Hodge–Dirac datum in an associative ring `R`:
    nilpotent differential `d² = 0`, codifferential `δ² = 0`, and chiral grading `Γ² = 1`
    anticommuting with both `d` and `δ`. -/
structure ChiralHodgeDiracDatum (R : Type*) [Ring R] where
  d : R
  δ : R
  Γ : R
  d_sq : d * d = 0
  delta_sq : δ * δ = 0
  gamma_sq : Γ * Γ = 1
  gamma_anticomm_d : Γ * d = -(d * Γ)
  gamma_anticomm_delta : Γ * δ = -(δ * Γ)

namespace ChiralHodgeDiracDatum

variable {R : Type*} [Ring R] (H : ChiralHodgeDiracDatum R)

/-- Dirac–Hodge operator `D = d + δ`. -/
def dirac : R := H.d + H.δ

/-- Hodge Laplacian `Δ = d δ + δ d`. -/
def laplacian : R := H.d * H.δ + H.δ * H.d

/-- Fundamental Dirac–Hodge identity `D² = Δ`. -/
theorem dirac_sq_eq_laplacian : H.dirac * H.dirac = H.laplacian := by
  unfold dirac laplacian
  rw [add_mul, mul_add, mul_add, H.d_sq, H.delta_sq, zero_add, add_zero]

/-- Chiral grading anticommutes with Dirac: `Γ D = - D Γ`. -/
theorem gamma_anticomm_dirac : H.Γ * H.dirac = -(H.dirac * H.Γ) := by
  unfold dirac
  rw [mul_add, add_mul, H.gamma_anticomm_d, H.gamma_anticomm_delta, neg_add]

/-- Chiral grading commutes with the Hodge Laplacian: `Γ Δ = Δ Γ`. -/
theorem gamma_comm_laplacian : H.Γ * H.laplacian = H.laplacian * H.Γ := by
  rw [← H.dirac_sq_eq_laplacian]
  calc
    H.Γ * (H.dirac * H.dirac) = (H.Γ * H.dirac) * H.dirac := by rw [mul_assoc]
    _ = (-(H.dirac * H.Γ)) * H.dirac := by rw [H.gamma_anticomm_dirac]
    _ = -(H.dirac * (H.Γ * H.dirac)) := by rw [neg_mul, mul_assoc]
    _ = -(H.dirac * (-(H.dirac * H.Γ))) := by rw [H.gamma_anticomm_dirac]
    _ = (H.dirac * H.dirac) * H.Γ := by rw [mul_neg, neg_neg, mul_assoc]

theorem d_comm_laplacian : H.d * H.laplacian = H.laplacian * H.d := by
  unfold laplacian
  rw [mul_add, add_mul, ← mul_assoc H.d H.d, H.d_sq, zero_mul, zero_add,
      mul_assoc H.δ H.d, H.d_sq, mul_zero, add_zero, mul_assoc]

theorem delta_comm_laplacian : H.δ * H.laplacian = H.laplacian * H.δ := by
  unfold laplacian
  rw [mul_add, add_mul, ← mul_assoc H.δ H.δ, H.delta_sq, zero_mul, add_zero,
      mul_assoc H.d H.δ, H.delta_sq, mul_zero, zero_add, mul_assoc]

theorem dirac_comm_laplacian : H.dirac * H.laplacian = H.laplacian * H.dirac := by
  unfold dirac
  rw [add_mul, mul_add, H.d_comm_laplacian, H.delta_comm_laplacian]

end ChiralHodgeDiracDatum

/-! ## 2. Drazin–Hodge Projectors `(P, Q)`, Exact/Coexact Split & McKean–Singer Localization -/

/-- Certified Drazin Green's operator `Δᴰ` for the Hodge Laplacian `Δ = D²`
    of a `ChiralHodgeDiracDatum R`. -/
structure ChiralHodgeDrazin (R : Type*) [Ring R] extends ChiralHodgeDiracDatum R where
  ΔD : R
  k : ℕ
  comm_ΔD : toChiralHodgeDiracDatum.laplacian * ΔD = ΔD * toChiralHodgeDiracDatum.laplacian
  drazin_ΔD : ΔD * toChiralHodgeDiracDatum.laplacian * ΔD = ΔD
  nilpotent_rad :
    (toChiralHodgeDiracDatum.laplacian * (1 - toChiralHodgeDiracDatum.laplacian * ΔD)) ^ k = 0
  comm_gamma_ΔD : Γ * ΔD = ΔD * Γ
  comm_dirac_ΔD : toChiralHodgeDiracDatum.dirac * ΔD = ΔD * toChiralHodgeDiracDatum.dirac

namespace ChiralHodgeDrazin

variable {R : Type*} [Ring R] (C : ChiralHodgeDrazin R)

/-- Active (exact ⊕ coexact) Hodge–Drazin projector `P = Δ Δᴰ`. -/
def activeProj : R := C.laplacian * C.ΔD

/-- Exact Hodge–Drazin component `P_exact = d δ Δᴰ`. -/
def exactProj : R := C.d * C.δ * C.ΔD

/-- Coexact Hodge–Drazin component `P_coexact = δ d Δᴰ`. -/
def coexactProj : R := C.δ * C.d * C.ΔD

/-- Harmonic / zero-mode Hodge–Drazin projector `Q = I - Δ Δᴰ`. -/
def harmonicProj : R := 1 - C.activeProj

/-- Drazin–Hodge Dirac inverse `Dᴰ = D Δᴰ` on the active sector. -/
def diracD : R := C.dirac * C.ΔD

/-- Nilpotent radical `N = Δ Q` on the harmonic/zero-mode sector. -/
def laplacianRad : R := C.laplacian * C.harmonicProj

theorem activeProj_idempotent : C.activeProj * C.activeProj = C.activeProj := by
  unfold activeProj
  calc
    (C.laplacian * C.ΔD) * (C.laplacian * C.ΔD)
        = C.laplacian * (C.ΔD * C.laplacian * C.ΔD) := by simp only [mul_assoc]
    _ = C.laplacian * C.ΔD := by rw [C.drazin_ΔD]

theorem harmonicProj_idempotent : C.harmonicProj * C.harmonicProj = C.harmonicProj := by
  unfold harmonicProj
  simp only [sub_mul, mul_sub, one_mul, mul_one, C.activeProj_idempotent]
  abel

theorem activeProj_mul_harmonicProj : C.activeProj * C.harmonicProj = 0 := by
  unfold harmonicProj
  rw [mul_sub, mul_one, C.activeProj_idempotent, sub_self]

theorem harmonicProj_mul_activeProj : C.harmonicProj * C.activeProj = 0 := by
  unfold harmonicProj
  rw [sub_mul, one_mul, C.activeProj_idempotent, sub_self]

/-- The active Hodge–Drazin projector splits as exact plus coexact: `P = P_exact + P_coexact`. -/
theorem exactProj_add_coexactProj : C.exactProj + C.coexactProj = C.activeProj := by
  unfold exactProj coexactProj activeProj ChiralHodgeDiracDatum.laplacian
  rw [add_mul]

/-- Full Hodge–Drazin partition of unity: `P_exact + P_coexact + Q = 1`. -/
theorem hodge_drazin_partition_of_unity :
    C.exactProj + C.coexactProj + C.harmonicProj = 1 := by
  rw [C.exactProj_add_coexactProj]
  unfold harmonicProj
  abel

/-- Mutual orthogonality `P_exact * P_coexact = 0` whenever `Δᴰ` commutes with `δ`. -/
theorem exactProj_mul_coexactProj (hcomm_delta : C.δ * C.ΔD = C.ΔD * C.δ) :
    C.exactProj * C.coexactProj = 0 := by
  unfold exactProj coexactProj
  calc
    (C.d * C.δ * C.ΔD) * (C.δ * C.d * C.ΔD)
        = C.d * C.δ * (C.ΔD * C.δ) * C.d * C.ΔD := by simp only [mul_assoc]
    _ = C.d * C.δ * (C.δ * C.ΔD) * C.d * C.ΔD := by rw [← hcomm_delta]
    _ = C.d * (C.δ * C.δ) * C.ΔD * C.d * C.ΔD := by simp only [mul_assoc]
    _ = 0 := by rw [C.delta_sq, mul_zero, zero_mul, zero_mul, zero_mul]

/-- Mutual orthogonality `P_coexact * P_exact = 0` whenever `Δᴰ` commutes with `d`. -/
theorem coexactProj_mul_exactProj (hcomm_d : C.d * C.ΔD = C.ΔD * C.d) :
    C.coexactProj * C.exactProj = 0 := by
  unfold exactProj coexactProj
  calc
    (C.δ * C.d * C.ΔD) * (C.d * C.δ * C.ΔD)
        = C.δ * C.d * (C.ΔD * C.d) * C.δ * C.ΔD := by simp only [mul_assoc]
    _ = C.δ * C.d * (C.d * C.ΔD) * C.δ * C.ΔD := by rw [← hcomm_d]
    _ = C.δ * (C.d * C.d) * C.ΔD * C.δ * C.ΔD := by simp only [mul_assoc]
    _ = 0 := by rw [C.d_sq, mul_zero, zero_mul, zero_mul, zero_mul]

theorem gamma_comm_activeProj : C.Γ * C.activeProj = C.activeProj * C.Γ := by
  unfold activeProj
  calc
    C.Γ * (C.laplacian * C.ΔD) = (C.Γ * C.laplacian) * C.ΔD := by rw [← mul_assoc]
    _ = (C.laplacian * C.Γ) * C.ΔD := by rw [C.gamma_comm_laplacian]
    _ = C.laplacian * (C.Γ * C.ΔD) := by rw [mul_assoc]
    _ = C.laplacian * (C.ΔD * C.Γ) := by rw [C.comm_gamma_ΔD]
    _ = (C.laplacian * C.ΔD) * C.Γ := by rw [← mul_assoc]

theorem gamma_comm_exactProj : C.Γ * C.exactProj = C.exactProj * C.Γ := by
  unfold exactProj
  calc
    C.Γ * (C.d * C.δ * C.ΔD) = (C.Γ * C.d) * C.δ * C.ΔD := by simp only [mul_assoc]
    _ = (-(C.d * C.Γ)) * C.δ * C.ΔD := by rw [C.gamma_anticomm_d]
    _ = -(C.d * (C.Γ * C.δ) * C.ΔD) := by simp only [neg_mul, mul_assoc]
    _ = -(C.d * (-(C.δ * C.Γ)) * C.ΔD) := by rw [C.gamma_anticomm_delta]
    _ = C.d * C.δ * (C.Γ * C.ΔD) := by simp only [mul_neg, neg_mul, neg_neg, mul_assoc]
    _ = C.d * C.δ * (C.ΔD * C.Γ) := by rw [C.comm_gamma_ΔD]
    _ = (C.d * C.δ * C.ΔD) * C.Γ := by simp only [mul_assoc]

theorem gamma_comm_coexactProj : C.Γ * C.coexactProj = C.coexactProj * C.Γ := by
  unfold coexactProj
  calc
    C.Γ * (C.δ * C.d * C.ΔD) = (C.Γ * C.δ) * C.d * C.ΔD := by simp only [mul_assoc]
    _ = (-(C.δ * C.Γ)) * C.d * C.ΔD := by rw [C.gamma_anticomm_delta]
    _ = -(C.δ * (C.Γ * C.d) * C.ΔD) := by simp only [neg_mul, mul_assoc]
    _ = -(C.δ * (-(C.d * C.Γ)) * C.ΔD) := by rw [C.gamma_anticomm_d]
    _ = C.δ * C.d * (C.Γ * C.ΔD) := by simp only [mul_neg, neg_mul, neg_neg, mul_assoc]
    _ = C.δ * C.d * (C.ΔD * C.Γ) := by rw [C.comm_gamma_ΔD]
    _ = (C.δ * C.d * C.ΔD) * C.Γ := by simp only [mul_assoc]

theorem gamma_comm_harmonicProj : C.Γ * C.harmonicProj = C.harmonicProj * C.Γ := by
  unfold harmonicProj
  rw [mul_sub, sub_mul, mul_one, one_mul, C.gamma_comm_activeProj]

/-- The Dirac–Hodge operator commutes with the active projector `P`. -/
theorem dirac_comm_activeProj : C.dirac * C.activeProj = C.activeProj * C.dirac := by
  unfold activeProj
  calc
    C.dirac * (C.laplacian * C.ΔD) = (C.dirac * C.laplacian) * C.ΔD := by rw [← mul_assoc]
    _ = (C.laplacian * C.dirac) * C.ΔD := by rw [C.dirac_comm_laplacian]
    _ = C.laplacian * (C.dirac * C.ΔD) := by rw [mul_assoc]
    _ = C.laplacian * (C.ΔD * C.dirac) := by rw [C.comm_dirac_ΔD]
    _ = (C.laplacian * C.ΔD) * C.dirac := by rw [← mul_assoc]

/-- The Dirac–Hodge operator commutes with the harmonic projector `Q`. -/
theorem dirac_comm_harmonicProj : C.dirac * C.harmonicProj = C.harmonicProj * C.dirac := by
  unfold harmonicProj
  rw [mul_sub, sub_mul, mul_one, one_mul, C.dirac_comm_activeProj]

theorem laplacian_comm_activeProj : C.laplacian * C.activeProj = C.activeProj * C.laplacian := by
  unfold activeProj
  calc
    C.laplacian * (C.laplacian * C.ΔD) = C.laplacian * (C.ΔD * C.laplacian) := by rw [C.comm_ΔD]
    _ = (C.laplacian * C.ΔD) * C.laplacian := by rw [← mul_assoc]

theorem laplacian_comm_harmonicProj :
    C.laplacian * C.harmonicProj = C.harmonicProj * C.laplacian := by
  unfold harmonicProj
  rw [mul_sub, sub_mul, mul_one, one_mul, C.laplacian_comm_activeProj]

private lemma dirac_comm_laplacian_pow (m : ℕ) :
    C.dirac * C.laplacian ^ m = C.laplacian ^ m * C.dirac := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [pow_succ, ← mul_assoc, ih, mul_assoc, C.dirac_comm_laplacian, ← mul_assoc]

private lemma laplacianRad_pow_eq (m : ℕ) :
    C.laplacianRad ^ (m + 1) = C.laplacian ^ (m + 1) * C.harmonicProj := by
  induction m with
  | zero => simp [laplacianRad]
  | succ m ih =>
    calc
      C.laplacianRad ^ (m + 2)
          = C.laplacianRad ^ (m + 1) * C.laplacianRad := by rw [pow_succ]
      _ = (C.laplacian ^ (m + 1) * C.harmonicProj) * (C.laplacian * C.harmonicProj) := by
            rw [ih, laplacianRad]
      _ = C.laplacian ^ (m + 1) * (C.harmonicProj * C.laplacian) * C.harmonicProj := by
            simp only [mul_assoc]
      _ = C.laplacian ^ (m + 1) * (C.laplacian * C.harmonicProj) * C.harmonicProj := by
            rw [C.laplacian_comm_harmonicProj]
      _ = (C.laplacian ^ (m + 1) * C.laplacian) * (C.harmonicProj * C.harmonicProj) := by
            simp only [mul_assoc]
      _ = C.laplacian ^ (m + 2) * C.harmonicProj := by
            rw [← pow_succ, C.harmonicProj_idempotent]

/-- The harmonic-sector Dirac restriction `D Q` is nilpotent of index at most `2 k`,
    since `(D Q)² = Δ Q`. -/
theorem diracRad_nilpotent : (C.dirac * C.harmonicProj) ^ (2 * C.k) = 0 := by
  have hsq : (C.dirac * C.harmonicProj) ^ 2 = C.laplacianRad := by
    rw [sq]
    calc
      (C.dirac * C.harmonicProj) * (C.dirac * C.harmonicProj)
          = C.dirac * (C.harmonicProj * C.dirac) * C.harmonicProj := by simp only [mul_assoc]
      _ = C.dirac * (C.dirac * C.harmonicProj) * C.harmonicProj := by
            rw [C.dirac_comm_harmonicProj]
      _ = (C.dirac * C.dirac) * (C.harmonicProj * C.harmonicProj) := by simp only [mul_assoc]
      _ = C.laplacian * C.harmonicProj := by
            rw [C.dirac_sq_eq_laplacian, C.harmonicProj_idempotent]
      _ = C.laplacianRad := rfl
  rw [pow_mul, hsq]
  exact C.nilpotent_rad

/-- On the active sector `P`, `D` and `Dᴰ = D Δᴰ` multiply to `P` on both sides. -/
theorem dirac_mul_diracD_eq_activeProj :
    C.dirac * C.diracD = C.activeProj ∧ C.diracD * C.dirac = C.activeProj := by
  unfold diracD activeProj
  refine ⟨?_, ?_⟩
  · rw [← mul_assoc, C.dirac_sq_eq_laplacian]
  · calc
      (C.dirac * C.ΔD) * C.dirac = (C.ΔD * C.dirac) * C.dirac := by rw [C.comm_dirac_ΔD]
      _ = C.ΔD * (C.dirac * C.dirac) := by rw [mul_assoc]
      _ = C.ΔD * C.laplacian := by rw [C.dirac_sq_eq_laplacian]
      _ = C.laplacian * C.ΔD := C.comm_ΔD.symm

end ChiralHodgeDrazin

/-- Finite-Dimensional McKean–Singer / Hodge–Drazin Localization Theorem:
    for any matrix realization of `ChiralHodgeDrazin`, the chiral trace on the active
    sector vanishes (`Tr(Γ P) = 0`), so `Tr(Γ) = Tr(Γ Q)` localizes completely onto
    the Drazin harmonic projector `Q`. -/
theorem chiral_hodge_mckean_singer_localization {n : Type*} [Fintype n] [DecidableEq n]
    (C : ChiralHodgeDrazin (Matrix n n ℝ)) :
    Matrix.trace (C.Γ * C.activeProj) = 0 ∧
      Matrix.trace C.Γ = Matrix.trace (C.Γ * C.harmonicProj) := by
  have hP := C.dirac_mul_diracD_eq_activeProj.1
  have hP' := C.dirac_mul_diracD_eq_activeProj.2
  have hanti := C.gamma_anticomm_dirac
  have htr : Matrix.trace (C.Γ * C.activeProj) = -Matrix.trace (C.Γ * C.activeProj) := by
    calc
      Matrix.trace (C.Γ * C.activeProj)
          = Matrix.trace (C.Γ * (C.dirac * C.diracD)) := by rw [hP]
      _ = Matrix.trace ((C.Γ * C.dirac) * C.diracD) := by rw [← mul_assoc]
      _ = Matrix.trace ((-(C.dirac * C.Γ)) * C.diracD) := by rw [hanti]
      _ = -Matrix.trace (C.dirac * (C.Γ * C.diracD)) := by
            rw [neg_mul, Matrix.trace_neg, mul_assoc]
      _ = -Matrix.trace ((C.Γ * C.diracD) * C.dirac) := by
            rw [Matrix.trace_mul_comm C.dirac (C.Γ * C.diracD)]
      _ = -Matrix.trace (C.Γ * (C.diracD * C.dirac)) := by rw [mul_assoc]
      _ = -Matrix.trace (C.Γ * C.activeProj) := by rw [hP']
  have hzero : Matrix.trace (C.Γ * C.activeProj) = 0 :=
    add_self_eq_zero.mp (eq_neg_iff_add_eq_zero.mp htr)
  refine ⟨hzero, ?_⟩
  unfold ChiralHodgeDrazin.harmonicProj
  rw [mul_sub, mul_one, Matrix.trace_sub, hzero, sub_zero]

/-- Higher-moment McKean–Singer localization: for every `m : ℕ`,
    `Tr(Γ Δ^(m+1) P) = 0` and `Tr(Γ Δ^(m+1)) = Tr(Γ N^(m+1) Q)`. -/
theorem chiral_hodge_laplacian_pow_localization {n : Type*} [Fintype n] [DecidableEq n]
    (C : ChiralHodgeDrazin (Matrix n n ℝ)) (m : ℕ) :
    Matrix.trace (C.Γ * (C.laplacian ^ (m + 1) * C.activeProj)) = 0 ∧
      Matrix.trace (C.Γ * C.laplacian ^ (m + 1)) =
        Matrix.trace (C.Γ * (C.laplacianRad ^ (m + 1) * C.harmonicProj)) := by
  have htr :
      Matrix.trace (C.Γ * (C.laplacian ^ (m + 1) * C.activeProj)) =
        -Matrix.trace (C.Γ * (C.laplacian ^ (m + 1) * C.activeProj)) := by
    have hfac :
        C.laplacian ^ (m + 1) * C.activeProj =
          C.dirac * (C.dirac * (C.laplacian ^ m * C.activeProj)) := by
      rw [← mul_assoc, C.dirac_sq_eq_laplacian, ← mul_assoc, ← pow_succ']
    calc
      Matrix.trace (C.Γ * (C.laplacian ^ (m + 1) * C.activeProj))
          = Matrix.trace (C.Γ * (C.dirac * (C.dirac * (C.laplacian ^ m * C.activeProj)))) := by
              rw [hfac]
      _ = Matrix.trace ((C.Γ * C.dirac) * (C.dirac * (C.laplacian ^ m * C.activeProj))) := by
              rw [← mul_assoc]
      _ = Matrix.trace ((-(C.dirac * C.Γ)) * (C.dirac * (C.laplacian ^ m * C.activeProj))) := by
              rw [C.gamma_anticomm_dirac]
      _ = -Matrix.trace (C.dirac * (C.Γ * (C.dirac * (C.laplacian ^ m * C.activeProj)))) := by
              rw [neg_mul, Matrix.trace_neg, mul_assoc]
      _ = -Matrix.trace ((C.Γ * (C.dirac * (C.laplacian ^ m * C.activeProj))) * C.dirac) := by
              rw [Matrix.trace_mul_comm C.dirac _]
      _ = -Matrix.trace (C.Γ * (C.dirac * (C.laplacian ^ m * (C.activeProj * C.dirac)))) := by
              simp only [mul_assoc]
      _ = -Matrix.trace (C.Γ * (C.dirac * (C.laplacian ^ m * (C.dirac * C.activeProj)))) := by
              rw [C.dirac_comm_activeProj]
      _ = -Matrix.trace (C.Γ * (C.dirac * ((C.laplacian ^ m * C.dirac) * C.activeProj))) := by
              simp only [mul_assoc]
      _ = -Matrix.trace (C.Γ * (C.dirac * ((C.dirac * C.laplacian ^ m) * C.activeProj))) := by
              rw [C.dirac_comm_laplacian_pow m]
      _ = -Matrix.trace (C.Γ * (C.laplacian ^ (m + 1) * C.activeProj)) := by
              rw [mul_assoc C.dirac (C.laplacian ^ m) C.activeProj, ← hfac]
  have hzero : Matrix.trace (C.Γ * (C.laplacian ^ (m + 1) * C.activeProj)) = 0 :=
    add_self_eq_zero.mp (eq_neg_iff_add_eq_zero.mp htr)
  refine ⟨hzero, ?_⟩
  have hsplit : C.activeProj + C.harmonicProj = 1 := by
    unfold ChiralHodgeDrazin.harmonicProj
    abel
  have hrad : C.laplacianRad ^ (m + 1) * C.harmonicProj = C.laplacian ^ (m + 1) * C.harmonicProj := by
    rw [C.laplacianRad_pow_eq m, mul_assoc, C.harmonicProj_idempotent]
  rw [hrad]
  calc
    Matrix.trace (C.Γ * C.laplacian ^ (m + 1))
        = Matrix.trace (C.Γ * (C.laplacian ^ (m + 1) * (C.activeProj + C.harmonicProj))) := by
            rw [hsplit, mul_one]
    _ = Matrix.trace (C.Γ * (C.laplacian ^ (m + 1) * C.activeProj)) +
          Matrix.trace (C.Γ * (C.laplacian ^ (m + 1) * C.harmonicProj)) := by
            rw [mul_add, mul_add, Matrix.trace_add]
    _ = Matrix.trace (C.Γ * (C.laplacian ^ (m + 1) * C.harmonicProj)) := by
            rw [hzero, zero_add]

/-! ## 3. Peirce Curvature Jet & Frame-Transport Invariance on the Drazin Harmonic Sector `Q` -/

/-- Peirce curvature `Ω_Q(A, B) = Q B P A Q - Q A P B Q` with `P = I - Q`. -/
def peirceHarmonicCurvature {R : Type*} [Ring R] (Q A B : R) : R :=
  Q * B * (1 - Q) * A * Q - Q * A * (1 - Q) * B * Q

/-- Nilpotent radical resolvent `R_rad(z) = ∑_{j < k} z^{-(j+1)} N^j Q`. -/
def harmonicRadResolvent {n : Type*} [Fintype n] [DecidableEq n]
    (N Q : Matrix n n ℝ) (k : ℕ) (z : ℝ) : Matrix n n ℝ :=
  ∑ j ∈ Finset.range k, (z ^ (j + 1))⁻¹ • (N ^ j * Q)

/-- Pairing Peirce curvature `Ω_Q(A, B)` against the Drazin harmonic resolvent extracts
    the exact `k`-jet of nilpotent moments `c_j = Tr(Ω_Q N^j Q)`. -/
theorem peirceHarmonicCurvature_jet_resolvent {n : Type*} [Fintype n] [DecidableEq n]
    (N Q A B : Matrix n n ℝ) (k : ℕ) (z : ℝ) :
    Matrix.trace (peirceHarmonicCurvature Q A B * harmonicRadResolvent N Q k z) =
      ∑ j ∈ Finset.range k,
        Matrix.trace (peirceHarmonicCurvature Q A B * (N ^ j * Q)) / z ^ (j + 1) := by
  unfold harmonicRadResolvent
  rw [Finset.mul_sum, Matrix.trace_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul, div_eq_mul_inv, mul_comm]

private lemma conj_pow {R : Type*} [Ring R] (U Uinv N : R)
    (hUUinv : U * Uinv = 1) (hUinvU : Uinv * U = 1) (j : ℕ) :
    (U * N * Uinv) ^ j = U * N ^ j * Uinv := by
  induction j with
  | zero => simpa [pow_zero] using hUUinv.symm
  | succ j ih =>
    calc
      (U * N * Uinv) ^ (j + 1) = (U * N * Uinv) ^ j * (U * N * Uinv) := by rw [pow_succ]
      _ = (U * N ^ j * Uinv) * (U * N * Uinv) := by rw [ih]
      _ = U * N ^ j * (Uinv * U) * N * Uinv := by simp only [mul_assoc]
      _ = U * (N ^ j * N) * Uinv := by rw [hUinvU, mul_one]; simp only [mul_assoc]
      _ = U * N ^ (j + 1) * Uinv := by rw [← pow_succ]

/-- Frame-transport covariance of the Peirce harmonic curvature:
    `Ω_{UQU⁻¹}(UAU⁻¹, UBU⁻¹) = U Ω_Q(A, B) U⁻¹`. -/
theorem peirceHarmonicCurvature_conj {R : Type*} [Ring R] (U Uinv Q A B : R)
    (hUUinv : U * Uinv = 1) (hUinvU : Uinv * U = 1) :
    peirceHarmonicCurvature (U * Q * Uinv) (U * A * Uinv) (U * B * Uinv) =
      U * peirceHarmonicCurvature Q A B * Uinv := by
  have h1Q : 1 - U * Q * Uinv = U * (1 - Q) * Uinv := by
    rw [mul_sub, mul_one, sub_mul, hUUinv]
  have hterm : ∀ X Y : R,
      (U * Q * Uinv) * (U * X * Uinv) * (U * (1 - Q) * Uinv) * (U * Y * Uinv) * (U * Q * Uinv) =
        U * (Q * X * (1 - Q) * Y * Q) * Uinv := by
    intro X Y
    calc
      (U * Q * Uinv) * (U * X * Uinv) * (U * (1 - Q) * Uinv) * (U * Y * Uinv) * (U * Q * Uinv)
          = U * Q * (Uinv * U) * X * (Uinv * U) * (1 - Q) * (Uinv * U) * Y * (Uinv * U) * Q * Uinv := by
              simp only [mul_assoc]
      _ = U * (Q * X * (1 - Q) * Y * Q) * Uinv := by
              simp only [hUinvU, mul_one, mul_assoc]
  unfold peirceHarmonicCurvature
  rw [h1Q, hterm B A, hterm A B, ← sub_mul, ← mul_sub]

/-- Exact frame-transport invariance of every curvature-weighted Drazin jet moment:
    `Tr(Ω_{UQU⁻¹}(UAU⁻¹, UBU⁻¹) (UNU⁻¹)^j (UQU⁻¹)) = Tr(Ω_Q(A, B) N^j Q)`. -/
theorem peirceHarmonicCurvature_moment_conj {n : Type*} [Fintype n] [DecidableEq n]
    (U Uinv N Q A B : Matrix n n ℝ) (hUUinv : U * Uinv = 1) (hUinvU : Uinv * U = 1) (j : ℕ) :
    Matrix.trace
        (peirceHarmonicCurvature (U * Q * Uinv) (U * A * Uinv) (U * B * Uinv) *
          ((U * N * Uinv) ^ j * (U * Q * Uinv))) =
      Matrix.trace (peirceHarmonicCurvature Q A B * (N ^ j * Q)) := by
  rw [peirceHarmonicCurvature_conj U Uinv Q A B hUUinv hUinvU,
      conj_pow U Uinv N hUUinv hUinvU j]
  have hprod :
      (U * peirceHarmonicCurvature Q A B * Uinv) *
          ((U * N ^ j * Uinv) * (U * Q * Uinv)) =
        U * (peirceHarmonicCurvature Q A B * (N ^ j * Q)) * Uinv := by
    calc
      (U * peirceHarmonicCurvature Q A B * Uinv) *
          ((U * N ^ j * Uinv) * (U * Q * Uinv))
          = U * peirceHarmonicCurvature Q A B * (Uinv * U) * N ^ j * (Uinv * U) * Q * Uinv := by
              simp only [mul_assoc]
      _ = U * (peirceHarmonicCurvature Q A B * (N ^ j * Q)) * Uinv := by
              simp only [hUinvU, mul_one, mul_assoc]
  rw [hprod, Matrix.trace_mul_comm (U * _) Uinv, ← mul_assoc, hUinvU, one_mul]

/-! ## 4. Elementary Matrix Units & Constructive Witnesses -/

/-- Elementary matrix unit `E_{a, b}` over `ℝ`. -/
def singleMat {n : Type*} [DecidableEq n] (a b : n) : Matrix n n ℝ :=
  Matrix.of fun i j => if i = a ∧ j = b then 1 else 0

theorem singleMat_mul_singleMat {n : Type*} [Fintype n] [DecidableEq n] (a b c d : n) :
    singleMat a b * singleMat c d = if b = c then singleMat a d else 0 := by
  ext i j
  simp only [Matrix.mul_apply, singleMat, Matrix.of_apply]
  by_cases hbc : b = c
  · subst hbc
    simp only [↓reduceIte]
    rw [Finset.sum_eq_single b]
    · by_cases hi : i = a <;> by_cases hj : j = d <;> simp [hi, hj]
    · intro k _ hk
      simp [hk]
    · intro hb
      exact (hb (Finset.mem_univ b)).elim
  · simp only [hbc, ↓reduceIte, Matrix.zero_apply]
    refine Finset.sum_eq_zero fun k _ => ?_
    by_cases hkb : k = b
    · subst hkb; simp [hbc]
    · simp [hkb]

theorem trace_singleMat {n : Type*} [Fintype n] [DecidableEq n] (a b : n) :
    Matrix.trace (singleMat a b) = if a = b then 1 else 0 := by
  unfold Matrix.trace Matrix.diag singleMat
  simp only [Matrix.of_apply]
  by_cases hab : a = b
  · subst hab
    rw [Finset.sum_eq_single a]
    · simp
    · intro k _ hk; simp [hk]
    · intro ha; exact (ha (Finset.mem_univ a)).elim
  · simp only [hab, ↓reduceIte]
    refine Finset.sum_eq_zero fun k _ => ?_
    by_cases hka : k = a
    · subst hka; simp [hab]
    · simp [hka]

theorem singleMat_ne_zero {n : Type*} [DecidableEq n] (a b : n) :
    singleMat a b ≠ 0 := by
  intro h
  have hh := congrFun (congrFun h a) b
  simp [singleMat] at hh

private lemma one_fin2_eq_singleMat :
    (1 : Matrix (Fin 2) (Fin 2) ℝ) = singleMat 0 0 + singleMat 1 1 := by
  ext i j
  match i, j with
  | 0, 0 | 0, 1 | 1, 0 | 1, 1 => simp [singleMat]

private lemma one_fin5_eq_singleMat :
    (1 : Matrix (Fin 5) (Fin 5) ℝ) =
      singleMat 0 0 + singleMat 1 1 + singleMat 2 2 + singleMat 3 3 + singleMat 4 4 := by
  ext i j
  match i, j with
  | 0, 0 | 0, 1 | 0, 2 | 0, 3 | 0, 4
  | 1, 0 | 1, 1 | 1, 2 | 1, 3 | 1, 4
  | 2, 0 | 2, 1 | 2, 2 | 2, 3 | 2, 4
  | 3, 0 | 3, 1 | 3, 2 | 3, 3 | 3, 4
  | 4, 0 | 4, 1 | 4, 2 | 4, 3 | 4, 4 => simp [singleMat]

/-- Concrete `2 × 2` chiral Hodge–Dirac datum (`d = E₀₁`, `δ = E₁₀`, `Γ = E₀₀ - E₁₁`),
    giving `D = σ₁`, `Δ = I₂`, `Δᴰ = I₂`, `P = I₂`, `Q = 0`, `Str(Γ) = 0`. -/
def pauliChiralHodge : ChiralHodgeDrazin (Matrix (Fin 2) (Fin 2) ℝ) where
  d := singleMat 0 1
  δ := singleMat 1 0
  Γ := singleMat 0 0 - singleMat 1 1
  d_sq := by simp [singleMat_mul_singleMat]
  delta_sq := by simp [singleMat_mul_singleMat]
  gamma_sq := by
    rw [one_fin2_eq_singleMat]
    simp only [mul_sub, sub_mul, singleMat_mul_singleMat, ↓reduceIte,
      Fin.reduceEq, sub_zero, zero_sub, sub_neg_eq_add]
  gamma_anticomm_d := by
    simp only [mul_sub, sub_mul, singleMat_mul_singleMat, ↓reduceIte,
      Fin.reduceEq, sub_zero, zero_sub, neg_neg]
  gamma_anticomm_delta := by
    simp only [mul_sub, sub_mul, singleMat_mul_singleMat, ↓reduceIte,
      Fin.reduceEq, sub_zero, zero_sub]
  ΔD := 1
  k := 1
  comm_ΔD := by simp
  drazin_ΔD := by
    change (1 : Matrix (Fin 2) (Fin 2) ℝ) *
      (singleMat 0 1 * singleMat 1 0 + singleMat 1 0 * singleMat 0 1) * 1 = 1
    rw [one_mul, mul_one, one_fin2_eq_singleMat]
    simp only [singleMat_mul_singleMat, ↓reduceIte]
  nilpotent_rad := by
    change ((singleMat (0 : Fin 2) 1 * singleMat 1 0 + singleMat 1 0 * singleMat 0 1) *
      (1 - (singleMat 0 1 * singleMat 1 0 + singleMat 1 0 * singleMat 0 1) * 1)) ^ 1 = 0
    have hlap : (singleMat (0 : Fin 2) 1 * singleMat 1 0 + singleMat 1 0 * singleMat 0 1) = 1 := by
      rw [one_fin2_eq_singleMat]
      simp only [singleMat_mul_singleMat, ↓reduceIte]
    rw [hlap, mul_one, sub_self, mul_zero, pow_one]
  comm_gamma_ΔD := by simp
  comm_dirac_ΔD := by simp

theorem pauliChiralHodge_noncomm :
    ∃ A B : Matrix (Fin 2) (Fin 2) ℝ, A * B ≠ B * A := by
  refine ⟨pauliChiralHodge.d, pauliChiralHodge.δ, ?_⟩
  intro h
  have hh := congrFun (congrFun h 0) 0
  simp only [pauliChiralHodge, singleMat_mul_singleMat, ↓reduceIte] at hh
  simp [singleMat] at hh

private lemma nsh5_laplacian_eq :
    (singleMat (1 : Fin 5) 0 + singleMat 3 4) * (singleMat 0 1 + singleMat 2 3) +
      (singleMat 0 1 + singleMat 2 3) * (singleMat 1 0 + singleMat 3 4) =
      singleMat 0 0 + singleMat 1 1 + singleMat 2 4 := by
  simp only [mul_add, add_mul, singleMat_mul_singleMat, ↓reduceIte, Fin.reduceEq,
    add_zero, zero_add]
  abel

/-- Concrete `5 × 5` nonsemisimple chiral Hodge–Dirac–Drazin datum with:
    - Active sector `P = E₀₀ + E₁₁` (chiral trace `0`),
    - Harmonic sector `Q = E₂₂ + E₃₃ + E₄₄` (nonzero chiral index `Tr(Γ) = Tr(Γ Q) = 1`),
    - Nilpotent radical `N = Δ Q = E₂₄ ≠ 0` with `N² = 0` (`k = 2`),
    - Double-pole Peirce curvature jet `Tr(Ω_Q(E₀₂, E₄₀) R_rad(z)) = 1 / z²`. -/
def nonsemisimpleChiralHodge5 : ChiralHodgeDrazin (Matrix (Fin 5) (Fin 5) ℝ) where
  d := singleMat 1 0 + singleMat 3 4
  δ := singleMat 0 1 + singleMat 2 3
  Γ := singleMat 0 0 - singleMat 1 1 + singleMat 2 2 - singleMat 3 3 + singleMat 4 4
  d_sq := by
    simp only [mul_add, add_mul, singleMat_mul_singleMat, Fin.reduceEq, ↓reduceIte, add_zero]
  delta_sq := by
    simp only [mul_add, add_mul, singleMat_mul_singleMat, Fin.reduceEq, ↓reduceIte, add_zero]
  gamma_sq := by
    rw [one_fin5_eq_singleMat]
    simp only [mul_add, add_mul, mul_sub, sub_mul, singleMat_mul_singleMat,
      ↓reduceIte, Fin.reduceEq, add_zero, zero_add, sub_zero, zero_sub, sub_neg_eq_add]
  gamma_anticomm_d := by
    simp only [mul_add, add_mul, mul_sub, sub_mul, singleMat_mul_singleMat,
      ↓reduceIte, Fin.reduceEq, add_zero, zero_add, sub_zero, zero_sub]
    abel
  gamma_anticomm_delta := by
    simp only [mul_add, add_mul, mul_sub, sub_mul, singleMat_mul_singleMat,
      ↓reduceIte, Fin.reduceEq, add_zero, zero_add, sub_zero, zero_sub]
    abel
  ΔD := singleMat 0 0 + singleMat 1 1
  k := 2
  comm_ΔD := by
    change ((singleMat 1 0 + singleMat 3 4) * (singleMat 0 1 + singleMat 2 3) +
        (singleMat 0 1 + singleMat 2 3) * (singleMat 1 0 + singleMat 3 4)) *
        (singleMat 0 0 + singleMat 1 1) =
      (singleMat 0 0 + singleMat 1 1) *
        ((singleMat 1 0 + singleMat 3 4) * (singleMat 0 1 + singleMat 2 3) +
          (singleMat 0 1 + singleMat 2 3) * (singleMat 1 0 + singleMat 3 4))
    rw [nsh5_laplacian_eq]
    simp only [mul_add, add_mul, singleMat_mul_singleMat, ↓reduceIte, Fin.reduceEq,
      add_zero, zero_add]
  drazin_ΔD := by
    change (singleMat 0 0 + singleMat 1 1) *
      ((singleMat 1 0 + singleMat 3 4) * (singleMat 0 1 + singleMat 2 3) +
        (singleMat 0 1 + singleMat 2 3) * (singleMat 1 0 + singleMat 3 4)) *
      (singleMat 0 0 + singleMat 1 1) = singleMat 0 0 + singleMat 1 1
    rw [nsh5_laplacian_eq]
    simp only [mul_add, add_mul, singleMat_mul_singleMat, ↓reduceIte, Fin.reduceEq,
      add_zero, zero_add]
  nilpotent_rad := by
    have hrad :
        ((singleMat (1 : Fin 5) 0 + singleMat 3 4) * (singleMat 0 1 + singleMat 2 3) +
          (singleMat 0 1 + singleMat 2 3) * (singleMat 1 0 + singleMat 3 4)) *
          (1 - ((singleMat 1 0 + singleMat 3 4) * (singleMat 0 1 + singleMat 2 3) +
            (singleMat 0 1 + singleMat 2 3) * (singleMat 1 0 + singleMat 3 4)) *
            (singleMat 0 0 + singleMat 1 1)) = singleMat 2 4 := by
      rw [nsh5_laplacian_eq, one_fin5_eq_singleMat]
      simp only [mul_add, add_mul, singleMat_mul_singleMat, ↓reduceIte, Fin.reduceEq,
        add_zero, zero_add]
      have hsub :
          (singleMat (0 : Fin 5) 0 + singleMat 1 1 + singleMat 2 2 + singleMat 3 3 + singleMat 4 4) -
            (singleMat 0 0 + singleMat 1 1) =
            singleMat 2 2 + singleMat 3 3 + singleMat 4 4 := by abel
      rw [hsub]
      simp only [mul_add, singleMat_mul_singleMat, ↓reduceIte, Fin.reduceEq,
        add_zero, zero_add]
    change (((singleMat 1 0 + singleMat 3 4) * (singleMat 0 1 + singleMat 2 3) +
        (singleMat 0 1 + singleMat 2 3) * (singleMat 1 0 + singleMat 3 4)) *
        (1 - ((singleMat 1 0 + singleMat 3 4) * (singleMat 0 1 + singleMat 2 3) +
          (singleMat 0 1 + singleMat 2 3) * (singleMat 1 0 + singleMat 3 4)) *
          (singleMat 0 0 + singleMat 1 1))) ^ 2 = 0
    rw [hrad, sq, singleMat_mul_singleMat]
    simp
  comm_gamma_ΔD := by
    simp only [mul_add, add_mul, mul_sub, sub_mul, singleMat_mul_singleMat,
      ↓reduceIte, Fin.reduceEq, add_zero, zero_add, sub_zero, zero_sub]
    abel
  comm_dirac_ΔD := by
    change ((singleMat 1 0 + singleMat 3 4) + (singleMat 0 1 + singleMat 2 3)) *
        (singleMat 0 0 + singleMat 1 1) =
      (singleMat 0 0 + singleMat 1 1) *
        ((singleMat 1 0 + singleMat 3 4) + (singleMat 0 1 + singleMat 2 3))
    simp only [mul_add, add_mul, singleMat_mul_singleMat, ↓reduceIte, Fin.reduceEq,
      add_zero, zero_add]

private lemma nsh5_activeProj_eq :
    nonsemisimpleChiralHodge5.activeProj = singleMat 0 0 + singleMat 1 1 := by
  change ((singleMat 1 0 + singleMat 3 4) * (singleMat 0 1 + singleMat 2 3) +
      (singleMat 0 1 + singleMat 2 3) * (singleMat 1 0 + singleMat 3 4)) *
      (singleMat 0 0 + singleMat 1 1) = singleMat 0 0 + singleMat 1 1
  rw [nsh5_laplacian_eq]
  simp only [mul_add, add_mul, singleMat_mul_singleMat, ↓reduceIte, Fin.reduceEq,
    add_zero, zero_add]

private lemma nsh5_harmonicProj_eq :
    nonsemisimpleChiralHodge5.harmonicProj = singleMat 2 2 + singleMat 3 3 + singleMat 4 4 := by
  unfold ChiralHodgeDrazin.harmonicProj
  rw [nsh5_activeProj_eq, one_fin5_eq_singleMat]
  abel

/-- Nonzero chiral index localized on the harmonic sector of `nonsemisimpleChiralHodge5`. -/
theorem nonsemisimpleChiralHodge5_index :
    Matrix.trace nonsemisimpleChiralHodge5.Γ = 1 ∧
      Matrix.trace (nonsemisimpleChiralHodge5.Γ * nonsemisimpleChiralHodge5.harmonicProj) = 1 ∧
      Matrix.trace (nonsemisimpleChiralHodge5.Γ * nonsemisimpleChiralHodge5.activeProj) = 0 := by
  have hloc := chiral_hodge_mckean_singer_localization nonsemisimpleChiralHodge5
  have htrG : Matrix.trace nonsemisimpleChiralHodge5.Γ = 1 := by
    change Matrix.trace
      (singleMat (0 : Fin 5) 0 - singleMat 1 1 + singleMat 2 2 - singleMat 3 3 + singleMat 4 4) = 1
    simp only [Matrix.trace_add, Matrix.trace_sub, trace_singleMat, ↓reduceIte]
    norm_num
  exact ⟨htrG, hloc.2.symm.trans htrG, hloc.1⟩

/-- The harmonic-sector Laplacian radical of `nonsemisimpleChiralHodge5` is `E₂₄ ≠ 0`. -/
theorem nonsemisimpleChiralHodge5_radical_ne_zero :
    nonsemisimpleChiralHodge5.laplacianRad = singleMat 2 4 ∧
      nonsemisimpleChiralHodge5.laplacianRad ≠ 0 := by
  have heq : nonsemisimpleChiralHodge5.laplacianRad = singleMat 2 4 := by
    unfold ChiralHodgeDrazin.laplacianRad
    rw [nsh5_harmonicProj_eq]
    change ((singleMat 1 0 + singleMat 3 4) * (singleMat 0 1 + singleMat 2 3) +
        (singleMat 0 1 + singleMat 2 3) * (singleMat 1 0 + singleMat 3 4)) *
        (singleMat 2 2 + singleMat 3 3 + singleMat 4 4) = singleMat 2 4
    rw [nsh5_laplacian_eq]
    simp only [mul_add, add_mul, singleMat_mul_singleMat, ↓reduceIte, Fin.reduceEq,
      add_zero, zero_add]
  exact ⟨heq, heq ▸ singleMat_ne_zero 2 4⟩

/-- Peirce curvature on `nonsemisimpleChiralHodge5` detects the nilpotent radical `E₂₄`
    as an exact double pole `1 / z²` in the radical resolvent pairing. -/
theorem nonsemisimpleChiralHodge5_peirce_double_pole (z : ℝ) :
    let A : Matrix (Fin 5) (Fin 5) ℝ := singleMat 0 2
    let B : Matrix (Fin 5) (Fin 5) ℝ := singleMat 4 0
    let Q := nonsemisimpleChiralHodge5.harmonicProj
    let N := nonsemisimpleChiralHodge5.laplacianRad
    peirceHarmonicCurvature Q A B = singleMat 4 2 ∧
      Matrix.trace (peirceHarmonicCurvature Q A B * Q) = 0 ∧
      Matrix.trace (peirceHarmonicCurvature Q A B * (N * Q)) = 1 ∧
      Matrix.trace (peirceHarmonicCurvature Q A B * harmonicRadResolvent N Q 2 z) = 1 / z ^ 2 := by
  intro A B Q N
  have hQ : Q = singleMat 2 2 + singleMat 3 3 + singleMat 4 4 := nsh5_harmonicProj_eq
  have h1Q : 1 - Q = singleMat 0 0 + singleMat 1 1 := by
    rw [hQ, one_fin5_eq_singleMat]
    abel
  have hN : N = singleMat 2 4 := nonsemisimpleChiralHodge5_radical_ne_zero.1
  have hcurv : peirceHarmonicCurvature Q A B = singleMat 4 2 := by
    unfold peirceHarmonicCurvature
    rw [h1Q, hQ]
    simp only [A, B, mul_add, add_mul, singleMat_mul_singleMat, ↓reduceIte, Fin.reduceEq,
      add_zero, zero_add, zero_mul, sub_zero]
  have hm0 : Matrix.trace (peirceHarmonicCurvature Q A B * Q) = 0 := by
    rw [hcurv, hQ]
    simp only [mul_add, singleMat_mul_singleMat, ↓reduceIte, Fin.reduceEq, add_zero,
      trace_singleMat]
  have hm1 : Matrix.trace (peirceHarmonicCurvature Q A B * (N * Q)) = 1 := by
    rw [hcurv, hN, hQ]
    simp only [mul_add, singleMat_mul_singleMat, ↓reduceIte, Fin.reduceEq, add_zero, zero_add,
      trace_singleMat]
  have hjet :
      Matrix.trace (peirceHarmonicCurvature Q A B * harmonicRadResolvent N Q 2 z) = 1 / z ^ 2 := by
    rw [peirceHarmonicCurvature_jet_resolvent N Q A B 2 z, Finset.sum_range_succ,
        Finset.sum_range_one]
    simp only [pow_zero, one_mul, pow_one, hm0, zero_div, hm1, zero_add]
  exact ⟨hcurv, hm0, hm1, hjet⟩

/-! ## 5. Chiral Perturbations, Curvature Parity Selection & SUSY Berezinian Scaling -/

/-- An odd chiral perturbation `(d', δ')` of a `ChiralHodgeDiracDatum R`,
    preserving `Γ`-anticommutation `Γ V = -V Γ`. -/
structure ChiralHodgePerturbation {R : Type*} [Ring R] (H : ChiralHodgeDiracDatum R) where
  d' : R
  δ' : R
  gamma_anticomm_d' : H.Γ * d' = -(d' * H.Γ)
  gamma_anticomm_delta' : H.Γ * δ' = -(δ' * H.Γ)

namespace ChiralHodgePerturbation

variable {R : Type*} [Ring R] {H : ChiralHodgeDiracDatum R} (pert : ChiralHodgePerturbation H)

/-- Total odd perturbation `V = d' + δ'`. -/
def V : R := pert.d' + pert.δ'

/-- Perturbed Dirac–Hodge operator `D_V = D + V`. -/
def diracPert : R := H.dirac + pert.V

/-- Perturbed Hodge Laplacian `Δ_V = (D + V)²`. -/
def laplacianPert : R := pert.diracPert * pert.diracPert

theorem gamma_anticomm_V : H.Γ * pert.V = -(pert.V * H.Γ) := by
  unfold V
  rw [mul_add, add_mul, pert.gamma_anticomm_d', pert.gamma_anticomm_delta', neg_add]

theorem gamma_anticomm_diracPert : H.Γ * pert.diracPert = -(pert.diracPert * H.Γ) := by
  unfold diracPert
  rw [mul_add, add_mul, H.gamma_anticomm_dirac, pert.gamma_anticomm_V, neg_add]

/-- The perturbed Hodge Laplacian `Δ_V = (D + V)²` remains chirally even. -/
theorem gamma_comm_laplacianPert : H.Γ * pert.laplacianPert = pert.laplacianPert * H.Γ := by
  unfold laplacianPert
  calc
    H.Γ * (pert.diracPert * pert.diracPert)
        = (H.Γ * pert.diracPert) * pert.diracPert := by rw [mul_assoc]
    _ = (-(pert.diracPert * H.Γ)) * pert.diracPert := by rw [pert.gamma_anticomm_diracPert]
    _ = -(pert.diracPert * (H.Γ * pert.diracPert)) := by rw [neg_mul, mul_assoc]
    _ = -(pert.diracPert * (-(pert.diracPert * H.Γ))) := by rw [pert.gamma_anticomm_diracPert]
    _ = (pert.diracPert * pert.diracPert) * H.Γ := by rw [mul_neg, neg_neg, mul_assoc]

end ChiralHodgePerturbation

/-- All four Drazin Peirce blocks of the perturbed Hodge Laplacian `Δ_V` commute with `Γ`. -/
theorem gamma_comm_peirce_blocks {R : Type*} [Ring R] (C : ChiralHodgeDrazin R)
    (pert : ChiralHodgePerturbation C.toChiralHodgeDiracDatum) :
    C.Γ * (C.activeProj * pert.laplacianPert * C.activeProj) =
        (C.activeProj * pert.laplacianPert * C.activeProj) * C.Γ ∧
      C.Γ * (C.activeProj * pert.laplacianPert * C.harmonicProj) =
        (C.activeProj * pert.laplacianPert * C.harmonicProj) * C.Γ ∧
      C.Γ * (C.harmonicProj * pert.laplacianPert * C.activeProj) =
        (C.harmonicProj * pert.laplacianPert * C.activeProj) * C.Γ ∧
      C.Γ * (C.harmonicProj * pert.laplacianPert * C.harmonicProj) =
        (C.harmonicProj * pert.laplacianPert * C.harmonicProj) * C.Γ := by
  have hblk : ∀ X Y : R, C.Γ * X = X * C.Γ → C.Γ * Y = Y * C.Γ →
      C.Γ * (X * pert.laplacianPert * Y) = (X * pert.laplacianPert * Y) * C.Γ := by
    intro X Y hX hY
    calc
      C.Γ * (X * pert.laplacianPert * Y)
          = (C.Γ * X) * pert.laplacianPert * Y := by simp only [mul_assoc]
      _ = X * (C.Γ * pert.laplacianPert) * Y := by rw [hX]; simp only [mul_assoc]
      _ = X * pert.laplacianPert * (C.Γ * Y) := by
            rw [pert.gamma_comm_laplacianPert]; simp only [mul_assoc]
      _ = (X * pert.laplacianPert * Y) * C.Γ := by rw [hY]; simp only [mul_assoc]
  exact ⟨hblk _ _ C.gamma_comm_activeProj C.gamma_comm_activeProj,
    hblk _ _ C.gamma_comm_activeProj C.gamma_comm_harmonicProj,
    hblk _ _ C.gamma_comm_harmonicProj C.gamma_comm_activeProj,
    hblk _ _ C.gamma_comm_harmonicProj C.gamma_comm_harmonicProj⟩

/-- McKean–Singer vanishing persists for arbitrary odd chiral perturbations: `Tr(Γ Δ_V) = 0`. -/
theorem supertrace_laplacianPert_zero {n : Type*} [Fintype n] [DecidableEq n]
    (H : ChiralHodgeDiracDatum (Matrix n n ℝ)) (pert : ChiralHodgePerturbation H) :
    Matrix.trace (H.Γ * pert.laplacianPert) = 0 := by
  have htr : Matrix.trace (H.Γ * pert.laplacianPert) = -Matrix.trace (H.Γ * pert.laplacianPert) := by
    unfold ChiralHodgePerturbation.laplacianPert
    calc
      Matrix.trace (H.Γ * (pert.diracPert * pert.diracPert))
          = Matrix.trace ((H.Γ * pert.diracPert) * pert.diracPert) := by rw [← mul_assoc]
      _ = Matrix.trace ((-(pert.diracPert * H.Γ)) * pert.diracPert) := by
            rw [pert.gamma_anticomm_diracPert]
      _ = -Matrix.trace (pert.diracPert * (H.Γ * pert.diracPert)) := by
            rw [neg_mul, Matrix.trace_neg, mul_assoc]
      _ = -Matrix.trace ((H.Γ * pert.diracPert) * pert.diracPert) := by
            rw [Matrix.trace_mul_comm pert.diracPert _]
      _ = -Matrix.trace (H.Γ * (pert.diracPert * pert.diracPert)) := by rw [mul_assoc]
  exact add_self_eq_zero.mp (eq_neg_iff_add_eq_zero.mp htr)

/-- If `Γ` commutes with `Q`, `A`, and `B`, then `Γ` commutes with the Peirce curvature `Ω_Q(A, B)`. -/
theorem gamma_comm_peirceHarmonicCurvature {R : Type*} [Ring R] (Γ Q A B : R)
    (hQ : Γ * Q = Q * Γ) (hA : Γ * A = A * Γ) (hB : Γ * B = B * Γ) :
    Γ * peirceHarmonicCurvature Q A B = peirceHarmonicCurvature Q A B * Γ := by
  have h1Q : Γ * (1 - Q) = (1 - Q) * Γ := by
    rw [mul_sub, sub_mul, mul_one, one_mul, hQ]
  have hterm : ∀ X Y : R, Γ * X = X * Γ → Γ * Y = Y * Γ →
      Γ * (Q * X * (1 - Q) * Y * Q) = (Q * X * (1 - Q) * Y * Q) * Γ := by
    intro X Y hX hY
    calc
      Γ * (Q * X * (1 - Q) * Y * Q)
          = (Γ * Q) * X * (1 - Q) * Y * Q := by simp only [mul_assoc]
      _ = Q * (Γ * X) * (1 - Q) * Y * Q := by rw [hQ]; simp only [mul_assoc]
      _ = Q * X * (Γ * (1 - Q)) * Y * Q := by rw [hX]; simp only [mul_assoc]
      _ = Q * X * (1 - Q) * (Γ * Y) * Q := by rw [h1Q]; simp only [mul_assoc]
      _ = Q * X * (1 - Q) * Y * (Γ * Q) := by rw [hY]; simp only [mul_assoc]
      _ = (Q * X * (1 - Q) * Y * Q) * Γ := by rw [hQ]; simp only [mul_assoc]
  unfold peirceHarmonicCurvature
  rw [mul_sub, sub_mul, hterm B A hB hA, hterm A B hA hB]

private lemma anticomm_pow_odd {R : Type*} [Ring R] {Γ X : R} (h : Γ * X = -(X * Γ)) (m : ℕ) :
    Γ * X ^ (2 * m + 1) = -(X ^ (2 * m + 1) * Γ) := by
  induction m with
  | zero => simpa using h
  | succ m ih =>
    have hexp : 2 * (m + 1) + 1 = (2 * m + 1) + 1 + 1 := by omega
    rw [hexp, pow_succ, pow_succ]
    calc
      Γ * (X ^ (2 * m + 1) * X * X)
          = (Γ * X ^ (2 * m + 1)) * X * X := by simp only [mul_assoc]
      _ = (-(X ^ (2 * m + 1) * Γ)) * X * X := by rw [ih]
      _ = -(X ^ (2 * m + 1) * (Γ * X) * X) := by simp only [neg_mul, mul_assoc]
      _ = -(X ^ (2 * m + 1) * (-(X * Γ)) * X) := by rw [h]
      _ = X ^ (2 * m + 1) * X * (Γ * X) := by simp only [mul_neg, neg_mul, neg_neg, mul_assoc]
      _ = X ^ (2 * m + 1) * X * (-(X * Γ)) := by rw [h]
      _ = -(X ^ (2 * m + 1) * X * X * Γ) := by simp only [mul_neg, mul_assoc]

/-- Chiral parity selection rule: for chirally even transport directions `A, B`,
    every odd nilpotent jet moment `Tr(Γ Ω_Q(A, B) (D Q)^(2m+1) Q)` vanishes identically. -/
theorem chiral_peirceCurvature_odd_jet_zero {n : Type*} [Fintype n] [DecidableEq n]
    (C : ChiralHodgeDrazin (Matrix n n ℝ)) (A B : Matrix n n ℝ)
    (hA : C.Γ * A = A * C.Γ) (hB : C.Γ * B = B * C.Γ) (m : ℕ) :
    Matrix.trace
      (C.Γ * peirceHarmonicCurvature C.harmonicProj A B *
        ((C.dirac * C.harmonicProj) ^ (2 * m + 1) * C.harmonicProj)) = 0 := by
  have hΩ : C.Γ * peirceHarmonicCurvature C.harmonicProj A B =
      peirceHarmonicCurvature C.harmonicProj A B * C.Γ :=
    gamma_comm_peirceHarmonicCurvature C.Γ C.harmonicProj A B C.gamma_comm_harmonicProj hA hB
  have hDQ : C.Γ * (C.dirac * C.harmonicProj) = -((C.dirac * C.harmonicProj) * C.Γ) := by
    rw [← mul_assoc, C.gamma_anticomm_dirac, neg_mul, mul_assoc, C.gamma_comm_harmonicProj,
        ← mul_assoc]
  have hodd :
      C.Γ * ((C.dirac * C.harmonicProj) ^ (2 * m + 1) * C.harmonicProj) =
        -(((C.dirac * C.harmonicProj) ^ (2 * m + 1) * C.harmonicProj) * C.Γ) := by
    rw [← mul_assoc, anticomm_pow_odd hDQ m, neg_mul, mul_assoc, C.gamma_comm_harmonicProj,
        ← mul_assoc]
  let Ω := peirceHarmonicCurvature C.harmonicProj A B
  let M := (C.dirac * C.harmonicProj) ^ (2 * m + 1) * C.harmonicProj
  have htr : Matrix.trace (C.Γ * Ω * M) = -Matrix.trace (C.Γ * Ω * M) := by
    calc
      Matrix.trace (C.Γ * Ω * M)
          = Matrix.trace (Ω * (C.Γ * M)) := by rw [hΩ, mul_assoc]
      _ = Matrix.trace (Ω * (-(M * C.Γ))) := by rw [hodd]
      _ = -Matrix.trace ((Ω * M) * C.Γ) := by rw [mul_neg, Matrix.trace_neg, ← mul_assoc]
      _ = -Matrix.trace (C.Γ * (Ω * M)) := by rw [Matrix.trace_mul_comm (Ω * M) C.Γ]
      _ = -Matrix.trace (C.Γ * Ω * M) := by rw [← mul_assoc]
  exact add_self_eq_zero.mp (eq_neg_iff_add_eq_zero.mp htr)

private lemma scalar_det_scale_comm (c p m : ℝ) (a b : ℕ) (h : p = m) :
    (c ^ a * p) * c ^ b = (c ^ b * m) * c ^ a := by
  rw [h]
  ring

/-- Supersymmetric Block Berezinian Scaling Law (division-free form):
    `det(z I_+ - δ d) * z^{|ι_-|} = det(z I_- - d δ) * z^{|ι_+|}` for every `z ≠ 0`. -/
theorem susy_block_berezinian_scaling
    {ιPlus ιMinus : Type*} [Fintype ιPlus] [Fintype ιMinus]
    [DecidableEq ιPlus] [DecidableEq ιMinus]
    (d : Matrix ιMinus ιPlus ℝ) (δ : Matrix ιPlus ιMinus ℝ) {z : ℝ} (hz : z ≠ 0) :
    Matrix.det (z • (1 : Matrix ιPlus ιPlus ℝ) - δ * d) * z ^ Fintype.card ιMinus =
      Matrix.det (z • (1 : Matrix ιMinus ιMinus ℝ) - d * δ) * z ^ Fintype.card ιPlus := by
  have h1 : z • (1 : Matrix ιPlus ιPlus ℝ) - δ * d = z • (1 - (z⁻¹ • δ) * d) := by
    rw [smul_sub, Matrix.smul_mul, smul_smul, mul_inv_cancel₀ hz, one_smul]
  have h2 : z • (1 : Matrix ιMinus ιMinus ℝ) - d * δ = z • (1 - d * (z⁻¹ • δ)) := by
    rw [smul_sub, Matrix.mul_smul, smul_smul, mul_inv_cancel₀ hz, one_smul]
  rw [h1, h2, Matrix.det_smul, Matrix.det_smul]
  exact scalar_det_scale_comm z _ _ (Fintype.card ιPlus) (Fintype.card ιMinus)
    (Matrix.det_one_sub_mul_comm (z⁻¹ • δ) d)

/-- Division form of the supersymmetric block Berezinian scaling law:
    `det(z I_+ - δ d) / det(z I_- - d δ) = z^{|ι_+|} / z^{|ι_-|}`. -/
theorem susy_block_berezinian_scaling_div
    {ιPlus ιMinus : Type*} [Fintype ιPlus] [Fintype ιMinus]
    [DecidableEq ιPlus] [DecidableEq ιMinus]
    (d : Matrix ιMinus ιPlus ℝ) (δ : Matrix ιPlus ιMinus ℝ) {z : ℝ} (hz : z ≠ 0)
    (hden : Matrix.det (z • (1 : Matrix ιMinus ιMinus ℝ) - d * δ) ≠ 0) :
    Matrix.det (z • (1 : Matrix ιPlus ιPlus ℝ) - δ * d) /
        Matrix.det (z • (1 : Matrix ιMinus ιMinus ℝ) - d * δ) =
      z ^ Fintype.card ιPlus / z ^ Fintype.card ιMinus := by
  have hpow : z ^ Fintype.card ιMinus ≠ 0 := pow_ne_zero _ hz
  exact (div_eq_div_iff hden hpow).mpr ((susy_block_berezinian_scaling d δ hz).trans (mul_comm _ _))

/-! ## 6. Radical Pole Cancellation, Todd–Bernoulli Coincidence & `3 × 3` Index-3 Witness -/

/-- Every positive power of the Hodge Laplacian has vanishing chiral supertrace:
    `Tr(Γ Δ^(m+1)) = 0` for all `m : ℕ` (no self-adjointness or semisimplicity assumed). -/
theorem chiral_hodge_laplacian_pow_supertrace_zero {n : Type*} [Fintype n] [DecidableEq n]
    (C : ChiralHodgeDrazin (Matrix n n ℝ)) (m : ℕ) :
    Matrix.trace (C.Γ * C.laplacian ^ (m + 1)) = 0 := by
  have hfac : C.laplacian ^ (m + 1) = C.dirac * (C.dirac * C.laplacian ^ m) := by
    rw [← mul_assoc, C.dirac_sq_eq_laplacian, ← pow_succ']
  have htr :
      Matrix.trace (C.Γ * C.laplacian ^ (m + 1)) =
        -Matrix.trace (C.Γ * C.laplacian ^ (m + 1)) := by
    calc
      Matrix.trace (C.Γ * C.laplacian ^ (m + 1))
          = Matrix.trace (C.Γ * (C.dirac * (C.dirac * C.laplacian ^ m))) := by rw [hfac]
      _ = Matrix.trace ((C.Γ * C.dirac) * (C.dirac * C.laplacian ^ m)) := by rw [← mul_assoc]
      _ = Matrix.trace ((-(C.dirac * C.Γ)) * (C.dirac * C.laplacian ^ m)) := by
            rw [C.gamma_anticomm_dirac]
      _ = -Matrix.trace (C.dirac * (C.Γ * (C.dirac * C.laplacian ^ m))) := by
            rw [neg_mul, Matrix.trace_neg, mul_assoc]
      _ = -Matrix.trace ((C.Γ * (C.dirac * C.laplacian ^ m)) * C.dirac) := by
            rw [Matrix.trace_mul_comm C.dirac _]
      _ = -Matrix.trace (C.Γ * (C.dirac * (C.laplacian ^ m * C.dirac))) := by
            simp only [mul_assoc]
      _ = -Matrix.trace (C.Γ * (C.dirac * (C.dirac * C.laplacian ^ m))) := by
            rw [← C.dirac_comm_laplacian_pow m]
      _ = -Matrix.trace (C.Γ * C.laplacian ^ (m + 1)) := by rw [← hfac]
  exact add_self_eq_zero.mp (eq_neg_iff_add_eq_zero.mp htr)

/-- Every higher radical Hodge–Laplacian moment has vanishing chiral supertrace:
    `Tr(Γ N^(m+1) Q) = 0`. -/
theorem chiral_hodge_radical_pow_supertrace_zero {n : Type*} [Fintype n] [DecidableEq n]
    (C : ChiralHodgeDrazin (Matrix n n ℝ)) (m : ℕ) :
    Matrix.trace (C.Γ * (C.laplacianRad ^ (m + 1) * C.harmonicProj)) = 0 := by
  rw [← (chiral_hodge_laplacian_pow_localization C m).2]
  exact chiral_hodge_laplacian_pow_supertrace_zero C m

/-- Global higher-pole cancellation in the chiral radical resolvent supertrace:
    for any Drazin index `k ≥ 1`, all poles `z⁻², …, z⁻ᵏ` cancel, leaving `Tr(Γ) / z`. -/
theorem chiral_radical_resolvent_supertrace_eq_simple_pole {n : Type*} [Fintype n] [DecidableEq n]
    (C : ChiralHodgeDrazin (Matrix n n ℝ)) (hk : 1 ≤ C.k) (z : ℝ) :
    Matrix.trace (C.Γ * harmonicRadResolvent C.laplacianRad C.harmonicProj C.k z) =
      Matrix.trace C.Γ / z := by
  obtain ⟨k', hk'⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : C.k ≠ 0)
  rw [hk', harmonicRadResolvent, Finset.mul_sum, Matrix.trace_sum, Finset.sum_range_succ']
  have hrest :
      ∑ m ∈ Finset.range k',
          Matrix.trace
            (C.Γ * ((z ^ (m + 1 + 1))⁻¹ • (C.laplacianRad ^ (m + 1) * C.harmonicProj))) = 0 := by
    refine Finset.sum_eq_zero fun m _ => ?_
    rw [Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul,
        chiral_hodge_radical_pow_supertrace_zero C m, mul_zero]
  rw [hrest, zero_add, pow_zero, one_mul, pow_one, Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul,
      ← (chiral_hodge_mckean_singer_localization C).2, div_eq_mul_inv, mul_comm]

/-- Exact coincidence of truncated Todd (`bernoulli'`) and Bernoulli (`bernoulli`)
    chiral Peirce curvature jets for chirally even transport directions `A, B`. -/
theorem chiral_todd_eq_bernoulli_curvature_jet {n : Type*} [Fintype n] [DecidableEq n]
    (C : ChiralHodgeDrazin (Matrix n n ℝ)) (A B : Matrix n n ℝ)
    (hA : C.Γ * A = A * C.Γ) (hB : C.Γ * B = B * C.Γ) (K : ℕ) :
    ∑ j ∈ Finset.range K,
        ((bernoulli' j : ℝ) / (j.factorial : ℝ)) *
          Matrix.trace (C.Γ * peirceHarmonicCurvature C.harmonicProj A B *
            ((C.dirac * C.harmonicProj) ^ j * C.harmonicProj)) =
      ∑ j ∈ Finset.range K,
        ((bernoulli j : ℝ) / (j.factorial : ℝ)) *
          Matrix.trace (C.Γ * peirceHarmonicCurvature C.harmonicProj A B *
            ((C.dirac * C.harmonicProj) ^ j * C.harmonicProj)) := by
  refine Finset.sum_congr rfl fun j _ => ?_
  by_cases hj : j = 1
  · subst hj
    have h0 := chiral_peirceCurvature_odd_jet_zero C A B hA hB 0
    have h0' :
        Matrix.trace (C.Γ * peirceHarmonicCurvature C.harmonicProj A B *
          ((C.dirac * C.harmonicProj) ^ 1 * C.harmonicProj)) = 0 := by
      simpa using h0
    rw [h0', mul_zero, mul_zero]
  · rw [bernoulli_eq_bernoulli'_of_ne_one hj]

private lemma one_fin3_eq_singleMat :
    (1 : Matrix (Fin 3) (Fin 3) ℝ) = singleMat 0 0 + singleMat 1 1 + singleMat 2 2 := by
  ext i j
  match i, j with
  | 0, 0 | 0, 1 | 0, 2
  | 1, 0 | 1, 1 | 1, 2
  | 2, 0 | 2, 1 | 2, 2 => simp [singleMat]

/-- Concrete `3 × 3` nonsemisimple chiral Hodge–Dirac datum (`d = E₁₀`, `δ = E₂₁`,
    `Γ = diag(1, -1, 1)`, `ΔD = 0`, `k = 2`), giving `D = E₁₀ + E₂₁` (`D³ = 0`)
    and `Δ = E₂₀ ≠ 0` (`Δ² = 0`). -/
def nonsemisimpleDirac3 : ChiralHodgeDrazin (Matrix (Fin 3) (Fin 3) ℝ) where
  d := singleMat 1 0
  δ := singleMat 2 1
  Γ := singleMat 0 0 - singleMat 1 1 + singleMat 2 2
  d_sq := by simp [singleMat_mul_singleMat]
  delta_sq := by simp [singleMat_mul_singleMat]
  gamma_sq := by
    rw [one_fin3_eq_singleMat]
    simp only [mul_add, add_mul, mul_sub, sub_mul, singleMat_mul_singleMat,
      ↓reduceIte, Fin.reduceEq, add_zero, zero_add, sub_zero, zero_sub, sub_neg_eq_add]
  gamma_anticomm_d := by
    simp only [mul_add, add_mul, mul_sub, sub_mul, singleMat_mul_singleMat,
      ↓reduceIte, Fin.reduceEq, add_zero, sub_zero, zero_sub]
  gamma_anticomm_delta := by
    simp only [mul_add, add_mul, mul_sub, sub_mul, singleMat_mul_singleMat,
      ↓reduceIte, Fin.reduceEq, add_zero, zero_add, sub_zero, zero_sub]
    abel
  ΔD := 0
  k := 2
  comm_ΔD := by simp
  drazin_ΔD := by simp
  nilpotent_rad := by
    have hlap :
        (singleMat (1 : Fin 3) 0 * singleMat 2 1 + singleMat 2 1 * singleMat 1 0) =
          singleMat 2 0 := by
      simp only [singleMat_mul_singleMat, ↓reduceIte, Fin.reduceEq, zero_add]
    change ((singleMat 1 0 * singleMat 2 1 + singleMat 2 1 * singleMat 1 0) *
      (1 - (singleMat 1 0 * singleMat 2 1 + singleMat 2 1 * singleMat 1 0) * 0)) ^ 2 = 0
    rw [mul_zero, sub_zero, mul_one, hlap, sq, singleMat_mul_singleMat]
    simp
  comm_gamma_ΔD := by simp
  comm_dirac_ΔD := by simp

/-- Non-vacuity certification of `nonsemisimpleDirac3`:
    `Δ = E₂₀ ≠ 0`, `D³ = 0`, radical resolvent supertrace collapses to `1 / z`,
    while chirally even `Ω = E₀₂` kills the odd `D` jet (`0`) and detects the even `Δ` jet (`1`). -/
theorem nonsemisimpleDirac3_witness (z : ℝ) :
    let Ω : Matrix (Fin 3) (Fin 3) ℝ := singleMat 0 2
    nonsemisimpleDirac3.laplacian = singleMat 2 0 ∧
      nonsemisimpleDirac3.laplacian ≠ 0 ∧
      nonsemisimpleDirac3.dirac ^ 3 = 0 ∧
      Matrix.trace
        (nonsemisimpleDirac3.Γ *
          harmonicRadResolvent nonsemisimpleDirac3.laplacianRad
            nonsemisimpleDirac3.harmonicProj 2 z) = 1 / z ∧
      nonsemisimpleDirac3.Γ * Ω = Ω * nonsemisimpleDirac3.Γ ∧
      Matrix.trace (nonsemisimpleDirac3.Γ * Ω * nonsemisimpleDirac3.dirac) = 0 ∧
      Matrix.trace (nonsemisimpleDirac3.Γ * Ω * nonsemisimpleDirac3.laplacian) = 1 := by
  intro Ω
  have hlap : nonsemisimpleDirac3.laplacian = singleMat 2 0 := by
    change singleMat (1 : Fin 3) 0 * singleMat 2 1 + singleMat 2 1 * singleMat 1 0 = singleMat 2 0
    simp only [singleMat_mul_singleMat, ↓reduceIte, Fin.reduceEq, zero_add]
  have hD3 : nonsemisimpleDirac3.dirac ^ 3 = 0 := by
    have hD2 : nonsemisimpleDirac3.dirac * nonsemisimpleDirac3.dirac = singleMat 2 0 := by
      rw [nonsemisimpleDirac3.dirac_sq_eq_laplacian, hlap]
    rw [pow_succ, sq, hD2]
    change singleMat (2 : Fin 3) 0 * (singleMat 1 0 + singleMat 2 1) = 0
    simp only [mul_add, singleMat_mul_singleMat, Fin.reduceEq, ↓reduceIte, add_zero]
  have htrG : Matrix.trace nonsemisimpleDirac3.Γ = 1 := by
    change Matrix.trace (singleMat (0 : Fin 3) 0 - singleMat 1 1 + singleMat 2 2) = 1
    simp only [Matrix.trace_add, Matrix.trace_sub, trace_singleMat, ↓reduceIte]
    norm_num
  have hres :
      Matrix.trace
        (nonsemisimpleDirac3.Γ *
          harmonicRadResolvent nonsemisimpleDirac3.laplacianRad
            nonsemisimpleDirac3.harmonicProj 2 z) = 1 / z := by
    have h := chiral_radical_resolvent_supertrace_eq_simple_pole nonsemisimpleDirac3
      (by decide : 1 ≤ nonsemisimpleDirac3.k) z
    change Matrix.trace
      (nonsemisimpleDirac3.Γ *
        harmonicRadResolvent nonsemisimpleDirac3.laplacianRad
          nonsemisimpleDirac3.harmonicProj 2 z) = Matrix.trace nonsemisimpleDirac3.Γ / z at h
    rw [h, htrG]
  have hΩ_comm : nonsemisimpleDirac3.Γ * Ω = Ω * nonsemisimpleDirac3.Γ := by
    change (singleMat (0 : Fin 3) 0 - singleMat 1 1 + singleMat 2 2) * singleMat 0 2 =
      singleMat 0 2 * (singleMat 0 0 - singleMat 1 1 + singleMat 2 2)
    simp only [add_mul, sub_mul, mul_add, mul_sub, singleMat_mul_singleMat,
      ↓reduceIte, Fin.reduceEq, add_zero, zero_add, sub_zero]
  have hΓΩ : nonsemisimpleDirac3.Γ * Ω = singleMat 0 2 := by
    change (singleMat (0 : Fin 3) 0 - singleMat 1 1 + singleMat 2 2) * singleMat 0 2 = singleMat 0 2
    simp only [add_mul, sub_mul, singleMat_mul_singleMat,
      ↓reduceIte, Fin.reduceEq, add_zero, sub_zero]
  have hodd : Matrix.trace (nonsemisimpleDirac3.Γ * Ω * nonsemisimpleDirac3.dirac) = 0 := by
    rw [hΓΩ]
    change Matrix.trace (singleMat (0 : Fin 3) 2 * (singleMat 1 0 + singleMat 2 1)) = 0
    simp only [mul_add, singleMat_mul_singleMat, ↓reduceIte, Fin.reduceEq, zero_add,
      trace_singleMat]
  have heven : Matrix.trace (nonsemisimpleDirac3.Γ * Ω * nonsemisimpleDirac3.laplacian) = 1 := by
    rw [hΓΩ, hlap]
    simp only [singleMat_mul_singleMat, ↓reduceIte, trace_singleMat]
  exact ⟨hlap, hlap ▸ singleMat_ne_zero 2 0, hD3, hres, hΩ_comm, hodd, heven⟩

/-- Non-commutativity witness on the `3 × 3` nilpotent chiral Dirac triple (`d δ = 0 ≠ E₂₀ = δ d`). -/
theorem nonsemisimpleDirac3_noncomm :
    ∃ A B : Matrix (Fin 3) (Fin 3) ℝ, A * B ≠ B * A := by
  refine ⟨nonsemisimpleDirac3.d, nonsemisimpleDirac3.δ, ?_⟩
  intro h
  have hh := congrFun (congrFun h 2) 0
  simp only [nonsemisimpleDirac3, singleMat_mul_singleMat, Fin.reduceEq, ↓reduceIte] at hh
  simp [singleMat] at hh

end

end InfoGeometry.Canonical.ChiralHodgeDiracDrazinBridge
