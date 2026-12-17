/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Data.Matrix.Basic
import Mathlib.LinearAlgebra.Matrix.SchurComplement
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Modular Logit, Fermi–Dirac Sigmoid Horizon, and Potapov–Ginzburg Dual Schur Identities

This module connects two core analytical/algebraic structures in native Mathlib `v4.36.0`:

1. **Modular Logit ↔ Fermi–Dirac Sigmoid ↔ Kato Horizon `Υ = tanh²(K / 2)`**:
   - Defines `fermiSigmoid K := (1 + Real.exp K)⁻¹` and `modularLogit ρ := Real.log ((1 - ρ) / ρ)`.
   - Proves mutual inversion (`modularLogit_fermiSigmoid`, `fermiSigmoid_modularLogit`),
     exact hyperbolic-tangent polarization (`blochPolarization_eq_neg_tanh`:
     `2 * fermiSigmoid K - 1 = -Real.tanh (K / 2)`),
     the Kato horizon identity (`katoUpsilon_eq_tanh_sq`:
     `(2 * fermiSigmoid K - 1) ^ 2 = Real.tanh (K / 2) ^ 2`),
     exact horizon characterization (`katoUpsilon_zero_iff_horizon`: vanishes iff `K = 0`),
     and the exact derivative / Fermi-edge variance law (`fermiSigmoid_hasDerivAt`,
     `fermiVariance_eq_quarter_one_sub_kato`).
2. **Dual Schur-Complement & Potapov–Ginzburg Determinant Identities**:
   - Over any commutative ring `R`, establishes the dual Schur determinant relation
     `schur_det_dual_eq`: `det A * det (D - C * ⅟A * B) = det D * det (A - B * ⅟D * C)`,
     the Sylvester / Weinstein–Aronszajn identity `weinstein_aronszajn_det`:
     `det (1 + B * C) = det (1 + C * B)`, and the Potapov–Ginzburg block determinant laws:
     `det (potapovGinzburgBlock A B C D) * det D = det A` and
     `det (potapovGinzburgBlock A B C D) * det (D - C * ⅟A * B) = det (A - B * ⅟D * C)`.
-/

namespace InfoGeometry.OperatorAlgebra.ModularLogitKatoBerezinianBridge

section ModularLogitHorizon

/-- Fermi–Dirac occupation / logistic sigmoid `σ(-K) = (1 + exp K)⁻¹`. -/
noncomputable def fermiSigmoid (K : ℝ) : ℝ :=
  (1 + Real.exp K)⁻¹

/-- Tomita–Takesaki modular Hamiltonian `K = log((1 - ρ) / ρ) = -logit(ρ)`. -/
noncomputable def modularLogit (ρ : ℝ) : ℝ :=
  Real.log ((1 - ρ) / ρ)

theorem fermiSigmoid_pos (K : ℝ) : 0 < fermiSigmoid K := by
  unfold fermiSigmoid
  positivity

theorem fermiSigmoid_lt_one (K : ℝ) : fermiSigmoid K < 1 := by
  unfold fermiSigmoid
  have hexp : 0 < Real.exp K := Real.exp_pos K
  exact inv_lt_one_of_one_lt₀ (by linarith)

/-- Exact inverse `modularLogit (fermiSigmoid K) = K` for all `K : ℝ`. -/
theorem modularLogit_fermiSigmoid (K : ℝ) : modularLogit (fermiSigmoid K) = K := by
  unfold modularLogit fermiSigmoid
  have hpos : 0 < 1 + Real.exp K := by positivity
  have hratio : (1 - (1 + Real.exp K)⁻¹) / (1 + Real.exp K)⁻¹ = Real.exp K := by
    field_simp
    ring
  rw [hratio, Real.log_exp]

/-- Exact inverse `fermiSigmoid (modularLogit ρ) = ρ` on the interior `(0, 1)`. -/
theorem fermiSigmoid_modularLogit {ρ : ℝ} (h0 : 0 < ρ) (h1 : ρ < 1) :
    fermiSigmoid (modularLogit ρ) = ρ := by
  unfold fermiSigmoid modularLogit
  have hpos : 0 < (1 - ρ) / ρ := div_pos (by linarith) h0
  rw [Real.exp_log hpos]
  field_simp
  ring

/-- Bloch / Kato squashing polarization `2 ρ - 1 = -tanh(K / 2)` for `ρ = fermiSigmoid K`. -/
theorem blochPolarization_eq_neg_tanh (K : ℝ) :
    2 * fermiSigmoid K - 1 = -Real.tanh (K / 2) := by
  unfold fermiSigmoid
  rw [Real.tanh_eq_sinh_div_cosh, Real.sinh_eq, Real.cosh_eq, Real.exp_neg]
  have hK : Real.exp K = Real.exp (K / 2) * Real.exp (K / 2) := by
    rw [← Real.exp_add]
    congr 1
    ring
  have he : 0 < Real.exp (K / 2) := Real.exp_pos (K / 2)
  rw [hK]
  field_simp
  ring

/-- **Kato Horizon Squashing Law**: `Υ = (2 ρ - 1)² = tanh²(K / 2)` at `ρ = fermiSigmoid K`. -/
theorem katoUpsilon_eq_tanh_sq (K : ℝ) :
    (2 * fermiSigmoid K - 1) ^ 2 = Real.tanh (K / 2) ^ 2 := by
  rw [blochPolarization_eq_neg_tanh, neg_sq]

/-- The Kato horizon `Υ = 0` occurs if and only if the modular energy gap vanishes (`K = 0`,
    equivalently `fermiSigmoid K = 1 / 2`). -/
theorem katoUpsilon_zero_iff_horizon (K : ℝ) :
    (2 * fermiSigmoid K - 1) ^ 2 = 0 ↔ K = 0 := by
  rw [sq_eq_zero_iff]
  unfold fermiSigmoid
  have hpos : 0 < 1 + Real.exp K := by positivity
  constructor
  · intro h
    have h1 : Real.exp K = 1 := by
      have h' : 2 - (1 + Real.exp K) = 0 := by
        calc
          2 - (1 + Real.exp K) = (1 + Real.exp K) * (2 * (1 + Real.exp K)⁻¹ - 1) := by
            field_simp
          _ = 0 := by rw [h, mul_zero]
      linarith
    exact Real.exp_injective (h1.trans Real.exp_zero.symm)
  · intro h
    rw [h, Real.exp_zero]
    norm_num

/-- Exact derivative `d/dK fermiSigmoid(K) = -fermiSigmoid(K) (1 - fermiSigmoid(K))`. -/
theorem fermiSigmoid_hasDerivAt (K : ℝ) :
    HasDerivAt fermiSigmoid (-(fermiSigmoid K * (1 - fermiSigmoid K))) K := by
  have hdenom : HasDerivAt (fun x : ℝ => (1 : ℝ) + Real.exp x) (Real.exp K) K :=
    (Real.hasDerivAt_exp K).const_add (1 : ℝ)
  have hinv :
      HasDerivAt (fun x : ℝ => (1 + Real.exp x)⁻¹)
        (-(Real.exp K) / (1 + Real.exp K) ^ 2) K :=
    hdenom.inv (by positivity)
  have hderiv_eq :
      -(Real.exp K) / (1 + Real.exp K) ^ 2 =
        -(fermiSigmoid K * (1 - fermiSigmoid K)) := by
    unfold fermiSigmoid
    have hpos : 0 < 1 + Real.exp K := by positivity
    field_simp
    ring
  rw [hderiv_eq] at hinv
  exact hinv

/-- Fermi-edge susceptibility variance `ρ (1 - ρ) = (1 - (2 ρ - 1)²) / 4` (localized at `K = 0`
    and vanishing at pure states `(2 ρ - 1)² = 1`). -/
theorem fermiVariance_eq_quarter_one_sub_kato (K : ℝ) :
    fermiSigmoid K * (1 - fermiSigmoid K) =
      (1 - (2 * fermiSigmoid K - 1) ^ 2) / 4 := by
  ring

end ModularLogitHorizon

section SchurDetAndPotapovGinzburg

open Matrix

/-- Block-matrix Potapov–Ginzburg transform sending `(A, B; C, D)` to
    `(A - B D⁻¹ C, B D⁻¹; -D⁻¹ C, D⁻¹)`. -/
def potapovGinzburgBlock {m n R : Type*} [Fintype m] [Fintype n]
    [DecidableEq m] [DecidableEq n] [CommRing R]
    (A : Matrix m m R) (B : Matrix m n R) (C : Matrix n m R) (D : Matrix n n R) [Invertible D] :
    Matrix (m ⊕ n) (m ⊕ n) R :=
  Matrix.fromBlocks (A - B * ⅟D * C) (B * ⅟D) (-(⅟D * C)) (⅟D)

/-- **Dual Schur-Complement Determinant Relation**:
    For invertible square diagonal blocks `A` and `D` over any `[CommRing R]`,
    `det A * det (D - C A⁻¹ B) = det D * det (A - B D⁻¹ C)`. -/
theorem schur_det_dual_eq {m n R : Type*} [Fintype m] [Fintype n]
    [DecidableEq m] [DecidableEq n] [CommRing R]
    (A : Matrix m m R) (B : Matrix m n R) (C : Matrix n m R) (D : Matrix n n R)
    [Invertible A] [Invertible D] :
    A.det * (D - C * ⅟A * B).det = D.det * (A - B * ⅟D * C).det := by
  rw [← Matrix.det_fromBlocks₁₁ A B C D, Matrix.det_fromBlocks₂₂ A B C D]

/-- **Sylvester / Weinstein–Aronszajn Determinant Identity**:
    `det (1 + B * C) = det (1 + C * B)` over any `[CommRing R]`. -/
theorem weinstein_aronszajn_det {m n R : Type*} [Fintype m] [Fintype n]
    [DecidableEq m] [DecidableEq n] [CommRing R]
    (B : Matrix m n R) (C : Matrix n m R) :
    (1 + B * C).det = (1 + C * B).det := by
  calc
    (1 + B * C).det = (1 - B * (-C)).det := by simp [Matrix.mul_neg]
    _ = (Matrix.fromBlocks (1 : Matrix m m R) B (-C) (1 : Matrix n n R)).det := by
          rw [Matrix.det_fromBlocks_one₂₂]
    _ = (1 - (-C) * B).det := by rw [Matrix.det_fromBlocks_one₁₁]
    _ = (1 + C * B).det := by simp [Matrix.neg_mul]

/-- Determinant of the Potapov–Ginzburg transform equals `det(⅟D) * det A`. -/
theorem potapovGinzburg_det {m n R : Type*} [Fintype m] [Fintype n]
    [DecidableEq m] [DecidableEq n] [CommRing R]
    (A : Matrix m m R) (B : Matrix m n R) (C : Matrix n m R) (D : Matrix n n R)
    [Invertible D] :
    (potapovGinzburgBlock A B C D).det = (⅟D).det * A.det := by
  unfold potapovGinzburgBlock
  rw [Matrix.det_fromBlocks₂₂ (A - B * ⅟D * C) (B * ⅟D) (-(⅟D * C)) (⅟D), invOf_invOf D]
  have hschur : (A - B * ⅟D * C) - (B * ⅟D) * D * (-(⅟D * C)) = A := by
    calc
      (A - B * ⅟D * C) - (B * ⅟D) * D * (-(⅟D * C))
        = (A - B * ⅟D * C) + (B * (⅟D * D) * (⅟D * C)) := by
            simp only [Matrix.mul_neg, sub_neg_eq_add, Matrix.mul_assoc]
      _ = (A - B * ⅟D * C) + (B * ⅟D * C) := by
            rw [invOf_mul_self, Matrix.mul_one, Matrix.mul_assoc]
      _ = A := sub_add_cancel _ _
  rw [hschur]

/-- **Potapov–Ginzburg Determinant Ratio Law**:
    `det(PG(A, B, C, D)) * det D = det A`. -/
theorem potapovGinzburg_det_mul_detD {m n R : Type*} [Fintype m] [Fintype n]
    [DecidableEq m] [DecidableEq n] [CommRing R]
    (A : Matrix m m R) (B : Matrix m n R) (C : Matrix n m R) (D : Matrix n n R)
    [Invertible D] :
    (potapovGinzburgBlock A B C D).det * D.det = A.det := by
  rw [potapovGinzburg_det, mul_assoc, mul_comm A.det D.det, ← mul_assoc,
    ← Matrix.det_mul, invOf_mul_self, Matrix.det_one, one_mul]

/-- **Dual Schur Ratio Law for `PG(A, B, C, D)`**:
    `det(PG(A, B, C, D)) * det (D - C A⁻¹ B) = det (A - B D⁻¹ C)` over any `[CommRing R]`. -/
theorem potapovGinzburg_det_mul_schur {m n R : Type*} [Fintype m] [Fintype n]
    [DecidableEq m] [DecidableEq n] [CommRing R]
    (A : Matrix m m R) (B : Matrix m n R) (C : Matrix n m R) (D : Matrix n n R)
    [Invertible A] [Invertible D] :
    (potapovGinzburgBlock A B C D).det * (D - C * ⅟A * B).det =
      (A - B * ⅟D * C).det := by
  rw [potapovGinzburg_det, mul_assoc, schur_det_dual_eq A B C D, ← mul_assoc,
    ← Matrix.det_mul, invOf_mul_self, Matrix.det_one, one_mul]

end SchurDetAndPotapovGinzburg

end InfoGeometry.OperatorAlgebra.ModularLogitKatoBerezinianBridge
