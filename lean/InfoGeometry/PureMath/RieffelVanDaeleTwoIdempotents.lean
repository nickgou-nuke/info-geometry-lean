/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import InfoGeometry.Canonical.FiniteMatrixTomitaPolar
import InfoGeometry.Canonical.ComplexMatrixTomitaCommutantDuality
import InfoGeometry.PureMath.BicomplexLoxodromicKreinBlock
import Mathlib.Analysis.Matrix.Normed
import Mathlib.Analysis.Normed.Algebra.Exponential
import Mathlib.Analysis.Normed.Algebra.MatrixExponential
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic

/-!
# Rieffel–Van Daele Two-Idempotent Identities, Matrix Tomita Cancellation, and Loxodromic Inversion

This module formalizes three pure-mathematics pillars without duplicating existing carriers:

1. **Abstract Ring Halmos & Rieffel–Van Daele Two-Idempotent Identities**:
   Over any associative ring `[Ring R]`, for any two idempotents `P * P = P` and `Q * Q = Q`:
   - `halmos_two_idempotents`: `(P - Q) ^ 2 + (P + Q - 1) ^ 2 = 1`.
   - `rieffel_van_daele_pauli_barrier`: `(P + Q) * (2 - (P + Q)) = (P - Q) ^ 2`
     (exact algebraic identity, strictly distinct from `1 - (P - Q) ^ 2`).
   - `rieffel_van_daele_intertwine`: `(P + Q) * (P - Q) = (P - Q) * (2 - (P + Q))`.
   - `rieffel_van_daele_pauli_barrier_witness`: explicit `Matrix (Fin 2) (Fin 2) ℝ` pair
     demonstrating the identity and showing `(P + Q) * (2 - (P + Q)) ≠ 1 - (P - Q) ^ 2`.

2. **Finite-Dimensional Matrix Tomita–Takesaki Cancellation & Suites**:
   Reusing `PositiveRealDensityFactor` (`FiniteMatrixTomitaPolar`) and
   `PositiveComplexDensityFactor` (`ComplexMatrixTomitaCommutantDuality`):
   - Real matrix Tomita: defines `modularInvSqrt` (`Δ^{-1/2}`), proves exact cancellation
     `tomita_op_comp_modular_inv_sqrt : tomitaOp F (modularInvSqrt F X) = modularConj X`,
     and bundles `matrix_tomita_takesaki_real_suite`.
   - Complex matrix Tomita: defines `tomitaAdjOpC`, proves anti-linear Hilbert–Schmidt
     adjointness `hs_inner_c_tomita_adj`, `tomita_adj_comp_tomita_c`, exact cancellation
     `tomita_op_comp_modular_inv_sqrt_c`, and bundles `matrix_tomita_takesaki_complex_suite`.

3. **Sheet-Swap Conjugation vs. Sheet-Grading on `BicomplexLoxodromicKreinBlock.M4`**:
   - `j_para_eq_p_plus_sub_p_minus`: `pPlus - pMinus = jPara`.
   - `eta4_conj_j_para`: `eta4 * jPara * eta4 = -jPara`.
   - `eta4_conj_p_plus_minus`: `eta4 * pPlus * eta4 = pMinus ∧ eta4 * pMinus * eta4 = pPlus`.
   - `exp_j_para_closed_form`:
     `NormedSpace.exp (a • jPara) = Real.cosh a • (1 : M4) + Real.sinh a • jPara`.
   - `eta4_conj_exp_j_para`:
     `eta4 * NormedSpace.exp ((t * γ) • jPara) * eta4 = NormedSpace.exp ((-(t * γ)) • jPara)`.

4. **Non-Commutativity Witnesses**:
   Explicit closed non-commutativity witnesses `mat2_real_noncomm`, `mat2_complex_noncomm`,
   and `mat4_real_noncomm`.
-/

set_option autoImplicit false

namespace InfoGeometry.PureMath.RieffelVanDaeleTwoIdempotents

noncomputable section

section TwoIdempotents

/-- Halmos two-idempotent sum-of-squares identity over any associative ring. -/
theorem halmos_two_idempotents {R : Type*} [Ring R] (P Q : R)
    (hP : P * P = P) (hQ : Q * Q = Q) :
    (P - Q) ^ 2 + (P + Q - 1) ^ 2 = 1 := by
  calc
    (P - Q) ^ 2 + (P + Q - 1) ^ 2
        = (P * P - P * Q - Q * P + Q * Q) +
            (P * P + P * Q + Q * P + Q * Q - 2 * P - 2 * Q + 1) := by
          simp only [pow_two]
          noncomm_ring
    _ = (P - P * Q - Q * P + Q) +
          (P + P * Q + Q * P + Q - 2 * P - 2 * Q + 1) := by
        rw [hP, hQ]
    _ = 1 := by noncomm_ring

/-- Rieffel–Van Daele two-idempotent identity with the exact sign `(P - Q) ^ 2`. -/
theorem rieffel_van_daele_pauli_barrier {R : Type*} [Ring R] (P Q : R)
    (hP : P * P = P) (hQ : Q * Q = Q) :
    (P + Q) * (2 - (P + Q)) = (P - Q) ^ 2 := by
  calc
    (P + Q) * (2 - (P + Q))
        = 2 * P + 2 * Q - P * P - P * Q - Q * P - Q * Q := by noncomm_ring
    _ = 2 * P + 2 * Q - P - P * Q - Q * P - Q := by rw [hP, hQ]
    _ = P - P * Q - Q * P + Q := by noncomm_ring
    _ = P * P - P * Q - Q * P + Q * Q := by rw [hP, hQ]
    _ = (P - Q) ^ 2 := by simp only [pow_two]; noncomm_ring

/-- Rieffel–Van Daele intertwining identity between `P + Q`, `P - Q`, and `2 - (P + Q)`. -/
theorem rieffel_van_daele_intertwine {R : Type*} [Ring R] (P Q : R)
    (hP : P * P = P) (hQ : Q * Q = Q) :
    (P + Q) * (P - Q) = (P - Q) * (2 - (P + Q)) := by
  calc
    (P + Q) * (P - Q)
        = P * P - P * Q + Q * P - Q * Q := by noncomm_ring
    _ = P - P * Q + Q * P - Q := by rw [hP, hQ]
    _ = 2 * P - 2 * Q - P - P * Q + Q * P + Q := by noncomm_ring
    _ = 2 * P - 2 * Q - P * P - P * Q + Q * P + Q * Q := by rw [hP, hQ]
    _ = (P - Q) * (2 - (P + Q)) := by noncomm_ring

/-- First witness idempotent `!![1, 0; 0, 0]` in `Matrix (Fin 2) (Fin 2) ℝ`. -/
def witnessProjP : Matrix (Fin 2) (Fin 2) ℝ := !![1, 0; 0, 0]

/-- Second witness idempotent `!![4 / 5, 2 / 5; 2 / 5, 1 / 5]` in `Matrix (Fin 2) (Fin 2) ℝ`. -/
def witnessProjQ : Matrix (Fin 2) (Fin 2) ℝ := !![4 / 5, 2 / 5; 2 / 5, 1 / 5]

/-- Concrete `Matrix (Fin 2) (Fin 2) ℝ` witness confirming `rieffel_van_daele_pauli_barrier`
and refuting the erroneous sign `1 - (P - Q) ^ 2`. -/
theorem rieffel_van_daele_pauli_barrier_witness :
    ∃ P Q : Matrix (Fin 2) (Fin 2) ℝ,
      P * P = P ∧ Q * Q = Q ∧ P * Q ≠ Q * P ∧
      (P + Q) * (2 - (P + Q)) = (P - Q) ^ 2 ∧
      (P + Q) * (2 - (P + Q)) ≠ 1 - (P - Q) ^ 2 := by
  have hP : witnessProjP * witnessProjP = witnessProjP := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      norm_num [witnessProjP, Matrix.mul_apply, Fin.sum_univ_two]
  have hQ : witnessProjQ * witnessProjQ = witnessProjQ := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      norm_num [witnessProjQ, Matrix.mul_apply, Fin.sum_univ_two]
  have hEq :
      (witnessProjP + witnessProjQ) * (2 - (witnessProjP + witnessProjQ)) =
        (witnessProjP - witnessProjQ) ^ 2 :=
    rieffel_van_daele_pauli_barrier witnessProjP witnessProjQ hP hQ
  refine ⟨witnessProjP, witnessProjQ, hP, hQ, ?_, hEq, ?_⟩
  · intro h
    have h01 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℝ => M 0 1) h
    norm_num [witnessProjP, witnessProjQ, Matrix.mul_apply, Fin.sum_univ_two] at h01
  · rw [hEq]
    intro h
    have h00 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℝ => M 0 0) h
    norm_num [witnessProjP, witnessProjQ, pow_two, Matrix.sub_apply, Matrix.one_apply,
      Matrix.mul_apply, Fin.sum_univ_two] at h00

/-- Explicit closed non-commutativity witness on `Matrix (Fin 2) (Fin 2) ℝ`. -/
theorem mat2_real_noncomm :
    ∃ A B : Matrix (Fin 2) (Fin 2) ℝ, A * B ≠ B * A := by
  refine ⟨witnessProjP, witnessProjQ, ?_⟩
  intro h
  have h01 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℝ => M 0 1) h
  norm_num [witnessProjP, witnessProjQ, Matrix.mul_apply, Fin.sum_univ_two] at h01

end TwoIdempotents

section RealMatrixTomita

open InfoGeometry.Canonical.FiniteMatrixTomitaPolar
open Matrix
open scoped Matrix

variable {n : ℕ}

/-- Inverse square-root modular operator `Δ^{-1/2}(X) = r⁻¹ * X * r` on `Matrix (Fin n) (Fin n) ℝ`. -/
def modularInvSqrt (F : PositiveRealDensityFactor n) (X : Matrix (Fin n) (Fin n) ℝ) :
    Matrix (Fin n) (Fin n) ℝ :=
  F.rInv * X * F.r

/-- Exact inverse relation `Δ^{1/2}(Δ^{-1/2}(X)) = X` on real matrices. -/
theorem modular_sqrt_comp_inv_sqrt (F : PositiveRealDensityFactor n)
    (X : Matrix (Fin n) (Fin n) ℝ) :
    modularSqrt F (modularInvSqrt F X) = X := by
  unfold modularSqrt modularInvSqrt
  calc
    F.r * (F.rInv * X * F.r) * F.rInv
        = (F.r * F.rInv) * X * (F.r * F.rInv) := by simp only [Matrix.mul_assoc]
    _ = 1 * X * 1 := by rw [F.r_mul_rInv]
    _ = X := by simp

/-- Exact Tomita conjugation recovery `S(Δ^{-1/2}(X)) = J(X) = Xᵀ` via cancellation of
`F.r` and `F.rInv`. -/
theorem tomita_op_comp_modular_inv_sqrt (F : PositiveRealDensityFactor n)
    (X : Matrix (Fin n) (Fin n) ℝ) :
    tomitaOp F (modularInvSqrt F X) = modularConj X := by
  unfold tomitaOp modularInvSqrt modularConj
  rw [Matrix.transpose_mul, Matrix.transpose_mul, F.r_symm, F.rInv_symm]
  calc
    F.rInv * (F.r * (Xᵀ * F.rInv)) * F.r
        = (F.rInv * F.r) * Xᵀ * (F.rInv * F.r) := by simp only [Matrix.mul_assoc]
    _ = 1 * Xᵀ * 1 := by rw [F.rInv_mul_r]
    _ = Xᵀ := by simp

/-- Bundled real matrix Tomita–Takesaki suite: Hilbert–Schmidt adjointness of `S` and `S^*`,
`S^* ∘ S = Δ`, `S ∘ Δ^{-1/2} = J`, `J^2 = id`, and commutant conjugation `J L_A J = R_{Aᵀ}`. -/
theorem matrix_tomita_takesaki_real_suite (F : PositiveRealDensityFactor n)
    (X Y A : Matrix (Fin n) (Fin n) ℝ) :
    hsInner X (tomitaOp F Y) = hsInner Y (tomitaAdjOp F X) ∧
    tomitaAdjOp F (tomitaOp F X) = modularOp F X ∧
    tomitaOp F (modularInvSqrt F X) = modularConj X ∧
    modularConj (modularConj X) = X ∧
    modularConj (leftMul A (modularConj X)) = rightMul Aᵀ X := by
  exact ⟨hsInner_tomitaOp_eq F X Y,
    modularOp_eq_adj_comp_tomita F X,
    tomita_op_comp_modular_inv_sqrt F X,
    modularConj_involution X,
    modularConj_leftMul_conj A X⟩

end RealMatrixTomita

section ComplexMatrixTomita

open InfoGeometry.Canonical.ComplexMatrixTomitaCommutantDuality
open Matrix

variable {n : ℕ}

/-- Complex Hilbert–Schmidt adjoint of `tomitaOpC`: `S^*(Y) = r * Yᴴ * r⁻¹` on `HSMat n`. -/
def tomitaAdjOpC (F : PositiveComplexDensityFactor n) (Y : HSMat n) : HSMat n :=
  F.r * Yᴴ * F.rInv

/-- Anti-linear Hilbert–Schmidt adjointness `⟨X, S(Y)⟩_HS = ⟨Y, S^*(X)⟩_HS` on `HSMat n`. -/
theorem hs_inner_c_tomita_adj (F : PositiveComplexDensityFactor n) (X Y : HSMat n) :
    hsInnerC X (tomitaOpC F Y) = hsInnerC Y (tomitaAdjOpC F X) := by
  unfold hsInnerC tomitaOpC tomitaAdjOpC
  calc
    (Xᴴ * (F.rInv * Yᴴ * F.r)).trace
        = ((Xᴴ * F.rInv) * (Yᴴ * F.r)).trace := by simp only [Matrix.mul_assoc]
    _ = ((Yᴴ * F.r) * (Xᴴ * F.rInv)).trace := Matrix.trace_mul_comm _ _
    _ = (Yᴴ * (F.r * Xᴴ * F.rInv)).trace := by simp only [Matrix.mul_assoc]

/-- Left-slot form of complex anti-linear adjointness `⟨S(X), Y⟩_HS = ⟨S^*(Y), X⟩_HS`. -/
theorem hs_inner_c_tomita_adj_left (F : PositiveComplexDensityFactor n) (X Y : HSMat n) :
    hsInnerC (tomitaOpC F X) Y = hsInnerC (tomitaAdjOpC F Y) X := by
  rw [← hsInnerC_conj_symm Y (tomitaOpC F X), hs_inner_c_tomita_adj F Y X, hsInnerC_conj_symm]

/-- Fundamental complex Tomita–Takesaki identity `S^* ∘ S = Δ` on `HSMat n`. -/
theorem tomita_adj_comp_tomita_c (F : PositiveComplexDensityFactor n) (X : HSMat n) :
    tomitaAdjOpC F (tomitaOpC F X) = modularOpC F X := by
  unfold tomitaAdjOpC tomitaOpC modularOpC
    PositiveComplexDensityFactor.rho PositiveComplexDensityFactor.rhoInv
  rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, F.r_herm, F.rInv_herm,
    Matrix.conjTranspose_conjTranspose]
  simp only [Matrix.mul_assoc]

/-- Exact complex Tomita cancellation `S(Δ^{-1/2}(X)) = J(X) = Xᴴ` on `HSMat n`. -/
theorem tomita_op_comp_modular_inv_sqrt_c (F : PositiveComplexDensityFactor n) (X : HSMat n) :
    tomitaOpC F (modularInvSqrtC F X) = modularConjC X := by
  unfold tomitaOpC modularInvSqrtC modularConjC
  rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, F.r_herm, F.rInv_herm]
  calc
    F.rInv * (F.r * (Xᴴ * F.rInv)) * F.r
        = (F.rInv * F.r) * Xᴴ * (F.rInv * F.r) := by simp only [Matrix.mul_assoc]
    _ = 1 * Xᴴ * 1 := by rw [F.rInv_mul_r]
    _ = Xᴴ := by simp

/-- Bundled complex matrix Tomita–Takesaki suite: anti-linear adjointness of `S` and `S^*`,
`S^* ∘ S = Δ`, `S ∘ Δ^{-1/2} = J`, `J^2 = id`, and commutant conjugation `J L_A J = R_{Aᴴ}`. -/
theorem matrix_tomita_takesaki_complex_suite (F : PositiveComplexDensityFactor n)
    (X Y A : HSMat n) :
    hsInnerC X (tomitaOpC F Y) = hsInnerC Y (tomitaAdjOpC F X) ∧
    tomitaAdjOpC F (tomitaOpC F X) = modularOpC F X ∧
    tomitaOpC F (modularInvSqrtC F X) = modularConjC X ∧
    modularConjC (modularConjC X) = X ∧
    modularConjC (leftMulC A (modularConjC X)) = rightMulC Aᴴ X := by
  refine ⟨hs_inner_c_tomita_adj F X Y,
    tomita_adj_comp_tomita_c F X,
    tomita_op_comp_modular_inv_sqrt_c F X,
    modularConjC_involutive X, ?_⟩
  unfold modularConjC leftMulC rightMulC
  rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]

/-- Explicit closed non-commutativity witness on `Matrix (Fin 2) (Fin 2) ℂ`. -/
theorem mat2_complex_noncomm :
    ∃ A B : Matrix (Fin 2) (Fin 2) ℂ, A * B ≠ B * A := by
  refine ⟨!![0, 1; 0, 0], !![1, 0; 0, 0], ?_⟩
  intro h
  have h01 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℂ => M 0 1) h
  norm_num [Matrix.mul_apply, Fin.sum_univ_two] at h01

end ComplexMatrixTomita

section LoxodromicSheetInversion

open InfoGeometry.PureMath.BicomplexLoxodromicKreinBlock

/-- Closed-form hyperbolic exponential formula for any involution `J * J = 1` in a complete
real normed algebra. -/
theorem exp_involution_closed_form {A : Type*} [NormedRing A] [NormedAlgebra ℝ A]
    [CompleteSpace A] (J : A) (hJ : J * J = 1) (a : ℝ) :
    NormedSpace.exp (a • J) = Real.cosh a • (1 : A) + Real.sinh a • J := by
  let _ : NormedAlgebra ℚ A := NormedAlgebra.restrictScalars ℚ ℝ A
  let p : A := (1 / 2 : ℝ) • (1 + J)
  let q : A := (1 / 2 : ℝ) • (1 - J)
  have hsum : p + q = 1 := by
    dsimp [p, q]
    rw [← smul_add]
    have h1 : (1 : A) + J + (1 - J) = (2 : ℝ) • (1 : A) := by
      rw [two_smul]
      abel
    rw [h1, smul_smul]
    norm_num
  have hsub : p - q = J := by
    dsimp [p, q]
    rw [← smul_sub]
    have h1 : (1 : A) + J - (1 - J) = (2 : ℝ) • J := by
      rw [two_smul]
      abel
    rw [h1, smul_smul]
    norm_num
  have hJp : J * p = p := by
    dsimp [p]
    rw [mul_smul_comm, mul_add, mul_one, hJ, add_comm]
  have hJq : J * q = -q := by
    dsimp [q]
    rw [mul_smul_comm, mul_sub, mul_one, hJ, ← smul_neg, neg_sub]
  let c : ℝ → A := fun t => Real.exp t • p + Real.exp (-t) • q
  let g : ℝ → A := fun t => c t * NormedSpace.exp ((-t) • J)
  have hc_eq : ∀ t : ℝ, c t = Real.cosh t • (1 : A) + Real.sinh t • J := by
    intro t
    have hexp1 : Real.exp t = (Real.exp t + Real.exp (-t)) / 2 + (Real.exp t - Real.exp (-t)) / 2 := by
      ring
    have hexp2 : Real.exp (-t) = (Real.exp t + Real.exp (-t)) / 2 - (Real.exp t - Real.exp (-t)) / 2 := by
      ring
    calc
      c t = Real.exp t • p + Real.exp (-t) • q := rfl
      _ = ((Real.exp t + Real.exp (-t)) / 2 + (Real.exp t - Real.exp (-t)) / 2) • p +
            ((Real.exp t + Real.exp (-t)) / 2 - (Real.exp t - Real.exp (-t)) / 2) • q := by
          rw [← hexp1, ← hexp2]
      _ = ((Real.exp t + Real.exp (-t)) / 2) • (p + q) +
            ((Real.exp t - Real.exp (-t)) / 2) • (p - q) := by
          rw [add_smul, sub_smul, smul_add, smul_sub]
          abel
      _ = Real.cosh t • (1 : A) + Real.sinh t • J := by
          rw [hsum, hsub, Real.cosh_eq, Real.sinh_eq]
  have hc_deriv : ∀ t : ℝ, HasDerivAt c (J * c t) t := by
    intro t
    have h1 : HasDerivAt (fun u : ℝ => Real.exp u • p) (Real.exp t • p) t :=
      (Real.hasDerivAt_exp t).smul_const p
    have hneg_id : HasDerivAt (fun u : ℝ => -u) (-1 : ℝ) t := (hasDerivAt_id t).neg
    have h2' : HasDerivAt (fun u : ℝ => Real.exp (-u)) (Real.exp (-t) * (-1)) t :=
      (Real.hasDerivAt_exp (-t)).comp t hneg_id
    have h2 : HasDerivAt (fun u : ℝ => Real.exp (-u) • q) (-(Real.exp (-t) • q)) t := by
      convert h2'.smul_const q using 1
      rw [mul_neg_one, neg_smul]
    have hadd := h1.add h2
    have hmul : Real.exp t • p + -(Real.exp (-t) • q) = J * c t := by
      dsimp [c]
      rw [mul_add, mul_smul_comm (Real.exp t) J p, mul_smul_comm (Real.exp (-t)) J q,
        hJp, hJq, smul_neg]
    rwa [hmul] at hadd
  have hexp_deriv : ∀ t : ℝ,
      HasDerivAt (fun u : ℝ => NormedSpace.exp ((-u) • J))
        ((-J) * NormedSpace.exp ((-t) • J)) t := by
    intro t
    have hfun : (fun u : ℝ => NormedSpace.exp ((-u) • J)) =
        (fun u : ℝ => NormedSpace.exp (u • (-J))) := by
      ext u
      rw [neg_smul, smul_neg]
    rw [hfun]
    simpa [smul_neg, neg_smul] using (hasStrictDerivAt_exp_smul_const' (-J) t).hasDerivAt
  have hg_deriv_zero : ∀ t : ℝ, deriv g t = 0 := by
    intro t
    have hprod := (hc_deriv t).mul (hexp_deriv t)
    have hcomm : J * c t = c t * J := by
      rw [hc_eq t, mul_add, add_mul, mul_smul_comm, smul_mul_assoc,
        mul_smul_comm, smul_mul_assoc, mul_one, one_mul]
    have hval :
        (J * c t) * NormedSpace.exp ((-t) • J) +
          c t * ((-J) * NormedSpace.exp ((-t) • J)) = 0 := by
      rw [hcomm]
      noncomm_ring
    rw [hval] at hprod
    exact hprod.deriv
  have hg_const : g a = g 0 := is_const_of_deriv_eq_zero (fun t =>
    ((hc_deriv t).mul (hexp_deriv t)).differentiableAt) hg_deriv_zero a 0
  have hg0 : g 0 = 1 := by
    dsimp [g, c]
    simp only [neg_zero, Real.exp_zero, one_smul, zero_smul, NormedSpace.exp_zero, mul_one]
    exact hsum
  have hga : c a * NormedSpace.exp ((-a) • J) = 1 := hg_const.trans hg0
  have hcomm_a : Commute ((-a) • J) (a • J) :=
    ((Commute.refl J).smul_left _).smul_right _
  have hexp_inv : NormedSpace.exp ((-a) • J) * NormedSpace.exp (a • J) = 1 := by
    rw [← NormedSpace.exp_add_of_commute hcomm_a, ← add_smul, neg_add_cancel, zero_smul,
      NormedSpace.exp_zero]
  calc
    NormedSpace.exp (a • J)
        = (c a * NormedSpace.exp ((-a) • J)) * NormedSpace.exp (a • J) := by
            rw [hga, one_mul]
    _ = c a * (NormedSpace.exp ((-a) • J) * NormedSpace.exp (a • J)) := by
          rw [mul_assoc]
    _ = c a := by rw [hexp_inv, mul_one]
    _ = Real.cosh a • (1 : A) + Real.sinh a • J := hc_eq a

/-- Sheet-grading identity `pPlus - pMinus = jPara` on `M4`. -/
theorem j_para_eq_p_plus_sub_p_minus : pPlus - pMinus = jPara := by
  ext i j
  fin_cases i <;> fin_cases j <;> norm_num [pPlus, pMinus, jPara]

/-- Conjugation by the sheet-swap involution `eta4` negates `jPara`. -/
theorem eta4_conj_j_para : eta4 * jPara * eta4 = -jPara := by
  have hj : jPara.transpose = jPara := by
    ext i j
    fin_cases i <;> fin_cases j <;> norm_num [jPara, Matrix.transpose_apply]
  calc
    eta4 * jPara * eta4 = eta4 * jPara.transpose * eta4 := by rw [hj]
    _ = -jPara := j_para_krein_skew

/-- Conjugation by `eta4` swaps the two sheet projectors `pPlus` and `pMinus`. -/
theorem eta4_conj_p_plus_minus :
    eta4 * pPlus * eta4 = pMinus ∧ eta4 * pMinus * eta4 = pPlus := by
  have hEtaSq : eta4 * eta4 = 1 := eta4_symm_involution.2
  constructor
  · calc
      eta4 * pPlus * eta4
          = (1 / 2 : ℝ) • (eta4 * 1 * eta4 + eta4 * jPara * eta4) := by
              simp only [pPlus, Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul]
      _ = (1 / 2 : ℝ) • (1 - jPara) := by
            rw [Matrix.mul_one, hEtaSq, eta4_conj_j_para, sub_eq_add_neg]
      _ = pMinus := rfl
  · calc
      eta4 * pMinus * eta4
          = (1 / 2 : ℝ) • (eta4 * 1 * eta4 - eta4 * jPara * eta4) := by
              simp only [pMinus, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul]
      _ = (1 / 2 : ℝ) • (1 + jPara) := by
            rw [Matrix.mul_one, hEtaSq, eta4_conj_j_para, sub_neg_eq_add]
      _ = pPlus := rfl

/-- Closed-form hyperbolic decomposition of `exp (a • jPara)` on `M4`. -/
theorem exp_j_para_closed_form (a : ℝ) :
    NormedSpace.exp (a • jPara) = Real.cosh a • (1 : M4) + Real.sinh a • jPara := by
  open scoped Matrix.Norms.Operator in
  exact exp_involution_closed_form jPara j_para_sq a

/-- Conjugation by `eta4` inverts the hyperbolic generator flow `exp ((t * γ) • jPara)`. -/
theorem eta4_conj_exp_j_para (t γ : ℝ) :
    eta4 * NormedSpace.exp ((t * γ) • jPara) * eta4 =
      NormedSpace.exp ((-(t * γ)) • jPara) := by
  rw [exp_j_para_closed_form (t * γ), exp_j_para_closed_form (-(t * γ))]
  rw [Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul,
    Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, eta4_symm_involution.2, eta4_conj_j_para]
  rw [Real.cosh_neg, Real.sinh_neg, neg_smul, smul_neg]

/-- Explicit closed non-commutativity witness on `Matrix (Fin 4) (Fin 4) ℝ`. -/
theorem mat4_real_noncomm :
    ∃ A B : Matrix (Fin 4) (Fin 4) ℝ, A * B ≠ B * A :=
  BicomplexLoxodromicKreinBlock.mat4_real_noncomm

end LoxodromicSheetInversion

end

end InfoGeometry.PureMath.RieffelVanDaeleTwoIdempotents
