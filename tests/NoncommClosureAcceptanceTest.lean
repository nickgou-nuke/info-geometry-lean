/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import InfoGeometry.OperatorAlgebra.TwoIdempotentModularCutting
import InfoGeometry.OperatorAlgebra.IwasawaWeylConePeirce
import InfoGeometry.ModularForms.OperatorSiegelModularForms
import InfoGeometry.Canonical.PeirceTangentParaHermitian
import InfoGeometry.Analysis.HilbertSpaceSchattenIdeals
import InfoGeometry.Canonical.PressleySegalCocycleBridge
import InfoGeometry.Canonical.BilateralShiftSchwingerWitness
import InfoGeometry.Canonical.Ell2SchattenGrResBridge
import InfoGeometry.Analysis.SchauderMarkushevichMellinCutoff
import InfoGeometry.Arithmetic.MasulloTraceFormulaRHBridge
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Lean.Util.CollectAxioms

/-!
# Noncommutative Operator-Ring Closure Acceptance Tests (M1/M1b, M2, M4, M5)

Black-box acceptance and regression suite exercising the landed milestones on concrete
noncommutative operator carriers (`Matrix (Fin 2) (Fin 2) ℂ`, `Matrix (Fin 3) (Fin 3) ℝ`,
`Ell2Int`, `HResAlg`, `ToeplitzBandOp`, `L2Seq →L[ℝ] L2Seq`, and `DirichletCharacter ℂ N`),
non-vacuity witnesses, and `#print axioms` / `Lean.collectAxioms` kernel cleanliness.
-/

noncomputable section

namespace NoncommClosureAcceptanceTest

open Matrix
open scoped ComplexOrder InnerProductSpace

/-! ## 1. M1 / M1b: Two-Idempotent Cutting & Unipotent Iwasawa–Weyl Cone -/

section M1M1bTests

open InfoGeometry.OperatorAlgebra.TwoIdempotentModularCutting
open InfoGeometry.OperatorAlgebra.RecursivePeirceTowerFiveGrading
open InfoGeometry.OperatorAlgebra.IwasawaWeylConePeirce

private def P₂ : Matrix (Fin 2) (Fin 2) ℂ := !![1, 0; 0, 0]
private def Q₂ : Matrix (Fin 2) (Fin 2) ℂ := !![(1 / 2 : ℂ), 1 / 2; 1 / 2, 1 / 2]

private lemma P₂_idem : P₂ * P₂ = P₂ := by
  ext i j; fin_cases i <;> fin_cases j <;> norm_num [P₂, Matrix.mul_apply, Fin.sum_univ_two]

private lemma Q₂_idem : Q₂ * Q₂ = Q₂ := by
  ext i j; fin_cases i <;> fin_cases j <;> norm_num [Q₂, Matrix.mul_apply, Fin.sum_univ_two]

theorem m1_two_idempotent_noncomm_and_upsilon :
    P₂ * Q₂ ≠ Q₂ * P₂ ∧
    D P₂ Q₂ * D P₂ Q₂ + B P₂ Q₂ * B P₂ Q₂ = 1 ∧
    upsilon P₂ Q₂ = (1 / 2 : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
  refine ⟨?_, D_sq_add_B_sq P₂ Q₂ P₂_idem Q₂_idem, ?_⟩
  · intro h
    have h01 := congrArg (fun M => M 0 1) h
    norm_num [P₂, Q₂, Matrix.mul_apply, Fin.sum_univ_two] at h01
  · ext i j
    fin_cases i <;> fin_cases j <;>
      norm_num [upsilon, B, P₂, Q₂, Matrix.mul_apply, Matrix.one_apply, Fin.sum_univ_two]

private def E₁ : Matrix (Fin 3) (Fin 3) ℝ := !![1, 0, 0; 0, 0, 0; 0, 0, 0]
private def E₂ : Matrix (Fin 3) (Fin 3) ℝ := !![0, 0, 0; 0, 1, 0; 0, 0, 0]
private def E₃ : Matrix (Fin 3) (Fin 3) ℝ := !![0, 0, 0; 0, 0, 0; 0, 0, 1]

private def mat3Partition : ThreePeircePartition (Matrix (Fin 3) (Fin 3) ℝ) where
  P₁ := E₁; P₂ := E₂; P₃ := E₃
  idem₁ := by ext i j; fin_cases i <;> fin_cases j <;> norm_num [E₁, Matrix.mul_apply, Fin.sum_univ_succ]
  idem₂ := by ext i j; fin_cases i <;> fin_cases j <;> norm_num [E₂, Matrix.mul_apply, Fin.sum_univ_succ]
  idem₃ := by ext i j; fin_cases i <;> fin_cases j <;> norm_num [E₃, Matrix.mul_apply, Fin.sum_univ_succ]
  orth₁₂ := by ext i j; fin_cases i <;> fin_cases j <;> norm_num [E₁, E₂, Matrix.mul_apply, Fin.sum_univ_succ]
  orth₂₁ := by ext i j; fin_cases i <;> fin_cases j <;> norm_num [E₁, E₂, Matrix.mul_apply, Fin.sum_univ_succ]
  orth₁₃ := by ext i j; fin_cases i <;> fin_cases j <;> norm_num [E₁, E₃, Matrix.mul_apply, Fin.sum_univ_succ]
  orth₃₁ := by ext i j; fin_cases i <;> fin_cases j <;> norm_num [E₁, E₃, Matrix.mul_apply, Fin.sum_univ_succ]
  orth₂₃ := by ext i j; fin_cases i <;> fin_cases j <;> norm_num [E₂, E₃, Matrix.mul_apply, Fin.sum_univ_succ]
  orth₃₂ := by ext i j; fin_cases i <;> fin_cases j <;> norm_num [E₂, E₃, Matrix.mul_apply, Fin.sum_univ_succ]
  sum_one := by ext i j; fin_cases i <;> fin_cases j <;> norm_num [E₁, E₂, E₃, Matrix.one_apply]

private def X₃ : Matrix (Fin 3) (Fin 3) ℝ := !![0, 0, 0; 1, 0, 0; 0, 0, 0]
private def Y₃ : Matrix (Fin 3) (Fin 3) ℝ := !![0, 0, 0; 0, 0, 0; 0, 1, 0]

theorem m1b_iwasawa_heisenberg_bch_and_weyl :
    mat3Partition.nPlus X₃ * mat3Partition.nPlus Y₃ ≠
      mat3Partition.nPlus Y₃ * mat3Partition.nPlus X₃ ∧
    expNPlus mat3Partition X₃ * expNPlus mat3Partition (-X₃) = 1 ∧
    expNPlus mat3Partition X₃ * expNPlus mat3Partition Y₃ =
      expNPlus mat3Partition
        (X₃ + Y₃ + (1 / 2 : ℝ) •
          (mat3Partition.nPlus X₃ * mat3Partition.nPlus Y₃ -
           mat3Partition.nPlus Y₃ * mat3Partition.nPlus X₃)) ∧
    Matrix.traceAddMonoidHom (Fin 3) ℝ
        ((((2 : ℝ)⁻¹ • (1 : Matrix (Fin 3) (Fin 3) ℝ)) * ((2 : ℝ) • X₃)) *
         (((2 : ℝ)⁻¹ • (1 : Matrix (Fin 3) (Fin 3) ℝ)) * ((2 : ℝ) • Y₃))) =
      Matrix.traceAddMonoidHom (Fin 3) ℝ
        (((1 : Matrix (Fin 3) (Fin 3) ℝ) * X₃) * ((1 : Matrix (Fin 3) (Fin 3) ℝ) * Y₃)) := by
  refine ⟨?_, expNPlus_mul_expNPlus_neg mat3Partition X₃,
    expNPlus_bch mat3Partition X₃ Y₃,
    trace_affine_metric_weyl_invariant (Matrix.traceAddMonoidHom (Fin 3) ℝ) 1 X₃ Y₃ (by norm_num)⟩
  intro h
  have h20 := congrArg (fun M => M 2 0) h
  norm_num [ThreePeircePartition.nPlus, ThreePeircePartition.gradePos1, ThreePeircePartition.gradePos2,
    mat3Partition, E₁, E₂, E₃, X₃, Y₃, Matrix.mul_apply, Fin.sum_univ_succ] at h20

end M1M1bTests

/-! ## 2. M2 (R6): Global Para-Kähler ↔ Operator Petersson & Peirce Three-Slice Separation -/

section M2Tests

open InfoGeometry.ModularForms.OperatorSiegel
open InfoGeometry.Canonical.MatrixPeirceZorn.PeirceTangentParaHermitian

private def p₀Mat2 : Matrix (Fin 2) (Fin 2) ℂ := !![1, 0; 0, 0]
private def e₁₂Mat2 : Matrix (Fin 2) (Fin 2) ℂ := !![0, 1; 0, 0]
private def I₂Mat2 : Matrix (Fin 2) (Fin 2) ℂ := Complex.I • (1 : Matrix (Fin 2) (Fin 2) ℂ)
private def W₀Mat2 : Matrix (Fin 2) (Fin 2) ℂ := !![Complex.I, 0; 0, 2 * Complex.I]
private def F₁Mat2 : Matrix (Fin 2) (Fin 2) ℂ := !![0, 1; 0, 0]
private def F₂Mat2 : Matrix (Fin 2) (Fin 2) ℂ := !![0, 0; 1, 0]

private lemma I₂Mat2_sq : I₂Mat2 * I₂Mat2 = -1 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [I₂Mat2, Matrix.mul_apply, Fin.sum_univ_two]

private lemma I₂Mat2_star : star I₂Mat2 = -I₂Mat2 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [I₂Mat2, Matrix.star_apply]

theorem m2_noncomm_siegel_cayley_petersson_and_three_slice :
    let τ := Matrix.traceAddMonoidHom (Fin 2) ℂ
    let M : SymplecticBlock2 (Matrix (Fin 2) (Fin 2) ℂ) := SymplecticBlock2.gyratorInv
    (W₀Mat2 * F₁Mat2 ≠ F₁Mat2 * W₀Mat2) ∧
    (operatorPetersson τ I₂Mat2 W₀Mat2 F₁Mat2 F₂Mat2 =
      paraHessian τ (SymplecticBlock2.im2 I₂Mat2 W₀Mat2) F₁Mat2 (star F₂Mat2)) ∧
    ((W₀Mat2 - star W₀Mat2) = I₂Mat2 * ((-I₂Mat2 * W₀Mat2) + star (-I₂Mat2 * W₀Mat2)) ∧
      SymplecticBlock2.im2 I₂Mat2 W₀Mat2 = (-I₂Mat2 * W₀Mat2) + star (-I₂Mat2 * W₀Mat2)) ∧
    (∀ W' U U' JXinv JTXinv : Matrix (Fin 2) (Fin 2) ℂ,
      W' * M.autJ W₀Mat2 = M.A * W₀Mat2 + M.B₀ →
      M.autJTilde W₀Mat2 * W' = W₀Mat2 * star M.A + star M.B₀ →
      U * (W₀Mat2 - star W₀Mat2) = 1 →
      U' * (W' - star W') = 1 →
      (W' - star W') * U' = 1 →
      JXinv * M.autJ W₀Mat2 = 1 →
      M.autJ W₀Mat2 * JXinv = 1 →
      JTXinv * M.autJTilde W₀Mat2 = 1 →
      M.autJTilde W₀Mat2 * JTXinv = 1 →
      operatorPetersson τ I₂Mat2 W' (M.slashWeight2 W₀Mat2 F₁Mat2) (M.slashWeight2 W₀Mat2 F₂Mat2) =
        operatorPetersson τ I₂Mat2 W₀Mat2 F₁Mat2 F₂Mat2) ∧
    (paraSymp τ 1 (e₁₂Mat2, star e₁₂Mat2) (I₂Mat2 * e₁₂Mat2, star (I₂Mat2 * e₁₂Mat2)) =
      -2 * Complex.I) ∧
    (1 - e₁₂Mat2 * (-star e₁₂Mat2) = 1 + e₁₂Mat2 * star e₁₂Mat2) := by
  intro τ M
  have hcyc : ∀ x y : Matrix (Fin 2) (Fin 2) ℂ, τ (x * y) = τ (y * x) := Matrix.trace_mul_comm
  have hIX : I₂Mat2 * (-I₂Mat2 * W₀Mat2) = (-I₂Mat2 * W₀Mat2) * I₂Mat2 := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [I₂Mat2, W₀Mat2, Matrix.mul_apply, Fin.sum_univ_two]
    ring
  have hWX : I₂Mat2 * (-I₂Mat2 * W₀Mat2) = W₀Mat2 := by
    rw [← mul_assoc]
    have hneg : I₂Mat2 * (-I₂Mat2) = 1 := by
      calc I₂Mat2 * (-I₂Mat2) = -(I₂Mat2 * I₂Mat2) := by noncomm_ring
        _ = -(-1) := by rw [I₂Mat2_sq]
        _ = 1 := by norm_num
    rw [hneg, one_mul]
  have hIJ : I₂Mat2 * M.autJ W₀Mat2 = M.autJ W₀Mat2 * I₂Mat2 := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [M, SymplecticBlock2.gyratorInv, SymplecticBlock2.autJ, I₂Mat2, W₀Mat2,
        Matrix.mul_apply, Fin.sum_univ_two]
    ring
  have hIJT : I₂Mat2 * M.autJTilde W₀Mat2 = M.autJTilde W₀Mat2 * I₂Mat2 := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [M, SymplecticBlock2.gyratorInv, SymplecticBlock2.autJTilde, I₂Mat2, W₀Mat2,
        Matrix.mul_apply, Fin.sum_univ_two]
    ring
  have hsep := three_slice_separation τ hcyc 1 F₁Mat2 F₂Mat2 e₁₂Mat2 F₁Mat2 F₂Mat2
    I₂Mat2_star e₁₂Mat2
  have hst : star e₁₂Mat2 = !![(0 : ℂ), 0; 1, 0] := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [e₁₂Mat2, Matrix.star_apply]
  have htr : τ (I₂Mat2 * (e₁₂Mat2 * star e₁₂Mat2)) = Complex.I := by
    rw [hst]
    simp [τ, I₂Mat2, e₁₂Mat2, Matrix.trace, Matrix.diag]
  refine ⟨?_, operatorPetersson_eq_paraHessian_im2 τ I₂Mat2 W₀Mat2 F₁Mat2 F₂Mat2, ?_, ?_, ?_, hsep.2.2.1⟩
  · intro h
    have h01 := congrArg (fun A => A 0 1) h
    simp [W₀Mat2, F₁Mat2, Matrix.mul_apply, Fin.sum_univ_two] at h01
  · have hsiegel := siegel_of_cayley_im2 I₂Mat2_sq I₂Mat2_star hIX
    dsimp only at hsiegel
    rw [hWX] at hsiegel
    exact hsiegel
  · intro W' U U' JXinv JTXinv hR hL hUL hU'L hU'R hJXL hJXR hJTXL hJTXR
    exact petersson_from_paraHessian_moebius_invariant τ hcyc M F₁Mat2 F₂Mat2
      I₂Mat2_star hIJ hIJT hR hL hUL hU'L hU'R hJXL hJXR hJTXL hJTXR
  · rw [hsep.2.1, htr, two_zsmul]
    ring

theorem m2_cayley_ball_equiv_matrix
    {X Y Xinv Yinv A₁ A₂ U δX δY : Matrix (Fin 2) (Fin 2) ℂ}
    (hXL : Xinv * (1 + X) = 1) (hXR : (1 + X) * Xinv = 1)
    (hYL : Yinv * (1 + Y) = 1) (hYR : (1 + Y) * Yinv = 1)
    (hA1L : A₁ * (1 - (Xinv * (1 - X)) * ((1 - Y) * Yinv)) = 1)
    (hA2L : A₂ * (1 - ((1 - Y) * Yinv) * (Xinv * (1 - X))) = 1)
    (hUR : (X + Y) * U = 1) :
    ncBallHessian (Matrix.traceAddMonoidHom (Fin 2) ℂ) A₁ A₂
        (cayleyLeftTangent Xinv δX) (cayleyRightTangent Yinv δY) =
      paraHessian (Matrix.traceAddMonoidHom (Fin 2) ℂ) U δX δY :=
  cayley_ball_paraHessian_equiv (Matrix.traceAddMonoidHom (Fin 2) ℂ) Matrix.trace_mul_comm
    hXL hXR hYL hYR hA1L hA2L hUR

theorem m2_peirce_tangent_nc_three_slice :
    p₀Mat2 * e₁₂Mat2 ≠ e₁₂Mat2 * p₀Mat2 ∧
    let τ := Matrix.traceAddMonoidHom (Fin 2) ℂ
    paraSymp τ (1 : Matrix (Fin 2) (Fin 2) ℂ) (F₁Mat2, F₁Mat2) (F₂Mat2, F₂Mat2) = 0 ∧
    paraSymp τ 1 (e₁₂Mat2, star e₁₂Mat2) (I₂Mat2 * e₁₂Mat2, star (I₂Mat2 * e₁₂Mat2)) = -2 * Complex.I ∧
    paraSymp τ 1 (e₁₂Mat2, star e₁₂Mat2) (I₂Mat2 * e₁₂Mat2, star (I₂Mat2 * e₁₂Mat2)) ≠ 0 := by
  have hnc : p₀Mat2 * e₁₂Mat2 ≠ e₁₂Mat2 * p₀Mat2 := by
    intro h
    have h01 := congrArg (fun M => M 0 1) h
    norm_num [p₀Mat2, e₁₂Mat2, Matrix.mul_apply, Fin.sum_univ_two] at h01
  have hmat := PeirceTangentNC.three_slice_matrix_separation 1 F₁Mat2 F₂Mat2
  refine ⟨hnc, ?_⟩
  dsimp only
  rcases hmat with ⟨h1, h2, h3, _⟩
  exact ⟨h1, h2, h3⟩

theorem m2_cayley_ball_noncomm_concrete_and_swap_separation :
    let τ := Matrix.traceAddMonoidHom (Fin 2) ℂ
    let X : Matrix (Fin 2) (Fin 2) ℂ := !![(1 : ℂ), 1; 0, 1]
    let Y : Matrix (Fin 2) (Fin 2) ℂ := !![(1 : ℂ), 0; 1, 1]
    let Xinv : Matrix (Fin 2) (Fin 2) ℂ := !![(1 / 2 : ℂ), -1 / 4; 0, 1 / 2]
    let Yinv : Matrix (Fin 2) (Fin 2) ℂ := !![(1 / 2 : ℂ), 0; -1 / 4, 1 / 2]
    let A₁ : Matrix (Fin 2) (Fin 2) ℂ := !![(4 / 3 : ℂ), 0; 0, 1]
    let A₂ : Matrix (Fin 2) (Fin 2) ℂ := !![(1 : ℂ), 0; 0, 4 / 3]
    let U : Matrix (Fin 2) (Fin 2) ℂ := !![(2 / 3 : ℂ), -1 / 3; -1 / 3, 2 / 3]
    let δX : Matrix (Fin 2) (Fin 2) ℂ := !![(1 : ℂ), 0; 0, 0]
    let δY : Matrix (Fin 2) (Fin 2) ℂ := !![(1 : ℂ), 0; 0, 0]
    let F_a : Matrix (Fin 2) (Fin 2) ℂ := !![(0 : ℂ), Complex.I; 0, 0]
    let F_b : Matrix (Fin 2) (Fin 2) ℂ := !![(0 : ℂ), 1; 0, 0]
    (X * Y ≠ Y * X) ∧
    (A₁ ≠ A₂) ∧
    (ncBallHessian τ A₁ A₂ (cayleyLeftTangent Xinv δX) (cayleyRightTangent Yinv δY) =
      paraHessian τ U δX δY) ∧
    (ncBallHessian τ A₂ A₁ (cayleyLeftTangent Xinv δX) (cayleyRightTangent Yinv δY) ≠
      paraHessian τ U δX δY) ∧
    (operatorPetersson τ I₂Mat2 W₀Mat2 F_a F_b ≠
      operatorPetersson τ I₂Mat2 W₀Mat2 F_b F_a) := by
  intro τ X Y Xinv Yinv A₁ A₂ U δX δY F_a F_b
  have hXL : Xinv * (1 + X) = 1 := by
    ext i j; fin_cases i <;> fin_cases j <;>
      norm_num [X, Xinv, Matrix.mul_apply, Matrix.one_apply, Fin.sum_univ_two]
  have hXR : (1 + X) * Xinv = 1 := by
    ext i j; fin_cases i <;> fin_cases j <;>
      norm_num [X, Xinv, Matrix.mul_apply, Matrix.one_apply, Fin.sum_univ_two]
  have hYL : Yinv * (1 + Y) = 1 := by
    ext i j; fin_cases i <;> fin_cases j <;>
      norm_num [Y, Yinv, Matrix.mul_apply, Matrix.one_apply, Fin.sum_univ_two]
  have hYR : (1 + Y) * Yinv = 1 := by
    ext i j; fin_cases i <;> fin_cases j <;>
      norm_num [Y, Yinv, Matrix.mul_apply, Matrix.one_apply, Fin.sum_univ_two]
  have h1mX : (1 : Matrix (Fin 2) (Fin 2) ℂ) - X = !![(0 : ℂ), -1; 0, 0] := by
    ext i j; fin_cases i <;> fin_cases j <;> norm_num [X, Matrix.one_apply]
  have h1mY : (1 : Matrix (Fin 2) (Fin 2) ℂ) - Y = !![(0 : ℂ), 0; -1, 0] := by
    ext i j; fin_cases i <;> fin_cases j <;> norm_num [Y, Matrix.one_apply]
  have hA1L : A₁ * (1 - (Xinv * (1 - X)) * ((1 - Y) * Yinv)) = 1 := by
    rw [h1mX, h1mY]
    have hcd : (Xinv * !![(0 : ℂ), -1; 0, 0]) * (!![(0 : ℂ), 0; -1, 0] * Yinv) =
        !![(1 / 4 : ℂ), 0; 0, 0] := by
      ext i j; fin_cases i <;> fin_cases j <;>
        norm_num [Xinv, Yinv, Matrix.mul_apply, Fin.sum_univ_two]
    rw [hcd]
    ext i j; fin_cases i <;> fin_cases j <;>
      norm_num [A₁, Matrix.mul_apply, Matrix.one_apply, Fin.sum_univ_two]
  have hA2L : A₂ * (1 - ((1 - Y) * Yinv) * (Xinv * (1 - X))) = 1 := by
    rw [h1mX, h1mY]
    have hdc : (!![(0 : ℂ), 0; -1, 0] * Yinv) * (Xinv * !![(0 : ℂ), -1; 0, 0]) =
        !![(0 : ℂ), 0; 0, 1 / 4] := by
      ext i j; fin_cases i <;> fin_cases j <;>
        norm_num [Xinv, Yinv, Matrix.mul_apply, Fin.sum_univ_two]
    rw [hdc]
    ext i j; fin_cases i <;> fin_cases j <;>
      norm_num [A₂, Matrix.mul_apply, Matrix.one_apply, Fin.sum_univ_two]
  have hUR : (X + Y) * U = 1 := by
    ext i j; fin_cases i <;> fin_cases j <;>
      norm_num [X, Y, U, Matrix.mul_apply, Matrix.one_apply, Fin.sum_univ_two]
  refine ⟨?_, ?_, cayley_ball_paraHessian_equiv τ Matrix.trace_mul_comm
      hXL hXR hYL hYR hA1L hA2L hUR, ?_, ?_⟩
  · intro h
    have h00 := congrArg (fun M => M 0 0) h
    norm_num [X, Y, Matrix.mul_apply, Fin.sum_univ_two] at h00
  · intro h
    have h00 := congrArg (fun M => M 0 0) h
    norm_num [A₁, A₂] at h00
  · have hδc : cayleyLeftTangent Xinv δX = !![(-1 / 2 : ℂ), 1 / 4; 0, 0] := by
      unfold cayleyLeftTangent
      rw [two_mul]
      ext i j; fin_cases i <;> fin_cases j <;>
        norm_num [Xinv, δX, Matrix.mul_apply, Fin.sum_univ_two]
    have hδd : cayleyRightTangent Yinv δY = !![(-1 / 2 : ℂ), 0; 1 / 4, 0] := by
      unfold cayleyRightTangent
      rw [two_mul]
      ext i j; fin_cases i <;> fin_cases j <;>
        norm_num [Yinv, δY, Matrix.mul_apply, Fin.sum_univ_two]
    have hswap : ncBallHessian τ A₂ A₁ (cayleyLeftTangent Xinv δX) (cayleyRightTangent Yinv δY) =
        (19 / 48 : ℂ) := by
      unfold ncBallHessian
      rw [hδc, hδd]
      simp [τ, Matrix.trace, Matrix.diag, A₂, A₁, Fin.sum_univ_two]
      norm_num
    have hpara : paraHessian τ U δX δY = (4 / 9 : ℂ) := by
      unfold paraHessian
      simp [τ, Matrix.trace, Matrix.diag, U, δX, δY, Fin.sum_univ_two]
      norm_num
    rw [hswap, hpara]
    norm_num
  · have hab : operatorPetersson τ I₂Mat2 W₀Mat2 F_a F_b = 8 * Complex.I := by
      unfold operatorPetersson SymplecticBlock2.im2
      have hWstar : star W₀Mat2 = !![(-Complex.I : ℂ), 0; 0, -2 * Complex.I] := by
        ext i j; fin_cases i <;> fin_cases j <;> simp [W₀Mat2, Matrix.star_apply]
      have hFbstar : star F_b = !![(0 : ℂ), 0; 1, 0] := by
        ext i j; fin_cases i <;> fin_cases j <;> simp [F_b, Matrix.star_apply]
      rw [hWstar, hFbstar]
      simp [τ, Matrix.trace, Matrix.diag, I₂Mat2, W₀Mat2, F_a, Fin.sum_univ_two]
      rw [Complex.ext_iff]; norm_num
    have hba : operatorPetersson τ I₂Mat2 W₀Mat2 F_b F_a = -8 * Complex.I := by
      unfold operatorPetersson SymplecticBlock2.im2
      have hWstar : star W₀Mat2 = !![(-Complex.I : ℂ), 0; 0, -2 * Complex.I] := by
        ext i j; fin_cases i <;> fin_cases j <;> simp [W₀Mat2, Matrix.star_apply]
      have hFastar : star F_a = !![(0 : ℂ), 0; -Complex.I, 0] := by
        ext i j; fin_cases i <;> fin_cases j <;> simp [F_a, Matrix.star_apply]
      rw [hWstar, hFastar]
      simp [τ, Matrix.trace, Matrix.diag, I₂Mat2, W₀Mat2, F_b, Fin.sum_univ_two]
      rw [Complex.ext_iff]; norm_num
    rw [hab, hba]
    intro h
    have him := congrArg Complex.im h
    norm_num at him

end M2Tests

/-! ## 3. M4 (R4): Genuine `ℓ²(ℤ)` Schatten Ideals `S₁ / S₂`, `ToeplitzBandOp`, and `Gr_res` -/

section M4Tests

open InfoGeometry.Analysis.HilbertSpaceSchattenIdeals
open InfoGeometry.Analysis.FredholmDeterminantTraceClass
open InfoGeometry.Canonical.AlgebraicSchattenSchwingerCocycle
open InfoGeometry.Canonical.PressleySegalCocycleBridge
open InfoGeometry.Canonical.BilateralShiftSchwingerWitness
open InfoGeometry.Canonical.RestrictedGroupCentralExtension
open InfoGeometry.OperatorAlgebra.RestrictedGlCentralExtension
open InfoGeometry.Canonical.Ell2SchattenGrResBridge

private def ell2RankOne0m1 : Ell2Int →L[ℂ] Ell2Int :=
  InnerProductSpace.rankOne ℂ (ell2Basis 0) (ell2Basis (-1))

theorem m4_ell2_hs_matrix_sq_and_trace_cyclicity :
    Summable (fun p : ℤ × ℤ => ‖⟪ell2Basis p.1, ell2RankOne0m1 (ell2Basis p.2)⟫_ℂ‖ ^ 2) ∧
    (∑' n : ℤ, ‖ell2RankOne0m1 (ell2Basis n)‖ ^ 2 =
      ∑' p : ℤ × ℤ, ‖⟪ell2Basis p.1, ell2RankOne0m1 (ell2Basis p.2)⟫_ℂ‖ ^ 2) ∧
    (ell2RankOne0m1 * ContinuousLinearMap.adjoint ell2RankOne0m1 ∈ traceClassIdeal Ell2Int) ∧
    (opTrace (ell2RankOne0m1 * ContinuousLinearMap.adjoint ell2RankOne0m1) =
      opTrace (ContinuousLinearMap.adjoint ell2RankOne0m1 * ell2RankOne0m1)) := by
  have hhs : IsHilbertSchmidt ell2RankOne0m1 := rankOne_mem_hs (ell2Basis 0) (ell2Basis (-1))
  have hhs_adj : IsHilbertSchmidt (ContinuousLinearMap.adjoint ell2RankOne0m1) := hhs.adjoint
  exact ⟨(isHilbertSchmidt_iff_summable_matrix_sq ell2RankOne0m1).mp hhs,
    hsNormSq_eq_tsum_matrix ell2RankOne0m1 hhs,
    hilbertSchmidt_mul_mem_traceClass hhs hhs_adj,
    opTrace_mul_comm_hilbertSchmidt hhs hhs_adj⟩

theorem m4_extendIdealTrace_and_hilbertSchattenPeirceData :
    let τ_ext := extendIdealTrace (traceClassSubmodule Ell2Int)
      (fun a {_} hk => mul_left_mem_traceClassIdeal a hk)
      (fun {_} a hk => mul_right_mem_traceClassIdeal a hk)
      (traceClassLinearTrace Ell2Int)
      (fun a {_} hk => opTrace_mul_comm_bounded a hk)
    let S := hilbertSchattenPeirceData hardyProj hardyProj_idem
    (τ_ext.1 ell2RankOne0m1 = opTrace ell2RankOne0m1) ∧
    (S.schwingerCocycle shiftOp (ContinuousLinearMap.adjoint shiftOp) = 1) := by
  intro τ_ext S
  have hmem : ell2RankOne0m1 ∈ traceClassSubmodule Ell2Int :=
    rankOne_mem_traceClass (ell2Basis 0) (ell2Basis (-1))
  have hτ : τ_ext.1 ell2RankOne0m1 = opTrace ell2RankOne0m1 := τ_ext.2.1 ell2RankOne0m1 hmem
  have hs1 : inHilbertGRes hardyProj shiftOp := by
    change hardyProj * shiftOp - shiftOp * hardyProj ∈ hilbertSchmidtIdeal Ell2Int
    rw [hardyProj_comm_shiftOp_eq_rankOne]
    exact rankOne_mem_hs _ _
  have hs2 : inHilbertGRes hardyProj (ContinuousLinearMap.adjoint shiftOp) := by
    change hardyProj * ContinuousLinearMap.adjoint shiftOp -
      ContinuousLinearMap.adjoint shiftOp * hardyProj ∈ hilbertSchmidtIdeal Ell2Int
    rw [shiftOp, shiftPow_adjoint]
    exact traceClassIdeal_le_hs (hardyProj_comm_shiftPow_mem_traceClass (-1))
  have hS_eq : S.schwingerCocycle shiftOp (ContinuousLinearMap.adjoint shiftOp) =
      schwingerCocycleH hardyProj shiftOp (ContinuousLinearMap.adjoint shiftOp) :=
    hilbertSchattenPeirceData_schwingerCocycle_eq hardyProj hardyProj_idem hs1 hs2
  have hH_eq : schwingerCocycleH hardyProj shiftOp (ContinuousLinearMap.adjoint shiftOp) = 1 := by
    have heq1 : omegaPS hresSchattenIdealPair hardyInHRes shiftInHRes shiftInvInHRes =
        ell2IntSchattenPeirceData.schwingerCocycle shiftInHRes shiftInvInHRes :=
      ell2Int_omegaPS_eq_schwingerCocycle shiftInHRes_inGRes shiftInvInHRes_inGRes
    have hval1 : ell2IntSchattenPeirceData.schwingerCocycle shiftInHRes shiftInvInHRes = 1 :=
      ell2Int_schwinger_val
    have hleft_in : (hardyProj * shiftOp * (1 - hardyProj)) *
        ((1 - hardyProj) * ContinuousLinearMap.adjoint shiftOp * hardyProj) =
        ((ell2IntSchattenPeirceData.P * shiftInHRes * ell2IntSchattenPeirceData.Q) *
          (ell2IntSchattenPeirceData.Q * shiftInvInHRes * ell2IntSchattenPeirceData.P)).1 := rfl
    have hright_in : (hardyProj * ContinuousLinearMap.adjoint shiftOp * (1 - hardyProj)) *
        ((1 - hardyProj) * shiftOp * hardyProj) =
        ((ell2IntSchattenPeirceData.P * shiftInvInHRes * ell2IntSchattenPeirceData.Q) *
          (ell2IntSchattenPeirceData.Q * shiftInHRes * ell2IntSchattenPeirceData.P)).1 := rfl
    have hm1 : (ell2IntSchattenPeirceData.P * shiftInHRes * ell2IntSchattenPeirceData.Q *
        (ell2IntSchattenPeirceData.Q * shiftInvInHRes * ell2IntSchattenPeirceData.P)).1 ∈
        traceClassIdeal Ell2Int :=
      ell2IntSchattenPeirceData.I2_mul_I2
        (ell2IntSchattenPeirceData.pxq_mem_I2 shiftInHRes_inGRes)
        (ell2IntSchattenPeirceData.qxp_mem_I2 shiftInvInHRes_inGRes)
    have hm2 : (ell2IntSchattenPeirceData.P * shiftInvInHRes * ell2IntSchattenPeirceData.Q *
        (ell2IntSchattenPeirceData.Q * shiftInHRes * ell2IntSchattenPeirceData.P)).1 ∈
        traceClassIdeal Ell2Int :=
      ell2IntSchattenPeirceData.I2_mul_I2
        (ell2IntSchattenPeirceData.pxq_mem_I2 shiftInvInHRes_inGRes)
        (ell2IntSchattenPeirceData.qxp_mem_I2 shiftInHRes_inGRes)
    unfold schwingerCocycleH
    rw [hleft_in, hright_in, ← renormTrace_eq_opTrace_of_mem hm1, ← renormTrace_eq_opTrace_of_mem hm2]
    exact hval1
  exact ⟨hτ, hS_eq.trans hH_eq⟩

theorem m4_pressley_segal_and_toeplitz_embedding :
    let pair := traceIdealPairOfSchattenPeirceData ell2IntSchattenPeirceData
      (fun {_ _} hu hv => renormTrace_mul_comm_hresI2 hu hv)
    let X : GlRes hardyInHRes pair :=
      ⟨toeplitzBandToHResAlg U_shift,
        (inGRes_iff_peirceOdd_mem_I2 ell2IntSchattenPeirceData _).mp
          (by rw [toeplitzBandToHResAlg_U_shift]; exact shiftInHRes_inGRes)⟩
    let Y : GlRes hardyInHRes pair :=
      ⟨toeplitzBandToHResAlg U_inv,
        (inGRes_iff_peirceOdd_mem_I2 ell2IntSchattenPeirceData _).mp
          (by rw [toeplitzBandToHResAlg_U_inv]; exact shiftInvInHRes_inGRes)⟩
    (psCocycle hardyInHRes pair X Y =
      ell2IntSchattenPeirceData.schwingerCocycle (toeplitzBandToHResAlg U_shift)
        (toeplitzBandToHResAlg U_inv)) ∧
    (ell2IntSchattenPeirceData.schwingerCocycle (toeplitzBandToHResAlg U_shift)
        (toeplitzBandToHResAlg U_inv) =
      Int.castRingHom ℂ (bilateralShiftData.schwingerCocycle U_shift U_inv)) ∧
    (psCocycle hardyInHRes pair X Y = 1) ∧
    (toeplitzBandToHResAlg P_half ∉ hresI2) := by
  intro pair X Y
  have h1 : psCocycle hardyInHRes pair X Y =
      ell2IntSchattenPeirceData.schwingerCocycle (toeplitzBandToHResAlg U_shift)
        (toeplitzBandToHResAlg U_inv) :=
    psCocycle_eq_schwingerCocycle ell2IntSchattenPeirceData
      (fun {_ _} hu hv => renormTrace_mul_comm_hresI2 hu hv) X Y
  have h2 := toeplitzBandToHResAlg_schwingerCocycle U_shift U_inv
  have h3 : psCocycle hardyInHRes pair X Y = 1 := by
    rw [h1, h2, schwingerCocycle_U_shift_U_inv]
    simp
  exact ⟨h1, h2, h3, toeplitzBandToHResAlg_P_half_not_mem_hresI2⟩

theorem m4_kac_moody_and_gr_res_central_ext :
    (omegaPS hresSchattenIdealPair hardyInHRes (shiftPowInHRes 2) (shiftPowInHRes (-2)) = 2) ∧
    (omegaPS hresSchattenIdealPair hardyInHRes (shiftPowInHRes 2) (shiftPowInHRes 1) = 0) ∧
    (hresRelDetSystem.det₁ (1 : TCUnit hresSchattenIdealPair) = 1) ∧
    (glResCentralProj hresSchattenIdealPair
        (Subtype.ext hardyProj_idem : hardyInHRes * hardyInHRes = hardyInHRes) hresRelDetSystem
        (glResCentralIncl hresSchattenIdealPair
          (Subtype.ext hardyProj_idem : hardyInHRes * hardyInHRes = hardyInHRes) hresRelDetSystem
          (Units.mk0 (2 : ℂ) (by norm_num))) = 1) ∧
    (¬ ∃ f : HResAlg →+ ℂ, ∀ x y : HResAlg,
      InGlRes hresSchattenIdealPair hardyInHRes x →
      InGlRes hresSchattenIdealPair hardyInHRes y →
        omegaPS hresSchattenIdealPair hardyInHRes x y = -f (x * y - y * x)) ∧
    (¬ ∃ σ : Ell2GLResZero →* Ell2GLResCentralExt,
      ∀ x : Ell2GLResZero,
        glResCentralProj (hilbertSchattenIdealPair Ell2Int) hardyProj_idem
          (hilbertRelDetSystem Ell2Int) (σ x) = x) := by
  refine ⟨?_, ?_, hresRelDetSystem.det₁.map_one, ?_,
    ell2Int_omegaPS_not_coboundary, ell2GLResCentralExt_not_split⟩
  · rw [ell2Int_omegaPS_shiftPow 2 (-2)]
    norm_num
  · rw [ell2Int_omegaPS_shiftPow 2 1]
    norm_num
  · exact (glResCentral_exact hresSchattenIdealPair
      (Subtype.ext hardyProj_idem : hardyInHRes * hardyInHRes = hardyInHRes) hresRelDetSystem _).mpr
      ⟨Units.mk0 (2 : ℂ) (by norm_num), rfl⟩

private def e00Op : Ell2Int →L[ℂ] Ell2Int :=
  InnerProductSpace.rankOne ℂ (ell2Basis 0) (ell2Basis 0)

private noncomputable def rawDiagTsum (M : Ell2Int →L[ℂ] Ell2Int) : ℂ :=
  ∑' n : ℤ, ⟪ell2Basis n, M (ell2Basis n)⟫_ℂ

theorem m4_extendIdealTrace_additivity_vs_raw_tsum_and_kac_moody :
    let S := hilbertSchattenPeirceData hardyProj hardyProj_idem
    (S.τ hardyProj + S.τ (e00Op - hardyProj) = S.τ e00Op ∧ S.τ e00Op = 1) ∧
    (rawDiagTsum hardyProj = 0 ∧ rawDiagTsum (e00Op - hardyProj) = 0 ∧ rawDiagTsum e00Op = 1 ∧
      rawDiagTsum hardyProj + rawDiagTsum (e00Op - hardyProj) ≠ rawDiagTsum e00Op) ∧
    (omegaPS hresSchattenIdealPair hardyInHRes (shiftPowInHRes 1) (shiftPowInHRes (-1)) = 1 ∧
      omegaPS hresSchattenIdealPair hardyInHRes (shiftPowInHRes (-3)) (shiftPowInHRes 3) = -3 ∧
      omegaPS hresSchattenIdealPair hardyInHRes (shiftPowInHRes 2) (shiftPowInHRes (-2)) = 2 ∧
      omegaPS hresSchattenIdealPair hardyInHRes (shiftPowInHRes 2) (shiftPowInHRes 1) = 0) := by
  intro S
  have he00_mem : e00Op ∈ traceClassSubmodule Ell2Int :=
    rankOne_mem_traceClass (ell2Basis 0) (ell2Basis 0)
  have he00_tr : opTrace e00Op = 1 := by
    change opTrace (InnerProductSpace.rankOne ℂ (ell2Basis 0) (ell2Basis 0)) = 1
    rw [opTrace_rankOne, inner_self_eq_norm_sq_to_K, ell2Basis.orthonormal.norm_eq_one]
    norm_num
  have hS_e00 : S.τ e00Op = 1 := by
    change (hilbertExtendedTrace Ell2Int).1 e00Op = 1
    rw [(hilbertExtendedTrace Ell2Int).2.1 e00Op he00_mem]
    exact he00_tr
  have hS_add : S.τ hardyProj + S.τ (e00Op - hardyProj) = S.τ e00Op := by
    rw [← S.τ.map_add, add_sub_cancel]
  have hhardy_not_sum : ¬ Summable (fun n : ℤ => ⟪ell2Basis n, hardyProj (ell2Basis n)⟫_ℂ) := by
    intro hsum
    have hnat : Summable (fun n : ℕ => ⟪ell2Basis (n : ℤ), hardyProj (ell2Basis (n : ℤ))⟫_ℂ) :=
      hsum.comp_injective Nat.cast_injective
    have heq : (fun n : ℕ => ⟪ell2Basis (n : ℤ), hardyProj (ell2Basis (n : ℤ))⟫_ℂ) =
        fun _ : ℕ => (1 : ℂ) := by
      ext n
      rw [hardyProj_basis]
      simp [ell2Basis.orthonormal.norm_eq_one, inner_self_eq_norm_sq_to_K]
    rw [heq] at hnat
    exact one_ne_zero (tendsto_nhds_unique tendsto_const_nhds hnat.tendsto_atTop_zero)
  have hdiff_not_sum :
      ¬ Summable (fun n : ℤ => ⟪ell2Basis n, (e00Op - hardyProj) (ell2Basis n)⟫_ℂ) := by
    intro hsum
    have hnat : Summable (fun n : ℕ =>
        ⟪ell2Basis ((n + 1 : ℕ) : ℤ), (e00Op - hardyProj) (ell2Basis ((n + 1 : ℕ) : ℤ))⟫_ℂ) :=
      hsum.comp_injective (fun a b h => by omega)
    have heq : (fun n : ℕ =>
        ⟪ell2Basis ((n + 1 : ℕ) : ℤ), (e00Op - hardyProj) (ell2Basis ((n + 1 : ℕ) : ℤ))⟫_ℂ) =
        fun _ : ℕ => (-1 : ℂ) := by
      ext n
      have hne : (0 : ℤ) ≠ ((n + 1 : ℕ) : ℤ) := by omega
      have hpos : (0 : ℤ) ≤ ((n + 1 : ℕ) : ℤ) := by omega
      have he00_0 : e00Op (ell2Basis ((n + 1 : ℕ) : ℤ)) = 0 := by
        change InnerProductSpace.rankOne ℂ (ell2Basis 0) (ell2Basis 0) (ell2Basis ((n + 1 : ℕ) : ℤ)) = 0
        rw [InnerProductSpace.rankOne_apply, orthonormal_iff_ite.mp ell2Basis.orthonormal]
        simp only [hne, ↓reduceIte, zero_smul]
      rw [sub_apply, he00_0, hardyProj_basis]
      simp only [hpos, ↓reduceIte, zero_sub, inner_neg_right,
        inner_self_eq_norm_sq_to_K, ell2Basis.orthonormal.norm_eq_one]
      norm_num
    rw [heq] at hnat
    have hneg1 : (-1 : ℂ) = 0 :=
      tendsto_nhds_unique tendsto_const_nhds hnat.tendsto_atTop_zero
    norm_num at hneg1
  have hraw_hardy : rawDiagTsum hardyProj = 0 :=
    tsum_eq_zero_of_not_summable hhardy_not_sum
  have hraw_diff : rawDiagTsum (e00Op - hardyProj) = 0 :=
    tsum_eq_zero_of_not_summable hdiff_not_sum
  have hraw_e00 : rawDiagTsum e00Op = 1 := by
    unfold rawDiagTsum
    rw [← opTrace_eq_tsum ell2Basis he00_mem]
    exact he00_tr
  refine ⟨⟨hS_add, hS_e00⟩, ⟨hraw_hardy, hraw_diff, hraw_e00, ?_⟩, ?_⟩
  · rw [hraw_hardy, hraw_diff, hraw_e00]
    norm_num
  · refine ⟨?_, ?_, ?_, ?_⟩
    · rw [ell2Int_omegaPS_shiftPow 1 (-1)]; norm_num
    · rw [ell2Int_omegaPS_shiftPow (-3) 3]; norm_num
    · rw [ell2Int_omegaPS_shiftPow 2 (-2)]; norm_num
    · rw [ell2Int_omegaPS_shiftPow 2 1]; norm_num

end M4Tests

/-! ## 4. M5 (R5): Dirichlet `LFunction` GRH Bridge & Baez Prime-2 Cutoff Obstruction -/

section M5Tests

open InfoGeometry.Analysis.SchauderMarkushevichMellinCutoff
open InfoGeometry.Arithmetic.MasulloTraceFormulaRHBridge

private def cutoffIndicator : ℝ → ℝ :=
  Set.indicator (Set.Ioo (-Real.log 2) (Real.log 2)) (fun _ => 1)

private lemma cutoffIndicator_support :
    Function.support cutoffIndicator ⊆ Set.Ioo (-Real.log 2) (Real.log 2) :=
  Set.support_indicator_subset

private def noncommFamily2x2 : ℕ → Matrix (Fin 2) (Fin 2) ℝ
  | 2 => !![1, 1; 0, 1]
  | _ => !![1, 0; 0, 0]

private lemma noncommFamily2x2_noncomm :
    noncommFamily2x2 2 * noncommFamily2x2 0 ≠ noncommFamily2x2 0 * noncommFamily2x2 2 := by
  intro h
  have h01 := congrArg (fun M => M 0 1) h
  norm_num [noncommFamily2x2, Matrix.mul_apply, Fin.sum_univ_two] at h01

theorem m5_noncomm_prime_two_cutoff_obstruction :
    ArithmeticFunction.vonMangoldt 2 = Real.log 2 ∧
    (0 : ℝ) ≠ Real.log 2 ∧
    noncommFamily2x2 2 * noncommFamily2x2 0 ≠ noncommFamily2x2 0 * noncommFamily2x2 2 ∧
    (∑ n ∈ Finset.range 5,
      Matrix.traceAddMonoidHom (Fin 2) ℝ
        ((ArithmeticFunction.vonMangoldt n * cutoffIndicator (Real.log (n : ℝ))) •
          noncommFamily2x2 n)) = 0 ∧
    (∑ n ∈ Finset.range 5,
      Matrix.traceAddMonoidHom (Fin 2) ℝ
        ((ArithmeticFunction.vonMangoldt n * cutoffIndicator (Real.log (n : ℝ))) •
          noncommFamily2x2 n)) ≠
      ArithmeticFunction.vonMangoldt 2 *
        Matrix.traceAddMonoidHom (Fin 2) ℝ (noncommFamily2x2 2) := by
  have hT2 : Matrix.traceAddMonoidHom (Fin 2) ℝ (noncommFamily2x2 2) ≠ 0 := by
    have hval : Matrix.traceAddMonoidHom (Fin 2) ℝ (noncommFamily2x2 2) = 2 := by
      simp [Matrix.trace, Matrix.diag, noncommFamily2x2]
      norm_num
    rw [hval]
    norm_num
  have hobs := operator_ring_prime_two_cutoff_obstruction
    (Matrix.traceAddMonoidHom (Fin 2) ℝ) noncommFamily2x2 hT2 cutoffIndicator_support 5
  exact ⟨vonMangoldt_two_eq_log_two, zero_ne_log_two, noncommFamily2x2_noncomm, hobs.1, hobs.2⟩

theorem m5_baez_cutoff_or_schauder_obstruction_concrete :
    let φ_match : ℝ → ℝ := fun _ => ArithmeticFunction.vonMangoldt 2
    (¬ Function.support φ_match ⊆ Set.Ioo (-Real.log 2) (Real.log 2)) ∧
    (¬ Disjoint (Function.support φ_match) {Real.log 2}) ∧
    (¬ ∃ (P : ℕ → (InfoGeometry.Analysis.SchauderMarkushevichMellinCutoff.L2Seq →L[ℝ]
        InfoGeometry.Analysis.SchauderMarkushevichMellinCutoff.L2Seq)) (M : ℝ),
      (∀ x, P 0 x = (φ_match (Real.log 2) • markushevichCoord 0) x • markushevichVec 0) ∧
      (∀ n x, (P (n + 1) - P n) x =
        (φ_match (Real.log 2) • markushevichCoord (n + 1)) x • markushevichVec (n + 1)) ∧
      0 ≤ M ∧ (∀ n, ‖P n‖ ≤ M)) :=
  baez_prime_two_cutoff_or_schauder_obstruction rfl

theorem m5_dirichlet_grh_and_prime_two_euler_zeros :
    (∀ (G : ℂ → ℂ),
      DifferentiableOn ℂ G masulloStrip →
      (∀ s : ℂ, 1 < s.re →
        G s = LSeries (fun n : ℕ => (1 : DirichletCharacter ℂ 3) n *
          (ArithmeticFunction.vonMangoldt n : ℂ)) s) →
      ∀ s ∈ masulloStrip, (1 : DirichletCharacter ℂ 3).LFunction s ≠ 0) ∧
    (∀ (G G_inv : ℂ → ℂ),
      DifferentiableOn ℂ G masulloStrip →
      (∀ s : ℂ, 1 < s.re →
        G s = LSeries (fun n : ℕ => (1 : DirichletCharacter ℂ 1) n *
          (ArithmeticFunction.vonMangoldt n : ℂ)) s) →
      DifferentiableOn ℂ G_inv masulloStrip →
      (∀ s : ℂ, 1 < s.re →
        G_inv s = LSeries (fun n : ℕ => (1 : DirichletCharacter ℂ 1)⁻¹ n *
          (ArithmeticFunction.vonMangoldt n : ℂ)) s) →
      ∀ ρ : ℂ, (1 : DirichletCharacter ℂ 1).completedLFunction ρ = 0 →
        0 < ρ.re → ρ.re < 1 → ρ.re = 1 / 2) ∧
    (∀ s : ℂ, primeTwoEulerFactor (1 : DirichletCharacter ℂ 3) s = 0 →
      s.re = 0 ∧ ‖(1 : DirichletCharacter ℂ 3) 2‖ = 1) ∧
    (∃ s : ℂ, s.re = 0 ∧ primeTwoEulerFactor (1 : DirichletCharacter ℂ 3) s = 0) := by
  have hunit2 : IsUnit (2 : ZMod 3) :=
    (ZMod.isUnit_prime_iff_not_dvd Nat.prime_two).mpr (by norm_num)
  have hnorm2 : ‖(1 : DirichletCharacter ℂ 3) 2‖ = 1 := by
    rw [← hunit2.unit_spec]
    exact DirichletCharacter.unit_norm_eq_one (1 : DirichletCharacter ℂ 3) hunit2.unit
  refine ⟨fun G hGd hGe =>
      dirichlet_masullo_grh_of_holomorphic_trace_extension (1 : DirichletCharacter ℂ 3) G hGd hGe,
    fun G Gi hGd hGe hGid hGie =>
      dirichlet_completedLFunction_grh_of_dual_holomorphic_trace_extension
        (DirichletCharacter.isPrimitive_one_level_one (R := ℂ)) G Gi hGd hGe hGid hGie,
    fun s hs => primeTwoEulerFactor_eq_zero_imp_re_eq_zero (1 : DirichletCharacter ℂ 3) hs,
    exists_re_zero_primeTwoEulerFactor_eq_zero (1 : DirichletCharacter ℂ 3) hnorm2⟩

theorem m5_masullo_baez_spectral_obstruction_concrete :
    (ArithmeticFunction.vonMangoldt 2 = Real.log 2 ∧ (0 : ℝ) ≠ Real.log 2) ∧
    (cutoffIndicator (Real.log 2) ≠ ArithmeticFunction.vonMangoldt 2) ∧
    Filter.Tendsto (fun R : ℝ => ‖(R : ℂ) ^ ((1 : ℂ) - ((1 / 2 : ℂ) + Complex.I))‖)
      Filter.atTop Filter.atTop := by
  have hs1 : ((1 / 2 : ℂ) + Complex.I).re < 1 := by
    simp
    norm_num
  have h := masullo_baez_prime_two_spectral_obstruction cutoffIndicator_support hs1
  exact ⟨h.1, h.2.1, h.2.2.2.2⟩

private def chi3Int (x : ZMod 3) : ℤ := match x.val with | 0 => 0 | 1 => 1 | _ => -1

private def chi3Quadratic : DirichletCharacter ℂ 3 where
  toFun x := (chi3Int x : ℂ)
  map_one' := rfl
  map_mul' x y := by
    norm_cast
    revert x y
    decide
  map_nonunit' x hx := by
    fin_cases x
    · rfl
    · exfalso; exact hx isUnit_one
    · exfalso; exact hx ((ZMod.isUnit_prime_iff_not_dvd Nat.prime_two).mpr (by norm_num))

theorem m5_nontrivial_chi3_prime_two_boundary_zero_vs_strip :
    chi3Quadratic 2 = (-1 : ℂ) ∧
    chi3Quadratic ≠ 1 ∧
    let s₀ : ℂ := ((Real.pi / Real.log 2 : ℝ) : ℂ) * Complex.I
    s₀.re = 0 ∧
    primeTwoEulerFactor chi3Quadratic s₀ = 0 ∧
    ∀ s : ℂ, 0 < s.re → primeTwoEulerFactor chi3Quadratic s ≠ 0 := by
  have hchi2 : chi3Quadratic 2 = (-1 : ℂ) := rfl
  have hchi_ne : chi3Quadratic ≠ 1 := by
    intro h
    have h2 := congrArg (fun χ : DirichletCharacter ℂ 3 => χ 2) h
    have hunit2 : IsUnit (2 : ZMod 3) :=
      (ZMod.isUnit_prime_iff_not_dvd Nat.prime_two).mpr (by norm_num)
    have h1_2 : (1 : DirichletCharacter ℂ 3) 2 = 1 :=
      MulChar.one_apply hunit2
    rw [hchi2, h1_2] at h2
    norm_num at h2
  refine ⟨hchi2, hchi_ne, ?_⟩
  intro s₀
  have hs₀_re : s₀.re = 0 := by
    dsimp [s₀]
    rw [Complex.mul_re, Complex.I_re, Complex.I_im, Complex.ofReal_im]
    ring
  have hlog2_ne : (Real.log 2 : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr zero_ne_log_two.symm
  have hlog2 : Complex.log (2 : ℂ) = (Real.log 2 : ℂ) := by
    rw [← Complex.ofReal_ofNat 2, Complex.ofReal_log (by norm_num)]
  have hcpow : (2 : ℂ) ^ (-s₀) = -1 := by
    rw [Complex.cpow_def_of_ne_zero (by norm_num : (2 : ℂ) ≠ 0), hlog2]
    have hexp_arg : -s₀ * (Real.log 2 : ℂ) = -(Real.pi * Complex.I) := by
      dsimp [s₀]
      push_cast
      field_simp [hlog2_ne]
    rw [mul_comm (Real.log 2 : ℂ) (-s₀), hexp_arg, Complex.exp_neg, Complex.exp_pi_mul_I]
    norm_num
  have hfac : primeTwoEulerFactor chi3Quadratic s₀ = 0 := by
    unfold primeTwoEulerFactor
    rw [hchi2, hcpow]
    norm_num
  exact ⟨hs₀_re, hfac, fun s hs => primeTwoEulerFactor_ne_zero_of_re_ne_zero chi3Quadratic hs.ne'⟩

end M5Tests

/-! ## 5. Kernel Axiom Audit Across Landed Milestones and Acceptance Regressions -/

#print axioms m1_two_idempotent_noncomm_and_upsilon
#print axioms m1b_iwasawa_heisenberg_bch_and_weyl
#print axioms m2_noncomm_siegel_cayley_petersson_and_three_slice
#print axioms m2_cayley_ball_equiv_matrix
#print axioms m2_peirce_tangent_nc_three_slice
#print axioms m2_cayley_ball_noncomm_concrete_and_swap_separation
#print axioms m4_ell2_hs_matrix_sq_and_trace_cyclicity
#print axioms m4_extendIdealTrace_and_hilbertSchattenPeirceData
#print axioms m4_pressley_segal_and_toeplitz_embedding
#print axioms m4_kac_moody_and_gr_res_central_ext
#print axioms m4_extendIdealTrace_additivity_vs_raw_tsum_and_kac_moody
#print axioms m5_noncomm_prime_two_cutoff_obstruction
#print axioms m5_baez_cutoff_or_schauder_obstruction_concrete
#print axioms m5_dirichlet_grh_and_prime_two_euler_zeros
#print axioms m5_masullo_baez_spectral_obstruction_concrete
#print axioms m5_nontrivial_chi3_prime_two_boundary_zero_vs_strip

#print axioms InfoGeometry.ModularForms.OperatorSiegel.cayley_ball_paraHessian_equiv
#print axioms InfoGeometry.ModularForms.OperatorSiegel.petersson_from_paraHessian_moebius_invariant
#print axioms InfoGeometry.ModularForms.OperatorSiegel.three_slice_separation
#print axioms InfoGeometry.Canonical.MatrixPeirceZorn.PeirceTangentParaHermitian.PeirceTangentNC.three_slice_matrix_separation
#print axioms InfoGeometry.Analysis.HilbertSpaceSchattenIdeals.isHilbertSchmidt_iff_summable_matrix_sq
#print axioms InfoGeometry.Analysis.HilbertSpaceSchattenIdeals.hsNormSq_eq_tsum_matrix
#print axioms InfoGeometry.Canonical.PressleySegalCocycleBridge.psCocycle_eq_schwingerCocycle
#print axioms InfoGeometry.Canonical.BilateralShiftSchwingerWitness.toeplitzBandToHResAlg_schwingerCocycle
#print axioms InfoGeometry.Canonical.Ell2SchattenGrResBridge.ell2Int_omegaPS_shiftPow
#print axioms InfoGeometry.Canonical.Ell2SchattenGrResBridge.ell2Int_omegaPS_not_coboundary
#print axioms InfoGeometry.Canonical.Ell2SchattenGrResBridge.ell2GLResCentralExt_not_split
#print axioms InfoGeometry.Analysis.SchauderMarkushevichMellinCutoff.operator_ring_prime_two_cutoff_obstruction
#print axioms InfoGeometry.Analysis.SchauderMarkushevichMellinCutoff.baez_prime_two_cutoff_or_schauder_obstruction
#print axioms InfoGeometry.Arithmetic.MasulloTraceFormulaRHBridge.dirichlet_masullo_grh_of_holomorphic_trace_extension
#print axioms InfoGeometry.Arithmetic.MasulloTraceFormulaRHBridge.dirichlet_completedLFunction_grh_of_dual_holomorphic_trace_extension
#print axioms InfoGeometry.Arithmetic.MasulloTraceFormulaRHBridge.masullo_baez_prime_two_spectral_obstruction

run_cmd do
  let prefixes : Array Lean.Name := #[
    `NoncommClosureAcceptanceTest,
    `InfoGeometry.OperatorAlgebra.TwoIdempotentModularCutting,
    `InfoGeometry.OperatorAlgebra.IwasawaWeylConePeirce,
    `InfoGeometry.ModularForms.OperatorSiegel,
    `InfoGeometry.Canonical.MatrixPeirceZorn.PeirceTangentParaHermitian,
    `InfoGeometry.Analysis.HilbertSpaceSchattenIdeals,
    `InfoGeometry.Canonical.PressleySegalCocycleBridge,
    `InfoGeometry.Canonical.BilateralShiftSchwingerWitness,
    `InfoGeometry.Canonical.Ell2SchattenGrResBridge,
    `InfoGeometry.Analysis.SchauderMarkushevichMellinCutoff,
    `InfoGeometry.Arithmetic.MasulloTraceFormulaRHBridge]
  let env ← Lean.getEnv
  let names := env.constants.fold (init := #[]) fun acc name info =>
    if name.isInternal || name.hasMacroScopes || !prefixes.any (·.isPrefixOf name) then acc
    else match info with
      | .thmInfo _ => acc.push name
      | _ => acc
  if names.size < 100 then
    throwError "Expected at least 100 named theorems across landed milestones and acceptance tests, found {names.size}"
  for name in names do
    let axioms ← Lean.collectAxioms name
    for ax in axioms do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "Unexpected axiom {ax} in {name}"
  Lean.logInfo m!"NoncommClosureAcceptanceTest axiom audit passed for {names.size} named theorems."

end NoncommClosureAcceptanceTest

private theorem noncomm_witness_mat_3_Real :
    ∃ X Y : Matrix (Fin 3) (Fin 3) ℝ, X * Y ≠ Y * X := by
  let X : Matrix (Fin 3) (Fin 3) ℝ := Matrix.of fun i j => if i = 0 ∧ j = 1 then 1 else 0
  let Y : Matrix (Fin 3) (Fin 3) ℝ := Matrix.of fun i j => if i = 1 ∧ j = 0 then 1 else 0
  refine ⟨X, Y, ?_⟩
  intro h
  have h00 : (X * Y) 0 0 = (Y * X) 0 0 := congrArg (fun M : Matrix (Fin 3) (Fin 3) ℝ => M 0 0) h
  rw [Matrix.mul_apply, Matrix.mul_apply] at h00
  have h1 : (∑ k : Fin 3, X 0 k * Y k 0) = 1 := by
    rw [Finset.sum_eq_single (1 : Fin 3)]
    · simp [X, Y]
    · intro k _ hk; simp [X, Y, hk]
    · intro hmem; exact (hmem (Finset.mem_univ _)).elim
  have h0 : (∑ k : Fin 3, Y 0 k * X k 0) = 0 := by
    simp [X, Y]
  rw [h1, h0] at h00
  exact one_ne_zero h00
