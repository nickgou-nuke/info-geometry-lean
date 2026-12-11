/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import Mathlib.Basic.Complex.Basic
import Mathlib.Data.Matrix.Block
import Mathlib.Tactic
import InfoGeometry.Canonical.KaplanskyKatoGrassmannianBridge
import InfoGeometry.OperatorAlgebra.OperatorRiccatiRowChart

set_option autoImplicit false

/-!
# Relativistic FMD X2C Kaplansky Retraction, Gram Pre-Whitening, and Dirac–Riccati Flow

This module locks down the interacting RKB/X2C decoupling repairs from the Relativistic FMD
meta-audit:

1. **Star-Adjoint Kaplansky Retraction vs. Complex-Transpose Failure:**
   * Over `ℂ`, replacing `Rᴴ` by complex transpose `Rᵀ` fails when `R = i I` (`1 + Rᵀ R = 0`,
     whereas `1 + Rᴴ R = 2 I ≠ 0`).
   * For the X2C graph idempotent `e_R = fromBlocks 1 0 R 0`, `kaplanskyZ e_R` equals
     `fromBlocks (1 + Rᴴ R) 0 0 (1 + R Rᴴ)` and the orthonormal X2C projector `W_R W_Rᴴ`
     satisfies `W_R W_Rᴴ * kaplanskyZ e_R = e_R e_Rᴴ`.
2. **Non-Orthogonal RKB Gram Metric Pre-Whitening `S^{-1/2}`:**
   * Bare `W_R` fails to be `S`-unitary whenever overlapping Gaussians yield `S ≠ 1`;
   * Pre-whitening `W_{R,S} := S^{-1/2} W_R` restores exact `W_{R,S}ᴴ S W_{R,S} = diag(1, 0)` and
     reduces the generalized RKB Dirac pencil `H ψ = E S ψ` equivalently to the whitened
     orthonormal eigenproblem `(S^{-1/2} H S^{-1/2}) v = E v`.
3. **Algebraic & Dynamical Dirac–Riccati Decoupling:**
   * Block-triangular decoupling `(1 - e_R) H e_R = 0` is equivalent to the algebraic Riccati
     equation `H₂₁ + H₂₂ R - R H₁₁ - R H₁₂ R = 0`, bridging directly to
     `OperatorRiccatiRowChart.rowRiccatiVelocity` via conjugate transpose;
   * Time-dependent TDVP evolution enforces `i Ṙ = H₂₁ + H₂₂ R - R H₁₁ - R H₁₂ R` and
     Hermitian constant-mass RKB lower-component scaling preserves Hermiticity of `T_LL`.
-/

noncomputable section

namespace InfoGeometry.Canonical.RelativisticFMDRiccatiDecoupling

open scoped Matrix
open Matrix
open InfoGeometry.Canonical.KaplanskyKatoGrassmannianBridge
open InfoGeometry.OperatorAlgebra.OperatorRiccatiRowChart

/-! ## 1. Star-Adjoint Kaplansky Retraction & Complex-Transpose Counterexample -/

/-- Counterexample showing complex transpose `1 + Rᵀ R` can become singular (`= 0`) over `ℂ`,
whereas sesquilinear `1 + Rᴴ R` stays strictly positive definite (`= 2 • 1 ≠ 0`). -/
theorem complex_transpose_failure_counterexample :
    let R : Matrix (Fin 1) (Fin 1) ℂ := Complex.I • (1 : Matrix (Fin 1) (Fin 1) ℂ)
    1 + Rᵀ * R = 0 ∧ 1 + Rᴴ * R = (2 : ℂ) • (1 : Matrix (Fin 1) (Fin 1) ℂ) ∧ 1 + Rᴴ * R ≠ 0 := by
  intro R
  refine ⟨?_, ?_, ?_⟩
  · ext i j
    fin_cases i; fin_cases j
    simp [R]
  · ext i j
    fin_cases i; fin_cases j
    simp [R]
    ring
  · intro h
    have h00 := congrArg (fun M : Matrix (Fin 1) (Fin 1) ℂ => M 0 0) h
    simp [R] at h00

variable {n : ℕ}

/-- Block graph idempotent `e_R = [[1, 0], [R, 0]]` on `Fin n ⊕ Fin n`. -/
def graphIdem (R : Matrix (Fin n) (Fin n) ℂ) : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℂ :=
  Matrix.fromBlocks 1 0 R 0

theorem graphIdem_idem (R : Matrix (Fin n) (Fin n) ℂ) :
    graphIdem R * graphIdem R = graphIdem R := by
  dsimp [graphIdem]
  rw [Matrix.fromBlocks_multiply]
  simp

theorem kaplanskyZ_graphIdem (R : Matrix (Fin n) (Fin n) ℂ) :
    kaplanskyZ (graphIdem R) = Matrix.fromBlocks (1 + Rᴴ * R) 0 0 (1 + R * Rᴴ) := by
  dsimp [kaplanskyZ, graphIdem]
  change 1 + (Matrix.fromBlocks (1 : Matrix (Fin n) (Fin n) ℂ) 0 R 0 -
      (Matrix.fromBlocks 1 0 R 0)ᴴ) *
      ((Matrix.fromBlocks 1 0 R 0)ᴴ - Matrix.fromBlocks 1 0 R 0) =
    Matrix.fromBlocks (1 + Rᴴ * R) 0 0 (1 + R * Rᴴ)
  rw [Matrix.fromBlocks_conjTranspose, ← Matrix.fromBlocks_one, Matrix.conjTranspose_one,
    Matrix.conjTranspose_zero]
  have hsub1 :
      Matrix.fromBlocks (1 : Matrix (Fin n) (Fin n) ℂ) 0 R 0 - Matrix.fromBlocks 1 Rᴴ 0 0 =
        Matrix.fromBlocks 0 (-Rᴴ) R 0 := by
    ext (i | i) (j | j) <;> simp
  have hsub2 :
      Matrix.fromBlocks (1 : Matrix (Fin n) (Fin n) ℂ) Rᴴ 0 0 - Matrix.fromBlocks 1 0 R 0 =
        Matrix.fromBlocks 0 Rᴴ (-R) 0 := by
    ext (i | i) (j | j) <;> simp
  rw [hsub1, hsub2, Matrix.fromBlocks_multiply, Matrix.fromBlocks_add]
  simp

/-- Orthonormal X2C decoupling fold `W_R = [[Winv, 0], [R * Winv, 0]]` where
`Winv = (1 + Rᴴ R)^{-1/2}`. -/
def x2cFold (R Winv : Matrix (Fin n) (Fin n) ℂ) :
    Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℂ :=
  Matrix.fromBlocks Winv 0 (R * Winv) 0

/-- Orthogonal X2C projector `P_X2C = W_R W_Rᴴ`. -/
def x2cProj (R Winv : Matrix (Fin n) (Fin n) ℂ) :
    Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℂ :=
  x2cFold R Winv * (x2cFold R Winv)ᴴ

theorem x2cFold_isometry {R Winv : Matrix (Fin n) (Fin n) ℂ}
    (hWinvH : Winvᴴ = Winv) (hWinvSq : Winv * (1 + Rᴴ * R) * Winv = 1) :
    (x2cFold R Winv)ᴴ * x2cFold R Winv = Matrix.fromBlocks 1 0 0 0 := by
  dsimp [x2cFold]
  rw [Matrix.fromBlocks_conjTranspose, Matrix.conjTranspose_zero, Matrix.conjTranspose_mul,
    hWinvH, Matrix.fromBlocks_multiply]
  simp only [Matrix.zero_mul, Matrix.mul_zero, add_zero]
  have hblk : Winv * Winv + Winv * Rᴴ * (R * Winv) = 1 := by
    calc
      Winv * Winv + Winv * Rᴴ * (R * Winv)
          = Winv * (1 + Rᴴ * R) * Winv := by noncomm_ring
      _ = 1 := hWinvSq
  rw [hblk]

theorem x2cProj_isSelfAdjoint (R Winv : Matrix (Fin n) (Fin n) ℂ) :
    (x2cProj R Winv)ᴴ = x2cProj R Winv := by
  dsimp [x2cProj]
  rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]

theorem x2cProj_idem {R Winv : Matrix (Fin n) (Fin n) ℂ}
    (hWinvH : Winvᴴ = Winv) (hWinvSq : Winv * (1 + Rᴴ * R) * Winv = 1) :
    x2cProj R Winv * x2cProj R Winv = x2cProj R Winv := by
  dsimp [x2cProj]
  have hiso := x2cFold_isometry hWinvH hWinvSq
  have hmid : (x2cFold R Winv)ᴴ * x2cFold R Winv * (x2cFold R Winv)ᴴ = (x2cFold R Winv)ᴴ := by
    rw [hiso]
    dsimp [x2cFold]
    rw [Matrix.fromBlocks_conjTranspose, Matrix.conjTranspose_zero, hWinvH,
      Matrix.fromBlocks_multiply]
    simp
  calc
    x2cFold R Winv * (x2cFold R Winv)ᴴ * (x2cFold R Winv * (x2cFold R Winv)ᴴ)
        = x2cFold R Winv * ((x2cFold R Winv)ᴴ * x2cFold R Winv * (x2cFold R Winv)ᴴ) := by
          simp only [Matrix.mul_assoc]
    _ = x2cFold R Winv * (x2cFold R Winv)ᴴ := by rw [hmid]

/-- Exact Kaplansky retraction identity: `P_X2C * kaplanskyZ(e_R) = e_R * e_Rᴴ`. -/
theorem x2cProj_mul_kaplanskyZ {R Winv : Matrix (Fin n) (Fin n) ℂ}
    (hWinvH : Winvᴴ = Winv) (hinv : (Winv * Winv) * (1 + Rᴴ * R) = 1) :
    x2cProj R Winv * kaplanskyZ (graphIdem R) = graphIdem R * (graphIdem R)ᴴ := by
  rw [kaplanskyZ_graphIdem]
  dsimp [x2cProj, x2cFold, graphIdem]
  rw [Matrix.fromBlocks_conjTranspose, Matrix.fromBlocks_conjTranspose,
    Matrix.conjTranspose_zero, Matrix.conjTranspose_one, Matrix.conjTranspose_mul,
    hWinvH, Matrix.fromBlocks_multiply, Matrix.fromBlocks_multiply, Matrix.fromBlocks_multiply]
  simp only [Matrix.mul_zero, add_zero, zero_add, Matrix.one_mul, Matrix.mul_one]
  have h1 : Winv * Winv * (1 + Rᴴ * R) = 1 := hinv
  have h2 : Winv * (Winv * Rᴴ) * (1 + R * Rᴴ) = Rᴴ := by
    have hcomm : Rᴴ * (1 + R * Rᴴ) = (1 + Rᴴ * R) * Rᴴ := by noncomm_ring
    calc
      Winv * (Winv * Rᴴ) * (1 + R * Rᴴ)
          = (Winv * Winv) * (Rᴴ * (1 + R * Rᴴ)) := by noncomm_ring
      _ = (Winv * Winv) * ((1 + Rᴴ * R) * Rᴴ) := by rw [hcomm]
      _ = ((Winv * Winv) * (1 + Rᴴ * R)) * Rᴴ := by simp only [Matrix.mul_assoc]
      _ = Rᴴ := by rw [h1, Matrix.one_mul]
  have h3 : R * Winv * Winv * (1 + Rᴴ * R) = R := by
    calc
      R * Winv * Winv * (1 + Rᴴ * R) = R * ((Winv * Winv) * (1 + Rᴴ * R)) := by noncomm_ring
      _ = R := by rw [h1, Matrix.mul_one]
  have h4 : R * Winv * (Winv * Rᴴ) * (1 + R * Rᴴ) = R * Rᴴ := by
    have hcomm : Rᴴ * (1 + R * Rᴴ) = (1 + Rᴴ * R) * Rᴴ := by noncomm_ring
    calc
      R * Winv * (Winv * Rᴴ) * (1 + R * Rᴴ)
          = R * ((Winv * Winv) * (Rᴴ * (1 + R * Rᴴ))) := by noncomm_ring
      _ = R * ((Winv * Winv) * ((1 + Rᴴ * R) * Rᴴ)) := by rw [hcomm]
      _ = R * (((Winv * Winv) * (1 + Rᴴ * R)) * Rᴴ) := by simp only [Matrix.mul_assoc]
      _ = R * Rᴴ := by rw [h1, Matrix.one_mul]
  rw [h1, h2, h3, h4]

/-! ## 2. Metric Pre-Whitening `S^{-1/2}` for Non-Orthogonal RKB Gaussians -/

/-- Metric-whitened X2C fold `W_{R,S} = S^{-1/2} W_R`. -/
def whitenedFold (SinvHalf : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℂ)
    (R Winv : Matrix (Fin n) (Fin n) ℂ) : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℂ :=
  SinvHalf * x2cFold R Winv

/-- Pre-whitening converts `S`-metric inner products identically to the orthonormal frame. -/
theorem whitenedFold_gram_isometry
    {S SinvHalf : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℂ}
    (hSH : SinvHalfᴴ = SinvHalf) (hinv : SinvHalf * S * SinvHalf = 1)
    (R Winv : Matrix (Fin n) (Fin n) ℂ) :
    (whitenedFold SinvHalf R Winv)ᴴ * S * whitenedFold SinvHalf R Winv =
      (x2cFold R Winv)ᴴ * x2cFold R Winv := by
  dsimp [whitenedFold]
  rw [Matrix.conjTranspose_mul, hSH]
  calc
    (x2cFold R Winv)ᴴ * SinvHalf * S * (SinvHalf * x2cFold R Winv)
        = (x2cFold R Winv)ᴴ * ((SinvHalf * S * SinvHalf) * x2cFold R Winv) := by
          simp only [Matrix.mul_assoc]
    _ = (x2cFold R Winv)ᴴ * x2cFold R Winv := by rw [hinv, Matrix.one_mul]

/-- Unwhitened `W_R` fails physical `S`-unitarity when RKB Gaussians overlap (`S ≠ 1`). -/
theorem unwhitened_gram_failure_counterexample :
    let S : Matrix (Fin 1 ⊕ Fin 1) (Fin 1 ⊕ Fin 1) ℂ := Matrix.fromBlocks ((2 : ℂ) • 1) 0 0 1
    (x2cFold (0 : Matrix (Fin 1) (Fin 1) ℂ) 1)ᴴ * S * x2cFold 0 1 ≠
      Matrix.fromBlocks 1 0 0 0 := by
  intro S h
  have h00 := congrArg (fun M : Matrix (Fin 1 ⊕ Fin 1) (Fin 1 ⊕ Fin 1) ℂ =>
    M (Sum.inl 0) (Sum.inl 0)) h
  simp [S, x2cFold, Matrix.fromBlocks_conjTranspose, Matrix.fromBlocks_multiply] at h00

/-- Exact equivalence between the generalized non-orthogonal RKB Dirac pencil `H ψ = E S ψ`
and the pre-whitened orthonormal problem `(S^{-1/2} H S^{-1/2}) v = E v` via `ψ = S^{-1/2} v`. -/
theorem whitened_generalized_eigen_iff
    {H S SinvHalf Shalf : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℂ}
    (hR : Shalf * SinvHalf = 1)
    (hW : SinvHalf * S * SinvHalf = 1) (E : ℂ) (v : Fin n ⊕ Fin n → ℂ) :
    H.mulVec (SinvHalf.mulVec v) = E • (S.mulVec (SinvHalf.mulVec v)) ↔
      (SinvHalf * H * SinvHalf).mulVec v = E • v := by
  constructor
  · intro h
    have hmul := congrArg SinvHalf.mulVec h
    rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, Matrix.mulVec_smul,
      Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, hW, Matrix.one_mulVec] at hmul
    exact hmul
  · intro h
    have hmul := congrArg Shalf.mulVec h
    rw [Matrix.mulVec_mulVec, Matrix.mulVec_smul] at hmul
    have h1 : Shalf * (SinvHalf * H * SinvHalf) = H * SinvHalf := by
      calc
        Shalf * (SinvHalf * H * SinvHalf)
            = (Shalf * SinvHalf) * H * SinvHalf := by simp only [Matrix.mul_assoc]
        _ = H * SinvHalf := by rw [hR, Matrix.one_mul]
    have hS : Shalf = S * SinvHalf := by
      calc
        Shalf = Shalf * (SinvHalf * S * SinvHalf) := by rw [hW, Matrix.mul_one]
        _ = (Shalf * SinvHalf) * S * SinvHalf := by simp only [Matrix.mul_assoc]
        _ = S * SinvHalf := by rw [hR, Matrix.one_mul]
    rw [h1] at hmul
    calc
      H *ᵥ (SinvHalf *ᵥ v) = (H * SinvHalf) *ᵥ v := by rw [Matrix.mulVec_mulVec]
      _ = E • (Shalf *ᵥ v) := hmul
      _ = E • ((S * SinvHalf) *ᵥ v) := by rw [hS]
      _ = E • (S *ᵥ (SinvHalf *ᵥ v)) := by rw [Matrix.mulVec_mulVec]

/-! ## 3. Algebraic & Dynamical Dirac–Riccati Decoupling and `OperatorRiccatiRowChart` Bridge -/

/-- Exact Dirac–Riccati decoupling residual `H₂₁ + H₂₂ R - R H₁₁ - R H₁₂ R`. -/
def diracRiccatiResidual (H₁₁ H₁₂ H₂₁ H₂₂ R : Matrix (Fin n) (Fin n) ℂ) :
    Matrix (Fin n) (Fin n) ℂ :=
  H₂₁ + H₂₂ * R - R * H₁₁ - R * H₁₂ * R

/-- Block decoupling `(1 - e_R) H e_R = 0` holds iff the Dirac–Riccati residual vanishes. -/
theorem blockDecouple_iff_riccati (H₁₁ H₁₂ H₂₁ H₂₂ R : Matrix (Fin n) (Fin n) ℂ) :
    (1 - graphIdem R) * Matrix.fromBlocks H₁₁ H₁₂ H₂₁ H₂₂ * graphIdem R = 0 ↔
      diracRiccatiResidual H₁₁ H₁₂ H₂₁ H₂₂ R = 0 := by
  dsimp [graphIdem, diracRiccatiResidual]
  have h1 : (1 : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℂ) - Matrix.fromBlocks 1 0 R 0 =
      Matrix.fromBlocks 0 0 (-R) 1 := by
    ext (i | i) (j | j) <;> simp [Matrix.one_apply]
  rw [h1, Matrix.fromBlocks_multiply, Matrix.fromBlocks_multiply]
  simp only [Matrix.zero_mul, Matrix.mul_zero, add_zero, Matrix.one_mul, Matrix.mul_one,
    Matrix.neg_mul]
  rw [← Matrix.fromBlocks_zero (α := ℂ) (n := Fin n) (o := Fin n) (l := Fin n) (m := Fin n),
    Matrix.fromBlocks_inj]
  have hre : -(R * H₁₁) + H₂₁ + (-(R * H₁₂) + H₂₂) * R =
      H₂₁ + H₂₂ * R - R * H₁₁ - R * H₁₂ * R := by
    noncomm_ring
  constructor
  · intro h
    have h21 := h.2.2.1
    rw [hre] at h21
    exact h21
  · intro h
    refine ⟨rfl, rfl, ?_, rfl⟩
    rw [hre, h]

/-- Folded effective positive-energy block preserves Hermiticity whenever `H` is Hermitian. -/
theorem diracRiccati_hermitian_folded_block {H₁₁ H₁₂ H₂₁ H₂₂ R Winv : Matrix (Fin n) (Fin n) ℂ}
    (h11 : H₁₁ᴴ = H₁₁) (h22 : H₂₂ᴴ = H₂₂) (h21 : H₂₁ = H₁₂ᴴ) :
    ((x2cFold R Winv)ᴴ * Matrix.fromBlocks H₁₁ H₁₂ H₂₁ H₂₂ * x2cFold R Winv)ᴴ =
      (x2cFold R Winv)ᴴ * Matrix.fromBlocks H₁₁ H₁₂ H₂₁ H₂₂ * x2cFold R Winv := by
  have hHH : (Matrix.fromBlocks H₁₁ H₁₂ H₂₁ H₂₂)ᴴ = Matrix.fromBlocks H₁₁ H₁₂ H₂₁ H₂₂ := by
    rw [Matrix.fromBlocks_conjTranspose, h11, h22, h21, Matrix.conjTranspose_conjTranspose]
  rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, hHH,
    Matrix.mul_assoc]

/-- Exact conjugate-transpose bridge to tracked `OperatorRiccatiRowChart.rowRiccatiVelocity`. -/
theorem diracRiccati_eq_conjTranspose_rowRiccati (H₁₁ H₁₂ H₂₁ H₂₂ R : Matrix (Fin n) (Fin n) ℂ) :
    (diracRiccatiResidual H₁₁ H₁₂ H₂₁ H₂₂ R)ᴴ =
      rowRiccatiVelocity H₁₁ᴴ H₂₁ᴴ H₁₂ᴴ H₂₂ᴴ Rᴴ := by
  dsimp [diracRiccatiResidual, rowRiccatiVelocity]
  simp only [Matrix.conjTranspose_sub, Matrix.conjTranspose_add, Matrix.conjTranspose_mul,
    Matrix.mul_assoc]

/-- Time-dependent TDVP dynamical Dirac–Riccati law:
`i Ṙ = H₂₁ + H₂₂ R - R H₁₁ - R H₁₂ R` up to right multiplication by `X`. -/
theorem dynamical_diracRiccati_from_tdvp
    {H₁₁ H₁₂ H₂₁ H₂₂ R Rdot X Xdot : Matrix (Fin n) (Fin n) ℂ}
    (hX : Xdot = (-Complex.I) • ((H₁₁ + H₁₂ * R) * X))
    (hRX : Rdot * X + R * Xdot = (-Complex.I) • ((H₂₁ + H₂₂ * R) * X)) :
    (Complex.I • Rdot - diracRiccatiResidual H₁₁ H₁₂ H₂₁ H₂₂ R) * X = 0 := by
  dsimp [diracRiccatiResidual]
  have h1 : Complex.I • (Rdot * X + R * Xdot) = (H₂₁ + H₂₂ * R) * X := by
    rw [hRX, smul_smul, show Complex.I * -Complex.I = 1 by
      rw [mul_neg, Complex.I_mul_I, neg_neg], one_smul]
  have h2 : Complex.I • Xdot = (H₁₁ + H₁₂ * R) * X := by
    rw [hX, smul_smul, show Complex.I * -Complex.I = 1 by
      rw [mul_neg, Complex.I_mul_I, neg_neg], one_smul]
  calc
    (Complex.I • Rdot - (H₂₁ + H₂₂ * R - R * H₁₁ - R * H₁₂ * R)) * X
        = Complex.I • (Rdot * X) + R * (Complex.I • Xdot) - (H₂₁ + H₂₂ * R) * X := by
          rw [h2]
          simp only [sub_mul, add_mul, smul_mul_assoc, Matrix.mul_assoc]
          noncomm_ring
    _ = Complex.I • (Rdot * X + R * Xdot) - (H₂₁ + H₂₂ * R) * X := by
          rw [smul_add, mul_smul_comm]
    _ = 0 := by rw [h1, sub_self]

/-- Constant free-mass RKB kinetic-balance Gram scaling `S_SS = ((2m)²)⁻¹ • T_LL` preserves
Hermiticity of `T_LL`. -/
theorem constantMass_RKB_gram_hermitian {T_LL : Matrix (Fin n) (Fin n) ℂ}
    (hT : T_LLᴴ = T_LL) (m : ℝ) :
    (((1 / (2 * m) ^ 2 : ℝ) : ℂ) • T_LL)ᴴ = ((1 / (2 * m) ^ 2 : ℝ) : ℂ) • T_LL := by
  rw [Matrix.conjTranspose_smul, hT, Complex.star_def, Complex.conj_ofReal]

end InfoGeometry.Canonical.RelativisticFMDRiccatiDecoupling
