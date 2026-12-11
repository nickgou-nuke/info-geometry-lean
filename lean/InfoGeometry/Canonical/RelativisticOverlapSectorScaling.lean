/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import InfoGeometry.Canonical.LoxodromicHorizonThreeProjectorFlow
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

/-!
# Boosted Gram matrices: per-sector two-sided scaling and its obstruction

Vectors `χ_i ∈ ℝ⁴` are boosted along `z` by `Λ(ζ) = e^{ζ} P₁ + P₀ + e^{−ζ} P₂`
(`= loxodromicFlow ζ 1 0`), with the three-projector resolution of
`LoxodromicHorizonThreeProjectorFlow`. For rapidities `ζ : Fin m → ℝ` the Euclidean Gram matrix
of the boosted vectors decomposes exactly as

`G(ζ) = D₊ G₁ D₊ + G₀ + D₋ G₂ D₋`,  `D± = diag(e^{±ζ_i})`,  `G_a = (χ_i ⬝ P_a χ_j)`.

Proved here:

1. the sector decomposition above, for every `m`;
2. a single sector is cancelled exactly by two-sided diagonal scaling, and
   `det(D G D) = (∏ d_i)² det G`;
3. two-sided diagonal scaling preserves the `2 × 2` cross product `N₀₀ N₁₁ / (N₀₁ N₁₀)`;
4. **obstruction:** an explicit `2 × 2` boosted Gram matrix is NOT of the form `D_L G(0) D_R`
   for any diagonal `D_L, D_R`. So when several sectors are populated, diagonal (Sinkhorn/Ruiz)
   equilibration cannot undo the boost exactly.

Scope: vector representation (weights `e^{±ζ}`) and the Euclidean inner product only. Spinor
weights `e^{±ζ/2}`, the spinor boost `exp(ζ γ⁰γ³/2)`, orbital Gaussian factors and the Minkowski
form are not treated here.
-/

set_option autoImplicit false

noncomputable section

namespace InfoGeometry.Canonical.RelativisticOverlapSectorScaling

open Matrix
open InfoGeometry.Canonical.LoxodromicHorizonThreeProjectorFlow

/-! ## 1. Boost on vectors -/

/-- Longitudinal boost on `ℝ⁴`: `Λ(ζ) = e^{ζ} P₁ + P₀ + e^{−ζ} P₂`. -/
def boostVec (ζ : ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  Real.exp ζ • P1 + P0 + Real.exp (-ζ) • P2

theorem boostVec_eq_loxodromicFlow (ζ : ℝ) : boostVec ζ = loxodromicFlow ζ 1 0 := by
  unfold boostVec loxodromicFlow
  simp only [one_mul, neg_mul, zero_mul, Real.cos_zero, Real.sin_zero, one_smul, zero_smul,
    add_zero]
  abel

theorem P1_transpose : P1ᵀ = P1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [P1]

theorem P0_transpose : P0ᵀ = P0 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [P0]

theorem P2_transpose : P2ᵀ = P2 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [P2]

theorem boostVec_transpose (ζ : ℝ) : (boostVec ζ)ᵀ = boostVec ζ := by
  unfold boostVec
  rw [transpose_add, transpose_add, transpose_smul, transpose_smul, P1_transpose, P0_transpose,
    P2_transpose]

/-- `Λ(a)ᵀ Λ(b) = e^{a} e^{b} P₁ + P₀ + e^{−a} e^{−b} P₂`. -/
theorem boostVec_transpose_mul (a b : ℝ) :
    (boostVec a)ᵀ * boostVec b =
      (Real.exp a * Real.exp b) • P1 + P0 + (Real.exp (-a) * Real.exp (-b)) • P2 := by
  obtain ⟨h1, h2, h0⟩ := projectors_idempotent
  obtain ⟨h12, h21, h10, h01, h20, h02⟩ := projectors_orthogonal
  rw [boostVec_transpose]
  unfold boostVec
  simp only [add_mul, mul_add, smul_mul_assoc, mul_smul_comm, smul_smul, h1, h2, h0, h12, h21,
    h10, h01, h20, h02, smul_zero, add_zero, zero_add]
  module

/-- `(A χ) ⬝ (B χ') = χ ⬝ (Aᵀ B χ')`. -/
theorem mulVec_dot_mulVec (A B : Matrix (Fin 4) (Fin 4) ℝ) (χ χ' : Fin 4 → ℝ) :
    (A *ᵥ χ) ⬝ᵥ (B *ᵥ χ') = χ ⬝ᵥ ((Aᵀ * B) *ᵥ χ') := by
  rw [← vecMul_transpose, ← dotProduct_mulVec, mulVec_mulVec]

/-! ## 2. Sector decomposition of the boosted Gram matrix -/

/-- Sector Gram matrix `(G_a)_{ij} = χ_i ⬝ P_a χ_j`. -/
def sectorGram {m : ℕ} (Pa : Matrix (Fin 4) (Fin 4) ℝ) (χ : Fin m → Fin 4 → ℝ) :
    Matrix (Fin m) (Fin m) ℝ :=
  Matrix.of fun i j => χ i ⬝ᵥ (Pa *ᵥ χ j)

/-- Gram matrix of the boosted vectors `Λ(ζ_i) χ_i`. -/
def boostedGram {m : ℕ} (ζ : Fin m → ℝ) (χ : Fin m → Fin 4 → ℝ) : Matrix (Fin m) (Fin m) ℝ :=
  Matrix.of fun i j => (boostVec (ζ i) *ᵥ χ i) ⬝ᵥ (boostVec (ζ j) *ᵥ χ j)

/-- Diagonal rapidity weights `diag(e^{ζ_i})`. -/
def rapidityDiag {m : ℕ} (ζ : Fin m → ℝ) : Matrix (Fin m) (Fin m) ℝ :=
  diagonal fun i => Real.exp (ζ i)

/-- **Sector decomposition:** `G(ζ) = D₊ G₁ D₊ + G₀ + D₋ G₂ D₋`. -/
theorem boostedGram_sector_decomposition {m : ℕ} (ζ : Fin m → ℝ) (χ : Fin m → Fin 4 → ℝ) :
    boostedGram ζ χ =
      rapidityDiag ζ * sectorGram P1 χ * rapidityDiag ζ + sectorGram P0 χ +
        rapidityDiag (fun i => -ζ i) * sectorGram P2 χ * rapidityDiag (fun i => -ζ i) := by
  ext i j
  simp only [boostedGram, sectorGram, rapidityDiag, of_apply, Matrix.add_apply, diagonal_mul,
    mul_diagonal, mulVec_dot_mulVec, boostVec_transpose_mul, add_mulVec, smul_mulVec,
    dotProduct_add, dotProduct_smul, smul_eq_mul]
  ring

/-- At zero rapidity the boosted Gram matrix is the rest-frame Gram `G₁ + G₀ + G₂`. -/
theorem boostedGram_zero {m : ℕ} (χ : Fin m → Fin 4 → ℝ) :
    boostedGram (fun _ => 0) χ = sectorGram P1 χ + sectorGram P0 χ + sectorGram P2 χ := by
  rw [boostedGram_sector_decomposition]
  have hD : rapidityDiag (fun _ : Fin m => (0 : ℝ)) = 1 := by
    simp [rapidityDiag]
  have hD' : rapidityDiag (fun _ : Fin m => -(0 : ℝ)) = 1 := by
    simp [rapidityDiag]
  rw [hD, hD', Matrix.mul_one, Matrix.one_mul, Matrix.mul_one, Matrix.one_mul]

/-! ## 3. Single-sector cancellation, determinant scaling, cross-product invariant -/

/-- A single sector is undone exactly: `D₋ (D₊ G D₊) D₋ = G`. -/
theorem rapidityDiag_cancel {m : ℕ} (ζ : Fin m → ℝ) (G : Matrix (Fin m) (Fin m) ℝ) :
    rapidityDiag (fun i => -ζ i) * (rapidityDiag ζ * G * rapidityDiag ζ) *
        rapidityDiag (fun i => -ζ i) = G := by
  ext i j
  simp only [rapidityDiag, diagonal_mul, mul_diagonal]
  have hi : Real.exp (-ζ i) * Real.exp (ζ i) = 1 := by rw [← Real.exp_add, neg_add_cancel,
    Real.exp_zero]
  have hj : Real.exp (ζ j) * Real.exp (-ζ j) = 1 := by rw [← Real.exp_add, add_neg_cancel,
    Real.exp_zero]
  calc Real.exp (-ζ i) * (Real.exp (ζ i) * G i j * Real.exp (ζ j)) * Real.exp (-ζ j)
      = (Real.exp (-ζ i) * Real.exp (ζ i)) * G i j * (Real.exp (ζ j) * Real.exp (-ζ j)) := by
        simp only [mul_assoc]
    _ = G i j := by rw [hi, hj, one_mul, mul_one]

/-- Pure outgoing sector (`G₀ = G₂ = 0`): two-sided scaling by `D₋` recovers the rest frame. -/
theorem pure_outgoing_sector_cancel {m : ℕ} (ζ : Fin m → ℝ) (χ : Fin m → Fin 4 → ℝ)
    (h0 : sectorGram P0 χ = 0) (h2 : sectorGram P2 χ = 0) :
    rapidityDiag (fun i => -ζ i) * boostedGram ζ χ * rapidityDiag (fun i => -ζ i) =
      boostedGram (fun _ => 0) χ := by
  rw [boostedGram_sector_decomposition, boostedGram_zero, h0, h2, Matrix.mul_zero,
    Matrix.zero_mul, add_zero, add_zero, add_zero, add_zero, rapidityDiag_cancel]

/-- `det(D G D) = (∏ d_i)² det G`. -/
theorem det_two_sided_diagonal {m : ℕ} (d : Fin m → ℝ) (G : Matrix (Fin m) (Fin m) ℝ) :
    (diagonal d * G * diagonal d).det = (∏ i, d i) ^ 2 * G.det := by
  rw [det_mul, det_mul, det_diagonal]
  ring

/-- Two-sided diagonal scaling preserves the `2 × 2` cross product. -/
theorem two_sided_cross_invariant (M : Matrix (Fin 2) (Fin 2) ℝ) (dL dR : Fin 2 → ℝ) :
    let N := diagonal dL * M * diagonal dR
    N 0 0 * N 1 1 * (M 0 1 * M 1 0) = N 0 1 * N 1 0 * (M 0 0 * M 1 1) := by
  intro N
  simp only [N, diagonal_mul, mul_diagonal]
  ring

/-! ## 4. Obstruction when several sectors are populated -/

/-- Explicit non-commutativity witness on `2 × 2` real matrices. -/
theorem exists_noncomm_mat2 : ∃ A B : Matrix (Fin 2) (Fin 2) ℝ, A * B ≠ B * A := by
  refine ⟨!![0, 1; 0, 0], !![0, 0; 1, 0], ?_⟩
  intro h
  have h00 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℝ => M 0 0) h
  simp [Matrix.mul_apply, Fin.sum_univ_two] at h00

/-- Two copies of the rest-frame vector `(t, x, y, z) = (1, 1, 0, 0)`, populating all three
sectors (`χ ⬝ P₁ χ = 1/2`, `χ ⬝ P₀ χ = 1`, `χ ⬝ P₂ χ = 1/2`). -/
def witnessVectors : Fin 2 → Fin 4 → ℝ := fun _ => ![1, 1, 0, 0]

/-- Rapidities `(log 2, 0)`. -/
def witnessRapidity : Fin 2 → ℝ := ![Real.log 2, 0]

theorem witness_sectorGram :
    (∀ i j, sectorGram P1 witnessVectors i j = 1 / 2) ∧
      (∀ i j, sectorGram P0 witnessVectors i j = 1) ∧
        (∀ i j, sectorGram P2 witnessVectors i j = 1 / 2) := by
  refine ⟨fun i j => ?_, fun i j => ?_, fun i j => ?_⟩ <;>
    simp [sectorGram, witnessVectors, P1, P0, P2, dotProduct, mulVec, Fin.sum_univ_four]

theorem witness_boostedGram_entries :
    boostedGram witnessRapidity witnessVectors 0 0 = 25 / 8 ∧
      boostedGram witnessRapidity witnessVectors 0 1 = 9 / 4 ∧
        boostedGram witnessRapidity witnessVectors 1 0 = 9 / 4 ∧
          boostedGram witnessRapidity witnessVectors 1 1 = 2 := by
  obtain ⟨g1, g0, g2⟩ := witness_sectorGram
  have e2 : Real.exp (Real.log 2) = 2 := Real.exp_log (by norm_num)
  have em2 : Real.exp (-Real.log 2) = 1 / 2 := by rw [Real.exp_neg, e2]; norm_num
  rw [boostedGram_sector_decomposition]
  simp only [Matrix.add_apply, rapidityDiag, diagonal_mul, mul_diagonal, g1, g0, g2, witnessRapidity]
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
    simp [e2, em2] <;> norm_num

theorem witness_restGram_entries (i j : Fin 2) :
    boostedGram (fun _ => 0) witnessVectors i j = 2 := by
  obtain ⟨g1, g0, g2⟩ := witness_sectorGram
  rw [boostedGram_zero, Matrix.add_apply, Matrix.add_apply, g1, g0, g2]
  norm_num

/-- **Obstruction:** the boosted Gram matrix of the witness is not a two-sided diagonal
rescaling of its rest-frame Gram matrix. -/
theorem boosted_gram_not_two_sided_scaling :
    ¬ ∃ dL dR : Fin 2 → ℝ,
      diagonal dL * boostedGram (fun _ => 0) witnessVectors * diagonal dR =
        boostedGram witnessRapidity witnessVectors := by
  rintro ⟨dL, dR, h⟩
  have hinv := two_sided_cross_invariant (boostedGram (fun _ => 0) witnessVectors) dL dR
  simp only at hinv
  rw [h] at hinv
  obtain ⟨b00, b01, b10, b11⟩ := witness_boostedGram_entries
  rw [b00, b01, b10, b11, witness_restGram_entries, witness_restGram_entries,
    witness_restGram_entries, witness_restGram_entries] at hinv
  norm_num at hinv

end InfoGeometry.Canonical.RelativisticOverlapSectorScaling
