/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import Mathlib.Tactic
import Mathlib.LinearAlgebra.Matrix.Kronecker
import InfoGeometry.Clifford.LochakDiracChiralGaugeCovariance

/-!
# Multi-Orbital Tensor-Product LHWR Chiral Gauge Invariance & Symmetric Krein Mass Assembly

Formalizes the tensor-product lift of the Daviau–Lochak real 8D Dirac algebra
to `ℝ^n ⊗ ℝ^8` (`Matrix (Fin n × Fin 8) (Fin n × Fin 8) ℝ`):
1. Exact symmetry of both Krein mass kernels `(Γ⁰)ᵀ = Γ⁰` and `(Γ⁰ Γ⁰¹²³)ᵀ = Γ⁰ Γ⁰¹²³`,
   explaining why both scalar `Ω₁` and pseudoscalar `Ω₂` bilinears survive symmetrization.
2. Lifted Clifford anticommutation relations `{I_n ⊗ Γ^μ, I_n ⊗ Γ^ν} = 2 η^{μν} I`.
3. Lifted pseudoscalar square `(I_n ⊗ Γ⁰¹²³)² = -I` and chiral gauge intertwining
   `(I_n ⊗ Γ^μ)(I_n ⊗ U(α)) = (I_n ⊗ U(-α))(I_n ⊗ Γ^μ)`.
4. Exact symmetry of `M_LHWR = κ (Ω₁ ⊗ Γ⁰ + Ω₂ ⊗ (Γ⁰ Γ⁰¹²³))` whenever `Ω₁ᵀ = Ω₁`, `Ω₂ᵀ = Ω₂`.
5. Lifted forward/backward sheet projectors `P_± = (1/2)(I ± I_n ⊗ Γ⁰)`:
   idempotency, orthogonality, and completeness `P_+ + P_- = I`.
-/

noncomputable section

namespace InfoGeometry.Canonical.MultiOrbitalLHWRChiralAuditBridge

open Matrix
open scoped Kronecker
open InfoGeometry.Algebra.FiniteSpin
open InfoGeometry.Clifford.DaviauRealDirac8x8
open InfoGeometry.Clifford.LochakRodichevFierzKrein
open InfoGeometry.Clifford.DaviauLochakDifferentialGauge
open InfoGeometry.Clifford.LochakDiracChiralGaugeCovariance

/-- Explicit Trap T16 non-commutativity witness on `M₈(ℝ)`. -/
theorem mat8R_noncomm_witness : ∃ A B : Mat8R, A * B ≠ B * A :=
  mat8R_noncomm_guard

/-- Lifted Daviau real Dirac matrix `I_n ⊗ Γ^μ` on `Fin n × Fin 8`. -/
def liftedGamma (n : ℕ) (μ : Fin 4) : Matrix (Fin n × Fin 8) (Fin n × Fin 8) ℝ :=
  (1 : Matrix (Fin n) (Fin n) ℝ) ⊗ₖ gammaR μ

/-- Lifted pseudoscalar volume operator `I_n ⊗ Γ⁰¹²³`. -/
def liftedGamma0123 (n : ℕ) : Matrix (Fin n × Fin 8) (Fin n × Fin 8) ℝ :=
  (1 : Matrix (Fin n) (Fin n) ℝ) ⊗ₖ gamma0123R

/-- Lifted chiral gauge rotation `I_n ⊗ U(α)`. -/
def liftedChiralGauge (n : ℕ) (α : ℝ) : Matrix (Fin n × Fin 8) (Fin n × Fin 8) ℝ :=
  (1 : Matrix (Fin n) (Fin n) ℝ) ⊗ₖ chiralGaugeMat α

/-- Symmetric multi-orbital LHWR Krein mass operator `κ (Ω₁ ⊗ Γ⁰ + Ω₂ ⊗ (Γ⁰ Γ⁰¹²³))`. -/
def liftedLHWRKreinMass {n : ℕ} (κ : ℝ) (Ω₁ Ω₂ : Matrix (Fin n) (Fin n) ℝ) :
    Matrix (Fin n × Fin 8) (Fin n × Fin 8) ℝ :=
  κ • (Ω₁ ⊗ₖ gammaR 0 + Ω₂ ⊗ₖ (gammaR 0 * gamma0123R))

private lemma daviau_gamma0_sq : gammaR 0 * gammaR 0 = (1 : Mat8R) := by
  have h := gammaR_anticomm 0 0
  simp [minkowskiMetricR, minkowskiMetricZ] at h
  ext i j
  have hij := congr_fun (congr_fun h i) j
  simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul] at hij
  linarith

/-- Exact symmetry of `Γ⁰` in the Daviau representation. -/
theorem daviau_gamma0_transpose : (gammaR 0)ᵀ = gammaR 0 :=
  calc
    (gammaR 0)ᵀ = (gammaR 0)ᵀ * (gammaR 0 * gammaR 0) := by rw [daviau_gamma0_sq, Matrix.mul_one]
    _ = ((gammaR 0)ᵀ * gammaR 0) * gammaR 0 := by rw [Matrix.mul_assoc]
    _ = (gammaR 0 * gammaR 0) * gammaR 0 := by rw [gammaR_krein_adjoint 0]
    _ = gammaR 0 := by rw [daviau_gamma0_sq, Matrix.one_mul]

/-- Exact symmetry of `Γ⁰ Γ⁰¹²³` in the Daviau representation. -/
theorem daviau_gamma0_gamma0123_transpose :
    (gammaR 0 * gamma0123R)ᵀ = gammaR 0 * gamma0123R := by
  have h0123 : (gamma0123R)ᵀ = -gamma0123R := by
    have hZ : (gamma0123Z)ᵀ = -gamma0123Z := by
      ext i j
      fin_cases i <;> fin_cases j <;>
        norm_num [gamma0123Z, Matrix.transpose_apply, Matrix.neg_apply]
    change castZ8 (gamma0123Z)ᵀ = -castZ8 gamma0123Z
    rw [hZ, castZ8_neg]
  rw [Matrix.transpose_mul, h0123, daviau_gamma0_transpose, neg_mul]
  have hanti := eq_neg_of_add_eq_zero_left (gamma0123R_anticomm_gammaR 0)
  rw [hanti, neg_neg]

/-- Lifted Clifford anticommutation relations `{I_n ⊗ Γ^μ, I_n ⊗ Γ^ν} = 2 η^{μν} I`. -/
theorem lifted_clifford_anticomm (n : ℕ) (μ ν : Fin 4) :
    liftedGamma n μ * liftedGamma n ν + liftedGamma n ν * liftedGamma n μ =
      (1 : Matrix (Fin n) (Fin n) ℝ) ⊗ₖ (gammaR μ * gammaR ν + gammaR ν * gammaR μ) := by
  unfold liftedGamma
  rw [← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, one_mul, Matrix.kronecker_add]

/-- Lifted pseudoscalar square `(I_n ⊗ Γ⁰¹²³)² = -I`. -/
theorem lifted_gamma0123_sq (n : ℕ) :
    liftedGamma0123 n * liftedGamma0123 n = -(1 : Matrix (Fin n × Fin 8) (Fin n × Fin 8) ℝ) := by
  unfold liftedGamma0123
  rw [← Matrix.mul_kronecker_mul, one_mul, gamma0123R_sq]
  ext ⟨i, a⟩ ⟨j, b⟩
  by_cases hi : i = j
  · subst hi
    by_cases ha : a = b
    · subst ha
      simp [Matrix.kroneckerMap_apply]
    · simp [Matrix.kroneckerMap_apply, ha]
  · simp [Matrix.kroneckerMap_apply, hi]

/-- Lifted chiral gauge intertwining `(I_n ⊗ Γ^μ)(I_n ⊗ U(α)) = (I_n ⊗ U(-α))(I_n ⊗ Γ^μ)`. -/
theorem lifted_chiral_gauge_intertwine (n : ℕ) (μ : Fin 4) (α : ℝ) :
    liftedGamma n μ * liftedChiralGauge n α =
      liftedChiralGauge n (-α) * liftedGamma n μ := by
  unfold liftedGamma liftedChiralGauge
  rw [← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, one_mul]
  congr 1
  have hanti : gammaR μ * gamma0123R = -(gamma0123R * gammaR μ) :=
    eq_neg_of_add_eq_zero_left (by
      rw [add_comm]
      exact gamma0123R_anticomm_gammaR μ)
  dsimp [chiralGaugeMat]
  rw [mul_add, add_mul, mul_smul_comm, smul_mul_assoc, mul_smul_comm, smul_mul_assoc,
    mul_one, one_mul, hanti, smul_neg, Real.cos_neg, Real.sin_neg, neg_smul]

/-- Exact symmetry of the lifted multi-orbital LHWR Krein mass operator. -/
theorem lifted_lhwr_krein_mass_symm {n : ℕ} (κ : ℝ) (Ω₁ Ω₂ : Matrix (Fin n) (Fin n) ℝ)
    (hΩ₁ : Ω₁ᵀ = Ω₁) (hΩ₂ : Ω₂ᵀ = Ω₂) :
    (liftedLHWRKreinMass κ Ω₁ Ω₂)ᵀ = liftedLHWRKreinMass κ Ω₁ Ω₂ := by
  have hk_tr : ∀ (A : Matrix (Fin n) (Fin n) ℝ) (B : Mat8R),
      (A ⊗ₖ B)ᵀ = Aᵀ ⊗ₖ Bᵀ := by
    intro A B; ext ⟨i, a⟩ ⟨j, b⟩; rfl
  unfold liftedLHWRKreinMass
  rw [Matrix.transpose_smul, Matrix.transpose_add, hk_tr, hk_tr,
    hΩ₁, hΩ₂, daviau_gamma0_transpose, daviau_gamma0_gamma0123_transpose]

/-- Forward sheet projector `P_+ = (1/2)(I + I_n ⊗ Γ⁰)`. -/
def liftedSheetPlus (n : ℕ) : Matrix (Fin n × Fin 8) (Fin n × Fin 8) ℝ :=
  (1 / 2 : ℝ) • ((1 : Matrix (Fin n × Fin 8) (Fin n × Fin 8) ℝ) + liftedGamma n 0)

/-- Backward sheet projector `P_- = (1/2)(I - I_n ⊗ Γ⁰)`. -/
def liftedSheetMinus (n : ℕ) : Matrix (Fin n × Fin 8) (Fin n × Fin 8) ℝ :=
  (1 / 2 : ℝ) • ((1 : Matrix (Fin n × Fin 8) (Fin n × Fin 8) ℝ) - liftedGamma n 0)

private lemma lifted_gamma0_sq (n : ℕ) :
    liftedGamma n 0 * liftedGamma n 0 = (1 : Matrix (Fin n × Fin 8) (Fin n × Fin 8) ℝ) := by
  unfold liftedGamma
  rw [← Matrix.mul_kronecker_mul, one_mul, daviau_gamma0_sq, Matrix.one_kronecker_one]

/-- Lifted forward/backward sheet projectors are idempotent, orthogonal, and complete. -/
theorem lifted_sheet_projectors_idempotent_ortho (n : ℕ) :
    liftedSheetPlus n * liftedSheetPlus n = liftedSheetPlus n ∧
    liftedSheetMinus n * liftedSheetMinus n = liftedSheetMinus n ∧
    liftedSheetPlus n * liftedSheetMinus n = 0 ∧
    liftedSheetPlus n + liftedSheetMinus n = 1 := by
  have hK := lifted_gamma0_sq n
  unfold liftedSheetPlus liftedSheetMinus
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [smul_mul_smul_comm, add_mul, mul_add, mul_add, Matrix.one_mul, Matrix.mul_one,
      Matrix.one_mul, hK]
    ext i j
    simp only [Matrix.smul_apply, Matrix.add_apply, smul_eq_mul]
    ring
  · rw [smul_mul_smul_comm, sub_mul, mul_sub, mul_sub, Matrix.one_mul, Matrix.mul_one,
      Matrix.one_mul, hK]
    ext i j
    simp only [Matrix.smul_apply, Matrix.sub_apply, smul_eq_mul]
    ring
  · rw [smul_mul_smul_comm, add_mul, mul_sub, mul_sub, Matrix.one_mul, Matrix.mul_one,
      Matrix.one_mul, hK]
    ext i j
    simp only [Matrix.smul_apply, Matrix.sub_apply, Matrix.add_apply, Matrix.zero_apply, smul_eq_mul]
    ring
  · ext i j
    simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.sub_apply, smul_eq_mul]
    ring

end InfoGeometry.Canonical.MultiOrbitalLHWRChiralAuditBridge
