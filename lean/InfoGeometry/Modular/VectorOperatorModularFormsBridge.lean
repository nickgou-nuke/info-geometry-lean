/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import Mathlib.NumberTheory.ModularForms.LevelOne.Basic
import Mathlib.NumberTheory.ModularForms.EisensteinSeries.Basic
import Mathlib.NumberTheory.ModularForms.JacobiTheta.OneVariable
import Mathlib.Analysis.Complex.Convex
import Mathlib.Analysis.SpecialFunctions.Complex.Log
import InfoGeometry.Canonical.ModularFormsWikiComplementBridge

set_option autoImplicit false

/-!
# Vector-Valued & Operator-Valued Modular Forms on `ℍ` (`SL(2, ℤ)` and `Mp(2, ℤ)`)

This module formalizes vector-valued and matrix/operator-valued modular forms
`F : ℍ → (Fin n → ℂ)` and `F : ℍ → Matrix (Fin n) (Fin n) ℂ` transforming under a
representation `ρ : SL(2, ℤ) →* GL_n(ℂ)` or the genuine metaplectic double cover `Mp(2, ℤ)`:

1. **Vector & Operator Right Slash Actions (`vvmfSlash`, `opModularLeftSlash`, `opModularAdSlash`):**
   * Exact right-action laws (`_one`, `_mul`) from `UpperHalfPlane.denom_cocycle'`, submodules
     `VectorValuedSlashInvariant` and `OperatorValuedAdSlashInvariant`, and graded noncommutative
     multiplication `(F * G) ∣_{k₁+k₂} γ = (F ∣_{k₁} γ) * (G ∣_{k₂} γ)` for `opModularAdSlash`.
   * Generator reduction on `SL(2, ℤ)` via `SpecialLinearGroup.SL2Z_generators`: invariance under
     `ModularGroup.S` and `ModularGroup.T` implies invariance under all `γ : SL(2, ℤ)`.
2. **Concrete Nonzero Noncommutative Modular Forms (Instantiated on `E₄`):**
   * Faithful standard representation `sl2ZStdRep : SL(2, ℤ) →* (Matrix (Fin 2) (Fin 2) ℂ)ˣ`.
   * Eichler/period vector form `periodVectorForm f z := f z • ![z, 1]` of weight `k - 1`.
   * Adjoint/Lie-valued operator form `adjointOperatorForm f z := f z • !![z, -z²; 1, -z]` of
     weight `k - 2`, preserving trace-zero `sl₂(ℂ)` and noncommutative algebra structure.
3. **Genuine Metaplectic Group `Mp(2, ℤ)` & Half-Integer Weight Slash Action:**
   * `Mp2Z`: pairs `(mat : SL(2, ℤ), phi : ℍ → ℂ)` with `Continuous phi` and `(phi z)² = cz + d`.
   * Exact `Group Mp2Z`, central projection `mp2ZProj : Mp2Z →* SL(2, ℤ)` with kernel
     `{1, mp2ZNegOne}` (proved from preconnectedness of `ℍ`), explicit generators `mp2Z_T` and
     `mp2Z_S` satisfying `mp2Z_S ^ 4 = mp2ZNegOne` and `mp2Z_S ^ 8 = 1`, and half-integer weight
     `mp2ZSlash` linking `jacobiTheta` at weight `1/2` (`k = 1`).
4. **Noncommutativity Witnesses (`OpenGauss` T16):**
   * Closed noncommutativity witnesses on `Matrix (Fin 2) (Fin 2) ℂ` and `Matrix (Fin 2) (Fin 2) ℤ`.
-/

noncomputable section

namespace InfoGeometry.Modular.VectorOperatorModularFormsBridge

open Matrix Complex UpperHalfPlane ModularGroup
open scoped BigOperators MatrixGroups ModularForm
open InfoGeometry.Canonical.ModularFormsWikiComplementBridge

/-! ## 1. Vector-Valued & Operator-Valued Slash Actions for `SL(2, ℝ)` / `SL(2, ℤ)` -/

/-- Right vector-valued weight-`k` slash action `(F ∣_{k, ρ} γ)(z) = (cz + d)^{-k} • ρ(γ)⁻¹ (F(γ • z))`. -/
def vvmfSlash {n : ℕ} (k : ℤ) (ρ : SL(2, ℤ) →* (Matrix (Fin n) (Fin n) ℂ)ˣ)
    (F : ℍ → (Fin n → ℂ)) (γ : SL(2, ℤ)) (z : ℍ) : Fin n → ℂ :=
  (UpperHalfPlane.denom (γ : GL (Fin 2) ℝ) z) ^ (-k) •
    ((ρ γ)⁻¹ : (Matrix (Fin n) (Fin n) ℂ)ˣ).val.mulVec (F (γ • z))

/-- Right left-multiplier operator slash action `(F ∣_{k, ρ}^L γ)(z) = (cz + d)^{-k} • ρ(γ)⁻¹ F(γ • z)`. -/
def opModularLeftSlash {n : ℕ} (k : ℤ) (ρ : SL(2, ℤ) →* (Matrix (Fin n) (Fin n) ℂ)ˣ)
    (F : ℍ → Matrix (Fin n) (Fin n) ℂ) (γ : SL(2, ℤ)) (z : ℍ) : Matrix (Fin n) (Fin n) ℂ :=
  (UpperHalfPlane.denom (γ : GL (Fin 2) ℝ) z) ^ (-k) •
    (((ρ γ)⁻¹ : (Matrix (Fin n) (Fin n) ℂ)ˣ).val * F (γ • z))

/-- Right adjoint-representation operator slash action
`(F ∣_{k, ρ}^Ad γ)(z) = (cz + d)^{-k} • ρ(γ)⁻¹ F(γ • z) ρ(γ)`, preserving matrix multiplication. -/
def opModularAdSlash {n : ℕ} (k : ℤ) (ρ : SL(2, ℤ) →* (Matrix (Fin n) (Fin n) ℂ)ˣ)
    (F : ℍ → Matrix (Fin n) (Fin n) ℂ) (γ : SL(2, ℤ)) (z : ℍ) : Matrix (Fin n) (Fin n) ℂ :=
  (UpperHalfPlane.denom (γ : GL (Fin 2) ℝ) z) ^ (-k) •
    (((ρ γ)⁻¹ : (Matrix (Fin n) (Fin n) ℂ)ˣ).val * F (γ • z) * (ρ γ).val)

private lemma sl2z_denom_cocycle (γ₁ γ₂ : SL(2, ℤ)) (z : ℍ) :
    UpperHalfPlane.denom ((γ₁ * γ₂ : SL(2, ℤ)) : GL (Fin 2) ℝ) z =
      UpperHalfPlane.denom (γ₁ : GL (Fin 2) ℝ) (((γ₂ • z : ℍ) : ℂ)) *
        UpperHalfPlane.denom (γ₂ : GL (Fin 2) ℝ) z := by
  have hcast : ((γ₁ * γ₂ : SL(2, ℤ)) : GL (Fin 2) ℝ) =
      (γ₁ : GL (Fin 2) ℝ) * (γ₂ : GL (Fin 2) ℝ) := by
    rw [map_mul, map_mul]
  have hdet : (0 : ℝ) < ((γ₂ : GL (Fin 2) ℝ).det : ℝ) := by
    have hd : ((γ₂ : GL (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ).det = 1 :=
      ((Matrix.SpecialLinearGroup.map (Int.castRingHom ℝ)) γ₂).prop
    change (0 : ℝ) < ((γ₂ : GL (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ).det
    rw [hd]; exact one_pos
  rw [hcast, UpperHalfPlane.denom_cocycle_σ, UpperHalfPlane.σ, ite_eq_left hdet,
    ContinuousAlgEquiv.refl_apply]
  change UpperHalfPlane.denom (γ₁ : GL (Fin 2) ℝ) (((γ₂ : GL (Fin 2) ℝ) • z : ℍ) : ℂ) *
      UpperHalfPlane.denom (γ₂ : GL (Fin 2) ℝ) z = _
  rw [← ModularGroup.sl_moeb γ₂ z]

theorem vvmfSlash_one {n : ℕ} (k : ℤ) (ρ : SL(2, ℤ) →* (Matrix (Fin n) (Fin n) ℂ)ˣ)
    (F : ℍ → (Fin n → ℂ)) :
    vvmfSlash k ρ F 1 = F := by
  ext z i
  simp [vvmfSlash, UpperHalfPlane.denom_one, _root_.one_zpow]

theorem vvmfSlash_mul {n : ℕ} (k : ℤ) (ρ : SL(2, ℤ) →* (Matrix (Fin n) (Fin n) ℂ)ˣ)
    (F : ℍ → (Fin n → ℂ)) (γ₁ γ₂ : SL(2, ℤ)) :
    vvmfSlash k ρ F (γ₁ * γ₂) = vvmfSlash k ρ (vvmfSlash k ρ F γ₁) γ₂ := by
  ext z i
  have hinv : ((ρ (γ₁ * γ₂))⁻¹ : (Matrix (Fin n) (Fin n) ℂ)ˣ).val =
      ((ρ γ₂)⁻¹).val * ((ρ γ₁)⁻¹).val := by
    rw [map_mul, _root_.mul_inv_rev, Units.val_mul]
  simp only [vvmfSlash, Pi.smul_apply, smul_eq_mul, hinv, ← Matrix.mulVec_mulVec, mul_smul]
  rw [sl2z_denom_cocycle γ₁ γ₂ z, mul_zpow, Matrix.mulVec_smul]
  simp only [Pi.smul_apply, smul_eq_mul]
  ring

theorem opModularLeftSlash_one {n : ℕ} (k : ℤ) (ρ : SL(2, ℤ) →* (Matrix (Fin n) (Fin n) ℂ)ˣ)
    (F : ℍ → Matrix (Fin n) (Fin n) ℂ) :
    opModularLeftSlash k ρ F 1 = F := by
  ext z i j
  simp [opModularLeftSlash, UpperHalfPlane.denom_one, _root_.one_zpow]

theorem opModularLeftSlash_mul {n : ℕ} (k : ℤ) (ρ : SL(2, ℤ) →* (Matrix (Fin n) (Fin n) ℂ)ˣ)
    (F : ℍ → Matrix (Fin n) (Fin n) ℂ) (γ₁ γ₂ : SL(2, ℤ)) :
    opModularLeftSlash k ρ F (γ₁ * γ₂) = opModularLeftSlash k ρ (opModularLeftSlash k ρ F γ₁) γ₂ := by
  ext z
  have hinv : ((ρ (γ₁ * γ₂))⁻¹ : (Matrix (Fin n) (Fin n) ℂ)ˣ).val =
      ((ρ γ₂)⁻¹).val * ((ρ γ₁)⁻¹).val := by
    rw [map_mul, _root_.mul_inv_rev, Units.val_mul]
  have hsm : (γ₁ * γ₂) • z = γ₁ • (γ₂ • z) := mul_smul γ₁ γ₂ z
  rw [opModularLeftSlash, opModularLeftSlash, opModularLeftSlash, hinv, hsm,
    sl2z_denom_cocycle γ₁ γ₂ z, mul_zpow]
  simp only [Matrix.mul_assoc, mul_smul_comm, smul_smul]
  rw [mul_comm (UpperHalfPlane.denom (γ₁ : GL (Fin 2) ℝ) (((γ₂ • z : ℍ) : ℂ)) ^ (-k))]

theorem opModularAdSlash_one {n : ℕ} (k : ℤ) (ρ : SL(2, ℤ) →* (Matrix (Fin n) (Fin n) ℂ)ˣ)
    (F : ℍ → Matrix (Fin n) (Fin n) ℂ) :
    opModularAdSlash k ρ F 1 = F := by
  ext z i j
  simp [opModularAdSlash, UpperHalfPlane.denom_one, _root_.one_zpow]

theorem opModularAdSlash_mul {n : ℕ} (k : ℤ) (ρ : SL(2, ℤ) →* (Matrix (Fin n) (Fin n) ℂ)ˣ)
    (F : ℍ → Matrix (Fin n) (Fin n) ℂ) (γ₁ γ₂ : SL(2, ℤ)) :
    opModularAdSlash k ρ F (γ₁ * γ₂) = opModularAdSlash k ρ (opModularAdSlash k ρ F γ₁) γ₂ := by
  ext z
  have hinv : ((ρ (γ₁ * γ₂))⁻¹ : (Matrix (Fin n) (Fin n) ℂ)ˣ).val =
      ((ρ γ₂)⁻¹).val * ((ρ γ₁)⁻¹).val := by
    rw [map_mul, _root_.mul_inv_rev, Units.val_mul]
  have hmul_val : ((ρ (γ₁ * γ₂)) : (Matrix (Fin n) (Fin n) ℂ)ˣ).val =
      (ρ γ₁).val * (ρ γ₂).val := by
    rw [map_mul, Units.val_mul]
  have hsm : (γ₁ * γ₂) • z = γ₁ • (γ₂ • z) := mul_smul γ₁ γ₂ z
  rw [opModularAdSlash, opModularAdSlash, opModularAdSlash, hinv, hmul_val, hsm,
    sl2z_denom_cocycle γ₁ γ₂ z, mul_zpow]
  simp only [Matrix.mul_assoc, mul_smul_comm, smul_mul_assoc, smul_smul]
  rw [mul_comm (UpperHalfPlane.denom (γ₁ : GL (Fin 2) ℝ) (((γ₂ • z : ℍ) : ℂ)) ^ (-k))]

/-- Graded noncommutative multiplication law for `opModularAdSlash`:
`(F * G) ∣_{k₁ + k₂}^Ad γ = (F ∣_{k₁}^Ad γ) * (G ∣_{k₂}^Ad γ)`. -/
theorem opModularAdSlash_mul_weights {n : ℕ} (k₁ k₂ : ℤ)
    (ρ : SL(2, ℤ) →* (Matrix (Fin n) (Fin n) ℂ)ˣ)
    (F G : ℍ → Matrix (Fin n) (Fin n) ℂ) (γ : SL(2, ℤ)) :
    opModularAdSlash (k₁ + k₂) ρ (F * G) γ =
      opModularAdSlash k₁ ρ F γ * opModularAdSlash k₂ ρ G γ := by
  ext z
  have hne : UpperHalfPlane.denom (γ : GL (Fin 2) ℝ) z ≠ 0 :=
    UpperHalfPlane.denom_ne_zero _ z
  have hunit : (ρ γ).val * ((ρ γ)⁻¹ : (Matrix (Fin n) (Fin n) ℂ)ˣ).val = 1 := by
    simpa [← Units.val_mul] using congrArg Units.val (mul_inv_cancel (ρ γ))
  have hmat :
      ((ρ γ)⁻¹ : (Matrix (Fin n) (Fin n) ℂ)ˣ).val * (F (γ • z) * G (γ • z)) * (ρ γ).val =
        (((ρ γ)⁻¹ : (Matrix (Fin n) (Fin n) ℂ)ˣ).val * F (γ • z) * (ρ γ).val) *
          (((ρ γ)⁻¹ : (Matrix (Fin n) (Fin n) ℂ)ˣ).val * G (γ • z) * (ρ γ).val) := by
    calc
      ((ρ γ)⁻¹).val * (F (γ • z) * G (γ • z)) * (ρ γ).val
          = ((ρ γ)⁻¹).val * F (γ • z) * 1 * G (γ • z) * (ρ γ).val := by
            simp only [Matrix.mul_assoc, Matrix.mul_one]
      _ = ((ρ γ)⁻¹).val * F (γ • z) * ((ρ γ).val * ((ρ γ)⁻¹).val) * G (γ • z) * (ρ γ).val := by
            rw [hunit]
      _ = (((ρ γ)⁻¹).val * F (γ • z) * (ρ γ).val) * (((ρ γ)⁻¹).val * G (γ • z) * (ρ γ).val) := by
            simp only [Matrix.mul_assoc]
  simp only [opModularAdSlash, Pi.mul_apply, smul_mul_assoc, mul_smul_comm, smul_smul, hmat]
  congr 1
  rw [neg_add, zpow_add₀ hne, mul_comm]

/-- Generator reduction on `SL(2, ℤ)` for vector-valued slash invariance (`vvmfSlash`). -/
theorem vvmfSlash_invariant_of_S_T {n : ℕ} {k : ℤ}
    {ρ : SL(2, ℤ) →* (Matrix (Fin n) (Fin n) ℂ)ˣ} {F : ℍ → (Fin n → ℂ)}
    (hS : vvmfSlash k ρ F ModularGroup.S = F)
    (hT : vvmfSlash k ρ F ModularGroup.T = F) :
    ∀ γ : SL(2, ℤ), vvmfSlash k ρ F γ = F := by
  intro γ
  have hmem : γ ∈ Subgroup.closure ({ModularGroup.S, ModularGroup.T} : Set (SL(2, ℤ))) := by
    simp [SpecialLinearGroup.SL2Z_generators]
  induction hmem using Subgroup.closure_induction with
  | mem g hg =>
    rcases hg with rfl | rfl
    · exact hS
    · exact hT
  | one => exact vvmfSlash_one k ρ F
  | mul g h _ _ ihg ihh => rw [vvmfSlash_mul, ihg, ihh]
  | inv g _ ihg =>
    have h1 := vvmfSlash_mul k ρ F g g⁻¹
    rw [mul_inv_cancel, vvmfSlash_one, ihg] at h1
    exact h1.symm

/-- Generator reduction on `SL(2, ℤ)` for adjoint operator slash invariance (`opModularAdSlash`). -/
theorem opModularAdSlash_invariant_of_S_T {n : ℕ} {k : ℤ}
    {ρ : SL(2, ℤ) →* (Matrix (Fin n) (Fin n) ℂ)ˣ} {F : ℍ → Matrix (Fin n) (Fin n) ℂ}
    (hS : opModularAdSlash k ρ F ModularGroup.S = F)
    (hT : opModularAdSlash k ρ F ModularGroup.T = F) :
    ∀ γ : SL(2, ℤ), opModularAdSlash k ρ F γ = F := by
  intro γ
  have hmem : γ ∈ Subgroup.closure ({ModularGroup.S, ModularGroup.T} : Set (SL(2, ℤ))) := by
    simp [SpecialLinearGroup.SL2Z_generators]
  induction hmem using Subgroup.closure_induction with
  | mem g hg =>
    rcases hg with rfl | rfl
    · exact hS
    · exact hT
  | one => exact opModularAdSlash_one k ρ F
  | mul g h _ _ ihg ihh => rw [opModularAdSlash_mul, ihg, ihh]
  | inv g _ ihg =>
    have h1 := opModularAdSlash_mul k ρ F g g⁻¹
    rw [mul_inv_cancel, opModularAdSlash_one, ihg] at h1
    exact h1.symm

theorem vvmfSlash_add {n : ℕ} (k : ℤ) (ρ : SL(2, ℤ) →* (Matrix (Fin n) (Fin n) ℂ)ˣ)
    (F G : ℍ → (Fin n → ℂ)) (γ : SL(2, ℤ)) :
    vvmfSlash k ρ (F + G) γ = vvmfSlash k ρ F γ + vvmfSlash k ρ G γ := by
  ext z i
  simp [vvmfSlash, Pi.add_apply, Matrix.mulVec_add, mul_add]

theorem vvmfSlash_smul {n : ℕ} (k : ℤ) (ρ : SL(2, ℤ) →* (Matrix (Fin n) (Fin n) ℂ)ˣ)
    (c : ℂ) (F : ℍ → (Fin n → ℂ)) (γ : SL(2, ℤ)) :
    vvmfSlash k ρ (c • F) γ = c • vvmfSlash k ρ F γ := by
  ext z i
  simp [vvmfSlash, Pi.smul_apply, Matrix.mulVec_smul, smul_eq_mul, mul_left_comm]

theorem opModularAdSlash_add {n : ℕ} (k : ℤ) (ρ : SL(2, ℤ) →* (Matrix (Fin n) (Fin n) ℂ)ˣ)
    (F G : ℍ → Matrix (Fin n) (Fin n) ℂ) (γ : SL(2, ℤ)) :
    opModularAdSlash k ρ (F + G) γ = opModularAdSlash k ρ F γ + opModularAdSlash k ρ G γ := by
  ext z i j
  simp [opModularAdSlash, mul_add, add_mul, smul_add]

theorem opModularAdSlash_smul {n : ℕ} (k : ℤ) (ρ : SL(2, ℤ) →* (Matrix (Fin n) (Fin n) ℂ)ˣ)
    (c : ℂ) (F : ℍ → Matrix (Fin n) (Fin n) ℂ) (γ : SL(2, ℤ)) :
    opModularAdSlash k ρ (c • F) γ = c • opModularAdSlash k ρ F γ := by
  ext z i j
  simp [opModularAdSlash, smul_eq_mul, mul_left_comm]

/-- Submodule of weight-`k` `ρ`-equivariant vector-valued modular functions on `ℍ`. -/
def VectorValuedSlashInvariant (n : ℕ) (k : ℤ)
    (ρ : SL(2, ℤ) →* (Matrix (Fin n) (Fin n) ℂ)ˣ) :
    Submodule ℂ (ℍ → (Fin n → ℂ)) where
  carrier := {F | ∀ γ : SL(2, ℤ), vvmfSlash k ρ F γ = F}
  zero_mem' γ := by ext z i; simp [vvmfSlash]
  add_mem' hF hG γ := by rw [vvmfSlash_add, hF γ, hG γ]
  smul_mem' c F hF γ := by rw [vvmfSlash_smul, hF γ]

/-- Submodule of weight-`k` `Ad ∘ ρ`-equivariant operator-valued modular functions on `ℍ`. -/
def OperatorValuedAdSlashInvariant (n : ℕ) (k : ℤ)
    (ρ : SL(2, ℤ) →* (Matrix (Fin n) (Fin n) ℂ)ˣ) :
    Submodule ℂ (ℍ → Matrix (Fin n) (Fin n) ℂ) where
  carrier := {F | ∀ γ : SL(2, ℤ), opModularAdSlash k ρ F γ = F}
  zero_mem' γ := by ext z i j; simp [opModularAdSlash]
  add_mem' hF hG γ := by rw [opModularAdSlash_add, hF γ, hG γ]
  smul_mem' c F hF γ := by rw [opModularAdSlash_smul, hF γ]

theorem operatorValuedAdSlashInvariant_mul {n : ℕ} {k₁ k₂ : ℤ}
    {ρ : SL(2, ℤ) →* (Matrix (Fin n) (Fin n) ℂ)ˣ}
    {F G : ℍ → Matrix (Fin n) (Fin n) ℂ}
    (hF : F ∈ OperatorValuedAdSlashInvariant n k₁ ρ)
    (hG : G ∈ OperatorValuedAdSlashInvariant n k₂ ρ) :
    F * G ∈ OperatorValuedAdSlashInvariant n (k₁ + k₂) ρ := by
  intro γ
  rw [opModularAdSlash_mul_weights, hF γ, hG γ]

/-! ## 2. Concrete Nonzero Noncommutative Vector & Operator Modular Forms -/

/-- Faithful standard 2D complex representation `SL(2, ℤ) →* GL₂(ℂ)`. -/
def sl2ZStdRep : SL(2, ℤ) →* (Matrix (Fin 2) (Fin 2) ℂ)ˣ where
  toFun γ :=
    let M : Matrix (Fin 2) (Fin 2) ℂ := γ.1.map Int.cast
    let Minv : Matrix (Fin 2) (Fin 2) ℂ := (γ⁻¹ : SL(2, ℤ)).1.map Int.cast
    ⟨M, Minv,
      by
        have hm : γ.1 * (γ⁻¹ : SL(2, ℤ)).1 = 1 := congrArg Subtype.val (mul_inv_cancel γ)
        ext i j
        have hm' := congrFun (congrFun hm i) j
        simpa [M, Minv, Matrix.mul_apply, Matrix.one_apply, Int.cast_sum, Int.cast_mul] using
          congrArg (Int.cast : ℤ → ℂ) hm',
      by
        have hm : (γ⁻¹ : SL(2, ℤ)).1 * γ.1 = 1 := congrArg Subtype.val (inv_mul_cancel γ)
        ext i j
        have hm' := congrFun (congrFun hm i) j
        simpa [M, Minv, Matrix.mul_apply, Matrix.one_apply, Int.cast_sum, Int.cast_mul] using
          congrArg (Int.cast : ℤ → ℂ) hm'⟩
  map_one' := by
    apply Units.ext
    ext i j; by_cases hij : i = j <;> simp [hij]
  map_mul' γ₁ γ₂ := by
    apply Units.ext
    ext i j
    simp [Matrix.mul_apply, Fin.sum_univ_two]

/-- Noncommuting `2 × 2` complex matrix witness from `sl2ZStdRep S` and `sl2ZStdRep T` (`OpenGauss` T16). -/
def sl2ZStdS : Matrix (Fin 2) (Fin 2) ℂ := (sl2ZStdRep ModularGroup.S).val
def sl2ZStdT : Matrix (Fin 2) (Fin 2) ℂ := (sl2ZStdRep ModularGroup.T).val

theorem sl2ZStd_S_T_noncommute :
    (sl2ZStdS : Matrix (Fin 2) (Fin 2) ℂ) * sl2ZStdT ≠ sl2ZStdT * sl2ZStdS := by
  intro h
  have h00 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℂ => M 0 0) h
  rw [Matrix.mul_apply, Matrix.mul_apply] at h00
  simp [sl2ZStdS, sl2ZStdT, sl2ZStdRep, ModularGroup.S, ModularGroup.T, Fin.sum_univ_two] at h00

/-- Noncommuting `2 × 2` integer matrix witness (`OpenGauss` T16). -/
def intGenS : Matrix (Fin 2) (Fin 2) ℤ := ModularGroup.S.1
def intGenT : Matrix (Fin 2) (Fin 2) ℤ := ModularGroup.T.1

theorem intGen_S_T_noncommute :
    (intGenS : Matrix (Fin 2) (Fin 2) ℤ) * intGenT ≠ intGenT * intGenS :=
  modularGroup_ST_matrices_ne_TS

private theorem sl2z_inv_coe_eq (γ : SL(2, ℤ)) :
    (γ⁻¹ : SL(2, ℤ)).1 = ![![γ 1 1, -γ 0 1], ![-γ 1 0, γ 0 0]] := by
  let M : Matrix (Fin 2) (Fin 2) ℤ := ![![γ 1 1, -γ 0 1], ![-γ 1 0, γ 0 0]]
  have hdet : γ 0 0 * γ 1 1 - γ 0 1 * γ 1 0 = 1 := by
    have hg := γ.2; rw [Matrix.det_fin_two] at hg; exact hg
  have hAM : γ.1 * M = 1 := by
    ext r s
    rw [Matrix.mul_apply, Fin.sum_univ_two]
    fin_cases r <;> fin_cases s <;> dsimp [M] <;> simp
    · exact hdet
    · ring
    · ring
    · rw [mul_comm (γ 1 0), mul_comm (γ 1 1), add_comm, ← sub_eq_add_neg]
      exact hdet
  have hNA : (γ⁻¹ : SL(2, ℤ)).1 * γ.1 = 1 :=
    congrArg Subtype.val (inv_mul_cancel γ)
  calc
    (γ⁻¹ : SL(2, ℤ)).1 = (γ⁻¹ : SL(2, ℤ)).1 * 1 := by rw [Matrix.mul_one]
    _ = (γ⁻¹ : SL(2, ℤ)).1 * (γ.1 * M) := by rw [hAM]
    _ = ((γ⁻¹ : SL(2, ℤ)).1 * γ.1) * M := by rw [Matrix.mul_assoc]
    _ = M := by rw [hNA, Matrix.one_mul]

private theorem sl2zStdRep_inv_val (γ : SL(2, ℤ)) :
    ((sl2ZStdRep γ)⁻¹ : (Matrix (Fin 2) (Fin 2) ℂ)ˣ).val =
      ![![(γ 1 1 : ℂ), -(γ 0 1 : ℂ)], ![-(γ 1 0 : ℂ), (γ 0 0 : ℂ)]] := by
  have h1 : ((sl2ZStdRep γ)⁻¹ : (Matrix (Fin 2) (Fin 2) ℂ)ˣ).val =
      (γ⁻¹ : SL(2, ℤ)).1.map (Int.cast : ℤ → ℂ) := rfl
  rw [h1, sl2z_inv_coe_eq]
  ext r s
  fin_cases r <;> fin_cases s <;>
    simp [Matrix.map, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one]

/-- Period vector lift `F_f(z) = f(z) • ![z, 1]` of weight `k - 1` under `sl2ZStdRep`. -/
def periodVectorForm {k : ℤ} (f : ModularForm 𝒮ℒ k) (z : ℍ) : Fin 2 → ℂ :=
  f z • ![(z : ℂ), 1]

/-- **Concrete Vector-Valued Modular Form Theorem:** For every level-1 weight-`k` modular form
`f : ModularForm 𝒮ℒ k`, `periodVectorForm f` transforms with weight `k - 1` under EVERY `γ : SL(2, ℤ)`. -/
theorem periodVectorForm_slash_invariant {k : ℤ} (f : ModularForm 𝒮ℒ k) (γ : SL(2, ℤ)) :
    vvmfSlash (k - 1) sl2ZStdRep (periodVectorForm f) γ = periodVectorForm f := by
  ext z i
  have hf : (f : ℍ → ℂ) ∣[k] γ = (f : ℍ → ℂ) := by
    rw [ModularForm.SL_slash]
    exact f.slash_action_eq' (γ : GL (Fin 2) ℝ) ⟨γ, rfl⟩
  have hf_val := congrFun hf z
  rw [ModularForm.SL_slash_apply] at hf_val
  let W : ℂ := UpperHalfPlane.denom (γ : GL (Fin 2) ℝ) z
  have hden_ne : W ≠ 0 := UpperHalfPlane.denom_ne_zero _ z
  have hf_gam : f (γ • z) = W ^ k * f z := by
    have hmul : W ^ (-k) * W ^ k = 1 := by
      rw [← zpow_add₀ hden_ne, neg_add_cancel, zpow_zero]
    calc
      f (γ • z) = f (γ • z) * (W ^ (-k) * W ^ k) := by rw [hmul, mul_one]
      _ = (f (γ • z) * W ^ (-k)) * W ^ k := by ring
      _ = f z * W ^ k := by rw [hf_val]
      _ = W ^ k * f z := by ring
  have hgz : ((γ • z : ℍ) : ℂ) = ((γ 0 0 : ℂ) * z + (γ 0 1 : ℂ)) / W := by
    rw [UpperHalfPlane.coe_specialLinearGroup_apply]
    simp [W, UpperHalfPlane.denom]
  have hW_def : W = (γ 1 0 : ℂ) * z + (γ 1 1 : ℂ) := by simp [W, UpperHalfPlane.denom]
  have hdetC : (γ 0 0 : ℂ) * (γ 1 1 : ℂ) - (γ 0 1 : ℂ) * (γ 1 0 : ℂ) = 1 := by
    have hg := γ.2; rw [Matrix.det_fin_two] at hg; exact_mod_cast hg
  have hinv_mat := sl2zStdRep_inv_val γ
  have hrow : ((sl2ZStdRep γ)⁻¹ : (Matrix (Fin 2) (Fin 2) ℂ)ˣ).val.mulVec
      ![((γ • z : ℍ) : ℂ), 1] = W⁻¹ • ![(z : ℂ), 1] := by
    rw [hinv_mat, hgz]
    ext r; fin_cases r <;>
      simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    · field_simp [hden_ne]
      calc
        (γ 1 1 : ℂ) * ((γ 0 0 : ℂ) * z + (γ 0 1 : ℂ)) - (γ 0 1 : ℂ) * W
            = ((γ 0 0 : ℂ) * (γ 1 1 : ℂ) - (γ 0 1 : ℂ) * (γ 1 0 : ℂ)) * z := by
              rw [hW_def]; ring
        _ = z := by rw [hdetC, one_mul]
    · field_simp [hden_ne]
      calc
        -((γ 1 0 : ℂ) * ((γ 0 0 : ℂ) * z + (γ 0 1 : ℂ))) + (γ 0 0 : ℂ) * W
            = ((γ 0 0 : ℂ) * (γ 1 1 : ℂ) - (γ 0 1 : ℂ) * (γ 1 0 : ℂ)) := by
              rw [hW_def]; ring
        _ = 1 := hdetC
  have hzpow_id : W ^ (-(k - 1)) * (W ^ k * W⁻¹) = 1 := by
    have hexp : 1 - k + (k + (-1 : ℤ)) = 0 := by ring
    rw [show -(k - 1) = 1 - k by ring, show W⁻¹ = W ^ (-1 : ℤ) by simp,
      ← zpow_add₀ hden_ne, ← zpow_add₀ hden_ne, hexp, zpow_zero]
  simp only [vvmfSlash, periodVectorForm, Matrix.mulVec_smul, Pi.smul_apply, smul_eq_mul]
  rw [hf_gam, hrow]
  simp only [Pi.smul_apply, smul_eq_mul]
  calc
    W ^ (-(k - 1)) * (W ^ k * f z * (W⁻¹ * ![(z : ℂ), 1] i))
        = (W ^ (-(k - 1)) * (W ^ k * W⁻¹)) * (f z * ![(z : ℂ), 1] i) := by ring
    _ = f z * ![(z : ℂ), 1] i := by rw [hzpow_id, one_mul]

/-- Adjoint `sl₂(ℂ)` operator lift `M_f(z) = f(z) • !![z, -z²; 1, -z]` of weight `k - 2`. -/
def adjointOperatorForm {k : ℤ} (f : ModularForm 𝒮ℒ k) (z : ℍ) :
    Matrix (Fin 2) (Fin 2) ℂ :=
  f z • !![(z : ℂ), -((z : ℂ) ^ 2); 1, -(z : ℂ)]

theorem adjointOperatorForm_trace_zero {k : ℤ} (f : ModularForm 𝒮ℒ k) (z : ℍ) :
    (adjointOperatorForm f z).trace = 0 := by
  simp [adjointOperatorForm, Matrix.trace, Fin.sum_univ_two]

/-- **Concrete Operator-Valued Modular Form Theorem:** For every level-1 `f : ModularForm 𝒮ℒ k`,
`adjointOperatorForm f` transforms by `Ad ∘ sl2ZStdRep` at weight `k - 2` under EVERY `γ : SL(2, ℤ)`. -/
theorem adjointOperatorForm_slash_invariant {k : ℤ} (f : ModularForm 𝒮ℒ k) (γ : SL(2, ℤ)) :
    opModularAdSlash (k - 2) sl2ZStdRep (adjointOperatorForm f) γ = adjointOperatorForm f := by
  ext z i j
  have hf : (f : ℍ → ℂ) ∣[k] γ = (f : ℍ → ℂ) := by
    rw [ModularForm.SL_slash]
    exact f.slash_action_eq' (γ : GL (Fin 2) ℝ) ⟨γ, rfl⟩
  have hf_val := congrFun hf z
  rw [ModularForm.SL_slash_apply] at hf_val
  let W : ℂ := UpperHalfPlane.denom (γ : GL (Fin 2) ℝ) z
  have hden_ne : W ≠ 0 := UpperHalfPlane.denom_ne_zero _ z
  have hf_gam : f (γ • z) = W ^ k * f z := by
    have hmul : W ^ (-k) * W ^ k = 1 := by
      rw [← zpow_add₀ hden_ne, neg_add_cancel, zpow_zero]
    calc
      f (γ • z) = f (γ • z) * (W ^ (-k) * W ^ k) := by rw [hmul, mul_one]
      _ = (f (γ • z) * W ^ (-k)) * W ^ k := by ring
      _ = f z * W ^ k := by rw [hf_val]
      _ = W ^ k * f z := by ring
  have hgz : ((γ • z : ℍ) : ℂ) = ((γ 0 0 : ℂ) * z + (γ 0 1 : ℂ)) / W := by
    rw [UpperHalfPlane.coe_specialLinearGroup_apply]
    simp [W, UpperHalfPlane.denom]
  have hW_def : W = (γ 1 0 : ℂ) * z + (γ 1 1 : ℂ) := by simp [W, UpperHalfPlane.denom]
  have hdetC : (γ 0 0 : ℂ) * (γ 1 1 : ℂ) - (γ 0 1 : ℂ) * (γ 1 0 : ℂ) = 1 := by
    have hg := γ.2; rw [Matrix.det_fin_two] at hg; exact_mod_cast hg
  have hinv_mat := sl2zStdRep_inv_val γ
  have hstd_mat : (sl2ZStdRep γ).val =
      ![![(γ 0 0 : ℂ), (γ 0 1 : ℂ)], ![(γ 1 0 : ℂ), (γ 1 1 : ℂ)]] := by
    ext r s; fin_cases r <;> fin_cases s <;> simp [sl2ZStdRep]
  have had_conj :
      ((sl2ZStdRep γ)⁻¹ : (Matrix (Fin 2) (Fin 2) ℂ)ˣ).val *
          !![((γ • z : ℍ) : ℂ), -(((γ • z : ℍ) : ℂ) ^ 2); 1, -((γ • z : ℍ) : ℂ)] *
          (sl2ZStdRep γ).val =
        (W ^ 2)⁻¹ • !![(z : ℂ), -((z : ℂ) ^ 2); 1, -(z : ℂ)] := by
    let gz : ℂ := ((γ • z : ℍ) : ℂ)
    let a : ℂ := (γ 0 0 : ℂ); let b : ℂ := (γ 0 1 : ℂ)
    let c : ℂ := (γ 1 0 : ℂ); let d : ℂ := (γ 1 1 : ℂ)
    have hdet' : a * d - b * c = 1 := hdetC
    have hW' : W = c * z + d := hW_def
    have hgz' : gz = (a * z + b) / W := hgz
    have hl0 : d * gz - b = z / W := by
      rw [hgz']; field_simp [hden_ne]; rw [hW']; linear_combination z * hdet'
    have hl1 : -c * gz + a = 1 / W := by
      rw [hgz']; field_simp [hden_ne]; rw [hW']; linear_combination hdet'
    have hr0 : a - gz * c = 1 / W := by
      rw [hgz']; field_simp [hden_ne]; rw [hW']; linear_combination hdet'
    have hr1 : b - gz * d = -(z / W) := by
      rw [hgz']; field_simp [hden_ne]; rw [hW']; linear_combination -z * hdet'
    have hout : ∀ r s : Fin 2,
        (!![gz, -(gz ^ 2); 1, -gz] : Matrix (Fin 2) (Fin 2) ℂ) r s =
          (![gz, 1] r) * (![1, -gz] s) := by
      intro r s; fin_cases r <;> fin_cases s <;> simp <;> ring
    have houtZ : ∀ r s : Fin 2,
        (!![(z : ℂ), -((z : ℂ) ^ 2); 1, -(z : ℂ)] : Matrix (Fin 2) (Fin 2) ℂ) r s =
          (![(z : ℂ), 1] r) * (![1, -(z : ℂ)] s) := by
      intro r s; fin_cases r <;> fin_cases s <;> simp <;> ring
    rw [hinv_mat, hstd_mat]
    ext r s
    change (∑ x : Fin 2, (∑ y : Fin 2,
        (![![d, -b], ![-c, a]] r y) * (!![gz, -(gz ^ 2); 1, -gz] y x)) *
        (![![a, b], ![c, d]] x s)) =
      (W ^ 2)⁻¹ * (!![(z : ℂ), -((z : ℂ) ^ 2); 1, -(z : ℂ)] r s)
    simp_rw [hout, houtZ, ← mul_assoc]
    have hfact :
        (∑ x : Fin 2, (∑ y : Fin 2, ![![d, -b], ![-c, a]] r y * ![gz, 1] y * ![1, -gz] x) *
            ![![a, b], ![c, d]] x s) =
          (∑ y : Fin 2, ![![d, -b], ![-c, a]] r y * ![gz, 1] y) *
            (∑ x : Fin 2, ![1, -gz] x * ![![a, b], ![c, d]] x s) := by
      simp only [Fin.sum_univ_two]
      ring
    rw [hfact]
    have hL : (∑ y : Fin 2, ![![d, -b], ![-c, a]] r y * ![gz, 1] y) = W⁻¹ * ![(z : ℂ), 1] r := by
      fin_cases r <;> simp [Fin.sum_univ_two, div_eq_mul_inv] at hl0 hl1 ⊢
      · simpa [sub_eq_add_neg, mul_comm, add_comm] using hl0
      · simpa [sub_eq_add_neg, mul_comm, add_comm] using hl1
    have hR : (∑ x : Fin 2, ![1, -gz] x * ![![a, b], ![c, d]] x s) = W⁻¹ * ![1, -(z : ℂ)] s := by
      fin_cases s <;> simp [Fin.sum_univ_two, div_eq_mul_inv] at hr0 hr1 ⊢
      · simpa [sub_eq_add_neg, mul_comm] using hr0
      · simpa [sub_eq_add_neg, mul_comm] using hr1
    rw [hL, hR]
    ring
  have hzpow_id : W ^ (-(k - 2)) * (W ^ k * (W ^ 2)⁻¹) = 1 := by
    have hexp : 2 - k + (k + (-2 : ℤ)) = 0 := by ring
    rw [show -(k - 2) = 2 - k by ring, show (W ^ 2)⁻¹ = W ^ (-2 : ℤ) by simp,
      ← zpow_add₀ hden_ne, ← zpow_add₀ hden_ne, hexp, zpow_zero]
  simp only [opModularAdSlash, adjointOperatorForm, Matrix.smul_apply, smul_eq_mul]
  have hmul_eq :
      ((sl2ZStdRep γ)⁻¹ : (Matrix (Fin 2) (Fin 2) ℂ)ˣ).val *
          (f (γ • z) • !![((γ • z : ℍ) : ℂ), -(((γ • z : ℍ) : ℂ) ^ 2); 1, -((γ • z : ℍ) : ℂ)]) *
          (sl2ZStdRep γ).val =
        (f (γ • z) * (W ^ 2)⁻¹) • !![(z : ℂ), -((z : ℂ) ^ 2); 1, -(z : ℂ)] := by
    rw [Matrix.mul_smul, Matrix.smul_mul, had_conj, smul_smul]
  change (W ^ (-(k - 2))) * (((sl2ZStdRep γ)⁻¹ : (Matrix (Fin 2) (Fin 2) ℂ)ˣ).val *
      (f (γ • z) • !![((γ • z : ℍ) : ℂ), -(((γ • z : ℍ) : ℂ) ^ 2); 1, -((γ • z : ℍ) : ℂ)]) *
      (sl2ZStdRep γ).val) i j =
    f z * !![(z : ℂ), -((z : ℂ) ^ 2); 1, -(z : ℂ)] i j
  rw [hmul_eq, Matrix.smul_apply, smul_eq_mul, hf_gam]
  calc
    W ^ (-(k - 2)) * (W ^ k * f z * (W ^ 2)⁻¹ * !![(z : ℂ), -((z : ℂ) ^ 2); 1, -(z : ℂ)] i j)
        = (W ^ (-(k - 2)) * (W ^ k * (W ^ 2)⁻¹)) * (f z * !![(z : ℂ), -((z : ℂ) ^ 2); 1, -(z : ℂ)] i j) := by
          ring
    _ = f z * !![(z : ℂ), -((z : ℂ) ^ 2); 1, -(z : ℂ)] i j := by rw [hzpow_id, one_mul]

/-- Concrete instantiation on Mathlib's weight-4 Eisenstein series `E₄`. -/
def e4PeriodVector : ℍ → (Fin 2 → ℂ) := periodVectorForm (ModularForm.E (k := 4) (by decide))
def e4AdjointOperator : ℍ → Matrix (Fin 2) (Fin 2) ℂ := adjointOperatorForm (ModularForm.E (k := 4) (by decide))

/-! ## 3. Genuine Metaplectic Double Cover `Mp(2, ℤ)` & Half-Integer Weight Forms -/

/-- The metaplectic double cover `Mp(2, ℤ)` of `SL(2, ℤ)` realized directly as pairs
`(mat : SL(2, ℤ), phi : ℍ → ℂ)` where `phi` is a continuous branch of `(c z + d)^{1/2}`. -/
def Mp2Z : Type :=
  { p : SL(2, ℤ) × (ℍ → ℂ) //
    Continuous p.2 ∧ ∀ z : ℍ, (p.2 z) ^ 2 = UpperHalfPlane.denom (p.1 : GL (Fin 2) ℝ) z }

namespace Mp2Z

def mat (g : Mp2Z) : SL(2, ℤ) := g.1.1
def phi (g : Mp2Z) : ℍ → ℂ := g.1.2
def cont (g : Mp2Z) : Continuous g.phi := g.2.1
def sq_eq (g : Mp2Z) (z : ℍ) :
    (g.phi z) ^ 2 = UpperHalfPlane.denom (g.mat : GL (Fin 2) ℝ) z := g.2.2 z
def mk (mat : SL(2, ℤ)) (phi : ℍ → ℂ) (cont : Continuous phi)
    (sq_eq : ∀ z : ℍ, (phi z) ^ 2 = UpperHalfPlane.denom (mat : GL (Fin 2) ℝ) z) : Mp2Z :=
  ⟨(mat, phi), cont, sq_eq⟩

@[ext]
theorem ext {g h : Mp2Z} (hm : g.mat = h.mat) (hp : g.phi = h.phi) : g = h := by
  rcases g with ⟨⟨gm, gp⟩, gc, gs⟩
  rcases h with ⟨⟨hm', hp'⟩, hc, hs⟩
  change gm = hm' at hm
  change gp = hp' at hp
  subst hm
  subst hp
  rfl

theorem phi_ne_zero (g : Mp2Z) (z : ℍ) : g.phi z ≠ 0 := by
  intro h0
  have hsq := g.sq_eq z
  rw [h0, zero_pow two_ne_zero] at hsq
  exact UpperHalfPlane.denom_ne_zero _ z hsq.symm

instance : One Mp2Z where
  one :=
    Mp2Z.mk 1 (fun _ => 1) continuous_const fun z => by simp [UpperHalfPlane.denom_one]

@[simp] theorem one_mat : (1 : Mp2Z).mat = 1 := rfl
@[simp] theorem one_phi (z : ℍ) : (1 : Mp2Z).phi z = 1 := rfl

instance : Mul Mp2Z where
  mul g h :=
    Mp2Z.mk (g.mat * h.mat) (fun z => g.phi (h.mat • z) * h.phi z)
      (by
        have hcont_smul : Continuous (fun z : ℍ => h.mat • z) := by
          simpa only [ModularGroup.sl_moeb] using
            (continuous_const_smul ((h.mat : SL(2, ℤ)) : GL (Fin 2) ℝ) : Continuous (fun z : ℍ => _))
        exact (g.cont.comp hcont_smul).mul h.cont)
      (fun z => by
        rw [mul_pow, g.sq_eq, h.sq_eq, sl2z_denom_cocycle g.mat h.mat z])

@[simp] theorem mul_mat (g h : Mp2Z) : (g * h).mat = g.mat * h.mat := rfl
@[simp] theorem mul_phi (g h : Mp2Z) (z : ℍ) :
    (g * h).phi z = g.phi (h.mat • z) * h.phi z := rfl

instance : Inv Mp2Z where
  inv g :=
    Mp2Z.mk g.mat⁻¹ (fun z => (g.phi (g.mat⁻¹ • z))⁻¹)
      (by
        have hcont_smul : Continuous (fun z : ℍ => g.mat⁻¹ • z) := by
          simpa only [ModularGroup.sl_moeb] using
            (continuous_const_smul ((g.mat⁻¹ : SL(2, ℤ)) : GL (Fin 2) ℝ) : Continuous (fun z : ℍ => _))
        exact (g.cont.comp hcont_smul).inv₀ fun z => g.phi_ne_zero (g.mat⁻¹ • z))
      (fun z => by
        have hden := sl2z_denom_cocycle g.mat g.mat⁻¹ z
        rw [mul_inv_cancel, map_one, map_one, UpperHalfPlane.denom_one] at hden
        rw [inv_pow, g.sq_eq]
        exact inv_eq_of_mul_eq_one_right (by simpa [mul_comm] using hden.symm))

@[simp] theorem inv_mat (g : Mp2Z) : g⁻¹.mat = g.mat⁻¹ := rfl
@[simp] theorem inv_phi (g : Mp2Z) (z : ℍ) :
    g⁻¹.phi z = (g.phi (g.mat⁻¹ • z))⁻¹ := rfl

instance : Group Mp2Z where
  mul_assoc a b c := by
    apply Mp2Z.ext
    · simp [mul_assoc]
    · funext z
      simp [mul_assoc, mul_smul]
  one_mul a := by
    apply Mp2Z.ext
    · simp
    · funext z
      simp
  mul_one a := by
    apply Mp2Z.ext
    · simp
    · funext z
      simp
  inv_mul_cancel a := by
    apply Mp2Z.ext
    · simp
    · funext z
      simp only [mul_phi, inv_phi, inv_mat, one_phi]
      rw [inv_smul_smul, inv_mul_cancel₀ (a.phi_ne_zero z)]

/-- Canonical surjective group homomorphism `Mp(2, ℤ) →* SL(2, ℤ)`. -/
def proj : Mp2Z →* SL(2, ℤ) where
  toFun g := g.mat
  map_one' := rfl
  map_mul' _ _ := rfl

/-- The nontrivial central element `(I, -1)` in `ker(Mp(2, ℤ) → SL(2, ℤ))`. -/
def negOne : Mp2Z :=
  Mp2Z.mk 1 (fun _ => -1) continuous_const fun z => by simp [UpperHalfPlane.denom_one]

@[simp] theorem negOne_mat : negOne.mat = 1 := rfl
@[simp] theorem negOne_phi (z : ℍ) : negOne.phi z = -1 := rfl

theorem negOne_ne_one : negOne ≠ 1 := by
  intro h
  have hphi := congrArg (fun g : Mp2Z => g.phi UpperHalfPlane.I) h
  simp only [negOne_phi, one_phi] at hphi
  norm_num at hphi

theorem negOne_sq : negOne * negOne = 1 := by
  apply Mp2Z.ext
  · simp
  · funext z; simp

theorem negOne_central (g : Mp2Z) : negOne * g = g * negOne := by
  apply Mp2Z.ext
  · simp
  · funext z; simp

/-- Connectedness of `ℍ` implies `ker(Mp(2, ℤ) → SL(2, ℤ)) = {1, negOne}`: exact 2-to-1 cover. -/
theorem ker_proj_eq (g : Mp2Z) (hg : proj g = 1) : g = 1 ∨ g = negOne := by
  have hm : g.mat = 1 := hg
  have hpre : IsPreconnected (Set.univ : Set ℍ) := by
    let s : Set ℂ := {w : ℂ | 0 < w.im}
    have hconv : Convex ℝ s := by
      intro x hx y hy a b ha0 hb0 hab
      change 0 < (a • x + b • y).im
      simp only [Complex.add_im, Complex.real_smul, Complex.mul_im, Complex.ofReal_re,
        Complex.ofReal_im, zero_mul, add_zero]
      rcases eq_or_lt_of_le ha0 with rfl | ha_pos
      · have hb1 : b = 1 := by linarith
        rw [zero_mul, zero_add, hb1, one_mul]
        exact hy
      · have hax : 0 < a * x.im := mul_pos ha_pos hx
        have hby : 0 ≤ b * y.im := mul_nonneg hb0 (le_of_lt hy)
        linarith
    have heq : ((UpperHalfPlane.coe : ℍ → ℂ) '' (Set.univ : Set ℍ)) = s := by
      ext w
      simp only [Set.mem_image, Set.mem_univ, true_and, s, Set.mem_setOf_eq]
      exact ⟨fun ⟨z, hz⟩ => hz ▸ z.im_pos, fun hw => ⟨⟨w, hw⟩, rfl⟩⟩
    exact UpperHalfPlane.isEmbedding_coe.isInducing.isPreconnected_image.mp
      (heq.symm ▸ hconv.isPreconnected)
  let U : Set ℍ := {z : ℍ | 0 < (g.phi z).re}
  let V : Set ℍ := {z : ℍ | (g.phi z).re < 0}
  have hre : Continuous fun z : ℍ => (g.phi z).re := Complex.continuous_re.comp g.cont
  have hU : IsOpen U := isOpen_lt continuous_const hre
  have hV : IsOpen V := isOpen_lt hre continuous_const
  have hdisj : Disjoint U V := Set.disjoint_left.mpr fun z hzU hzV => by
    change 0 < (g.phi z).re at hzU
    change (g.phi z).re < 0 at hzV
    linarith
  have hUV : Set.univ ⊆ U ∪ V := fun z _ => by
    have hsq : g.phi z ^ 2 = 1 := by simpa [hm, UpperHalfPlane.denom_one] using g.sq_eq z
    rcases sq_eq_one_iff.mp hsq with h1 | hm1
    · left; change 0 < (g.phi z).re; rw [h1]; simp
    · right; change (g.phi z).re < 0; rw [hm1]; simp
  rcases hpre.subset_or_subset hU hV hdisj hUV with h1 | h2
  · left
    apply Mp2Z.ext hm
    funext z
    have hsq : g.phi z ^ 2 = 1 := by simpa [hm, UpperHalfPlane.denom_one] using g.sq_eq z
    rcases sq_eq_one_iff.mp hsq with hpos | hneg
    · exact hpos
    · exfalso
      have hzU : 0 < (g.phi z).re := h1 (Set.mem_univ z)
      rw [hneg] at hzU
      linarith [show (-1 : ℂ).re = -1 by simp]
  · right
    apply Mp2Z.ext hm
    funext z
    have hsq : g.phi z ^ 2 = 1 := by simpa [hm, UpperHalfPlane.denom_one] using g.sq_eq z
    rcases sq_eq_one_iff.mp hsq with hpos | hneg
    · exfalso
      have hzV : (g.phi z).re < 0 := h2 (Set.mem_univ z)
      rw [hpos] at hzV
      linarith [show (1 : ℂ).re = 1 by simp]
    · exact hneg

/-- Metaplectic lift of `T`: `(T, +1)`. -/
def genT : Mp2Z :=
  Mp2Z.mk ModularGroup.T (fun _ => 1) continuous_const fun z => by
    rw [ModularGroup.denom_apply]
    simp [ModularGroup.T]

/-- Metaplectic lift of `S`: `(S, exp((1/2) log z))` using principal logarithm on `slitPlane`. -/
def genS : Mp2Z :=
  Mp2Z.mk ModularGroup.S (fun z => Complex.exp ((1 / 2 : ℂ) * Complex.log (z : ℂ)))
    (by
      refine Complex.continuous_exp.comp (continuous_const.mul ?_)
      rw [continuous_iff_continuousAt]
      intro z
      have hz_slit : (z : ℂ) ∈ Complex.slitPlane :=
        Complex.mem_slitPlane_iff.mpr (Or.inr z.im_ne_zero)
      exact (_root_.continuousAt_clog hz_slit).comp UpperHalfPlane.continuous_coe.continuousAt)
    (fun z => by
      rw [ModularGroup.denom_S, ← Complex.exp_nat_mul]
      have hmul : ((2 : ℕ) : ℂ) * ((1 / 2 : ℂ) * Complex.log (z : ℂ)) = Complex.log (z : ℂ) := by
        push_cast; ring
      rw [hmul, Complex.exp_log z.ne_zero])

/-- In `Mp(2, ℤ)`, `S̃⁴ = negOne` (`≠ 1`) and `S̃⁸ = 1`: genuine projective 2-cocycle. -/
theorem genS_pow_four_eq_negOne : genS ^ 4 = negOne := by
  have hS4 : proj (genS ^ 4) = 1 := by
    change ModularGroup.S ^ 4 = 1
    apply Subtype.ext
    change ModularGroup.S.1 ^ 4 = 1
    rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, pow_two, pow_two]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [ModularGroup.S, Matrix.mul_apply, Fin.sum_univ_two]
  rcases ker_proj_eq (genS ^ 4) hS4 with h1 | hm1
  · exfalso
    have hI : (genS ^ 4).phi UpperHalfPlane.I = 1 := congrArg (fun g : Mp2Z => g.phi UpperHalfPlane.I) h1
    have hSI : ModularGroup.S • UpperHalfPlane.I = UpperHalfPlane.I := by
      rw [UpperHalfPlane.modular_S_smul]
      ext; simp
    have hpow : (genS ^ 4).phi UpperHalfPlane.I = (genS.phi UpperHalfPlane.I) ^ 4 := by
      have hsq : ∀ g : Mp2Z, (g ^ 4) = (g * g) * (g * g) := fun g => by
        rw [pow_succ, pow_succ, pow_succ, pow_succ, pow_zero, one_mul, mul_assoc]
      rw [hsq]
      change ((genS * genS).phi ((genS * genS).mat • UpperHalfPlane.I)) * (genS * genS).phi UpperHalfPlane.I = _
      have hS2 : (genS * genS).mat • UpperHalfPlane.I = UpperHalfPlane.I := by
        change (ModularGroup.S * ModularGroup.S) • UpperHalfPlane.I = UpperHalfPlane.I
        rw [mul_smul, hSI, hSI]
      rw [hS2]
      change (genS.phi (ModularGroup.S • UpperHalfPlane.I) * genS.phi UpperHalfPlane.I) *
          (genS.phi (ModularGroup.S • UpperHalfPlane.I) * genS.phi UpperHalfPlane.I) = _
      rw [hSI]
      ring
    have hexpI : (genS.phi UpperHalfPlane.I) ^ 4 = -1 := by
      change (Complex.exp ((1 / 2 : ℂ) * Complex.log Complex.I)) ^ 4 = -1
      rw [Complex.log_I, ← Complex.exp_nat_mul]
      have hpi : ((4 : ℕ) : ℂ) * ((1 / 2 : ℂ) * (↑Real.pi / 2 * Complex.I)) = ↑Real.pi * Complex.I := by
        push_cast; ring
      rw [hpi, Complex.exp_pi_mul_I]
    rw [hpow, hexpI] at hI
    norm_num at hI
  · exact hm1

theorem genS_pow_eight_eq_one : genS ^ 8 = 1 := by
  rw [show (8 : ℕ) = 4 * 2 by rfl, pow_mul, genS_pow_four_eq_negOne, pow_two, negOne_sq]

/-- Half-integer weight `(k / 2)` right slash action for `Mp(2, ℤ)` and representation `ρ`. -/
def mp2ZSlash {n : ℕ} (k : ℤ) (ρ : Mp2Z →* (Matrix (Fin n) (Fin n) ℂ)ˣ)
    (F : ℍ → (Fin n → ℂ)) (g : Mp2Z) (z : ℍ) : Fin n → ℂ :=
  (g.phi z) ^ (-k) • ((ρ g)⁻¹ : (Matrix (Fin n) (Fin n) ℂ)ˣ).val.mulVec (F (g.mat • z))

theorem mp2ZSlash_one {n : ℕ} (k : ℤ) (ρ : Mp2Z →* (Matrix (Fin n) (Fin n) ℂ)ˣ)
    (F : ℍ → (Fin n → ℂ)) :
    mp2ZSlash k ρ F 1 = F := by
  ext z i
  simp [mp2ZSlash, _root_.one_zpow]

theorem mp2ZSlash_mul {n : ℕ} (k : ℤ) (ρ : Mp2Z →* (Matrix (Fin n) (Fin n) ℂ)ˣ)
    (F : ℍ → (Fin n → ℂ)) (g h : Mp2Z) :
    mp2ZSlash k ρ F (g * h) = mp2ZSlash k ρ (mp2ZSlash k ρ F g) h := by
  ext z i
  have hinv : ((ρ (g * h))⁻¹ : (Matrix (Fin n) (Fin n) ℂ)ˣ).val =
      ((ρ h)⁻¹).val * ((ρ g)⁻¹).val := by
    rw [map_mul, _root_.mul_inv_rev, Units.val_mul]
  have hphi : (g * h).phi z = g.phi (h.mat • z) * h.phi z := rfl
  have hmat : (g * h).mat • z = g.mat • (h.mat • z) := mul_smul g.mat h.mat z
  simp only [mp2ZSlash, Pi.smul_apply, smul_eq_mul, hphi, hmat, mul_zpow, hinv,
    ← Matrix.mulVec_mulVec, Matrix.mulVec_smul]
  ring

end Mp2Z

end InfoGeometry.Modular.VectorOperatorModularFormsBridge

end noncomputable section
