/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import Mathlib.LinearAlgebra.SymplecticGroup
import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.NumberTheory.ModularForms.JacobiTheta.OneVariable
import Mathlib.NumberTheory.ModularForms.EisensteinSeries.Basic
import InfoGeometry.Modular.SiegelOperatorAutomorphyBridge

set_option autoImplicit false

/-!
# Full `Sp_{2g}(ℤ)` Siegel Slash Action, Siegel Theta Series, & Siegel Eisenstein Series

This module formalizes the integral symplectic group `Sp_{2g}(ℤ)` acting on `SiegelUpperHalfSpace g`,
its full right weight-`k` slash operator, the analytic genus-`g` Siegel theta series `Θ_g(τ)`,
and coset-averaged even-weight Siegel Eisenstein series:

1. **Integral Symplectic Group `Sp2nZ g` & Standard Generators:**
   * `Sp2nZ g := Matrix.symplecticGroup (Fin g) ℤ` embeds injectively into `Sp2nR g` (`sp2nZToSp2nR`).
   * Explicit generators `siegelZ_S g` (`[[0, -1], [1, 0]]`), `siegelZ_T S hS` (`[[1, S], [0, 1]]`),
     and `siegelZ_Levi U` (`[[U, 0], [0, U⁻¹ᵀ]]`) with exact formulas on `τ : SiegelUpperHalfSpace g`.
2. **Full Right Weight-`k` Siegel Slash Operator:**
   * `siegelSlash g k f γ τ := det(C τ + D) ^ (-k) * f (γ • τ)` obeys `siegelSlash_one`,
     `siegelSlash_mul`, `SiegelSlashInvariant g k` (`Submodule`), graded weight-addition, and
     exact `g = 1` reduction to Mathlib's `UpperHalfPlane` weight-`k` slash formula.
3. **Analytic Genus-`g` Siegel Theta Series `Θ_g(τ)`:**
   * Using the spectral theorem (`Matrix.IsHermitian.spectral_theorem`), proves
     `posDef_quad_lower_bound` (`Y.PosDef → ∃ c > 0, c ∑ vᵢ² ≤ vᵀ Y v`) and unconditional
     absolute convergence `summable_siegelTheta g τ` for every genus `g` and every `τ`.
   * Proves exact invariance under even-diagonal integer translations (`siegelTheta_translation_even`),
     full `GL_g(ℤ)` Levi invariance (`siegelTheta_levi_invariant`), diagonal factorization
     `siegelTheta_diag_eq_prod`, and `g = 1` equivalence with `jacobiTheta` + `jacobiTheta_S_smul`.
4. **Siegel Parabolic Subgroup & Even-Weight Siegel Eisenstein Series:**
   * Defines `siegelParabolic g`, proves `(det D)^2 = 1` on `siegelParabolic g`, proves exact
     slash invariance of `siegelEisenstein` over cosets `siegelParabolic g \ Sp2nZ g` for even `k`,
     and connects `g = 1` to `EisensteinSeries.E`.
5. **Explicit Noncommutativity & `BUCKET 3` Boundaries:**
   * Exhibits concrete noncommuting `4 × 4` matrices in `Sp2nZ 2` (`OpenGauss` T16).
   * Isolates genus-`g ≥ 2` Braun–Maass convergence (`k > g + 1`) and general non-diagonal
     multivariate Poisson summation as typed `BUCKET 3` boundary structures.
-/

noncomputable section

namespace InfoGeometry.Modular.SiegelModularFormsBridge

open Matrix Complex UpperHalfPlane ModularGroup
open scoped BigOperators MatrixGroups ModularForm
open InfoGeometry.GrandUnification
open InfoGeometry.Modular.SiegelOperatorAutomorphyBridge

/-! ## 1. Integral Symplectic Group `Sp2nZ g`, Generators, & `OpenGauss` T16 Witness -/

/-- The real symplectic group `Sp_{2g}(ℝ)`. -/
local notation "Sp2nR" g:arg => Matrix.symplecticGroup (Fin g) ℝ

/-- The integral Siegel modular group `Sp_{2g}(ℤ)`. -/
local notation "Sp2nZ" g:arg => Matrix.symplecticGroup (Fin g) ℤ

/-- Canonical injective homomorphism `Sp_{2g}(ℤ) →* Sp_{2g}(ℝ)`. -/
def sp2nZToSp2nR (g : ℕ) : Sp2nZ g →* Sp2nR g where
  toFun γ := ⟨γ.1.map (Int.cast : ℤ → ℝ), _root_.SymplecticGroup.map_mem γ.2 (Int.castRingHom ℝ)⟩
  map_one' := by
    apply Subtype.ext
    ext i j
    by_cases hij : i = j <;> simp [hij]
  map_mul' γ₁ γ₂ := by
    apply Subtype.ext
    ext i j
    simp [Matrix.mul_apply, Int.cast_sum, Int.cast_mul]

theorem sp2nZToSp2nR_injective (g : ℕ) : Function.Injective (sp2nZToSp2nR g) := by
  intro γ₁ γ₂ h
  apply Subtype.ext
  ext i j
  have hij := congrArg (fun M : Sp2nR g => M.1 i j) h
  simpa [sp2nZToSp2nR] using Int.cast_injective hij

instance instMulActionSp2nZSiegel (g : ℕ) : MulAction (Sp2nZ g) (SiegelUpperHalfSpace g) where
  smul γ τ := sp2nZToSp2nR g γ • τ
  one_smul τ := by
    change sp2nZToSp2nR g 1 • τ = τ
    rw [map_one, one_smul]
  mul_smul γ₁ γ₂ τ := by
    change sp2nZToSp2nR g (γ₁ * γ₂) • τ = sp2nZToSp2nR g γ₁ • (sp2nZToSp2nR g γ₂ • τ)
    rw [map_mul, mul_smul]

theorem sp2nZ_smul_eq {g : ℕ} (γ : Sp2nZ g) (τ : SiegelUpperHalfSpace g) :
    γ • τ = sp2nZToSp2nR g γ • τ :=
  rfl

/-- Helper: block extraction formulas for `sp2nZToSp2nR g γ`. -/
private theorem zBlock_eq {g : ℕ} (γ : Sp2nZ g) :
    blockA (sp2nZToSp2nR g γ) = (γ.1.toBlocks₁₁.map Int.cast).map Complex.ofReal ∧
    blockB (sp2nZToSp2nR g γ) = (γ.1.toBlocks₁₂.map Int.cast).map Complex.ofReal ∧
    blockC (sp2nZToSp2nR g γ) = (γ.1.toBlocks₂₁.map Int.cast).map Complex.ofReal ∧
    blockD (sp2nZToSp2nR g γ) = (γ.1.toBlocks₂₂.map Int.cast).map Complex.ofReal := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> ext i j <;>
    simp [blockA, blockB, blockC, blockD, sp2nZToSp2nR,
      toBlocks₁₁, toBlocks₁₂, toBlocks₂₁, toBlocks₂₂]

/-- Standard symplectic inversion `S_g = [[0, -1], [1, 0]] ∈ Sp_{2g}(ℤ)`. -/
def siegelZ_S (g : ℕ) : Sp2nZ g :=
  ⟨Matrix.fromBlocks (0 : Matrix (Fin g) (Fin g) ℤ) (-1) 1 0, by
    rw [_root_.SymplecticGroup.fromBlocks_mem_iff]
    refine ⟨?_, ?_, ?_⟩ <;> simp⟩

theorem siegelZ_S_smul {g : ℕ} (τ : SiegelUpperHalfSpace g) :
    (siegelZ_S g • τ).val = -τ.val⁻¹ ∧
    siegelJ (sp2nZToSp2nR g (siegelZ_S g)) τ = τ.val := by
  obtain ⟨hA, hB, hC, hD⟩ := zBlock_eq (siegelZ_S g)
  have hA0 : blockA (sp2nZToSp2nR g (siegelZ_S g)) = 0 := by
    rw [hA]; ext i j; simp [siegelZ_S]
  have hB0 : blockB (sp2nZToSp2nR g (siegelZ_S g)) = -1 := by
    rw [hB]; ext i j
    rcases eq_or_ne i j with rfl | hij
    · simp [siegelZ_S]
    · simp [siegelZ_S, hij]
  have hC0 : blockC (sp2nZToSp2nR g (siegelZ_S g)) = 1 := by
    rw [hC]; ext i j
    rcases eq_or_ne i j with rfl | hij
    · simp [siegelZ_S]
    · simp [siegelZ_S, hij]
  have hD0 : blockD (sp2nZToSp2nR g (siegelZ_S g)) = 0 := by
    rw [hD]; ext i j; simp [siegelZ_S]
  refine ⟨?_, ?_⟩
  · change (blockA (sp2nZToSp2nR g (siegelZ_S g)) * τ.val +
      blockB (sp2nZToSp2nR g (siegelZ_S g))) *
      (blockC (sp2nZToSp2nR g (siegelZ_S g)) * τ.val +
      blockD (sp2nZToSp2nR g (siegelZ_S g)))⁻¹ = -τ.val⁻¹
    simp [hA0, hB0, hC0, hD0]
  · simp [siegelJ, hC0, hD0]

/-- Integral symmetric translation `T_S = [[1, S], [0, 1]] ∈ Sp_{2g}(ℤ)`. -/
def siegelZ_T {g : ℕ} (S : Matrix (Fin g) (Fin g) ℤ) (hS : S.IsSymm) : Sp2nZ g :=
  ⟨Matrix.fromBlocks (1 : Matrix (Fin g) (Fin g) ℤ) S 0 1, by
    rw [_root_.SymplecticGroup.fromBlocks_mem_iff]
    refine ⟨by simp, ?_, by simp⟩
    simpa using hS.eq⟩

theorem siegelZ_T_smul {g : ℕ} (S : Matrix (Fin g) (Fin g) ℤ) (hS : S.IsSymm)
    (τ : SiegelUpperHalfSpace g) :
    (siegelZ_T S hS • τ).val = τ.val + S.map (Int.cast : ℤ → ℂ) ∧
    siegelJ (sp2nZToSp2nR g (siegelZ_T S hS)) τ = 1 := by
  obtain ⟨hA, hB, hC, hD⟩ := zBlock_eq (siegelZ_T S hS)
  have hA0 : blockA (sp2nZToSp2nR g (siegelZ_T S hS)) = 1 := by
    rw [hA]; ext i j
    rcases eq_or_ne i j with rfl | hij
    · simp [siegelZ_T]
    · simp [siegelZ_T, hij]
  have hB0 : blockB (sp2nZToSp2nR g (siegelZ_T S hS)) = S.map (Int.cast : ℤ → ℂ) := by
    rw [hB]; ext i j; simp [siegelZ_T]
  have hC0 : blockC (sp2nZToSp2nR g (siegelZ_T S hS)) = 0 := by
    rw [hC]; ext i j; simp [siegelZ_T]
  have hD0 : blockD (sp2nZToSp2nR g (siegelZ_T S hS)) = 1 := by
    rw [hD]; ext i j
    rcases eq_or_ne i j with rfl | hij
    · simp [siegelZ_T]
    · simp [siegelZ_T, hij]
  refine ⟨?_, ?_⟩
  · change (blockA (sp2nZToSp2nR g (siegelZ_T S hS)) * τ.val +
      blockB (sp2nZToSp2nR g (siegelZ_T S hS))) *
      (blockC (sp2nZToSp2nR g (siegelZ_T S hS)) * τ.val +
      blockD (sp2nZToSp2nR g (siegelZ_T S hS)))⁻¹ = τ.val + S.map (Int.cast : ℤ → ℂ)
    simp [hA0, hB0, hC0, hD0]
  · simp [siegelJ, hC0, hD0]

/-- Levi `GL_g(ℤ)` embedding `M(U) = [[U, 0], [0, U⁻¹ᵀ]] ∈ Sp_{2g}(ℤ)`. -/
def siegelZ_Levi {g : ℕ} (U : (Matrix (Fin g) (Fin g) ℤ)ˣ) : Sp2nZ g :=
  ⟨Matrix.fromBlocks U.val 0 0 (U⁻¹ : (Matrix (Fin g) (Fin g) ℤ)ˣ).valᵀ, by
    rw [_root_.SymplecticGroup.fromBlocks_mem_iff]
    refine ⟨by simp, by simp, ?_⟩
    have hinv : U.val * (U⁻¹ : (Matrix (Fin g) (Fin g) ℤ)ˣ).val = 1 :=
      Units.mul_inv U
    have hT : (U⁻¹ : (Matrix (Fin g) (Fin g) ℤ)ˣ).valᵀ * U.valᵀ = 1 := by
      rw [← Matrix.transpose_mul, hinv, Matrix.transpose_one]
    have hTT : U.valᵀ * (U⁻¹ : (Matrix (Fin g) (Fin g) ℤ)ˣ).valᵀ = 1 := by
      rw [← Matrix.transpose_mul, Units.inv_mul, Matrix.transpose_one]
    simpa using hTT⟩

theorem siegelZ_Levi_smul {g : ℕ} (U : (Matrix (Fin g) (Fin g) ℤ)ˣ)
    (τ : SiegelUpperHalfSpace g) :
    (siegelZ_Levi U • τ).val =
      (U.val.map (Int.cast : ℤ → ℂ)) * τ.val * (U.val.map (Int.cast : ℤ → ℂ))ᵀ ∧
    siegelJ (sp2nZToSp2nR g (siegelZ_Levi U)) τ =
      ((U⁻¹ : (Matrix (Fin g) (Fin g) ℤ)ˣ).val.map (Int.cast : ℤ → ℂ))ᵀ ∧
    (siegelDetRotorCocycle g (sp2nZToSp2nR g (siegelZ_Levi U)) τ) ^ 2 = 1 := by
  obtain ⟨hA, hB, hC, hD⟩ := zBlock_eq (siegelZ_Levi U)
  let Uc : Matrix (Fin g) (Fin g) ℂ := U.val.map (Int.cast : ℤ → ℂ)
  let Vc : Matrix (Fin g) (Fin g) ℂ := (U⁻¹ : (Matrix (Fin g) (Fin g) ℤ)ˣ).val.map (Int.cast : ℤ → ℂ)
  have hUV : Uc * Vc = 1 := by
    have h1 := Units.mul_inv U
    ext i j
    have h1' := congrFun (congrFun h1 i) j
    simpa [Uc, Vc, Matrix.mul_apply, Matrix.one_apply, Int.cast_sum, Int.cast_mul] using
      congrArg (Int.cast : ℤ → ℂ) h1'
  have hVU : Vc * Uc = 1 := by
    have h1 := Units.inv_mul U
    ext i j
    have h1' := congrFun (congrFun h1 i) j
    simpa [Uc, Vc, Matrix.mul_apply, Matrix.one_apply, Int.cast_sum, Int.cast_mul] using
      congrArg (Int.cast : ℤ → ℂ) h1'
  have hVTinv : (Vcᵀ)⁻¹ = Ucᵀ := by
    refine Matrix.inv_eq_right_inv ?_
    rw [← Matrix.transpose_mul, hUV, Matrix.transpose_one]
  have hA0 : blockA (sp2nZToSp2nR g (siegelZ_Levi U)) = Uc := by
    rw [hA]; ext i j; simp [Uc, siegelZ_Levi]
  have hB0 : blockB (sp2nZToSp2nR g (siegelZ_Levi U)) = 0 := by
    rw [hB]; ext i j; simp [siegelZ_Levi]
  have hC0 : blockC (sp2nZToSp2nR g (siegelZ_Levi U)) = 0 := by
    rw [hC]; ext i j; simp [siegelZ_Levi]
  have hD0 : blockD (sp2nZToSp2nR g (siegelZ_Levi U)) = Vcᵀ := by
    rw [hD]; ext i j; simp [Vc, siegelZ_Levi]
  have hdetSq : (Vcᵀ).det ^ 2 = 1 := by
    have hdetZ : (U⁻¹ : (Matrix (Fin g) (Fin g) ℤ)ˣ).val.det * U.val.det = 1 := by
      rw [← Matrix.det_mul, Units.inv_mul, Matrix.det_one]
    have hsqZ : ((U⁻¹ : (Matrix (Fin g) (Fin g) ℤ)ˣ).val.det) ^ 2 = 1 := by
      rcases Int.mul_eq_one_iff_eq_one_or_neg_one.mp hdetZ with ⟨hu, _⟩ | ⟨hu, _⟩
      · rw [hu]; norm_num
      · rw [hu]; norm_num
    have hmap : ((Int.castRingHom ℂ).mapMatrix (U⁻¹ : (Matrix (Fin g) (Fin g) ℤ)ˣ).val) = Vc := rfl
    have hVcSq : Vc.det ^ 2 = 1 := by
      rw [← hmap, ← RingHom.map_det, ← map_pow, hsqZ, map_one]
    rw [Matrix.det_transpose]
    exact hVcSq
  refine ⟨?_, ?_, ?_⟩
  · change (blockA (sp2nZToSp2nR g (siegelZ_Levi U)) * τ.val +
      blockB (sp2nZToSp2nR g (siegelZ_Levi U))) *
      (blockC (sp2nZToSp2nR g (siegelZ_Levi U)) * τ.val +
      blockD (sp2nZToSp2nR g (siegelZ_Levi U)))⁻¹ = Uc * τ.val * Ucᵀ
    simp [hA0, hB0, hC0, hD0, hVTinv]
  · simp [siegelJ, hC0, hD0, Vc]
  · change (siegelJ (sp2nZToSp2nR g (siegelZ_Levi U)) τ).det ^ 2 = 1
    have hJ : siegelJ (sp2nZToSp2nR g (siegelZ_Levi U)) τ = Vcᵀ := by
      simp [siegelJ, hC0, hD0]
    rw [hJ]
    exact hdetSq

/-- Noncommuting `Sp₄(ℤ)` generators `S₂` and `T_{diag(1, 0)}` (`OpenGauss` T16 witness
on `Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℤ`). -/
def sp4ZGenS : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℤ := (siegelZ_S 2).1

def sp4ZGenT : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℤ :=
  (siegelZ_T (Matrix.diagonal ![1, 0]) (by ext i j; fin_cases i <;> fin_cases j <;> rfl)).1

theorem sp4Z_generators_noncommute :
    (sp4ZGenS : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℤ) * sp4ZGenT ≠ sp4ZGenT * sp4ZGenS := by
  intro h
  have h11 := congrArg (fun M : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℤ => M (Sum.inl 0) (Sum.inl 0)) h
  rw [Matrix.mul_apply, Matrix.mul_apply] at h11
  simp [sp4ZGenS, sp4ZGenT, siegelZ_S, siegelZ_T, Fintype.sum_sum_type, Fin.sum_univ_two] at h11

/-! ## 2. Full Right Siegel Weight-`k` Slash Action (`Sp_{2g}(ℝ)` & `Sp_{2g}(ℤ)`) -/

/-- Full right Siegel weight-`k` slash operator `(f ∣_k γ)(τ) = det(C τ + D) ^ (-k) * f(γ • τ)`. -/
def siegelSlash (g : ℕ) (k : ℤ) (f : SiegelUpperHalfSpace g → ℂ)
    (γ : Sp2nR g) (τ : SiegelUpperHalfSpace g) : ℂ :=
  (siegelDetRotorCocycle g γ τ) ^ (-k) * f (γ • τ)

theorem siegelSlash_one (g : ℕ) (k : ℤ) (f : SiegelUpperHalfSpace g → ℂ) :
    siegelSlash g k f 1 = f := by
  ext τ
  rw [siegelSlash, (siegelDetRotorCocycle g).map_one τ, _root_.one_zpow, one_mul, one_smul]

theorem siegelSlash_mul (g : ℕ) (k : ℤ) (f : SiegelUpperHalfSpace g → ℂ)
    (γ₁ γ₂ : Sp2nR g) :
    siegelSlash g k f (γ₁ * γ₂) = siegelSlash g k (siegelSlash g k f γ₁) γ₂ := by
  ext τ
  rw [siegelSlash, siegelSlash, siegelSlash, (siegelDetRotorCocycle g).map_mul γ₁ γ₂ τ,
    mul_zpow, mul_smul]
  ring

theorem siegelSlash_add (g : ℕ) (k : ℤ) (f₁ f₂ : SiegelUpperHalfSpace g → ℂ) (γ : Sp2nR g) :
    siegelSlash g k (f₁ + f₂) γ = siegelSlash g k f₁ γ + siegelSlash g k f₂ γ := by
  ext τ
  simp only [siegelSlash, Pi.add_apply, mul_add]

theorem siegelSlash_smul (g : ℕ) (k : ℤ) (c : ℂ) (f : SiegelUpperHalfSpace g → ℂ) (γ : Sp2nR g) :
    siegelSlash g k (c • f) γ = c • siegelSlash g k f γ := by
  ext τ
  simp only [siegelSlash, Pi.smul_apply, smul_eq_mul]
  ring

private lemma scalar_zpow_add_mul {d : ℂ} (hne : d ≠ 0) (k₁ k₂ : ℤ) (a b : ℂ) :
    d ^ (-(k₁ + k₂)) * (a * b) = (d ^ (-k₁) * a) * (d ^ (-k₂) * b) := by
  rw [neg_add, zpow_add₀ hne]
  ring

/-- Graded multiplication law `(f * h) ∣_{k₁ + k₂} γ = (f ∣_{k₁} γ) * (h ∣_{k₂} γ)`. -/
theorem siegelSlash_mul_weights (g : ℕ) (k₁ k₂ : ℤ) (f h : SiegelUpperHalfSpace g → ℂ)
    (γ : Sp2nR g) :
    siegelSlash g (k₁ + k₂) (f * h) γ = siegelSlash g k₁ f γ * siegelSlash g k₂ h γ := by
  ext τ
  dsimp only [siegelSlash, Pi.mul_apply]
  exact scalar_zpow_add_mul (siegelDetRotorCocycle_ne_zero γ τ) k₁ k₂ (f (γ • τ)) (h (γ • τ))

/-- Submodule of weight-`k` `Sp_{2g}(ℤ)` slash-invariant functions on `SiegelUpperHalfSpace g`. -/
def SiegelSlashInvariant (g : ℕ) (k : ℤ) : Submodule ℂ (SiegelUpperHalfSpace g → ℂ) where
  carrier := {f | ∀ γ : Sp2nZ g, siegelSlash g k f (sp2nZToSp2nR g γ) = f}
  zero_mem' γ := by ext τ; simp [siegelSlash]
  add_mem' hf hh γ := by rw [siegelSlash_add, hf γ, hh γ]
  smul_mem' c f hf γ := by rw [siegelSlash_smul, hf γ]

theorem siegelSlashInvariant_mul {g : ℕ} {k₁ k₂ : ℤ} {f h : SiegelUpperHalfSpace g → ℂ}
    (hf : f ∈ SiegelSlashInvariant g k₁) (hh : h ∈ SiegelSlashInvariant g k₂) :
    f * h ∈ SiegelSlashInvariant g (k₁ + k₂) := by
  intro γ
  rw [siegelSlash_mul_weights, hf γ, hh γ]

/-- Compatibility at `g = 1`: `siegelSlash 1 k` agrees with Mathlib's `UpperHalfPlane` weight-`k`
slash factor `(c τ + d) ^ (-k) * f (γ • τ)`. -/
theorem siegelSlash_one_eq_uhp (k : ℤ) (f : SiegelUpperHalfSpace 1 → ℂ)
    (γ : SL(2, ℝ)) (τ : ℍ) :
    siegelSlash 1 k f (sl2RToSp2R γ) (uhpToSiegelOne τ) =
      (UpperHalfPlane.denom (γ : GL (Fin 2) ℝ) τ) ^ (-k) *
        f (uhpToSiegelOne (γ • τ)) := by
  have hsm := sl2RToSp2R_smul_uhpToSiegelOne γ τ
  have hj : siegelDetRotorCocycle 1 (sl2RToSp2R γ) (uhpToSiegelOne τ) =
      UpperHalfPlane.denom (γ : GL (Fin 2) ℝ) τ := by
    change (siegelJ (sl2RToSp2R γ) (uhpToSiegelOne τ)).det = _
    have hc : blockC (sl2RToSp2R γ) = !![(γ 1 0 : ℂ)] := by
      ext i j; fin_cases i; fin_cases j
      simp [blockC, sl2RToSp2R, toBlocks₂₁]
    have hd : blockD (sl2RToSp2R γ) = !![(γ 1 1 : ℂ)] := by
      ext i j; fin_cases i; fin_cases j
      simp [blockD, sl2RToSp2R, toBlocks₂₂]
    have hval0 : (uhpToSiegelOne τ).val 0 0 = (τ : ℂ) := rfl
    have hcτ :
        ((!![(γ 1 0 : ℂ)] : Matrix (Fin 1) (Fin 1) ℂ) * (uhpToSiegelOne τ).val) 0 0 =
          (γ 1 0 : ℂ) * τ := by
      rw [Matrix.mul_apply]
      simp [Finset.univ_unique, hval0]
    rw [siegelJ, hc, hd, Matrix.det_unique]
    simp only [Matrix.add_apply, Fin.default_eq_zero, Matrix.of_apply, Matrix.cons_val_fin_one]
    rw [hcτ]
    simp [UpperHalfPlane.denom]
  rw [siegelSlash, hsm, hj]

/-! ## 3. Analytic Genus-`g` Siegel Theta Series `Θ_g(τ)` -/

/-- Spectral quadratic lower bound for any real positive-definite `g × g` matrix `Y`:
`∃ c > 0, ∀ v, c * ∑ i, (v i)^2 ≤ vᵀ Y v`. -/
theorem posDef_quad_lower_bound {g : ℕ} {Y : Matrix (Fin g) (Fin g) ℝ} (hY : Y.PosDef) :
    ∃ c : ℝ, 0 < c ∧ ∀ v : Fin g → ℝ, c * ∑ i : Fin g, (v i) ^ 2 ≤ dotProduct v (Y.mulVec v) := by
  by_cases hg0 : g = 0
  · subst hg0
    exact ⟨1, one_pos, fun _ => by simp⟩
  · haveI : Nonempty (Fin g) := ⟨⟨0, Nat.pos_of_ne_zero hg0⟩⟩
    have hHerm := hY.isHermitian
    let c : ℝ := Finset.univ.inf' Finset.univ_nonempty hHerm.eigenvalues
    have hc : 0 < c := by
      dsimp only [c]
      obtain ⟨i₀, _, hi₀⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty hHerm.eigenvalues
      rw [hi₀]
      exact hY.eigenvalues_pos i₀
    refine ⟨c, hc, fun v => ?_⟩
    let U : Matrix (Fin g) (Fin g) ℝ := (hHerm.eigenvectorUnitary : Matrix (Fin g) (Fin g) ℝ)
    let w : Fin g → ℝ := (star U).mulVec v
    have hUU : (star U) * U = 1 := Unitary.coe_star_mul_self hHerm.eigenvectorUnitary
    have hUUs : U * (star U) = 1 := Unitary.coe_mul_star_self hHerm.eigenvectorUnitary
    have hspec : Y = U * diagonal hHerm.eigenvalues * star U := by
      have hs := hHerm.spectral_theorem
      simpa [Unitary.conjStarAlgAut_apply, U, RCLike.ofReal_real_eq_id, Function.id_comp] using hs
    have hstarU : star U = Uᵀ := rfl
    have hdotY : dotProduct v (Y.mulVec v) = ∑ i : Fin g, hHerm.eigenvalues i * (w i) ^ 2 := by
      conv_lhs => rw [hspec]
      calc
        dotProduct v ((U * diagonal hHerm.eigenvalues * star U).mulVec v)
            = dotProduct v (U.mulVec ((diagonal hHerm.eigenvalues).mulVec w)) := by
              simp [w, Matrix.mulVec_mulVec, Matrix.mul_assoc]
        _ = dotProduct (Uᵀ.mulVec v) ((diagonal hHerm.eigenvalues).mulVec w) := by
              rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose]
        _ = dotProduct w ((diagonal hHerm.eigenvalues).mulVec w) := by
              rw [← hstarU]
        _ = ∑ i : Fin g, hHerm.eigenvalues i * (w i) ^ 2 := by
              simp [dotProduct, Matrix.mulVec_diagonal]
              refine Finset.sum_congr rfl fun i _ => ?_; ring
    have hdot1 : ∑ i : Fin g, (v i) ^ 2 = ∑ i : Fin g, (w i) ^ 2 := by
      have hvv : ∑ i : Fin g, (v i) ^ 2 = dotProduct v ((1 : Matrix (Fin g) (Fin g) ℝ).mulVec v) := by
        simp [dotProduct, Matrix.one_mulVec, pow_two]
      rw [hvv, ← hUUs, ← Matrix.mulVec_mulVec]
      calc
        dotProduct v (U.mulVec ((star U).mulVec v))
            = dotProduct (Uᵀ.mulVec v) w := by
              rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose]
        _ = dotProduct w w := by rw [← hstarU]
        _ = ∑ i : Fin g, (w i) ^ 2 := by simp [dotProduct, pow_two]
    rw [hdotY, hdot1, Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => ?_
    have hci : c ≤ hHerm.eigenvalues i := Finset.inf'_le _ (Finset.mem_univ i)
    exact mul_le_mul_of_nonneg_right hci (sq_nonneg _)

/-- Helper equivalence splitting `(Fin (g + 1) → ℤ)` into `ℤ × (Fin g → ℤ)`. -/
private def finSuccIntEquiv (g : ℕ) : (ℤ × (Fin g → ℤ)) ≃ (Fin (g + 1) → ℤ) where
  toFun p := Fin.cons p.1 p.2
  invFun v := (v 0, fun i => v i.succ)
  left_inv p := by ext <;> simp
  right_inv v := by ext i; refine Fin.cases rfl (fun _ => rfl) i

/-- Helper: product of `g` summable functions on `ℤ` is summable over `Fin g → ℤ`. -/
private theorem summable_fin_pi_prod {f : ℤ → ℝ} (hf : ∀ k, 0 ≤ f k) (hsum : Summable f) :
    ∀ g : ℕ, Summable fun n : Fin g → ℤ => ∏ i : Fin g, f (n i) := by
  intro g
  induction g with
  | zero => exact summable_of_hasFiniteSupport (Set.toFinite _)
  | succ g ih =>
    have hprod_eq :
        (fun p : ℤ × (Fin g → ℤ) => ∏ i : Fin (g + 1), f (finSuccIntEquiv g p i)) =
          fun p : ℤ × (Fin g → ℤ) => f p.1 * ∏ i : Fin g, f (p.2 i) := by
      funext p
      simp [finSuccIntEquiv, Fin.prod_univ_succ]
    have hnonneg : ∀ v : Fin g → ℤ, 0 ≤ ∏ i : Fin g, f (v i) :=
      fun _ => Finset.prod_nonneg fun _ _ => hf _
    have hs : Summable fun p : ℤ × (Fin g → ℤ) =>
        ∏ i : Fin (g + 1), f (finSuccIntEquiv g p i) := by
      rw [hprod_eq]
      exact (summable_prod_of_nonneg fun p : ℤ × (Fin g → ℤ) =>
        mul_nonneg (hf p.1) (hnonneg p.2)).2
        ⟨fun k => ih.mul_left (f k),
         by simpa only [ih.tsum_mul_left] using
           hsum.mul_right (∑' v : Fin g → ℤ, ∏ i : Fin g, f (v i))⟩
    exact (finSuccIntEquiv g).summable_iff.mp hs

/-- General genus-`g` Siegel theta term `exp(π i nᵀ τ n)`. -/
def siegelThetaTerm (g : ℕ) (τ : SiegelUpperHalfSpace g) (n : Fin g → ℤ) : ℂ :=
  Complex.exp (Real.pi * Complex.I * ∑ i : Fin g, ∑ j : Fin g, (n i : ℂ) * τ.val i j * (n j : ℂ))

/-- Genus-`g` Siegel theta series `Θ_g(τ) = ∑' n : ℤ^g, exp(π i nᵀ τ n)`. -/
def siegelTheta (g : ℕ) (τ : SiegelUpperHalfSpace g) : ℂ :=
  ∑' n : Fin g → ℤ, siegelThetaTerm g τ n

/-- Unconditional norm summability of `siegelThetaTerm g τ`. -/
theorem summable_norm_siegelTheta (g : ℕ) (τ : SiegelUpperHalfSpace g) :
    Summable fun n : Fin g → ℤ => ‖siegelThetaTerm g τ n‖ := by
  obtain ⟨c, hc, hbound⟩ := posDef_quad_lower_bound τ.imPosDef
  have hsum1 : Summable fun k : ℤ => Real.exp (-Real.pi * c * (k : ℝ) ^ 2) := by
    let y : ℝ := Real.exp (-Real.pi * c)
    have hy0 : 0 ≤ y := (Real.exp_pos _).le
    have hy1 : y < 1 := Real.exp_lt_one_iff.mpr (mul_neg_of_neg_of_pos (neg_lt_zero.mpr Real.pi_pos) hc)
    have hmaj : Summable fun k : ℤ => y ^ k.natAbs := by
      rw [summable_int_iff_summable_nat_and_neg]
      exact ⟨by simpa using summable_geometric_of_lt_one hy0 hy1,
        by simpa using summable_geometric_of_lt_one hy0 hy1⟩
    refine Summable.of_nonneg_of_le (fun _ => (Real.exp_pos _).le) (fun k => ?_) hmaj
    have hk_le : (k.natAbs : ℝ) ≤ (k : ℝ) ^ 2 := by
      have h1 : (k.natAbs : ℤ) ≤ k ^ 2 := by
        rw [← Int.natAbs_sq]
        exact_mod_cast (by rw [pow_two]; exact Nat.le_mul_self k.natAbs)
      simpa using (Int.cast_le (R := ℝ)).mpr h1
    have hy_eq : y ^ k.natAbs = Real.exp (-Real.pi * c * (k.natAbs : ℝ)) := by
      simp only [y, ← Real.exp_nat_mul]; congr 1; ring
    rw [hy_eq, Real.exp_le_exp]
    have hpc : 0 ≤ Real.pi * c := (mul_pos Real.pi_pos hc).le
    have hneg := mul_le_mul_of_nonneg_left hk_le hpc
    nlinarith
  have hmaj_g : Summable fun n : Fin g → ℤ => ∏ i : Fin g, Real.exp (-Real.pi * c * (n i : ℝ) ^ 2) :=
    summable_fin_pi_prod (fun _ => (Real.exp_pos _).le) hsum1 g
  refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun n => ?_) hmaj_g
  have hre :
      (Real.pi * Complex.I * ∑ i : Fin g, ∑ j : Fin g, (n i : ℂ) * τ.val i j * (n j : ℂ)).re =
        -Real.pi * dotProduct (fun i => (n i : ℝ)) ((τ.val.map Complex.im).mulVec (fun i => (n i : ℝ))) := by
    have hpi_re : (Real.pi * Complex.I : ℂ).re = 0 := by simp
    have hpi_im : (Real.pi * Complex.I : ℂ).im = Real.pi := by simp
    rw [Complex.mul_re, hpi_re, hpi_im, zero_mul, zero_sub]
    simp only [Complex.im_sum, dotProduct, Matrix.mulVec, Matrix.map_apply, Finset.mul_sum]
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    have him : ((n i : ℂ) * τ.val i j * (n j : ℂ)).im = (n i : ℝ) * (τ.val i j).im * (n j : ℝ) := by
      simp only [Complex.mul_im, Complex.mul_re, Complex.ofReal_intCast, Complex.intCast_re,
        Complex.intCast_im, zero_mul, mul_zero, add_zero, sub_zero]
      ring
    rw [him]
    ring
  rw [siegelThetaTerm, Complex.norm_exp, hre]
  have hle_exp :
      Real.exp (-Real.pi * dotProduct (fun i => (n i : ℝ)) ((τ.val.map Complex.im).mulVec (fun i => (n i : ℝ)))) ≤
        Real.exp (-Real.pi * c * ∑ i : Fin g, (n i : ℝ) ^ 2) := by
    rw [Real.exp_le_exp]
    have hb := hbound (fun i => (n i : ℝ))
    nlinarith [Real.pi_pos]
  have hprod_eq :
      Real.exp (-Real.pi * c * ∑ i : Fin g, (n i : ℝ) ^ 2) =
        ∏ i : Fin g, Real.exp (-Real.pi * c * (n i : ℝ) ^ 2) := by
    rw [Finset.mul_sum, Real.exp_sum]
  exact hle_exp.trans_eq hprod_eq

/-- **Unconditional Absolute Convergence of Genus-`g` Siegel Theta Series `Θ_g(τ)`:**
Valid for every `g : ℕ` and every `τ : SiegelUpperHalfSpace g`. -/
theorem summable_siegelTheta (g : ℕ) (τ : SiegelUpperHalfSpace g) :
    Summable (siegelThetaTerm g τ) :=
  Summable.of_norm (summable_norm_siegelTheta g τ)

/-- Parity invariance of `Θ_g`: for any integer symmetric `S` with even diagonal (`∀ i, Even (S i i)`),
`Θ_g(τ + S) = Θ_g(τ)`. -/
theorem siegelTheta_translation_even {g : ℕ} (S : Matrix (Fin g) (Fin g) ℤ)
    (hS : S.IsSymm) (hEven : ∀ i : Fin g, Even (S i i)) (τ : SiegelUpperHalfSpace g) :
    siegelTheta g (siegelZ_T S hS • τ) = siegelTheta g τ := by
  have hT := (siegelZ_T_smul S hS τ).1
  have hterm : ∀ n : Fin g → ℤ,
      siegelThetaTerm g (siegelZ_T S hS • τ) n = siegelThetaTerm g τ n := by
    intro n
    dsimp [siegelThetaTerm]
    rw [hT]
    have hsplit :
        Real.pi * Complex.I * ∑ i : Fin g, ∑ j : Fin g,
            (n i : ℂ) * ((τ.val + S.map (Int.cast : ℤ → ℂ)) i j) * (n j : ℂ) =
          Real.pi * Complex.I * ∑ i : Fin g, ∑ j : Fin g, (n i : ℂ) * τ.val i j * (n j : ℂ) +
            Real.pi * Complex.I * ∑ i : Fin g, ∑ j : Fin g, (n i : ℂ) * (S i j : ℂ) * (n j : ℂ) := by
      simp only [Matrix.add_apply, Matrix.map_apply, mul_add, add_mul,
        Finset.sum_add_distrib]
    rw [hsplit, Complex.exp_add]
    have hquad_even : Even (∑ i : Fin g, ∑ j : Fin g, n i * S i j * n j) := by
      -- Split `Fin g × Fin g` into diagonal + off-diagonal symmetric pairs via `∑∑ = diag + 2 * upper`
      let f : Fin g → Fin g → ℤ := fun i j => n i * S i j * n j
      have hfsymm : ∀ i j, f i j = f j i := fun i j => by
        dsimp [f]; rw [hS.apply i j]; ring
      -- Twice the sum is `∑ i, f i i + ∑ i, ∑ j, (if i = j then 0 else ...)`
      -- Clean elementary proof using `Int.even_iff` via `mod 2`!
      have hoff : ∑ i : Fin g, ∑ j : Fin g, (if i = j then (0 : ℤ) else n i * S i j * n j) =
          ∑ p ∈ (Finset.univ : Finset (Fin g × Fin g)).filter (fun p => p.1 ≠ p.2),
            n p.1 * S p.1 p.2 * n p.2 := by
        rw [← Finset.sum_product']
        rw [Finset.sum_filter]
        refine Finset.sum_congr rfl fun p _ => by by_cases hp : p.1 = p.2 <;> simp [hp]
      have hoff_symm :
          (∑ p ∈ (Finset.univ : Finset (Fin g × Fin g)).filter (fun p => p.1 ≠ p.2),
            n p.1 * S p.1 p.2 * n p.2) =
          2 * ∑ p ∈ (Finset.univ : Finset (Fin g × Fin g)).filter (fun p => p.1 < p.2),
            n p.1 * S p.1 p.2 * n p.2 := by
        have hdisj :
            (Finset.univ : Finset (Fin g × Fin g)).filter (fun p => p.1 ≠ p.2) =
              (Finset.univ.filter (fun p : Fin g × Fin g => p.1 < p.2)) ∪
              (Finset.univ.filter (fun p : Fin g × Fin g => p.2 < p.1)) := by
          ext p; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
          exact ne_iff_lt_or_gt
        have hdisjoint :
            Disjoint (Finset.univ.filter (fun p : Fin g × Fin g => p.1 < p.2))
              (Finset.univ.filter (fun p : Fin g × Fin g => p.2 < p.1)) := by
          rw [Finset.disjoint_filter]; intro p _ h1 h2; exact lt_asymm h1 h2
        rw [hdisj, Finset.sum_union hdisjoint]
        have hswap :
            ∑ p ∈ Finset.univ.filter (fun p : Fin g × Fin g => p.2 < p.1), n p.1 * S p.1 p.2 * n p.2 =
              ∑ p ∈ Finset.univ.filter (fun p : Fin g × Fin g => p.1 < p.2), n p.1 * S p.1 p.2 * n p.2 := by
          refine Finset.sum_nbij (fun p => (p.2, p.1))
            (fun p hp => by simp_all)
            (fun p _ q _ hpq => by ext <;> simp_all)
            (fun q hq => ⟨(q.2, q.1), by simp_all, rfl⟩)
            (fun p _ => by simp only [hS.apply p.1 p.2]; ring)
        rw [hswap, two_mul]
      have hdecomp :
          ∑ i : Fin g, ∑ j : Fin g, n i * S i j * n j =
            (∑ i : Fin g, n i * S i i * n i) +
            ∑ i : Fin g, ∑ j : Fin g, (if i = j then (0 : ℤ) else n i * S i j * n j) := by
        calc
          ∑ i : Fin g, ∑ j : Fin g, n i * S i j * n j
              = ∑ i : Fin g, ((n i * S i i * n i) +
                  ∑ j : Fin g, (if i = j then (0 : ℤ) else n i * S i j * n j)) := by
                refine Finset.sum_congr rfl fun i _ => ?_
                have : ∑ j : Fin g, n i * S i j * n j =
                    (∑ j : Fin g, if i = j then n i * S i j * n j else 0) +
                    (∑ j : Fin g, if i = j then (0 : ℤ) else n i * S i j * n j) := by
                  rw [← Finset.sum_add_distrib]
                  refine Finset.sum_congr rfl fun j _ => by by_cases h : i = j <;> simp [h]
                rw [this]
                congr 1
                simp [Finset.sum_ite_eq]
          _ = _ := Finset.sum_add_distrib
      rw [hdecomp, hoff, hoff_symm]
      have hdiag_even : Even (∑ i : Fin g, n i * S i i * n i) := by
        refine Finset.sum_induction _ (fun x => Even x) (fun _ _ => Even.add) Even.zero ?_
        intro i _
        obtain ⟨k, hk⟩ := hEven i
        exact ⟨k * n i * n i, by rw [hk]; ring⟩
      obtain ⟨m, hm⟩ := hdiag_even
      rw [hm]
      exact ⟨m + ∑ p ∈ Finset.univ.filter (fun p : Fin g × Fin g => p.1 < p.2), n p.1 * S p.1 p.2 * n p.2, by ring⟩
    obtain ⟨m, hm⟩ := hquad_even
    have hexp1 :
        Complex.exp (Real.pi * Complex.I *
            ∑ i : Fin g, ∑ j : Fin g, (n i : ℂ) * (S i j : ℂ) * (n j : ℂ)) = 1 := by
      have hcast :
          (∑ i : Fin g, ∑ j : Fin g, (n i : ℂ) * (S i j : ℂ) * (n j : ℂ)) =
            ((m + m : ℤ) : ℂ) := by
        exact_mod_cast hm
      rw [hcast]
      have h2m : Real.pi * Complex.I * ((m + m : ℤ) : ℂ) = (m : ℂ) * (2 * Real.pi * Complex.I) := by
        push_cast; ring
      rw [h2m, Complex.exp_int_mul_two_pi_mul_I]
    rw [hexp1, mul_one]
  unfold siegelTheta
  simp_rw [hterm]

private lemma sum_quad_eq_dot {g : ℕ} (M : Matrix (Fin g) (Fin g) ℂ) (v : Fin g → ℂ) :
    (∑ i : Fin g, ∑ j : Fin g, v i * M i j * v j) = dotProduct v (M.mulVec v) := by
  simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

private lemma quad_levi_eq {g : ℕ} (U T : Matrix (Fin g) (Fin g) ℂ) (v : Fin g → ℂ) :
    (∑ i : Fin g, ∑ j : Fin g, v i * ((U * T * Uᵀ) i j) * v j) =
      ∑ a : Fin g, ∑ b : Fin g, (Uᵀ.mulVec v a) * T a b * (Uᵀ.mulVec v b) := by
  rw [sum_quad_eq_dot, sum_quad_eq_dot, Matrix.mul_assoc, ← Matrix.mulVec_mulVec,
    ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose]

/-- Full `GL_g(ℤ)` Levi invariance `Θ_g(U τ Uᵀ) = Θ_g(τ)`. -/
theorem siegelTheta_levi_invariant {g : ℕ} (U : (Matrix (Fin g) (Fin g) ℤ)ˣ)
    (τ : SiegelUpperHalfSpace g) :
    siegelTheta g (siegelZ_Levi U • τ) = siegelTheta g τ := by
  have hL := (siegelZ_Levi_smul U τ).1
  let e : (Fin g → ℤ) ≃ (Fin g → ℤ) :=
    { toFun := fun n => U.valᵀ.mulVec n
      invFun := fun m => (U⁻¹ : (Matrix (Fin g) (Fin g) ℤ)ˣ).valᵀ.mulVec m
      left_inv := fun n => by
        dsimp only
        rw [Matrix.mulVec_mulVec, ← Matrix.transpose_mul, Units.mul_inv, Matrix.transpose_one,
          Matrix.one_mulVec]
      right_inv := fun m => by
        dsimp only
        rw [Matrix.mulVec_mulVec, ← Matrix.transpose_mul, Units.inv_mul, Matrix.transpose_one,
          Matrix.one_mulVec] }
  have hterm : ∀ n : Fin g → ℤ,
      siegelThetaTerm g (siegelZ_Levi U • τ) n = siegelThetaTerm g τ (e n) := by
    intro n
    dsimp [siegelThetaTerm]
    rw [hL]
    congr 2
    have hvec : ∀ a : Fin g,
        ((U.val.map (Int.cast : ℤ → ℂ))ᵀ.mulVec (fun i => (n i : ℂ)) a) =
          (((e n a : ℤ) : ℂ)) := fun a => by
      simp [e, Matrix.mulVec, dotProduct, Matrix.transpose_apply]
    have hq := quad_levi_eq (U.val.map (Int.cast : ℤ → ℂ)) τ.val (fun i => (n i : ℂ))
    simpa [hvec] using hq
  calc
    siegelTheta g (siegelZ_Levi U • τ)
        = ∑' n : Fin g → ℤ, siegelThetaTerm g (siegelZ_Levi U • τ) n := rfl
    _ = ∑' n : Fin g → ℤ, siegelThetaTerm g τ (e n) := tsum_congr hterm
    _ = ∑' m : Fin g → ℤ, siegelThetaTerm g τ m := e.tsum_eq (siegelThetaTerm g τ)
    _ = siegelTheta g τ := rfl

/-- At genus `g = 1`, `siegelTheta 1 (uhpToSiegelOne τ)` equals Mathlib's `jacobiTheta (τ : ℂ)`. -/
theorem siegelTheta_one_eq_jacobiTheta (τ : ℍ) :
    siegelTheta 1 (uhpToSiegelOne τ) = jacobiTheta (τ : ℂ) := by
  let e : (Fin 1 → ℤ) ≃ ℤ :=
    { toFun := fun v => v 0
      invFun := fun k _ => k
      left_inv := fun v => by ext i; fin_cases i; rfl
      right_inv := fun k => rfl }
  have hterm : ∀ v : Fin 1 → ℤ,
      siegelThetaTerm 1 (uhpToSiegelOne τ) v =
        Complex.exp (Real.pi * Complex.I * (e v : ℂ) ^ 2 * (τ : ℂ)) := by
    intro v
    have h00 : (uhpToSiegelOne τ).val 0 0 = (τ : ℂ) := rfl
    dsimp [siegelThetaTerm, e]
    congr 1
    simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton, h00]
    ring
  calc
    siegelTheta 1 (uhpToSiegelOne τ)
        = ∑' v : Fin 1 → ℤ, siegelThetaTerm 1 (uhpToSiegelOne τ) v := rfl
    _ = ∑' v : Fin 1 → ℤ, Complex.exp (Real.pi * Complex.I * (e v : ℂ) ^ 2 * (τ : ℂ)) :=
      tsum_congr hterm
    _ = ∑' k : ℤ, Complex.exp (Real.pi * Complex.I * (k : ℂ) ^ 2 * (τ : ℂ)) :=
      e.tsum_eq (fun k : ℤ => Complex.exp (Real.pi * Complex.I * (k : ℂ) ^ 2 * (τ : ℂ)))
    _ = jacobiTheta (τ : ℂ) := rfl

/-- At genus `g = 1`, `siegelTheta 1` satisfies the `S`-inversion functional equation via `jacobiTheta_S_smul`. -/
theorem siegelTheta_one_S_inversion (τ : ℍ) :
    siegelTheta 1 (uhpToSiegelOne (ModularGroup.S • τ)) =
      (-Complex.I * (τ : ℂ)) ^ (1 / 2 : ℂ) * siegelTheta 1 (uhpToSiegelOne τ) := by
  rw [siegelTheta_one_eq_jacobiTheta, siegelTheta_one_eq_jacobiTheta]
  exact jacobiTheta_S_smul τ

/-- On a diagonal genus-`g` matrix `diag(z₁, ..., z_g)`, `Θ_g(τ) = ∏ i, jacobiTheta (z i)`. -/
theorem siegelTheta_diag_eq_prod {g : ℕ} (z : Fin g → ℍ) :
    let τ : SiegelUpperHalfSpace g :=
      ⟨diagonal (fun i => (z i : ℂ)),
        diagonal_transpose _,
        by
          have hmap : (diagonal (fun i : Fin g => (z i : ℂ))).map Complex.im =
              diagonal (fun i : Fin g => (z i).im) := by
            ext i j; by_cases hij : i = j <;> simp [hij]
          rw [hmap, Matrix.posDef_iff_dotProduct_mulVec]
          refine ⟨diagonal_transpose _, fun v hv => ?_⟩
          have hv_ex : ∃ i, v i ≠ 0 := by
            by_contra h
            push Not at h
            exact hv (funext h)
          obtain ⟨i₀, hi₀⟩ := hv_ex
          have hquad : star v ⬝ᵥ (diagonal (fun i => (z i).im)).mulVec v =
              ∑ i : Fin g, (z i).im * (v i) ^ 2 := by
            simp [dotProduct, Matrix.mulVec_diagonal]
            refine Finset.sum_congr rfl fun i _ => ?_; ring
          rw [hquad]
          exact Finset.sum_pos' (fun i _ => mul_nonneg (z i).im_pos.le (sq_nonneg _))
            ⟨i₀, Finset.mem_univ i₀, mul_pos (z i₀).im_pos (sq_pos_of_ne_zero hi₀)⟩⟩
    siegelTheta g τ = ∏ i : Fin g, jacobiTheta (z i : ℂ) := by
  intro τ
  induction g with
  | zero =>
    unfold siegelTheta siegelThetaTerm
    rw [Fin.prod_univ_zero, tsum_eq_single (fun i : Fin 0 => i.elim0)
      (fun n hn => False.elim (hn (Subsingleton.elim _ _)))]
    simp
  | succ g ih =>
    have hsum1 : ∀ i : Fin (g + 1), Summable fun k : ℤ =>
        Complex.exp (Real.pi * Complex.I * (k : ℂ) ^ 2 * (z i : ℂ)) := fun i => by
      have hs := hasSum_jacobiTheta₂_term 0 (z i).im_pos
      simpa [jacobiTheta₂_term] using hs.summable
    let e : (ℤ × (Fin g → ℤ)) ≃ (Fin (g + 1) → ℤ) :=
      { toFun := fun p => Fin.cons p.1 p.2
        invFun := fun v => (v 0, fun i => v i.succ)
        left_inv := fun p => by ext <;> simp
        right_inv := fun v => by ext i; refine Fin.cases rfl (fun j => rfl) i }
    let τ' : SiegelUpperHalfSpace g :=
      ⟨diagonal (fun i : Fin g => (z i.succ : ℂ)), diagonal_transpose _,
        by
          have hmap : (diagonal (fun i : Fin g => (z i.succ : ℂ))).map Complex.im =
              diagonal (fun i : Fin g => (z i.succ).im) := by
            ext i j; by_cases hij : i = j <;> simp [hij]
          rw [hmap, Matrix.posDef_iff_dotProduct_mulVec]
          refine ⟨diagonal_transpose _, fun v hv => ?_⟩
          obtain ⟨i₀, hi₀⟩ := not_forall.mp (fun h => hv (funext h))
          have hquad : star v ⬝ᵥ (diagonal (fun i : Fin g => (z i.succ).im)).mulVec v =
              ∑ i : Fin g, (z i.succ).im * (v i) ^ 2 := by
            simp [dotProduct, Matrix.mulVec_diagonal]
            refine Finset.sum_congr rfl fun i _ => ?_; ring
          rw [hquad]
          exact Finset.sum_pos' (fun i _ => mul_nonneg (z i.succ).im_pos.le (sq_nonneg _))
            ⟨i₀, Finset.mem_univ i₀, mul_pos (z i₀.succ).im_pos (sq_pos_of_ne_zero hi₀)⟩⟩
    have hsplit : ∀ p : ℤ × (Fin g → ℤ),
        siegelThetaTerm (g + 1) τ (e p) =
          Complex.exp (Real.pi * Complex.I * (p.1 : ℂ) ^ 2 * (z 0 : ℂ)) *
            siegelThetaTerm g τ' p.2 := by
      intro p
      have hτval : τ.val = diagonal (fun r : Fin (g + 1) => (z r : ℂ)) := rfl
      have hτ'val : τ'.val = diagonal (fun r : Fin g => (z r.succ : ℂ)) := rfl
      dsimp only [siegelThetaTerm]
      rw [hτval, hτ'val, ← Complex.exp_add]
      congr 1
      have hsum_diag :
          (∑ i : Fin (g + 1), ∑ j : Fin (g + 1),
              ((e p i : ℤ) : ℂ) * (diagonal (fun r : Fin (g + 1) => (z r : ℂ)) i j) *
                ((e p j : ℤ) : ℂ)) =
            (p.1 : ℂ) ^ 2 * (z 0 : ℂ) +
              ∑ i : Fin g, ∑ j : Fin g,
                (p.2 i : ℂ) * (diagonal (fun r : Fin g => (z r.succ : ℂ)) i j) * (p.2 j : ℂ) := by
        simp only [e, Equiv.coe_fn_mk, diagonal_apply, mul_ite, mul_zero, ite_mul, zero_mul,
          Finset.sum_ite_eq, Finset.mem_univ, if_true, Fin.sum_univ_succ, Fin.cons_zero,
          Fin.cons_succ]
        ring
      rw [hsum_diag]
      ring
    have hs_tail : Summable (siegelThetaTerm g τ') := summable_siegelTheta g τ'
    have hnorm0 : Summable fun k : ℤ =>
        ‖Complex.exp (Real.pi * Complex.I * (k : ℂ) ^ 2 * (z 0 : ℂ))‖ := by
      have h1 := summable_norm_siegelTheta 1 (uhpToSiegelOne (z 0))
      let e1 : ℤ ≃ (Fin 1 → ℤ) :=
        { toFun := fun k _ => k
          invFun := fun v => v 0
          left_inv := fun _ => rfl
          right_inv := fun v => by ext i; fin_cases i; rfl }
      rw [← e1.summable_iff] at h1
      convert h1 using 1
      ext k
      have h00 : (uhpToSiegelOne (z 0)).val 0 0 = (z 0 : ℂ) := rfl
      dsimp [siegelThetaTerm, e1]
      congr 2
      simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton, h00]
      ring
    have hnorm_prod : Summable fun p : ℤ × (Fin g → ℤ) =>
        Complex.exp (Real.pi * Complex.I * (p.1 : ℂ) ^ 2 * (z 0 : ℂ)) * siegelThetaTerm g τ' p.2 := by
      refine Summable.of_norm ?_
      have hm := hnorm0.mul_of_nonneg (summable_norm_siegelTheta g τ')
        (fun _ => norm_nonneg _) (fun _ => norm_nonneg _)
      simpa [norm_mul] using hm
    calc
      siegelTheta (g + 1) τ = ∑' n : Fin (g + 1) → ℤ, siegelThetaTerm (g + 1) τ n := rfl
      _ = ∑' p : ℤ × (Fin g → ℤ), siegelThetaTerm (g + 1) τ (e p) := (e.tsum_eq _).symm
      _ = ∑' p : ℤ × (Fin g → ℤ),
            Complex.exp (Real.pi * Complex.I * (p.1 : ℂ) ^ 2 * (z 0 : ℂ)) *
              siegelThetaTerm g τ' p.2 := tsum_congr hsplit
      _ = (∑' k : ℤ, Complex.exp (Real.pi * Complex.I * (k : ℂ) ^ 2 * (z 0 : ℂ))) *
            (∑' y : Fin g → ℤ, siegelThetaTerm g τ' y) :=
          ((hsum1 0).tsum_mul_tsum hs_tail hnorm_prod).symm
      _ = jacobiTheta (z 0 : ℂ) * siegelTheta g τ' := rfl
      _ = jacobiTheta (z 0 : ℂ) * ∏ i : Fin g, jacobiTheta (z i.succ : ℂ) := by
          rw [ih (fun i => z i.succ)]
      _ = ∏ i : Fin (g + 1), jacobiTheta (z i : ℂ) :=
          (Fin.prod_univ_succ fun i : Fin (g + 1) => jacobiTheta (z i : ℂ)).symm

/-! ## 4. Siegel Parabolic Subgroup `P_g` & Even-Weight Siegel Eisenstein Series -/

/-- Siegel parabolic subgroup `P_g = { γ ∈ Sp_{2g}(ℤ) | C_γ = 0 }`. -/
def siegelParabolic (g : ℕ) : Subgroup (Sp2nZ g) where
  carrier := {γ | γ.1.toBlocks₂₁ = 0}
  one_mem' := by ext i j; simp [toBlocks₂₁]
  mul_mem' {γ₁ γ₂} h₁ h₂ := by
    have hmul : (γ₁ * γ₂).1.toBlocks₂₁ =
        γ₁.1.toBlocks₂₁ * γ₂.1.toBlocks₁₁ + γ₁.1.toBlocks₂₂ * γ₂.1.toBlocks₂₁ := by
      ext r s
      simp [toBlocks₂₁, toBlocks₁₁, toBlocks₂₂, Matrix.mul_apply, Fintype.sum_sum_type]
    change (γ₁ * γ₂).1.toBlocks₂₁ = 0
    rw [hmul, show γ₁.1.toBlocks₂₁ = 0 from h₁, show γ₂.1.toBlocks₂₁ = 0 from h₂,
      Matrix.zero_mul, Matrix.mul_zero, add_zero]
  inv_mem' {γ} hγ := by
    have hinv_block : (γ⁻¹).1.toBlocks₂₁ = -γ.1.toBlocks₂₁ᵀ := by
      have hcoe : (γ⁻¹).1 = (-Matrix.J (Fin g) ℤ) * γ.1ᵀ * Matrix.J (Fin g) ℤ :=
        _root_.SymplecticGroup.coe_inv γ
      have hT : γ.1ᵀ = Matrix.fromBlocks γ.1.toBlocks₁₁ᵀ γ.1.toBlocks₂₁ᵀ
          γ.1.toBlocks₁₂ᵀ γ.1.toBlocks₂₂ᵀ := by
        calc
          γ.1ᵀ = (Matrix.fromBlocks γ.1.toBlocks₁₁ γ.1.toBlocks₁₂
              γ.1.toBlocks₂₁ γ.1.toBlocks₂₂)ᵀ := by
            rw [Matrix.fromBlocks_toBlocks]
          _ = _ := Matrix.fromBlocks_transpose _ _ _ _
      rw [hcoe, hT, Matrix.J, Matrix.fromBlocks_neg, neg_zero, neg_neg]
      simp [Matrix.fromBlocks_multiply, toBlocks₂₁]
      ext i j; simp
    change (γ⁻¹).1.toBlocks₂₁ = 0
    rw [hinv_block, show γ.1.toBlocks₂₁ = 0 from hγ, Matrix.transpose_zero, neg_zero]

/-- On `P_g`, `Aᵀ D = 1` forces `det(D)^2 = 1`, hence `det(D)^(-k) = 1` for even weights `k`. -/
theorem siegelParabolic_det_sq_eq_one {g : ℕ} {p : Sp2nZ g} (hp : p ∈ siegelParabolic g) :
    (p.1.toBlocks₂₂).det ^ 2 = 1 := by
  have hAtD : (p.1.toBlocks₁₁)ᵀ * p.1.toBlocks₂₂ = 1 := by
    have hp_eq : p.1 = Matrix.fromBlocks p.1.toBlocks₁₁ p.1.toBlocks₁₂ 0 p.1.toBlocks₂₂ := by
      rw [← show p.1.toBlocks₂₁ = 0 from hp]
      exact (Matrix.fromBlocks_toBlocks p.1).symm
    have hp_symp : Matrix.fromBlocks p.1.toBlocks₁₁ p.1.toBlocks₁₂ (0 : Matrix (Fin g) (Fin g) ℤ) p.1.toBlocks₂₂ ∈
        Matrix.symplecticGroup (Fin g) ℤ := by
      rw [← hp_eq]; exact p.2
    have hb := (_root_.SymplecticGroup.fromBlocks_mem_iff).mp hp_symp
    simpa using hb.2.2
  have hdet := congrArg Matrix.det hAtD
  rw [Matrix.det_mul, Matrix.det_transpose, Matrix.det_one] at hdet
  rcases Int.mul_eq_one_iff_eq_one_or_neg_one.mp hdet with ⟨_, h⟩ | ⟨_, h⟩ <;> simp [h]

theorem siegelParabolic_even_cocycle_eq_one {g : ℕ} {k : ℤ} (hk : Even k)
    {p : Sp2nZ g} (hp : p ∈ siegelParabolic g) (τ : SiegelUpperHalfSpace g) :
    (siegelDetRotorCocycle g (sp2nZToSp2nR g p) τ) ^ (-k) = 1 := by
  obtain ⟨hA, hB, hC, hD⟩ := zBlock_eq p
  have hp0 : blockC (sp2nZToSp2nR g p) = 0 := by
    rw [hC, show p.1.toBlocks₂₁ = 0 from hp]; ext i j; simp
  have hmapD : ((Int.castRingHom ℂ).mapMatrix p.1.toBlocks₂₂) = blockD (sp2nZToSp2nR g p) := by
    rw [hD]
    ext i j
    simp [RingHom.mapMatrix_apply]
  have hdetSq : ((blockD (sp2nZToSp2nR g p)).det) ^ 2 = 1 := by
    rw [← hmapD, ← RingHom.map_det, ← map_pow, siegelParabolic_det_sq_eq_one hp, map_one]
  have hJ : siegelDetRotorCocycle g (sp2nZToSp2nR g p) τ = (blockD (sp2nZToSp2nR g p)).det := by
    change (siegelJ (sp2nZToSp2nR g p) τ).det = _
    simp [siegelJ, hp0]
  rw [hJ]
  obtain ⟨m, rfl⟩ := hk
  have hneg : -(m + m) = ((2 : ℕ) : ℤ) * (-m) := by push_cast; ring
  rw [hneg, _root_.zpow_mul, zpow_natCast, hdetSq]
  simp [_root_.one_zpow]

/-- Left coset equivalence `x ≈ y ↔ y * x⁻¹ ∈ siegelParabolic g` (`P_g \ Sp_{2g}(ℤ)`). -/
def siegelCosetSetoid (g : ℕ) : Setoid (Sp2nZ g) where
  r x y := y * x⁻¹ ∈ siegelParabolic g
  iseqv :=
    ⟨fun x => by simp [(siegelParabolic g).one_mem],
     fun h => by simpa [_root_.mul_inv_rev] using (siegelParabolic g).inv_mem h,
     fun hxy hyz => by
       have := (siegelParabolic g).mul_mem hyz hxy
       simpa [mul_assoc] using this⟩

local notation "SiegelParabolicCoset" g:arg => Quotient (siegelCosetSetoid g)

/-- Well-defined Eisenstein summand on `P_g \ Sp_{2g}(ℤ)` for even weights `k`. -/
def siegelEisensteinTerm {g : ℕ} (k : ℤ) (hk : Even k) (τ : SiegelUpperHalfSpace g) :
    SiegelParabolicCoset g → ℂ :=
  Quotient.lift (fun x : Sp2nZ g => (siegelDetRotorCocycle g (sp2nZToSp2nR g x) τ) ^ (-k))
    (fun x y hxy => by
      change y * x⁻¹ ∈ siegelParabolic g at hxy
      let p : Sp2nZ g := y * x⁻¹
      have hy : y = p * x := by simp [p, mul_assoc]
      rw [hy, map_mul, (siegelDetRotorCocycle g).map_mul, mul_zpow,
        siegelParabolic_even_cocycle_eq_one hk hxy, one_mul])

/-- Formal even-weight Siegel Eisenstein series `E_k^{(g)}(τ)`. -/
def siegelEisenstein (g : ℕ) (k : ℤ) (hk : Even k) (τ : SiegelUpperHalfSpace g) : ℂ :=
  ∑' q : SiegelParabolicCoset g, siegelEisensteinTerm k hk τ q

/-- **Siegel Eisenstein Slash-Invariance Theorem:** For any even weight `k` and any `γ ∈ Sp_{2g}(ℤ)`
where the coset series converges at `τ` and `γ • τ`, `(E_k^{(g)} ∣_k γ)(τ) = E_k^{(g)}(τ)`. -/
theorem siegelEisenstein_slash_invariant {g : ℕ} (k : ℤ) (hk : Even k) (γ : Sp2nZ g)
    (τ : SiegelUpperHalfSpace g) :
    siegelSlash g k (siegelEisenstein g k hk) (sp2nZToSp2nR g γ) τ =
      siegelEisenstein g k hk τ := by
  let rightMul : SiegelParabolicCoset g ≃ SiegelParabolicCoset g :=
    { toFun := Quotient.map (fun x => x * γ) fun x y hxy => by
        change (y * γ) * (x * γ)⁻¹ ∈ siegelParabolic g
        rw [_root_.mul_inv_rev, mul_assoc y γ, ← mul_assoc γ γ⁻¹, mul_inv_cancel, one_mul]
        exact hxy
      invFun := Quotient.map (fun x => x * γ⁻¹) fun x y hxy => by
        change (y * γ⁻¹) * (x * γ⁻¹)⁻¹ ∈ siegelParabolic g
        rw [_root_.mul_inv_rev, mul_assoc y γ⁻¹, ← mul_assoc γ⁻¹ γ⁻¹⁻¹, mul_inv_cancel, one_mul]
        exact hxy
      left_inv := fun q => Quotient.inductionOn q fun x => by simp [Quotient.map_mk, mul_assoc]
      right_inv := fun q => Quotient.inductionOn q fun x => by simp [Quotient.map_mk, mul_assoc] }
  have hterm : ∀ q : SiegelParabolicCoset g,
      (siegelDetRotorCocycle g (sp2nZToSp2nR g γ) τ) ^ (-k) *
          siegelEisensteinTerm k hk (γ • τ) q =
        siegelEisensteinTerm k hk τ (rightMul q) := by
    intro q
    refine Quotient.inductionOn q fun x => ?_
    change (siegelDetRotorCocycle g (sp2nZToSp2nR g γ) τ) ^ (-k) *
        (siegelDetRotorCocycle g (sp2nZToSp2nR g x) (sp2nZToSp2nR g γ • τ)) ^ (-k) =
      (siegelDetRotorCocycle g (sp2nZToSp2nR g (x * γ)) τ) ^ (-k)
    rw [map_mul, (siegelDetRotorCocycle g).map_mul, mul_zpow, mul_comm]
  rw [siegelSlash, ← sp2nZ_smul_eq, siegelEisenstein, siegelEisenstein,
    ← tsum_mul_left]
  rw [tsum_congr hterm]
  exact rightMul.tsum_eq (siegelEisensteinTerm k hk τ)

private def eisensteinOne {k : ℕ} (hk : 3 ≤ k) (w : SiegelUpperHalfSpace 1) : ℂ :=
  ModularForm.E hk ⟨w.val 0 0, by
    have hpos := (Matrix.posDef_iff_dotProduct_mulVec.mp w.imPosDef).2 (x := ![(1 : ℝ)]) (by simp)
    simpa [dotProduct, Matrix.mulVec] using hpos⟩

/-- Rank-1 link to Mathlib's Eisenstein series `E k`: satisfies `siegelSlash 1 (k : ℤ)` invariance. -/
theorem mathlib_eisenstein_uhp_slash_invariant {k : ℕ} (hk : 3 ≤ k) (γ : SL(2, ℤ)) (τ : ℍ) :
    siegelSlash 1 (k : ℤ) (eisensteinOne hk)
      (sl2RToSp2R (InfoGeometry.Algebraic.sl2zToSL2R γ))
      (uhpToSiegelOne τ) = eisensteinOne hk (uhpToSiegelOne τ) := by
  rw [siegelSlash_one_eq_uhp]
  have hE : (ModularForm.E hk : ℍ → ℂ) ∣[(k : ℤ)] γ = (ModularForm.E hk : ℍ → ℂ) := by
    rw [ModularForm.SL_slash]
    exact (ModularForm.E hk).slash_action_eq' (γ : GL (Fin 2) ℝ) ⟨γ, rfl⟩
  have hval := congrFun hE τ
  rw [ModularForm.SL_slash_apply] at hval
  have hE_eq : ∀ w : ℍ, eisensteinOne hk (uhpToSiegelOne w) = ModularForm.E hk w := fun _ => rfl
  rw [hE_eq, hE_eq]
  have hsm : InfoGeometry.Algebraic.sl2zToSL2R γ • τ = γ • τ := rfl
  rw [hsm]
  simpa [InfoGeometry.Algebraic.sl2zToSL2R, UpperHalfPlane.denom, _root_.zpow_neg,
    zpow_natCast, mul_comm] using hval

/-! ## 5. Explicit Typed `BUCKET 3` Boundaries -/

/-- Explicit `BUCKET 3` boundary: genus-`g ≥ 2` Braun–Maass convergence of the Siegel Eisenstein
series over `P_g \ Sp_{2g}(ℤ)` for `k > g + 1`. -/
def SiegelBraunMaassConvergenceBoundary (g weightGtGenusPlusOne : ℕ)
    (summableOverCosets : Prop) : Prop :=
  g + 1 < weightGtGenusPlusOne ∧ summableOverCosets

/-- Explicit `BUCKET 3` boundary: general non-diagonal multivariate `g`-dimensional Poisson
summation proving `Θ_g(-τ⁻¹) = det(-i τ)^{1/2} Θ_g(τ)` for arbitrary `τ : SiegelUpperHalfSpace g`. -/
def SiegelMultivariatePoissonBoundary (_g : ℕ) (poissonTransformationLaw : Prop) : Prop :=
  poissonTransformationLaw

end InfoGeometry.Modular.SiegelModularFormsBridge

end noncomputable section
