/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import InfoGeometry.Canonical.CliffordTowerSpectralPermanenceSkeletonBridge
import Mathlib.Analysis.Normed.Algebra.Exponential
import Mathlib.Analysis.CStarAlgebra.Spectrum
import Mathlib.Tactic

/-!
# Full Non-Normal Spectral Permanence, Resolvent Transport, Modular Flow & KMS Condition on the C⋆ Tower

Extends `CliffordTowerSpectralPermanenceSkeletonBridge` using native Mathlib `v4.36.0` `CStarAlgebra`,
`CFC`, and `NormedSpace.exp` theory:

1. **Full Non-Normal Invertibility, Spectral Permanence & Resolvent Transport**:
   Proves `cstarConcreteMap_isUnit_iff : IsUnit (cstarConcreteMap hij a) ↔ IsUnit a`, full
   non-normal complex spectral permanence `spectrum ℂ (cstarConcreteMap hij a) = spectrum ℂ a`,
   and resolvent intertwining `cstarConcreteMap hij (resolvent a z) = resolvent (cstarConcreteMap hij a) z`.
2. **Unitary Modular Automorphism Flow $\sigma_t^\Delta(X) = e^{itH} X e^{-itH}$**:
   Defines the modular Hamiltonian `H := -CFC.log Δ` and
   `modularUnitary Δ t := NormedSpace.exp ((Complex.I * t) • H)` and
   `modularFlow Δ t X := modularUnitary Δ t * X * modularUnitary Δ (-t)`, proves the one-parameter
   unitary group laws, `⋆`-automorphism laws for strictly positive `Δ`, spectral invariance
   `spectrum ℂ (modularFlow Δ t X) = spectrum ℂ X`, and exact commuting with `cstarConcreteMap hij`.
3. **Finite-Stage Gibbs Weight & Exact KMS Boundary Condition**:
   Proves tower invariance of `gibbsWeight n ρ X := (cstarMatrixTraceState n).functional (ρ * X)`,
   the exact finite-stage KMS identity
   $$\omega_\rho\bigl(X \cdot \sigma_{+i}^\rho(Y)\bigr) = \omega_\rho(Y \cdot X)$$
   for `modularImagTwist ρ Y := ρ * Y * Ring.inverse ρ`, consistent with `H = -log ρ`.
-/

noncomputable section

open scoped ComplexOrder BigOperators ContinuousFunctionalCalculus Kronecker

namespace InfoGeometry.Canonical.CStarTowerModularFlowKMSBridge

open InfoGeometry.Canonical.CuntzMatrixTraceTower
open InfoGeometry.Canonical.CuntzMatrixTowerInstantiation
open InfoGeometry.Canonical.CuntzMatrixFiniteTraceFaithfulness
open InfoGeometry.Canonical.CantorBernoulliCStarMatrixTraceState
open InfoGeometry.Canonical.CStarMatrixTowerIsometry
open InfoGeometry.Canonical.CliffordTowerSpectralPermanenceSkeletonBridge

/-! ## Section 1: Non-Normal Invertibility, Complex Spectrum & Resolvent Transport -/

section NonNormalSpectralPermanence

local instance cstarStageRealCFC (n : ℕ) :
    ContinuousFunctionalCalculus ℝ (CStarMatrixStage n) IsSelfAdjoint :=
  IsSelfAdjoint.instContinuousFunctionalCalculus

local instance cstarStageNonnegSpectrum (n : ℕ) :
    NonnegSpectrumClass ℝ (CStarMatrixStage n) :=
  CStarAlgebra.instNonnegSpectrumClass

/-- Faithful C⋆-matrix tower embeddings both preserve and reflect invertibility (`IsUnit`) for
arbitrary (not necessarily normal) matrices. -/
theorem cstarConcreteMap_isUnit_iff {i j : ℕ} (hij : i ≤ j) (a : CStarMatrixStage i) :
    IsUnit (cstarConcreteMap hij a) ↔ IsUnit a := by
  constructor
  · intro h
    have hsm : IsUnit (cstarConcreteMap hij (star a * a)) := by
      rw [map_mul, map_star]
      exact h.star.mul h
    have h0j : (0 : ℝ) ∉ spectrum ℝ (cstarConcreteMap hij (star a * a)) :=
      spectrum.zero_notMem ℝ hsm
    rw [cstarConcreteMap_spectrum_real_eq hij (IsSelfAdjoint.star_mul_self a)] at h0j
    have hsm_i : IsUnit (star a * a) := spectrum.isUnit_of_zero_notMem ℝ h0j
    let e : CStarMatrixStage i ≃⋆ₐ[ℂ] Matrix (Fin (2 ^ i)) (Fin (2 ^ i)) ℂ :=
      CStarMatrix.ofMatrixStarAlgEquiv.symm
    have he_sm : IsUnit (e (star a) * e a) := by
      rw [← map_mul]
      exact hsm_i.map e.toMonoidHom
    have hdet_mul : IsUnit (Matrix.det (e (star a)) * Matrix.det (e a)) := by
      rw [← Matrix.det_mul]
      exact (Matrix.isUnit_iff_isUnit_det _).mp he_sm
    have hdet_a : IsUnit (Matrix.det (e a)) := isUnit_of_mul_isUnit_right hdet_mul
    have he_a : IsUnit (e a) := (Matrix.isUnit_iff_isUnit_det _).mpr hdet_a
    rw [← e.symm_apply_apply a]
    exact he_a.map e.symm.toMonoidHom
  · intro h
    exact h.map (cstarConcreteMap hij).toMonoidHom

/-- **Full Non-Normal Spectral Permanence:** Every C⋆-matrix tower embedding `cstarConcreteMap`
preserves the complex spectrum of arbitrary elements `a : CStarMatrixStage i`. -/
theorem cstarConcreteMap_spectrum_complex_eq {i j : ℕ} (hij : i ≤ j) (a : CStarMatrixStage i) :
    spectrum ℂ (cstarConcreteMap hij a) = spectrum ℂ a := by
  ext z
  rw [spectrum.mem_iff, spectrum.mem_iff]
  have hsub : algebraMap ℂ (CStarMatrixStage j) z - cstarConcreteMap hij a =
      cstarConcreteMap hij (algebraMap ℂ (CStarMatrixStage i) z - a) := by
    rw [map_sub, ← (cstarConcreteMap hij).commutes]
    rfl
  rw [hsub, cstarConcreteMap_isUnit_iff hij]

/-- Resolvent intertwining: `cstarConcreteMap` commutes with `resolvent · z` for all `z : ℂ`. -/
theorem cstarConcreteMap_resolvent {i j : ℕ} (hij : i ≤ j)
    (a : CStarMatrixStage i) (z : ℂ) :
    cstarConcreteMap hij (resolvent a z) = resolvent (cstarConcreteMap hij a) z := by
  dsimp [resolvent]
  have hsub : algebraMap ℂ (CStarMatrixStage j) z - cstarConcreteMap hij a =
      cstarConcreteMap hij (algebraMap ℂ (CStarMatrixStage i) z - a) := by
    rw [map_sub, ← (cstarConcreteMap hij).commutes]
    rfl
  rw [hsub]
  by_cases hu : IsUnit (algebraMap ℂ (CStarMatrixStage i) z - a)
  · obtain ⟨u, hu_eq⟩ := hu
    have hu' : cstarConcreteMap hij ↑u =
        ↑(Units.map (cstarConcreteMap hij).toMonoidHom u) := rfl
    rw [← hu_eq, Ring.inverse_unit u, hu', Ring.inverse_unit]
    exact (Units.coe_map_inv (cstarConcreteMap hij).toMonoidHom u).symm
  · have hu' : ¬ IsUnit (cstarConcreteMap hij (algebraMap ℂ (CStarMatrixStage i) z - a)) := by
      rwa [cstarConcreteMap_isUnit_iff hij]
    rw [Ring.inverse_non_unit _ hu, Ring.inverse_non_unit _ hu', map_zero]

/-- Relative-pencil determinant of a finite complex matrix stage. The spectral parameter remains explicit. -/
def relativePencilDet (n : ℕ) (z : ℂ) (A : MatrixStage n) : ℂ :=
  Matrix.det (z • (1 : MatrixStage n) - A)

/-- The noncommutative tensor embedding doubles algebraic multiplicities in the relative pencil. -/
theorem concreteStep_relativePencilDet_sq (n : ℕ) (z : ℂ) (A : MatrixStage n) :
    relativePencilDet (n + 1) z (concreteStep n A) =
      (relativePencilDet n z A) ^ 2 := by
  have hsub : z • (1 : MatrixStage (n + 1)) - concreteStep n A =
      concreteStep n (z • (1 : MatrixStage n) - A) := by
    simp only [map_sub, map_smul, map_one]
  rw [relativePencilDet, relativePencilDet, hsub]
  change Matrix.det
      ((Matrix.reindexAlgEquiv ℂ ℂ (stageIndexEquiv n))
        ((z • (1 : MatrixStage n) - A) ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ))) = _
  change Matrix.det
      (Matrix.reindex (stageIndexEquiv n) (stageIndexEquiv n)
        ((z • (1 : MatrixStage n) - A) ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ))) = _
  rw [Matrix.det_reindex_self, Matrix.det_kronecker]
  simp

/-- Relative-pencil determinant transport through `i ≤ j` tensor refinements: each eigenvalue multiplicity is repeated by the matrix-size ratio. -/
theorem concreteMap_relativePencilDet {i j : ℕ} (hij : i ≤ j) (z : ℂ)
    (A : MatrixStage i) :
    relativePencilDet j z (concreteMap hij A) =
      (relativePencilDet i z A) ^ (2 ^ (j - i)) := by
  induction hij with
  | refl =>
      simp [relativePencilDet, concreteMap_id]
  | @step j hij ih =>
      change relativePencilDet j.succ z
        (map concreteStep (Nat.le.step hij) A) = _
      rw [map_succ concreteStep hij]
      change relativePencilDet j.succ z
        (concreteStep j (map concreteStep hij A)) = _
      rw [concreteStep_relativePencilDet_sq]
      change (relativePencilDet j z (concreteMap hij A)) ^ 2 = _
      rw [ih]
      rw [← pow_mul, Nat.succ_sub hij, pow_succ]

end NonNormalSpectralPermanence

/-! ## Section 2: Unitary Modular Automorphism Flow & Tower Intertwining -/

section ModularFlow

/-- Modular Hamiltonian `H = -log Δ` for a strictly positive finite-stage operator. -/
def modularHamiltonian {A : Type*} [CStarAlgebra A]
    [ContinuousFunctionalCalculus ℝ A IsSelfAdjoint] (Δ : A) : A :=
  -CFC.log Δ

/-- Unitary flow operator `exp(i t H)` for the convention `H = -log Δ`. -/
def modularUnitary {A : Type*} [CStarAlgebra A]
    [ContinuousFunctionalCalculus ℝ A IsSelfAdjoint]
    (Δ : A) (t : ℝ) : A :=
  NormedSpace.exp ((Complex.I * (t : ℂ)) • modularHamiltonian Δ)

/-- Modular automorphism flow `σ_t^Δ(X) = exp(i t H) * X * exp(-i t H)` for
`H = -CFC.log Δ`. -/
def modularFlow {A : Type*} [CStarAlgebra A]
    [ContinuousFunctionalCalculus ℝ A IsSelfAdjoint]
    (Δ : A) (t : ℝ) (X : A) : A :=
  modularUnitary Δ t * X * modularUnitary Δ (-t)

@[simp]
theorem modularUnitary_zero {A : Type*} [CStarAlgebra A]
    [ContinuousFunctionalCalculus ℝ A IsSelfAdjoint] (Δ : A) :
    modularUnitary Δ 0 = 1 := by
  simp [modularUnitary, NormedSpace.exp_zero]

theorem modularUnitary_add {A : Type*} [CStarAlgebra A]
    [ContinuousFunctionalCalculus ℝ A IsSelfAdjoint] (Δ : A) (s t : ℝ) :
    modularUnitary Δ (s + t) = modularUnitary Δ s * modularUnitary Δ t := by
  dsimp [modularUnitary, modularHamiltonian]
  have hcomm : Commute ((Complex.I * (s : ℂ)) • (-CFC.log Δ))
      ((Complex.I * (t : ℂ)) • (-CFC.log Δ)) :=
    (Commute.refl (-CFC.log Δ)).smul_left _ |>.smul_right _
  have hadd : ((Complex.I * ((s + t : ℝ) : ℂ)) • (-CFC.log Δ)) =
      ((Complex.I * (s : ℂ)) • (-CFC.log Δ)) + ((Complex.I * (t : ℂ)) • (-CFC.log Δ)) := by
    push_cast
    rw [mul_add, add_smul]
  rw [hadd]
  exact NormedSpace.exp_add_of_commute_of_mem_ball (𝕂 := ℂ) hcomm
    ((NormedSpace.expSeries_radius_eq_top ℂ A).symm ▸ edist_lt_top _ _)
    ((NormedSpace.expSeries_radius_eq_top ℂ A).symm ▸ edist_lt_top _ _)

@[simp]
theorem modularUnitary_mul_neg {A : Type*} [CStarAlgebra A]
    [ContinuousFunctionalCalculus ℝ A IsSelfAdjoint] (Δ : A) (t : ℝ) :
    modularUnitary Δ t * modularUnitary Δ (-t) = 1 := by
  rw [← modularUnitary_add, add_neg_cancel, modularUnitary_zero]

@[simp]
theorem modularUnitary_neg_mul {A : Type*} [CStarAlgebra A]
    [ContinuousFunctionalCalculus ℝ A IsSelfAdjoint] (Δ : A) (t : ℝ) :
    modularUnitary Δ (-t) * modularUnitary Δ t = 1 := by
  rw [← modularUnitary_add, neg_add_cancel, modularUnitary_zero]

/-- Explicit unit witness for `modularUnitary Δ t` with inverse `modularUnitary Δ (-t)`. -/
def modularUnit {A : Type*} [CStarAlgebra A]
    [ContinuousFunctionalCalculus ℝ A IsSelfAdjoint] (Δ : A) (t : ℝ) : Aˣ where
  val := modularUnitary Δ t
  inv := modularUnitary Δ (-t)
  val_inv := modularUnitary_mul_neg Δ t
  inv_val := modularUnitary_neg_mul Δ t

theorem modularUnitary_isUnit {A : Type*} [CStarAlgebra A]
    [ContinuousFunctionalCalculus ℝ A IsSelfAdjoint] (Δ : A) (t : ℝ) :
    IsUnit (modularUnitary Δ t) :=
  ⟨modularUnit Δ t, rfl⟩

theorem modularUnitary_star {A : Type*} [CStarAlgebra A]
    [ContinuousFunctionalCalculus ℝ A IsSelfAdjoint]
    (Δ : A) (t : ℝ) :
    star (modularUnitary Δ t) = modularUnitary Δ (-t) := by
  dsimp [modularUnitary, modularHamiltonian]
  rw [NormedSpace.star_exp]
  have hlog : IsSelfAdjoint (CFC.log Δ) := by
    dsimp [CFC.log]
    exact cfc_predicate Real.log Δ
  have hH : IsSelfAdjoint (-CFC.log Δ) := hlog.neg
  rw [star_smul, hH.star_eq, star_mul', Complex.star_def, Complex.conj_I,
    Complex.conj_ofReal]
  have hscalar : (-Complex.I * (t : ℂ)) = Complex.I * ((-t : ℝ) : ℂ) := by
    push_cast
    ring
  rw [hscalar]

@[simp]
theorem modularFlow_zero {A : Type*} [CStarAlgebra A]
    [ContinuousFunctionalCalculus ℝ A IsSelfAdjoint] (Δ X : A) :
    modularFlow Δ 0 X = X := by
  simp [modularFlow]

theorem modularFlow_add {A : Type*} [CStarAlgebra A]
    [ContinuousFunctionalCalculus ℝ A IsSelfAdjoint] (Δ X : A) (s t : ℝ) :
    modularFlow Δ (s + t) X = modularFlow Δ s (modularFlow Δ t X) := by
  dsimp [modularFlow]
  rw [modularUnitary_add, neg_add, add_comm (-s) (-t), modularUnitary_add]
  simp only [mul_assoc]

theorem modularFlow_mul {A : Type*} [CStarAlgebra A]
    [ContinuousFunctionalCalculus ℝ A IsSelfAdjoint] (Δ X Y : A) (t : ℝ) :
    modularFlow Δ t (X * Y) = modularFlow Δ t X * modularFlow Δ t Y := by
  dsimp [modularFlow]
  calc
    modularUnitary Δ t * (X * Y) * modularUnitary Δ (-t) =
        modularUnitary Δ t * X * (modularUnitary Δ (-t) * modularUnitary Δ t) *
          Y * modularUnitary Δ (-t) := by
      rw [modularUnitary_neg_mul, mul_one]
      simp only [mul_assoc]
    _ = (modularUnitary Δ t * X * modularUnitary Δ (-t)) *
          (modularUnitary Δ t * Y * modularUnitary Δ (-t)) := by
      simp only [mul_assoc]

@[simp]
theorem modularFlow_one {A : Type*} [CStarAlgebra A]
    [ContinuousFunctionalCalculus ℝ A IsSelfAdjoint] (Δ : A) (t : ℝ) :
    modularFlow Δ t 1 = 1 := by
  dsimp [modularFlow]
  rw [mul_one, modularUnitary_mul_neg]

theorem modularFlow_star {A : Type*} [CStarAlgebra A]
    [ContinuousFunctionalCalculus ℝ A IsSelfAdjoint] (Δ X : A) (t : ℝ) :
    modularFlow Δ t (star X) = star (modularFlow Δ t X) := by
  dsimp [modularFlow]
  rw [star_mul, star_mul, modularUnitary_star, modularUnitary_star, neg_neg, mul_assoc]

/-- The unitary modular flow preserves the entire complex spectrum at every time `t : ℝ`. -/
theorem modularFlow_spectrum_complex_eq {A : Type*} [CStarAlgebra A]
    [ContinuousFunctionalCalculus ℝ A IsSelfAdjoint] (Δ X : A) (t : ℝ) :
    spectrum ℂ (modularFlow Δ t X) = spectrum ℂ X := by
  change spectrum ℂ ((modularUnit Δ t : A) * X * ↑(modularUnit Δ t)⁻¹) = spectrum ℂ X
  exact spectrum.units_conjugate

section TowerIntertwining

local instance cstarStageRealCFC' (n : ℕ) :
    ContinuousFunctionalCalculus ℝ (CStarMatrixStage n) IsSelfAdjoint :=
  IsSelfAdjoint.instContinuousFunctionalCalculus

local instance cstarStageNonnegSpectrum' (n : ℕ) :
    NonnegSpectrumClass ℝ (CStarMatrixStage n) :=
  CStarAlgebra.instNonnegSpectrumClass

/-- Tower embeddings commute with the unitary modular group `modularUnitary Δ t`. -/
theorem cstarConcreteMap_modularUnitary {i j : ℕ} (hij : i ≤ j)
    {Δ : CStarMatrixStage i} (hΔ : IsStrictlyPositive Δ) (t : ℝ) :
    cstarConcreteMap hij (modularUnitary Δ t) = modularUnitary (cstarConcreteMap hij Δ) t := by
  dsimp [modularUnitary, modularHamiltonian]
  have hcont : Continuous (cstarConcreteMap hij) := (cstarConcreteMap_isometry hij).continuous
  rw [NormedSpace.map_exp_of_mem_ball (𝕂 := ℂ) (cstarConcreteMap hij) hcont _
    ((NormedSpace.expSeries_radius_eq_top ℂ (CStarMatrixStage i)).symm ▸ edist_lt_top _ _)]
  rw [map_smul, map_neg, cstarConcreteMap_cfc_log hij hΔ]

/-- Tower embeddings strictly intertwine the modular automorphism flow `σ_t^Δ`. -/
theorem cstarConcreteMap_modularFlow {i j : ℕ} (hij : i ≤ j)
    {Δ : CStarMatrixStage i} (hΔ : IsStrictlyPositive Δ) (t : ℝ) (X : CStarMatrixStage i) :
    cstarConcreteMap hij (modularFlow Δ t X) =
      modularFlow (cstarConcreteMap hij Δ) t (cstarConcreteMap hij X) := by
  dsimp [modularFlow]
  rw [map_mul, map_mul, cstarConcreteMap_modularUnitary hij hΔ t,
    cstarConcreteMap_modularUnitary hij hΔ (-t)]

/-- Simultaneous time-evolution and tensor-tower spectral invariance under `modularFlow` and
`cstarConcreteMap`. -/
theorem cstarConcreteMap_modularFlow_spectrum_complex_eq {i j : ℕ} (hij : i ≤ j)
    (Δ X : CStarMatrixStage i) (t : ℝ) :
    spectrum ℂ (cstarConcreteMap hij (modularFlow Δ t X)) = spectrum ℂ X := by
  rw [cstarConcreteMap_spectrum_complex_eq hij, modularFlow_spectrum_complex_eq]

end TowerIntertwining

end ModularFlow

/-! ## Section 3: Finite-Stage Gibbs Weight & Exact KMS Boundary Condition -/

section FiniteStageKMS

/-- Finite-stage unnormalized-density Gibbs weight `ω_ρ(X) := τ_n(ρ * X)`. -/
def gibbsWeight (n : ℕ) (ρ X : CStarMatrixStage n) : ℂ :=
  (cstarMatrixTraceState n).functional (ρ * X)

/-- Imaginary-time modular twist `σ_{+i}^ρ(Y) := ρ * Y * ρ⁻¹` for `H = -log ρ`. -/
def modularImagTwist (n : ℕ) (ρ Y : CStarMatrixStage n) : CStarMatrixStage n :=
  ρ * Y * Ring.inverse ρ

/-- The Gibbs weight `ω_ρ(X)` is strictly invariant under tensor-tower refinement `cstarConcreteMap`. -/
theorem gibbsWeight_tower_invariant {i j : ℕ} (hij : i ≤ j)
    (ρ X : CStarMatrixStage i) :
    gibbsWeight j (cstarConcreteMap hij ρ) (cstarConcreteMap hij X) = gibbsWeight i ρ X := by
  dsimp [gibbsWeight]
  rw [← map_mul, cstarMatrixTraceState_transition_general hij]

/-- Tower embeddings intertwine the imaginary-time modular twist `σ_{+i}^ρ` for invertible `ρ`. -/
theorem cstarConcreteMap_modularImagTwist {i j : ℕ} (hij : i ≤ j)
    {ρ : CStarMatrixStage i} (hρ : IsUnit ρ) (Y : CStarMatrixStage i) :
    cstarConcreteMap hij (modularImagTwist i ρ Y) =
      modularImagTwist j (cstarConcreteMap hij ρ) (cstarConcreteMap hij Y) := by
  obtain ⟨u, rfl⟩ := hρ
  dsimp [modularImagTwist]
  have hu' : cstarConcreteMap hij ↑u =
      ↑(Units.map (cstarConcreteMap hij).toMonoidHom u) := rfl
  rw [map_mul, map_mul, Ring.inverse_unit u, hu', Ring.inverse_unit]
  have h_inv : cstarConcreteMap hij ↑u⁻¹ =
      ↑(Units.map (cstarConcreteMap hij).toMonoidHom u)⁻¹ :=
    (Units.coe_map_inv (cstarConcreteMap hij).toMonoidHom u).symm
  rw [h_inv]

/-- **Theorem (Finite-Stage KMS Boundary Condition):**
For any invertible density/modular operator `ρ : CStarMatrixStage n` and any observables `X, Y`,
$$\omega_\rho\bigl(X \cdot \sigma_{+i}^\rho(Y)\bigr) = \omega_\rho(Y \cdot X),$$
where `H = -log ρ` and `σ_t(Y) = exp(i t H) Y exp(-i t H)`. -/
theorem gibbsWeight_kms_boundary (n : ℕ) {ρ : CStarMatrixStage n} (hρ : IsUnit ρ)
    (X Y : CStarMatrixStage n) :
    gibbsWeight n ρ (X * modularImagTwist n ρ Y) = gibbsWeight n ρ (Y * X) := by
  dsimp [gibbsWeight, modularImagTwist]
  simp only [cstarMatrixTraceState, cstarMatrixPositiveTraceFunctional_apply, matrixTraceState_apply]
  let e : CStarMatrixStage n ≃⋆ₐ[ℂ] MatrixStage n := CStarMatrix.ofMatrixStarAlgEquiv.symm
  change (1 / (2 ^ n : ℂ)) * Matrix.trace (e (ρ * (X * (ρ * Y * Ring.inverse ρ)))) =
    (1 / (2 ^ n : ℂ)) * Matrix.trace (e (ρ * (Y * X)))
  have hunit' : e (Ring.inverse ρ) * e ρ = 1 := by
    rw [← map_mul, Ring.inverse_mul_cancel _ hρ, map_one]
  have h_eq : e (ρ * (X * (ρ * Y * Ring.inverse ρ))) =
      (e ρ * e X * e ρ) * (e Y * e (Ring.inverse ρ)) := by
    simp only [map_mul, mul_assoc]
  have h_eq2 : e (ρ * (Y * X)) = e ρ * (e Y * e X) := by
    simp only [map_mul]
  rw [h_eq, h_eq2, Matrix.trace_mul_comm]
  have hsimp : e Y * e (Ring.inverse ρ) * (e ρ * e X * e ρ) =
      e Y * (e (Ring.inverse ρ) * e ρ) * e X * e ρ := by
    simp only [mul_assoc]
  rw [hsimp, hunit', mul_one]
  congr 1
  rw [Matrix.trace_mul_comm]

end FiniteStageKMS

/-! ## Section 4: Master Synthesis -/

section MasterSynthesis

local instance cstarStageRealCFC'' (n : ℕ) :
    ContinuousFunctionalCalculus ℝ (CStarMatrixStage n) IsSelfAdjoint :=
  IsSelfAdjoint.instContinuousFunctionalCalculus

local instance cstarStageNonnegSpectrum'' (n : ℕ) :
    NonnegSpectrumClass ℝ (CStarMatrixStage n) :=
  CStarAlgebra.instNonnegSpectrumClass

/-- Combines full non-normal complex spectral permanence, resolvent intertwining, modular unitary
flow tower intertwining and spectral invariance, finite-stage KMS boundary condition, Gibbs tower
invariance, and the carrier-matched noncommutativity witness on `CStarMatrixStage 1`. -/
theorem cstar_tower_modular_flow_kms_synthesis
    {i j : ℕ} (hij : i ≤ j) (a X Y : CStarMatrixStage i) (z : ℂ) (t : ℝ)
    {Δ ρ : CStarMatrixStage i} (hΔ : IsStrictlyPositive Δ) (hρ : IsUnit ρ) :
    (spectrum ℂ (cstarConcreteMap hij a) = spectrum ℂ a) ∧
    (cstarConcreteMap hij (resolvent a z) = resolvent (cstarConcreteMap hij a) z) ∧
    (cstarConcreteMap hij (modularFlow Δ t X) =
      modularFlow (cstarConcreteMap hij Δ) t (cstarConcreteMap hij X)) ∧
    (spectrum ℂ (cstarConcreteMap hij (modularFlow Δ t X)) = spectrum ℂ X) ∧
    (gibbsWeight i ρ (X * modularImagTwist i ρ Y) = gibbsWeight i ρ (Y * X)) ∧
    (gibbsWeight j (cstarConcreteMap hij ρ) (cstarConcreteMap hij X) = gibbsWeight i ρ X) ∧
    (∃ Z₁ Z₂ : CStarMatrixStage 1, Z₁ * Z₂ ≠ Z₂ * Z₁) :=
  ⟨cstarConcreteMap_spectrum_complex_eq hij a,
    cstarConcreteMap_resolvent hij a z,
    cstarConcreteMap_modularFlow hij hΔ t X,
    cstarConcreteMap_modularFlow_spectrum_complex_eq hij Δ X t,
    gibbsWeight_kms_boundary i hρ X Y,
    gibbsWeight_tower_invariant hij ρ X,
    cstarMatrixStage_one_noncommutative⟩

end MasterSynthesis

end InfoGeometry.Canonical.CStarTowerModularFlowKMSBridge
