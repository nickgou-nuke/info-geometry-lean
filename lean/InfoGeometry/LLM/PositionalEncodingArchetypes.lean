/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import InfoGeometry.LLM.PositionalEncodingRepresentation
import InfoGeometry.LLM.PositionalEncodingClassification
import InfoGeometry.PositionalEncodingGroupTheory
import InfoGeometry.Canonical.HypercomplexOneParameterFlows
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Tactic

/-!
# Positional Encoding Archetypes: Matrix Realization and Spectral Classification

This module bridges `InfoGeometry.PositionalEncodingGroupTheory` (`EncMatrix d` and
`TranslationInvariantEncoding d`) with `InfoGeometry.LLM.PositionalEncodingRepresentation`
and `InfoGeometry.LLM.PositionalEncodingClassification`, closing the concrete matrix
pipeline and spectral archetype derivations:

1. **Continuous-time `EncMatrix d` pairing, invertibility, and canonical flow bridge**:
   `q̃(t) = F(t) q(t)`, `k̃(s) = G(s) k(s)`, `F(t)ᵀ G(t) = 1`, `F(t)ᵀ = G(t)⁻¹`,
   `A(-t) = (A t)⁻¹`, and canonical maps to `TranslationCovariantModifiers (EncMatrix d)`
   and `RealOneParameterFlow (EncMatrix d)`.
2. **Matrix one-parameter group ODE & exponential characterization**:
   Direct characterization on `A : ℝ → EncMatrix d` satisfying `A 0 = 1`,
   `A (s + t) = A s * A t`, and `HasDerivAt A X 0`, yielding `A'(s) = A(s) X = X A(s)`
   and `A s = NormedSpace.exp (s • X)` via transport to `(Fin d → ℝ) →L[ℝ] (Fin d → ℝ)`.
3. **Eigenvector action and 1D real scalar eigenvalue modes (`x > 0`, `x = 0`, `x < 0`)**:
   Exponential action on eigenvectors, exact `1 × 1` matrix exponential `exp (t • !![x])`,
   concrete `scalarEncoding1D x`, and the growth/constant/decay trichotomy.
4. **2D complex-conjugate eigenvalue pair (`a ± b i`)**:
   Complex eigenvalues `a ± b i` of `realComplexBlock a b` with dichotomy, commuting
   `a I + b rotGen2` factorization `exp (t • realComplexBlock a b) = (e^{a t} I) * rot2 (b t)`,
   concrete `realComplexEncoding2D a b`, and norm-preservation vs. radial scaling.
-/

set_option autoImplicit false

noncomputable section

namespace InfoGeometry.LLM.PositionalEncodingArchetypes

open Matrix NormedSpace Multiplicative
open InfoGeometry.PositionalEncodingGroupTheory
open InfoGeometry.LLM.PositionalEncodingRepresentation
open InfoGeometry.LLM.PositionalEncodingClassification
open InfoGeometry.Canonical.HypercomplexOneParameterFlows

/-! ## 1. Continuous-time `EncMatrix d` setup, invertibility, and flow bridge -/

section ConcreteMatrixEncoding

/-- Continuous-time query/key encoding pairs through the relative matrix `enc.A (t - s)`. -/
theorem continuousTime_attentionScore_eq_relative {d : ℕ}
    (enc : TranslationInvariantEncoding d) (q k : ℝ → (Fin d → ℝ)) (t s : ℝ) :
    attentionScore ((enc.F t) *ᵥ q t) ((enc.G s) *ᵥ k s) =
      attentionScore (q t) ((enc.A (t - s)) *ᵥ k s) :=
  transformed_attentionScore_depends_only_on_difference
    enc.F enc.G enc.A enc.h_translation_invariance t s (q t) (k s)

/-- Equal-time pairing normalization: `F(t)ᵀ * G(t) = 1`. -/
theorem encoding_transpose_mul_self {d : ℕ}
    (enc : TranslationInvariantEncoding d) (t : ℝ) :
    (enc.F t)ᵀ * enc.G t = 1 := by
  simpa [sub_self, enc.h_A_zero] using enc.h_translation_invariance t t

/-- Commuted equal-time normalization on square matrices: `G(t) * F(t)ᵀ = 1`. -/
theorem encoding_self_mul_transpose {d : ℕ}
    (enc : TranslationInvariantEncoding d) (t : ℝ) :
    enc.G t * (enc.F t)ᵀ = 1 :=
  mul_eq_one_comm.mp (encoding_transpose_mul_self enc t)

/-- The key modifier `G(t)` is a matrix unit at every time `t`. -/
theorem encoding_isUnit_keyFactor {d : ℕ}
    (enc : TranslationInvariantEncoding d) (t : ℝ) :
    IsUnit (enc.G t) :=
  ⟨⟨enc.G t, (enc.F t)ᵀ, encoding_self_mul_transpose enc t,
    encoding_transpose_mul_self enc t⟩, rfl⟩

/-- The transposed query modifier `F(t)ᵀ` is a matrix unit at every time `t`. -/
theorem encoding_isUnit_queryTranspose {d : ℕ}
    (enc : TranslationInvariantEncoding d) (t : ℝ) :
    IsUnit (enc.F t)ᵀ :=
  ⟨⟨(enc.F t)ᵀ, enc.G t, encoding_transpose_mul_self enc t,
    encoding_self_mul_transpose enc t⟩, rfl⟩

/-- Zero-normalization forces `F(t)ᵀ = G(t)⁻¹`. -/
theorem encoding_queryTranspose_eq_inv_keyFactor {d : ℕ}
    (enc : TranslationInvariantEncoding d) (t : ℝ) :
    (enc.F t)ᵀ = (enc.G t)⁻¹ :=
  (Matrix.inv_eq_left_inv (encoding_transpose_mul_self enc t)).symm

/-- Equivalently, `G(t) = (F(t)ᵀ)⁻¹`. -/
theorem encoding_keyFactor_eq_inv_queryTranspose {d : ℕ}
    (enc : TranslationInvariantEncoding d) (t : ℝ) :
    enc.G t = ((enc.F t)ᵀ)⁻¹ :=
  (Matrix.inv_eq_right_inv (encoding_transpose_mul_self enc t)).symm

/-- Transposing gives `F(t) = (G(t)⁻¹)ᵀ`. -/
theorem encoding_queryFactor_eq_inv_keyFactor_transpose {d : ℕ}
    (enc : TranslationInvariantEncoding d) (t : ℝ) :
    enc.F t = ((enc.G t)⁻¹)ᵀ := by
  rw [← encoding_queryTranspose_eq_inv_keyFactor enc t, Matrix.transpose_transpose]

/-- Relative operators at opposite times are two-sided inverses. -/
theorem encoding_relative_neg_mul {d : ℕ}
    (enc : TranslationInvariantEncoding d) (t : ℝ) :
    enc.A t * enc.A (-t) = 1 ∧ enc.A (-t) * enc.A t = 1 := by
  have hgrp := translation_invariance_implies_one_parameter_group enc
  constructor
  · simpa [add_neg_cancel, enc.h_A_zero] using hgrp t (-t)
  · simpa [neg_add_cancel, enc.h_A_zero] using hgrp (-t) t

/-- Time reversal inverts the relative operator: `A(-t) = (A t)⁻¹`. -/
theorem encoding_relative_neg_eq_inv {d : ℕ}
    (enc : TranslationInvariantEncoding d) (t : ℝ) :
    enc.A (-t) = (enc.A t)⁻¹ :=
  (Matrix.inv_eq_right_inv (encoding_relative_neg_mul enc t).1).symm

/-- Canonical bridge from `TranslationInvariantEncoding d` to `TranslationCovariantModifiers`. -/
def toTranslationCovariantModifiers {d : ℕ}
    (enc : TranslationInvariantEncoding d) :
    TranslationCovariantModifiers (EncMatrix d) where
  queryFactor t :=
    ⟨(enc.F t)ᵀ, enc.G t, encoding_transpose_mul_self enc t,
      encoding_self_mul_transpose enc t⟩
  keyFactor s :=
    ⟨enc.G s, (enc.F s)ᵀ, encoding_self_mul_transpose enc s,
      encoding_transpose_mul_self enc s⟩
  shift_invariant t s r := by
    apply Units.ext
    simp only [Units.val_mul]
    rw [enc.h_translation_invariance, enc.h_translation_invariance]
    congr 1
    ring
  normalized t := by
    apply Units.ext
    exact encoding_transpose_mul_self enc t

@[simp]
theorem toTranslationCovariantModifiers_relativeModifier {d : ℕ}
    (enc : TranslationInvariantEncoding d) (t : ℝ) :
    (toTranslationCovariantModifiers enc).relativeModifier t = enc.A t := by
  dsimp [TranslationCovariantModifiers.relativeModifier,
    TranslationCovariantModifiers.relativeUnit, toTranslationCovariantModifiers]
  simpa [sub_zero] using enc.h_translation_invariance t 0

/-- Canonical bridge from `TranslationInvariantEncoding d` to `RealOneParameterFlow`. -/
def toRealOneParameterFlow {d : ℕ}
    (enc : TranslationInvariantEncoding d) :
    RealOneParameterFlow (EncMatrix d) :=
  (toTranslationCovariantModifiers enc).toRealOneParameterFlow

@[simp]
theorem toRealOneParameterFlow_eval {d : ℕ}
    (enc : TranslationInvariantEncoding d) (t : ℝ) :
    (toRealOneParameterFlow enc).eval t = enc.A t := by
  simp [toRealOneParameterFlow]

end ConcreteMatrixEncoding

/-! ## 2. Matrix ODE & Exponential Characterization -/

section MatrixExponentialODE

private def matToCLM {d : ℕ} :
    EncMatrix d →ₐ[ℝ] ((Fin d → ℝ) →L[ℝ] (Fin d → ℝ)) where
  toFun M := (Matrix.toLin' M).toContinuousLinearMap
  map_one' := by
    ext x i
    simp
  map_mul' M N := by
    ext x i
    simp [Matrix.toLin'_mul]
  map_zero' := by
    ext x i
    simp
  map_add' M N := by
    ext x i
    simp
  commutes' r := by
    ext x i
    simp [Algebra.algebraMap_eq_smul_one]

private def clmToMat {d : ℕ} :
    ((Fin d → ℝ) →L[ℝ] (Fin d → ℝ)) →ₐ[ℝ] EncMatrix d where
  toFun L := LinearMap.toMatrix' L.toLinearMap
  map_one' := by
    change LinearMap.toMatrix' (LinearMap.id : Module.End ℝ (Fin d → ℝ)) = 1
    simp
  map_mul' L₁ L₂ := by
    change LinearMap.toMatrix' (L₁.toLinearMap.comp L₂.toLinearMap) =
      LinearMap.toMatrix' L₁.toLinearMap * LinearMap.toMatrix' L₂.toLinearMap
    rw [LinearMap.toMatrix'_comp]
  map_zero' := by
    change LinearMap.toMatrix' (0 : Module.End ℝ (Fin d → ℝ)) = 0
    simp
  map_add' L₁ L₂ := by
    change LinearMap.toMatrix' (L₁.toLinearMap + L₂.toLinearMap) =
      LinearMap.toMatrix' L₁.toLinearMap + LinearMap.toMatrix' L₂.toLinearMap
    simp
  commutes' r := by
    change LinearMap.toMatrix' (r • (LinearMap.id : Module.End ℝ (Fin d → ℝ))) =
      algebraMap ℝ (EncMatrix d) r
    simp [Algebra.algebraMap_eq_smul_one]

@[simp]
private lemma clmToMat_matToCLM {d : ℕ} (M : EncMatrix d) :
    clmToMat (matToCLM M) = M := by
  change LinearMap.toMatrix' (Matrix.toLin' M) = M
  simp

@[simp]
private lemma matToCLM_clmToMat {d : ℕ} (L : (Fin d → ℝ) →L[ℝ] (Fin d → ℝ)) :
    matToCLM (clmToMat L) = L := by
  ext x i
  change (Matrix.toLin' (LinearMap.toMatrix' L.toLinearMap)) x i = L x i
  simp

private lemma continuous_matToCLM {d : ℕ} : Continuous (matToCLM (d := d)) :=
  (matToCLM (d := d)).toLinearMap.continuous_of_finiteDimensional

private lemma continuous_clmToMat {d : ℕ} : Continuous (clmToMat (d := d)) :=
  (clmToMat (d := d)).toLinearMap.continuous_of_finiteDimensional

private lemma matToCLM_exp {d : ℕ} (X : EncMatrix d) :
    matToCLM (NormedSpace.exp X) = NormedSpace.exp (matToCLM X) := by
  let H : NormedAlgebra ℚ ((Fin d → ℝ) →L[ℝ] (Fin d → ℝ)) :=
    NormedAlgebra.restrictScalars ℚ ℝ _
  have hsumMat :
      HasSum (fun n : ℕ => ((n.factorial : ℚ)⁻¹) • X ^ n) (NormedSpace.exp X) := by
    open scoped Matrix.Norms.Operator in
    exact NormedSpace.exp_series_hasSum_exp' X
  have hsumMapped :
      HasSum (fun n : ℕ => ((n.factorial : ℚ)⁻¹) • (matToCLM X) ^ n)
        (matToCLM (NormedSpace.exp X)) := by
    have hmap := hsumMat.map (matToCLM (d := d)).toAddMonoidHom continuous_matToCLM
    refine hmap.congr_fun fun n => ?_
    dsimp [Function.comp_def]
    rw [← map_pow, ← map_rat_smul (matToCLM (d := d))]
  have hsumCLM :
      HasSum (fun n : ℕ => ((n.factorial : ℚ)⁻¹) • (matToCLM X) ^ n)
        (NormedSpace.exp (matToCLM X)) :=
    NormedSpace.exp_series_hasSum_exp' (matToCLM X)
  exact hsumMapped.unique hsumCLM

private def flowOfMatrixGroup {d : ℕ}
    (A : ℝ → EncMatrix d) (hzero : A 0 = 1) (hadd : ∀ s t, A (s + t) = A s * A t) :
    RealOneParameterFlow ((Fin d → ℝ) →L[ℝ] (Fin d → ℝ)) where
  flowHom :=
    { toFun := fun t =>
        { val := matToCLM (A (toAdd t))
          inv := matToCLM (A (-toAdd t))
          val_inv := by
            rw [← map_mul, ← hadd, add_neg_cancel, hzero, map_one]
          inv_val := by
            rw [← map_mul, ← hadd, neg_add_cancel, hzero, map_one] }
      map_one' := by
        apply Units.ext
        simp [hzero]
      map_mul' := fun s t => by
        apply Units.ext
        change matToCLM (A (toAdd s + toAdd t)) =
          matToCLM (A (toAdd s)) * matToCLM (A (toAdd t))
        rw [hadd, map_mul] }

@[simp]
private lemma flowOfMatrixGroup_eval {d : ℕ}
    (A : ℝ → EncMatrix d) (hzero : A 0 = 1) (hadd : ∀ s t, A (s + t) = A s * A t)
    (t : ℝ) :
    (flowOfMatrixGroup A hzero hadd).eval t = matToCLM (A t) := rfl

private lemma hasDerivAt_matToCLM_comp {d : ℕ}
    {A : ℝ → EncMatrix d} {X : EncMatrix d} {s : ℝ}
    (h : HasDerivAt A X s) :
    HasDerivAt (fun t => matToCLM (A t)) (matToCLM X) s := by
  let L : (Fin d → Fin d → ℝ) →L[ℝ] ((Fin d → ℝ) →L[ℝ] (Fin d → ℝ)) :=
    { toLinearMap := (matToCLM (d := d)).toLinearMap
      cont := continuous_matToCLM }
  have h' : HasDerivAt (fun t => (A t : Fin d → Fin d → ℝ)) (X : Fin d → Fin d → ℝ) s := h
  have h1 : (L ∘ fun t => (A t : Fin d → Fin d → ℝ)) = fun t => matToCLM (A t) := rfl
  have h2 : (L.comp (ContinuousLinearMap.toSpanSingleton ℝ (X : Fin d → Fin d → ℝ))) 1 =
      matToCLM X := by
    change matToCLM ((1 : ℝ) • X) = matToCLM X
    rw [one_smul]
  rw [← h1, ← h2]
  exact ((L.hasFDerivAt (x := (A s : Fin d → Fin d → ℝ))).comp s h'.hasFDerivAt).hasDerivAt

private lemma hasDerivAt_of_matToCLM_comp {d : ℕ}
    {A : ℝ → EncMatrix d} {Y : EncMatrix d} {s : ℝ}
    (h : HasDerivAt (fun t => matToCLM (A t)) (matToCLM Y) s) :
    HasDerivAt A Y s := by
  let L : ((Fin d → ℝ) →L[ℝ] (Fin d → ℝ)) →L[ℝ] (Fin d → Fin d → ℝ) :=
    { toLinearMap := (clmToMat (d := d)).toLinearMap
      cont := continuous_clmToMat }
  have h1 : (L ∘ fun t => matToCLM (A t)) = fun t => (A t : Fin d → Fin d → ℝ) := by
    funext t
    exact clmToMat_matToCLM (A t)
  have h2 : (L.comp (ContinuousLinearMap.toSpanSingleton ℝ (matToCLM Y))) 1 =
      (Y : Fin d → Fin d → ℝ) := by
    rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.toSpanSingleton_apply]
    change clmToMat ((1 : ℝ) • matToCLM Y) = Y
    rw [one_smul, clmToMat_matToCLM]
  have hres : HasDerivAt (fun t => (A t : Fin d → Fin d → ℝ)) (Y : Fin d → Fin d → ℝ) s := by
    rw [← h1, ← h2]
    exact ((L.hasFDerivAt (x := matToCLM (A s))).comp s h.hasFDerivAt).hasDerivAt
  exact hres

/-- Right-multiplication ODE for a differentiable matrix one-parameter group:
`A'(s) = A(s) * X` where `X = A'(0)`. -/
theorem matrix_oneParamGroup_hasDerivAt_mul_generator {d : ℕ}
    (A : ℝ → EncMatrix d) (X : EncMatrix d)
    (hzero : A 0 = 1) (hadd : ∀ s t, A (s + t) = A s * A t)
    (hderiv0 : HasDerivAt A X 0) (s : ℝ) :
    HasDerivAt A (A s * X) s := by
  let F := flowOfMatrixGroup A hzero hadd
  have hF0 : HasDerivAt F.eval (matToCLM X) 0 := by
    change HasDerivAt (fun t => matToCLM (A t)) (matToCLM X) 0
    exact hasDerivAt_matToCLM_comp hderiv0
  have hFs : HasDerivAt F.eval (F.eval s * matToCLM X) s :=
    hasDerivAt_eval_mul_generator F (matToCLM X) hF0 s
  have hFs' : HasDerivAt (fun t => matToCLM (A t)) (matToCLM (A s * X)) s := by
    rw [map_mul]
    exact hFs
  exact hasDerivAt_of_matToCLM_comp hFs'

/-- A differentiable matrix one-parameter group commutes with its generator at all times. -/
theorem matrix_oneParamGroup_commute_generator {d : ℕ}
    (A : ℝ → EncMatrix d) (X : EncMatrix d)
    (hzero : A 0 = 1) (hadd : ∀ s t, A (s + t) = A s * A t)
    (hderiv0 : HasDerivAt A X 0) (s : ℝ) :
    A s * X = X * A s := by
  let F := flowOfMatrixGroup A hzero hadd
  have hF0 : HasDerivAt F.eval (matToCLM X) 0 := by
    change HasDerivAt (fun t => matToCLM (A t)) (matToCLM X) 0
    exact hasDerivAt_matToCLM_comp hderiv0
  have hFeq : F.eval = InfoGeometry.Modular.SchrodingerFlow.flow (matToCLM X) :=
    eval_eq_exponential F (matToCLM X) hF0
  have hleftCLM : HasDerivAt F.eval (matToCLM X * F.eval s) s := by
    rw [hFeq]
    exact (InfoGeometry.Modular.SchrodingerFlow.hasStrictDerivAt_flow_left
      (matToCLM X) s).hasDerivAt
  have hrightCLM : HasDerivAt F.eval (F.eval s * matToCLM X) s :=
    hasDerivAt_eval_mul_generator F (matToCLM X) hF0 s
  have hcommCLM : F.eval s * matToCLM X = matToCLM X * F.eval s :=
    hrightCLM.unique hleftCLM
  have hcommMat : matToCLM (A s * X) = matToCLM (X * A s) := by
    simpa [F, map_mul] using hcommCLM
  exact clmToMat_matToCLM (A s * X) ▸ clmToMat_matToCLM (X * A s) ▸
    congrArg clmToMat hcommMat

/-- Left-multiplication ODE for a differentiable matrix one-parameter group:
`A'(s) = X * A(s)` where `X = A'(0)`. -/
theorem matrix_oneParamGroup_hasDerivAt_generator_mul {d : ℕ}
    (A : ℝ → EncMatrix d) (X : EncMatrix d)
    (hzero : A 0 = 1) (hadd : ∀ s t, A (s + t) = A s * A t)
    (hderiv0 : HasDerivAt A X 0) (s : ℝ) :
    HasDerivAt A (X * A s) s := by
  rw [← matrix_oneParamGroup_commute_generator A X hzero hadd hderiv0 s]
  exact matrix_oneParamGroup_hasDerivAt_mul_generator A X hzero hadd hderiv0 s

/-- Exponential characterization of a differentiable matrix one-parameter group:
`A(s) = exp(s • X)`. -/
theorem matrix_oneParamGroup_eq_exp {d : ℕ}
    (A : ℝ → EncMatrix d) (X : EncMatrix d)
    (hzero : A 0 = 1) (hadd : ∀ s t, A (s + t) = A s * A t)
    (hderiv0 : HasDerivAt A X 0) (s : ℝ) :
    A s = NormedSpace.exp (s • X) := by
  let F := flowOfMatrixGroup A hzero hadd
  have hF0 : HasDerivAt F.eval (matToCLM X) 0 := by
    change HasDerivAt (fun t => matToCLM (A t)) (matToCLM X) 0
    exact hasDerivAt_matToCLM_comp hderiv0
  have hFeq := eval_eq_exponential_of_hasDerivAt_zero F (matToCLM X) hF0 s
  have hclm : matToCLM (A s) = matToCLM (NormedSpace.exp (s • X)) := by
    rw [matToCLM_exp, map_smul]
    simpa [F, InfoGeometry.Modular.SchrodingerFlow.flow] using hFeq
  simpa using congrArg clmToMat hclm

/-- Any translation-invariant matrix encoding differentiable at `0` has relative
operator `enc.A s = NormedSpace.exp (s • X)`. -/
theorem translationInvariantEncoding_eq_exp {d : ℕ}
    (enc : TranslationInvariantEncoding d) (X : EncMatrix d)
    (hderiv0 : HasDerivAt enc.A X 0) (s : ℝ) :
    enc.A s = NormedSpace.exp (s • X) :=
  matrix_oneParamGroup_eq_exp enc.A X enc.h_A_zero
    (fun s t => (translation_invariance_implies_one_parameter_group enc s t).symm)
    hderiv0 s

/-- Full continuous-time score characterization for differentiable translation-invariant
matrix encodings. -/
theorem translationInvariantEncoding_attentionScore_eq_exp {d : ℕ}
    (enc : TranslationInvariantEncoding d) (X : EncMatrix d)
    (hderiv0 : HasDerivAt enc.A X 0) (q k : ℝ → (Fin d → ℝ)) (t s : ℝ) :
    attentionScore ((enc.F t) *ᵥ q t) ((enc.G s) *ᵥ k s) =
      attentionScore (q t) ((NormedSpace.exp ((t - s) • X)) *ᵥ k s) := by
  rw [continuousTime_attentionScore_eq_relative,
    translationInvariantEncoding_eq_exp enc X hderiv0 (t - s)]

end MatrixExponentialODE

/-! ## 3. Basis-Change & 1D Real Scalar Eigenvalue Archetype -/

section EigenvectorAndScalarMode1D

private lemma pow_mulVec_of_eigenvector {d : ℕ} {R : Type*} [CommRing R]
    (X : Matrix (Fin d) (Fin d) R) (v : Fin d → R) (x : R)
    (hv : X *ᵥ v = x • v) (m : ℕ) :
    (X ^ m) *ᵥ v = (x ^ m) • v := by
  induction m with
  | zero =>
      simp [pow_zero]
  | succ m ih =>
      rw [pow_succ', ← Matrix.mulVec_mulVec, ih, Matrix.mulVec_smul, hv,
        smul_smul, pow_succ', mul_comm (x ^ m) x]

/-- Matrix exponential acts on a real eigenvector `X *ᵥ v = x • v` by scalar
multiplication by `Real.exp (t * x)`. -/
theorem exp_smul_mulVec_of_eigenvector {d : ℕ}
    (X : EncMatrix d) (v : Fin d → ℝ) (x t : ℝ) (hv : X *ᵥ v = x • v) :
    NormedSpace.exp (t • X) *ᵥ v = Real.exp (t * x) • v := by
  have hsumMat :
      HasSum (fun m : ℕ => ((m.factorial : ℚ)⁻¹) • (t • X) ^ m)
        (NormedSpace.exp (t • X)) := by
    open scoped Matrix.Norms.Operator in
    exact NormedSpace.exp_series_hasSum_exp' (t • X)
  let evalVL : EncMatrix d →ₗ[ℝ] (Fin d → ℝ) :=
    { toFun := fun M => M *ᵥ v
      map_add' := fun M₁ M₂ => Matrix.add_mulVec M₁ M₂ v
      map_smul' := fun r M => Matrix.smul_mulVec r M v }
  have hcontEvalV : Continuous (fun M : EncMatrix d => M *ᵥ v) :=
    evalVL.continuous_of_finiteDimensional
  have hsumVec :
      HasSum (fun m : ℕ => (((m.factorial : ℚ)⁻¹) • (t • X) ^ m) *ᵥ v)
        (NormedSpace.exp (t • X) *ᵥ v) :=
    hsumMat.map evalVL.toAddMonoidHom hcontEvalV
  have hsumReal :
      HasSum (fun m : ℕ => ((m.factorial : ℚ)⁻¹) • (t * x) ^ m) (Real.exp (t * x)) := by
    rw [Real.exp_eq_exp_ℝ]
    exact NormedSpace.exp_series_hasSum_exp' (t * x)
  let smulV : ℝ →+ (Fin d → ℝ) :=
    { toFun := fun r => r • v
      map_zero' := zero_smul ℝ v
      map_add' := fun r₁ r₂ => add_smul r₁ r₂ v }
  have hcontSmulV : Continuous (fun r : ℝ => r • v) :=
    continuous_id.smul continuous_const
  have hsumExpVec :
      HasSum (fun m : ℕ => (((m.factorial : ℚ)⁻¹) • (t * x) ^ m) • v)
        (Real.exp (t * x) • v) :=
    hsumReal.map smulV hcontSmulV
  have hsumVec' :
      HasSum (fun m : ℕ => (((m.factorial : ℚ)⁻¹) • (t * x) ^ m) • v)
        (NormedSpace.exp (t • X) *ᵥ v) := by
    refine hsumVec.congr_fun fun m => ?_
    rw [Matrix.smul_mulVec, smul_pow, Matrix.smul_mulVec,
      pow_mulVec_of_eigenvector X v x hv m, mul_pow, smul_smul, smul_assoc]
  exact hsumVec'.unique hsumExpVec

/-- Complex counterpart: `NormedSpace.exp ((t : ℂ) • X) *ᵥ v = Complex.exp (t * μ) • v`. -/
theorem exp_smul_mulVec_of_eigenvector_complex {d : ℕ}
    (X : Matrix (Fin d) (Fin d) ℂ) (v : Fin d → ℂ) (μ : ℂ) (t : ℝ)
    (hv : X *ᵥ v = μ • v) :
    NormedSpace.exp ((t : ℂ) • X) *ᵥ v = Complex.exp ((t : ℂ) * μ) • v := by
  have hsumMat :
      HasSum (fun m : ℕ => ((m.factorial : ℚ)⁻¹) • ((t : ℂ) • X) ^ m)
        (NormedSpace.exp ((t : ℂ) • X)) := by
    open scoped Matrix.Norms.Operator in
    exact NormedSpace.exp_series_hasSum_exp' ((t : ℂ) • X)
  let evalVL : Matrix (Fin d) (Fin d) ℂ →ₗ[ℂ] (Fin d → ℂ) :=
    { toFun := fun M => M *ᵥ v
      map_add' := fun M₁ M₂ => Matrix.add_mulVec M₁ M₂ v
      map_smul' := fun r M => Matrix.smul_mulVec r M v }
  have hcontEvalV : Continuous (fun M : Matrix (Fin d) (Fin d) ℂ => M *ᵥ v) :=
    evalVL.continuous_of_finiteDimensional
  have hsumVec :
      HasSum (fun m : ℕ => (((m.factorial : ℚ)⁻¹) • ((t : ℂ) • X) ^ m) *ᵥ v)
        (NormedSpace.exp ((t : ℂ) • X) *ᵥ v) :=
    hsumMat.map evalVL.toAddMonoidHom hcontEvalV
  have hsumC :
      HasSum (fun m : ℕ => ((m.factorial : ℚ)⁻¹) • ((t : ℂ) * μ) ^ m)
        (Complex.exp ((t : ℂ) * μ)) := by
    rw [Complex.exp_eq_exp_ℂ]
    exact NormedSpace.exp_series_hasSum_exp' ((t : ℂ) * μ)
  let smulV : ℂ →+ (Fin d → ℂ) :=
    { toFun := fun r => r • v
      map_zero' := zero_smul ℂ v
      map_add' := fun r₁ r₂ => add_smul r₁ r₂ v }
  have hcontSmulV : Continuous (fun r : ℂ => r • v) :=
    continuous_id.smul continuous_const
  have hsumExpVec :
      HasSum (fun m : ℕ => (((m.factorial : ℚ)⁻¹) • ((t : ℂ) * μ) ^ m) • v)
        (Complex.exp ((t : ℂ) * μ) • v) :=
    hsumC.map smulV hcontSmulV
  have hsumVec' :
      HasSum (fun m : ℕ => (((m.factorial : ℚ)⁻¹) • ((t : ℂ) * μ) ^ m) • v)
        (NormedSpace.exp ((t : ℂ) • X) *ᵥ v) := by
    refine hsumVec.congr_fun fun m => ?_
    rw [Matrix.smul_mulVec, smul_pow, Matrix.smul_mulVec,
      pow_mulVec_of_eigenvector X v μ hv m, mul_pow, smul_smul, smul_assoc]
  exact hsumVec'.unique hsumExpVec

/-- Attention score with a key lying in a real eigenspace scales exponentially. -/
theorem attentionScore_exp_eigenvector {d : ℕ}
    (X : EncMatrix d) (q v : Fin d → ℝ) (x t : ℝ) (hv : X *ᵥ v = x • v) :
    attentionScore q (NormedSpace.exp (t • X) *ᵥ v) =
      Real.exp (t * x) * attentionScore q v := by
  rw [exp_smul_mulVec_of_eigenvector X v x t hv]
  unfold attentionScore
  rw [dotProduct_smul, smul_eq_mul]

/-- Closed form of the `1 × 1` matrix exponential `exp (t • !![x])`. -/
theorem exp_smul_mat1 (x t : ℝ) :
    NormedSpace.exp (t • (!![x] : EncMatrix 1)) = !![Real.exp (t * x)] := by
  have hdiag : (!![x] : EncMatrix 1) = Matrix.diagonal (fun _ : Fin 1 => x) := by
    ext i j
    fin_cases i
    fin_cases j
    simp
  rw [hdiag, exp_smul_diagonal]
  ext i j
  fin_cases i
  fin_cases j
  simp

/-- Concrete `1 × 1` translation-invariant encoding realizing scalar mode `x`. -/
def scalarEncoding1D (x : ℝ) : TranslationInvariantEncoding 1 where
  F t := !![Real.exp (t * x)]
  G s := !![Real.exp (-s * x)]
  hF_cont := by
    refine continuous_pi fun i => continuous_pi fun j => ?_
    obtain rfl : i = 0 := Subsingleton.elim i 0
    obtain rfl : j = 0 := Subsingleton.elim j 0
    simp only [Matrix.of_apply, Matrix.cons_val']
    exact Real.continuous_exp.comp (continuous_id.mul continuous_const)
  hG_cont := by
    refine continuous_pi fun i => continuous_pi fun j => ?_
    obtain rfl : i = 0 := Subsingleton.elim i 0
    obtain rfl : j = 0 := Subsingleton.elim j 0
    simp only [Matrix.of_apply, Matrix.cons_val']
    exact Real.continuous_exp.comp ((continuous_id.neg).mul continuous_const)
  A t := !![Real.exp (t * x)]
  hA_cont := by
    refine continuous_pi fun i => continuous_pi fun j => ?_
    obtain rfl : i = 0 := Subsingleton.elim i 0
    obtain rfl : j = 0 := Subsingleton.elim j 0
    simp only [Matrix.of_apply, Matrix.cons_val']
    exact Real.continuous_exp.comp (continuous_id.mul continuous_const)
  h_translation_invariance t s := by
    ext i j
    obtain rfl : i = 0 := Subsingleton.elim i 0
    obtain rfl : j = 0 := Subsingleton.elim j 0
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply,
      Matrix.cons_val', Finset.univ_unique, Fin.default_eq_zero,
      Finset.sum_singleton, Matrix.cons_val_zero]
    rw [← Real.exp_add]
    congr 1
    ring
  h_A_zero := by
    ext i j
    obtain rfl : i = 0 := Subsingleton.elim i 0
    obtain rfl : j = 0 := Subsingleton.elim j 0
    simp

/-- The generator of `scalarEncoding1D x` at `t = 0` is `!![x]`. -/
theorem scalarEncoding1D_hasDerivAt_zero (x : ℝ) :
    HasDerivAt (scalarEncoding1D x).A !![x] 0 := by
  have hlin : HasDerivAt (fun t : ℝ => t * x) x 0 := by
    simpa using (hasDerivAt_id (0 : ℝ)).mul_const x
  have hexp : HasDerivAt (fun t : ℝ => Real.exp (t * x)) x 0 := by
    have h := (Real.hasDerivAt_exp ((0 : ℝ) * x)).comp 0 hlin
    simp only [zero_mul, Real.exp_zero, one_mul] at h
    exact h
  refine hasDerivAt_pi.mpr fun i => hasDerivAt_pi.mpr fun j => ?_
  obtain rfl : i = 0 := Subsingleton.elim i 0
  obtain rfl : j = 0 := Subsingleton.elim j 0
  have h00 : (!![x] : EncMatrix 1) 0 0 = x := by simp
  rw [h00]
  exact hexp

/-- 1D real eigenvalue mode, growth regime (`x > 0`): strictly exceeds `1` for `t > 0`. -/
theorem scalarMode1D_growth_pos {x t : ℝ} (hx : 0 < x) (ht : 0 < t) :
    1 < (NormedSpace.exp (t • (!![x] : EncMatrix 1))) 0 0 := by
  rw [exp_smul_mat1]
  simpa [mul_comm t x] using scalarDecayFlow_grows hx ht

/-- 1D real eigenvalue mode, growth regime (`x > 0`): diverges to `+∞` as `t → ∞`. -/
theorem scalarMode1D_growth_tendsto {x : ℝ} (hx : 0 < x) :
    Filter.Tendsto (fun t : ℝ => (NormedSpace.exp (t • (!![x] : EncMatrix 1))) 0 0)
      Filter.atTop Filter.atTop := by
  have h : (fun t : ℝ => (NormedSpace.exp (t • (!![x] : EncMatrix 1))) 0 0) =
      fun t : ℝ => Real.exp (t * x) := by
    funext t
    rw [exp_smul_mat1]
    rfl
  rw [h]
  exact real_exp_growth_tendsto_atTop hx

/-- 1D real eigenvalue mode, neutral regime (`x = 0`): constant identity for all `t`. -/
theorem scalarMode1D_zero_const (t : ℝ) :
    NormedSpace.exp (t • (!![(0 : ℝ)] : EncMatrix 1)) = 1 := by
  rw [exp_smul_mat1]
  ext i j
  obtain rfl : i = 0 := Subsingleton.elim i 0
  obtain rfl : j = 0 := Subsingleton.elim j 0
  simp

/-- 1D real eigenvalue mode, decay regime (`x < 0`): strictly below `1` for `t > 0`. -/
theorem scalarMode1D_decay_lt_one {x t : ℝ} (hx : x < 0) (ht : 0 < t) :
    (NormedSpace.exp (t • (!![x] : EncMatrix 1))) 0 0 < 1 := by
  rw [exp_smul_mat1]
  simpa [mul_comm t x] using scalarDecayFlow_decays hx ht

/-- 1D real eigenvalue mode, decay regime (`x < 0`): decays to `0` as `t → ∞`. -/
theorem scalarMode1D_decay_tendsto_zero {x : ℝ} (hx : x < 0) :
    Filter.Tendsto (fun t : ℝ => (NormedSpace.exp (t • (!![x] : EncMatrix 1))) 0 0)
      Filter.atTop (nhds 0) := by
  have h : (fun t : ℝ => (NormedSpace.exp (t • (!![x] : EncMatrix 1))) 0 0) =
      fun t : ℝ => Real.exp (t * x) := by
    funext t
    rw [exp_smul_mat1]
    rfl
  rw [h]
  exact real_exp_decay_tendsto_zero hx

end EigenvectorAndScalarMode1D

/-! ## 4. 2D Complex-Conjugate Eigenvalue Pair Archetype (`a ± b i`) -/

section ComplexConjugateMode2D

/-- The scalar radial part `a I` and rotational part `b rotGen2` commute. -/
theorem realComplexBlock_commute_parts (a b : ℝ) :
    Commute (a • (1 : EncMatrix 2)) (b • rotGen2) :=
  (Commute.one_left (b • rotGen2)).smul_left a

/-- Exponential of the 2D scalar radial generator `a I`. -/
theorem exp_smul_realScalar2 (a t : ℝ) :
    NormedSpace.exp (t • (a • (1 : EncMatrix 2))) = Real.exp (a * t) • (1 : EncMatrix 2) := by
  have hdiag : a • (1 : EncMatrix 2) = Matrix.diagonal (fun _ : Fin 2 => a) := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp
  rw [hdiag, exp_smul_diagonal]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [mul_comm]

/-- Exponential of the scaled 2D rotation generator `b rotGen2`. -/
theorem exp_smul_rotGen2_scaled (b t : ℝ) :
    NormedSpace.exp (t • (b • rotGen2)) = rot2 (b * t) := by
  rw [smul_smul, mul_comm t b, exp_smul_rotGen2]

/-- Commuting-sum factorization of `exp (t • realComplexBlock a b)` into isotropic
radial scaling `(e^{a t} I)` and 2D rotation `rot2 (b t)`. -/
theorem exp_smul_realComplexBlock_factored (t a b : ℝ) :
    NormedSpace.exp (t • realComplexBlock a b) =
      (Real.exp (a * t) • (1 : EncMatrix 2)) * rot2 (b * t) := by
  rw [exp_smul_realComplexBlock, smul_mul_assoc, one_mul]

/-- Complexified `2 × 2` real-canonical block `realComplexBlock a b`. -/
def realComplexBlockC (a b : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  (realComplexBlock a b).map Complex.ofReal

/-- Non-commutativity witness for `Matrix (Fin 2) (Fin 2) ℂ` pairing with `realComplexBlockC`. -/
private theorem exists_noncomm_mat2_complex :
    ∃ A B : Matrix (Fin 2) (Fin 2) ℂ, A * B ≠ B * A := by
  refine ⟨realComplexBlockC 0 1, !![0, (1 : ℂ); 0, 0], ?_⟩
  intro h
  have h00 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℂ => M 0 0) h
  norm_num [realComplexBlockC, realComplexBlock, Matrix.mul_apply, Fin.sum_univ_two] at h00

/-- Eigenvector for the `+b i` eigenvalue `(a : ℂ) + b * I`. -/
theorem realComplexBlockC_mulVec_pos (a b : ℝ) :
    realComplexBlockC a b *ᵥ ![1, -Complex.I] =
      ((a : ℂ) + (b : ℂ) * Complex.I) • ![1, -Complex.I] := by
  ext i
  fin_cases i
  · simp [realComplexBlockC, realComplexBlock, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  · simp [realComplexBlockC, realComplexBlock, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    ring_nf
    simp [Complex.I_sq]

/-- Eigenvector for the `-b i` eigenvalue `(a : ℂ) - b * I`. -/
theorem realComplexBlockC_mulVec_neg (a b : ℝ) :
    realComplexBlockC a b *ᵥ ![1, Complex.I] =
      ((a : ℂ) - (b : ℂ) * Complex.I) • ![1, Complex.I] := by
  ext i
  fin_cases i
  · simp [realComplexBlockC, realComplexBlock, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    ring
  · simp [realComplexBlockC, realComplexBlock, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    ring_nf
    simp [Complex.I_sq]

/-- `(a : ℂ) + b * I` is an eigenvalue of `realComplexBlockC a b`. -/
theorem realComplexBlockC_hasEigenvalue_pos (a b : ℝ) :
    Module.End.HasEigenvalue (realComplexBlockC a b).mulVecLin
      ((a : ℂ) + (b : ℂ) * Complex.I) := by
  refine Module.End.hasEigenvalue_of_hasEigenvector (x := ![1, -Complex.I]) ?_
  refine ⟨?_, ?_⟩
  · rw [Module.End.mem_eigenspace_iff]
    exact realComplexBlockC_mulVec_pos a b
  · intro h
    have h0 := congrFun h 0
    simp at h0

/-- `(a : ℂ) - b * I` is an eigenvalue of `realComplexBlockC a b`. -/
theorem realComplexBlockC_hasEigenvalue_neg (a b : ℝ) :
    Module.End.HasEigenvalue (realComplexBlockC a b).mulVecLin
      ((a : ℂ) - (b : ℂ) * Complex.I) := by
  refine Module.End.hasEigenvalue_of_hasEigenvector (x := ![1, Complex.I]) ?_
  refine ⟨?_, ?_⟩
  · rw [Module.End.mem_eigenspace_iff]
    exact realComplexBlockC_mulVec_neg a b
  · intro h
    have h0 := congrFun h 0
    simp at h0

/-- Exhaustive spectral dichotomy: every eigenvalue of `realComplexBlockC a b` is
either `a + b i` or `a - b i`. -/
theorem realComplexBlockC_eigenvalue_dichotomy (a b : ℝ) {μ : ℂ}
    (hμ : Module.End.HasEigenvalue (realComplexBlockC a b).mulVecLin μ) :
    μ = (a : ℂ) + (b : ℂ) * Complex.I ∨ μ = (a : ℂ) - (b : ℂ) * Complex.I := by
  rcases hμ.exists_hasEigenvector with ⟨v, hv⟩
  let J : Matrix (Fin 2) (Fin 2) ℂ :=
    realComplexBlockC a b - (a : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ)
  have hJ_sq : J * J = (-(b : ℂ) ^ 2) • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [J, realComplexBlockC, realComplexBlock, Matrix.mul_apply, Fin.sum_univ_two] <;>
      ring
  have hJv : Module.End.HasEigenvalue (J.mulVecLin : Module.End ℂ (Fin 2 → ℂ)) (μ - a) := by
    refine Module.End.hasEigenvalue_of_hasEigenvector ⟨?_, hv.2⟩
    rw [Module.End.mem_eigenspace_iff]
    change J *ᵥ v = (μ - (a : ℂ)) • v
    have hmul : realComplexBlockC a b *ᵥ v = μ • v := by
      simpa [Module.End.mem_eigenspace_iff] using hv.1
    rw [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, hmul, sub_smul]
  have hsq := eigenvalue_sq_of_sq_eq_smul J (-(b : ℂ) ^ 2) hJ_sq hJv
  have hfac :
      (μ - ((a : ℂ) + (b : ℂ) * Complex.I)) *
        (μ - ((a : ℂ) - (b : ℂ) * Complex.I)) = 0 := by
    calc
      (μ - ((a : ℂ) + (b : ℂ) * Complex.I)) *
          (μ - ((a : ℂ) - (b : ℂ) * Complex.I)) =
        (μ - (a : ℂ)) ^ 2 + (b : ℂ) ^ 2 := by
          ring_nf
          rw [Complex.I_sq]
          ring
      _ = 0 := by
          rw [hsq]
          ring
  rcases mul_eq_zero.mp hfac with h | h
  · left; exact sub_eq_zero.mp h
  · right; exact sub_eq_zero.mp h

/-- Concrete 2D translation-invariant encoding generated by `realComplexBlock a b`. -/
def realComplexEncoding2D (a b : ℝ) : TranslationInvariantEncoding 2 where
  F t := Real.exp (a * t) • rot2 (-b * t)
  G s := Real.exp (-a * s) • rot2 (-b * s)
  hF_cont := by
    refine continuous_pi fun i => continuous_pi fun j => ?_
    fin_cases i <;> fin_cases j <;>
      simp [rot2] <;>
      continuity
  hG_cont := by
    refine continuous_pi fun i => continuous_pi fun j => ?_
    fin_cases i <;> fin_cases j <;>
      simp [rot2] <;>
      continuity
  A t := Real.exp (a * t) • rot2 (b * t)
  hA_cont := by
    refine continuous_pi fun i => continuous_pi fun j => ?_
    fin_cases i <;> fin_cases j <;>
      simp [rot2] <;>
      continuity
  h_translation_invariance t s := by
    rw [Matrix.transpose_smul, rot2_transpose, smul_mul_smul_comm, ← Real.exp_add,
      ← rot2_add]
    have hexp : a * t + -a * s = a * (t - s) := by ring
    have hrot : -(-b * t) + -b * s = b * (t - s) := by ring
    rw [hexp, hrot]
  h_A_zero := by
    simp [rot2_zero]

/-- The relative operator of `realComplexEncoding2D a b` equals `exp (t • realComplexBlock a b)`. -/
theorem realComplexEncoding2D_A_eq_exp (a b t : ℝ) :
    (realComplexEncoding2D a b).A t = NormedSpace.exp (t • realComplexBlock a b) := by
  rw [exp_smul_realComplexBlock]
  rfl

/-- Attention score for the 2D complex-conjugate mode separates into radial scaling
`Real.exp (a * (t - s))` and relative rotation `rot2 (b * (t - s))`. -/
theorem realComplexEncoding2D_attentionScore (a b t s : ℝ) (q k : Fin 2 → ℝ) :
    attentionScore ((realComplexEncoding2D a b).F t *ᵥ q)
        ((realComplexEncoding2D a b).G s *ᵥ k) =
      Real.exp (a * (t - s)) * attentionScore q (rot2 (b * (t - s)) *ᵥ k) := by
  rw [continuousTime_attentionScore_eq_relative (realComplexEncoding2D a b)
    (fun _ => q) (fun _ => k) t s]
  change attentionScore q ((Real.exp (a * (t - s)) • rot2 (b * (t - s))) *ᵥ k) = _
  rw [Matrix.smul_mulVec]
  unfold attentionScore
  rw [dotProduct_smul, smul_eq_mul]

/-- The planar rotation factor `rot2 θ` is orthogonal and preserves Euclidean norm. -/
theorem rot2_dotProduct_self (θ : ℝ) (v : Fin 2 → ℝ) :
    dotProduct (rot2 θ *ᵥ v) (rot2 θ *ᵥ v) = dotProduct v v := by
  have h := (rot2InvariantRotorPairing 1).inner_inv θ v v
  dsimp [rot2InvariantRotorPairing] at h
  simpa [one_mul] using h

/-- The full `realComplexBlock a b` flow scales squared norm by `Real.exp (2 * a * t)`. -/
theorem realComplexBlock_flow_dotProduct_self (a b t : ℝ) (v : Fin 2 → ℝ) :
    dotProduct ((NormedSpace.exp (t • realComplexBlock a b)) *ᵥ v)
        ((NormedSpace.exp (t • realComplexBlock a b)) *ᵥ v) =
      Real.exp (2 * a * t) * dotProduct v v := by
  rw [exp_smul_realComplexBlock, Matrix.smul_mulVec, dotProduct_smul, smul_dotProduct,
    rot2_dotProduct_self, smul_eq_mul, smul_eq_mul, ← mul_assoc, ← Real.exp_add,
    show a * t + a * t = 2 * a * t by ring]

/-- When the real part vanishes (`a = 0`), the flow reduces to pure norm-preserving rotation. -/
theorem realComplexBlock_pure_rotation_at_zero_real_part (b t : ℝ) (v : Fin 2 → ℝ) :
    dotProduct ((NormedSpace.exp (t • realComplexBlock 0 b)) *ᵥ v)
        ((NormedSpace.exp (t • realComplexBlock 0 b)) *ᵥ v) =
      dotProduct v v := by
  rw [realComplexBlock_flow_dotProduct_self]
  simp

end ComplexConjugateMode2D

end InfoGeometry.LLM.PositionalEncodingArchetypes

end noncomputable section
