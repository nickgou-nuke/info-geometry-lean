/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import InfoGeometry.Physics.SpectralJetScheme
import Mathlib.LinearAlgebra.Dimension.Finrank

set_option autoImplicit false

noncomputable section

namespace InfoGeometry.Physics.SynthesisUniversalQuotient

open InfoGeometry.Canonical.FiniteTomitaKuboMori
open InfoGeometry.Canonical.ModularLogarithmicMean
open InfoGeometry.Physics.DrazinCyclicModule
open InfoGeometry.Physics.PolarizedChiralCurvatureGram
open InfoGeometry.Physics.SpectralJetScheme
open Matrix Polynomial
open scoped BigOperators

section SynthesisLinear

variable {ι I : Type*} [Fintype I]

/-- Synthesis as a native linear map `S : (I → ℝ) →ₗ[ℝ] Matrix ι ι ℝ`. -/
def synthesisLinear (F : I → Matrix ι ι ℝ) : (I → ℝ) →ₗ[ℝ] Matrix ι ι ℝ where
  toFun v := synthesis F v
  map_add' v w := by
    unfold synthesis
    simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib]
  map_smul' c v := by
    unfold synthesis
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, mul_smul, Finset.smul_sum]

theorem synthesisLinear_apply (F : I → Matrix ι ι ℝ) (v : I → ℝ) :
    synthesisLinear F v = synthesis F v := rfl

section Decidable
variable [DecidableEq I]

theorem synthesisLinear_single (F : I → Matrix ι ι ℝ) (i : I) :
    synthesisLinear F (Pi.single i (1 : ℝ)) = F i := by
  rw [synthesisLinear_apply]
  unfold synthesis
  rw [Finset.sum_eq_single i]
  · rw [Pi.single_eq_same, one_smul]
  · intro j _ hj
    rw [Pi.single_eq_of_ne hj, zero_smul]
  · intro hi
    exact absurd (Finset.mem_univ i) hi

/-- Universal property: `synthesisLinear F` is the unique linear map sending `eᵢ ↦ F i`. -/
theorem synthesisLinear_unique (F : I → Matrix ι ι ℝ)
    (L : (I → ℝ) →ₗ[ℝ] Matrix ι ι ℝ)
    (hL : ∀ i : I, L (Pi.single i (1 : ℝ)) = F i) :
    L = synthesisLinear F := by
  apply LinearMap.ext
  intro v
  have hv : v = ∑ i : I, v i • Pi.single i (1 : ℝ) := by
    funext j
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    rw [Finset.sum_eq_single j]
    · simp
    · intro i _ hi
      simp [Pi.single_eq_of_ne hi.symm]
    · simp
  rw [hv, map_sum, map_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [map_smul, map_smul, hL i, synthesisLinear_single]

end Decidable

/-- First isomorphism theorem for any real linear map: `V / ker S ≃ₗ[ℝ] im S`. -/
def universalQuotientEquiv {V E : Type*} [AddCommGroup V] [Module ℝ V]
    [AddCommGroup E] [Module ℝ E] (S : V →ₗ[ℝ] E) :
    (V ⧸ LinearMap.ker S) ≃ₗ[ℝ] LinearMap.range S :=
  S.quotKerEquivRange

/-- First isomorphism theorem for synthesis: `(I → ℝ) / ker S ≃ₗ[ℝ] im S`. -/
def synthesisQuotientEquiv (F : I → Matrix ι ι ℝ) :
    ((I → ℝ) ⧸ LinearMap.ker (synthesisLinear F)) ≃ₗ[ℝ]
      LinearMap.range (synthesisLinear F) :=
  universalQuotientEquiv (synthesisLinear F)

end SynthesisLinear

section BKMFactors

variable {ι I : Type*} [Fintype ι] [DecidableEq ι] [Fintype I]

/-- BKM weighted synthesis frame factor `A = K_ρ^{1/2} S : Matrix (ι × ι) I ℝ`. -/
def bkmFactor (p : ι → ℝ) (F : I → Matrix ι ι ℝ) : Matrix (ι × ι) I ℝ :=
  Matrix.of fun ij a =>
    Real.sqrt (logMean (p ij.1) (p ij.2)) * F a ij.1 ij.2

omit [DecidableEq ι] [Fintype I] in
/-- Gram factorization `S* K_ρ S = (K_ρ^{1/2} S)ᵀ (K_ρ^{1/2} S)`. -/
theorem bkm_gram_factor (p : ι → ℝ) (hp : ∀ i, 0 < p i)
    (F : I → Matrix ι ι ℝ) :
    gram p F = (bkmFactor p F)ᵀ * bkmFactor p F := by
  ext a b
  change kuboPair p (F a) (F b) =
    ∑ ij : ι × ι, bkmFactor p F ij a * bkmFactor p F ij b
  unfold kuboPair hsPair kuboAction bkmFactor
  apply Finset.sum_congr rfl
  intro ij _
  simp only [Matrix.of_apply]
  have hlog : 0 ≤ logMean (p ij.1) (p ij.2) :=
    (logMean_pos (hp ij.2)).le
  conv_lhs => rw [← Real.mul_self_sqrt hlog]
  ac_rfl

omit [DecidableEq ι] [Fintype I] in
/-- Positive semidefiniteness of the BKM susceptibility Gram matrix `S* K_ρ S`. -/
theorem bkm_gram_posSemidef (p : ι → ℝ) (hp : ∀ i, 0 < p i)
    (F : I → Matrix ι ι ℝ) : (gram p F).PosSemidef := by
  rw [bkm_gram_factor p hp F]
  simpa using Matrix.posSemidef_conjTranspose_mul_self (bkmFactor p F)

/-- Strict positive definiteness of `S* K_ρ S` whenever synthesis `S` is injective. -/
theorem bkm_gram_posDef_of_synthesis_injective (p : ι → ℝ) (hp : ∀ i, 0 < p i)
    (F : I → Matrix ι ι ℝ) (hinj : Function.Injective (synthesis F)) :
    (gram p F).PosDef := by
  refine Matrix.PosDef.of_dotProduct_mulVec_pos ?_ ?_
  · show (gram p F).IsHermitian
    rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial]
    exact gram_symmetric p F
  · intro v hv
    simp only [star_trivial]
    have hdot : v ⬝ᵥ (gram p F *ᵥ v) = gramForm p F v v := by
      rw [gramForm_eq_matrix]
      simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i _
      apply Finset.sum_congr rfl
      intro j _
      rw [mul_assoc]
    rw [hdot]
    exact gram_strict p hp F hinj v hv

/-- Exact kernel identification for the BKM susceptibility Gram matrix:
for any faithful density `p > 0`, `ker (S* K_ρ S) = ker S`. -/
theorem ker_bkm_gram_eq_ker_synthesis (p : ι → ℝ) (hp : ∀ i, 0 < p i)
    (F : I → Matrix ι ι ℝ) (v : I → ℝ) :
    (gram p F).mulVec v = 0 ↔ v ∈ LinearMap.ker (synthesisLinear F) := by
  classical
  rw [LinearMap.mem_ker, synthesisLinear_apply]
  constructor
  · intro hv
    rw [← gram_kernel p hp F v, gramForm_eq_matrix]
    have hsum : (∑ i : I, ∑ j : I, v i * gram p F i j * v j) =
        ∑ i : I, v i * ((gram p F).mulVec v i) := by
      apply Finset.sum_congr rfl
      intro i _
      simp only [Matrix.mulVec, dotProduct, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro j _
      rw [mul_assoc]
    rw [hsum]
    simp [hv]
  · intro hS
    funext i
    simp only [Pi.zero_apply]
    have hi : ((gram p F).mulVec v i) =
        ∑ j : I, gram p F i j * v j := by
      simp [Matrix.mulVec, dotProduct]
    rw [hi]
    have hform : gramForm p F (fun k => if k = i then (1 : ℝ) else 0) v = 0 := by
      unfold gramForm
      rw [hS, pair_zero_right]
    rw [gramForm_eq_matrix] at hform
    rw [Finset.sum_eq_single i] at hform
    · simpa using hform
    · intro k _ hk
      simp [hk]
    · intro hi'
      exact absurd (Finset.mem_univ i) hi'

/-- Linear-map kernel equality `ker (S* K_ρ S) = ker S`. -/
theorem ker_bkm_gram_linear_eq_ker_synthesis (p : ι → ℝ) (hp : ∀ i, 0 < p i)
    (F : I → Matrix ι ι ℝ) [DecidableEq I] :
    LinearMap.ker (Matrix.toLin' (gram p F)) = LinearMap.ker (synthesisLinear F) := by
  ext v
  simp only [LinearMap.mem_ker, Matrix.toLin'_apply]
  exact ker_bkm_gram_eq_ker_synthesis p hp F v

end BKMFactors

/-- **Cyclic Spectral Scheme–Synthesis–Grassmannian Correspondence Theorem:**
Given `W * N^r = 0` with minimal positive annihilating order `r > 0` and faithful density `p > 0`:
1. `Ann(W) = (t^r)`
2. `JetAlgebra r ≃ₗ[ℝ] ℝ[t] / Ann(W)`
3. `ℝ[t] / Ann(W) ≃ₗ[ℝ] im(S)`
4. `ℝ^r / ker S ≃ₗ[ℝ] im(S)`
5. `dim(im S) = r`
6. `ker(S* K_ρ S) = ker S` -/
theorem cyclic_scheme_synthesis_grassmannian_correspondence
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (W N : Matrix ι ι ℝ) (r : ℕ) (hr : 0 < r)
    (hnil : W * N ^ r = 0) (hmin : ∀ m < r, W * N ^ m ≠ 0)
    (p : ι → ℝ) (hp : ∀ i, 0 < p i) :
    relAnnihilator W N = Ideal.span {Polynomial.X ^ r} ∧
    Nonempty (JetAlgebra r ≃ₗ[ℝ] (Polynomial ℝ ⧸ (relAnnihilator W N).restrictScalars ℝ)) ∧
    Nonempty ((Polynomial ℝ ⧸ (relAnnihilator W N).restrictScalars ℝ) ≃ₗ[ℝ]
      LinearMap.range (krylovSynthesis W N r)) ∧
    Nonempty (((Fin r → ℝ) ⧸ LinearMap.ker (krylovSynthesis W N r)) ≃ₗ[ℝ]
      LinearMap.range (krylovSynthesis W N r)) ∧
    Module.finrank ℝ (LinearMap.range (krylovSynthesis W N r)) = r ∧
    LinearMap.ker (Matrix.toLin' (gram p (fun j : Fin r => W * N ^ (j : ℕ)))) =
      LinearMap.ker (krylovSynthesis W N r) := by
  have hann : relAnnihilator W N = Ideal.span {Polynomial.X ^ r} :=
    relAnnihilator_eq_span_X_pow_of_minOrder W N r hr hnil hmin
  obtain ⟨hiso1, hiso2⟩ := cyclic_scheme_synthesis_iso W N r hr hnil
  have hker_bot : LinearMap.ker (krylovSynthesis W N r) = ⊥ :=
    krylovSynthesis_ker_eq_bot_of_minOrder W N r hr hnil hmin
  have hinj : Function.Injective (krylovSynthesis W N r) :=
    LinearMap.ker_eq_bot.mp hker_bot
  have hEquivRange : (Fin r → ℝ) ≃ₗ[ℝ] LinearMap.range (krylovSynthesis W N r) :=
    LinearEquiv.ofInjective (krylovSynthesis W N r) hinj
  have hfinrank : Module.finrank ℝ (LinearMap.range (krylovSynthesis W N r)) = r := by
    rw [← hEquivRange.finrank_eq, Module.finrank_fin_fun]
  obtain ⟨e_poly⟩ := id hiso1
  have hJetEquiv : Nonempty (JetAlgebra r ≃ₗ[ℝ]
      (Polynomial ℝ ⧸ (relAnnihilator W N).restrictScalars ℝ)) :=
    ⟨(jetAlgebraEquivFin r).trans (hEquivRange.trans e_poly.symm)⟩
  have hSynEq : synthesisLinear (fun j : Fin r => W * N ^ (j : ℕ)) = krylovSynthesis W N r := by
    ext1 v
    rfl
  have hKerGram : LinearMap.ker (Matrix.toLin' (gram p (fun j : Fin r => W * N ^ (j : ℕ)))) =
      LinearMap.ker (krylovSynthesis W N r) := by
    rw [ker_bkm_gram_linear_eq_ker_synthesis p hp (fun j : Fin r => W * N ^ (j : ℕ)), hSynEq]
  exact ⟨hann, hJetEquiv, hiso1, hiso2, hfinrank, hKerGram⟩

end InfoGeometry.Physics.SynthesisUniversalQuotient
