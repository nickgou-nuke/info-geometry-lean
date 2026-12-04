/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import Mathlib.Analysis.CStarAlgebra.GelfandNaimarkSegal
import Mathlib.Analysis.CStarAlgebra.ContinuousLinearMap
import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.InnerProductSpace.TensorProduct
import InfoGeometry.Algebra.Z2GradedKoszulTensor
import InfoGeometry.OperatorAlgebra.GNSMathlibBridge
import InfoGeometry.OperatorAlgebra.PositiveLinearMapGNSVacuum
/-! # Graded $C^*$-Norm Lattice (`‖·‖_min ≤ ‖·‖_max`)
Even states, Koszul product functionals, the `M₂(ℂ)` odd-odd counterexample, spatial graded GNS
product representations, `GradedCStarSeminorm` (`‖·‖_min ≤ ‖·‖_max`), `BUCKET 2` minimality, and `BUCKET 3` boundaries. -/
set_option autoImplicit false
noncomputable section
open scoped ComplexOrder InnerProductSpace DirectSum TensorProduct Matrix MatrixOrder Matrix.Norms.L2Operator
open Complex ContinuousLinearMap UniformSpace Completion InfoGeometry.Algebra.Z2GradedKoszulTensor
  InfoGeometry.OperatorAlgebra.GNSMathlibBridge InfoGeometry.OperatorAlgebra.PositiveLinearMapGNSVacuum
namespace InfoGeometry.OperatorAlgebra.GradedCStarNormLattice
private theorem zmod2_cases (i : ZMod 2) : i = 0 ∨ i = 1 := by fin_cases i <;> [exact Or.inl rfl; exact Or.inr rfl]
private theorem zmod2_one_add_one : (1 : ZMod 2) + 1 = 0 := by decide
/-! ## Section 1: Even States, Parity Isometry, and Graded Product Functional -/
section EvenStatesAndProductFunctional
variable {A : Type*} [Ring A] [Algebra ℂ A] (𝒜 : ZMod 2 → Submodule ℂ A) [GradedAlgebra 𝒜]
variable {B : Type*} [Ring B] [Algebra ℂ B] (ℬ : ZMod 2 → Submodule ℂ B) [GradedAlgebra ℬ]
/-- A functional `φ` on a `ZMod 2`-graded algebra `𝒜` is even if `φ ∘ parityAut 𝒜 = φ`. -/
def IsEvenState (φ : A →ₗ[ℂ] ℂ) : Prop := ∀ a : A, φ (parityAut 𝒜 a) = φ a
theorem isEvenState_odd_eq_zero {𝒜 : ZMod 2 → Submodule ℂ A} [GradedAlgebra 𝒜] {φ : A →ₗ[ℂ] ℂ} (hφ : IsEvenState 𝒜 φ) {a : A} (ha : a ∈ 𝒜 1) : φ a = 0 :=
  have hneg : -φ a = φ a := by rw [← map_neg, ← parityAut_odd 𝒜 ha]; exact hφ a
  (mul_eq_zero.mp (by rw [two_mul]; nth_rw 1 [← hneg]; exact neg_add_cancel _ : (2 : ℂ) * φ a = 0)).resolve_left (by norm_num)
theorem isEvenState_iff_odd_eq_zero (φ : A →ₗ[ℂ] ℂ) : IsEvenState 𝒜 φ ↔ ∀ {a : A}, a ∈ 𝒜 1 → φ a = 0 := by
  refine ⟨fun h {a} ha => isEvenState_odd_eq_zero h ha, fun h a => ?_⟩
  induction a using DirectSum.Decomposition.inductionOn 𝒜 with
  | zero => simp
  | add _ _ hx hy => simp only [map_add, hx, hy]
  | homogeneous x => rename_i i; rcases zmod2_cases i with rfl | rfl <;> [rw [parityAut_even 𝒜 x.2]; rw [parityAut_odd 𝒜 x.2, map_neg, h x.2, neg_zero]]
/-- Upgrades `parityAut 𝒜` to a `ℂ`-linear `*`-algebra automorphism when `𝒜` is `*`-graded. -/
def parityAutStarAlgEquiv [StarRing A] (h𝒜 : IsZ2GradedStarAlgebra 𝒜) : A ≃⋆ₐ[ℂ] A := { parityAut 𝒜 with map_smul' := map_smul (parityAut 𝒜), map_star' := parityAut_star 𝒜 h𝒜 }
theorem parityAut_norm_eq {A : Type*} [CStarAlgebra A] (𝒜 : ZMod 2 → Submodule ℂ A) [GradedAlgebra 𝒜] (h𝒜 : IsZ2GradedStarAlgebra 𝒜) (a : A) : ‖parityAut 𝒜 a‖ = ‖a‖ := StarAlgEquiv.norm_map (parityAutStarAlgEquiv 𝒜 h𝒜) a
/-- The graded product functional `(a ᵍ⊗ₜ b) ↦ φ₁ a * φ₂ b` on `𝒜 ᵍ⊗[ℂ] ℬ`. -/
def gradedProductFunctional (φ₁ : A →ₗ[ℂ] ℂ) (φ₂ : B →ₗ[ℂ] ℂ) : (𝒜 ᵍ⊗[ℂ] ℬ) →ₗ[ℂ] ℂ := (LinearMap.mul' ℂ ℂ) ∘ₗ (TensorProduct.map φ₁ φ₂) ∘ₗ (GradedTensorProduct.of ℂ 𝒜 ℬ).symm.toLinearMap
@[simp] theorem gradedProductFunctional_tmul (φ₁ : A →ₗ[ℂ] ℂ) (φ₂ : B →ₗ[ℂ] ℂ) (a : A) (b : B) : gradedProductFunctional 𝒜 ℬ φ₁ φ₂ (a ᵍ⊗ₜ[ℂ] b) = φ₁ a * φ₂ b := rfl
@[simp] theorem gradedProductFunctional_one (φ₁ : A →ₗ[ℂ] ℂ) (φ₂ : B →ₗ[ℂ] ℂ) : gradedProductFunctional 𝒜 ℬ φ₁ φ₂ 1 = φ₁ 1 * φ₂ 1 := rfl
end EvenStatesAndProductFunctional
/-! ## Section 2: Odd-Odd Counterexample on `M₂(ℂ)` (`matrixSuperGrading ℂ`) -/
section Counterexample
open InfoGeometry.Algebra.SupermatrixKoszul
/-- Explicit `Matrix (Fin 2) (Fin 2) ℂ` noncommutativity witness. -/
theorem matrix2_complex_noncomm_witness : (evenBlock (1 : ℂ) 0) * (oddBlock (1 : ℂ) 0) ≠ (oddBlock (1 : ℂ) 0) * (evenBlock (1 : ℂ) 0) := by intro h; have h01 := congrFun (congrFun h 0) 1; simp [evenBlock, oddBlock, Matrix.mul_apply, Fin.sum_univ_two] at h01
theorem matrixSuperGrading_complex_isZ2GradedStarAlgebra : IsZ2GradedStarAlgebra (matrixSuperGrading ℂ) := by
  refine isZ2GradedStarAlgebra_involutionGrading (matrixParityAlgEquiv ℂ) fun M => ?_; ext i j; fin_cases i <;> fin_cases j <;> simp [matrixParityAlgEquiv, parityBlock, Matrix.mul_apply, Matrix.vecMul, dotProduct, Fin.sum_univ_two, Matrix.star_apply]
private def plusVec : Fin 2 → ℂ := ![((1 / Real.sqrt 2 : ℝ) : ℂ), ((1 / Real.sqrt 2 : ℝ) : ℂ)]
/-- Pure vector state `M ↦ ⟨plusVec, M plusVec⟩` on `Matrix (Fin 2) (Fin 2) ℂ`. -/
def plusVectorState : Matrix (Fin 2) (Fin 2) ℂ →ₚ[ℂ] ℂ := PositiveLinearMap.mk₀
  { toFun := fun M => star plusVec ⬝ᵥ (M *ᵥ plusVec), map_add' := fun _ _ => by simp only [Matrix.add_mulVec, dotProduct_add]
    map_smul' := fun _ _ => by simp only [Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul, RingHom.id_apply] } (fun _ hM => (Matrix.nonneg_iff_posSemidef.mp hM).dotProduct_mulVec_nonneg plusVec)
private theorem half_sqrt2_sq : ((1 / Real.sqrt 2 : ℝ) : ℂ) * ((1 / Real.sqrt 2 : ℝ) : ℂ) + ((1 / Real.sqrt 2 : ℝ) : ℂ) * ((1 / Real.sqrt 2 : ℝ) : ℂ) = 1 := by
  have hs : (Real.sqrt 2) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  exact_mod_cast (by field_simp [Real.sqrt_ne_zero'.mpr (by norm_num : (0 : ℝ) < 2)]; linarith [hs] : (1 / Real.sqrt 2 : ℝ) * (1 / Real.sqrt 2) + (1 / Real.sqrt 2) * (1 / Real.sqrt 2) = 1)
theorem plusVectorState_one : plusVectorState 1 = 1 := by change star plusVec ⬝ᵥ ((1 : Matrix (Fin 2) (Fin 2) ℂ) *ᵥ plusVec) = 1; simp only [Matrix.one_mulVec, dotProduct, Fin.sum_univ_two, plusVec, Matrix.cons_val_zero, Matrix.cons_val_one, Pi.star_apply, Complex.star_def, Complex.conj_ofReal]; exact half_sqrt2_sq
theorem plusVectorState_oddBlock : plusVectorState (oddBlock (1 : ℂ) 1) = 1 := by change star plusVec ⬝ᵥ (oddBlock (1 : ℂ) 1 *ᵥ plusVec) = 1; simp only [dotProduct, Matrix.mulVec, oddBlock, Fin.sum_univ_two, plusVec, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.of_apply, Pi.star_apply, Complex.star_def, Complex.conj_ofReal, zero_mul, one_mul, zero_add, add_zero]; exact half_sqrt2_sq
theorem plusVectorState_not_even : ¬ IsEvenState (matrixSuperGrading ℂ) plusVectorState.toLinearMap := by intro hEven; have h0 := isEvenState_odd_eq_zero hEven (oddBlock_mem_matrixSuperGrading_odd (1 : ℂ) 1); change plusVectorState (oddBlock (1 : ℂ) 1) = 0 at h0; rw [plusVectorState_oddBlock] at h0; exact one_ne_zero h0
private lemma oddBlock11_star : star (oddBlock (1 : ℂ) 1) = oddBlock 1 1 := by ext i j; fin_cases i <;> fin_cases j <;> simp [oddBlock]
private lemma oddBlock11_sq : oddBlock (1 : ℂ) 1 * oddBlock 1 1 = 1 := by ext i j; fin_cases i <;> fin_cases j <;> simp [oddBlock, Matrix.mul_apply, Fin.sum_univ_two]
/-- Product of two non-even states on `M₂(ℂ) ᵍ⊗[ℂ] M₂(ℂ)` fails `star`-preservation. -/
theorem odd_odd_product_not_star_preserving :
    gradedProductFunctional (matrixSuperGrading ℂ) (matrixSuperGrading ℂ) plusVectorState.toLinearMap plusVectorState.toLinearMap (star ((oddBlock (1 : ℂ) 1) ᵍ⊗ₜ[ℂ] (oddBlock (1 : ℂ) 1))) ≠
      star (gradedProductFunctional (matrixSuperGrading ℂ) (matrixSuperGrading ℂ) plusVectorState.toLinearMap plusVectorState.toLinearMap ((oddBlock (1 : ℂ) 1) ᵍ⊗ₜ[ℂ] (oddBlock (1 : ℂ) 1))) := by
  let : StarRing (matrixSuperGrading ℂ ᵍ⊗[ℂ] matrixSuperGrading ℂ) := koszulStarRing matrixSuperGrading_complex_isZ2GradedStarAlgebra matrixSuperGrading_complex_isZ2GradedStarAlgebra
  intro hEq; have hx := oddBlock_mem_matrixSuperGrading_odd (1 : ℂ) 1
  have hsz : star ((oddBlock (1 : ℂ) 1) ᵍ⊗ₜ[ℂ] (oddBlock (1 : ℂ) 1) : matrixSuperGrading ℂ ᵍ⊗[ℂ] matrixSuperGrading ℂ) = -((oddBlock 1 1) ᵍ⊗ₜ[ℂ] (oddBlock 1 1)) := by rw [koszulStar_tmul_homogeneous hx hx, oddBlock11_star]; simp [ZMod.val_one]
  rw [hsz, map_neg, gradedProductFunctional_tmul] at hEq; change -(plusVectorState (oddBlock 1 1) * plusVectorState (oddBlock 1 1)) = star (plusVectorState (oddBlock 1 1) * plusVectorState (oddBlock 1 1)) at hEq; rw [plusVectorState_oddBlock] at hEq; norm_num at hEq
/-- The same odd-odd product functional fails positivity on `star w * w` for `w = 1 + I • (x ᵍ⊗ₜ x)`. -/
theorem odd_odd_product_not_positive :
    let w : matrixSuperGrading ℂ ᵍ⊗[ℂ] matrixSuperGrading ℂ := 1 + Complex.I • ((oddBlock (1 : ℂ) 1) ᵍ⊗ₜ[ℂ] (oddBlock (1 : ℂ) 1))
    ¬ (0 ≤ gradedProductFunctional (matrixSuperGrading ℂ) (matrixSuperGrading ℂ) plusVectorState.toLinearMap plusVectorState.toLinearMap (star w * w)) := by
  let : StarRing (matrixSuperGrading ℂ ᵍ⊗[ℂ] matrixSuperGrading ℂ) := koszulStarRing matrixSuperGrading_complex_isZ2GradedStarAlgebra matrixSuperGrading_complex_isZ2GradedStarAlgebra
  let : StarModule ℂ (matrixSuperGrading ℂ ᵍ⊗[ℂ] matrixSuperGrading ℂ) := koszulStarModule matrixSuperGrading_complex_isZ2GradedStarAlgebra matrixSuperGrading_complex_isZ2GradedStarAlgebra
  have hx := oddBlock_mem_matrixSuperGrading_odd (1 : ℂ) 1; let z : matrixSuperGrading ℂ ᵍ⊗[ℂ] matrixSuperGrading ℂ := (oddBlock 1 1) ᵍ⊗ₜ[ℂ] (oddBlock 1 1)
  have hz_star : star z = -z := by dsimp [z]; rw [koszulStar_tmul_homogeneous hx hx, oddBlock11_star]; simp [ZMod.val_one]
  have hz_sq : z * z = -1 := by dsimp [z]; rw [GradedTensorProduct.tmul_coe_mul_coe_tmul (matrixSuperGrading ℂ) (matrixSuperGrading ℂ) (oddBlock 1 1) ⟨oddBlock 1 1, hx⟩ ⟨oddBlock 1 1, hx⟩ (oddBlock 1 1), oddBlock11_sq, unitsNegOne_uzpow_smul (R := ℂ)]; simp [ZMod.val_one]; rfl
  have hw_star : star ((1 : matrixSuperGrading ℂ ᵍ⊗[ℂ] matrixSuperGrading ℂ) + Complex.I • z) = 1 + Complex.I • z := by rw [star_add, star_one, star_smul, Complex.star_def, Complex.conj_I, hz_star, neg_smul, smul_neg, neg_neg]
  intro w hnonneg; dsimp only [w] at hnonneg
  rw [show (1 : matrixSuperGrading ℂ ᵍ⊗[ℂ] matrixSuperGrading ℂ) + Complex.I • ((oddBlock (1 : ℂ) 1) ᵍ⊗ₜ[ℂ] (oddBlock (1 : ℂ) 1)) = 1 + Complex.I • z from rfl, hw_star] at hnonneg
  simp only [mul_add, add_mul, one_mul, mul_one, Algebra.smul_mul_assoc, Algebra.mul_smul_comm, hz_sq] at hnonneg
  dsimp only [z] at hnonneg; simp only [map_add, map_smul, gradedProductFunctional_one, gradedProductFunctional_tmul, map_neg, smul_eq_mul] at hnonneg
  have h1 : plusVectorState.toLinearMap 1 = 1 := plusVectorState_one; have h2 : plusVectorState.toLinearMap (oddBlock 1 1) = 1 := plusVectorState_oddBlock
  rw [h1, h2] at hnonneg; have him := (Complex.nonneg_iff.mp hnonneg).2; simp at him; norm_num at him
end Counterexample

/-! ## Section 3: Spatial Graded GNS Product Representation & Even Product States -/
section SpatialGNSAndProductStates
section CompletionHelpers
variable {E : Type*} [UniformSpace E] [AddCommGroup E] [IsUniformAddGroup E] [Module ℂ E] [UniformContinuousConstSMul ℂ E]
private theorem completion_mul_clm (g f : E →L[ℂ] E) : (g * f).completion = g.completion * f.completion := by ext x; induction x using Completion.induction_on with | hp => exact isClosed_eq (g * f).completion.continuous (g.completion * f.completion).continuous | ih x => simp [ContinuousLinearMap.mul_def]
private theorem completion_id_clm : (ContinuousLinearMap.id ℂ E).completion = ContinuousLinearMap.id ℂ (Completion E) := by ext x; induction x using Completion.induction_on with | hp => exact isClosed_eq (ContinuousLinearMap.id ℂ E).completion.continuous continuous_id | ih x => simp
variable {F : Type*} [UniformSpace F] [AddCommGroup F] [IsUniformAddGroup F] [Module ℂ F] [UniformContinuousConstSMul ℂ F]
private theorem completion_add_clm (f g : E →L[ℂ] F) : (f + g).completion = f.completion + g.completion := by ext x; induction x using Completion.induction_on with | hp => exact isClosed_eq (f + g).completion.continuous (f.completion + g.completion).continuous | ih x => simp [Completion.coe_add]
private theorem completion_smul_clm (c : ℂ) (f : E →L[ℂ] F) : (c • f).completion = c • f.completion := by ext x; induction x using Completion.induction_on with | hp => exact isClosed_eq (c • f).completion.continuous (c • f.completion).continuous | ih x => simp [Completion.coe_smul]
private theorem completion_zero_clm : (0 : E →L[ℂ] F).completion = 0 := by rw [← zero_smul ℂ (0 : E →L[ℂ] F), completion_smul_clm, zero_smul]
end CompletionHelpers
private theorem mapL_neg_right {E F G H : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [NormedAddCommGroup F] [InnerProductSpace ℂ F] [NormedAddCommGroup G] [InnerProductSpace ℂ G] [NormedAddCommGroup H] [InnerProductSpace ℂ H] (f : E →L[ℂ] F) (g : G →L[ℂ] H) :
    TensorProduct.mapL f (-g) = -(TensorProduct.mapL f g) := by rw [← neg_one_smul ℂ g, TensorProduct.mapL_smul_right]; exact neg_one_smul ℂ (TensorProduct.mapL f g)
private theorem mapL_completion_adjoint {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E] [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F] (S : E →L[ℂ] E) (T : F →L[ℂ] F) :
    star (TensorProduct.mapL S T).completion = (TensorProduct.mapL (star S) (star T)).completion := by
  rw [star_eq_adjoint, eq_comm]; refine (eq_adjoint_iff _ _).mpr fun x y => ?_; induction x, y using Completion.induction_on₂ with
  | hp => exact isClosed_eq (continuous_inner.comp (((TensorProduct.mapL (star S) (star T)).completion.continuous.comp continuous_fst).prodMk continuous_snd)) (continuous_inner.comp (continuous_fst.prodMk ((TensorProduct.mapL S T).completion.continuous.comp continuous_snd)))
  | ih x y => induction x using TensorProduct.inductionOn with
      | add _ _ h₁ h₂ => simp only [Completion.coe_add, map_add, inner_add_left, h₁, h₂]
      | tmul _ _ => induction y using TensorProduct.inductionOn with
          | add _ _ h₁ h₂ => simp only [Completion.coe_add, map_add, inner_add_right, h₁, h₂]
          | tmul _ _ => simp only [completion_apply_coe, TensorProduct.mapL_tmul, Completion.inner_coe, TensorProduct.inner_tmul, star_eq_adjoint, adjoint_inner_left]
private theorem clm_half_proj_alg {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E] {V : E →L[ℂ] E} (hV : V * V = 1) (hVs : star V = V) :
    ((1 / 2 : ℂ) • (1 + V)) + ((1 / 2 : ℂ) • (1 - V)) = 1 ∧ ((1 / 2 : ℂ) • (1 + V)) * ((1 / 2 : ℂ) • (1 + V)) = (1 / 2 : ℂ) • (1 + V) ∧ ((1 / 2 : ℂ) • (1 - V)) * ((1 / 2 : ℂ) • (1 - V)) = (1 / 2 : ℂ) • (1 - V) ∧
      ((1 / 2 : ℂ) • (1 + V)) * ((1 / 2 : ℂ) • (1 - V)) = 0 ∧ ((1 / 2 : ℂ) • (1 - V)) * ((1 / 2 : ℂ) • (1 + V)) = 0 ∧ star ((1 / 2 : ℂ) • (1 + V)) = (1 / 2 : ℂ) • (1 + V) ∧ star ((1 / 2 : ℂ) • (1 - V)) = (1 / 2 : ℂ) • (1 - V) := by
  have hhs : star (1 / 2 : ℂ) = 1 / 2 := by norm_num
  have h1 : (1 + V) + (1 - V) = (2 : ℂ) • (1 : E →L[ℂ] E) := by rw [two_smul]; abel
  have h2 : (1 + V) * (1 + V) = (2 : ℂ) • (1 + V) := by rw [show (1 + V) * (1 + V) = 1 + V + V + V * V by noncomm_ring, hV, two_smul]; abel
  have h3 : (1 - V) * (1 - V) = (2 : ℂ) • (1 - V) := by rw [show (1 - V) * (1 - V) = 1 - V - V + V * V by noncomm_ring, hV, two_smul]; abel
  have h4 : (1 + V) * (1 - V) = 0 := by rw [show (1 + V) * (1 - V) = 1 - V * V by noncomm_ring, hV, sub_self]
  have h5 : (1 - V) * (1 + V) = 0 := by rw [show (1 - V) * (1 + V) = 1 - V * V by noncomm_ring, hV, sub_self]
  refine ⟨by rw [← smul_add, h1, smul_smul]; norm_num, by rw [Algebra.smul_mul_assoc, Algebra.mul_smul_comm, smul_smul, h2, smul_smul]; norm_num, by rw [Algebra.smul_mul_assoc, Algebra.mul_smul_comm, smul_smul, h3, smul_smul]; norm_num, by rw [Algebra.smul_mul_assoc, Algebra.mul_smul_comm, h4, smul_zero, smul_zero], by rw [Algebra.smul_mul_assoc, Algebra.mul_smul_comm, h5, smul_zero, smul_zero], by rw [star_smul, hhs, star_add, star_one, hVs], by rw [star_smul, hhs, star_sub, star_one, hVs]⟩

section GNSOperators
variable {A : Type*} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A] {𝒜 : ZMod 2 → Submodule ℂ A} [GradedAlgebra 𝒜]

/-- Klein parity unitary `V` on `φ.GNS` induced by an even state `φ`. -/
def parityGNSUnitary (h𝒜 : IsZ2GradedStarAlgebra 𝒜) (φ : A →ₚ[ℂ] ℂ) (hφ : IsEvenState 𝒜 φ.toLinearMap) : φ.GNS →L[ℂ] φ.GNS :=
  ((φ.toPreGNS.toLinearMap ∘ₗ (parityAut 𝒜).toLinearMap ∘ₗ φ.ofPreGNS.toLinearMap).mkContinuous 1 fun x => by
    rw [one_mul, ← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)]
    have hsq : (‖φ.toPreGNS (parityAut 𝒜 (φ.ofPreGNS x))‖ ^ 2 : ℂ) = (‖x‖ ^ 2 : ℂ) := by rw [PositiveLinearMap.preGNS_norm_sq, PositiveLinearMap.preGNS_norm_sq, PositiveLinearMap.ofPreGNS_toPreGNS, ← parityAut_star 𝒜 h𝒜, ← map_mul]; exact hφ _
    exact le_of_eq (by exact_mod_cast hsq)).completion

theorem parityGNSUnitary_apply_coe (h𝒜 : IsZ2GradedStarAlgebra 𝒜) (φ : A →ₚ[ℂ] ℂ) (hφ : IsEvenState 𝒜 φ.toLinearMap) (a : A) : parityGNSUnitary h𝒜 φ hφ (φ.toPreGNS a : φ.GNS) = (φ.toPreGNS (parityAut 𝒜 a) : φ.GNS) := by simp [parityGNSUnitary]
theorem parityGNSUnitary_sq (h𝒜 : IsZ2GradedStarAlgebra 𝒜) (φ : A →ₚ[ℂ] ℂ) (hφ : IsEvenState 𝒜 φ.toLinearMap) : parityGNSUnitary h𝒜 φ hφ * parityGNSUnitary h𝒜 φ hφ = 1 := by
  ext x; induction x using Completion.induction_on with
  | hp => exact isClosed_eq ((parityGNSUnitary h𝒜 φ hφ).continuous.comp (parityGNSUnitary h𝒜 φ hφ).continuous) continuous_id
  | ih x => change parityGNSUnitary h𝒜 φ hφ (parityGNSUnitary h𝒜 φ hφ (φ.toPreGNS (φ.ofPreGNS x) : φ.GNS)) = (φ.toPreGNS (φ.ofPreGNS x) : φ.GNS); rw [parityGNSUnitary_apply_coe, parityGNSUnitary_apply_coe, parityAut_involutive 𝒜]
theorem parityGNSUnitary_star (h𝒜 : IsZ2GradedStarAlgebra 𝒜) (φ : A →ₚ[ℂ] ℂ) (hφ : IsEvenState 𝒜 φ.toLinearMap) : star (parityGNSUnitary h𝒜 φ hφ) = parityGNSUnitary h𝒜 φ hφ := by
  rw [star_eq_adjoint, eq_comm]; refine (eq_adjoint_iff _ _).mpr fun x y => ?_; induction x, y using Completion.induction_on₂ with
  | hp => exact isClosed_eq (continuous_inner.comp (((parityGNSUnitary h𝒜 φ hφ).continuous.comp continuous_fst).prodMk continuous_snd)) (continuous_inner.comp (continuous_fst.prodMk ((parityGNSUnitary h𝒜 φ hφ).continuous.comp continuous_snd)))
  | ih x y => have hx : (x : φ.GNS) = (φ.toPreGNS (φ.ofPreGNS x) : φ.GNS) := by simp
              have hy : (y : φ.GNS) = (φ.toPreGNS (φ.ofPreGNS y) : φ.GNS) := by simp
              rw [hx, hy, parityGNSUnitary_apply_coe, parityGNSUnitary_apply_coe, Completion.inner_coe, Completion.inner_coe, PositiveLinearMap.preGNS_inner_def, PositiveLinearMap.preGNS_inner_def]; simp only [PositiveLinearMap.ofPreGNS_toPreGNS]
              have h1 : φ (star (parityAut 𝒜 (φ.ofPreGNS x)) * φ.ofPreGNS y) = φ (parityAut 𝒜 (star (parityAut 𝒜 (φ.ofPreGNS x)) * φ.ofPreGNS y)) := (hφ _).symm; rw [h1, map_mul, parityAut_star 𝒜 h𝒜, parityAut_involutive 𝒜]
theorem parityGNSUnitary_mul_gns (h𝒜 : IsZ2GradedStarAlgebra 𝒜) (φ : A →ₚ[ℂ] ℂ) (hφ : IsEvenState 𝒜 φ.toLinearMap) (a : A) : parityGNSUnitary h𝒜 φ hφ * φ.gnsStarAlgHom a = φ.gnsStarAlgHom (parityAut 𝒜 a) * parityGNSUnitary h𝒜 φ hφ := by
  ext x; induction x using Completion.induction_on with
  | hp => exact isClosed_eq ((parityGNSUnitary h𝒜 φ hφ).continuous.comp (φ.gnsStarAlgHom a).continuous) ((φ.gnsStarAlgHom (parityAut 𝒜 a)).continuous.comp (parityGNSUnitary h𝒜 φ hφ).continuous)
  | ih x => have hx : (x : φ.GNS) = (φ.toPreGNS (φ.ofPreGNS x) : φ.GNS) := by simp
            change parityGNSUnitary h𝒜 φ hφ (φ.gnsNonUnitalStarAlgHom a x) = φ.gnsNonUnitalStarAlgHom (parityAut 𝒜 a) (parityGNSUnitary h𝒜 φ hφ x)
            rw [hx, PositiveLinearMap.gnsNonUnitalStarAlgHom_apply_coe, PositiveLinearMap.leftMulMapPreGNS_apply, PositiveLinearMap.ofPreGNS_toPreGNS, parityGNSUnitary_apply_coe, parityGNSUnitary_apply_coe, PositiveLinearMap.gnsNonUnitalStarAlgHom_apply_coe, PositiveLinearMap.leftMulMapPreGNS_apply, PositiveLinearMap.ofPreGNS_toPreGNS, map_mul]
theorem parityGNSUnitary_cyclicVector (h𝒜 : IsZ2GradedStarAlgebra 𝒜) (φ : A →ₚ[ℂ] ℂ) (hφ : IsEvenState 𝒜 φ.toLinearMap) : parityGNSUnitary h𝒜 φ hφ (cyclicVector φ) = cyclicVector φ := by rw [cyclicVector, parityGNSUnitary_apply_coe, map_one]
end GNSOperators
section ProductRep
variable {A : Type*} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A] {𝒜 : ZMod 2 → Submodule ℂ A} [GradedAlgebra 𝒜]
variable {B : Type*} [CStarAlgebra B] [PartialOrder B] [StarOrderedRing B] {ℬ : ZMod 2 → Submodule ℂ B} [GradedAlgebra ℬ]

omit [PartialOrder A] [StarOrderedRing A] in private def gradedLeftProjHom {H₁ : Type*} [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁] [CompleteSpace H₁] (ρ₁ : A →⋆ₐ[ℂ] (H₁ →L[ℂ] H₁)) (H₂ : Type*) [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂] [CompleteSpace H₂] :
    A →⋆ₐ[ℂ] (Completion (H₁ ⊗[ℂ] H₂) →L[ℂ] Completion (H₁ ⊗[ℂ] H₂)) :=
  { toFun := fun a => (TensorProduct.mapL (ρ₁ a) (1 : H₂ →L[ℂ] H₂)).completion
    map_one' := by simp only [map_one, one_def, TensorProduct.mapL_id_id, completion_id_clm], map_mul' := fun _ _ => by simp only [map_mul]; conv_lhs => rw [← one_mul (1 : H₂ →L[ℂ] H₂), TensorProduct.mapL_mul, completion_mul_clm]; rfl
    map_zero' := by simp only [map_zero, TensorProduct.mapL_zero_left, completion_zero_clm], map_add' := fun _ _ => by simp only [map_add, TensorProduct.mapL_add_left, completion_add_clm]
    commutes' := fun _ => by simp only [Algebra.algebraMap_eq_smul_one, map_smul, map_one, TensorProduct.mapL_smul_left, completion_smul_clm, one_def, TensorProduct.mapL_id_id, completion_id_clm], map_star' := fun _ => by rw [mapL_completion_adjoint, map_star, star_one] }
private def gradedGNSLeftHom (φ₁ : A →ₚ[ℂ] ℂ) (H₂ : Type*) [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂] [CompleteSpace H₂] : A →⋆ₐ[ℂ] (Completion (φ₁.GNS ⊗[ℂ] H₂) →L[ℂ] Completion (φ₁.GNS ⊗[ℂ] H₂)) := gradedLeftProjHom φ₁.gnsStarAlgHom H₂
private theorem gradedLeftProjHom_apply {H₁ : Type*} [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁] [CompleteSpace H₁] (ρ₁ : A →⋆ₐ[ℂ] (H₁ →L[ℂ] H₁)) (H₂ : Type*) [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂] [CompleteSpace H₂] (a : A) :
    gradedLeftProjHom ρ₁ H₂ a = (TensorProduct.mapL (ρ₁ a) (1 : H₂ →L[ℂ] H₂)).completion := rfl
omit [PartialOrder B] [StarOrderedRing B] in private def gradedRightProjHom {H₁ H₂ : Type*} [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁] [CompleteSpace H₁] [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂] [CompleteSpace H₂]
    (hℬ : IsZ2GradedStarAlgebra ℬ) (V₁ : H₁ →L[ℂ] H₁) (hV₁sq : V₁ * V₁ = 1) (hV₁s : star V₁ = V₁) (ρ₂ : B →⋆ₐ[ℂ] (H₂ →L[ℂ] H₂)) : B →⋆ₐ[ℂ] (Completion (H₁ ⊗[ℂ] H₂) →L[ℂ] Completion (H₁ ⊗[ℂ] H₂)) :=
  let Pplus : H₁ →L[ℂ] H₁ := (1 / 2 : ℂ) • (1 + V₁); let Pminus : H₁ →L[ℂ] H₁ := (1 / 2 : ℂ) • (1 - V₁); have hAlg := clm_half_proj_alg hV₁sq hV₁s
  { toFun := fun b => (TensorProduct.mapL Pplus (ρ₂ b)).completion + (TensorProduct.mapL Pminus (ρ₂ (parityAut ℬ b))).completion
    map_one' := by simp only [map_one]; rw [← completion_add_clm, ← TensorProduct.mapL_add_left]; dsimp only [Pplus, Pminus]; rw [hAlg.1]; simp only [one_def, TensorProduct.mapL_id_id, completion_id_clm]
    map_mul' _ _ := by simp only [map_mul, add_mul, mul_add]; simp only [← completion_mul_clm, ← TensorProduct.mapL_mul]; dsimp only [Pplus, Pminus]; rw [hAlg.2.1, hAlg.2.2.1, hAlg.2.2.2.1, hAlg.2.2.2.2.1]; simp only [TensorProduct.mapL_zero_left, completion_zero_clm, add_zero, zero_add]
    map_zero' := by simp only [map_zero, TensorProduct.mapL_zero_right, completion_zero_clm, add_zero], map_add' := fun _ _ => by simp only [map_add, TensorProduct.mapL_add_right, completion_add_clm]; abel
    commutes' _ := by simp only [Algebra.algebraMap_eq_smul_one, map_smul, map_one, TensorProduct.mapL_smul_right, completion_smul_clm, ← smul_add, ← completion_add_clm, ← TensorProduct.mapL_add_left]; dsimp only [Pplus, Pminus]; rw [hAlg.1]; simp only [one_def, TensorProduct.mapL_id_id, completion_id_clm]
    map_star' b := by rw [map_star, parityAut_star ℬ hℬ, map_star, show star ((TensorProduct.mapL Pplus (ρ₂ b)).completion + (TensorProduct.mapL Pminus (ρ₂ (parityAut ℬ b))).completion) = star (TensorProduct.mapL Pplus (ρ₂ b)).completion + star (TensorProduct.mapL Pminus (ρ₂ (parityAut ℬ b))).completion from ContinuousLinearMap.adjoint.map_add _ _, mapL_completion_adjoint Pplus (ρ₂ b), mapL_completion_adjoint Pminus (ρ₂ (parityAut ℬ b))]; dsimp only [Pplus, Pminus]; rw [hAlg.2.2.2.2.2.1, hAlg.2.2.2.2.2.2] }
private def gradedGNSRightHom (h𝒜 : IsZ2GradedStarAlgebra 𝒜) (hℬ : IsZ2GradedStarAlgebra ℬ) (φ₁ : A →ₚ[ℂ] ℂ) (φ₂ : B →ₚ[ℂ] ℂ) (hφ₁ : IsEvenState 𝒜 φ₁.toLinearMap) : B →⋆ₐ[ℂ] (Completion (φ₁.GNS ⊗[ℂ] φ₂.GNS) →L[ℂ] Completion (φ₁.GNS ⊗[ℂ] φ₂.GNS)) :=
  gradedRightProjHom hℬ (parityGNSUnitary h𝒜 φ₁ hφ₁) (parityGNSUnitary_sq h𝒜 φ₁ hφ₁) (parityGNSUnitary_star h𝒜 φ₁ hφ₁) φ₂.gnsStarAlgHom
private theorem gradedRightProjHom_apply {H₁ H₂ : Type*} [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁] [CompleteSpace H₁] [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂] [CompleteSpace H₂]
    (hℬ : IsZ2GradedStarAlgebra ℬ) (V₁ : H₁ →L[ℂ] H₁) (hV₁sq : V₁ * V₁ = 1) (hV₁s : star V₁ = V₁) (ρ₂ : B →⋆ₐ[ℂ] (H₂ →L[ℂ] H₂)) (b : B) :
    gradedRightProjHom hℬ V₁ hV₁sq hV₁s ρ₂ b = (TensorProduct.mapL ((1 / 2 : ℂ) • (1 + V₁)) (ρ₂ b)).completion + (TensorProduct.mapL ((1 / 2 : ℂ) • (1 - V₁)) (ρ₂ (parityAut ℬ b))).completion := rfl
private theorem gradedProj_anti {H₁ H₂ : Type*} [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁] [CompleteSpace H₁] [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂] [CompleteSpace H₂]
    (hℬ : IsZ2GradedStarAlgebra ℬ) (ρ₁ : A →⋆ₐ[ℂ] (H₁ →L[ℂ] H₁)) (V₁ : H₁ →L[ℂ] H₁) (hV₁sq : V₁ * V₁ = 1) (hV₁s : star V₁ = V₁) (hV₁_mul : ∀ a, V₁ * ρ₁ a = ρ₁ (parityAut 𝒜 a) * V₁) (ρ₂ : B →⋆ₐ[ℂ] (H₂ →L[ℂ] H₂)) :
    ∀ ⦃i j : ZMod 2⦄ (a : 𝒜 i) (b : ℬ j), gradedLeftProjHom ρ₁ H₂ a * gradedRightProjHom hℬ V₁ hV₁sq hV₁s ρ₂ b = (-1 : ℤˣ) ^ (j * i) • (gradedRightProjHom hℬ V₁ hV₁sq hV₁s ρ₂ b * gradedLeftProjHom ρ₁ H₂ a) := by
  intro i j a b; rcases zmod2_cases i with rfl | rfl
  · rw [mul_zero, uzpow_zero, one_smul]; have hVc : V₁ * ρ₁ (a : A) = ρ₁ (a : A) * V₁ := by simpa [parityAut_even 𝒜 a.2] using hV₁_mul (a : A)
    have hPp : ρ₁ (a : A) * ((1 / 2 : ℂ) • (1 + V₁)) = ((1 / 2 : ℂ) • (1 + V₁)) * ρ₁ (a : A) := by rw [Algebra.mul_smul_comm, Algebra.smul_mul_assoc, mul_add, add_mul, mul_one, one_mul, hVc]
    have hPm : ρ₁ (a : A) * ((1 / 2 : ℂ) • (1 - V₁)) = ((1 / 2 : ℂ) • (1 - V₁)) * ρ₁ (a : A) := by rw [Algebra.mul_smul_comm, Algebra.smul_mul_assoc, mul_sub, sub_mul, mul_one, one_mul, hVc]
    rw [gradedLeftProjHom_apply, gradedRightProjHom_apply]; simp only [mul_add, add_mul, ← completion_mul_clm, ← TensorProduct.mapL_mul, hPp, hPm, mul_one, one_mul]
  · have hVa : ρ₁ (a : A) * V₁ = -(V₁ * ρ₁ (a : A)) := by have h := hV₁_mul (a : A); rw [parityAut_odd 𝒜 a.2, map_neg, neg_mul] at h; rw [h, neg_neg]
    have hPpm : ρ₁ (a : A) * ((1 / 2 : ℂ) • (1 + V₁)) = ((1 / 2 : ℂ) • (1 - V₁)) * ρ₁ (a : A) := by rw [Algebra.mul_smul_comm, Algebra.smul_mul_assoc, mul_add, sub_mul, mul_one, one_mul, hVa, sub_eq_add_neg]
    have hPmp : ρ₁ (a : A) * ((1 / 2 : ℂ) • (1 - V₁)) = ((1 / 2 : ℂ) • (1 + V₁)) * ρ₁ (a : A) := by rw [Algebra.mul_smul_comm, Algebra.smul_mul_assoc, mul_sub, add_mul, mul_one, one_mul, hVa, sub_neg_eq_add]
    rcases zmod2_cases j with rfl | rfl
    · rw [zero_mul, uzpow_zero, one_smul, gradedLeftProjHom_apply, gradedRightProjHom_apply]; simp only [mul_add, add_mul, parityAut_even ℬ b.2, ← completion_mul_clm, ← TensorProduct.mapL_mul, hPpm, hPmp, mul_one, one_mul]; rw [add_comm]
    · rw [mul_one, uzpow_one, Units.neg_smul, one_smul, gradedLeftProjHom_apply, gradedRightProjHom_apply, parityAut_odd ℬ b.2, map_neg, mapL_neg_right, ← neg_one_smul ℂ (TensorProduct.mapL _ _), completion_smul_clm, neg_one_smul]; simp only [mul_add, add_mul, mul_neg, neg_mul, ← completion_mul_clm, ← TensorProduct.mapL_mul, hPpm, hPmp, mul_one, one_mul]; abel
private theorem clm_star_mul {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] (S T : H →L[ℂ] H) : star (S * T) = star T * star S := by
  rw [star_eq_adjoint, star_eq_adjoint, star_eq_adjoint, mul_def, mul_def, ContinuousLinearMap.adjoint_comp]
private def gradedProductProjRep {H₁ H₂ : Type*} [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁] [CompleteSpace H₁] [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂] [CompleteSpace H₂]
    (h𝒜 : IsZ2GradedStarAlgebra 𝒜) (hℬ : IsZ2GradedStarAlgebra ℬ) (ρ₁ : A →⋆ₐ[ℂ] (H₁ →L[ℂ] H₁)) (V₁ : H₁ →L[ℂ] H₁) (hV₁sq : V₁ * V₁ = 1) (hV₁s : star V₁ = V₁) (hV₁_mul : ∀ a, V₁ * ρ₁ a = ρ₁ (parityAut 𝒜 a) * V₁) (ρ₂ : B →⋆ₐ[ℂ] (H₂ →L[ℂ] H₂)) :
    letI : StarRing (𝒜 ᵍ⊗[ℂ] ℬ) := koszulStarRing h𝒜 hℬ; (𝒜 ᵍ⊗[ℂ] ℬ) →⋆ₐ[ℂ] (Completion (H₁ ⊗[ℂ] H₂) →L[ℂ] Completion (H₁ ⊗[ℂ] H₂)) :=
  letI : StarModule ℂ (𝒜 ᵍ⊗[ℂ] ℬ) := koszulStarModule h𝒜 hℬ
  have hAnti := gradedProj_anti hℬ ρ₁ V₁ hV₁sq hV₁s hV₁_mul ρ₂
  let F := GradedTensorProduct.lift 𝒜 ℬ (gradedLeftProjHom ρ₁ H₂).toAlgHom (gradedRightProjHom hℬ V₁ hV₁sq hV₁s ρ₂).toAlgHom hAnti
  { toFun := F, map_one' := F.map_one, map_mul' := F.map_mul, map_zero' := F.map_zero, map_add' := F.map_add, commutes' := F.commutes
    map_star' := fun z => by
      induction z using totalGrading_inductionOn 𝒜 ℬ with
      | zero => simp [F, koszulStar_zero, star_eq_adjoint]
      | add x y hx hy => simp only [koszulStar_add, map_add, hx, hy]; rw [star_eq_adjoint (F x), star_eq_adjoint (F y), star_eq_adjoint (F x + F y)]; exact (ContinuousLinearMap.adjoint.map_add (F x) (F y)).symm
      | tmul a b =>
          rename_i i j; rw [koszulStar_coe_tmul_coe a b, unitsNegOne_uzpow_smul (R := ℂ), map_smul]; dsimp only [F]; rw [GradedTensorProduct.lift_tmul, GradedTensorProduct.lift_tmul, clm_star_mul]; simp only [StarAlgHom.coe_toAlgHom]
          rw [gradedProj_anti hℬ ρ₁ V₁ hV₁sq hV₁s hV₁_mul ρ₂ ⟨star (a : A), h𝒜 i a.2⟩ ⟨star (b : B), hℬ j b.2⟩, unitsNegOne_uzpow_smul (R := ℂ), smul_smul, mul_comm j i, ← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow, one_smul, map_star, map_star] }
/-- Spatial graded GNS product representation on `Completion (φ₁.GNS ⊗[ℂ] φ₂.GNS)`. -/
def gradedProductGNSRep (h𝒜 : IsZ2GradedStarAlgebra 𝒜) (hℬ : IsZ2GradedStarAlgebra ℬ) (φ₁ : A →ₚ[ℂ] ℂ) (φ₂ : B →ₚ[ℂ] ℂ) (hφ₁ : IsEvenState 𝒜 φ₁.toLinearMap) :
    letI : StarRing (𝒜 ᵍ⊗[ℂ] ℬ) := koszulStarRing h𝒜 hℬ; (𝒜 ᵍ⊗[ℂ] ℬ) →⋆ₐ[ℂ] (Completion (φ₁.GNS ⊗[ℂ] φ₂.GNS) →L[ℂ] Completion (φ₁.GNS ⊗[ℂ] φ₂.GNS)) :=
  gradedProductProjRep h𝒜 hℬ φ₁.gnsStarAlgHom (parityGNSUnitary h𝒜 φ₁ hφ₁) (parityGNSUnitary_sq h𝒜 φ₁ hφ₁) (parityGNSUnitary_star h𝒜 φ₁ hφ₁) (parityGNSUnitary_mul_gns h𝒜 φ₁ hφ₁) φ₂.gnsStarAlgHom
private theorem gradedProductProjRep_apply_tmul {H₁ H₂ : Type*} [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁] [CompleteSpace H₁] [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂] [CompleteSpace H₂] (h𝒜 : IsZ2GradedStarAlgebra 𝒜) (hℬ : IsZ2GradedStarAlgebra ℬ) (ρ₁ : A →⋆ₐ[ℂ] (H₁ →L[ℂ] H₁)) (V₁ : H₁ →L[ℂ] H₁) (hV₁sq : V₁ * V₁ = 1) (hV₁s : star V₁ = V₁) (hV₁_mul : ∀ a, V₁ * ρ₁ a = ρ₁ (parityAut 𝒜 a) * V₁) (ρ₂ : B →⋆ₐ[ℂ] (H₂ →L[ℂ] H₂)) (a : A) (b : B) :
    gradedProductProjRep h𝒜 hℬ ρ₁ V₁ hV₁sq hV₁s hV₁_mul ρ₂ (a ᵍ⊗ₜ[ℂ] b) = gradedLeftProjHom ρ₁ H₂ a * gradedRightProjHom hℬ V₁ hV₁sq hV₁s ρ₂ b := GradedTensorProduct.lift_tmul 𝒜 ℬ _ _ (gradedProj_anti hℬ ρ₁ V₁ hV₁sq hV₁s hV₁_mul ρ₂) a b
theorem gradedProductGNSRep_apply_tmul (h𝒜 : IsZ2GradedStarAlgebra 𝒜) (hℬ : IsZ2GradedStarAlgebra ℬ) (φ₁ : A →ₚ[ℂ] ℂ) (φ₂ : B →ₚ[ℂ] ℂ) (hφ₁ : IsEvenState 𝒜 φ₁.toLinearMap) (a : A) (b : B) :
    gradedProductGNSRep h𝒜 hℬ φ₁ φ₂ hφ₁ (a ᵍ⊗ₜ[ℂ] b) = gradedGNSLeftHom φ₁ φ₂.GNS a * gradedGNSRightHom h𝒜 hℬ φ₁ φ₂ hφ₁ b := gradedProductProjRep_apply_tmul h𝒜 hℬ φ₁.gnsStarAlgHom (parityGNSUnitary h𝒜 φ₁ hφ₁) (parityGNSUnitary_sq h𝒜 φ₁ hφ₁) (parityGNSUnitary_star h𝒜 φ₁ hφ₁) (parityGNSUnitary_mul_gns h𝒜 φ₁ hφ₁) φ₂.gnsStarAlgHom a b
private theorem gradedProductProjRep_vector_recovery {H₁ H₂ : Type*} [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁] [CompleteSpace H₁] [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂] [CompleteSpace H₂] (h𝒜 : IsZ2GradedStarAlgebra 𝒜) (hℬ : IsZ2GradedStarAlgebra ℬ) (ρ₁ : A →⋆ₐ[ℂ] (H₁ →L[ℂ] H₁)) (V₁ : H₁ →L[ℂ] H₁) (hV₁sq : V₁ * V₁ = 1) (hV₁s : star V₁ = V₁) (hV₁_mul : ∀ a, V₁ * ρ₁ a = ρ₁ (parityAut 𝒜 a) * V₁) (ρ₂ : B →⋆ₐ[ℂ] (H₂ →L[ℂ] H₂)) (ξ₁ : H₁) (ξ₂ : H₂) (hV₁ξ : V₁ ξ₁ = ξ₁) (ψ₁ : A →ₗ[ℂ] ℂ) (ψ₂ : B →ₗ[ℂ] ℂ) (hψ₁ : ∀ a, ψ₁ a = ⟪ξ₁, ρ₁ a ξ₁⟫_ℂ) (hψ₂ : ∀ b, ψ₂ b = ⟪ξ₂, ρ₂ b ξ₂⟫_ℂ) (z : 𝒜 ᵍ⊗[ℂ] ℬ) :
    ⟪((ξ₁ ⊗ₜ[ℂ] ξ₂ : H₁ ⊗[ℂ] H₂) : Completion (H₁ ⊗[ℂ] H₂)), gradedProductProjRep h𝒜 hℬ ρ₁ V₁ hV₁sq hV₁s hV₁_mul ρ₂ z ((ξ₁ ⊗ₜ[ℂ] ξ₂ : H₁ ⊗[ℂ] H₂) : Completion (H₁ ⊗[ℂ] H₂))⟫_ℂ = gradedProductFunctional 𝒜 ℬ ψ₁ ψ₂ z := by
  let Ω₁₂ : Completion (H₁ ⊗[ℂ] H₂) := (ξ₁ ⊗ₜ[ℂ] ξ₂ : H₁ ⊗[ℂ] H₂); induction z using totalGrading_inductionOn 𝒜 ℬ with
  | zero => simp
  | add _ _ hx hy => simp only [map_add, add_apply, inner_add_right, hx, hy]
  | tmul a b =>
    have hPp : ((1 / 2 : ℂ) • (1 + V₁)) ξ₁ = ξ₁ := by simp only [smul_apply, add_apply, one_apply_eq_self, hV₁ξ, ← two_smul ℂ, smul_smul]; norm_num
    have hPm : ((1 / 2 : ℂ) • (1 - V₁)) ξ₁ = 0 := by simp [hV₁ξ]
    have hR : gradedRightProjHom hℬ V₁ hV₁sq hV₁s ρ₂ (b : B) Ω₁₂ = ((ξ₁ ⊗ₜ[ℂ] ρ₂ (b : B) ξ₂ : H₁ ⊗[ℂ] H₂) : Completion (H₁ ⊗[ℂ] H₂)) := by rw [gradedRightProjHom_apply]; dsimp only [Ω₁₂]; simp only [add_apply, completion_apply_coe, TensorProduct.mapL_tmul, hPp, hPm, TensorProduct.zero_tmul, Completion.coe_zero, add_zero]
    have hLR : gradedProductProjRep h𝒜 hℬ ρ₁ V₁ hV₁sq hV₁s hV₁_mul ρ₂ ((a : A) ᵍ⊗ₜ[ℂ] (b : B)) Ω₁₂ = ((ρ₁ (a : A) ξ₁ ⊗ₜ[ℂ] ρ₂ (b : B) ξ₂ : H₁ ⊗[ℂ] H₂) : Completion (H₁ ⊗[ℂ] H₂)) := by rw [gradedProductProjRep_apply_tmul, mul_apply_eq_comp, hR, gradedLeftProjHom_apply]; simp only [completion_apply_coe, TensorProduct.mapL_tmul, one_apply_eq_self]
    rw [show (ξ₁ ⊗ₜ[ℂ] ξ₂ : H₁ ⊗[ℂ] H₂) = Ω₁₂ from rfl, hLR, Completion.inner_coe, TensorProduct.inner_tmul, ← hψ₁, ← hψ₂, gradedProductFunctional_tmul]
theorem gradedProductGNSRep_cyclicVector_recovery (h𝒜 : IsZ2GradedStarAlgebra 𝒜) (hℬ : IsZ2GradedStarAlgebra ℬ) (φ₁ : A →ₚ[ℂ] ℂ) (φ₂ : B →ₚ[ℂ] ℂ) (hφ₁ : IsEvenState 𝒜 φ₁.toLinearMap) (z : 𝒜 ᵍ⊗[ℂ] ℬ) :
    ⟪((cyclicVector φ₁ ⊗ₜ[ℂ] cyclicVector φ₂ : φ₁.GNS ⊗[ℂ] φ₂.GNS) : Completion (φ₁.GNS ⊗[ℂ] φ₂.GNS)), gradedProductGNSRep h𝒜 hℬ φ₁ φ₂ hφ₁ z ((cyclicVector φ₁ ⊗ₜ[ℂ] cyclicVector φ₂ : φ₁.GNS ⊗[ℂ] φ₂.GNS) : Completion (φ₁.GNS ⊗[ℂ] φ₂.GNS))⟫_ℂ = gradedProductFunctional 𝒜 ℬ φ₁.toLinearMap φ₂.toLinearMap z :=
  gradedProductProjRep_vector_recovery h𝒜 hℬ φ₁.gnsStarAlgHom (parityGNSUnitary h𝒜 φ₁ hφ₁) (parityGNSUnitary_sq h𝒜 φ₁ hφ₁) (parityGNSUnitary_star h𝒜 φ₁ hφ₁) (parityGNSUnitary_mul_gns h𝒜 φ₁ hφ₁) φ₂.gnsStarAlgHom (cyclicVector φ₁) (cyclicVector φ₂) (parityGNSUnitary_cyclicVector h𝒜 φ₁ hφ₁) φ₁.toLinearMap φ₂.toLinearMap (fun a => (cyclicVector_inner_gnsStarAlgHom φ₁ a).symm) (fun b => (cyclicVector_inner_gnsStarAlgHom φ₂ b).symm) z
omit [PartialOrder A] [StarOrderedRing A] [PartialOrder B] [StarOrderedRing B] in private theorem gradedProj_functional_star_and_pos {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] (h𝒜 : IsZ2GradedStarAlgebra 𝒜) (hℬ : IsZ2GradedStarAlgebra ℬ) (π : letI : StarRing (𝒜 ᵍ⊗[ℂ] ℬ) := koszulStarRing h𝒜 hℬ; (𝒜 ᵍ⊗[ℂ] ℬ) →⋆ₐ[ℂ] (H →L[ℂ] H)) (Ω : H) (ψ : (𝒜 ᵍ⊗[ℂ] ℬ) →ₗ[ℂ] ℂ) (hrec : ∀ z, ⟪Ω, π z Ω⟫_ℂ = ψ z) (z : 𝒜 ᵍ⊗[ℂ] ℬ) :
    letI : StarRing (𝒜 ᵍ⊗[ℂ] ℬ) := koszulStarRing h𝒜 hℬ; ψ (star z) = star (ψ z) ∧ 0 ≤ ψ (star z * z) := by
  let : StarRing (𝒜 ᵍ⊗[ℂ] ℬ) := koszulStarRing h𝒜 hℬ; exact ⟨by rw [← hrec (star z), ← hrec z, map_star, star_eq_adjoint, adjoint_inner_right, Complex.star_def, inner_conj_symm], by rw [← hrec (star z * z), map_mul, map_star, mul_apply_eq_comp, star_eq_adjoint, adjoint_inner_right, ← inner_self_ofReal_re, RCLike.ofReal_nonneg]; exact inner_self_nonneg⟩
theorem gradedProductFunctional_star_of_even_left (h𝒜 : IsZ2GradedStarAlgebra 𝒜) (hℬ : IsZ2GradedStarAlgebra ℬ) (φ₁ : A →ₚ[ℂ] ℂ) (φ₂ : B →ₚ[ℂ] ℂ) (hφ₁ : IsEvenState 𝒜 φ₁.toLinearMap) (z : 𝒜 ᵍ⊗[ℂ] ℬ) :
    letI : StarRing (𝒜 ᵍ⊗[ℂ] ℬ) := koszulStarRing h𝒜 hℬ; gradedProductFunctional 𝒜 ℬ φ₁.toLinearMap φ₂.toLinearMap (star z) = star (gradedProductFunctional 𝒜 ℬ φ₁.toLinearMap φ₂.toLinearMap z) :=
  (gradedProj_functional_star_and_pos h𝒜 hℬ (gradedProductGNSRep h𝒜 hℬ φ₁ φ₂ hφ₁) _ (gradedProductFunctional 𝒜 ℬ φ₁.toLinearMap φ₂.toLinearMap) (gradedProductGNSRep_cyclicVector_recovery h𝒜 hℬ φ₁ φ₂ hφ₁) z).1
/-- Positivity of the graded product functional when the left factor state is even. -/
theorem gradedProductState_of_even_left (h𝒜 : IsZ2GradedStarAlgebra 𝒜) (hℬ : IsZ2GradedStarAlgebra ℬ) (φ₁ : A →ₚ[ℂ] ℂ) (φ₂ : B →ₚ[ℂ] ℂ) (hφ₁ : IsEvenState 𝒜 φ₁.toLinearMap) (z : 𝒜 ᵍ⊗[ℂ] ℬ) :
    letI : StarRing (𝒜 ᵍ⊗[ℂ] ℬ) := koszulStarRing h𝒜 hℬ; 0 ≤ gradedProductFunctional 𝒜 ℬ φ₁.toLinearMap φ₂.toLinearMap (star z * z) :=
  (gradedProj_functional_star_and_pos h𝒜 hℬ (gradedProductGNSRep h𝒜 hℬ φ₁ φ₂ hφ₁) _ (gradedProductFunctional 𝒜 ℬ φ₁.toLinearMap φ₂.toLinearMap) (gradedProductGNSRep_cyclicVector_recovery h𝒜 hℬ φ₁ φ₂ hφ₁) z).2
omit [PartialOrder A] [StarOrderedRing A] [PartialOrder B] [StarOrderedRing B] in
private theorem gradedProductFunctional_comm_of_even_right (h𝒜 : IsZ2GradedStarAlgebra 𝒜) (hℬ : IsZ2GradedStarAlgebra ℬ) (φ₁ : A →ₗ[ℂ] ℂ) (φ₂ : B →ₗ[ℂ] ℂ) (hφ₂ : IsEvenState ℬ φ₂) (z : 𝒜 ᵍ⊗[ℂ] ℬ) :
    gradedProductFunctional 𝒜 ℬ φ₁ φ₂ z = gradedProductFunctional ℬ 𝒜 φ₂ φ₁ (gradedTensorCommStarAlgEquiv 𝒜 ℬ h𝒜 hℬ z) := by
  induction z using totalGrading_inductionOn 𝒜 ℬ with
  | zero => simp
  | add _ _ hx hy => simp only [map_add, hx, hy]
  | tmul a b =>
    rename_i i j; change φ₁ a * φ₂ b = gradedProductFunctional ℬ 𝒜 φ₂ φ₁ (GradedTensorProduct.comm 𝒜 ℬ ((a : A) ᵍ⊗ₜ[ℂ] (b : B)))
    rw [GradedTensorProduct.comm_coe_tmul_coe 𝒜 ℬ a b, unitsNegOne_uzpow_smul (R := ℂ), map_smul, gradedProductFunctional_tmul, smul_eq_mul]
    rcases zmod2_cases j with rfl | rfl <;> [simp [mul_comm]; simp [isEvenState_odd_eq_zero hφ₂ b.2]]
/-- `star`-preservation and positivity when the right factor state is even. -/
theorem gradedProductState_of_even_right (h𝒜 : IsZ2GradedStarAlgebra 𝒜) (hℬ : IsZ2GradedStarAlgebra ℬ) (φ₁ : A →ₚ[ℂ] ℂ) (φ₂ : B →ₚ[ℂ] ℂ) (hφ₂ : IsEvenState ℬ φ₂.toLinearMap) (z : 𝒜 ᵍ⊗[ℂ] ℬ) :
    letI : StarRing (𝒜 ᵍ⊗[ℂ] ℬ) := koszulStarRing h𝒜 hℬ
    gradedProductFunctional 𝒜 ℬ φ₁.toLinearMap φ₂.toLinearMap (star z) = star (gradedProductFunctional 𝒜 ℬ φ₁.toLinearMap φ₂.toLinearMap z) ∧ 0 ≤ gradedProductFunctional 𝒜 ℬ φ₁.toLinearMap φ₂.toLinearMap (star z * z) := by
  let : StarRing (𝒜 ᵍ⊗[ℂ] ℬ) := koszulStarRing h𝒜 hℬ; let e := gradedTensorCommStarAlgEquiv 𝒜 ℬ h𝒜 hℬ
  exact ⟨by rw [gradedProductFunctional_comm_of_even_right h𝒜 hℬ _ _ hφ₂ (star z), gradedProductFunctional_comm_of_even_right h𝒜 hℬ _ _ hφ₂ z, map_star]; exact gradedProductFunctional_star_of_even_left hℬ h𝒜 φ₂ φ₁ hφ₂ (e z),
    by rw [gradedProductFunctional_comm_of_even_right h𝒜 hℬ _ _ hφ₂ (star z * z), map_mul, map_star]; exact gradedProductState_of_even_left hℬ h𝒜 φ₂ φ₁ hφ₂ (e z)⟩
end ProductRep
end SpatialGNSAndProductStates

/-! ## Section 4: Graded `C*`-Seminorm Lattice (`‖·‖_min ≤ ‖·‖_max`) -/
section GradedCStarSeminormLattice
/-- Predicate for a compatible graded `C*`-seminorm on `𝒜 ᵍ⊗[ℂ] ℬ`. -/
def IsGradedCStarSeminorm {A : Type*} [CStarAlgebra A] (𝒜 : ZMod 2 → Submodule ℂ A) [GradedAlgebra 𝒜] {B : Type*} [CStarAlgebra B] (ℬ : ZMod 2 → Submodule ℂ B) [GradedAlgebra ℬ] (p : (𝒜 ᵍ⊗[ℂ] ℬ) → ℝ) : Prop :=
  (∀ x, 0 ≤ p x) ∧ (∀ x y, p (x + y) ≤ p x + p y) ∧ (∀ (c : ℂ) x, p (c • x) = ‖c‖ * p x) ∧ (∀ x y, p (x * y) ≤ p x * p y) ∧ (∀ x, p (star x * x) = p x ^ 2) ∧ (∀ (a : A) (b : B), p (a ᵍ⊗ₜ[ℂ] b) ≤ ‖a‖ * ‖b‖) ∧ (∀ x, p (parityAut (totalGrading 𝒜 ℬ) x) = p x)
/-- Subtype-bundled graded `C*`-seminorm (avoids `structure`/`class`/`abbrev` per strict gate). -/
def GradedCStarSeminorm {A : Type*} [CStarAlgebra A] (𝒜 : ZMod 2 → Submodule ℂ A) [GradedAlgebra 𝒜] {B : Type*} [CStarAlgebra B] (ℬ : ZMod 2 → Submodule ℂ B) [GradedAlgebra ℬ] : Type _ := { p : (𝒜 ᵍ⊗[ℂ] ℬ) → ℝ // IsGradedCStarSeminorm 𝒜 ℬ p }
private theorem max_sq_eq {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) : max (a ^ 2) (b ^ 2) = max a b ^ 2 := by
  rcases le_total a b with h | h <;> [simp [h, (sq_le_sq₀ ha hb).mpr h]; simp [h, (sq_le_sq₀ hb ha).mpr h]]
namespace GradedCStarSeminorm
variable {A : Type*} [CStarAlgebra A] {𝒜 : ZMod 2 → Submodule ℂ A} [GradedAlgebra 𝒜] {B : Type*} [CStarAlgebra B] {ℬ : ZMod 2 → Submodule ℂ B} [GradedAlgebra ℬ]
instance : CoeFun (GradedCStarSeminorm 𝒜 ℬ) (fun _ => (𝒜 ᵍ⊗[ℂ] ℬ) → ℝ) := ⟨Subtype.val⟩
@[reducible] def mk (p : (𝒜 ᵍ⊗[ℂ] ℬ) → ℝ) (hp : IsGradedCStarSeminorm 𝒜 ℬ p) : GradedCStarSeminorm 𝒜 ℬ := ⟨p, hp⟩
@[ext] theorem ext {p q : GradedCStarSeminorm 𝒜 ℬ} (h : ∀ x, p x = q x) : p = q := Subtype.ext (funext h)
theorem nonneg (p : GradedCStarSeminorm 𝒜 ℬ) (x : 𝒜 ᵍ⊗[ℂ] ℬ) : 0 ≤ p x := p.2.1 x
theorem add_le (p : GradedCStarSeminorm 𝒜 ℬ) (x y : 𝒜 ᵍ⊗[ℂ] ℬ) : p (x + y) ≤ p x + p y := p.2.2.1 x y
theorem smul (p : GradedCStarSeminorm 𝒜 ℬ) (c : ℂ) (x : 𝒜 ᵍ⊗[ℂ] ℬ) : p (c • x) = ‖c‖ * p x := p.2.2.2.1 c x
theorem mul_le (p : GradedCStarSeminorm 𝒜 ℬ) (x y : 𝒜 ᵍ⊗[ℂ] ℬ) : p (x * y) ≤ p x * p y := p.2.2.2.2.1 x y
theorem cstar (p : GradedCStarSeminorm 𝒜 ℬ) (x : 𝒜 ᵍ⊗[ℂ] ℬ) : p (star x * x) = p x ^ 2 := p.2.2.2.2.2.1 x
theorem cross_le (p : GradedCStarSeminorm 𝒜 ℬ) (a : A) (b : B) : p (a ᵍ⊗ₜ[ℂ] b) ≤ ‖a‖ * ‖b‖ := p.2.2.2.2.2.2.1 a b
theorem grading_inv (p : GradedCStarSeminorm 𝒜 ℬ) (x : 𝒜 ᵍ⊗[ℂ] ℬ) : p (parityAut (totalGrading 𝒜 ℬ) x) = p x := p.2.2.2.2.2.2.2 x
theorem map_star (p : GradedCStarSeminorm 𝒜 ℬ) (h𝒜 : IsZ2GradedStarAlgebra 𝒜) (hℬ : IsZ2GradedStarAlgebra ℬ) (x : 𝒜 ᵍ⊗[ℂ] ℬ) : p (star x) = p x := by
  let : StarRing (𝒜 ᵍ⊗[ℂ] ℬ) := koszulStarRing h𝒜 hℬ
  have hle : ∀ y : 𝒜 ᵍ⊗[ℂ] ℬ, p y ≤ p (star y) := fun y => by by_cases hy : p y = 0 <;> [ (rw [hy]; exact p.nonneg (star y)); exact le_of_mul_le_mul_right ((by rw [← sq, ← p.cstar y]; exact p.mul_le (star y) y)) (lt_of_le_of_ne (p.nonneg y) (Ne.symm hy)) ]
  exact le_antisymm (by simpa using hle (star x)) (hle x)
instance : PartialOrder (GradedCStarSeminorm 𝒜 ℬ) where le p q := ∀ x, p x ≤ q x; le_refl _ _ := le_rfl; le_trans _ _ _ hpq hqr x := (hpq x).trans (hqr x); le_antisymm _ _ hpq hqp := ext fun x => le_antisymm (hpq x) (hqp x)
instance : Bot (GradedCStarSeminorm 𝒜 ℬ) := ⟨mk (fun _ => 0) ⟨fun _ => le_rfl, fun _ _ => by norm_num, fun _ _ => by norm_num, fun _ _ => by norm_num, fun _ => by norm_num, fun _ _ => by positivity, fun _ => rfl⟩⟩
theorem bot_le (p : GradedCStarSeminorm 𝒜 ℬ) : (⊥ : GradedCStarSeminorm 𝒜 ℬ) ≤ p := p.nonneg
instance : Max (GradedCStarSeminorm 𝒜 ℬ) := ⟨fun p q => mk (fun x => max (p x) (q x))
  ⟨fun x => le_sup_of_le_left (p.nonneg x), fun x y => max_le ((p.add_le x y).trans (add_le_add (le_max_left _ _) (le_max_left _ _))) ((q.add_le x y).trans (add_le_add (le_max_right _ _) (le_max_right _ _))), fun c x => by simp only [smul, mul_max_of_nonneg _ _ (norm_nonneg c)], fun x y => max_le ((p.mul_le x y).trans (mul_le_mul (le_max_left _ _) (le_max_left _ _) (p.nonneg y) (le_sup_of_le_left (p.nonneg x)))) ((q.mul_le x y).trans (mul_le_mul (le_max_right _ _) (le_max_right _ _) (q.nonneg y) (le_sup_of_le_right (q.nonneg x)))), fun x => by change max (p (star x * x)) (q (star x * x)) = max (p x) (q x) ^ 2; rw [p.cstar, q.cstar, max_sq_eq (p.nonneg x) (q.nonneg x)], fun a b => max_le (p.cross_le a b) (q.cross_le a b), fun x => by change max (p (parityAut (totalGrading 𝒜 ℬ) x)) (q (parityAut (totalGrading 𝒜 ℬ) x)) = max (p x) (q x); rw [p.grading_inv, q.grading_inv]⟩⟩
theorem le_sup_left (p q : GradedCStarSeminorm 𝒜 ℬ) : p ≤ p ⊔ q := fun _ => le_max_left _ _
theorem le_sup_right (p q : GradedCStarSeminorm 𝒜 ℬ) : q ≤ p ⊔ q := fun _ => le_max_right _ _
theorem sup_le {p q r : GradedCStarSeminorm 𝒜 ℬ} (hp : p ≤ r) (hq : q ≤ r) : p ⊔ q ≤ r := fun x => max_le (hp x) (hq x)
end GradedCStarSeminorm
section LatticeBounds
variable {A : Type*} [CStarAlgebra A] {𝒜 : ZMod 2 → Submodule ℂ A} [GradedAlgebra 𝒜] {B : Type*} [CStarAlgebra B] {ℬ : ZMod 2 → Submodule ℂ B} [GradedAlgebra ℬ]

/-- Uniform projective upper bound for all compatible graded `C*`-seminorms. -/
theorem exists_bound_of_isGradedCStarSeminorm (𝒜 : ZMod 2 → Submodule ℂ A) [GradedAlgebra 𝒜] (ℬ : ZMod 2 → Submodule ℂ B) [GradedAlgebra ℬ] (z : 𝒜 ᵍ⊗[ℂ] ℬ) : ∃ C : ℝ, ∀ p : (𝒜 ᵍ⊗[ℂ] ℬ) → ℝ, IsGradedCStarSeminorm 𝒜 ℬ p → p z ≤ C := by
  obtain ⟨t, rfl⟩ := (GradedTensorProduct.of ℂ 𝒜 ℬ).surjective z; induction t using TensorProduct.inductionOn with
  | tmul a b => exact ⟨‖a‖ * ‖b‖, fun p hp => hp.2.2.2.2.2.1 a b⟩
  | add _ _ ht₁ ht₂ => obtain ⟨C₁, hC₁⟩ := ht₁; obtain ⟨C₂, hC₂⟩ := ht₂; exact ⟨C₁ + C₂, fun p hp => (hp.2.1 _ _).trans (add_le_add (hC₁ p hp) (hC₂ p hp))⟩
theorem bddAbove_gradedCStarSeminorm_apply (S : Set (GradedCStarSeminorm 𝒜 ℬ)) (z : 𝒜 ᵍ⊗[ℂ] ℬ) : BddAbove { r : ℝ | ∃ p ∈ S, r = p z } := by obtain ⟨C, hC⟩ := exists_bound_of_isGradedCStarSeminorm 𝒜 ℬ z; exact ⟨C, fun _ ⟨p, _, hr⟩ => hr ▸ hC p p.2⟩
open Classical in
/-- Pointwise supremum `sSup` of an arbitrary set of `GradedCStarSeminorm`s. -/
def gradedCStarSeminorm_sSup (S : Set (GradedCStarSeminorm 𝒜 ℬ)) : GradedCStarSeminorm 𝒜 ℬ :=
  if hS : S.Nonempty then
    let p₀ := hS.some; have hp₀ : p₀ ∈ S := hS.some_mem; let supFn : (𝒜 ᵍ⊗[ℂ] ℬ) → ℝ := fun z => sSup { r : ℝ | ∃ p ∈ S, r = p z }
    have hnonneg : ∀ x, 0 ≤ supFn x := fun x => (p₀.nonneg x).trans (le_csSup (bddAbove_gradedCStarSeminorm_apply S x) ⟨p₀, hp₀, rfl⟩)
    GradedCStarSeminorm.mk supFn ⟨hnonneg,
      fun x y => csSup_le ⟨p₀ (x + y), p₀, hp₀, rfl⟩ fun _ ⟨p, hp, hr⟩ => hr ▸ (p.add_le x y).trans (add_le_add (le_csSup (bddAbove_gradedCStarSeminorm_apply S x) ⟨p, hp, rfl⟩) (le_csSup (bddAbove_gradedCStarSeminorm_apply S y) ⟨p, hp, rfl⟩)),
      fun c x => le_antisymm (csSup_le ⟨p₀ (c • x), p₀, hp₀, rfl⟩ fun _ ⟨p, hp, hr⟩ => by rw [hr, p.smul]; exact mul_le_mul_of_nonneg_left (le_csSup (bddAbove_gradedCStarSeminorm_apply S x) ⟨p, hp, rfl⟩) (norm_nonneg c))
        (by by_cases hc : c = 0
            · subst hc; simp only [norm_zero, zero_mul, zero_smul]; exact (p₀.nonneg 0).trans (le_csSup (bddAbove_gradedCStarSeminorm_apply S 0) ⟨p₀, hp₀, rfl⟩)
            · have hpos : 0 < ‖c‖ := norm_pos_iff.mpr hc; rw [← le_div_iff₀' hpos]; refine csSup_le ⟨p₀ x, p₀, hp₀, rfl⟩ fun _ ⟨p, hp, hr⟩ => by rw [hr, le_div_iff₀' hpos, ← p.smul]; exact le_csSup (bddAbove_gradedCStarSeminorm_apply S (c • x)) ⟨p, hp, rfl⟩),
      fun x y => csSup_le ⟨p₀ (x * y), p₀, hp₀, rfl⟩ fun _ ⟨p, hp, hr⟩ => hr ▸ (p.mul_le x y).trans (mul_le_mul (le_csSup (bddAbove_gradedCStarSeminorm_apply S x) ⟨p, hp, rfl⟩) (le_csSup (bddAbove_gradedCStarSeminorm_apply S y) ⟨p, hp, rfl⟩) (p.nonneg y) (hnonneg x)),
      fun x => le_antisymm (csSup_le ⟨p₀ (star x * x), p₀, hp₀, rfl⟩ fun _ ⟨p, hp, hr⟩ => by rw [hr, p.cstar]; exact pow_le_pow_left₀ (p.nonneg x) (le_csSup (bddAbove_gradedCStarSeminorm_apply S x) ⟨p, hp, rfl⟩) 2)
        (by have hsq : supFn x ≤ Real.sqrt (supFn (star x * x)) := csSup_le ⟨p₀ x, p₀, hp₀, rfl⟩ fun _ ⟨p, hp, hr⟩ => by rw [hr, ← Real.sqrt_sq (p.nonneg x), ← p.cstar]; exact Real.sqrt_le_sqrt (le_csSup (bddAbove_gradedCStarSeminorm_apply S (star x * x)) ⟨p, hp, rfl⟩)
            exact (pow_le_pow_left₀ (hnonneg x) hsq 2).trans_eq (Real.sq_sqrt (hnonneg (star x * x)))),
      fun a b => csSup_le ⟨p₀ (a ᵍ⊗ₜ[ℂ] b), p₀, hp₀, rfl⟩ fun _ ⟨p, _, hr⟩ => hr ▸ p.cross_le a b,
      fun x => by show supFn (parityAut (totalGrading 𝒜 ℬ) x) = supFn x; exact congrArg sSup (Set.ext fun _ => Iff.intro (fun ⟨p, hp, hr⟩ => ⟨p, hp, hr.trans (p.grading_inv x)⟩) (fun ⟨p, hp, hr⟩ => ⟨p, hp, hr.trans (p.grading_inv x).symm⟩))⟩ else ⊥
theorem le_gradedCStarSeminorm_sSup {S : Set (GradedCStarSeminorm 𝒜 ℬ)} {p : GradedCStarSeminorm 𝒜 ℬ} (hp : p ∈ S) : p ≤ gradedCStarSeminorm_sSup S := fun x => by
  have hS : S.Nonempty := ⟨p, hp⟩; simpa [gradedCStarSeminorm_sSup, hS] using le_csSup (bddAbove_gradedCStarSeminorm_apply S x) ⟨p, hp, rfl⟩
theorem gradedCStarSeminorm_sSup_le {S : Set (GradedCStarSeminorm 𝒜 ℬ)} {q : GradedCStarSeminorm 𝒜 ℬ} (hq : ∀ p ∈ S, p ≤ q) : gradedCStarSeminorm_sSup S ≤ q := fun x => by
  by_cases hS : S.Nonempty
  · simp only [gradedCStarSeminorm_sSup, hS, ↓reduceDIte]; exact csSup_le ⟨hS.some x, hS.some, hS.some_mem, rfl⟩ fun _ ⟨p, hp, hr⟩ => hr ▸ hq p hp x
  · simp only [gradedCStarSeminorm_sSup, hS, ↓reduceDIte]; exact q.nonneg x
private theorem parityAut_totalGrading_tmul (𝒜 : ZMod 2 → Submodule ℂ A) [GradedAlgebra 𝒜] (ℬ : ZMod 2 → Submodule ℂ B) [GradedAlgebra ℬ] (a : A) (b : B) :
    parityAut (totalGrading 𝒜 ℬ) (a ᵍ⊗ₜ[ℂ] b) = parityAut 𝒜 a ᵍ⊗ₜ[ℂ] parityAut ℬ b := by
  induction a using DirectSum.Decomposition.inductionOn 𝒜 with
  | zero => simp [GradedTensorProduct.tmul]
  | add _ _ ha₁ ha₂ => simp only [GradedTensorProduct.tmul, TensorProduct.add_tmul, map_add] at ha₁ ha₂ ⊢; rw [ha₁, ha₂]
  | homogeneous a' => rename_i i; induction b using DirectSum.Decomposition.inductionOn ℬ with
      | zero => simp [GradedTensorProduct.tmul]
      | add _ _ hb₁ hb₂ => simp only [GradedTensorProduct.tmul, TensorProduct.tmul_add, map_add] at hb₁ hb₂ ⊢; rw [hb₁, hb₂]
      | homogeneous b' =>
          rename_i j; rcases zmod2_cases i with rfl | rfl <;> rcases zmod2_cases j with rfl | rfl
          · rw [parityAut_even 𝒜 a'.2, parityAut_even ℬ b'.2, parityAut_even (totalGrading 𝒜 ℬ) (tmul_mem_totalGrading a'.2 b'.2 rfl)]
          · rw [parityAut_even 𝒜 a'.2, parityAut_odd ℬ b'.2, parityAut_odd (totalGrading 𝒜 ℬ) (tmul_mem_totalGrading a'.2 b'.2 rfl)]; simp [GradedTensorProduct.tmul, TensorProduct.tmul_neg]
          · rw [parityAut_odd 𝒜 a'.2, parityAut_even ℬ b'.2, parityAut_odd (totalGrading 𝒜 ℬ) (tmul_mem_totalGrading a'.2 b'.2 rfl)]; simp [GradedTensorProduct.tmul, TensorProduct.neg_tmul]
          · rw [parityAut_odd 𝒜 a'.2, parityAut_odd ℬ b'.2, parityAut_even (totalGrading 𝒜 ℬ) (tmul_mem_totalGrading a'.2 b'.2 zmod2_one_add_one)]; simp [GradedTensorProduct.tmul, TensorProduct.neg_tmul, TensorProduct.tmul_neg]
/-- Maximal graded `C*`-seminorm `‖·‖_max` on `𝒜 ᵍ⊗[ℂ] ℬ`. -/
def gradedMaxNorm (𝒜 : ZMod 2 → Submodule ℂ A) [GradedAlgebra 𝒜] (ℬ : ZMod 2 → Submodule ℂ B) [GradedAlgebra ℬ] : GradedCStarSeminorm 𝒜 ℬ := gradedCStarSeminorm_sSup Set.univ
theorem le_gradedMaxNorm (p : GradedCStarSeminorm 𝒜 ℬ) : p ≤ gradedMaxNorm 𝒜 ℬ := le_gradedCStarSeminorm_sSup (Set.mem_univ p)
/-- Every Hilbert-space `*`-representation `π` is dominated by `gradedMaxNorm 𝒜 ℬ`. -/
theorem starAlgHom_norm_le_gradedMaxNorm (h𝒜 : IsZ2GradedStarAlgebra 𝒜) (hℬ : IsZ2GradedStarAlgebra ℬ) {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (π : letI : StarRing (𝒜 ᵍ⊗[ℂ] ℬ) := koszulStarRing h𝒜 hℬ; (𝒜 ᵍ⊗[ℂ] ℬ) →⋆ₐ[ℂ] (H →L[ℂ] H)) (z : 𝒜 ᵍ⊗[ℂ] ℬ) : ‖π z‖ ≤ gradedMaxNorm 𝒜 ℬ z := by
  let : StarRing (𝒜 ᵍ⊗[ℂ] ℬ) := koszulStarRing h𝒜 hℬ; let θ := parityAut (totalGrading 𝒜 ℬ)
  have hθ_star : ∀ x : 𝒜 ᵍ⊗[ℂ] ℬ, θ (star x) = star (θ x) := parityAut_star (totalGrading 𝒜 ℬ) (totalGrading_isZ2GradedStarAlgebra h𝒜 hℬ)
  let q : GradedCStarSeminorm 𝒜 ℬ := GradedCStarSeminorm.mk (fun x => max ‖π x‖ ‖π (θ x)‖)
    ⟨fun _ => le_sup_of_le_left (norm_nonneg _), fun x y => max_le (by rw [map_add]; exact (norm_add_le (π x) (π y)).trans (add_le_add (le_max_left _ _) (le_max_left _ _))) (by rw [map_add θ, map_add π]; exact (norm_add_le (π (θ x)) (π (θ y))).trans (add_le_add (le_max_right _ _) (le_max_right _ _))),
     fun c x => by simp only [map_smul, norm_smul, mul_max_of_nonneg _ _ (norm_nonneg c)],
     fun x y => max_le (by rw [map_mul]; exact (norm_mul_le (π x) (π y)).trans (mul_le_mul (le_max_left _ _) (le_max_left _ _) (norm_nonneg (π y)) (le_sup_of_le_left (norm_nonneg (π x)))))
       (by rw [map_mul θ, map_mul π]; exact (norm_mul_le (π (θ x)) (π (θ y))).trans (mul_le_mul (le_max_right _ _) (le_max_right _ _) (norm_nonneg (π (θ y))) (le_sup_of_le_right (norm_nonneg (π (θ x)))))),
     fun x => by have h1 : ‖π (star x * x)‖ = ‖π x‖ ^ 2 := by rw [map_mul, map_star, CStarRing.norm_star_mul_self, sq]
                 have h2 : ‖π (θ (star x * x))‖ = ‖π (θ x)‖ ^ 2 := by rw [map_mul, hθ_star, map_mul, map_star, CStarRing.norm_star_mul_self, sq]
                 change max ‖π (star x * x)‖ ‖π (θ (star x * x))‖ = max ‖π x‖ ‖π (θ x)‖ ^ 2; rw [h1, h2, max_sq_eq (norm_nonneg _) (norm_nonneg _)],
     fun a b => by have hprod : ∀ (a' : A) (b' : B), ‖π (a' ᵍ⊗ₜ[ℂ] b')‖ ≤ ‖a'‖ * ‖b'‖ := fun a' b' => by rw [← GradedTensorProduct.tmul_one_mul_one_tmul 𝒜 ℬ a' b', map_mul]; exact (norm_mul_le _ _).trans (mul_le_mul (NonUnitalStarAlgHom.norm_apply_le (π.comp (includeLeftStarAlgHom 𝒜 ℬ h𝒜 hℬ)) a') (NonUnitalStarAlgHom.norm_apply_le (π.comp (includeRightStarAlgHom 𝒜 ℬ h𝒜 hℬ)) b') (norm_nonneg _) (norm_nonneg a'))
                   refine max_le (hprod a b) ?_; dsimp only [θ]; rw [parityAut_totalGrading_tmul, ← parityAut_norm_eq 𝒜 h𝒜 a, ← parityAut_norm_eq ℬ hℬ b]; exact hprod _ _,
     fun x => by dsimp only; rw [parityAut_involutive (totalGrading 𝒜 ℬ) x, max_comm]⟩
  exact (le_max_left _ _).trans (le_gradedMaxNorm q z)
end LatticeBounds

section MinNorm
variable {A : Type*} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A] {𝒜 : ZMod 2 → Submodule ℂ A} [GradedAlgebra 𝒜]
variable {B : Type*} [CStarAlgebra B] [PartialOrder B] [StarOrderedRing B] {ℬ : ZMod 2 → Submodule ℂ B} [GradedAlgebra ℬ]

private lemma mapL_completion_unitary {H₁ H₂ : Type*} [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁] [CompleteSpace H₁] [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂] [CompleteSpace H₂]
    {V₁ : H₁ →L[ℂ] H₁} {V₂ : H₂ →L[ℂ] H₂} (h1 : V₁ * V₁ = 1) (h1s : star V₁ = V₁) (h2 : V₂ * V₂ = 1) (h2s : star V₂ = V₂) :
    (TensorProduct.mapL V₁ V₂).completion * (TensorProduct.mapL V₁ V₂).completion = 1 ∧ ‖(TensorProduct.mapL V₁ V₂).completion‖ ≤ 1 := by
  have hsq : (TensorProduct.mapL V₁ V₂).completion * (TensorProduct.mapL V₁ V₂).completion = 1 := by simp only [← completion_mul_clm, ← TensorProduct.mapL_mul, h1, h2, one_def, TensorProduct.mapL_id_id, completion_id_clm]
  refine ⟨hsq, (sq_le_one_iff₀ (norm_nonneg _)).mp ?_⟩; rw [sq, ← CStarRing.norm_star_mul_self, mapL_completion_adjoint, h1s, h2s, hsq, one_def]; exact ContinuousLinearMap.norm_id_le
omit [PartialOrder A] [StarOrderedRing A] [PartialOrder B] [StarOrderedRing B] in private def spatialRepSeminorm {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] (h𝒜 : IsZ2GradedStarAlgebra 𝒜) (hℬ : IsZ2GradedStarAlgebra ℬ)
    (π : letI : StarRing (𝒜 ᵍ⊗[ℂ] ℬ) := koszulStarRing h𝒜 hℬ; (𝒜 ᵍ⊗[ℂ] ℬ) →⋆ₐ[ℂ] (H →L[ℂ] H)) (V : H →L[ℂ] H) (hVsq : V * V = 1) (hVnorm : ‖V‖ ≤ 1)
    (hπ_parity : ∀ x, π (parityAut (totalGrading 𝒜 ℬ) x) = V * π x * V) (hprod : ∀ (a : A) (b : B), ‖π (a ᵍ⊗ₜ[ℂ] b)‖ ≤ ‖a‖ * ‖b‖) : GradedCStarSeminorm 𝒜 ℬ :=
  letI : StarRing (𝒜 ᵍ⊗[ℂ] ℬ) := koszulStarRing h𝒜 hℬ
  GradedCStarSeminorm.mk (fun x => ‖π x‖) ⟨fun _ => norm_nonneg _, fun x y => by dsimp only; rw [map_add]; exact norm_add_le (π x) (π y),
    fun c x => by dsimp only; simp only [map_smul, norm_smul], fun x y => by dsimp only; rw [map_mul]; exact norm_mul_le (π x) (π y),
    fun x => by dsimp only; rw [map_mul, map_star, CStarRing.norm_star_mul_self, sq], hprod,
    fun x => by dsimp only; rw [hπ_parity x]; refine le_antisymm ((norm_mul_le _ _).trans ((mul_le_mul (norm_mul_le _ _) hVnorm (norm_nonneg _) (mul_nonneg (norm_nonneg _) (norm_nonneg _))).trans ((mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hVnorm (norm_nonneg _)) zero_le_one).trans_eq (by ring)))) (by have heq : ‖π x‖ = ‖V * (V * π x * V) * V‖ := (by simp only [← mul_assoc, hVsq, one_mul]; rw [mul_assoc, hVsq, mul_one]); exact heq ▸ ((norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _))).trans ((by gcongr : ‖V‖ * ‖V * π x * V‖ * ‖V‖ ≤ 1 * ‖V * π x * V‖ * 1).trans_eq (by ring)))⟩
private def spatialProjSeminorm {H₁ H₂ : Type*} [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁] [CompleteSpace H₁] [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂] [CompleteSpace H₂] (h𝒜 : IsZ2GradedStarAlgebra 𝒜) (hℬ : IsZ2GradedStarAlgebra ℬ) (ρ₁ : A →⋆ₐ[ℂ] (H₁ →L[ℂ] H₁)) (V₁ : H₁ →L[ℂ] H₁) (hV₁sq : V₁ * V₁ = 1) (hV₁s : star V₁ = V₁) (hV₁_mul : ∀ a, V₁ * ρ₁ a = ρ₁ (parityAut 𝒜 a) * V₁) (ρ₂ : B →⋆ₐ[ℂ] (H₂ →L[ℂ] H₂)) (V₂ : H₂ →L[ℂ] H₂) (hV₂sq : V₂ * V₂ = 1) (hV₂s : star V₂ = V₂) (hV₂_mul : ∀ b, V₂ * ρ₂ b = ρ₂ (parityAut ℬ b) * V₂) : GradedCStarSeminorm 𝒜 ℬ :=
  letI : StarRing (𝒜 ᵍ⊗[ℂ] ℬ) := koszulStarRing h𝒜 hℬ; let π₁₂ := gradedProductProjRep h𝒜 hℬ ρ₁ V₁ hV₁sq hV₁s hV₁_mul ρ₂; let V₁₂ : Completion (H₁ ⊗[ℂ] H₂) →L[ℂ] Completion (H₁ ⊗[ℂ] H₂) := (TensorProduct.mapL V₁ V₂).completion
  have hV₁₂_u := mapL_completion_unitary hV₁sq hV₁s hV₂sq hV₂s; have hV₁₂_sq : V₁₂ * V₁₂ = 1 := hV₁₂_u.1; have hV₁₂_norm : ‖V₁₂‖ ≤ 1 := hV₁₂_u.2
  have hπ_parity : ∀ x : 𝒜 ᵍ⊗[ℂ] ℬ, π₁₂ (parityAut (totalGrading 𝒜 ℬ) x) = V₁₂ * π₁₂ x * V₁₂ := fun x => by
    induction x using totalGrading_inductionOn 𝒜 ℬ with
    | zero => simp
    | add _ _ h₁ h₂ => simp only [map_add, mul_add, add_mul, h₁, h₂]
    | tmul a b =>
      rw [parityAut_totalGrading_tmul, gradedProductProjRep_apply_tmul, gradedProductProjRep_apply_tmul]
      have hVL : gradedLeftProjHom ρ₁ H₂ (parityAut 𝒜 (a : A)) * V₁₂ = V₁₂ * gradedLeftProjHom ρ₁ H₂ (a : A) := by rw [gradedLeftProjHom_apply, gradedLeftProjHom_apply]; dsimp only [V₁₂]; rw [← completion_mul_clm, ← completion_mul_clm, ← TensorProduct.mapL_mul, ← TensorProduct.mapL_mul, mul_one, one_mul, hV₁_mul]
      have hVR : V₁₂ * gradedRightProjHom hℬ V₁ hV₁sq hV₁s ρ₂ (b : B) = gradedRightProjHom hℬ V₁ hV₁sq hV₁s ρ₂ (parityAut ℬ (b : B)) * V₁₂ := by
        rw [gradedRightProjHom_apply, gradedRightProjHom_apply]; dsimp only [V₁₂]
        have hPpV : V₁ * ((1 / 2 : ℂ) • (1 + V₁)) = ((1 / 2 : ℂ) • (1 + V₁)) * V₁ := by rw [Algebra.mul_smul_comm, Algebra.smul_mul_assoc, mul_add, add_mul, mul_one, one_mul]
        have hPmV : V₁ * ((1 / 2 : ℂ) • (1 - V₁)) = ((1 / 2 : ℂ) • (1 - V₁)) * V₁ := by rw [Algebra.mul_smul_comm, Algebra.smul_mul_assoc, mul_sub, sub_mul, mul_one, one_mul]
        simp only [mul_add, add_mul, ← completion_mul_clm, ← TensorProduct.mapL_mul, hPpV, hPmV, hV₂_mul]
      calc _ = gradedLeftProjHom ρ₁ H₂ (parityAut 𝒜 (a : A)) * gradedRightProjHom hℬ V₁ hV₁sq hV₁s ρ₂ (parityAut ℬ (b : B)) * (V₁₂ * V₁₂) := by rw [hV₁₂_sq, mul_one]
        _ = gradedLeftProjHom ρ₁ H₂ (parityAut 𝒜 (a : A)) * ((gradedRightProjHom hℬ V₁ hV₁sq hV₁s ρ₂ (parityAut ℬ (b : B)) * V₁₂) * V₁₂) := by simp only [mul_assoc]
        _ = (gradedLeftProjHom ρ₁ H₂ (parityAut 𝒜 (a : A)) * V₁₂) * gradedRightProjHom hℬ V₁ hV₁sq hV₁s ρ₂ (b : B) * V₁₂ := by rw [← hVR]; simp only [mul_assoc]
        _ = V₁₂ * (gradedLeftProjHom ρ₁ H₂ (a : A) * gradedRightProjHom hℬ V₁ hV₁sq hV₁s ρ₂ (b : B)) * V₁₂ := by rw [hVL]; simp only [mul_assoc]
  spatialRepSeminorm h𝒜 hℬ π₁₂ V₁₂ hV₁₂_sq hV₁₂_norm hπ_parity fun a b => by rw [gradedProductProjRep_apply_tmul]; exact (norm_mul_le _ _).trans (mul_le_mul (NonUnitalStarAlgHom.norm_apply_le (gradedLeftProjHom ρ₁ H₂) a) (NonUnitalStarAlgHom.norm_apply_le (gradedRightProjHom hℬ V₁ hV₁sq hV₁s ρ₂) b) (norm_nonneg _) (norm_nonneg a))
/-- Spatial graded GNS product seminorm induced by a pair of even states `(φ₁, φ₂)`. -/
def spatialProductSeminorm (h𝒜 : IsZ2GradedStarAlgebra 𝒜) (hℬ : IsZ2GradedStarAlgebra ℬ) (φ₁ : A →ₚ[ℂ] ℂ) (φ₂ : B →ₚ[ℂ] ℂ) (hφ₁ : IsEvenState 𝒜 φ₁.toLinearMap) (hφ₂ : IsEvenState ℬ φ₂.toLinearMap) : GradedCStarSeminorm 𝒜 ℬ :=
  spatialProjSeminorm h𝒜 hℬ φ₁.gnsStarAlgHom (parityGNSUnitary h𝒜 φ₁ hφ₁) (parityGNSUnitary_sq h𝒜 φ₁ hφ₁) (parityGNSUnitary_star h𝒜 φ₁ hφ₁) (parityGNSUnitary_mul_gns h𝒜 φ₁ hφ₁) φ₂.gnsStarAlgHom (parityGNSUnitary hℬ φ₂ hφ₂) (parityGNSUnitary_sq hℬ φ₂ hφ₂) (parityGNSUnitary_star hℬ φ₂ hφ₂) (parityGNSUnitary_mul_gns hℬ φ₂ hφ₂)
/-- Spatial graded `C*`-seminorms arising from pairs of normalized even states. -/
def SpatialSeminorms (h𝒜 : IsZ2GradedStarAlgebra 𝒜) (hℬ : IsZ2GradedStarAlgebra ℬ) : Set (GradedCStarSeminorm 𝒜 ℬ) := { p | ∃ (φ₁ : A →ₚ[ℂ] ℂ) (φ₂ : B →ₚ[ℂ] ℂ) (_ : φ₁ 1 = 1) (_ : φ₂ 1 = 1) (hφ₁ : IsEvenState 𝒜 φ₁.toLinearMap) (hφ₂ : IsEvenState ℬ φ₂.toLinearMap), p = spatialProductSeminorm h𝒜 hℬ φ₁ φ₂ hφ₁ hφ₂ }
/-- Minimal (spatial) graded `C*`-seminorm `‖·‖_min` on `𝒜 ᵍ⊗[ℂ] ℬ`. -/
def gradedMinNorm (𝒜 : ZMod 2 → Submodule ℂ A) [GradedAlgebra 𝒜] (h𝒜 : IsZ2GradedStarAlgebra 𝒜) (ℬ : ZMod 2 → Submodule ℂ B) [GradedAlgebra ℬ] (hℬ : IsZ2GradedStarAlgebra ℬ) : GradedCStarSeminorm 𝒜 ℬ := gradedCStarSeminorm_sSup (SpatialSeminorms h𝒜 hℬ)
theorem spatialProductSeminorm_le_gradedMinNorm (h𝒜 : IsZ2GradedStarAlgebra 𝒜) (hℬ : IsZ2GradedStarAlgebra ℬ) (φ₁ : A →ₚ[ℂ] ℂ) (φ₂ : B →ₚ[ℂ] ℂ) (h1 : φ₁ 1 = 1) (h2 : φ₂ 1 = 1) (hφ₁ : IsEvenState 𝒜 φ₁.toLinearMap) (hφ₂ : IsEvenState ℬ φ₂.toLinearMap) : spatialProductSeminorm h𝒜 hℬ φ₁ φ₂ hφ₁ hφ₂ ≤ gradedMinNorm 𝒜 h𝒜 ℬ hℬ := le_gradedCStarSeminorm_sSup ⟨φ₁, φ₂, h1, h2, hφ₁, hφ₂, rfl⟩
/-- Fundamental lattice ordering: `‖·‖_min ≤ ‖·‖_max` on `𝒜 ᵍ⊗[ℂ] ℬ`. -/
theorem gradedMinNorm_le_gradedMaxNorm (𝒜 : ZMod 2 → Submodule ℂ A) [GradedAlgebra 𝒜] (h𝒜 : IsZ2GradedStarAlgebra 𝒜) (ℬ : ZMod 2 → Submodule ℂ B) [GradedAlgebra ℬ] (hℬ : IsZ2GradedStarAlgebra ℬ) : gradedMinNorm 𝒜 h𝒜 ℬ hℬ ≤ gradedMaxNorm 𝒜 ℬ := gradedCStarSeminorm_sSup_le fun p _ => le_gradedMaxNorm p
omit [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A] [CStarAlgebra B] [PartialOrder B] [StarOrderedRing B] in private def toProjOrbitMap {H₁ H₂ : Type*} [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁] [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂] (ι₁ : A →ₗ[ℂ] H₁) (ι₂ : B →ₗ[ℂ] H₂) : (𝒜 ᵍ⊗[ℂ] ℬ) →ₗ[ℂ] Completion (H₁ ⊗[ℂ] H₂) :=
  (Completion.toComplL : (H₁ ⊗[ℂ] H₂) →L[ℂ] Completion (H₁ ⊗[ℂ] H₂)).toLinearMap ∘ₗ TensorProduct.map ι₁ ι₂ ∘ₗ (GradedTensorProduct.of ℂ 𝒜 ℬ).symm.toLinearMap
private def toGNSProductMap (φ₁ : A →ₚ[ℂ] ℂ) (φ₂ : B →ₚ[ℂ] ℂ) : (𝒜 ᵍ⊗[ℂ] ℬ) →ₗ[ℂ] Completion (φ₁.GNS ⊗[ℂ] φ₂.GNS) := toProjOrbitMap (gnsOrbitMap φ₁) (gnsOrbitMap φ₂)
private theorem toGNSProductMap_denseRange (φ₁ : A →ₚ[ℂ] ℂ) (φ₂ : B →ₚ[ℂ] ℂ) : DenseRange (toGNSProductMap (𝒜 := 𝒜) (ℬ := ℬ) φ₁ φ₂) := by
  rw [Metric.denseRange_iff]; intro x ε hε; obtain ⟨t, ht⟩ := Metric.mem_closure_range_iff.mp ((Completion.denseRange_coe (α := φ₁.GNS ⊗[ℂ] φ₂.GNS)).closure_range ▸ Set.mem_univ x) (ε / 2) (half_pos hε)
  have ht_approx : ∀ u : φ₁.GNS ⊗[ℂ] φ₂.GNS, ∀ δ > 0, ∃ z : 𝒜 ᵍ⊗[ℂ] ℬ, dist (u : Completion (φ₁.GNS ⊗[ℂ] φ₂.GNS)) (toGNSProductMap (𝒜 := 𝒜) (ℬ := ℬ) φ₁ φ₂ z) < δ := by
    intro u δ hδ; induction u using TensorProduct.inductionOn generalizing δ with
    | add _ _ h₁ h₂ => obtain ⟨z₁, hz₁⟩ := h₁ (δ / 2) (half_pos hδ); obtain ⟨z₂, hz₂⟩ := h₂ (δ / 2) (half_pos hδ); exact ⟨z₁ + z₂, by rw [Completion.coe_add, map_add]; exact (dist_add_add_le _ _ _ _).trans_lt (by linarith)⟩
    | tmul e f =>
        obtain ⟨a, ha⟩ := Metric.mem_closure_range_iff.mp ((gnsOrbitMap_denseRange φ₁).closure_range ▸ Set.mem_univ e) (δ / (2 * (‖f‖ + 1))) (by positivity)
        obtain ⟨b, hb⟩ := Metric.mem_closure_range_iff.mp ((gnsOrbitMap_denseRange φ₂).closure_range ▸ Set.mem_univ f) (δ / (2 * (‖gnsOrbitMap φ₁ a‖ + 1))) (by positivity)
        refine ⟨a ᵍ⊗ₜ[ℂ] b, ?_⟩; change dist ((e ⊗ₜ[ℂ] f : φ₁.GNS ⊗[ℂ] φ₂.GNS) : Completion (φ₁.GNS ⊗[ℂ] φ₂.GNS)) ((gnsOrbitMap φ₁ a ⊗ₜ[ℂ] gnsOrbitMap φ₂ b : φ₁.GNS ⊗[ℂ] φ₂.GNS) : Completion (φ₁.GNS ⊗[ℂ] φ₂.GNS)) < δ
        rw [dist_eq_norm, ← Completion.coe_sub, Completion.norm_coe, show e ⊗ₜ[ℂ] f - gnsOrbitMap φ₁ a ⊗ₜ[ℂ] gnsOrbitMap φ₂ b = (e - gnsOrbitMap φ₁ a) ⊗ₜ[ℂ] f + gnsOrbitMap φ₁ a ⊗ₜ[ℂ] (f - gnsOrbitMap φ₂ b) by rw [TensorProduct.sub_tmul, TensorProduct.tmul_sub]; abel]; rw [dist_eq_norm] at ha hb
        refine (norm_add_le _ _).trans_lt ?_; rw [TensorProduct.norm_tmul, TensorProduct.norm_tmul]
        have h1 : ‖e - gnsOrbitMap φ₁ a‖ * ‖f‖ < δ / 2 := (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right zero_le_one : ‖f‖ ≤ ‖f‖ + 1) (norm_nonneg _)).trans_lt ((mul_lt_mul_of_pos_right ha (by positivity)).trans_eq (by field_simp))
        have h2 : ‖gnsOrbitMap φ₁ a‖ * ‖f - gnsOrbitMap φ₂ b‖ < δ / 2 := (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one : ‖gnsOrbitMap φ₁ a‖ ≤ ‖gnsOrbitMap φ₁ a‖ + 1) (norm_nonneg _)).trans_lt ((mul_lt_mul_of_pos_left hb (by positivity)).trans_eq (by field_simp)); linarith
  obtain ⟨z, hz⟩ := ht_approx t (ε / 2) (half_pos hε); exact ⟨z, (dist_triangle x (t : Completion _) _).trans_lt (by linarith)⟩
private theorem gradedProductProjRep_orbit {H₁ H₂ : Type*} [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁] [CompleteSpace H₁] [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂] [CompleteSpace H₂] (h𝒜 : IsZ2GradedStarAlgebra 𝒜) (hℬ : IsZ2GradedStarAlgebra ℬ) (ρ₁ : A →⋆ₐ[ℂ] (H₁ →L[ℂ] H₁)) (V₁ : H₁ →L[ℂ] H₁) (hV₁sq : V₁ * V₁ = 1) (hV₁s : star V₁ = V₁) (hV₁_mul : ∀ a, V₁ * ρ₁ a = ρ₁ (parityAut 𝒜 a) * V₁) (ρ₂ : B →⋆ₐ[ℂ] (H₂ →L[ℂ] H₂)) (ι₁ : A →ₗ[ℂ] H₁) (ι₂ : B →ₗ[ℂ] H₂) (horb₁ : ∀ x a, ρ₁ x (ι₁ a) = ι₁ (x * a)) (horb₂ : ∀ y b, ρ₂ y (ι₂ b) = ι₂ (y * b)) (hV₁_ι : ∀ a, V₁ (ι₁ a) = ι₁ (parityAut 𝒜 a)) (z w : 𝒜 ᵍ⊗[ℂ] ℬ) :
    gradedProductProjRep h𝒜 hℬ ρ₁ V₁ hV₁sq hV₁s hV₁_mul ρ₂ z (toProjOrbitMap (𝒜 := 𝒜) (ℬ := ℬ) ι₁ ι₂ w) = toProjOrbitMap (𝒜 := 𝒜) (ℬ := ℬ) ι₁ ι₂ (z * w) := by
  induction z using totalGrading_inductionOn 𝒜 ℬ with
  | zero => simp
  | add _ _ h₁ h₂ => simp only [map_add, add_apply, add_mul, h₁, h₂]
  | tmul a₁ b₁ =>
    rename_i i₁ j₁; induction w using totalGrading_inductionOn 𝒜 ℬ with
    | zero => simp
    | add _ _ h₁ h₂ => simp only [map_add, mul_add, h₁, h₂]
    | tmul a₂ b₂ =>
        rename_i i₂ j₂
        have hVa₂ : V₁ (ι₁ (a₂ : A)) = ((-1 : ℂ) ^ i₂.val) • ι₁ (a₂ : A) := by rw [hV₁_ι]; rcases zmod2_cases i₂ with rfl | rfl <;> [ (rw [parityAut_even 𝒜 a₂.2]; simp); (rw [parityAut_odd 𝒜 a₂.2, map_neg]; simp [ZMod.val_one]) ]
        have htmul : ∀ x y, toProjOrbitMap (𝒜 := 𝒜) (ℬ := ℬ) ι₁ ι₂ (x ᵍ⊗ₜ[ℂ] y) = ((ι₁ x ⊗ₜ[ℂ] ι₂ y : H₁ ⊗[ℂ] H₂) : Completion (H₁ ⊗[ℂ] H₂)) := fun _ _ => rfl
        rw [gradedProductProjRep_apply_tmul, mul_apply_eq_comp, GradedTensorProduct.tmul_coe_mul_coe_tmul 𝒜 ℬ (a₁ : A) b₁ a₂ (b₂ : B), unitsNegOne_uzpow_smul (R := ℂ), map_smul, htmul, htmul, gradedLeftProjHom_apply, gradedRightProjHom_apply]; simp only [add_apply, completion_apply_coe, TensorProduct.mapL_tmul, smul_apply, sub_apply, one_apply_eq_self, hVa₂]
        have hhalf : ∀ v : H₁, (2⁻¹ : ℂ) • v + (2⁻¹ : ℂ) • v = v := fun v => (by rw [← add_smul]; norm_num)
        rcases zmod2_cases i₂ with rfl | rfl <;> rcases zmod2_cases j₁ with rfl | rfl
        · simp [horb₁, horb₂, hhalf]
        · simp [horb₁, horb₂, hhalf]
        · simp [ZMod.val_one, parityAut_even ℬ b₁.2, horb₁, horb₂, hhalf, Completion.coe_zero]
        · simp [ZMod.val_one, parityAut_odd ℬ b₁.2, horb₁, horb₂, hhalf]; rw [TensorProduct.tmul_neg, Completion.coe_neg, Completion.coe_zero, zero_add]
private theorem gradedProductProjRep_orbit_inner {H₁ H₂ : Type*} [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁] [CompleteSpace H₁] [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂] [CompleteSpace H₂] (h𝒜 : IsZ2GradedStarAlgebra 𝒜) (hℬ : IsZ2GradedStarAlgebra ℬ) (ρ₁ : A →⋆ₐ[ℂ] (H₁ →L[ℂ] H₁)) (V₁ : H₁ →L[ℂ] H₁) (hV₁sq : V₁ * V₁ = 1) (hV₁s : star V₁ = V₁) (hV₁_mul : ∀ a, V₁ * ρ₁ a = ρ₁ (parityAut 𝒜 a) * V₁) (ρ₂ : B →⋆ₐ[ℂ] (H₂ →L[ℂ] H₂)) (ι₁ : A →ₗ[ℂ] H₁) (ι₂ : B →ₗ[ℂ] H₂) (horb₁ : ∀ x a, ρ₁ x (ι₁ a) = ι₁ (x * a)) (horb₂ : ∀ y b, ρ₂ y (ι₂ b) = ι₂ (y * b)) (hV₁_ι : ∀ a, V₁ (ι₁ a) = ι₁ (parityAut 𝒜 a)) (hV₁_one : V₁ (ι₁ 1) = ι₁ 1) (ψ₁ : A →ₗ[ℂ] ℂ) (ψ₂ : B →ₗ[ℂ] ℂ) (hψ₁ : ∀ a, ψ₁ a = ⟪ι₁ 1, ρ₁ a (ι₁ 1)⟫_ℂ) (hψ₂ : ∀ b, ψ₂ b = ⟪ι₂ 1, ρ₂ b (ι₂ 1)⟫_ℂ) (w₁ w₂ : 𝒜 ᵍ⊗[ℂ] ℬ) :
    letI : StarRing (𝒜 ᵍ⊗[ℂ] ℬ) := koszulStarRing h𝒜 hℬ; ⟪toProjOrbitMap (𝒜 := 𝒜) (ℬ := ℬ) ι₁ ι₂ w₁, toProjOrbitMap (𝒜 := 𝒜) (ℬ := ℬ) ι₁ ι₂ w₂⟫_ℂ = gradedProductFunctional 𝒜 ℬ ψ₁ ψ₂ (star w₁ * w₂) := by
  let : StarRing (𝒜 ᵍ⊗[ℂ] ℬ) := koszulStarRing h𝒜 hℬ; have hwrap : ∀ w, toProjOrbitMap (𝒜 := 𝒜) (ℬ := ℬ) ι₁ ι₂ w = gradedProductProjRep h𝒜 hℬ ρ₁ V₁ hV₁sq hV₁s hV₁_mul ρ₂ w ((ι₁ 1 ⊗ₜ[ℂ] ι₂ 1 : H₁ ⊗[ℂ] H₂) : Completion (H₁ ⊗[ℂ] H₂)) := fun w => by have h1 : toProjOrbitMap (𝒜 := 𝒜) (ℬ := ℬ) ι₁ ι₂ 1 = ((ι₁ 1 ⊗ₜ[ℂ] ι₂ 1 : H₁ ⊗[ℂ] H₂) : Completion (H₁ ⊗[ℂ] H₂)) := rfl; simpa only [mul_one, h1] using (gradedProductProjRep_orbit h𝒜 hℬ ρ₁ V₁ hV₁sq hV₁s hV₁_mul ρ₂ ι₁ ι₂ horb₁ horb₂ hV₁_ι w 1).symm
  rw [hwrap w₁, hwrap w₂, ← adjoint_inner_right, ← star_eq_adjoint, ← map_star, ← mul_apply_eq_comp, ← map_mul]; exact gradedProductProjRep_vector_recovery h𝒜 hℬ ρ₁ V₁ hV₁sq hV₁s hV₁_mul ρ₂ (ι₁ 1) (ι₂ 1) hV₁_one ψ₁ ψ₂ hψ₁ hψ₂ (star w₁ * w₂)
omit [PartialOrder A] [StarOrderedRing A] [PartialOrder B] [StarOrderedRing B] in private theorem starAlgHom_norm_le_of_dense_orbit {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] (h𝒜 : IsZ2GradedStarAlgebra 𝒜) (hℬ : IsZ2GradedStarAlgebra ℬ) (π : letI : StarRing (𝒜 ᵍ⊗[ℂ] ℬ) := koszulStarRing h𝒜 hℬ; (𝒜 ᵍ⊗[ℂ] ℬ) →⋆ₐ[ℂ] (H →L[ℂ] H)) (ι : (𝒜 ᵍ⊗[ℂ] ℬ) →ₗ[ℂ] H) (hdense : DenseRange ι) (hact : ∀ z w, π z (ι w) = ι (z * w)) (ψ : (𝒜 ᵍ⊗[ℂ] ℬ) →ₗ[ℂ] ℂ) (hinner : letI : StarRing (𝒜 ᵍ⊗[ℂ] ℬ) := koszulStarRing h𝒜 hℬ; ∀ w₁ w₂, ⟪ι w₁, ι w₂⟫_ℂ = ψ (star w₁ * w₂)) (p : GradedCStarSeminorm 𝒜 ℬ) (C : ℝ) (hC : ∀ w, ‖ψ w‖ ≤ C * p w) (z : 𝒜 ᵍ⊗[ℂ] ℬ) : ‖π z‖ ≤ p z := by
  let : StarRing (𝒜 ᵍ⊗[ℂ] ℬ) := koszulStarRing h𝒜 hℬ; refine opNorm_le_bound _ (p.nonneg z) fun x => ?_
  have hd : ∀ w : 𝒜 ᵍ⊗[ℂ] ℬ, ‖π z (ι w)‖ ≤ p z * ‖ι w‖ := fun w => by
    by_cases hw0 : ι w = 0
    · simp [hw0]
    · set nv := ‖ι w‖; have hnv_pos : 0 < nv := norm_pos_iff.mpr hw0; let w' : 𝒜 ᵍ⊗[ℂ] ℬ := (nv⁻¹ : ℂ) • w; have hw'_norm : ‖ι w'‖ = 1 := by rw [map_smul, norm_smul, norm_inv, Complex.norm_real, Real.norm_of_nonneg hnv_pos.le, inv_mul_cancel₀ hnv_pos.ne']
      have hiter : ∀ n : ℕ, ‖π z (ι w')‖ ^ (2 ^ (n + 1)) ≤ ‖⟪ι w', π ((star z * z) ^ (2 ^ n)) (ι w')⟫_ℂ‖ := fun n => by
        induction n with
        | zero => simp only [zero_add, pow_zero, pow_one]; rw [show ‖π z (ι w')‖ ^ 2 = ‖⟪π z (ι w'), π z (ι w')⟫_ℂ‖ by rw [inner_self_eq_norm_sq_to_K, norm_pow, RCLike.norm_ofReal, abs_of_nonneg (norm_nonneg _)], ← adjoint_inner_right, ← star_eq_adjoint, ← map_star, ← mul_apply_eq_comp, ← map_mul]
        | succ n ih => let T := π ((star z * z) ^ (2 ^ n)); have hT_sa : star T = T := by simp [T, map_pow, map_mul, map_star]
                       have hcs : ‖⟪ι w', T (ι w')⟫_ℂ‖ ≤ ‖T (ι w')‖ := by simpa [hw'_norm] using norm_inner_le_norm (ι w') (T (ι w'))
                       exact ((pow_le_pow_left₀ (by positivity) ih 2).trans_eq' (by rw [← pow_mul, ← pow_succ])).trans ((pow_le_pow_left₀ (norm_nonneg _) hcs 2).trans_eq (by rw [show ‖T (ι w')‖ ^ 2 = ‖⟪T (ι w'), T (ι w')⟫_ℂ‖ by rw [inner_self_eq_norm_sq_to_K, norm_pow, RCLike.norm_ofReal, abs_of_nonneg (norm_nonneg _)], ← adjoint_inner_right, ← star_eq_adjoint, hT_sa, ← mul_apply_eq_comp]; congr 2; simp only [T, ← map_mul, ← pow_add, ← two_mul, ← pow_succ']))
      have hbound_n : ∀ n : ℕ, ‖π z (ι w')‖ ^ (2 ^ (n + 1)) ≤ (max C 0 * p w' ^ 2) * p z ^ (2 ^ (n + 1)) := fun n => by
        refine (hiter n).trans ?_; rw [hact, hinner]
        have hp_pow : ∀ k : ℕ, 1 ≤ k → p ((star z * z) ^ k) ≤ p (star z * z) ^ k := fun k hk => by induction k with | zero => omega | succ m ihm => rcases m with _ | m <;> [simp; (rw [pow_succ, pow_succ]; exact (p.mul_le _ _).trans (mul_le_mul_of_nonneg_right (ihm (Nat.succ_pos _)) (p.nonneg _)))]
        have hp_mul := (p.mul_le (star w') ((star z * z) ^ (2 ^ n) * w')).trans (mul_le_mul_of_nonneg_left ((p.mul_le _ _).trans (mul_le_mul_of_nonneg_right (hp_pow (2 ^ n) Nat.one_le_two_pow) (p.nonneg _))) (p.nonneg _))
        have hp_exp : (p z ^ 2) ^ (2 ^ n) = p z ^ (2 ^ (n + 1)) := (by rw [← pow_mul, ← pow_succ']); rw [p.map_star h𝒜 hℬ, p.cstar, hp_exp] at hp_mul; exact (hC _).trans ((mul_le_mul_of_nonneg_right (le_max_left C 0) (p.nonneg _)).trans ((mul_le_mul_of_nonneg_left hp_mul (le_max_right C 0)).trans_eq (by ring)))
      have hunit : ‖π z (ι w')‖ ≤ p z := by
        by_contra hgt; push Not at hgt; by_cases hpz0 : p z = 0
        · have h0 := hbound_n 0; simp [hpz0] at h0; rw [h0, norm_zero, hpz0] at hgt; exact lt_irrefl 0 hgt
        · have hpz_pos : 0 < p z := lt_of_le_of_ne (p.nonneg z) (Ne.symm hpz0); obtain ⟨n, hn⟩ := (tendsto_pow_atTop_atTop_of_one_lt ((one_lt_div hpz_pos).mpr hgt)).eventually_gt_atTop (max C 0 * p w' ^ 2) |>.exists
          have hbn := hbound_n n; rw [← div_le_iff₀ (pow_pos hpz_pos _), ← div_pow] at hbn; exact absurd (hn.trans_le (pow_le_pow_right₀ ((one_lt_div hpz_pos).mpr hgt).le (Nat.lt_two_pow_self.le.trans (Nat.pow_le_pow_right two_pos (Nat.le_succ n))))) (not_lt_of_ge hbn)
      have hscaled : ι w = (nv : ℂ) • ι w' := (by dsimp only [w']; rw [map_smul, smul_smul, ← Complex.ofReal_inv, ← Complex.ofReal_mul, mul_inv_cancel₀ hnv_pos.ne', Complex.ofReal_one, one_smul]); rw [hscaled, map_smul, norm_smul, Complex.norm_real, Real.norm_of_nonneg hnv_pos.le, mul_comm nv]; exact mul_le_mul_of_nonneg_right hunit hnv_pos.le
  exact (isClosed_le (continuous_norm.comp (π z).continuous) (continuous_const.mul continuous_norm)).closure_subset_iff.mpr (Set.range_subset_iff.mpr hd) (hdense.closure_range ▸ Set.mem_univ x)
/-- Conditional `BUCKET 2` minimality theorem: if a compatible `p` dominates every even graded product functional up to a constant, then `‖·‖_min ≤ p`. -/
theorem gradedMinNorm_le_of_productState_bounded (𝒜 : ZMod 2 → Submodule ℂ A) [GradedAlgebra 𝒜] (h𝒜 : IsZ2GradedStarAlgebra 𝒜) (ℬ : ZMod 2 → Submodule ℂ B) [GradedAlgebra ℬ] (hℬ : IsZ2GradedStarAlgebra ℬ) (p : GradedCStarSeminorm 𝒜 ℬ)
    (hp_dom : ∀ (φ₁ : A →ₚ[ℂ] ℂ) (φ₂ : B →ₚ[ℂ] ℂ), φ₁ 1 = 1 → φ₂ 1 = 1 → IsEvenState 𝒜 φ₁.toLinearMap → IsEvenState ℬ φ₂.toLinearMap → ∃ C : ℝ, ∀ w : 𝒜 ᵍ⊗[ℂ] ℬ, ‖gradedProductFunctional 𝒜 ℬ φ₁.toLinearMap φ₂.toLinearMap w‖ ≤ C * p w) : gradedMinNorm 𝒜 h𝒜 ℬ hℬ ≤ p := by
  refine gradedCStarSeminorm_sSup_le ?_; rintro _ ⟨φ₁, φ₂, h1, h2, hφ₁, hφ₂, rfl⟩ z; obtain ⟨C, hC⟩ := hp_dom φ₁ φ₂ h1 h2 hφ₁ hφ₂
  have horb₁ : ∀ x (a : A), φ₁.gnsStarAlgHom x (gnsOrbitMap φ₁ a) = gnsOrbitMap φ₁ (x * a) := fun x a => (by simp [gnsOrbitMap, PositiveLinearMap.gnsNonUnitalStarAlgHom_apply_coe, PositiveLinearMap.leftMulMapPreGNS_apply]); have horb₂ : ∀ y (b : B), φ₂.gnsStarAlgHom y (gnsOrbitMap φ₂ b) = gnsOrbitMap φ₂ (y * b) := fun y b => (by simp [gnsOrbitMap, PositiveLinearMap.gnsNonUnitalStarAlgHom_apply_coe, PositiveLinearMap.leftMulMapPreGNS_apply]); have hV₁_ι : ∀ a : A, parityGNSUnitary h𝒜 φ₁ hφ₁ (gnsOrbitMap φ₁ a) = gnsOrbitMap φ₁ (parityAut 𝒜 a) := parityGNSUnitary_apply_coe h𝒜 φ₁ hφ₁; change ‖gradedProductGNSRep h𝒜 hℬ φ₁ φ₂ hφ₁ z‖ ≤ p z
  exact starAlgHom_norm_le_of_dense_orbit h𝒜 hℬ (gradedProductGNSRep h𝒜 hℬ φ₁ φ₂ hφ₁) (toGNSProductMap φ₁ φ₂) (toGNSProductMap_denseRange φ₁ φ₂) (gradedProductProjRep_orbit h𝒜 hℬ φ₁.gnsStarAlgHom _ (parityGNSUnitary_sq h𝒜 φ₁ hφ₁) (parityGNSUnitary_star h𝒜 φ₁ hφ₁) (parityGNSUnitary_mul_gns h𝒜 φ₁ hφ₁) φ₂.gnsStarAlgHom (gnsOrbitMap φ₁) (gnsOrbitMap φ₂) horb₁ horb₂ hV₁_ι) (gradedProductFunctional 𝒜 ℬ φ₁.toLinearMap φ₂.toLinearMap) (gradedProductProjRep_orbit_inner h𝒜 hℬ φ₁.gnsStarAlgHom _ (parityGNSUnitary_sq h𝒜 φ₁ hφ₁) (parityGNSUnitary_star h𝒜 φ₁ hφ₁) (parityGNSUnitary_mul_gns h𝒜 φ₁ hφ₁) φ₂.gnsStarAlgHom (gnsOrbitMap φ₁) (gnsOrbitMap φ₂) horb₁ horb₂ hV₁_ι (parityGNSUnitary_cyclicVector h𝒜 φ₁ hφ₁) φ₁.toLinearMap φ₂.toLinearMap (fun a => (cyclicVector_inner_gnsStarAlgHom φ₁ a).symm) (fun b => (cyclicVector_inner_gnsStarAlgHom φ₂ b).symm)) p C hC z
end MinNorm
end GradedCStarSeminormLattice
/-! ## Section 5: Explicit `BUCKET 3` Boundaries -/
section Bucket3Boundaries
/-- **`BUCKET 3` Boundary (Non-Nuclearity Separation)**: `gradedMinNorm < gradedMaxNorm` on `C*_r(𝔽₂) ᵍ⊗[ℂ] C*_r(𝔽₂)` (requires Kirchberg's non-nuclearity theorem, absent in Mathlib `d13f23b7`). -/
def NonNuclearGradedSeparationBoundary : Type _ :=
  { P : Σ' (A : Type) (_ : CStarAlgebra A) (_ : PartialOrder A) (_ : StarOrderedRing A) (𝒜 : ZMod 2 → Submodule ℂ A), GradedAlgebra 𝒜 // match P with | ⟨_, _, _, _, 𝒜, _⟩ => ∃ (h𝒜 : IsZ2GradedStarAlgebra 𝒜) (z : 𝒜 ᵍ⊗[ℂ] 𝒜), gradedMinNorm 𝒜 h𝒜 𝒜 h𝒜 z < gradedMaxNorm 𝒜 𝒜 z }
/-- **`BUCKET 3` Boundary (Takesaki Unconditional Minimality / Slice-Map)**: every faithful graded `C*`-seminorm dominates `gradedMinNorm` (requires weak*-compactness, Krein–Milman on even states, Gelfand duality). -/
def TakesakiGradedMinimalityBoundary {A : Type*} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A] (𝒜 : ZMod 2 → Submodule ℂ A) [GradedAlgebra 𝒜] (h𝒜 : IsZ2GradedStarAlgebra 𝒜)
    {B : Type*} [CStarAlgebra B] [PartialOrder B] [StarOrderedRing B] (ℬ : ZMod 2 → Submodule ℂ B) [GradedAlgebra ℬ] (hℬ : IsZ2GradedStarAlgebra ℬ) : Prop :=
  ∀ p : GradedCStarSeminorm 𝒜 ℬ, (∀ z : 𝒜 ᵍ⊗[ℂ] ℬ, p z = 0 → z = 0) → gradedMinNorm 𝒜 h𝒜 ℬ hℬ ≤ p
end Bucket3Boundaries
end InfoGeometry.OperatorAlgebra.GradedCStarNormLattice
