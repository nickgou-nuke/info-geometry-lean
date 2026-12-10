/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import InfoGeometry.LLM.PositionalEncodingArchetypes
import InfoGeometry.PositionalEncodingGroupTheory
import InfoGeometry.LLM.PositionalEncodingClassification
import InfoGeometry.LLM.PositionalEncodingRepresentation

set_option autoImplicit false

namespace InfoGeometry.LLM.PositionalEncodingArchetypesAudit

open Matrix
open InfoGeometry.PositionalEncodingGroupTheory
open InfoGeometry.LLM.PositionalEncodingRepresentation
open InfoGeometry.LLM.PositionalEncodingClassification
open InfoGeometry.LLM.PositionalEncodingArchetypes

/-! ## 1. Axiom Audit for `InfoGeometry.LLM.PositionalEncodingArchetypes` -/

#print axioms InfoGeometry.LLM.PositionalEncodingArchetypes.continuousTime_attentionScore_eq_relative
#print axioms InfoGeometry.LLM.PositionalEncodingArchetypes.encoding_transpose_mul_self
#print axioms InfoGeometry.LLM.PositionalEncodingArchetypes.encoding_self_mul_transpose
#print axioms InfoGeometry.LLM.PositionalEncodingArchetypes.encoding_isUnit_keyFactor
#print axioms InfoGeometry.LLM.PositionalEncodingArchetypes.encoding_isUnit_queryTranspose
#print axioms InfoGeometry.LLM.PositionalEncodingArchetypes.encoding_queryTranspose_eq_inv_keyFactor
#print axioms InfoGeometry.LLM.PositionalEncodingArchetypes.encoding_keyFactor_eq_inv_queryTranspose
#print axioms InfoGeometry.LLM.PositionalEncodingArchetypes.encoding_queryFactor_eq_inv_keyFactor_transpose
#print axioms InfoGeometry.LLM.PositionalEncodingArchetypes.encoding_relative_neg_mul
#print axioms InfoGeometry.LLM.PositionalEncodingArchetypes.encoding_relative_neg_eq_inv
#print axioms InfoGeometry.LLM.PositionalEncodingArchetypes.toTranslationCovariantModifiers
#print axioms InfoGeometry.LLM.PositionalEncodingArchetypes.toTranslationCovariantModifiers_relativeModifier
#print axioms InfoGeometry.LLM.PositionalEncodingArchetypes.toRealOneParameterFlow
#print axioms InfoGeometry.LLM.PositionalEncodingArchetypes.toRealOneParameterFlow_eval

#print axioms InfoGeometry.LLM.PositionalEncodingArchetypes.matrix_oneParamGroup_hasDerivAt_mul_generator
#print axioms InfoGeometry.LLM.PositionalEncodingArchetypes.matrix_oneParamGroup_commute_generator
#print axioms InfoGeometry.LLM.PositionalEncodingArchetypes.matrix_oneParamGroup_hasDerivAt_generator_mul
#print axioms InfoGeometry.LLM.PositionalEncodingArchetypes.matrix_oneParamGroup_eq_exp
#print axioms InfoGeometry.LLM.PositionalEncodingArchetypes.translationInvariantEncoding_eq_exp
#print axioms InfoGeometry.LLM.PositionalEncodingArchetypes.translationInvariantEncoding_attentionScore_eq_exp

#print axioms InfoGeometry.LLM.PositionalEncodingArchetypes.exp_smul_mulVec_of_eigenvector
#print axioms InfoGeometry.LLM.PositionalEncodingArchetypes.exp_smul_mulVec_of_eigenvector_complex
#print axioms InfoGeometry.LLM.PositionalEncodingArchetypes.attentionScore_exp_eigenvector
#print axioms InfoGeometry.LLM.PositionalEncodingArchetypes.exp_smul_mat1
#print axioms InfoGeometry.LLM.PositionalEncodingArchetypes.scalarEncoding1D
#print axioms InfoGeometry.LLM.PositionalEncodingArchetypes.scalarEncoding1D_hasDerivAt_zero
#print axioms InfoGeometry.LLM.PositionalEncodingArchetypes.scalarMode1D_growth_pos
#print axioms InfoGeometry.LLM.PositionalEncodingArchetypes.scalarMode1D_growth_tendsto
#print axioms InfoGeometry.LLM.PositionalEncodingArchetypes.scalarMode1D_zero_const
#print axioms InfoGeometry.LLM.PositionalEncodingArchetypes.scalarMode1D_decay_lt_one
#print axioms InfoGeometry.LLM.PositionalEncodingArchetypes.scalarMode1D_decay_tendsto_zero

#print axioms InfoGeometry.LLM.PositionalEncodingArchetypes.realComplexBlock_commute_parts
#print axioms InfoGeometry.LLM.PositionalEncodingArchetypes.exp_smul_realScalar2
#print axioms InfoGeometry.LLM.PositionalEncodingArchetypes.exp_smul_rotGen2_scaled
#print axioms InfoGeometry.LLM.PositionalEncodingArchetypes.exp_smul_realComplexBlock_factored
#print axioms InfoGeometry.LLM.PositionalEncodingArchetypes.realComplexBlockC
#print axioms InfoGeometry.LLM.PositionalEncodingArchetypes.realComplexBlockC_mulVec_pos
#print axioms InfoGeometry.LLM.PositionalEncodingArchetypes.realComplexBlockC_mulVec_neg
#print axioms InfoGeometry.LLM.PositionalEncodingArchetypes.realComplexBlockC_hasEigenvalue_pos
#print axioms InfoGeometry.LLM.PositionalEncodingArchetypes.realComplexBlockC_hasEigenvalue_neg
#print axioms InfoGeometry.LLM.PositionalEncodingArchetypes.realComplexBlockC_eigenvalue_dichotomy
#print axioms InfoGeometry.LLM.PositionalEncodingArchetypes.realComplexEncoding2D
#print axioms InfoGeometry.LLM.PositionalEncodingArchetypes.realComplexEncoding2D_A_eq_exp
#print axioms InfoGeometry.LLM.PositionalEncodingArchetypes.realComplexEncoding2D_attentionScore
#print axioms InfoGeometry.LLM.PositionalEncodingArchetypes.rot2_dotProduct_self
#print axioms InfoGeometry.LLM.PositionalEncodingArchetypes.realComplexBlock_flow_dotProduct_self
#print axioms InfoGeometry.LLM.PositionalEncodingArchetypes.realComplexBlock_pure_rotation_at_zero_real_part

/-! ## 2. Axiom Audit for Key Upstream Theorems -/

#print axioms InfoGeometry.PositionalEncodingGroupTheory.translation_invariance_implies_one_parameter_group
#print axioms InfoGeometry.LLM.PositionalEncodingRepresentation.eval_eq_exponential_of_hasDerivAt_zero
#print axioms InfoGeometry.LLM.PositionalEncodingClassification.exp_smul_realComplexBlock
#print axioms InfoGeometry.LLM.PositionalEncodingClassification.exp_smul_units_conj

/-! ## 3. Black-Box API Acceptance Checks -/

example (x : ℝ) (q k : ℝ → (Fin 1 → ℝ)) (t s : ℝ) :
    attentionScore ((scalarEncoding1D x).F t *ᵥ q t) ((scalarEncoding1D x).G s *ᵥ k s) =
      attentionScore (q t) ((NormedSpace.exp ((t - s) • (!![x] : EncMatrix 1))) *ᵥ k s) :=
  translationInvariantEncoding_attentionScore_eq_exp
    (scalarEncoding1D x) !![x] (scalarEncoding1D_hasDerivAt_zero x) q k t s

example (a b : ℝ) (q k : ℝ → (Fin 2 → ℝ)) (t s : ℝ) :
    attentionScore ((realComplexEncoding2D a b).F t *ᵥ q t)
        ((realComplexEncoding2D a b).G s *ᵥ k s) =
      attentionScore (q t) ((NormedSpace.exp ((t - s) • realComplexBlock a b)) *ᵥ k s) := by
  have hexp : HasDerivAt (fun u : ℝ => Real.exp (a * u)) a 0 := by
    have hlin : HasDerivAt (fun u : ℝ => a * u) a 0 := by
      have h := (hasDerivAt_id (0 : ℝ)).const_mul a
      simp only [mul_one, id_eq] at h
      exact h
    have h := (Real.hasDerivAt_exp (a * 0)).comp 0 hlin
    simp only [mul_zero, Real.exp_zero, one_mul] at h
    exact h
  have hcos : HasDerivAt (fun u : ℝ => Real.cos (b * u)) 0 0 := by
    have hlin : HasDerivAt (fun u : ℝ => b * u) b 0 := by
      have h := (hasDerivAt_id (0 : ℝ)).const_mul b
      simp only [mul_one, id_eq] at h
      exact h
    have h := (Real.hasDerivAt_cos (b * 0)).comp 0 hlin
    simp only [mul_zero, Real.sin_zero, neg_zero, zero_mul] at h
    exact h
  have hsin : HasDerivAt (fun u : ℝ => Real.sin (b * u)) b 0 := by
    have hlin : HasDerivAt (fun u : ℝ => b * u) b 0 := by
      have h := (hasDerivAt_id (0 : ℝ)).const_mul b
      simp only [mul_one, id_eq] at h
      exact h
    have h := (Real.hasDerivAt_sin (b * 0)).comp 0 hlin
    simp only [mul_zero, Real.cos_zero, one_mul] at h
    exact h
  have hderiv0 : HasDerivAt (realComplexEncoding2D a b).A (realComplexBlock a b) 0 := by
    refine hasDerivAt_pi.mpr fun i => hasDerivAt_pi.mpr fun j => ?_
    fin_cases i <;> fin_cases j
    · simpa [realComplexEncoding2D, realComplexBlock, rot2, Pi.mul_def] using hexp.mul hcos
    · simpa [realComplexEncoding2D, realComplexBlock, rot2, Pi.mul_def, Pi.neg_def] using
        hexp.mul hsin.neg
    · simpa [realComplexEncoding2D, realComplexBlock, rot2, Pi.mul_def] using hexp.mul hsin
    · simpa [realComplexEncoding2D, realComplexBlock, rot2, Pi.mul_def] using hexp.mul hcos
  exact translationInvariantEncoding_attentionScore_eq_exp
    (realComplexEncoding2D a b) (realComplexBlock a b) hderiv0 q k t s

example (t : ℝ) :
    NormedSpace.exp (t • (!![(2 : ℝ), 0; 0, -3] : EncMatrix 2)) *ᵥ ![1, 0] =
      Real.exp (t * 2) • ![1, 0] := by
  refine exp_smul_mulVec_of_eigenvector !![(2 : ℝ), 0; 0, -3] ![1, 0] 2 t ?_
  ext i
  fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]

end InfoGeometry.LLM.PositionalEncodingArchetypesAudit
