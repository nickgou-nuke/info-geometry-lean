/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.Analysis.Matrix.Order
import Mathlib.Tactic

set_option autoImplicit false

/-!
# Coercivity of the finite Feshbach graph Gramian on the model range

The ambient graph Gramian is generally singular off the model space. On a
vector fixed by the model projection, however, its quadratic form is the
Euclidean norm squared plus the squared norm of the complementary response.
This gives a strict lower bound on the model range. The separate regularized
Gramian `I + ωᵀω` is positive definite on the ambient space and supplies an
inverse-square-root factor for the normalization argument.
-/

namespace InfoGeometry.Physics.NuclearFeshbachCornerCoercivity

open Matrix
open scoped MatrixOrder

variable {ι : Type*} [Fintype ι]

/-- Matrix of the graph-map Gram form for a model matrix `P` and correction
map `ω`. -/
def modelGraphGram (P ω : Matrix ι ι ℝ) : Matrix ι ι ℝ :=
  P + ω.transpose * ω

/-- Positive definite ambient regularization of the corner-supported Gramian. -/
def regularizedGraphGram [DecidableEq ι] (ω : Matrix ι ι ℝ) : Matrix ι ι ℝ :=
  1 + ω.transpose * ω

/-- The globally regularized graph Gramian `I + ωᵀω` is positive definite.
Unlike `modelGraphGram`, this operator is invertible on the entire ambient
space, so it can support an ambient inverse-square-root construction. -/
theorem regularizedGraphGram_posDef [DecidableEq ι] (ω : Matrix ι ι ℝ) :
    (regularizedGraphGram ω).PosDef := by
  have hGram : (ω.transpose * ω).PosSemidef := by
    have h := Matrix.PosSemidef.conjTranspose_mul_mul_same
      (Matrix.PosSemidef.one : (1 : Matrix ι ι ℝ).PosSemidef) ω
    simpa using h
  simpa [regularizedGraphGram] using Matrix.PosDef.one.add_posSemidef hGram

/-- The positive square root of the regularized graph Gramian is invertible.
Thus its inverse is a genuine ambient inverse-square-root factor. -/
theorem regularizedGraphGram_sqrt_isUnit [DecidableEq ι]
    (ω : Matrix ι ι ℝ) : IsUnit (CFC.sqrt (regularizedGraphGram ω)) := by
  have hPos := regularizedGraphGram_posDef ω
  have hSq : CFC.sqrt (regularizedGraphGram ω) *
      CFC.sqrt (regularizedGraphGram ω) = regularizedGraphGram ω :=
    CFC.sqrt_mul_sqrt_self (regularizedGraphGram ω) hPos.posSemidef.nonneg
  have hUnitSq : IsUnit (CFC.sqrt (regularizedGraphGram ω) *
      CFC.sqrt (regularizedGraphGram ω)) := by
    rw [hSq]
    exact hPos.isUnit
  exact isUnit_of_mul_isUnit_left hUnitSq

/-- Ambient inverse square root of `I + ωᵀω`, defined using Mathlib's
continuous functional calculus. -/
noncomputable def regularizedGraphInvSqrt [DecidableEq ι]
    (ω : Matrix ι ι ℝ) : Matrix ι ι ℝ :=
  (CFC.sqrt (regularizedGraphGram ω))⁻¹

/-- If the response is supported on the model projection on the right, then
the regularized inverse square root preserves the model range. -/
theorem regularizedGraphInvSqrt_commute_projection [DecidableEq ι]
    (P ω : Matrix ι ι ℝ) (hPsymm : P.transpose = P) (hωP : ω * P = ω) :
    Commute (regularizedGraphInvSqrt ω) P := by
  have hPωT : P * ω.transpose = ω.transpose := by
    have h := congrArg Matrix.transpose hωP
    simpa [Matrix.transpose_mul, Matrix.transpose_transpose, hPsymm] using h
  have hcommT : Commute (regularizedGraphGram ω) P := by
    change regularizedGraphGram ω * P = P * regularizedGraphGram ω
    calc
      regularizedGraphGram ω * P =
          1 * P + (ω.transpose * ω) * P := by
        rw [regularizedGraphGram, Matrix.add_mul]
      _ = P + ω.transpose * (ω * P) := by simp [Matrix.mul_assoc]
      _ = P + ω.transpose * ω := by rw [hωP]
      _ = P + (P * ω.transpose) * ω := by rw [hPωT]
      _ = P * regularizedGraphGram ω := by
        rw [regularizedGraphGram, Matrix.mul_add, mul_one]
        simp only [Matrix.mul_assoc]
  have hcommS : Commute (CFC.sqrt (regularizedGraphGram ω)) P := by
    change Commute (cfcₙ NNReal.sqrt (regularizedGraphGram ω)) P
    exact hcommT.cfcₙ_nnreal NNReal.sqrt
  have hS_unit := regularizedGraphGram_sqrt_isUnit ω
  have hDetS : IsUnit (CFC.sqrt (regularizedGraphGram ω)).det :=
    (Matrix.isUnit_iff_isUnit_det _).mp hS_unit
  have hMulInv : CFC.sqrt (regularizedGraphGram ω) *
      (CFC.sqrt (regularizedGraphGram ω))⁻¹ = 1 :=
    Matrix.mul_nonsing_inv _ hDetS
  have hInvMul : (CFC.sqrt (regularizedGraphGram ω))⁻¹ *
      CFC.sqrt (regularizedGraphGram ω) = 1 :=
    Matrix.nonsing_inv_mul _ hDetS
  have hcommInv : Commute P (CFC.sqrt (regularizedGraphGram ω))⁻¹ := by
    change P * (CFC.sqrt (regularizedGraphGram ω))⁻¹ =
      (CFC.sqrt (regularizedGraphGram ω))⁻¹ * P
    calc
      P * (CFC.sqrt (regularizedGraphGram ω))⁻¹ =
        ((CFC.sqrt (regularizedGraphGram ω))⁻¹ *
          CFC.sqrt (regularizedGraphGram ω)) *
          (P * (CFC.sqrt (regularizedGraphGram ω))⁻¹) := by
            rw [hInvMul, one_mul]
      _ = (CFC.sqrt (regularizedGraphGram ω))⁻¹ *
          ((CFC.sqrt (regularizedGraphGram ω) * P) *
            (CFC.sqrt (regularizedGraphGram ω))⁻¹) := by
          simp only [mul_assoc]
      _ = (CFC.sqrt (regularizedGraphGram ω))⁻¹ *
          ((P * CFC.sqrt (regularizedGraphGram ω)) *
            (CFC.sqrt (regularizedGraphGram ω))⁻¹) := by
          rw [hcommS.eq]
      _ = (CFC.sqrt (regularizedGraphGram ω))⁻¹ * P := by
          simp only [mul_assoc]
          rw [hMulInv, mul_one]
  simpa [regularizedGraphInvSqrt] using hcommInv.symm

/-- The inverse square root is a two-sided normalization of the regularized
Gramian: `G⁻¹/² G G⁻¹/² = I`. -/
theorem regularizedGraphInvSqrt_normalizes [DecidableEq ι]
    (ω : Matrix ι ι ℝ) :
    regularizedGraphInvSqrt ω * regularizedGraphGram ω *
      regularizedGraphInvSqrt ω = 1 := by
  let S := CFC.sqrt (regularizedGraphGram ω)
  have hPos := regularizedGraphGram_posDef ω
  have hSUnit := regularizedGraphGram_sqrt_isUnit ω
  have hDetS : IsUnit S.det := (Matrix.isUnit_iff_isUnit_det _).mp hSUnit
  have hSsq : S * S = regularizedGraphGram ω :=
    CFC.sqrt_mul_sqrt_self (regularizedGraphGram ω) hPos.posSemidef.nonneg
  have hInvMul : S⁻¹ * S = 1 := Matrix.nonsing_inv_mul S hDetS
  have hMulInv : S * S⁻¹ = 1 := Matrix.mul_nonsing_inv S hDetS
  change S⁻¹ * regularizedGraphGram ω * S⁻¹ = 1
  calc
    S⁻¹ * regularizedGraphGram ω * S⁻¹ =
        S⁻¹ * (S * S) * S⁻¹ := by rw [hSsq]
    _ = (S⁻¹ * S) * (S * S⁻¹) := by noncomm_ring
    _ = 1 := by rw [hInvMul, hMulInv, one_mul]

/-- The graph map after ambient regularized inverse-square-root
normalization. -/
noncomputable def normalizedGraphOperator [DecidableEq ι]
    (P ω : Matrix ι ι ℝ) : Matrix ι ι ℝ :=
  (P + ω) * regularizedGraphInvSqrt ω

/-- If `P` is an orthogonal projection, `ω` is supported on its domain, and
the response lies in the orthogonal complement, then the normalized graph
operator has Gram matrix `P`. This is the finite-matrix Okubo isometry
identity on the model corner. -/
theorem normalizedGraphOperator_gram_eq_projection [DecidableEq ι]
    (P ω : Matrix ι ι ℝ) (hP : P * P = P) (hPsymm : P.transpose = P)
    (hωP : ω * P = ω) (hPω : P * ω = 0) :
    (normalizedGraphOperator P ω).transpose * normalizedGraphOperator P ω = P := by
  have hωTP0 : ω.transpose * P = 0 := by
    have h := congrArg Matrix.transpose hPω
    simpa [Matrix.transpose_mul, Matrix.transpose_transpose, hPsymm] using h
  have hFgram : (P + ω).transpose * (P + ω) = modelGraphGram P ω := by
    calc
      (P + ω).transpose * (P + ω) =
          (P.transpose + ω.transpose) * (P + ω) := by rw [Matrix.transpose_add]
      _ = P.transpose * P + P.transpose * ω + ω.transpose * P +
          ω.transpose * ω := by noncomm_ring
      _ = P + ω.transpose * ω := by rw [hPsymm, hP, hPω, hωTP0]; abel
      _ = modelGraphGram P ω := rfl
  have hTP : regularizedGraphGram ω * P = modelGraphGram P ω := by
    calc
      regularizedGraphGram ω * P =
          1 * P + (ω.transpose * ω) * P := by
        rw [regularizedGraphGram, Matrix.add_mul]
      _ = P + ω.transpose * (ω * P) := by simp [Matrix.mul_assoc]
      _ = P + ω.transpose * ω := by rw [hωP]
      _ = modelGraphGram P ω := rfl
  have hcommS := regularizedGraphInvSqrt_commute_projection P ω hPsymm hωP
  have hSPS : regularizedGraphInvSqrt ω * P = P * regularizedGraphInvSqrt ω :=
    hcommS.eq
  have hSgram : regularizedGraphInvSqrt ω * modelGraphGram P ω *
      regularizedGraphInvSqrt ω = P := by
    calc
      regularizedGraphInvSqrt ω * modelGraphGram P ω * regularizedGraphInvSqrt ω =
          regularizedGraphInvSqrt ω *
            (regularizedGraphGram ω * P) * regularizedGraphInvSqrt ω := by rw [hTP]
      _ = regularizedGraphInvSqrt ω * regularizedGraphGram ω *
            (P * regularizedGraphInvSqrt ω) := by noncomm_ring
      _ = regularizedGraphInvSqrt ω * regularizedGraphGram ω *
            (regularizedGraphInvSqrt ω * P) := by rw [hSPS]
      _ = (regularizedGraphInvSqrt ω * regularizedGraphGram ω *
            regularizedGraphInvSqrt ω) * P := by noncomm_ring
      _ = P := by rw [regularizedGraphInvSqrt_normalizes]; simp
  have hSsymm : (regularizedGraphInvSqrt ω).transpose =
      regularizedGraphInvSqrt ω := by
    change ((CFC.sqrt (regularizedGraphGram ω))⁻¹).transpose =
      (CFC.sqrt (regularizedGraphGram ω))⁻¹
    have hsqrt : (CFC.sqrt (regularizedGraphGram ω)).transpose =
        CFC.sqrt (regularizedGraphGram ω) := by
      exact (Matrix.isHermitian_iff_isSymm.mp
        (CFC.sqrt_nonneg (regularizedGraphGram ω)).posSemidef.isHermitian)
    rw [Matrix.transpose_nonsing_inv, hsqrt]
  calc
    (normalizedGraphOperator P ω).transpose * normalizedGraphOperator P ω =
        regularizedGraphInvSqrt ω *
          ((P + ω).transpose * (P + ω)) * regularizedGraphInvSqrt ω := by
      simp only [normalizedGraphOperator, Matrix.transpose_mul]
      rw [hSsymm]
      noncomm_ring
    _ = P := by rw [hFgram, hSgram]

/-- Matrix representative of the complementary Feshbach response `R * H * P`. -/
def feshbachCorrectionMatrix (P H R : Matrix ι ι ℝ) : Matrix ι ι ℝ :=
  R * H * P

/-- An idempotent on the right supports the Feshbach correction on the right. -/
theorem feshbachCorrectionMatrix_mul_projection (P H R : Matrix ι ι ℝ)
    (hP : P * P = P) :
    feshbachCorrectionMatrix P H R * P = feshbachCorrectionMatrix P H R := by
  simp [feshbachCorrectionMatrix, Matrix.mul_assoc, hP]

/-- Normalized finite-matrix Feshbach graph map associated with the response
`R * H * P`. -/
noncomputable def feshbachNormalizedGraphOperator [DecidableEq ι]
    (P H R : Matrix ι ι ℝ) : Matrix ι ι ℝ :=
  normalizedGraphOperator P (feshbachCorrectionMatrix P H R)

/-- A complementary-supported finite-matrix Feshbach response becomes an
isometric graph map on the model corner after inverse-square-root
normalization. -/
theorem feshbachNormalizedGraphOperator_gram_eq_projection [DecidableEq ι]
    (P H R : Matrix ι ι ℝ) (hP : P * P = P) (hPsymm : P.transpose = P)
    (hQR : (1 - P) * R = R) :
    (feshbachNormalizedGraphOperator P H R).transpose *
      feshbachNormalizedGraphOperator P H R = P := by
  have hPR : P * R = 0 := by
    calc
      P * R = R - (1 - P) * R := by noncomm_ring
      _ = 0 := by rw [hQR, sub_self]
  have hωP : feshbachCorrectionMatrix P H R * P =
      feshbachCorrectionMatrix P H R :=
    feshbachCorrectionMatrix_mul_projection P H R hP
  have hPω : P * feshbachCorrectionMatrix P H R = 0 := by
    change P * (R * H * P) = 0
    calc
      P * (R * H * P) = (P * R) * H * P := by noncomm_ring
      _ = 0 := by rw [hPR]; simp
  exact normalizedGraphOperator_gram_eq_projection P
    (feshbachCorrectionMatrix P H R) hP hPsymm hωP hPω

/-- On the model range, the graph Gram quadratic form is exactly the original
norm squared plus the norm squared of the complementary response. -/
theorem modelGraphGram_quadratic_eq (P ω : Matrix ι ι ℝ) (x : ι → ℝ)
    (hx : P *ᵥ x = x) :
    dotProduct x (modelGraphGram P ω *ᵥ x) =
      dotProduct x x + dotProduct (ω *ᵥ x) (ω *ᵥ x) := by
  rw [modelGraphGram, Matrix.add_mulVec, dotProduct_add, hx]
  rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_transpose_mulVec]

/-- The graph Gramian is bounded below by the identity quadratic form on the
model range. -/
theorem modelGraphGram_quadratic_lower_bound (P ω : Matrix ι ι ℝ)
    (x : ι → ℝ) (hx : P *ᵥ x = x) :
    dotProduct x x ≤ dotProduct x (modelGraphGram P ω *ᵥ x) := by
  rw [modelGraphGram_quadratic_eq P ω x hx]
  apply le_add_of_nonneg_right
  unfold dotProduct
  exact Finset.sum_nonneg fun i _ => mul_self_nonneg ((ω *ᵥ x) i)

/-- The graph Gramian is strictly positive on every nonzero vector in the
model range. This is a corner statement: the theorem does not assert global
positive definiteness on the ambient vector space. -/
theorem modelGraphGram_quadratic_pos (P ω : Matrix ι ι ℝ)
    (x : ι → ℝ) (hx : P *ᵥ x = x) (hx0 : x ≠ 0) :
    0 < dotProduct x (modelGraphGram P ω *ᵥ x) := by
  have hnorm : 0 < dotProduct x x := by
    have hnonneg : 0 ≤ dotProduct x x := by
      unfold dotProduct
      exact Finset.sum_nonneg fun i _ => mul_self_nonneg (x i)
    have hne : dotProduct x x ≠ 0 := by
      intro hzero
      exact hx0 (dotProduct_self_eq_zero.mp hzero)
    exact lt_of_le_of_ne hnonneg (Ne.symm hne)
  exact lt_of_lt_of_le hnorm (modelGraphGram_quadratic_lower_bound P ω x hx)

/-- The graph Gramian has no kernel on the model range. -/
theorem modelGraphGram_kernel_on_model_eq_zero (P ω : Matrix ι ι ℝ)
    (x : ι → ℝ) (hx : P *ᵥ x = x)
    (hG : modelGraphGram P ω *ᵥ x = 0) : x = 0 := by
  by_contra hx0
  have hpos := modelGraphGram_quadratic_pos P ω x hx hx0
  rw [hG] at hpos
  simp at hpos

/-- The model space of an idempotent matrix, represented as a submodule of
the ambient coordinate space. -/
def modelRange (P : Matrix ι ι ℝ) : Submodule ℝ (ι → ℝ) where
  carrier := {x | P *ᵥ x = x}
  zero_mem' := by simp
  add_mem' := by
    intro x y hx hy
    change P *ᵥ (x + y) = x + y
    rw [Matrix.mulVec_add, hx, hy]
  smul_mem' := by
    intro c x hx
    change P *ᵥ (c • x) = c • x
    rw [Matrix.mulVec_smul, hx]

/-- The normalized graph map preserves the Euclidean inner product of model
vectors, not just its associated Gram matrix. -/
theorem normalizedGraphOperator_inner_eq [DecidableEq ι]
    (P ω : Matrix ι ι ℝ) (hP : P * P = P) (hPsymm : P.transpose = P)
    (hωP : ω * P = ω) (hPω : P * ω = 0)
    (x y : modelRange P) :
    dotProduct ((normalizedGraphOperator P ω) *ᵥ x.1)
        ((normalizedGraphOperator P ω) *ᵥ y.1) = dotProduct x.1 y.1 := by
  let U := normalizedGraphOperator P ω
  have hGram : U.transpose * U = P :=
    normalizedGraphOperator_gram_eq_projection P ω hP hPsymm hωP hPω
  calc
    dotProduct (U *ᵥ x.1) (U *ᵥ y.1) = dotProduct (U *ᵥ y.1) (U *ᵥ x.1) :=
      dotProduct_comm _ _
    _ = dotProduct x.1 (U.transpose *ᵥ (U *ᵥ y.1)) := by
      exact (Matrix.dotProduct_transpose_mulVec U x.1 (U *ᵥ y.1)).symm
    _ = dotProduct x.1 ((U.transpose * U) *ᵥ y.1) := by
      rw [← Matrix.mulVec_mulVec]
    _ = dotProduct x.1 (P *ᵥ y.1) := by rw [hGram]
    _ = dotProduct x.1 y.1 := by rw [y.2]

/-- The complementary-supported Feshbach graph normalization preserves the
inner product between any two vectors in the model range. -/
theorem feshbachNormalizedGraphOperator_inner_eq [DecidableEq ι]
    (P H R : Matrix ι ι ℝ) (hP : P * P = P) (hPsymm : P.transpose = P)
    (hQR : (1 - P) * R = R) (x y : modelRange P) :
    dotProduct ((feshbachNormalizedGraphOperator P H R) *ᵥ x.1)
        ((feshbachNormalizedGraphOperator P H R) *ᵥ y.1) = dotProduct x.1 y.1 := by
  have hPR : P * R = 0 := by
    calc
      P * R = R - (1 - P) * R := by noncomm_ring
      _ = 0 := by rw [hQR, sub_self]
  have hωP : feshbachCorrectionMatrix P H R * P =
      feshbachCorrectionMatrix P H R :=
    feshbachCorrectionMatrix_mul_projection P H R hP
  have hPω : P * feshbachCorrectionMatrix P H R = 0 := by
    change P * (R * H * P) = 0
    calc
      P * (R * H * P) = (P * R) * H * P := by noncomm_ring
      _ = 0 := by rw [hPR]; simp
  exact normalizedGraphOperator_inner_eq P (feshbachCorrectionMatrix P H R)
    hP hPsymm hωP hPω x y

/-- Restriction of the graph Gramian to the model range. Symmetry of `P`
and the right-support law `ωP = ω` make this a genuine endomorphism of that
range. -/
def modelGraphGramOnRange (P ω : Matrix ι ι ℝ)
    (hP : P * P = P) (hPsymm : P.transpose = P) (hωP : ω * P = ω) :
    modelRange P →ₗ[ℝ] modelRange P where
  toFun x := by
    have hPωT : P * ω.transpose = ω.transpose := by
      have h := congrArg Matrix.transpose hωP
      simpa [Matrix.transpose_mul, Matrix.transpose_transpose, hPsymm] using h
    have hPG : P * modelGraphGram P ω = modelGraphGram P ω := by
      rw [modelGraphGram, Matrix.mul_add, hP]
      rw [← Matrix.mul_assoc, hPωT]
    refine ⟨modelGraphGram P ω *ᵥ x.1, ?_⟩
    change P *ᵥ (modelGraphGram P ω *ᵥ x.1) = modelGraphGram P ω *ᵥ x.1
    rw [Matrix.mulVec_mulVec, hPG]
  map_add' x y := by
    apply Subtype.ext
    change modelGraphGram P ω *ᵥ (x.1 + y.1) =
      modelGraphGram P ω *ᵥ x.1 + modelGraphGram P ω *ᵥ y.1
    rw [Matrix.mulVec_add]
  map_smul' c x := by
    apply Subtype.ext
    change modelGraphGram P ω *ᵥ (c • x.1) =
      c • (modelGraphGram P ω *ᵥ x.1)
    rw [Matrix.mulVec_smul]

@[simp] theorem modelGraphGramOnRange_apply (P ω : Matrix ι ι ℝ)
    (hP : P * P = P) (hPsymm : P.transpose = P) (hωP : ω * P = ω)
    (x : modelRange P) :
    (modelGraphGramOnRange P ω hP hPsymm hωP x).val =
      modelGraphGram P ω *ᵥ x.1 := rfl

/-- The restricted Gram map is injective. -/
theorem modelGraphGramOnRange_injective (P ω : Matrix ι ι ℝ)
    (hP : P * P = P) (hPsymm : P.transpose = P) (hωP : ω * P = ω) :
    Function.Injective (modelGraphGramOnRange P ω hP hPsymm hωP) := by
  intro x y hxy
  apply Subtype.ext
  have hxyval := congrArg Subtype.val hxy
  rw [modelGraphGramOnRange_apply, modelGraphGramOnRange_apply] at hxyval
  have hmodel : P *ᵥ (x.1 - y.1) = x.1 - y.1 := by
    rw [Matrix.mulVec_sub, x.2, y.2]
  have hzero : modelGraphGram P ω *ᵥ (x.1 - y.1) = 0 := by
    rw [Matrix.mulVec_sub, hxyval, sub_self]
  have hvec := modelGraphGram_kernel_on_model_eq_zero P ω (x.1 - y.1) hmodel hzero
  exact sub_eq_zero.mp hvec

/-- In finite dimensions the restricted graph Gram map is surjective as well
as injective, so its inverse exists as a linear map on the model range. -/
theorem modelGraphGramOnRange_surjective (P ω : Matrix ι ι ℝ)
    (hP : P * P = P) (hPsymm : P.transpose = P) (hωP : ω * P = ω) :
    Function.Surjective (modelGraphGramOnRange P ω hP hPsymm hωP) :=
  LinearMap.surjective_of_injective
    (modelGraphGramOnRange_injective P ω hP hPsymm hωP)

/-- Linear equivalence induced by the graph Gramian on the finite-dimensional
model range. This constructs the corner inverse as a linear map, without
asserting an ambient matrix inverse. -/
noncomputable def modelGraphGramEquivOnRange (P ω : Matrix ι ι ℝ)
    (hP : P * P = P) (hPsymm : P.transpose = P) (hωP : ω * P = ω) :
    modelRange P ≃ₗ[ℝ] modelRange P :=
  LinearEquiv.ofBijective (modelGraphGramOnRange P ω hP hPsymm hωP)
    ⟨modelGraphGramOnRange_injective P ω hP hPsymm hωP,
      modelGraphGramOnRange_surjective P ω hP hPsymm hωP⟩

/-- The inverse corner Gram map is strictly positive in quadratic form. For a
nonzero model vector `x`, writing `y = G⁻¹ x` gives
`⟪x, G⁻¹x⟫ = ⟪Gy, y⟫ > 0`. -/
theorem modelGraphGram_inverse_quadratic_pos (P ω : Matrix ι ι ℝ)
    (hP : P * P = P) (hPsymm : P.transpose = P) (hωP : ω * P = ω)
    (x : modelRange P) (hx : x ≠ 0) :
    0 < dotProduct x.1
      ((modelGraphGramEquivOnRange P ω hP hPsymm hωP).symm x).1 := by
  let E := modelGraphGramEquivOnRange P ω hP hPsymm hωP
  let y := E.symm x
  have hyMap : E y = x := E.apply_symm_apply x
  change modelGraphGramOnRange P ω hP hPsymm hωP y = x at hyMap
  have hyMapVal := congrArg Subtype.val hyMap
  have hyMapVal' : modelGraphGram P ω *ᵥ y.1 = x.1 := by
    simpa only [modelGraphGramOnRange_apply] using hyMapVal
  have hy0 : y.1 ≠ 0 := by
    intro hyz
    apply hx
    have hy_eq_zero : y = 0 := Subtype.ext hyz
    calc
      x = E y := hyMap.symm
      _ = E 0 := by rw [hy_eq_zero]
      _ = 0 := map_zero E.toLinearMap
  calc
    0 < dotProduct y.1 (modelGraphGram P ω *ᵥ y.1) :=
      modelGraphGram_quadratic_pos P ω y.1 y.2 hy0
    _ = dotProduct x.1 y.1 := by
      rw [hyMapVal']
      exact dotProduct_comm _ _

/-- In the finite real matrix Feshbach model, the Gram operator of the
complementary response is an automorphism of the model range. -/
noncomputable def feshbachGramEquivOnRange (P H R : Matrix ι ι ℝ)
    (hP : P * P = P) (hPsymm : P.transpose = P) :
    modelRange P ≃ₗ[ℝ] modelRange P :=
  modelGraphGramEquivOnRange P (feshbachCorrectionMatrix P H R) hP hPsymm
    (feshbachCorrectionMatrix_mul_projection P H R hP)

end InfoGeometry.Physics.NuclearFeshbachCornerCoercivity
