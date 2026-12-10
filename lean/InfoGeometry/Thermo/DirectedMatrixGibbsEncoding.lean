/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import Mathlib
import InfoGeometry.Thermo.RealMatrixGibbs
import InfoGeometry.Thermo.RealDensityRadialFlow
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.PosDef

/-!
# Direction-preserving Gibbs encoding of asymmetric matrices and cross-ratio invariants

For any finite real matrix `X : Matrix m n ℝ` and `ε > 0`, the block matrix
`G_ε(X) = [[I_m, X], [Xᵀ, Xᵀ X + ε I_n]]` is symmetric and strictly positive definite,
with trace `card m + ‖X‖_F² + ε * card n`. Its trace-one normalization `Φ_ε(X)`
is a faithful real density matrix that:

1. encodes `X` injectively via the exact decoder `X = (tr(Φ₁₁) / card m)⁻¹ • Φ₁₂`;
2. is equivariant under orthogonal changes of basis `(U, V) ∈ O(m) × O(n)`;
3. maps to Gibbs coordinates `K_X = CFC.log (G_ε(X))` with `RealMatrixGibbs.density K_X = Φ_ε(X)`;
4. separates a directed 3-cycle `C` from `Cᵀ` even though `C Cᵀ = Cᵀ C = I₃`.

We also record the scalar gauge invariance of `RealMatrixGibbs` (`K ↦ K + c • 1`) and
four-cycle cross-ratio invariance under two-sided positive diagonal scaling `D₁ C D₂`.
-/

set_option autoImplicit false

noncomputable section

namespace InfoGeometry.Thermo.DirectedMatrixGibbsEncoding

open Matrix
open InfoGeometry.Thermo.RealMatrixGibbs
open InfoGeometry.Thermo.RealDensityRadialFlow
open scoped Matrix MatrixOrder Matrix.Norms.L2Operator BigOperators

local instance instNormedAlgebraRatMatrix {k : Type*} [Fintype k] [DecidableEq k] :
    NormedAlgebra ℚ (Matrix k k ℝ) :=
  NormedAlgebra.restrictScalars ℚ ℝ (Matrix k k ℝ)

section BlockEncoding

variable {m n : Type*} [Fintype m] [Fintype n]

/-- Squared Frobenius norm `∑ i j, (X i j)^2`. -/
def frobeniusNormSq (X : Matrix m n ℝ) : ℝ :=
  ∑ i : m, ∑ j : n, X i j ^ 2

theorem frobeniusNormSq_nonneg (X : Matrix m n ℝ) : 0 ≤ frobeniusNormSq X :=
  Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _

theorem trace_transpose_mul_self (X : Matrix m n ℝ) :
    Matrix.trace (Xᵀ * X) = frobeniusNormSq X := by
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.transpose_apply,
    frobeniusNormSq, sq]
  rw [Finset.sum_comm]

section DecidableBlock

variable [DecidableEq m] [DecidableEq n]

/-- Direction-preserving strictly positive block matrix `G_ε(X)`. -/
def blockGramEps (X : Matrix m n ℝ) (ε : ℝ) : Matrix (m ⊕ n) (m ⊕ n) ℝ :=
  Matrix.fromBlocks (1 : Matrix m m ℝ) X Xᵀ (Xᵀ * X + ε • (1 : Matrix n n ℝ))

omit [Fintype n] in
theorem blockGramEps_transpose (X : Matrix m n ℝ) (ε : ℝ) :
    (blockGramEps X ε)ᵀ = blockGramEps X ε := by
  rw [blockGramEps, Matrix.fromBlocks_transpose, Matrix.transpose_one,
    Matrix.transpose_transpose, Matrix.transpose_add, Matrix.transpose_mul,
    Matrix.transpose_transpose, Matrix.transpose_smul, Matrix.transpose_one]

theorem blockGramEps_isSelfAdjoint (X : Matrix m n ℝ) (ε : ℝ) :
    IsSelfAdjoint (blockGramEps X ε) := by
  change (blockGramEps X ε)ᴴ = blockGramEps X ε
  simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using blockGramEps_transpose X ε

/-- Exact quadratic form `⟨(u, v), G_ε(X) (u, v)⟩ = ‖u + X v‖² + ε ‖v‖²`. -/
theorem blockGramEps_quadForm (X : Matrix m n ℝ) (ε : ℝ) (u : m → ℝ) (v : n → ℝ) :
    dotProduct (Sum.elim u v) (blockGramEps X ε *ᵥ Sum.elim u v) =
      ∑ i : m, (u i + (X *ᵥ v) i) ^ 2 + ε * ∑ j : n, v j ^ 2 := by
  have hmul : blockGramEps X ε *ᵥ Sum.elim u v =
      Sum.elim (u + X *ᵥ v) (Xᵀ *ᵥ u + (Xᵀ * X) *ᵥ v + ε • v) := by
    rw [blockGramEps, Matrix.fromBlocks_mulVec, Matrix.one_mulVec,
      Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, add_assoc]
    simp [Sum.elim_comp_inl, Sum.elim_comp_inr]
  have helim : ∀ a₁ a₂ : m → ℝ, ∀ b₁ b₂ : n → ℝ,
      dotProduct (Sum.elim a₁ b₁) (Sum.elim a₂ b₂) = dotProduct a₁ a₂ + dotProduct b₁ b₂ := by
    intro a₁ a₂ b₁ b₂
    simp [dotProduct, Fintype.sum_sum_type]
  rw [hmul, helim]
  have hdot1 : dotProduct u (X *ᵥ v) = dotProduct (Xᵀ *ᵥ u) v := by
    rw [Matrix.dotProduct_mulVec]
    congr 1
    ext j
    simp [Matrix.vecMul, Matrix.mulVec, dotProduct, mul_comm]
  have hdot2 : dotProduct v ((Xᵀ * X) *ᵥ v) = dotProduct (X *ᵥ v) (X *ᵥ v) := by
    rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec]
    congr 1
    ext i
    simp [Matrix.vecMul, Matrix.mulVec, dotProduct, mul_comm]
  have hsplit : dotProduct v (Xᵀ *ᵥ u + (Xᵀ * X) *ᵥ v + ε • v) =
      dotProduct v (Xᵀ *ᵥ u) + dotProduct v ((Xᵀ * X) *ᵥ v) + ε * dotProduct v v := by
    simp [dotProduct_add, dotProduct_smul, smul_eq_mul]
  have hu_add : dotProduct u (u + X *ᵥ v) = dotProduct u u + dotProduct u (X *ᵥ v) := by
    simp [dotProduct_add]
  rw [hu_add, hsplit, hdot2, dotProduct_comm v (Xᵀ *ᵥ u), ← hdot1]
  have hsum :
      dotProduct u u + dotProduct u (X *ᵥ v) +
          (dotProduct u (X *ᵥ v) + dotProduct (X *ᵥ v) (X *ᵥ v)) =
        ∑ i : m, (u i + (X *ᵥ v) i) ^ 2 := by
    simp only [dotProduct]
    calc
      ∑ i : m, u i * u i + ∑ i : m, u i * (X *ᵥ v) i +
          (∑ i : m, u i * (X *ᵥ v) i + ∑ i : m, (X *ᵥ v) i * (X *ᵥ v) i)
          = ∑ i : m, (u i * u i + 2 * (u i * (X *ᵥ v) i) + (X *ᵥ v) i * (X *ᵥ v) i) := by
            simp only [Finset.sum_add_distrib, two_mul]
            abel
      _ = ∑ i : m, (u i + (X *ᵥ v) i) ^ 2 := by
            refine Finset.sum_congr rfl fun i _ => ?_
            ring
  have hvsum : dotProduct v v = ∑ j : n, v j ^ 2 := by
    simp only [dotProduct]
    refine Finset.sum_congr rfl fun j _ => ?_
    ring
  rw [← hsum, hvsum]
  ring

/-- `G_ε(X)` is strictly positive definite for every `ε > 0`. -/
theorem blockGramEps_posDef (X : Matrix m n ℝ) {ε : ℝ} (hε : 0 < ε) :
    (blockGramEps X ε).PosDef := by
  refine Matrix.PosDef.of_dotProduct_mulVec_pos
    (show (blockGramEps X ε).IsHermitian from blockGramEps_isSelfAdjoint X ε) ?_
  intro x hx
  have hx' : x = Sum.elim (x ∘ Sum.inl) (x ∘ Sum.inr) := by
    ext z
    cases z <;> rfl
  simp only [star_trivial]
  rw [hx', blockGramEps_quadForm]
  have h1 : 0 ≤ ∑ i : m, ((x ∘ Sum.inl) i + (X *ᵥ (x ∘ Sum.inr)) i) ^ 2 :=
    Finset.sum_nonneg fun _ _ => sq_nonneg _
  have h2 : 0 ≤ ∑ j : n, (x ∘ Sum.inr) j ^ 2 :=
    Finset.sum_nonneg fun _ _ => sq_nonneg _
  by_cases hv : x ∘ Sum.inr = 0
  · have hu : x ∘ Sum.inl ≠ 0 := by
      intro hu0
      apply hx
      ext z
      cases z with
      | inl i => exact congrFun hu0 i
      | inr j => exact congrFun hv j
    obtain ⟨i₀, hi₀⟩ := Function.ne_iff.mp hu
    have hterm : 0 < ((x ∘ Sum.inl) i₀ + (X *ᵥ (x ∘ Sum.inr)) i₀) ^ 2 := by
      rw [hv, Matrix.mulVec_zero, Pi.zero_apply, add_zero]
      exact sq_pos_of_ne_zero hi₀
    have hpos1 : 0 < ∑ i : m, ((x ∘ Sum.inl) i + (X *ᵥ (x ∘ Sum.inr)) i) ^ 2 :=
      Finset.sum_pos' (fun _ _ => sq_nonneg _) ⟨i₀, Finset.mem_univ i₀, hterm⟩
    linarith [mul_nonneg hε.le h2]
  · obtain ⟨j₀, hj₀⟩ := Function.ne_iff.mp hv
    have hpos2 : 0 < ∑ j : n, (x ∘ Sum.inr) j ^ 2 :=
      Finset.sum_pos' (fun _ _ => sq_nonneg _) ⟨j₀, Finset.mem_univ j₀, sq_pos_of_ne_zero hj₀⟩
    linarith [mul_pos hε hpos2]

theorem blockGramEps_strictlyPositive (X : Matrix m n ℝ) {ε : ℝ} (hε : 0 < ε) :
    IsStrictlyPositive (blockGramEps X ε) :=
  Matrix.isStrictlyPositive_iff_posDef.mpr (blockGramEps_posDef X hε)

/-- Exact trace `tr(G_ε(X)) = card m + ‖X‖_F² + ε * card n`. -/
theorem blockGramEps_trace (X : Matrix m n ℝ) (ε : ℝ) :
    Matrix.trace (blockGramEps X ε) =
      (Fintype.card m : ℝ) + frobeniusNormSq X + ε * (Fintype.card n : ℝ) := by
  have htr : ∀ (A : Matrix m m ℝ) (B : Matrix m n ℝ) (C : Matrix n m ℝ) (D : Matrix n n ℝ),
      Matrix.trace (Matrix.fromBlocks A B C D) = Matrix.trace A + Matrix.trace D := by
    intro A B C D
    simp [Matrix.trace, Fintype.sum_sum_type]
  rw [blockGramEps, htr, Matrix.trace_one, Matrix.trace_add,
    trace_transpose_mul_self, Matrix.trace_smul, Matrix.trace_one, smul_eq_mul]
  ring

theorem blockGramEps_trace_pos [Nonempty m] (X : Matrix m n ℝ) {ε : ℝ} (hε : 0 < ε) :
    0 < Matrix.trace (blockGramEps X ε) := by
  rw [blockGramEps_trace]
  have hm : (0 : ℝ) < Fintype.card m := Nat.cast_pos.mpr Fintype.card_pos
  have hf : 0 ≤ frobeniusNormSq X := frobeniusNormSq_nonneg X
  have hn : 0 ≤ ε * (Fintype.card n : ℝ) := mul_nonneg hε.le (Nat.cast_nonneg _)
  linarith

/-- Normalized trace-1 positive state `Φ_ε(X) = G_ε(X) / tr(G_ε(X))`. -/
def normalizedEncoding (X : Matrix m n ℝ) (ε : ℝ) : Matrix (m ⊕ n) (m ⊕ n) ℝ :=
  (Matrix.trace (blockGramEps X ε))⁻¹ • blockGramEps X ε

theorem normalizedEncoding_trace [Nonempty m] (X : Matrix m n ℝ) {ε : ℝ} (hε : 0 < ε) :
    Matrix.trace (normalizedEncoding X ε) = 1 := by
  rw [normalizedEncoding, Matrix.trace_smul, smul_eq_mul,
    inv_mul_cancel₀ (blockGramEps_trace_pos X hε).ne']

theorem normalizedEncoding_posDef [Nonempty m] (X : Matrix m n ℝ) {ε : ℝ} (hε : 0 < ε) :
    (normalizedEncoding X ε).PosDef :=
  (blockGramEps_posDef X hε).smul (inv_pos.mpr (blockGramEps_trace_pos X hε))

theorem normalizedEncoding_strictlyPositive [Nonempty m] (X : Matrix m n ℝ) {ε : ℝ} (hε : 0 < ε) :
    IsStrictlyPositive (normalizedEncoding X ε) :=
  Matrix.isStrictlyPositive_iff_posDef.mpr (normalizedEncoding_posDef X hε)

/-- Exact decoder recovering `X` from the `(1, 1)` and `(1, 2)` blocks of `Φ : Matrix (m ⊕ n) (m ⊕ n) ℝ`. -/
def decodeEncoding (Φ : Matrix (m ⊕ n) (m ⊕ n) ℝ) : Matrix m n ℝ :=
  ((Matrix.trace (Matrix.toBlocks₁₁ Φ)) / (Fintype.card m : ℝ))⁻¹ • Matrix.toBlocks₁₂ Φ

theorem normalizedEncoding_toBlocks₁₁ (X : Matrix m n ℝ) (ε : ℝ) :
    Matrix.toBlocks₁₁ (normalizedEncoding X ε) =
      (Matrix.trace (blockGramEps X ε))⁻¹ • (1 : Matrix m m ℝ) := by
  ext i j
  simp [normalizedEncoding, blockGramEps, Matrix.toBlocks₁₁, Matrix.smul_apply]

theorem normalizedEncoding_toBlocks₁₂ (X : Matrix m n ℝ) (ε : ℝ) :
    Matrix.toBlocks₁₂ (normalizedEncoding X ε) =
      (Matrix.trace (blockGramEps X ε))⁻¹ • X := by
  ext i j
  simp [normalizedEncoding, blockGramEps, Matrix.toBlocks₁₂, Matrix.smul_apply]

/-- Exact left-inverse recovery `decodeEncoding (Φ_ε(X)) = X`. -/
theorem decode_normalizedEncoding [Nonempty m] (X : Matrix m n ℝ) {ε : ℝ} (hε : 0 < ε) :
    decodeEncoding (normalizedEncoding X ε) = X := by
  have hm : (Fintype.card m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have htr : Matrix.trace (blockGramEps X ε) ≠ 0 := (blockGramEps_trace_pos X hε).ne'
  rw [decodeEncoding, normalizedEncoding_toBlocks₁₁, normalizedEncoding_toBlocks₁₂,
    Matrix.trace_smul, Matrix.trace_one, smul_eq_mul, mul_div_cancel_right₀ _ hm,
    smul_smul, inv_inv, mul_inv_cancel₀ htr, one_smul]

/-- `Φ_ε` is injective on `Matrix m n ℝ` for every `ε > 0`. -/
theorem normalizedEncoding_injective [Nonempty m] {ε : ℝ} (hε : 0 < ε) :
    Function.Injective (fun X : Matrix m n ℝ => normalizedEncoding X ε) := by
  intro X Y hXY
  have := congrArg decodeEncoding hXY
  simpa [decode_normalizedEncoding X hε, decode_normalizedEncoding Y hε] using this

/-- Orthogonal equivariance: `G_ε(U X Vᵀ) = diag(U, V) G_ε(X) diag(U, V)ᵀ`. -/
theorem blockGramEps_orthogonal_equivariant
    (U : Matrix m m ℝ) (V : Matrix n n ℝ)
    (hU : U * Uᵀ = 1) (hV' : V * Vᵀ = 1)
    (X : Matrix m n ℝ) (ε : ℝ) :
    blockGramEps (U * X * Vᵀ) ε =
      Matrix.fromBlocks U 0 0 V * blockGramEps X ε * (Matrix.fromBlocks U 0 0 V)ᵀ := by
  have hUR : U * 1 * Uᵀ = 1 := by simpa [Matrix.mul_one] using hU
  have hU' : Uᵀ * U = 1 := mul_eq_one_comm.mp hU
  rw [blockGramEps, blockGramEps, Matrix.fromBlocks_transpose,
    Matrix.fromBlocks_multiply, Matrix.fromBlocks_multiply]
  simp only [Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add, Matrix.transpose_zero]
  refine congr (congr (congr (congrArg Matrix.fromBlocks hUR.symm) rfl) ?_) ?_
  · rw [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.mul_assoc]
  · calc
      (U * X * Vᵀ)ᵀ * (U * X * Vᵀ) + ε • (1 : Matrix n n ℝ)
          = (V * (Xᵀ * Uᵀ)) * (U * X * Vᵀ) + ε • (V * Vᵀ) := by
            rw [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose, hV']
      _ = V * (Xᵀ * (Uᵀ * U) * X) * Vᵀ + V * (ε • 1) * Vᵀ := by
            simp only [Matrix.mul_assoc, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one]
      _ = V * (Xᵀ * X + ε • 1) * Vᵀ := by
            rw [hU', Matrix.mul_one, ← Matrix.add_mul, ← Matrix.mul_add]

theorem frobeniusNormSq_orthogonal_invariant
    (U : Matrix m m ℝ) (V : Matrix n n ℝ)
    (hU : Uᵀ * U = 1) (hV : Vᵀ * V = 1) (X : Matrix m n ℝ) :
    frobeniusNormSq (U * X * Vᵀ) = frobeniusNormSq X := by
  rw [← trace_transpose_mul_self, ← trace_transpose_mul_self]
  have h1 : (U * X * Vᵀ)ᵀ * (U * X * Vᵀ) = V * (Xᵀ * X) * Vᵀ := by
    rw [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose]
    calc
      (V * (Xᵀ * Uᵀ)) * (U * X * Vᵀ)
          = V * (Xᵀ * (Uᵀ * U) * X) * Vᵀ := by simp only [Matrix.mul_assoc]
      _ = V * (Xᵀ * X) * Vᵀ := by rw [hU, Matrix.mul_one]
  rw [h1, Matrix.trace_mul_cycle, hV, Matrix.one_mul]

/-- Orthogonal equivariance of the normalized state `Φ_ε`. -/
theorem normalizedEncoding_orthogonal_equivariant
    (U : Matrix m m ℝ) (V : Matrix n n ℝ)
    (hU : U * Uᵀ = 1) (hV : Vᵀ * V = 1)
    (X : Matrix m n ℝ) (ε : ℝ) :
    normalizedEncoding (U * X * Vᵀ) ε =
      Matrix.fromBlocks U 0 0 V * normalizedEncoding X ε * (Matrix.fromBlocks U 0 0 V)ᵀ := by
  have hU' : Uᵀ * U = 1 := mul_eq_one_comm.mp hU
  have hV' : V * Vᵀ = 1 := mul_eq_one_comm.mpr hV
  have htr : Matrix.trace (blockGramEps (U * X * Vᵀ) ε) = Matrix.trace (blockGramEps X ε) := by
    rw [blockGramEps_trace, blockGramEps_trace, frobeniusNormSq_orthogonal_invariant U V hU' hV]
  rw [normalizedEncoding, normalizedEncoding, htr,
    blockGramEps_orthogonal_equivariant U V hU hV' X ε]
  simp only [Matrix.smul_mul, Matrix.mul_smul]

/-- Gibbs exponent `K_X = log(G_ε(X))` recovers `RealMatrixGibbs.density K_X = Φ_ε(X)`. -/
def gibbsLogCoordinate (X : Matrix m n ℝ) (ε : ℝ) : Matrix (m ⊕ n) (m ⊕ n) ℝ :=
  CFC.log (blockGramEps X ε)

theorem gibbsLogCoordinate_isSelfAdjoint (X : Matrix m n ℝ) (ε : ℝ) :
    IsSelfAdjoint (gibbsLogCoordinate X ε) :=
  IsSelfAdjoint.log

theorem exp_gibbsLogCoordinate (X : Matrix m n ℝ) {ε : ℝ} (hε : 0 < ε) :
    NormedSpace.exp (gibbsLogCoordinate X ε) = blockGramEps X ε :=
  CFC.exp_log (blockGramEps X ε) (blockGramEps_strictlyPositive X hε)

theorem density_gibbsLogCoordinate [Nonempty m] (X : Matrix m n ℝ) {ε : ℝ} (hε : 0 < ε) :
    RealMatrixGibbs.density (gibbsLogCoordinate X ε) = normalizedEncoding X ε := by
  rw [RealMatrixGibbs.density, RealMatrixGibbs.partition,
    exp_gibbsLogCoordinate X hε, normalizedEncoding]

end DecidableBlock

end BlockEncoding

section GibbsScalarGauge

variable {k : Type*} [Fintype k] [DecidableEq k]

/-- Scalar gauge freedom `K ↦ K + c • 1` preserves `RealMatrixGibbs.density`. -/
theorem density_add_scalar_one (K : Matrix k k ℝ) (c : ℝ) :
    RealMatrixGibbs.density (K + c • (1 : Matrix k k ℝ)) = RealMatrixGibbs.density K := by
  have hcomm : Commute K (c • (1 : Matrix k k ℝ)) := by
    simp [Commute, SemiconjBy]
  have hexp_c : NormedSpace.exp (c • (1 : Matrix k k ℝ)) = Real.exp c • (1 : Matrix k k ℝ) := by
    have hmap := NormedSpace.map_exp (Algebra.ofId ℝ (Matrix k k ℝ))
      (continuous_algebraMap ℝ (Matrix k k ℝ)) c
    simpa [Algebra.algebraMap_eq_smul_one, Real.exp_eq_exp_ℝ] using hmap.symm
  have hexp : NormedSpace.exp (K + c • (1 : Matrix k k ℝ)) =
      Real.exp c • NormedSpace.exp K := by
    rw [NormedSpace.exp_add_of_commute hcomm, hexp_c, Matrix.mul_smul, Matrix.mul_one]
  rw [RealMatrixGibbs.density, RealMatrixGibbs.density, RealMatrixGibbs.partition,
    RealMatrixGibbs.partition, hexp, Matrix.trace_smul, smul_eq_mul, _root_.mul_inv_rev,
    smul_smul, mul_assoc, inv_mul_cancel₀ (Real.exp_ne_zero c), mul_one]

/-- Scalar gauge freedom preserves `RealMatrixGibbs.entropy`. -/
theorem entropy_add_scalar_one (K : Matrix k k ℝ) (c : ℝ) :
    RealMatrixGibbs.entropy (K + c • (1 : Matrix k k ℝ)) = RealMatrixGibbs.entropy K := by
  simp only [RealMatrixGibbs.entropy, density_add_scalar_one]

end GibbsScalarGauge

section DirectedCycleAndCrossRatio

/-- Directed 3-cycle permutation matrix on `Fin 3`. -/
def directedThreeCycle : Matrix (Fin 3) (Fin 3) ℝ :=
  !![0, 1, 0; 0, 0, 1; 1, 0, 0]

theorem directedThreeCycle_ne_transpose :
    directedThreeCycle ≠ directedThreeCycleᵀ := by
  intro h
  have h01 := congrArg (fun M : Matrix (Fin 3) (Fin 3) ℝ => M 0 1) h
  simp [directedThreeCycle] at h01

/-- Explicit noncommutativity witness on the `3 × 3` matrix carrier. -/
theorem directedThreeCycle_noncomm_witness :
    ∃ A B : Matrix (Fin 3) (Fin 3) ℝ, A * B ≠ B * A := by
  refine ⟨directedThreeCycle, !![1, 0, 0; 0, 0, 0; 0, 0, 0], ?_⟩
  intro h
  have h01 := congrArg (fun M : Matrix (Fin 3) (Fin 3) ℝ => M 0 1) h
  simp [directedThreeCycle, Matrix.mul_apply, Fin.sum_univ_three] at h01

/-- Both `C` and `Cᵀ` have identical Gram pairs `C Cᵀ = Cᵀ C = I₃`. -/
theorem directedThreeCycle_gram_indistinguishable :
    directedThreeCycle * directedThreeCycleᵀ = 1 ∧
      directedThreeCycleᵀ * directedThreeCycle = 1 ∧
      directedThreeCycleᵀ * (directedThreeCycleᵀ)ᵀ = 1 ∧
      (directedThreeCycleᵀ)ᵀ * directedThreeCycleᵀ = 1 := by
  have h1 : directedThreeCycle * directedThreeCycleᵀ = 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [directedThreeCycle, Matrix.mul_apply, Fin.sum_univ_three]
  have h2 : directedThreeCycleᵀ * directedThreeCycle = 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [directedThreeCycle, Matrix.mul_apply, Fin.sum_univ_three]
  refine ⟨h1, h2, ?_, ?_⟩
  · simpa [Matrix.transpose_transpose] using h2
  · simpa [Matrix.transpose_transpose] using h1

/-- Yet `Φ_ε` separates `C` from `Cᵀ` for every `ε > 0`. -/
theorem normalizedEncoding_separates_directedThreeCycle {ε : ℝ} (hε : 0 < ε) :
    normalizedEncoding directedThreeCycle ε ≠
      normalizedEncoding directedThreeCycleᵀ ε := by
  intro h
  exact directedThreeCycle_ne_transpose (normalizedEncoding_injective hε h)

/-- Four-cycle cross-ratio `(S i j * S k l) / (S i l * S k j)` is invariant under
two-sided nonzero diagonal scaling `S = diag(u) C diag(v)`. -/
theorem two_sided_diagonal_crossRatio_invariant
    {m n : Type*} [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]
    (u : m → ℝ) (v : n → ℝ) (C : Matrix m n ℝ)
    {i k : m} {j l : n}
    (hui : u i ≠ 0) (huk : u k ≠ 0) (hvj : v j ≠ 0) (hvl : v l ≠ 0)
    (hCil : C i l ≠ 0) (hCkj : C k j ≠ 0) :
    let S := diagonal u * C * diagonal v
    (S i j * S k l) / (S i l * S k j) = (C i j * C k l) / (C i l * C k j) := by
  intro S
  have hS : ∀ a b, S a b = u a * C a b * v b := by
    intro a b
    simp [S, Matrix.diagonal_mul, Matrix.mul_diagonal]
  rw [hS i j, hS k l, hS i l, hS k j]
  field_simp [hui, huk, hvj, hvl, hCil, hCkj]

end DirectedCycleAndCrossRatio

end InfoGeometry.Thermo.DirectedMatrixGibbsEncoding
