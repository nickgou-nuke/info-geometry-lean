/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/

import Mathlib.Algebra.Algebra.Basic
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Lie.Classical
import Mathlib.Algebra.Lie.Killing
import Mathlib.Algebra.Lie.OfAssociative
import Mathlib.Algebra.Lie.TraceForm
import Mathlib.Algebra.Lie.UniversalEnveloping
import Mathlib.Algebra.Ring.Basic
import Mathlib.Algebra.Star.Basic
import Mathlib.Data.Complex.Basic
import Mathlib.Data.Matrix.Basic
import Mathlib.Data.Real.Basic
import Mathlib.LinearAlgebra.CliffordAlgebra.Basic
import Mathlib.LinearAlgebra.CliffordAlgebra.Equivs
import Mathlib.LinearAlgebra.CliffordAlgebra.Even
import Mathlib.LinearAlgebra.CliffordAlgebra.SpinGroup
import Mathlib.LinearAlgebra.CrossProduct
import Mathlib.LinearAlgebra.Matrix.ConjTranspose
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.Hermitian
import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.LinearAlgebra.Matrix.SchurComplement
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.LinearAlgebra.QuadraticForm.IsometryEquiv
import Mathlib.LinearAlgebra.SpecialLinearGroup
import Mathlib.LinearAlgebra.UnitaryGroup
import Mathlib.RingTheory.TensorProduct.Basic
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NoncommRing
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import InfoGeometry.Twistor.CayleyPenroseCompactification
import InfoGeometry.Algebra.ComplexSL2IwasawaAndHyperbolicPolar
import InfoGeometry.Topology.ThermodynamicSL2MobiusFlow
import InfoGeometry.Canonical.ParaKahlerDikinKMS
import InfoGeometry.Canonical.OperatorSiegelLoxodromicParaKahler
import InfoGeometry.Canonical.HestenesKreinHopfLoxodromicTube
import InfoGeometry.Canonical.UnifiedCausalPosetSynthesis
import InfoGeometry.SuperGrassmannian.FierzSuperPoincareQuillenBundle
import InfoGeometry.Nuclear.DualFAMContourCayleyBridge
import InfoGeometry.Nuclear.GdrPdrDickeSuperradianceBridge
import InfoGeometry.Canonical.CuntzO2SplitClifford55CARTower
import InfoGeometry.SuperGrassmannian.OrthosymplecticSupermatrixBerezinian
import InfoGeometry.Canonical.FierzQuillenBerezinianBundleBridge
import InfoGeometry.ModularForms.OperatorSiegelModularForms
import InfoGeometry.Erlangen.GrassmannPluckerKleinCrossPillarBridges
import InfoGeometry.Algebraic.QLambdaTwistorZornBridge
import InfoGeometry.Algebra.BrauerWallPeriodicity
import InfoGeometry.OperatorAlgebra.ModularLogitBerezinianHorizon
import InfoGeometry.Clifford.Cl11SplitTowerMatrixEquiv
import InfoGeometry.Algebra.MagicSquareTitsBracket
import InfoGeometry.Canonical.SplitTitsE8MixedBracketClosure
import InfoGeometry.Canonical.E8ExceptionalLieAlgebraTriality

import InfoGeometry.Canonical.KillingKostantPart1CartanSpin
set_option autoImplicit false

namespace InfoGeometry.Canonical.KillingKostantCayleySiegelBridge

open Matrix
open scoped BigOperators Matrix ComplexConjugate

noncomputable section

-- ============================================================================
-- Section A: Mathlib `LieAlgebra` Cartan Involution, `killingForm`, & Spin/Clifford
-- ============================================================================

section SectionA_CartanKillingKreinSpin

open LieAlgebra

/-- Concrete matrix Cartan involution `θ(X) = -Xᵀ` on real square matrices. -/
def negTransposeCartan {α : Type*} [Fintype α] [DecidableEq α]
    (X : Matrix α α ℝ) : Matrix α α ℝ :=
  -Xᵀ

@[simp]
theorem negTransposeCartan_involutive {α : Type*} [Fintype α] [DecidableEq α]
    (X : Matrix α α ℝ) :
    negTransposeCartan (negTransposeCartan X) = X := by
  simp [negTransposeCartan]

theorem negTransposeCartan_add {α : Type*} [Fintype α] [DecidableEq α]
    (X Y : Matrix α α ℝ) :
    negTransposeCartan (X + Y) = negTransposeCartan X + negTransposeCartan Y := by
  simp [negTransposeCartan, Matrix.transpose_add, add_comm]

theorem negTransposeCartan_smul {α : Type*} [Fintype α] [DecidableEq α]
    (c : ℝ) (X : Matrix α α ℝ) :
    negTransposeCartan (c • X) = c • negTransposeCartan X := by
  simp [negTransposeCartan, Matrix.transpose_smul, smul_neg]

theorem negTransposeCartan_lie {α : Type*} [Fintype α] [DecidableEq α]
    (X Y : Matrix α α ℝ) :
    negTransposeCartan (X * Y - Y * X) =
      negTransposeCartan X * negTransposeCartan Y - negTransposeCartan Y * negTransposeCartan X := by
  simp [negTransposeCartan, Matrix.transpose_sub, Matrix.transpose_mul]

theorem negTransposeCartan_trace {α : Type*} [Fintype α] [DecidableEq α]
    (X : Matrix α α ℝ) :
    (negTransposeCartan X).trace = -X.trace := by
  simp [negTransposeCartan, Matrix.trace_transpose]

/-- Cartan involution `X ↦ -Xᵀ` as an involutive `LieEquiv` on Mathlib's
`LieAlgebra.SpecialLinear.sl (Fin n) ℝ`. -/
noncomputable def slCartanEquiv (n : ℕ) :
    LieAlgebra.SpecialLinear.sl (Fin n) ℝ ≃ₗ⁅ℝ⁆ LieAlgebra.SpecialLinear.sl (Fin n) ℝ where
  toFun X :=
    ⟨negTransposeCartan X.1, by
      change (negTransposeCartan X.1).trace = 0
      rw [negTransposeCartan_trace, show X.1.trace = 0 from X.2, neg_zero]⟩
  invFun X :=
    ⟨negTransposeCartan X.1, by
      change (negTransposeCartan X.1).trace = 0
      rw [negTransposeCartan_trace, show X.1.trace = 0 from X.2, neg_zero]⟩
  map_add' X Y := by
    ext i j
    simp [negTransposeCartan, Matrix.transpose_add]
    ring
  map_smul' c X := by
    ext i j
    simp [negTransposeCartan, Matrix.transpose_smul]
  map_lie' {X Y} := by
    ext i j
    exact congrFun (congrFun (negTransposeCartan_lie X.1 Y.1) i) j
  left_inv X := by
    ext i j
    simp [negTransposeCartan]
  right_inv X := by
    ext i j
    simp [negTransposeCartan]

theorem slCartanEquiv_involutive (n : ℕ) (X : LieAlgebra.SpecialLinear.sl (Fin n) ℝ) :
    slCartanEquiv n (slCartanEquiv n X) = X := by
  ext i j
  simp [slCartanEquiv, negTransposeCartan]

/-- The fixed-point subalgebra of `slCartanEquiv` inside `sl (Fin n) ℝ` is precisely
Mathlib's orthogonal Lie algebra `so (Fin n) ℝ`. -/
theorem slCartanEquiv_fixed_iff_mem_so (n : ℕ) (X : LieAlgebra.SpecialLinear.sl (Fin n) ℝ) :
    slCartanEquiv n X = X ↔ X.1 ∈ LieAlgebra.Orthogonal.so (Fin n) ℝ := by
  rw [LieAlgebra.Orthogonal.mem_so]
  constructor
  · intro h
    have hv := congrArg Subtype.val h
    change -X.1ᵀ = X.1 at hv
    calc X.1ᵀ = -(-X.1ᵀ) := (neg_neg _).symm
      _ = -X.1 := by rw [hv]
  · intro h
    ext i j
    have hv := congrFun (congrFun h i) j
    change -X.1ᵀ i j = X.1 i j
    have hv' : X.1ᵀ i j = -X.1 i j := hv
    rw [hv', neg_neg]

/-- The `(-1)`-eigenspace of `slCartanEquiv` consists of symmetric traceless matrices. -/
theorem slCartanEquiv_neg_iff_symm (n : ℕ) (X : LieAlgebra.SpecialLinear.sl (Fin n) ℝ) :
    slCartanEquiv n X = -X ↔ X.1ᵀ = X.1 := by
  constructor
  · intro h
    have hv := congrArg Subtype.val h
    change -X.1ᵀ = -X.1 at hv
    exact neg_inj.mp hv
  · intro h
    ext i j
    change -X.1ᵀ i j = -X.1 i j
    rw [h]

private lemma matrix_J_sq (g : ℕ) :
    Matrix.J (Fin g) ℝ * Matrix.J (Fin g) ℝ = -1 := by
  simp only [Matrix.J, Matrix.fromBlocks_multiply]
  rw [← Matrix.fromBlocks_one, Matrix.fromBlocks_neg]
  simp

private lemma matrix_J_transpose (g : ℕ) :
    (Matrix.J (Fin g) ℝ)ᵀ = -Matrix.J (Fin g) ℝ := by
  simp only [Matrix.J, Matrix.fromBlocks_transpose, Matrix.transpose_zero,
    Matrix.transpose_neg, Matrix.transpose_one, Matrix.fromBlocks_neg]
  simp

private lemma mem_sp_negTranspose {g : ℕ} {X : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℝ}
    (hX : X ∈ LieAlgebra.Symplectic.sp (Fin g) ℝ) :
    negTransposeCartan X ∈ LieAlgebra.Symplectic.sp (Fin g) ℝ := by
  rw [LieAlgebra.Symplectic.sp, mem_skewAdjointMatricesLieSubalgebra,
    mem_skewAdjointMatricesSubmodule, Matrix.IsSkewAdjoint, Matrix.IsAdjointPair] at hX ⊢
  have h1 : Xᵀ * Matrix.J (Fin g) ℝ = -(Matrix.J (Fin g) ℝ * X) := by
    simpa [Matrix.mul_assoc] using hX
  have hconj := congrArg (fun M => Matrix.J (Fin g) ℝ * M * Matrix.J (Fin g) ℝ) h1
  have h3 : X * Matrix.J (Fin g) ℝ = -(Matrix.J (Fin g) ℝ * Xᵀ) := by
    have hL : Matrix.J (Fin g) ℝ * (Xᵀ * Matrix.J (Fin g) ℝ) * Matrix.J (Fin g) ℝ =
        -(Matrix.J (Fin g) ℝ * Xᵀ) := by
      calc Matrix.J (Fin g) ℝ * (Xᵀ * Matrix.J (Fin g) ℝ) * Matrix.J (Fin g) ℝ
          = (Matrix.J (Fin g) ℝ * Xᵀ) * (Matrix.J (Fin g) ℝ * Matrix.J (Fin g) ℝ) := by
              simp only [Matrix.mul_assoc]
        _ = (Matrix.J (Fin g) ℝ * Xᵀ) * (-1) := by rw [matrix_J_sq]
        _ = -(Matrix.J (Fin g) ℝ * Xᵀ) := by simp
    have hR : Matrix.J (Fin g) ℝ * (-(Matrix.J (Fin g) ℝ * X)) * Matrix.J (Fin g) ℝ =
        X * Matrix.J (Fin g) ℝ := by
      calc Matrix.J (Fin g) ℝ * (-(Matrix.J (Fin g) ℝ * X)) * Matrix.J (Fin g) ℝ
          = -((Matrix.J (Fin g) ℝ * Matrix.J (Fin g) ℝ) * X * Matrix.J (Fin g) ℝ) := by
              simp only [Matrix.mul_neg, Matrix.neg_mul, Matrix.mul_assoc]
        _ = -((-1) * X * Matrix.J (Fin g) ℝ) := by rw [matrix_J_sq]
        _ = X * Matrix.J (Fin g) ℝ := by simp
    rw [hL, hR] at hconj
    exact hconj.symm
  unfold negTransposeCartan
  rw [Matrix.transpose_neg, Matrix.transpose_transpose, Matrix.neg_mul, Matrix.mul_neg,
    h3, Matrix.mul_neg, neg_neg]

/-- Cartan involution `X ↦ -Xᵀ` as an involutive `LieEquiv` on Mathlib's symplectic Lie algebra
`LieAlgebra.Symplectic.sp (Fin g) ℝ`. -/
noncomputable def spCartanEquiv (g : ℕ) :
    LieAlgebra.Symplectic.sp (Fin g) ℝ ≃ₗ⁅ℝ⁆ LieAlgebra.Symplectic.sp (Fin g) ℝ where
  toFun X := ⟨negTransposeCartan X.1, mem_sp_negTranspose X.2⟩
  invFun X := ⟨negTransposeCartan X.1, mem_sp_negTranspose X.2⟩
  map_add' X Y := by
    ext i j
    simp [negTransposeCartan, Matrix.transpose_add]
    ring
  map_smul' c X := by
    ext i j
    simp [negTransposeCartan, Matrix.transpose_smul]
  map_lie' {X Y} := by
    ext i j
    exact congrFun (congrFun (negTransposeCartan_lie X.1 Y.1) i) j
  left_inv X := by
    ext i j
    simp [negTransposeCartan]
  right_inv X := by
    ext i j
    simp [negTransposeCartan]

theorem spCartanEquiv_involutive (g : ℕ) (X : LieAlgebra.Symplectic.sp (Fin g) ℝ) :
    spCartanEquiv g (spCartanEquiv g X) = X := by
  ext i j
  simp [spCartanEquiv, negTransposeCartan]

/-- Killing–Krein symmetric bilinear form `κ_θ(X, Y) := -B(θ X, Y)` defined directly via
Mathlib's `LieAlgebra.killingForm ℝ L`. -/
noncomputable def killingKreinForm {L : Type*} [LieRing L] [LieAlgebra ℝ L]
    [Module.Finite ℝ L] [Module.Free ℝ L] (θ : L ≃ₗ⁅ℝ⁆ L) (X Y : L) : ℝ :=
  -killingForm ℝ L (θ X) Y

private lemma killingForm_lieEquiv {L : Type*} [LieRing L] [LieAlgebra ℝ L]
    [Module.Finite ℝ L] [Module.Free ℝ L] (θ : L ≃ₗ⁅ℝ⁆ L) (X Y : L) :
    killingForm ℝ L (θ X) (θ Y) = killingForm ℝ L X Y := by
  rw [killingForm_apply_apply, killingForm_apply_apply]
  have hconj : LieAlgebra.ad ℝ L (θ X) ∘ₗ LieAlgebra.ad ℝ L (θ Y) =
      θ.toLinearEquiv.conj (LieAlgebra.ad ℝ L X ∘ₗ LieAlgebra.ad ℝ L Y) := by
    ext z
    simp only [LinearEquiv.conj_apply, LinearMap.comp_apply, LieAlgebra.ad_apply]
    conv_lhs => rw [← θ.apply_symm_apply z]
    rw [← LieEquiv.map_lie, ← LieEquiv.map_lie]
    rfl
  rw [hconj, LinearMap.trace_conj']

theorem killingKreinForm_symm {L : Type*} [LieRing L] [LieAlgebra ℝ L]
    [Module.Finite ℝ L] [Module.Free ℝ L] (θ : L ≃ₗ⁅ℝ⁆ L)
    (hθ : ∀ x, θ (θ x) = x) (X Y : L) :
    killingKreinForm θ X Y = killingKreinForm θ Y X := by
  unfold killingKreinForm
  have h1 := killingForm_lieEquiv θ (θ X) Y
  rw [hθ X] at h1
  rw [← h1, LieModule.traceForm_comm]

theorem killingKreinForm_k_invariant {L : Type*} [LieRing L] [LieAlgebra ℝ L]
    [Module.Finite ℝ L] [Module.Free ℝ L] (θ : L ≃ₗ⁅ℝ⁆ L)
    {K : L} (hK : θ K = K) (X Y : L) :
    killingKreinForm θ ⁅K, X⁆ Y + killingKreinForm θ X ⁅K, Y⁆ = 0 := by
  unfold killingKreinForm
  have hθK : θ ⁅K, X⁆ = ⁅K, θ X⁆ := by rw [LieEquiv.map_lie, hK]
  rw [hθK]
  have hskew : ⁅K, θ X⁆ = -⁅θ X, K⁆ := (lie_skew _ _).symm
  rw [hskew, map_neg, LinearMap.neg_apply]
  have hinv := LieModule.traceForm_apply_lie_apply ℝ L L (θ X) K Y
  linarith

/-- Concrete basis elements `{H, E, K}` inside Mathlib's `LieAlgebra.SpecialLinear.sl (Fin 2) ℝ`. -/
def sl2H_sl : LieAlgebra.SpecialLinear.sl (Fin 2) ℝ :=
  ⟨sl2H, by change sl2H.trace = 0; simp [sl2H, Matrix.trace, Fin.sum_univ_two]⟩

def sl2E_sl : LieAlgebra.SpecialLinear.sl (Fin 2) ℝ :=
  ⟨sl2E, by change sl2E.trace = 0; simp [sl2E, Matrix.trace, Fin.sum_univ_two]⟩

def sl2K_sl : LieAlgebra.SpecialLinear.sl (Fin 2) ℝ :=
  ⟨sl2K, by change sl2K.trace = 0; simp [sl2K, Matrix.trace, Fin.sum_univ_two]⟩

/-- Linear equivalence `sl (Fin 2) ℝ ≃ₗ[ℝ] (Fin 3 → ℝ)` sending `{H, E, K}` to the standard basis. -/
noncomputable def sl2LinearEquiv : LieAlgebra.SpecialLinear.sl (Fin 2) ℝ ≃ₗ[ℝ] (Fin 3 → ℝ) where
  toFun X := sl2Coords X.1
  invFun v := ⟨sl2Vec v, sl2Vec_trace v⟩
  map_add' X Y := by
    ext i
    fin_cases i <;> simp [sl2Coords, killingSl2, Matrix.add_mul, Matrix.trace_add] <;> ring
  map_smul' c X := by
    ext i
    fin_cases i <;> simp [sl2Coords, killingSl2, Matrix.smul_mul, Matrix.trace_smul] <;> ring
  left_inv X := by
    apply Subtype.ext
    exact sl2Vec_sl2Coords X.2
  right_inv v := sl2Coords_sl2Vec v

/-- Mathlib's `LieAlgebra.killingForm ℝ (sl (Fin 2) ℝ)` agrees identically with `killingSl2`! -/
theorem killingForm_sl2_eq_killingSl2 (X Y : LieAlgebra.SpecialLinear.sl (Fin 2) ℝ) :
    killingForm ℝ (LieAlgebra.SpecialLinear.sl (Fin 2) ℝ) X Y = killingSl2 X.1 Y.1 := by
  let b : Module.Basis (Fin 3) ℝ (LieAlgebra.SpecialLinear.sl (Fin 2) ℝ) :=
    Module.Basis.ofEquivFun sl2LinearEquiv
  rw [killingForm_apply_apply, LinearMap.trace_eq_matrix_trace ℝ b]
  simp only [Matrix.trace, Matrix.diag_apply, LinearMap.toMatrix_apply, LinearMap.comp_apply,
    LieAlgebra.ad_apply, Fin.sum_univ_three]
  have hb0 : (b 0).1 = sl2H := by
    simp only [b, Module.Basis.coe_ofEquivFun, sl2LinearEquiv, LinearEquiv.coe_symm_mk]
    ext i j; fin_cases i <;> fin_cases j <;> simp [sl2Vec, sl2H, sl2E, sl2K, Pi.single_apply]
  have hb1 : (b 1).1 = sl2E := by
    simp only [b, Module.Basis.coe_ofEquivFun, sl2LinearEquiv, LinearEquiv.coe_symm_mk]
    ext i j; fin_cases i <;> fin_cases j <;> simp [sl2Vec, sl2H, sl2E, sl2K, Pi.single_apply]
  have hb2 : (b 2).1 = sl2K := by
    simp only [b, Module.Basis.coe_ofEquivFun, sl2LinearEquiv, LinearEquiv.coe_symm_mk]
    ext i j; fin_cases i <;> fin_cases j <;> simp [sl2Vec, sl2H, sl2E, sl2K, Pi.single_apply]
  have hrep : ∀ Z : LieAlgebra.SpecialLinear.sl (Fin 2) ℝ,
      b.repr Z = sl2Coords Z.1 := fun _ => rfl
  simp only [hrep, LieAlgebra.SpecialLinear.sl_bracket, hb0, hb1, hb2]
  have hX11 : X.1 1 1 = -X.1 0 0 := by
    have htr : X.1 0 0 + X.1 1 1 = 0 := by
      have h : X.1.trace = 0 := X.2
      simpa [Matrix.trace, Fin.sum_univ_two] using h
    linarith
  have hY11 : Y.1 1 1 = -Y.1 0 0 := by
    have htr : Y.1 0 0 + Y.1 1 1 = 0 := by
      have h : Y.1.trace = 0 := Y.2
      simpa [Matrix.trace, Fin.sum_univ_two] using h
    linarith
  simp [sl2Coords, killingSl2, sl2H, sl2E, sl2K, Matrix.trace, Matrix.mul_apply,
    Matrix.vecMul, dotProduct, Matrix.vecHead, Matrix.vecTail, Fin.sum_univ_two, hX11, hY11]
  ring

/-- Killing signature `(+8, +8, -8)` and positive-definite Killing–Krein signature `(+8, +8, +8)`
evaluated directly on Mathlib's `killingForm ℝ (sl (Fin 2) ℝ)`. -/
theorem sl2_killing_and_krein_signature :
    killingForm ℝ (LieAlgebra.SpecialLinear.sl (Fin 2) ℝ) sl2H_sl sl2H_sl = 8 ∧
    killingForm ℝ (LieAlgebra.SpecialLinear.sl (Fin 2) ℝ) sl2E_sl sl2E_sl = 8 ∧
    killingForm ℝ (LieAlgebra.SpecialLinear.sl (Fin 2) ℝ) sl2K_sl sl2K_sl = -8 ∧
    killingKreinForm (slCartanEquiv 2) sl2H_sl sl2H_sl = 8 ∧
    killingKreinForm (slCartanEquiv 2) sl2E_sl sl2E_sl = 8 ∧
    killingKreinForm (slCartanEquiv 2) sl2K_sl sl2K_sl = 8 := by
  have hθH : slCartanEquiv 2 sl2H_sl = -sl2H_sl := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [slCartanEquiv, negTransposeCartan, sl2H_sl, sl2H]
  have hθE : slCartanEquiv 2 sl2E_sl = -sl2E_sl := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [slCartanEquiv, negTransposeCartan, sl2E_sl, sl2E]
  have hθK : slCartanEquiv 2 sl2K_sl = sl2K_sl := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [slCartanEquiv, negTransposeCartan, sl2K_sl, sl2K]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [killingForm_sl2_eq_killingSl2]; exact sl2_killing_krein_signature.1
  · rw [killingForm_sl2_eq_killingSl2]; exact sl2_killing_krein_signature.2.1
  · rw [killingForm_sl2_eq_killingSl2]; exact sl2_killing_krein_signature.2.2
  · unfold killingKreinForm
    rw [hθH]
    simp only [map_neg, LinearMap.neg_apply, neg_neg]
    rw [killingForm_sl2_eq_killingSl2]
    exact sl2_killing_krein_signature.1
  · unfold killingKreinForm
    rw [hθE]
    simp only [map_neg, LinearMap.neg_apply, neg_neg]
    rw [killingForm_sl2_eq_killingSl2]
    exact sl2_killing_krein_signature.2.1
  · unfold killingKreinForm
    rw [hθK, killingForm_sl2_eq_killingSl2]
    dsimp [sl2K_sl]
    rw [sl2_killing_krein_signature.2.2]; norm_num

/-! ### Indefinite Clifford / Spin Lie Embedding (`spinEmbed`) -/

/-- Diagonal indefinite quadratic form `Q(v) = ∑ i, ε i * (v i)²` on `Fin d → ℝ`. -/
def diagQuad {d : ℕ} (ε : Fin d → ℝ) : QuadraticForm ℝ (Fin d → ℝ) :=
  QuadraticMap.weightedSumSquares ℝ ε

/-- Orthogonal Clifford generator `γ_i = ι(e_i)` in `CliffordAlgebra (diagQuad ε)`. -/
noncomputable def cliffGen {d : ℕ} (ε : Fin d → ℝ) (i : Fin d) :
    CliffordAlgebra (diagQuad ε) :=
  CliffordAlgebra.ι (diagQuad ε) (Pi.single i 1)

theorem diagQuad_polar_single {d : ℕ} (ε : Fin d → ℝ) (i j : Fin d) :
    QuadraticMap.polar (diagQuad ε) (Pi.single i 1) (Pi.single j 1) =
      if i = j then 2 * ε i else 0 := by
  unfold QuadraticMap.polar diagQuad
  simp only [QuadraticMap.weightedSumSquares_apply, Pi.add_apply, smul_eq_mul]
  by_cases hij : i = j
  · subst hij
    have hsum : ∑ k : Fin d, ε k * (((Pi.single i (1 : ℝ) : Fin d → ℝ) k +
        (Pi.single i (1 : ℝ) : Fin d → ℝ) k) *
        ((Pi.single i (1 : ℝ) : Fin d → ℝ) k + (Pi.single i (1 : ℝ) : Fin d → ℝ) k)) = 4 * ε i := by
      simp [Pi.single_apply]
      rw [Finset.sum_eq_single i (fun k _ hk => by simp [hk]) (fun hi => absurd (Finset.mem_univ i) hi),
        if_pos rfl]
      ring
    have h1 : ∑ k : Fin d, ε k * ((Pi.single i (1 : ℝ) : Fin d → ℝ) k *
        (Pi.single i (1 : ℝ) : Fin d → ℝ) k) = ε i := by
      simp [Pi.single_apply]
    rw [hsum, h1, if_pos rfl]
    ring
  · have hsum : ∑ k : Fin d, ε k * (((Pi.single i (1 : ℝ) : Fin d → ℝ) k +
        (Pi.single j (1 : ℝ) : Fin d → ℝ) k) *
        ((Pi.single i (1 : ℝ) : Fin d → ℝ) k + (Pi.single j (1 : ℝ) : Fin d → ℝ) k)) = ε i + ε j := by
      have hterm : ∀ k : Fin d,
          ε k * (((Pi.single i (1 : ℝ) : Fin d → ℝ) k + (Pi.single j (1 : ℝ) : Fin d → ℝ) k) *
            ((Pi.single i (1 : ℝ) : Fin d → ℝ) k + (Pi.single j (1 : ℝ) : Fin d → ℝ) k)) =
            (if k = i then ε i else 0) + (if k = j then ε j else 0) := by
        intro k
        by_cases hki : k = i <;> by_cases hkj : k = j
        · exfalso; exact hij (hki.symm.trans hkj)
        · subst hki; simp [Pi.single_apply, hij]
        · subst hkj; simp [Pi.single_apply, Ne.symm hij]
        · simp [Pi.single_apply, hki, hkj]
      simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, if_true]
    have h1 : ∑ k : Fin d, ε k * ((Pi.single i (1 : ℝ) : Fin d → ℝ) k *
        (Pi.single i (1 : ℝ) : Fin d → ℝ) k) = ε i := by
      simp [Pi.single_apply]
    have h2 : ∑ k : Fin d, ε k * ((Pi.single j (1 : ℝ) : Fin d → ℝ) k *
        (Pi.single j (1 : ℝ) : Fin d → ℝ) k) = ε j := by
      simp [Pi.single_apply]
    rw [hsum, h1, h2, if_neg hij]
    ring

/-- Clifford anticommutation `{γ_i, γ_j} = 2 ε_i δ_{ij}` for arbitrary diagonal signature `ε`. -/
theorem cliffGen_anticomm {d : ℕ} (ε : Fin d → ℝ) (i j : Fin d) :
    cliffGen ε i * cliffGen ε j + cliffGen ε j * cliffGen ε i =
      (if i = j then 2 * ε i else 0) • (1 : CliffordAlgebra (diagQuad ε)) := by
  unfold cliffGen
  rw [CliffordAlgebra.ι_mul_ι_add_swap, diagQuad_polar_single, Algebra.algebraMap_eq_smul_one]

/-- Indefinite Spin Lie embedding of `ε`-skew-adjoint matrices `X` into `CliffordAlgebra (diagQuad ε)`:
`spinEmbed ε X := (1/4) ∑_{i,j} (X_{ij} ε_j⁻¹) γ_i γ_j`.
For `ε_j = ±1`, `(ε_j)⁻¹ = ε_j`, matching `ε_j E_{ij} - ε_i E_{ji} ↔ (1/4)[γ_i, γ_j]`. -/
noncomputable def spinEmbed {d : ℕ} (ε : Fin d → ℝ) (X : Matrix (Fin d) (Fin d) ℝ) :
    CliffordAlgebra (diagQuad ε) :=
  (1 / 4 : ℝ) • ∑ i : Fin d, ∑ j : Fin d, ((ε j)⁻¹ * X i j) • (cliffGen ε i * cliffGen ε j)

theorem spinEmbed_mem_even {d : ℕ} (ε : Fin d → ℝ) (X : Matrix (Fin d) (Fin d) ℝ) :
    spinEmbed ε X ∈ CliffordAlgebra.even (diagQuad ε) := by
  unfold spinEmbed
  apply Subalgebra.smul_mem
  apply Subalgebra.sum_mem
  intro i _
  apply Subalgebra.sum_mem
  intro j _
  apply Subalgebra.smul_mem
  change cliffGen ε i * cliffGen ε j ∈ CliffordAlgebra.evenOdd (diagQuad ε) 0
  exact CliffordAlgebra.ι_mul_ι_mem_evenOdd_zero _ _ _

/-- Fundamental vector-representation covariance of the Spin embedding:
`[spinEmbed ε X, ι v] = ι (X *ᵥ v)` whenever `X` is `ε`-skew-adjoint (`ε_i X_{ij} + ε_j X_{ji} = 0`). -/
theorem spinEmbed_comm_ι {d : ℕ} (ε : Fin d → ℝ) (hε : ∀ k, ε k ≠ 0)
    (X : Matrix (Fin d) (Fin d) ℝ) (hskew : ∀ i j, ε i * X i j + ε j * X j i = 0)
    (v : Fin d → ℝ) :
    spinEmbed ε X * CliffordAlgebra.ι (diagQuad ε) v -
      CliffordAlgebra.ι (diagQuad ε) v * spinEmbed ε X =
      CliffordAlgebra.ι (diagQuad ε) (X *ᵥ v) := by
  have hv : v = ∑ k : Fin d, v k • (Pi.single k (1 : ℝ)) := by
    ext j
    simp [Finset.sum_apply, Pi.single_apply]
  have hsingle : ∀ k : Fin d,
      spinEmbed ε X * cliffGen ε k - cliffGen ε k * spinEmbed ε X =
        ∑ i : Fin d, X i k • cliffGen ε i := by
    intro k
    have hpair : ∀ i j : Fin d,
        (cliffGen ε i * cliffGen ε j) * cliffGen ε k -
          cliffGen ε k * (cliffGen ε i * cliffGen ε j) =
          (if j = k then 2 * ε k else 0) • cliffGen ε i -
            (if i = k then 2 * ε k else 0) • cliffGen ε j := by
      intro i j
      have hjk := cliffGen_anticomm ε j k
      have hik := cliffGen_anticomm ε i k
      have hj : cliffGen ε j * cliffGen ε k =
          (if j = k then 2 * ε j else 0) • 1 - cliffGen ε k * cliffGen ε j :=
        eq_sub_of_add_eq hjk
      have hk : cliffGen ε k * cliffGen ε i =
          (if i = k then 2 * ε i else 0) • 1 - cliffGen ε i * cliffGen ε k :=
        eq_sub_of_add_eq' hik
      calc (cliffGen ε i * cliffGen ε j) * cliffGen ε k -
            cliffGen ε k * (cliffGen ε i * cliffGen ε j)
          = cliffGen ε i * (cliffGen ε j * cliffGen ε k) -
              (cliffGen ε k * cliffGen ε i) * cliffGen ε j := by noncomm_ring
        _ = cliffGen ε i * ((if j = k then 2 * ε j else 0) • (1 : CliffordAlgebra (diagQuad ε)) -
              cliffGen ε k * cliffGen ε j) -
            ((if i = k then 2 * ε i else 0) • (1 : CliffordAlgebra (diagQuad ε)) -
              cliffGen ε i * cliffGen ε k) * cliffGen ε j := by rw [hj, hk]
        _ = (if j = k then 2 * ε j else 0) • cliffGen ε i -
              (if i = k then 2 * ε i else 0) • cliffGen ε j := by
              simp [mul_sub, sub_mul, Algebra.mul_smul_comm, Algebra.smul_mul_assoc]; noncomm_ring
        _ = (if j = k then 2 * ε k else 0) • cliffGen ε i -
              (if i = k then 2 * ε k else 0) • cliffGen ε j := by
              by_cases hjk_eq : j = k <;> by_cases hik_eq : i = k <;> simp [hjk_eq, hik_eq]
    unfold spinEmbed
    rw [Algebra.smul_mul_assoc, Algebra.mul_smul_comm, ← smul_sub,
      Finset.sum_mul, Finset.mul_sum, ← Finset.sum_sub_distrib]
    have hinner :
        ∑ i : Fin d, ((∑ j : Fin d, ((ε j)⁻¹ * X i j) • (cliffGen ε i * cliffGen ε j)) * cliffGen ε k -
          cliffGen ε k * (∑ j : Fin d, ((ε j)⁻¹ * X i j) • (cliffGen ε i * cliffGen ε j))) =
        ∑ i : Fin d, (4 * X i k) • cliffGen ε i := by
      have h1 : ∑ i : Fin d,
          ((∑ j : Fin d, ((ε j)⁻¹ * X i j) • (cliffGen ε i * cliffGen ε j)) * cliffGen ε k -
            cliffGen ε k * (∑ j : Fin d, ((ε j)⁻¹ * X i j) • (cliffGen ε i * cliffGen ε j))) =
          ∑ i : Fin d, ∑ j : Fin d, ((ε j)⁻¹ * X i j) •
            ((cliffGen ε i * cliffGen ε j) * cliffGen ε k -
              cliffGen ε k * (cliffGen ε i * cliffGen ε j)) := by
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Finset.sum_mul, Finset.mul_sum, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [Algebra.smul_mul_assoc, Algebra.mul_smul_comm, ← smul_sub]
      rw [h1]
      simp_rw [hpair, smul_sub, Finset.sum_sub_distrib]
      have ha :
          (∑ i : Fin d, ∑ j : Fin d,
            ((ε j)⁻¹ * X i j) • ((if j = k then 2 * ε k else 0) • cliffGen ε i)) =
          ∑ i : Fin d, (2 * X i k) • cliffGen ε i := by
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Finset.sum_eq_single k (fun j _ hj => by simp [hj])
        (fun hk => absurd (Finset.mem_univ k) hk)]
        rw [if_pos rfl, smul_smul]
        congr 1
        field_simp [hε k]
      have hb :
          (∑ i : Fin d, ∑ j : Fin d,
            ((ε j)⁻¹ * X i j) • ((if i = k then 2 * ε k else 0) • cliffGen ε j)) =
          ∑ j : Fin d, -(2 * X j k) • cliffGen ε j := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [Finset.sum_eq_single k (fun i _ hi => by simp [hi]) (fun hk => absurd (Finset.mem_univ k) hk)]
        rw [if_pos rfl, smul_smul]
        congr 1
        have hs : ε k * X k j = -(ε j * X j k) := eq_neg_of_add_eq_zero_left (hskew k j)
        calc ((ε j)⁻¹ * X k j) * (2 * ε k)
            = 2 * (ε j)⁻¹ * (ε k * X k j) := by ring
          _ = 2 * (ε j)⁻¹ * (-(ε j * X j k)) := by rw [hs]
          _ = -(2 * X j k) := by field_simp [hε j]
      rw [ha, hb, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [neg_smul, sub_neg_eq_add, ← add_smul]
      congr 1; ring
    rw [hinner, Finset.smul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [smul_smul]
    congr 1; ring
  conv_lhs => rw [hv, map_sum, Finset.mul_sum, Finset.sum_mul, ← Finset.sum_sub_distrib]
  have hL : (∑ k : Fin d, (spinEmbed ε X * (v k • cliffGen ε k) -
      (v k • cliffGen ε k) * spinEmbed ε X)) =
      ∑ k : Fin d, v k • (∑ i : Fin d, X i k • cliffGen ε i) := by
    refine Finset.sum_congr rfl fun k _ => ?_
    change spinEmbed ε X * (v k • CliffordAlgebra.ι (diagQuad ε) (Pi.single k 1)) -
        (v k • CliffordAlgebra.ι (diagQuad ε) (Pi.single k 1)) * spinEmbed ε X =
      v k • ∑ i : Fin d, X i k • cliffGen ε i
    rw [Algebra.mul_smul_comm, Algebra.smul_mul_assoc, ← smul_sub]
    congr 1
    exact hsingle k
  simp_rw [LinearMap.map_smul]
  change ∑ k : Fin d, (spinEmbed ε X * (v k • cliffGen ε k) -
    (v k • cliffGen ε k) * spinEmbed ε X) = _
  rw [hL]
  have hR : CliffordAlgebra.ι (diagQuad ε) (X *ᵥ v) =
      ∑ i : Fin d, (X *ᵥ v) i • cliffGen ε i := by
    have hv' : X *ᵥ v = ∑ i : Fin d, (X *ᵥ v) i • (Pi.single i (1 : ℝ)) := by
      ext j; simp [Finset.sum_apply, Pi.single_apply]
    conv_lhs => rw [hv', map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [LinearMap.map_smul]; rfl
  rw [hR]
  simp_rw [Finset.smul_sum, smul_smul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [Matrix.mulVec, dotProduct, Finset.sum_smul, smul_smul]
  refine Finset.sum_congr rfl fun k _ => ?_
  congr 1; ring

/-- Exact Spin Lie homomorphism law `spinEmbed ε [X, Y] = [spinEmbed ε X, spinEmbed ε Y]`
for any nondegenerate diagonal signature `ε` (`ε k ≠ 0`) and `ε`-skew-adjoint matrices `X, Y`. -/
theorem spinEmbed_lie {d : ℕ} (ε : Fin d → ℝ) (hε : ∀ k, ε k ≠ 0)
    (X Y : Matrix (Fin d) (Fin d) ℝ)
    (hX : ∀ i j, ε i * X i j + ε j * X j i = 0)
    (hY : ∀ i j, ε i * Y i j + ε j * Y j i = 0) :
    spinEmbed ε (X * Y - Y * X) =
      spinEmbed ε X * spinEmbed ε Y - spinEmbed ε Y * spinEmbed ε X := by
  have hbiv_comm : ∀ i j k l : Fin d,
      (cliffGen ε i * cliffGen ε j) * (cliffGen ε k * cliffGen ε l) -
        (cliffGen ε k * cliffGen ε l) * (cliffGen ε i * cliffGen ε j) =
        ((if j = k then 2 * ε j else 0) • (cliffGen ε i * cliffGen ε l) -
         (if i = k then 2 * ε i else 0) • (cliffGen ε j * cliffGen ε l)) +
        ((if j = l then 2 * ε j else 0) • (cliffGen ε k * cliffGen ε i) -
         (if i = l then 2 * ε i else 0) • (cliffGen ε k * cliffGen ε j)) := by
    intro i j k l
    have h1 : (cliffGen ε i * cliffGen ε j) * (cliffGen ε k * cliffGen ε l) -
        cliffGen ε k * (cliffGen ε i * cliffGen ε j) * cliffGen ε l =
        ((cliffGen ε i * cliffGen ε j) * cliffGen ε k -
          cliffGen ε k * (cliffGen ε i * cliffGen ε j)) * cliffGen ε l := by noncomm_ring
    have h2 : cliffGen ε k * (cliffGen ε i * cliffGen ε j) * cliffGen ε l -
        (cliffGen ε k * cliffGen ε l) * (cliffGen ε i * cliffGen ε j) =
        cliffGen ε k * ((cliffGen ε i * cliffGen ε j) * cliffGen ε l -
          cliffGen ε l * (cliffGen ε i * cliffGen ε j)) := by noncomm_ring
    have hijk : (cliffGen ε i * cliffGen ε j) * cliffGen ε k -
        cliffGen ε k * (cliffGen ε i * cliffGen ε j) =
        (if j = k then 2 * ε j else 0) • cliffGen ε i -
          (if i = k then 2 * ε i else 0) • cliffGen ε j := by
      have hjk := eq_sub_of_add_eq (cliffGen_anticomm ε j k)
      have hik := eq_sub_of_add_eq' (cliffGen_anticomm ε i k)
      calc (cliffGen ε i * cliffGen ε j) * cliffGen ε k -
            cliffGen ε k * (cliffGen ε i * cliffGen ε j)
          = cliffGen ε i * ((if j = k then 2 * ε j else 0) • 1 - cliffGen ε k * cliffGen ε j) -
            ((if i = k then 2 * ε i else 0) • 1 - cliffGen ε i * cliffGen ε k) * cliffGen ε j := by
              rw [← hjk, ← hik]; noncomm_ring
        _ = (if j = k then 2 * ε j else 0) • cliffGen ε i -
              (if i = k then 2 * ε i else 0) • cliffGen ε j := by
              simp [mul_sub, sub_mul, Algebra.mul_smul_comm, Algebra.smul_mul_assoc]; noncomm_ring
    have hijl : (cliffGen ε i * cliffGen ε j) * cliffGen ε l -
        cliffGen ε l * (cliffGen ε i * cliffGen ε j) =
        (if j = l then 2 * ε j else 0) • cliffGen ε i -
          (if i = l then 2 * ε i else 0) • cliffGen ε j := by
      have hjl := eq_sub_of_add_eq (cliffGen_anticomm ε j l)
      have hil := eq_sub_of_add_eq' (cliffGen_anticomm ε i l)
      calc (cliffGen ε i * cliffGen ε j) * cliffGen ε l -
            cliffGen ε l * (cliffGen ε i * cliffGen ε j)
          = cliffGen ε i * ((if j = l then 2 * ε j else 0) • 1 - cliffGen ε l * cliffGen ε j) -
            ((if i = l then 2 * ε i else 0) • 1 - cliffGen ε i * cliffGen ε l) * cliffGen ε j := by
              rw [← hjl, ← hil]; noncomm_ring
        _ = (if j = l then 2 * ε j else 0) • cliffGen ε i -
              (if i = l then 2 * ε i else 0) • cliffGen ε j := by
              simp [mul_sub, sub_mul, Algebra.mul_smul_comm, Algebra.smul_mul_assoc]; noncomm_ring
    calc (cliffGen ε i * cliffGen ε j) * (cliffGen ε k * cliffGen ε l) -
          (cliffGen ε k * cliffGen ε l) * (cliffGen ε i * cliffGen ε j)
        = (((cliffGen ε i * cliffGen ε j) * cliffGen ε k -
              cliffGen ε k * (cliffGen ε i * cliffGen ε j)) * cliffGen ε l) +
          (cliffGen ε k * ((cliffGen ε i * cliffGen ε j) * cliffGen ε l -
              cliffGen ε l * (cliffGen ε i * cliffGen ε j))) := by rw [← h1, ← h2]; abel
      _ = (((if j = k then 2 * ε j else 0) • cliffGen ε i -
              (if i = k then 2 * ε i else 0) • cliffGen ε j) * cliffGen ε l) +
          (cliffGen ε k * ((if j = l then 2 * ε j else 0) • cliffGen ε i -
              (if i = l then 2 * ε i else 0) • cliffGen ε j)) := by rw [hijk, hijl]
      _ = ((if j = k then 2 * ε j else 0) • (cliffGen ε i * cliffGen ε l) -
            (if i = k then 2 * ε i else 0) • (cliffGen ε j * cliffGen ε l)) +
          ((if j = l then 2 * ε j else 0) • (cliffGen ε k * cliffGen ε i) -
            (if i = l then 2 * ε i else 0) • (cliffGen ε k * cliffGen ε j)) := by
            simp only [sub_mul, mul_sub, Algebra.smul_mul_assoc, Algebra.mul_smul_comm]
  -- Expand `[spinEmbed ε X, spinEmbed ε Y]` cleanly:
  unfold spinEmbed
  rw [Algebra.smul_mul_assoc, Algebra.mul_smul_comm, smul_smul,
    Algebra.smul_mul_assoc, Algebra.mul_smul_comm, smul_smul, ← smul_sub]
  simp_rw [Finset.sum_mul, Finset.mul_sum, Algebra.smul_mul_assoc, Algebra.mul_smul_comm, smul_smul]
  have hRHS_collapse :
      ((∑ i : Fin d, ∑ j : Fin d, ∑ k : Fin d, ∑ l : Fin d,
          (((ε j)⁻¹ * X i j) * ((ε l)⁻¹ * Y k l)) •
            ((cliffGen ε i * cliffGen ε j) * (cliffGen ε k * cliffGen ε l))) -
        (∑ k : Fin d, ∑ l : Fin d, ∑ i : Fin d, ∑ j : Fin d,
          (((ε l)⁻¹ * Y k l) * ((ε j)⁻¹ * X i j)) •
            ((cliffGen ε k * cliffGen ε l) * (cliffGen ε i * cliffGen ε j)))) =
      (4 : ℝ) • ∑ a : Fin d, ∑ b : Fin d,
        ((ε b)⁻¹ * (X * Y - Y * X) a b) • (cliffGen ε a * cliffGen ε b) := by
    have hswap :
        (∑ k : Fin d, ∑ l : Fin d, ∑ i : Fin d, ∑ j : Fin d,
          (((ε l)⁻¹ * Y k l) * ((ε j)⁻¹ * X i j)) •
            ((cliffGen ε k * cliffGen ε l) * (cliffGen ε i * cliffGen ε j))) =
        ∑ i : Fin d, ∑ j : Fin d, ∑ k : Fin d, ∑ l : Fin d,
          (((ε j)⁻¹ * X i j) * ((ε l)⁻¹ * Y k l)) •
            ((cliffGen ε k * cliffGen ε l) * (cliffGen ε i * cliffGen ε j)) := by
      conv_lhs => enter [2, k]; rw [Finset.sum_comm]
      rw [Finset.sum_comm]
      conv_lhs => enter [2, i, 2, k]; rw [Finset.sum_comm]
      conv_lhs => enter [2, i]; rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ => ?_
      refine Finset.sum_congr rfl fun j _ => ?_
      refine Finset.sum_congr rfl fun k _ => ?_
      refine Finset.sum_congr rfl fun l _ => ?_
      rw [mul_comm ((ε l)⁻¹ * Y k l) ((ε j)⁻¹ * X i j)]
    have hdiff :
        (∑ i : Fin d, ∑ j : Fin d, ∑ k : Fin d, ∑ l : Fin d,
          (((ε j)⁻¹ * X i j) * ((ε l)⁻¹ * Y k l)) •
            ((cliffGen ε i * cliffGen ε j) * (cliffGen ε k * cliffGen ε l) -
             (cliffGen ε k * cliffGen ε l) * (cliffGen ε i * cliffGen ε j))) =
        (∑ i : Fin d, ∑ j : Fin d, ∑ k : Fin d, ∑ l : Fin d,
          (((ε j)⁻¹ * X i j) * ((ε l)⁻¹ * Y k l)) •
            ((cliffGen ε i * cliffGen ε j) * (cliffGen ε k * cliffGen ε l))) -
        (∑ i : Fin d, ∑ j : Fin d, ∑ k : Fin d, ∑ l : Fin d,
          (((ε j)⁻¹ * X i j) * ((ε l)⁻¹ * Y k l)) •
            ((cliffGen ε k * cliffGen ε l) * (cliffGen ε i * cliffGen ε j))) := by
      simp_rw [smul_sub, Finset.sum_sub_distrib]
    rw [hswap, ← hdiff]
    simp_rw [hbiv_comm, smul_add, smul_sub, Finset.sum_add_distrib, Finset.sum_sub_distrib]
    have ht1 :
        (∑ i : Fin d, ∑ j : Fin d, ∑ k : Fin d, ∑ l : Fin d,
          (((ε j)⁻¹ * X i j) * ((ε l)⁻¹ * Y k l)) •
            ((if j = k then 2 * ε j else 0) • (cliffGen ε i * cliffGen ε l))) =
        (2 : ℝ) • ∑ a : Fin d, ∑ b : Fin d,
          ((ε b)⁻¹ * (∑ k : Fin d, X a k * Y k b)) • (cliffGen ε a * cliffGen ε b) := by
      rw [Finset.smul_sum]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [Finset.smul_sum]
      -- Swap `j` and `k` then `k` and `l`? Easier: push `l` outward
      have hcomm :
          (∑ j : Fin d, ∑ k : Fin d, ∑ l : Fin d,
            (((ε j)⁻¹ * X a j) * ((ε l)⁻¹ * Y k l)) •
              ((if j = k then 2 * ε j else 0) • (cliffGen ε a * cliffGen ε l))) =
          ∑ l : Fin d, ∑ k : Fin d, ∑ j : Fin d,
            (((ε j)⁻¹ * X a j) * ((ε l)⁻¹ * Y k l)) •
              ((if j = k then 2 * ε j else 0) • (cliffGen ε a * cliffGen ε l)) := by
        conv_lhs => enter [2, j]; rw [Finset.sum_comm]
        rw [Finset.sum_comm]
        conv_lhs => enter [2, l]; rw [Finset.sum_comm]
      rw [hcomm]
      refine Finset.sum_congr rfl fun b _ => ?_
      rw [Finset.sum_comm]
      simp_rw [smul_smul]
      simp_rw [← Finset.sum_smul]
      congr 1
      rw [Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [Finset.sum_eq_single k (fun j _ hj => by simp [Ne.symm hj])
        (fun hk => absurd (Finset.mem_univ k) hk)]
      rw [if_pos rfl]
      field_simp [hε k]
    have ht2 :
        (∑ i : Fin d, ∑ j : Fin d, ∑ k : Fin d, ∑ l : Fin d,
          (((ε j)⁻¹ * X i j) * ((ε l)⁻¹ * Y k l)) •
            ((if i = k then 2 * ε i else 0) • (cliffGen ε j * cliffGen ε l))) =
        (-2 : ℝ) • ∑ a : Fin d, ∑ b : Fin d,
          ((ε b)⁻¹ * (∑ k : Fin d, X a k * Y k b)) • (cliffGen ε a * cliffGen ε b) := by
      rw [Finset.sum_comm, Finset.smul_sum]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [Finset.smul_sum]
      have hcomm :
          (∑ i : Fin d, ∑ k : Fin d, ∑ l : Fin d,
            (((ε a)⁻¹ * X i a) * ((ε l)⁻¹ * Y k l)) •
              ((if i = k then 2 * ε i else 0) • (cliffGen ε a * cliffGen ε l))) =
          ∑ l : Fin d, ∑ k : Fin d, ∑ i : Fin d,
            (((ε a)⁻¹ * X i a) * ((ε l)⁻¹ * Y k l)) •
              ((if i = k then 2 * ε i else 0) • (cliffGen ε a * cliffGen ε l)) := by
        conv_lhs =>
          arg 2; ext i
          rw [Finset.sum_comm]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun l _ => by rw [Finset.sum_comm]
      rw [hcomm]
      refine Finset.sum_congr rfl fun b _ => ?_
      rw [show (∑ k : Fin d, ∑ i : Fin d,
          (((ε a)⁻¹ * X i a) * ((ε b)⁻¹ * Y k b)) •
            ((if i = k then 2 * ε i else 0) • (cliffGen ε a * cliffGen ε b))) =
          (∑ k : Fin d, ∑ i : Fin d,
            (((ε a)⁻¹ * X i a) * ((ε b)⁻¹ * Y k b)) * (if i = k then 2 * ε i else 0)) •
            (cliffGen ε a * cliffGen ε b) by simp [smul_smul, Finset.sum_smul]]
      rw [smul_smul]
      congr 1
      rw [Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [Finset.sum_eq_single k (fun i _ hi => by simp [hi]) (fun hk => absurd (Finset.mem_univ k) hk)]
      rw [if_pos rfl]
      have hs : ε k * X k a = -(ε a * X a k) := eq_neg_of_add_eq_zero_left (hX k a)
      calc (((ε a)⁻¹ * X k a) * ((ε b)⁻¹ * Y k b)) * (2 * ε k)
          = (ε a)⁻¹ * (ε b)⁻¹ * ((2 * (ε k * X k a)) * Y k b) := by ring
        _ = (ε a)⁻¹ * (ε b)⁻¹ * ((2 * -(ε a * X a k)) * Y k b) := by rw [hs]
        _ = -2 * ((ε b)⁻¹ * (X a k * Y k b)) := by field_simp [hε a]
    have ht3 :
        (∑ i : Fin d, ∑ j : Fin d, ∑ k : Fin d, ∑ l : Fin d,
          (((ε j)⁻¹ * X i j) * ((ε l)⁻¹ * Y k l)) •
            ((if j = l then 2 * ε j else 0) • (cliffGen ε k * cliffGen ε i))) =
        (-2 : ℝ) • ∑ a : Fin d, ∑ b : Fin d,
          ((ε b)⁻¹ * (∑ k : Fin d, Y a k * X k b)) • (cliffGen ε a * cliffGen ε b) := by
      have hcomm2 :
          (∑ i : Fin d, ∑ j : Fin d, ∑ k : Fin d, ∑ l : Fin d,
            (((ε j)⁻¹ * X i j) * ((ε l)⁻¹ * Y k l)) •
              ((if j = l then 2 * ε j else 0) • (cliffGen ε k * cliffGen ε i))) =
          ∑ a : Fin d, ∑ b : Fin d, ∑ j : Fin d, ∑ l : Fin d,
            (((ε j)⁻¹ * X b j) * ((ε l)⁻¹ * Y a l)) •
              ((if j = l then 2 * ε j else 0) • (cliffGen ε a * cliffGen ε b)) := by
        rw [Finset.sum_comm]
        conv_lhs =>
          arg 2; ext j
          rw [Finset.sum_comm]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [Finset.sum_comm]
      rw [hcomm2, Finset.smul_sum]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [Finset.smul_sum]
      refine Finset.sum_congr rfl fun b _ => ?_
      simp_rw [smul_smul]
      simp_rw [← Finset.sum_smul]
      congr 1
      rw [Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Finset.sum_eq_single j (fun l _ hl => by simp [hl.symm]) (fun hj => absurd (Finset.mem_univ j) hj)]
      rw [if_pos rfl]
      have hXb : ε b * X b j = -(ε j * X j b) := eq_neg_of_add_eq_zero_left (hX b j)
      calc (((ε j)⁻¹ * X b j) * ((ε j)⁻¹ * Y a j)) * (2 * ε j)
          = 2 * (ε j)⁻¹ * ((ε j)⁻¹ * X b j) * Y a j * ε j := by ring
        _ = 2 * (ε j)⁻¹ * (ε b)⁻¹ * (ε b * X b j) * Y a j := by field_simp [hε b, hε j]
        _ = 2 * (ε j)⁻¹ * (ε b)⁻¹ * (-(ε j * X j b)) * Y a j := by rw [hXb]
        _ = -2 * ((ε b)⁻¹ * (Y a j * X j b)) := by field_simp [hε j]
    have ht4 :
        (∑ i : Fin d, ∑ j : Fin d, ∑ k : Fin d, ∑ l : Fin d,
          (((ε j)⁻¹ * X i j) * ((ε l)⁻¹ * Y k l)) •
            ((if i = l then 2 * ε i else 0) • (cliffGen ε k * cliffGen ε j))) =
        (2 : ℝ) • ∑ a : Fin d, ∑ b : Fin d,
          ((ε b)⁻¹ * (∑ k : Fin d, Y a k * X k b)) • (cliffGen ε a * cliffGen ε b) := by
      have hcomm2 :
          (∑ i : Fin d, ∑ j : Fin d, ∑ k : Fin d, ∑ l : Fin d,
            (((ε j)⁻¹ * X i j) * ((ε l)⁻¹ * Y k l)) •
              ((if i = l then 2 * ε i else 0) • (cliffGen ε k * cliffGen ε j))) =
          ∑ a : Fin d, ∑ b : Fin d, ∑ i : Fin d, ∑ l : Fin d,
            (((ε b)⁻¹ * X i b) * ((ε l)⁻¹ * Y a l)) •
              ((if i = l then 2 * ε i else 0) • (cliffGen ε a * cliffGen ε b)) := by
        rw [Finset.sum_comm]
        conv_lhs =>
          arg 2; ext b
          rw [Finset.sum_comm]
        rw [Finset.sum_comm]
      rw [hcomm2, Finset.smul_sum]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [Finset.smul_sum]
      refine Finset.sum_congr rfl fun b _ => ?_
      simp_rw [smul_smul]
      simp_rw [← Finset.sum_smul]
      congr 1
      rw [Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.sum_eq_single i (fun l _ hl => by simp [hl.symm]) (fun hi => absurd (Finset.mem_univ i) hi)]
      rw [if_pos rfl]
      have hYa : ε a * Y a i = -(ε i * Y i a) := eq_neg_of_add_eq_zero_left (hY a i)
      -- Wait: we want `Y a i * X i b` WITHOUT flipping `Y a i` or `X i b`!! Look: `X i b` and `Y a i` ALREADY match `Y a k * X k b`!
      calc (((ε b)⁻¹ * X i b) * ((ε i)⁻¹ * Y a i)) * (2 * ε i)
          = 2 * ((ε b)⁻¹ * (Y a i * X i b)) * ((ε i)⁻¹ * ε i) := by ring
        _ = 2 * ((ε b)⁻¹ * (Y a i * X i b)) := by rw [inv_mul_cancel₀ (hε i), mul_one]
    rw [ht1, ht2, ht3, ht4]
    simp only [Matrix.sub_apply, Matrix.mul_apply, mul_sub, sub_smul, Finset.sum_sub_distrib]
    module
  rw [hRHS_collapse, smul_smul]
  norm_num

/-- Non-commutativity witness for `spinEmbed` in `Cl(2, 1)` (`d = 3`, `ε = ![1, 1, -1]`). -/
theorem spinEmbed_noncomm_witness :
    let ε : Fin 3 → ℝ := ![1, 1, -1]
    let X : Matrix (Fin 3) (Fin 3) ℝ := !![0, 1, 0; -1, 0, 0; 0, 0, 0]
    let Y : Matrix (Fin 3) (Fin 3) ℝ := !![0, 0, 1; 0, 0, 0; 1, 0, 0]
    spinEmbed ε X * spinEmbed ε Y ≠ spinEmbed ε Y * spinEmbed ε X := by
  intro ε X Y h
  have hX : ∀ i j, ε i * X i j + ε j * X j i = 0 := by
    intro i j; fin_cases i <;> fin_cases j <;> simp [ε, X]
  have hY : ∀ i j, ε i * Y i j + ε j * Y j i = 0 := by
    intro i j; fin_cases i <;> fin_cases j <;> simp [ε, Y]
  have hε : ∀ k, ε k ≠ 0 := by intro k; fin_cases k <;> simp [ε]
  have hlie := spinEmbed_lie ε hε X Y hX hY
  rw [h, sub_self] at hlie
  -- Map `spinEmbed ε (X * Y - Y * X) = 0` via `comm_ι` on `e₁ = Pi.single 1 1`:
  have hcomm := spinEmbed_comm_ι ε hε (X * Y - Y * X)
    (fun i j => by
      fin_cases i <;> fin_cases j <;>
        simp [ε, X, Y, Matrix.mul_apply, Fin.sum_univ_three] <;> norm_num)
    (Pi.single 1 1)
  rw [hlie, zero_mul, mul_zero, sub_self] at hcomm
  -- Lift `CliffordAlgebra (diagQuad ε)` to `M₂(ℝ)` via `cl21ToMat2Hom`? Even simpler: check `(X*Y - Y*X) *ᵥ e₁`:
  have hvec : (X * Y - Y * X) *ᵥ (Pi.single 1 (1 : ℝ)) = -Pi.single 2 (1 : ℝ) := by
    ext i; fin_cases i <;>
      simp [X, Y, Matrix.mulVec, dotProduct, Matrix.mul_apply, Fin.sum_univ_three]
  rw [hvec, map_neg] at hcomm
  have hK : cliffGen ε 2 ≠ 0 := by
    intro hk
    have hk2 : cliffGen ε 2 * cliffGen ε 2 = 0 := by rw [hk, zero_mul]
    have hac := cliffGen_anticomm ε 2 2
    rw [hk2, add_zero, if_pos rfl] at hac
    -- `(2 * (-1)) • 1 = 0`: evaluate through algebra map of `diagQuad`? No, use `sl2K` via `CliffordAlgebra.lift`!
    let Q := diagQuad ε
    let f : (Fin 3 → ℝ) →ₗ[ℝ] Matrix (Fin 2) (Fin 2) ℝ :=
      { toFun := fun v => v 0 • sl2H + v 1 • sl2E + v 2 • sl2K
        map_add' := fun u v => by ext a b; fin_cases a <;> fin_cases b <;> simp [sl2H, sl2E, sl2K] <;> ring
        map_smul' := fun c v => by ext a b; fin_cases a <;> fin_cases b <;> simp [sl2H, sl2E, sl2K] <;> ring }
    let φ : CliffordAlgebra Q →ₐ[ℝ] Matrix (Fin 2) (Fin 2) ℝ :=
      CliffordAlgebra.lift Q ⟨f, fun v => by
        simp only [f, Q, diagQuad, QuadraticMap.weightedSumSquares_apply, Fin.sum_univ_three, ε,
          Algebra.algebraMap_eq_smul_one]
        ext a b; fin_cases a <;> fin_cases b <;>
          simp [f, Q, diagQuad, QuadraticMap.weightedSumSquares_apply, Fin.sum_univ_three, ε,
            sl2H, sl2E, sl2K, Matrix.mul_apply, Fin.sum_univ_two, Matrix.one_apply] <;> ring⟩
    have hφ := congrArg φ hk
    have hφ2 : φ (cliffGen ε 2) = sl2K := by
      dsimp [φ, cliffGen]
      rw [CliffordAlgebra.lift_ι_apply]
      ext a b; fin_cases a <;> fin_cases b <;>
        simp [f, Pi.single_apply, sl2H, sl2E, sl2K]
    rw [hφ2, map_zero] at hφ
    have h01 := congrFun (congrFun hφ 0) 1
    simp [sl2K] at h01
  exact hK (neg_eq_zero.mp hcomm.symm)

end SectionA_CartanKillingKreinSpin

end
end InfoGeometry.Canonical.KillingKostantCayleySiegelBridge
