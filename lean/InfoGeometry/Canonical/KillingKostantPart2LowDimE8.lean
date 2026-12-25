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

-- ============================================================================
-- Section B: Low-Dimensional Cartan Spin Coincidences & `e₈(8) = so(8,8) ⊕ 128_s`
-- ============================================================================

section SectionB_LowDimSpinAndE8

/-- Concrete Lie algebra structure on `ℝ³` under the standard cross product `u ⨯₃ v`. -/
@[ext]
structure CrossVec3 where
  val : Fin 3 → ℝ

instance : Inhabited CrossVec3 := ⟨⟨0⟩⟩

instance : Zero CrossVec3 := ⟨⟨0⟩⟩
instance : Add CrossVec3 := ⟨fun u v => ⟨u.val + v.val⟩⟩
instance : Neg CrossVec3 := ⟨fun u => ⟨-u.val⟩⟩
instance : Sub CrossVec3 := ⟨fun u v => ⟨u.val - v.val⟩⟩
instance : SMul ℝ CrossVec3 := ⟨fun c u => ⟨c • u.val⟩⟩

instance : AddCommGroup CrossVec3 where
  add_assoc a b c := by ext i; exact add_assoc _ _ _
  zero_add a := by ext i; exact zero_add _
  add_zero a := by ext i; exact add_zero _
  nsmul := nsmulRec
  zsmul := zsmulRec
  neg_add_cancel a := by ext i; exact neg_add_cancel _
  add_comm a b := by ext i; exact add_comm _ _
  sub_eq_add_neg a b := by ext i; exact sub_eq_add_neg _ _

instance : Module ℝ CrossVec3 where
  one_smul a := by ext i; exact congrFun (one_smul ℝ a.val) i
  mul_smul r s a := by ext i; exact congrFun (mul_smul r s a.val) i
  smul_zero r := by ext i; exact congrFun (smul_zero r : (r • (0 : Fin 3 → ℝ)) = 0) i
  smul_add r a b := by ext i; exact congrFun (smul_add r a.val b.val) i
  add_smul r s a := by ext i; exact congrFun (add_smul r s a.val) i
  zero_smul a := by ext i; exact congrFun (zero_smul ℝ a.val) i

instance : LieRing CrossVec3 where
  bracket u v := ⟨u.val ⨯₃ v.val⟩
  add_lie u v w := by ext i; exact congrFun (LinearMap.map_add₂ (crossProduct (R := ℝ)) u.val v.val w.val) i
  lie_add u v w := by ext i; exact congrFun ((crossProduct (R := ℝ) u.val).map_add v.val w.val) i
  lie_self u := by ext i; exact congrFun (cross_self u.val) i
  leibniz_lie u v w := by ext i; exact congrFun (leibniz_cross u.val v.val w.val) i

instance : LieAlgebra ℝ CrossVec3 where
  lie_smul c u v := by ext i; exact congrFun ((crossProduct (R := ℝ) u.val).map_smul c v.val) i

/-- Skew-symmetric `3×3` matrix associated to `v ∈ ℝ³`: `so3OfVec v *ᵥ w = v ⨯₃ w`. -/
def so3OfVec (v : Fin 3 → ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  !![0, -v 2, v 1;
     v 2, 0, -v 0;
     -v 1, v 0, 0]

def vecOfSo3 (A : Matrix (Fin 3) (Fin 3) ℝ) : Fin 3 → ℝ :=
  ![A 2 1, A 0 2, A 1 0]

theorem so3OfVec_skew (v : Fin 3 → ℝ) : (so3OfVec v)ᵀ = -so3OfVec v := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [so3OfVec]

/-- Explicit Lie algebra isomorphism `so (Fin 3) ℝ ≃ₗ⁅ℝ⁆ CrossVec3` (`(ℝ³, ×)`). -/
def so3EquivCrossProduct : LieAlgebra.Orthogonal.so (Fin 3) ℝ ≃ₗ⁅ℝ⁆ CrossVec3 where
  toFun A := ⟨vecOfSo3 A.1⟩
  invFun v := ⟨so3OfVec v.val, by rw [LieAlgebra.Orthogonal.mem_so]; exact so3OfVec_skew v.val⟩
  map_add' A B := by
    apply CrossVec3.ext; ext i
    change vecOfSo3 (A.1 + B.1) i = vecOfSo3 A.1 i + vecOfSo3 B.1 i
    fin_cases i <;> simp [vecOfSo3]
  map_smul' c A := by
    apply CrossVec3.ext; ext i
    change vecOfSo3 (c • A.1) i = c * vecOfSo3 A.1 i
    fin_cases i <;> simp [vecOfSo3]
  map_lie' {A B} := by
    have hA : A.1ᵀ = -A.1 := by rw [← LieAlgebra.Orthogonal.mem_so]; exact A.2
    have hB : B.1ᵀ = -B.1 := by rw [← LieAlgebra.Orthogonal.mem_so]; exact B.2
    have hsymA : ∀ i j, A.1 i j = -A.1 j i := fun i j => by
      have := congrFun (congrFun hA j) i; simpa [Matrix.transpose_apply] using this
    have hsymB : ∀ i j, B.1 i j = -B.1 j i := fun i j => by
      have := congrFun (congrFun hB j) i; simpa [Matrix.transpose_apply] using this
    have hdiagA : ∀ i, A.1 i i = 0 := fun i => by linarith [hsymA i i]
    have hdiagB : ∀ i, B.1 i i = 0 := fun i => by linarith [hsymB i i]
    apply CrossVec3.ext; ext i
    change vecOfSo3 (A.1 * B.1 - B.1 * A.1) i = (vecOfSo3 A.1 ⨯₃ vecOfSo3 B.1) i
    fin_cases i <;>
      simp [vecOfSo3, cross_apply, Matrix.mul_apply, Fin.sum_univ_three,
        hdiagA, hdiagB, hsymA 0 1, hsymA 0 2, hsymA 1 2, hsymB 0 1, hsymB 0 2, hsymB 1 2] <;>
      ring
  left_inv A := by
    have hA : A.1ᵀ = -A.1 := by rw [← LieAlgebra.Orthogonal.mem_so]; exact A.2
    have hsymA : ∀ i j, A.1 i j = -A.1 j i := fun i j => by
      have := congrFun (congrFun hA j) i; simpa [Matrix.transpose_apply] using this
    have hdiagA : ∀ i, A.1 i i = 0 := fun i => by linarith [hsymA i i]
    apply Subtype.ext; ext i j
    fin_cases i <;> fin_cases j <;>
      simp [so3OfVec, vecOfSo3, hdiagA, hsymA 0 1, hsymA 0 2, hsymA 1 2]
  right_inv v := by
    apply CrossVec3.ext; ext i; fin_cases i <;> simp [vecOfSo3, so3OfVec]

theorem so3EquivCrossProduct_bracket (A B : LieAlgebra.Orthogonal.so (Fin 3) ℝ) :
    (so3EquivCrossProduct ⁅A, B⁆).val =
      (so3EquivCrossProduct A).val ⨯₃ (so3EquivCrossProduct B).val :=
  congrArg CrossVec3.val (so3EquivCrossProduct.map_lie (x := A) (y := B))

/-- Pauli matrices `σ₁, σ₂, σ₃` on `ℂ²`. -/
def pauli1 : Matrix (Fin 2) (Fin 2) ℂ := !![0, 1; 1, 0]
def pauli2 : Matrix (Fin 2) (Fin 2) ℂ := !![0, -Complex.I; Complex.I, 0]
def pauli3 : Matrix (Fin 2) (Fin 2) ℂ := !![1, 0; 0, -1]

local instance : LieRing (Matrix (Fin 2) (Fin 2) ℂ) := LieRing.ofAssociativeRing
local instance : LieAlgebra ℝ (Matrix (Fin 2) (Fin 2) ℂ) := LieAlgebra.ofAssociativeAlgebra

/-- Real Lie algebra `su(2)` of traceless skew-Hermitian `2×2` complex matrices. -/
def su2LieSubalgebra : LieSubalgebra ℝ (Matrix (Fin 2) (Fin 2) ℂ) where
  carrier := { X | Xᴴ = -X ∧ X.trace = 0 }
  zero_mem' := by simp
  add_mem' {X Y} hX hY := by
    refine ⟨?_, by simp [Matrix.trace_add, hX.2, hY.2]⟩
    rw [Matrix.conjTranspose_add, hX.1, hY.1, neg_add]
  smul_mem' c {X} hX := by
    refine ⟨?_, by simp [Matrix.trace_smul, hX.2]⟩
    have hc : (c • X)ᴴ = (c : ℂ) • Xᴴ := by
      ext i j; simp [Matrix.conjTranspose_apply]
    rw [hc, hX.1, smul_neg]
    rfl
  lie_mem' {X Y} hX hY := by
    refine ⟨?_, by simp [Ring.lie_def, Matrix.trace_sub]; exact sub_eq_zero.mpr (Matrix.trace_mul_comm X Y)⟩
    change (X * Y - Y * X)ᴴ = -(X * Y - Y * X)
    rw [Matrix.conjTranspose_sub, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, hX.1, hY.1]
    noncomm_ring

private noncomputable def su2OfVec (v : Fin 3 → ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  -(Complex.I / 2 : ℂ) • (v 0 • pauli1 + v 1 • pauli2 + v 2 • pauli3)

private noncomputable def vecOfSu2 (X : Matrix (Fin 2) (Fin 2) ℂ) : Fin 3 → ℝ :=
  ![-(X 0 1 + X 1 0).im, (X 1 0 - X 0 1).re, -(X 0 0 - X 1 1).im]

private lemma su2OfVec_mem (v : Fin 3 → ℝ) : su2OfVec v ∈ su2LieSubalgebra := by
  refine ⟨?_, ?_⟩
  · ext i j
    fin_cases i <;> fin_cases j <;>
      simp [su2OfVec, pauli1, pauli2, pauli3, Matrix.conjTranspose_apply, Complex.star_def] <;>
      ring
  · simp [su2OfVec, pauli1, pauli2, pauli3, Matrix.trace, Fin.sum_univ_two]

set_option maxHeartbeats 400000 in
/-- Explicit `LieEquiv` `su(2) ≃ₗ⁅ℝ⁆ so(3)` mapping `-(i/2) σ_k` to the standard `so(3)` basis. -/
noncomputable def su2ToSo3LieEquiv :
    su2LieSubalgebra ≃ₗ⁅ℝ⁆ LieAlgebra.Orthogonal.so (Fin 3) ℝ where
  toFun X :=
    ⟨so3OfVec (vecOfSu2 X.1),
      by rw [LieAlgebra.Orthogonal.mem_so]; exact so3OfVec_skew _⟩
  invFun A := ⟨su2OfVec (vecOfSo3 A.1), su2OfVec_mem _⟩
  map_add' X Y := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [so3OfVec, vecOfSu2] <;> ring
  map_smul' c X := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [so3OfVec, vecOfSu2] <;> ring
  map_lie' {X Y} := by
    have hX1 := congrFun (congrFun X.2.1 0) 0
    have hX2 := congrFun (congrFun X.2.1 1) 1
    have hX01 := congrFun (congrFun X.2.1 0) 1
    have hY1 := congrFun (congrFun Y.2.1 0) 0
    have hY2 := congrFun (congrFun Y.2.1 1) 1
    have hY01 := congrFun (congrFun Y.2.1 0) 1
    have hXtr : X.1 0 0 + X.1 1 1 = 0 := by simpa [Matrix.trace, Fin.sum_univ_two] using X.2.2
    have hYtr : Y.1 0 0 + Y.1 1 1 = 0 := by simpa [Matrix.trace, Fin.sum_univ_two] using Y.2.2
    simp only [Matrix.conjTranspose_apply, Matrix.neg_apply, Complex.star_def,
      Complex.conj_re, Complex.conj_im, Complex.neg_re, Complex.neg_im] at hX1 hX2 hX01 hY1 hY2 hY01
    have hx00r : (X.1 0 0).re = 0 := by
      have := congrArg Complex.re hX1; simp at this; linarith
    have hx11r : (X.1 1 1).re = 0 := by
      have := congrArg Complex.re hX2; simp at this; linarith
    have hx11i : (X.1 1 1).im = -(X.1 0 0).im := by
      have := congrArg Complex.im hXtr; simp at this; linarith
    have hx10r : (X.1 1 0).re = -(X.1 0 1).re := by
      have := congrArg Complex.re hX01; simp at this; linarith
    have hx10i : (X.1 1 0).im = (X.1 0 1).im := by
      have := congrArg Complex.im hX01; simp at this; linarith
    have hy00r : (Y.1 0 0).re = 0 := by
      have := congrArg Complex.re hY1; simp at this; linarith
    have hy11r : (Y.1 1 1).re = 0 := by
      have := congrArg Complex.re hY2; simp at this; linarith
    have hy11i : (Y.1 1 1).im = -(Y.1 0 0).im := by
      have := congrArg Complex.im hYtr; simp at this; linarith
    have hy10r : (Y.1 1 0).re = -(Y.1 0 1).re := by
      have := congrArg Complex.re hY01; simp at this; linarith
    have hy10i : (Y.1 1 0).im = (Y.1 0 1).im := by
      have := congrArg Complex.im hY01; simp at this; linarith
    apply Subtype.ext; ext i j
    fin_cases i <;> fin_cases j <;>
      simp [so3OfVec, vecOfSu2, Ring.lie_def, Matrix.mul_apply, Fin.sum_univ_two,
        hx00r, hx11r, hx11i, hx10r, hx10i, hy00r, hy11r, hy11i, hy10r, hy10i] <;> ring
  left_inv X := by
    have hX1 := congrFun (congrFun X.2.1 0) 0
    have hX2 := congrFun (congrFun X.2.1 1) 1
    have hX01 := congrFun (congrFun X.2.1 0) 1
    have hXtr : X.1 0 0 + X.1 1 1 = 0 := by simpa [Matrix.trace, Fin.sum_univ_two] using X.2.2
    simp only [Matrix.conjTranspose_apply, Matrix.neg_apply, Complex.star_def,
      Complex.conj_re, Complex.conj_im, Complex.neg_re, Complex.neg_im] at hX1 hX2 hX01
    have hx00r : (X.1 0 0).re = 0 := by
      have := congrArg Complex.re hX1; simp at this; linarith
    have hx11r : (X.1 1 1).re = 0 := by
      have := congrArg Complex.re hX2; simp at this; linarith
    have hx11i : (X.1 1 1).im = -(X.1 0 0).im := by
      have := congrArg Complex.im hXtr; simp at this; linarith
    have hx10r : (X.1 1 0).re = -(X.1 0 1).re := by
      have := congrArg Complex.re hX01; simp at this; linarith
    have hx10i : (X.1 1 0).im = (X.1 0 1).im := by
      have := congrArg Complex.im hX01; simp at this; linarith
    apply Subtype.ext; ext i j
    fin_cases i <;> fin_cases j <;> apply Complex.ext <;>
      simp [su2OfVec, vecOfSu2, vecOfSo3, so3OfVec, pauli1, pauli2, pauli3,
        hx00r, hx11r, hx11i, hx10r, hx10i] <;> ring
  right_inv A := by
    have hA : A.1ᵀ = -A.1 := by rw [← LieAlgebra.Orthogonal.mem_so]; exact A.2
    have hsymA : ∀ i j, A.1 i j = -A.1 j i := fun i j => by
      have := congrFun (congrFun hA j) i; simpa [Matrix.transpose_apply] using this
    have hdiagA : ∀ i, A.1 i i = 0 := fun i => by linarith [hsymA i i]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [so3OfVec, vecOfSu2, su2OfVec, vecOfSo3, pauli1, pauli2, pauli3,
        hdiagA, hsymA 0 1, hsymA 0 2, hsymA 1 2] <;> ring

private def fin2SumEquiv : Fin 1 ⊕ Fin 1 ≃ Fin 2 where
  toFun := Sum.elim (fun _ => 0) (fun _ => 1)
  invFun i := if i = 0 then .inl 0 else .inr 0
  left_inv x := by rcases x with a | a <;> fin_cases a <;> simp
  right_inv i := by fin_cases i <;> simp

/-- Explicit Lie algebra equivalence `sl (Fin 2) ℝ ≃ₗ⁅ℝ⁆ sp (Fin 1) ℝ`. -/
def sl2EquivSp2 :
    LieAlgebra.SpecialLinear.sl (Fin 2) ℝ ≃ₗ⁅ℝ⁆ LieAlgebra.Symplectic.sp (Fin 1) ℝ where
  toFun X :=
    ⟨Matrix.reindex fin2SumEquiv.symm fin2SumEquiv.symm X.1, by
      rw [LieAlgebra.Symplectic.sp, mem_skewAdjointMatricesLieSubalgebra,
        mem_skewAdjointMatricesSubmodule, Matrix.IsSkewAdjoint, Matrix.IsAdjointPair]
      have htr : X.1 0 0 + X.1 1 1 = 0 := by
        have h : X.1.trace = 0 := X.2
        simpa [Matrix.trace, Fin.sum_univ_two] using h
      ext a b
      rcases a with a | a <;> rcases b with b | b <;> fin_cases a <;> fin_cases b <;>
        simp [Matrix.J, Matrix.mul_apply, Matrix.reindex_apply, fin2SumEquiv, htr] <;> linarith⟩
  invFun X :=
    ⟨Matrix.reindex fin2SumEquiv fin2SumEquiv X.1, by
      have hX : X.1 ∈ skewAdjointMatricesLieSubalgebra (Matrix.J (Fin 1) ℝ) := X.2
      rw [mem_skewAdjointMatricesLieSubalgebra,
        mem_skewAdjointMatricesSubmodule, Matrix.IsSkewAdjoint, Matrix.IsAdjointPair] at hX
      have h00 := congrFun (congrFun hX (.inl 0)) (.inr 0)
      simp [Matrix.J, Matrix.mul_apply] at h00
      change (Matrix.reindex fin2SumEquiv fin2SumEquiv X.1).trace = 0
      simp [Matrix.trace, Fin.sum_univ_two, Matrix.reindex_apply, fin2SumEquiv]
      linarith⟩
  map_add' X Y := by ext a b; rcases a with a | a <;> rcases b with b | b <;> simp
  map_smul' c X := by ext a b; rcases a with a | a <;> rcases b with b | b <;> simp
  map_lie' {X Y} := by
    ext a b
    rcases a with a | a <;> rcases b with b | b <;> fin_cases a <;> fin_cases b <;>
      simp [Ring.lie_def, Matrix.mul_apply, Matrix.sub_apply, Fin.sum_univ_two,
        Matrix.reindex_apply, fin2SumEquiv]
  left_inv X := by ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.reindex_apply, fin2SumEquiv]
  right_inv X := by
    ext a b; rcases a with a | a <;> rcases b with b | b <;> fin_cases a <;> fin_cases b <;>
      simp [Matrix.reindex_apply, fin2SumEquiv]

/-- Infinitesimal `so(2, 1)` matrix parameterized by `v : Fin 3 → ℝ` via adjoint action of
`sl₂(ℝ)` on `sl2Vec`. -/
def so21OfSl2Vec (X : Matrix (Fin 2) (Fin 2) ℝ) : Matrix (Fin 2 ⊕ Fin 1) (Fin 2 ⊕ Fin 1) ℝ :=
  let v := sl2Coords X;
  -(Matrix.fromBlocks
    (Matrix.of ![![0, -2 * v 2], ![2 * v 2, 0]])
    (Matrix.of ![![2 * v 1], ![-2 * v 0]])
    (Matrix.of ![![2 * v 1, -2 * v 0]])
    (0 : Matrix (Fin 1) (Fin 1) ℝ))

private lemma sl2EquivSo21_map_lie (X Y : LieAlgebra.SpecialLinear.sl (Fin 2) ℝ) :
    so21OfSl2Vec ⁅X, Y⁆.1 = so21OfSl2Vec X.1 * so21OfSl2Vec Y.1 - so21OfSl2Vec Y.1 * so21OfSl2Vec X.1 := by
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
  ext a b
  rcases a with a | a <;> rcases b with b | b <;> fin_cases a <;> fin_cases b <;>
    simp [so21OfSl2Vec, sl2Coords, killingSl2, sl2H, sl2E, sl2K,
      LieAlgebra.SpecialLinear.sl_bracket, LieSubalgebra.coe_bracket, Ring.lie_def,
      Matrix.sub_apply, Matrix.trace, Matrix.mul_apply,
      Fin.sum_univ_add, Fin.sum_univ_two, Fin.sum_univ_one, hX11, hY11] <;> ring

private lemma sl2EquivSo21_left_inv (X : LieAlgebra.SpecialLinear.sl (Fin 2) ℝ) :
    sl2Vec ![so21OfSl2Vec X.1 (.inr 0) (.inl 1) / 2,
      -so21OfSl2Vec X.1 (.inr 0) (.inl 0) / 2,
      -so21OfSl2Vec X.1 (.inl 1) (.inl 0) / 2] = X.1 := by
  have hX11 : X.1 1 1 = -X.1 0 0 := by
    have htr : X.1 0 0 + X.1 1 1 = 0 := by
      have h : X.1.trace = 0 := X.2
      simpa [Matrix.trace, Fin.sum_univ_two] using h
    linarith
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [so21OfSl2Vec, sl2Vec, sl2Coords, killingSl2, sl2H, sl2E, sl2K,
      Matrix.trace, Matrix.mul_apply, Fin.sum_univ_two, hX11] <;> ring

private lemma sl2EquivSo21_right_inv (A : LieAlgebra.Orthogonal.so' (Fin 2) (Fin 1) ℝ) :
    so21OfSl2Vec (sl2Vec ![A.1 (.inr 0) (.inl 1) / 2, -A.1 (.inr 0) (.inl 0) / 2,
      -A.1 (.inl 1) (.inl 0) / 2]) = A.1 := by
  have hA : A.1 ∈ skewAdjointMatricesLieSubalgebra
      (LieAlgebra.Orthogonal.indefiniteDiagonal (Fin 2) (Fin 1) ℝ) := A.2
  rw [mem_skewAdjointMatricesLieSubalgebra,
    mem_skewAdjointMatricesSubmodule, Matrix.IsSkewAdjoint, Matrix.IsAdjointPair] at hA
  have ha00 := congrFun (congrFun hA (.inl 0)) (.inl 0)
  have ha11 := congrFun (congrFun hA (.inl 1)) (.inl 1)
  have ha22 := congrFun (congrFun hA (.inr 0)) (.inr 0)
  have ha01 := congrFun (congrFun hA (.inl 0)) (.inl 1)
  have ha02 := congrFun (congrFun hA (.inl 0)) (.inr 0)
  have ha12 := congrFun (congrFun hA (.inl 1)) (.inr 0)
  simp [LieAlgebra.Orthogonal.indefiniteDiagonal, Matrix.mul_apply] at ha00 ha11 ha22 ha01 ha02 ha12
  ext a b
  rcases a with a | a <;> rcases b with b | b <;> fin_cases a <;> fin_cases b <;>
    simp [so21OfSl2Vec, sl2Coords, sl2Vec, killingSl2, sl2H, sl2E, sl2K,
      Matrix.trace, Matrix.mul_apply, Fin.sum_univ_two] <;> linarith

/-- Explicit Lie algebra equivalence `sl (Fin 2) ℝ ≃ₗ⁅ℝ⁆ so' (Fin 2) (Fin 1) ℝ`
realizing `sl₂(ℝ) ≅ so(2, 1)` directly on Mathlib classical Lie algebras. -/
def sl2EquivSo21 :
    LieAlgebra.SpecialLinear.sl (Fin 2) ℝ ≃ₗ⁅ℝ⁆ LieAlgebra.Orthogonal.so' (Fin 2) (Fin 1) ℝ where
  toFun X :=
    ⟨so21OfSl2Vec X.1, by
      rw [LieAlgebra.Orthogonal.so', mem_skewAdjointMatricesLieSubalgebra,
        mem_skewAdjointMatricesSubmodule, Matrix.IsSkewAdjoint, Matrix.IsAdjointPair]
      ext a b
      rcases a with a | a <;> rcases b with b | b <;> fin_cases a <;> fin_cases b <;>
        simp [so21OfSl2Vec, LieAlgebra.Orthogonal.indefiniteDiagonal, Matrix.mul_apply] <;> ring⟩
  invFun A :=
    ⟨sl2Vec ![A.1 (.inr 0) (.inl 1) / 2, -A.1 (.inr 0) (.inl 0) / 2, -A.1 (.inl 1) (.inl 0) / 2],
      sl2Vec_trace _⟩
  map_add' X Y := by
    ext a b
    rcases a with a | a <;> rcases b with b | b <;> fin_cases a <;> fin_cases b <;>
      simp [so21OfSl2Vec, sl2Coords, killingSl2, Matrix.add_mul, Matrix.trace_add] <;> ring
  map_smul' c X := by
    ext a b
    rcases a with a | a <;> rcases b with b | b <;> fin_cases a <;> fin_cases b <;>
      simp [so21OfSl2Vec, sl2Coords, killingSl2, Matrix.smul_mul, Matrix.trace_smul] <;> ring
  map_lie' {X Y} := Subtype.ext (sl2EquivSo21_map_lie X Y)
  left_inv X := Subtype.ext (sl2EquivSo21_left_inv X)
  right_inv A := Subtype.ext (sl2EquivSo21_right_inv A)

private lemma so4SplitEquivSo3Prod_map_lie_fst (A B : LieAlgebra.Orthogonal.so (Fin 4) ℝ) :
    so3OfVec (![⁅A, B⁆.1 3 2, ⁅A, B⁆.1 1 3, ⁅A, B⁆.1 2 1] +
        ![⁅A, B⁆.1 1 0, ⁅A, B⁆.1 2 0, ⁅A, B⁆.1 3 0]) =
      so3OfVec (![A.1 3 2, A.1 1 3, A.1 2 1] + ![A.1 1 0, A.1 2 0, A.1 3 0]) *
        so3OfVec (![B.1 3 2, B.1 1 3, B.1 2 1] + ![B.1 1 0, B.1 2 0, B.1 3 0]) -
      so3OfVec (![B.1 3 2, B.1 1 3, B.1 2 1] + ![B.1 1 0, B.1 2 0, B.1 3 0]) *
        so3OfVec (![A.1 3 2, A.1 1 3, A.1 2 1] + ![A.1 1 0, A.1 2 0, A.1 3 0]) := by
  have hA : A.1ᵀ = -A.1 := by rw [← LieAlgebra.Orthogonal.mem_so]; exact A.2
  have hB : B.1ᵀ = -B.1 := by rw [← LieAlgebra.Orthogonal.mem_so]; exact B.2
  have hsymA : ∀ i j, A.1 i j = -A.1 j i := fun i j => by
    have := congrFun (congrFun hA j) i; simpa [Matrix.transpose_apply] using this
  have hsymB : ∀ i j, B.1 i j = -B.1 j i := fun i j => by
    have := congrFun (congrFun hB j) i; simpa [Matrix.transpose_apply] using this
  have hdiagA : ∀ i, A.1 i i = 0 := fun i => by linarith [hsymA i i]
  have hdiagB : ∀ i, B.1 i i = 0 := fun i => by linarith [hsymB i i]
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [so3OfVec, LieSubalgebra.coe_bracket, Ring.lie_def, Matrix.sub_apply,
      Matrix.mul_apply, Fin.sum_univ_four, Fin.sum_univ_three,
      hdiagA, hdiagB, hsymA 0 1, hsymA 0 2, hsymA 0 3, hsymA 1 2, hsymA 1 3, hsymA 2 3,
      hsymB 0 1, hsymB 0 2, hsymB 0 3, hsymB 1 2, hsymB 1 3, hsymB 2 3] <;> ring

private lemma so4SplitEquivSo3Prod_map_lie_snd (A B : LieAlgebra.Orthogonal.so (Fin 4) ℝ) :
    so3OfVec (![⁅A, B⁆.1 3 2, ⁅A, B⁆.1 1 3, ⁅A, B⁆.1 2 1] -
        ![⁅A, B⁆.1 1 0, ⁅A, B⁆.1 2 0, ⁅A, B⁆.1 3 0]) =
      so3OfVec (![A.1 3 2, A.1 1 3, A.1 2 1] - ![A.1 1 0, A.1 2 0, A.1 3 0]) *
        so3OfVec (![B.1 3 2, B.1 1 3, B.1 2 1] - ![B.1 1 0, B.1 2 0, B.1 3 0]) -
      so3OfVec (![B.1 3 2, B.1 1 3, B.1 2 1] - ![B.1 1 0, B.1 2 0, B.1 3 0]) *
        so3OfVec (![A.1 3 2, A.1 1 3, A.1 2 1] - ![A.1 1 0, A.1 2 0, A.1 3 0]) := by
  have hA : A.1ᵀ = -A.1 := by rw [← LieAlgebra.Orthogonal.mem_so]; exact A.2
  have hB : B.1ᵀ = -B.1 := by rw [← LieAlgebra.Orthogonal.mem_so]; exact B.2
  have hsymA : ∀ i j, A.1 i j = -A.1 j i := fun i j => by
    have := congrFun (congrFun hA j) i; simpa [Matrix.transpose_apply] using this
  have hsymB : ∀ i j, B.1 i j = -B.1 j i := fun i j => by
    have := congrFun (congrFun hB j) i; simpa [Matrix.transpose_apply] using this
  have hdiagA : ∀ i, A.1 i i = 0 := fun i => by linarith [hsymA i i]
  have hdiagB : ∀ i, B.1 i i = 0 := fun i => by linarith [hsymB i i]
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [so3OfVec, LieSubalgebra.coe_bracket, Ring.lie_def, Matrix.sub_apply,
      Matrix.mul_apply, Fin.sum_univ_four, Fin.sum_univ_three,
      hdiagA, hdiagB, hsymA 0 1, hsymA 0 2, hsymA 0 3, hsymA 1 2, hsymA 1 3, hsymA 2 3,
      hsymB 0 1, hsymB 0 2, hsymB 0 3, hsymB 1 2, hsymB 1 3, hsymB 2 3] <;> ring

private lemma so4SplitEquivSo3Prod_left_inv (A : LieAlgebra.Orthogonal.so (Fin 4) ℝ) :
    let j : Fin 3 → ℝ := ![A.1 3 2, A.1 1 3, A.1 2 1]
    let k : Fin 3 → ℝ := ![A.1 1 0, A.1 2 0, A.1 3 0]
    let b := vecOfSo3 (so3OfVec (j + k))
    let c := vecOfSo3 (so3OfVec (j - k))
    let j' := (1 / 2 : ℝ) • (b + c)
    let k' := (1 / 2 : ℝ) • (b - c)
    !![0, -k' 0, -k' 1, -k' 2;
       k' 0, 0, -j' 2, j' 1;
       k' 1, j' 2, 0, -j' 0;
       k' 2, -j' 1, j' 0, 0] = A.1 := by
  have hA : A.1ᵀ = -A.1 := by rw [← LieAlgebra.Orthogonal.mem_so]; exact A.2
  have hsymA : ∀ i j, A.1 i j = -A.1 j i := fun i j => by
    have := congrFun (congrFun hA j) i; simpa [Matrix.transpose_apply] using this
  have hdiagA : ∀ i, A.1 i i = 0 := fun i => by linarith [hsymA i i]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [vecOfSo3, so3OfVec, hdiagA, hsymA 0 1, hsymA 0 2, hsymA 0 3,
      hsymA 1 2, hsymA 1 3, hsymA 2 3] <;> ring

private lemma so4SplitEquivSo3Prod_right_inv
    (P : LieAlgebra.Orthogonal.so (Fin 3) ℝ × LieAlgebra.Orthogonal.so (Fin 3) ℝ) :
    let b := vecOfSo3 P.1.1
    let c := vecOfSo3 P.2.1
    let j := (1 / 2 : ℝ) • (b + c)
    let k := (1 / 2 : ℝ) • (b - c)
    let M : Matrix (Fin 4) (Fin 4) ℝ :=
      !![0, -k 0, -k 1, -k 2;
         k 0, 0, -j 2, j 1;
         k 1, j 2, 0, -j 0;
         k 2, -j 1, j 0, 0]
    let j' : Fin 3 → ℝ := ![M 3 2, M 1 3, M 2 1]
    let k' : Fin 3 → ℝ := ![M 1 0, M 2 0, M 3 0]
    so3OfVec (j' + k') = P.1.1 ∧ so3OfVec (j' - k') = P.2.1 := by
  have hP1 : P.1.1ᵀ = -P.1.1 := by rw [← LieAlgebra.Orthogonal.mem_so]; exact P.1.2
  have hP2 : P.2.1ᵀ = -P.2.1 := by rw [← LieAlgebra.Orthogonal.mem_so]; exact P.2.2
  have hsym1 : ∀ i j, P.1.1 i j = -P.1.1 j i := fun i j => by
    have := congrFun (congrFun hP1 j) i; simpa [Matrix.transpose_apply] using this
  have hsym2 : ∀ i j, P.2.1 i j = -P.2.1 j i := fun i j => by
    have := congrFun (congrFun hP2 j) i; simpa [Matrix.transpose_apply] using this
  have hdiag1 : ∀ i, P.1.1 i i = 0 := fun i => by linarith [hsym1 i i]
  have hdiag2 : ∀ i, P.2.1 i i = 0 := fun i => by linarith [hsym2 i i]
  refine ⟨?_, ?_⟩
  · ext i j; fin_cases i <;> fin_cases j <;>
      simp [so3OfVec, vecOfSo3, hdiag1, hsym1 0 1, hsym1 0 2, hsym1 1 2] <;> ring
  · ext i j; fin_cases i <;> fin_cases j <;>
      simp [so3OfVec, vecOfSo3, hdiag2, hsym2 0 1, hsym2 0 2, hsym2 1 2] <;> ring

/-- Self-dual / anti-self-dual split `so(4) ≃ₗ⁅ℝ⁆ so(3) × so(3)` (`j + k, j - k`). -/
def so4SplitEquivSo3Prod :
    LieAlgebra.Orthogonal.so (Fin 4) ℝ ≃ₗ⁅ℝ⁆
      LieAlgebra.Orthogonal.so (Fin 3) ℝ × LieAlgebra.Orthogonal.so (Fin 3) ℝ where
  toFun A :=
    let j : Fin 3 → ℝ := ![A.1 3 2, A.1 1 3, A.1 2 1]
    let k : Fin 3 → ℝ := ![A.1 1 0, A.1 2 0, A.1 3 0]
    (⟨so3OfVec (j + k),
        by rw [LieAlgebra.Orthogonal.mem_so]; exact so3OfVec_skew _⟩,
     ⟨so3OfVec (j - k),
        by rw [LieAlgebra.Orthogonal.mem_so]; exact so3OfVec_skew _⟩)
  invFun P :=
    let b := vecOfSo3 P.1.1
    let c := vecOfSo3 P.2.1
    let j := (1 / 2 : ℝ) • (b + c)
    let k := (1 / 2 : ℝ) • (b - c)
    ⟨!![0, -k 0, -k 1, -k 2;
        k 0, 0, -j 2, j 1;
        k 1, j 2, 0, -j 0;
        k 2, -j 1, j 0, 0], by
      rw [LieAlgebra.Orthogonal.mem_so]
      ext i j; fin_cases i <;> fin_cases j <;> simp⟩
  map_add' A B := by
    apply Prod.ext
    · ext i j; fin_cases i <;> fin_cases j <;> simp [so3OfVec] <;> ring
    · ext i j; fin_cases i <;> fin_cases j <;> simp [so3OfVec] <;> ring
  map_smul' c A := by
    apply Prod.ext
    · ext i j; fin_cases i <;> fin_cases j <;> simp [so3OfVec] <;> ring
    · ext i j; fin_cases i <;> fin_cases j <;> simp [so3OfVec] <;> ring
  map_lie' {A B} := Prod.ext (Subtype.ext (so4SplitEquivSo3Prod_map_lie_fst A B))
    (Subtype.ext (so4SplitEquivSo3Prod_map_lie_snd A B))
  left_inv A := Subtype.ext (so4SplitEquivSo3Prod_left_inv A)
  right_inv P := Prod.ext (Subtype.ext (so4SplitEquivSo3Prod_right_inv P).1)
    (Subtype.ext (so4SplitEquivSo3Prod_right_inv P).2)

/-! ### `sl(4, ℝ) ≃ₗ⁅ℝ⁆ so(3, 3)` and `sp(4, ℝ) ≃ₗ⁅ℝ⁆ so(3, 2)` via `∧² ℝ⁴` -/

/-- Skew-symmetric `4×4` matrix parameterized by `(Fin 3 ⊕ Fin 3 → ℝ)` in the `(3, 3)` Pfaffian basis. -/
def skew4OfVec33 (u : Fin 3 ⊕ Fin 3 → ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  let up0 := u (.inl 0); let up1 := u (.inl 1); let up2 := u (.inl 2)
  let um0 := u (.inr 0); let um1 := u (.inr 1); let um2 := u (.inr 2)
  !![0, up0 + um0, up1 + um1, up2 + um2;
     -(up0 + um0), 0, up2 - um2, -up1 + um1;
     -(up1 + um1), -(up2 - um2), 0, up0 - um0;
     -(up2 + um2), -(-up1 + um1), -(up0 - um0), 0]

/-- Coordinate extraction from skew `4×4` matrices to `Fin 3 ⊕ Fin 3 → ℝ`. -/
def vec33OfSkew4 (A : Matrix (Fin 4) (Fin 4) ℝ) : Fin 3 ⊕ Fin 3 → ℝ :=
  Sum.elim
    ![(A 0 1 + A 2 3) / 2, (A 0 2 - A 1 3) / 2, (A 0 3 + A 1 2) / 2]
    ![(A 0 1 - A 2 3) / 2, (A 0 2 + A 1 3) / 2, (A 0 3 - A 1 2) / 2]

theorem skew4OfVec33_skew (u : Fin 3 ⊕ Fin 3 → ℝ) : (skew4OfVec33 u)ᵀ = -skew4OfVec33 u := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [skew4OfVec33]

theorem vec33OfSkew4_skew4OfVec33 (u : Fin 3 ⊕ Fin 3 → ℝ) :
    vec33OfSkew4 (skew4OfVec33 u) = u := by
  ext a
  rcases a with a | a <;> fin_cases a <;> simp [vec33OfSkew4, skew4OfVec33] <;> ring

theorem skew4OfVec33_vec33OfSkew4 {A : Matrix (Fin 4) (Fin 4) ℝ} (hA : Aᵀ = -A) :
    skew4OfVec33 (vec33OfSkew4 A) = A := by
  have hsym : ∀ i j : Fin 4, A j i = -A i j := fun i j => by
    have := congrFun (congrFun hA i) j; simpa [Matrix.transpose_apply] using this
  have hdiag : ∀ i : Fin 4, A i i = 0 := fun i => by
    have hii := congrFun (congrFun hA i) i
    simp only [Matrix.transpose_apply, Matrix.neg_apply] at hii
    have h2 : (2 : ℝ) * A i i = 0 := by
      rw [two_mul]; nth_rw 2 [hii]; exact add_neg_cancel _
    exact (mul_eq_zero.mp h2).resolve_left (by norm_num)
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [skew4OfVec33, vec33OfSkew4, hdiag, hsym 1 0, hsym 2 0, hsym 3 0,
      hsym 2 1, hsym 3 1, hsym 3 2] <;> ring

/-- `skew4OfVec33` as an `ℝ`-linear map. -/
def skew4OfVec33LM : (Fin 3 ⊕ Fin 3 → ℝ) →ₗ[ℝ] Matrix (Fin 4) (Fin 4) ℝ where
  toFun := skew4OfVec33
  map_add' u v := by ext i j; fin_cases i <;> fin_cases j <;> simp [skew4OfVec33] <;> ring
  map_smul' c u := by ext i j; fin_cases i <;> fin_cases j <;> simp [skew4OfVec33] <;> ring

/-- `vec33OfSkew4` as an `ℝ`-linear map. -/
def vec33OfSkew4LM : Matrix (Fin 4) (Fin 4) ℝ →ₗ[ℝ] (Fin 3 ⊕ Fin 3 → ℝ) where
  toFun := vec33OfSkew4
  map_add' A B := by ext a; rcases a with a | a <;> fin_cases a <;> simp [vec33OfSkew4] <;> ring
  map_smul' c A := by ext a; rcases a with a | a <;> fin_cases a <;> simp [vec33OfSkew4] <;> ring

private def sl4ToSo33Mat (X : Matrix (Fin 4) (Fin 4) ℝ) :
    Matrix (Fin 3 ⊕ Fin 3) (Fin 3 ⊕ Fin 3) ℝ :=
  fun a b => vec33OfSkew4 (X * skew4OfVec33 (Pi.single b 1) + skew4OfVec33 (Pi.single b 1) * Xᵀ) a

private lemma sl4ToSo33Mat_mulVec (X : Matrix (Fin 4) (Fin 4) ℝ) (u : Fin 3 ⊕ Fin 3 → ℝ) :
    sl4ToSo33Mat X *ᵥ u = vec33OfSkew4 (X * skew4OfVec33 u + skew4OfVec33 u * Xᵀ) := by
  have hu : u = ∑ b : Fin 3 ⊕ Fin 3, u b • Pi.single b (1 : ℝ) := by
    ext x; simp [Finset.sum_apply, Pi.single_apply]
  have hsk : skew4OfVec33 u = ∑ b : Fin 3 ⊕ Fin 3, u b • skew4OfVec33 (Pi.single b (1 : ℝ)) := by
    change skew4OfVec33LM u = ∑ b, u b • skew4OfVec33LM (Pi.single b 1)
    conv_lhs => rw [hu, map_sum]
    refine Finset.sum_congr rfl fun b _ => map_smul skew4OfVec33LM (u b) (Pi.single b 1)
  have hact : X * skew4OfVec33 u + skew4OfVec33 u * Xᵀ =
      ∑ b : Fin 3 ⊕ Fin 3, u b • (X * skew4OfVec33 (Pi.single b 1) + skew4OfVec33 (Pi.single b 1) * Xᵀ) := by
    rw [hsk, Matrix.mul_sum, Matrix.sum_mul, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [Matrix.mul_smul, Matrix.smul_mul, ← smul_add]
  change sl4ToSo33Mat X *ᵥ u = vec33OfSkew4LM (X * skew4OfVec33 u + skew4OfVec33 u * Xᵀ)
  rw [hact, map_sum]
  simp_rw [map_smul]
  ext a
  simp only [Matrix.mulVec, dotProduct, sl4ToSo33Mat, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
    vec33OfSkew4LM, LinearMap.coe_mk, AddHom.coe_mk]
  refine Finset.sum_congr rfl fun b _ => mul_comm _ _

private lemma sl4ToSo33Mat_mem_inl_inl (X : LieAlgebra.SpecialLinear.sl (Fin 4) ℝ) (a b : Fin 3) :
    ((sl4ToSo33Mat X.1)ᵀ * LieAlgebra.Orthogonal.indefiniteDiagonal (Fin 3) (Fin 3) ℝ) (.inl a) (.inl b) =
      (LieAlgebra.Orthogonal.indefiniteDiagonal (Fin 3) (Fin 3) ℝ * -(sl4ToSo33Mat X.1)) (.inl a) (.inl b) := by
  have htr : X.1 0 0 + X.1 1 1 + X.1 2 2 + X.1 3 3 = 0 := by
    have h : X.1.trace = 0 := X.2
    simpa [Matrix.trace, Fin.sum_univ_four, add_assoc] using h
  fin_cases a <;> fin_cases b <;>
    simp [sl4ToSo33Mat, vec33OfSkew4, skew4OfVec33, LieAlgebra.Orthogonal.indefiniteDiagonal,
      Matrix.mul_diagonal, Matrix.diagonal_mul, Matrix.diagonal_apply_eq, Sum.elim_inl,
      Sum.elim_inr, Matrix.mul_apply, Fin.sum_univ_add, Fin.sum_univ_four, Fin.sum_univ_three,
      Matrix.transpose_apply, Pi.single_apply, Matrix.vecMul, dotProduct, Matrix.vecHead,
      Matrix.vecTail] <;> linarith

private lemma sl4ToSo33Mat_mem_inl_inr (X : LieAlgebra.SpecialLinear.sl (Fin 4) ℝ) (a b : Fin 3) :
    ((sl4ToSo33Mat X.1)ᵀ * LieAlgebra.Orthogonal.indefiniteDiagonal (Fin 3) (Fin 3) ℝ) (.inl a) (.inr b) =
      (LieAlgebra.Orthogonal.indefiniteDiagonal (Fin 3) (Fin 3) ℝ * -(sl4ToSo33Mat X.1)) (.inl a) (.inr b) := by
  have htr : X.1 0 0 + X.1 1 1 + X.1 2 2 + X.1 3 3 = 0 := by
    have h : X.1.trace = 0 := X.2
    simpa [Matrix.trace, Fin.sum_univ_four, add_assoc] using h
  fin_cases a <;> fin_cases b <;>
    simp [sl4ToSo33Mat, vec33OfSkew4, skew4OfVec33, LieAlgebra.Orthogonal.indefiniteDiagonal,
      Matrix.mul_diagonal, Matrix.diagonal_mul, Matrix.diagonal_apply_eq, Sum.elim_inl,
      Sum.elim_inr, Matrix.mul_apply, Fin.sum_univ_add, Fin.sum_univ_four, Fin.sum_univ_three,
      Matrix.transpose_apply, Pi.single_apply, Matrix.vecMul, dotProduct, Matrix.vecHead,
      Matrix.vecTail] <;> linarith

private lemma sl4ToSo33Mat_mem_inr_inl (X : LieAlgebra.SpecialLinear.sl (Fin 4) ℝ) (a b : Fin 3) :
    ((sl4ToSo33Mat X.1)ᵀ * LieAlgebra.Orthogonal.indefiniteDiagonal (Fin 3) (Fin 3) ℝ) (.inr a) (.inl b) =
      (LieAlgebra.Orthogonal.indefiniteDiagonal (Fin 3) (Fin 3) ℝ * -(sl4ToSo33Mat X.1)) (.inr a) (.inl b) := by
  have htr : X.1 0 0 + X.1 1 1 + X.1 2 2 + X.1 3 3 = 0 := by
    have h : X.1.trace = 0 := X.2
    simpa [Matrix.trace, Fin.sum_univ_four, add_assoc] using h
  fin_cases a <;> fin_cases b <;>
    simp [sl4ToSo33Mat, vec33OfSkew4, skew4OfVec33, LieAlgebra.Orthogonal.indefiniteDiagonal,
      Matrix.mul_diagonal, Matrix.diagonal_mul, Matrix.diagonal_apply_eq, Sum.elim_inl,
      Sum.elim_inr, Matrix.mul_apply, Fin.sum_univ_add, Fin.sum_univ_four, Fin.sum_univ_three,
      Matrix.transpose_apply, Pi.single_apply, Matrix.vecMul, dotProduct, Matrix.vecHead,
      Matrix.vecTail] <;> linarith

private lemma sl4ToSo33Mat_mem_inr_inr (X : LieAlgebra.SpecialLinear.sl (Fin 4) ℝ) (a b : Fin 3) :
    ((sl4ToSo33Mat X.1)ᵀ * LieAlgebra.Orthogonal.indefiniteDiagonal (Fin 3) (Fin 3) ℝ) (.inr a) (.inr b) =
      (LieAlgebra.Orthogonal.indefiniteDiagonal (Fin 3) (Fin 3) ℝ * -(sl4ToSo33Mat X.1)) (.inr a) (.inr b) := by
  have htr : X.1 0 0 + X.1 1 1 + X.1 2 2 + X.1 3 3 = 0 := by
    have h : X.1.trace = 0 := X.2
    simpa [Matrix.trace, Fin.sum_univ_four, add_assoc] using h
  fin_cases a <;> fin_cases b <;>
    simp [sl4ToSo33Mat, vec33OfSkew4, skew4OfVec33, LieAlgebra.Orthogonal.indefiniteDiagonal,
      Matrix.mul_diagonal, Matrix.diagonal_mul, Matrix.diagonal_apply_eq, Sum.elim_inl,
      Sum.elim_inr, Matrix.mul_apply, Fin.sum_univ_add, Fin.sum_univ_four, Fin.sum_univ_three,
      Matrix.transpose_apply, Pi.single_apply, Matrix.vecMul, dotProduct, Matrix.vecHead,
      Matrix.vecTail] <;> linarith

private lemma sl4ToSo33Mat_mem (X : LieAlgebra.SpecialLinear.sl (Fin 4) ℝ) :
    sl4ToSo33Mat X.1 ∈ LieAlgebra.Orthogonal.so' (Fin 3) (Fin 3) ℝ := by
  rw [LieAlgebra.Orthogonal.so', mem_skewAdjointMatricesLieSubalgebra,
    mem_skewAdjointMatricesSubmodule, Matrix.IsSkewAdjoint, Matrix.IsAdjointPair]
  ext a b
  rcases a with a | a <;> rcases b with b | b
  · exact sl4ToSo33Mat_mem_inl_inl X a b
  · exact sl4ToSo33Mat_mem_inl_inr X a b
  · exact sl4ToSo33Mat_mem_inr_inl X a b
  · exact sl4ToSo33Mat_mem_inr_inr X a b

private lemma skew4OfVec33_sl4ToSo33Mat_mulVec (X : Matrix (Fin 4) (Fin 4) ℝ)
    (u : Fin 3 ⊕ Fin 3 → ℝ) :
    skew4OfVec33 (sl4ToSo33Mat X *ᵥ u) = X * skew4OfVec33 u + skew4OfVec33 u * Xᵀ := by
  rw [sl4ToSo33Mat_mulVec]
  apply skew4OfVec33_vec33OfSkew4
  rw [Matrix.transpose_add, Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose,
    skew4OfVec33_skew]
  noncomm_ring

private lemma sl4ToSo33Mat_bracket (X Y : Matrix (Fin 4) (Fin 4) ℝ) :
    sl4ToSo33Mat (X * Y - Y * X) = sl4ToSo33Mat X * sl4ToSo33Mat Y - sl4ToSo33Mat Y * sl4ToSo33Mat X := by
  ext a b
  have hmul : (sl4ToSo33Mat (X * Y - Y * X)) *ᵥ (Pi.single b 1) =
      (sl4ToSo33Mat X * sl4ToSo33Mat Y - sl4ToSo33Mat Y * sl4ToSo33Mat X) *ᵥ (Pi.single b 1) := by
    rw [Matrix.sub_mulVec, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
    rw [sl4ToSo33Mat_mulVec]
    rw [sl4ToSo33Mat_mulVec]
    rw [skew4OfVec33_sl4ToSo33Mat_mulVec]
    rw [sl4ToSo33Mat_mulVec]
    rw [skew4OfVec33_sl4ToSo33Mat_mulVec]
    change vec33OfSkew4LM _ = vec33OfSkew4LM _ - vec33OfSkew4LM _
    rw [← LinearMap.map_sub vec33OfSkew4LM]
    dsimp [vec33OfSkew4LM]
    congr 1
    rw [Matrix.transpose_sub, Matrix.transpose_mul, Matrix.transpose_mul]
    noncomm_ring
  have ha := congrFun hmul a
  simpa [Matrix.mulVec_single, MulOpposite.op_one, one_smul] using ha

private def sl4SkewBasis (a b : Fin 4) : Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.single a b 1 - Matrix.single b a 1

private def so33SkewAct (M : Matrix (Fin 3 ⊕ Fin 3) (Fin 3 ⊕ Fin 3) ℝ) (a b : Fin 4) :
    Matrix (Fin 4) (Fin 4) ℝ :=
  skew4OfVec33 (M *ᵥ vec33OfSkew4 (sl4SkewBasis a b))

private def sl4OfSo33Mat (M : Matrix (Fin 3 ⊕ Fin 3) (Fin 3 ⊕ Fin 3) ℝ) :
    Matrix (Fin 4) (Fin 4) ℝ :=
  fun i j =>
    if i = j then (1 / 2 : ℝ) * ∑ k : Fin 4, if k = i then 0 else (so33SkewAct M i k) i k
    else (1 / 2 : ℝ) * ∑ k : Fin 4, if k = i ∨ k = j then 0 else (so33SkewAct M j k) i k

private lemma sl4OfSo33Mat_trace {M : Matrix (Fin 3 ⊕ Fin 3) (Fin 3 ⊕ Fin 3) ℝ}
    (hM : M ∈ LieAlgebra.Orthogonal.so' (Fin 3) (Fin 3) ℝ) :
    (sl4OfSo33Mat M).trace = 0 := by
  rw [LieAlgebra.Orthogonal.so', mem_skewAdjointMatricesLieSubalgebra,
    mem_skewAdjointMatricesSubmodule, Matrix.IsSkewAdjoint, Matrix.IsAdjointPair] at hM
  have h00_p := congrFun (congrFun hM (.inl 0)) (.inl 0)
  have h11_p := congrFun (congrFun hM (.inl 1)) (.inl 1)
  have h22_p := congrFun (congrFun hM (.inl 2)) (.inl 2)
  have h00_m := congrFun (congrFun hM (.inr 0)) (.inr 0)
  have h11_m := congrFun (congrFun hM (.inr 1)) (.inr 1)
  have h22_m := congrFun (congrFun hM (.inr 2)) (.inr 2)
  simp [LieAlgebra.Orthogonal.indefiniteDiagonal, Matrix.mul_apply, Fin.sum_univ_add,
    Fin.sum_univ_three]
    at h00_p h11_p h22_p h00_m h11_m h22_m
  simp [Matrix.trace, Fin.sum_univ_four, sl4OfSo33Mat, so33SkewAct, skew4OfVec33, vec33OfSkew4,
    sl4SkewBasis, Matrix.mulVec, dotProduct, Fin.sum_univ_add, Fin.sum_univ_three]
  linarith

private lemma sl4OfSo33Mat_sl4ToSo33Mat (X : LieAlgebra.SpecialLinear.sl (Fin 4) ℝ) :
    sl4OfSo33Mat (sl4ToSo33Mat X.1) = X.1 := by
  have hF : ∀ a b : Fin 4,
      so33SkewAct (sl4ToSo33Mat X.1) a b = X.1 * sl4SkewBasis a b + sl4SkewBasis a b * X.1ᵀ := by
    intro a b
    unfold so33SkewAct
    have hsb : (sl4SkewBasis a b)ᵀ = -sl4SkewBasis a b := by
      rw [sl4SkewBasis, Matrix.transpose_sub, Matrix.transpose_single, Matrix.transpose_single,
        neg_sub]
    rw [sl4ToSo33Mat_mulVec, skew4OfVec33_vec33OfSkew4 hsb, skew4OfVec33_vec33OfSkew4]
    rw [Matrix.transpose_add, Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose,
      hsb]
    noncomm_ring
  have htr : X.1 0 0 + X.1 1 1 + X.1 2 2 + X.1 3 3 = 0 := by
    have h : X.1.trace = 0 := X.2
    simpa [Matrix.trace, Fin.sum_univ_four, add_assoc] using h
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [sl4OfSo33Mat, hF, sl4SkewBasis, Matrix.mul_apply, Fin.sum_univ_four] <;>
    linarith

private lemma so33_entry_sym {M : Matrix (Fin 3 ⊕ Fin 3) (Fin 3 ⊕ Fin 3) ℝ}
    (hM : M ∈ LieAlgebra.Orthogonal.so' (Fin 3) (Fin 3) ℝ) (a b : Fin 3 ⊕ Fin 3) :
    M b a * (LieAlgebra.Orthogonal.indefiniteDiagonal (Fin 3) (Fin 3) ℝ) b b +
      (LieAlgebra.Orthogonal.indefiniteDiagonal (Fin 3) (Fin 3) ℝ) a a * M a b = 0 := by
  rw [LieAlgebra.Orthogonal.so', mem_skewAdjointMatricesLieSubalgebra,
    mem_skewAdjointMatricesSubmodule, Matrix.IsSkewAdjoint, Matrix.IsAdjointPair] at hM
  have hab := congrFun (congrFun hM a) b
  simpa [LieAlgebra.Orthogonal.indefiniteDiagonal, Matrix.mul_diagonal,
    Matrix.diagonal_mul, Matrix.diagonal_apply_eq, eq_neg_iff_add_eq_zero] using hab

private lemma sl4ToSo33Mat_sl4OfSo33Mat_cell {M : Matrix (Fin 3 ⊕ Fin 3) (Fin 3 ⊕ Fin 3) ℝ}
    (hM : M ∈ LieAlgebra.Orthogonal.so' (Fin 3) (Fin 3) ℝ) (a b : Fin 3 ⊕ Fin 3)
    (h : sl4ToSo33Mat (sl4OfSo33Mat M) a b = M a b) :
    sl4ToSo33Mat (sl4OfSo33Mat M) a b = M a b := h

private def sl4ToSo33Mat_simp_row {M : Matrix (Fin 3 ⊕ Fin 3) (Fin 3 ⊕ Fin 3) ℝ}
    (hM : M ∈ LieAlgebra.Orthogonal.so' (Fin 3) (Fin 3) ℝ)
    (a b : Fin 3 ⊕ Fin 3) : Prop :=
  sl4ToSo33Mat (sl4OfSo33Mat M) a b = M a b

set_option maxHeartbeats 400000 in
private lemma sl4ToSo33Mat_sl4OfSo33Mat_inl0 {M : Matrix (Fin 3 ⊕ Fin 3) (Fin 3 ⊕ Fin 3) ℝ}
    (hM : M ∈ LieAlgebra.Orthogonal.so' (Fin 3) (Fin 3) ℝ) (a b : Fin 3 ⊕ Fin 3) (ha : a = .inl 0) :
    sl4ToSo33Mat (sl4OfSo33Mat M) a b = M a b := by
  subst ha
  have hsym := so33_entry_sym hM
  have hp00 := hsym (.inl 0) (.inl 0); have hp11 := hsym (.inl 1) (.inl 1); have hp22 := hsym (.inl 2) (.inl 2)
  have hm00 := hsym (.inr 0) (.inr 0); have hm11 := hsym (.inr 1) (.inr 1); have hm22 := hsym (.inr 2) (.inr 2)
  have hp01 := hsym (.inl 0) (.inl 1); have hp02 := hsym (.inl 0) (.inl 2); have hp12 := hsym (.inl 1) (.inl 2)
  have hm01 := hsym (.inr 0) (.inr 1); have hm02 := hsym (.inr 0) (.inr 2); have hm12 := hsym (.inr 1) (.inr 2)
  have hpm00 := hsym (.inl 0) (.inr 0); have hpm01 := hsym (.inl 0) (.inr 1); have hpm02 := hsym (.inl 0) (.inr 2)
  have hpm10 := hsym (.inl 1) (.inr 0); have hpm11 := hsym (.inl 1) (.inr 1); have hpm12 := hsym (.inl 1) (.inr 2)
  have hpm20 := hsym (.inl 2) (.inr 0); have hpm21 := hsym (.inl 2) (.inr 1); have hpm22 := hsym (.inl 2) (.inr 2)
  simp only [LieAlgebra.Orthogonal.indefiniteDiagonal, Matrix.diagonal_apply_eq, Sum.elim_inl, Sum.elim_inr]
    at hp00 hp11 hp22 hm00 hm11 hm22 hp01 hp02 hp12 hm01 hm02 hm12 hpm00 hpm01 hpm02 hpm10 hpm11 hpm12 hpm20 hpm21 hpm22
  have h3 : (3 : Fin 4).val = 3 := rfl
  have h0_3 : (⟨0, by omega⟩ : Fin 3) = 0 := rfl
  have h1_3 : (⟨1, by omega⟩ : Fin 3) = 1 := rfl
  have h2_3 : (⟨2, by omega⟩ : Fin 3) = 2 := rfl
  rcases b with b | b <;> fin_cases b <;>
    simp only [sl4ToSo33Mat, sl4OfSo33Mat, so33SkewAct, vec33OfSkew4, skew4OfVec33,
      sl4SkewBasis, Matrix.mul_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_four,
      Fintype.sum_sum_type, Fin.sum_univ_three, Pi.single_apply, Matrix.transpose_apply,
      Matrix.sub_apply, Matrix.add_apply, Sum.elim_inl, Sum.elim_inr,
      Matrix.single_apply, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.cons_val_three, Matrix.cons_val_fin_one,
      Matrix.vecHead, Matrix.vecTail, Function.comp_apply,
      Fin.succ_zero_eq_one, Fin.succ_one_eq_two, Fin.ext_iff,
      Fin.val_zero, Fin.val_one, Fin.val_two, h3, Fin.val_mk,
      h0_3, h1_3, h2_3, zero_mul, mul_zero, zero_add, add_zero, zero_sub, sub_zero,
      neg_zero, mul_one, one_mul, neg_neg, Nat.succ.injEq, Nat.zero_ne_one,
      Nat.one_ne_zero, if_true, if_false, Bool.false_eq_true, and_true, true_and,
      and_false, false_and, not_true_eq_false, not_false_eq_true, Fin.isValue,
      Fin.reduceEq, reduceCtorEq, Sum.inl.injEq, Sum.inr.injEq, or_self, true_or,
      or_true, false_or, or_false] <;> linarith

set_option maxHeartbeats 400000 in
private lemma sl4ToSo33Mat_sl4OfSo33Mat_inl1 {M : Matrix (Fin 3 ⊕ Fin 3) (Fin 3 ⊕ Fin 3) ℝ}
    (hM : M ∈ LieAlgebra.Orthogonal.so' (Fin 3) (Fin 3) ℝ) (a b : Fin 3 ⊕ Fin 3) (ha : a = .inl 1) :
    sl4ToSo33Mat (sl4OfSo33Mat M) a b = M a b := by
  subst ha
  have hsym := so33_entry_sym hM
  have hp00 := hsym (.inl 0) (.inl 0); have hp11 := hsym (.inl 1) (.inl 1); have hp22 := hsym (.inl 2) (.inl 2)
  have hm00 := hsym (.inr 0) (.inr 0); have hm11 := hsym (.inr 1) (.inr 1); have hm22 := hsym (.inr 2) (.inr 2)
  have hp01 := hsym (.inl 0) (.inl 1); have hp02 := hsym (.inl 0) (.inl 2); have hp12 := hsym (.inl 1) (.inl 2)
  have hm01 := hsym (.inr 0) (.inr 1); have hm02 := hsym (.inr 0) (.inr 2); have hm12 := hsym (.inr 1) (.inr 2)
  have hpm00 := hsym (.inl 0) (.inr 0); have hpm01 := hsym (.inl 0) (.inr 1); have hpm02 := hsym (.inl 0) (.inr 2)
  have hpm10 := hsym (.inl 1) (.inr 0); have hpm11 := hsym (.inl 1) (.inr 1); have hpm12 := hsym (.inl 1) (.inr 2)
  have hpm20 := hsym (.inl 2) (.inr 0); have hpm21 := hsym (.inl 2) (.inr 1); have hpm22 := hsym (.inl 2) (.inr 2)
  simp only [LieAlgebra.Orthogonal.indefiniteDiagonal, Matrix.diagonal_apply_eq, Sum.elim_inl, Sum.elim_inr]
    at hp00 hp11 hp22 hm00 hm11 hm22 hp01 hp02 hp12 hm01 hm02 hm12 hpm00 hpm01 hpm02 hpm10 hpm11 hpm12 hpm20 hpm21 hpm22
  have h3 : (3 : Fin 4).val = 3 := rfl
  have h0_3 : (⟨0, by omega⟩ : Fin 3) = 0 := rfl
  have h1_3 : (⟨1, by omega⟩ : Fin 3) = 1 := rfl
  have h2_3 : (⟨2, by omega⟩ : Fin 3) = 2 := rfl
  rcases b with b | b <;> fin_cases b <;>
    simp only [sl4ToSo33Mat, sl4OfSo33Mat, so33SkewAct, vec33OfSkew4, skew4OfVec33,
      sl4SkewBasis, Matrix.mul_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_four,
      Fintype.sum_sum_type, Fin.sum_univ_three, Pi.single_apply, Matrix.transpose_apply,
      Matrix.sub_apply, Matrix.add_apply, Sum.elim_inl, Sum.elim_inr,
      Matrix.single_apply, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.cons_val_three, Matrix.cons_val_fin_one,
      Matrix.vecHead, Matrix.vecTail, Function.comp_apply,
      Fin.succ_zero_eq_one, Fin.succ_one_eq_two, Fin.ext_iff,
      Fin.val_zero, Fin.val_one, Fin.val_two, h3, Fin.val_mk,
      h0_3, h1_3, h2_3, zero_mul, mul_zero, zero_add, add_zero, zero_sub, sub_zero,
      neg_zero, mul_one, one_mul, neg_neg, Nat.succ.injEq, Nat.zero_ne_one,
      Nat.one_ne_zero, if_true, if_false, Bool.false_eq_true, and_true, true_and,
      and_false, false_and, not_true_eq_false, not_false_eq_true, Fin.isValue,
      Fin.reduceEq, reduceCtorEq, Sum.inl.injEq, Sum.inr.injEq, or_self, true_or,
      or_true, false_or, or_false] <;> linarith

set_option maxHeartbeats 400000 in
private lemma sl4ToSo33Mat_sl4OfSo33Mat_inl2 {M : Matrix (Fin 3 ⊕ Fin 3) (Fin 3 ⊕ Fin 3) ℝ}
    (hM : M ∈ LieAlgebra.Orthogonal.so' (Fin 3) (Fin 3) ℝ) (a b : Fin 3 ⊕ Fin 3) (ha : a = .inl 2) :
    sl4ToSo33Mat (sl4OfSo33Mat M) a b = M a b := by
  subst ha
  have hsym := so33_entry_sym hM
  have hp00 := hsym (.inl 0) (.inl 0); have hp11 := hsym (.inl 1) (.inl 1); have hp22 := hsym (.inl 2) (.inl 2)
  have hm00 := hsym (.inr 0) (.inr 0); have hm11 := hsym (.inr 1) (.inr 1); have hm22 := hsym (.inr 2) (.inr 2)
  have hp01 := hsym (.inl 0) (.inl 1); have hp02 := hsym (.inl 0) (.inl 2); have hp12 := hsym (.inl 1) (.inl 2)
  have hm01 := hsym (.inr 0) (.inr 1); have hm02 := hsym (.inr 0) (.inr 2); have hm12 := hsym (.inr 1) (.inr 2)
  have hpm00 := hsym (.inl 0) (.inr 0); have hpm01 := hsym (.inl 0) (.inr 1); have hpm02 := hsym (.inl 0) (.inr 2)
  have hpm10 := hsym (.inl 1) (.inr 0); have hpm11 := hsym (.inl 1) (.inr 1); have hpm12 := hsym (.inl 1) (.inr 2)
  have hpm20 := hsym (.inl 2) (.inr 0); have hpm21 := hsym (.inl 2) (.inr 1); have hpm22 := hsym (.inl 2) (.inr 2)
  simp only [LieAlgebra.Orthogonal.indefiniteDiagonal, Matrix.diagonal_apply_eq, Sum.elim_inl, Sum.elim_inr]
    at hp00 hp11 hp22 hm00 hm11 hm22 hp01 hp02 hp12 hm01 hm02 hm12 hpm00 hpm01 hpm02 hpm10 hpm11 hpm12 hpm20 hpm21 hpm22
  have h3 : (3 : Fin 4).val = 3 := rfl
  have h0_3 : (⟨0, by omega⟩ : Fin 3) = 0 := rfl
  have h1_3 : (⟨1, by omega⟩ : Fin 3) = 1 := rfl
  have h2_3 : (⟨2, by omega⟩ : Fin 3) = 2 := rfl
  rcases b with b | b <;> fin_cases b <;>
    simp only [sl4ToSo33Mat, sl4OfSo33Mat, so33SkewAct, vec33OfSkew4, skew4OfVec33,
      sl4SkewBasis, Matrix.mul_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_four,
      Fintype.sum_sum_type, Fin.sum_univ_three, Pi.single_apply, Matrix.transpose_apply,
      Matrix.sub_apply, Matrix.add_apply, Sum.elim_inl, Sum.elim_inr,
      Matrix.single_apply, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.cons_val_three, Matrix.cons_val_fin_one,
      Matrix.vecHead, Matrix.vecTail, Function.comp_apply,
      Fin.succ_zero_eq_one, Fin.succ_one_eq_two, Fin.ext_iff,
      Fin.val_zero, Fin.val_one, Fin.val_two, h3, Fin.val_mk,
      h0_3, h1_3, h2_3, zero_mul, mul_zero, zero_add, add_zero, zero_sub, sub_zero,
      neg_zero, mul_one, one_mul, neg_neg, Nat.succ.injEq, Nat.zero_ne_one,
      Nat.one_ne_zero, if_true, if_false, Bool.false_eq_true, and_true, true_and,
      and_false, false_and, not_true_eq_false, not_false_eq_true, Fin.isValue,
      Fin.reduceEq, reduceCtorEq, Sum.inl.injEq, Sum.inr.injEq, or_self, true_or,
      or_true, false_or, or_false] <;> linarith

set_option maxHeartbeats 400000 in
private lemma sl4ToSo33Mat_sl4OfSo33Mat_inr0 {M : Matrix (Fin 3 ⊕ Fin 3) (Fin 3 ⊕ Fin 3) ℝ}
    (hM : M ∈ LieAlgebra.Orthogonal.so' (Fin 3) (Fin 3) ℝ) (a b : Fin 3 ⊕ Fin 3) (ha : a = .inr 0) :
    sl4ToSo33Mat (sl4OfSo33Mat M) a b = M a b := by
  subst ha
  have hsym := so33_entry_sym hM
  have hp00 := hsym (.inl 0) (.inl 0); have hp11 := hsym (.inl 1) (.inl 1); have hp22 := hsym (.inl 2) (.inl 2)
  have hm00 := hsym (.inr 0) (.inr 0); have hm11 := hsym (.inr 1) (.inr 1); have hm22 := hsym (.inr 2) (.inr 2)
  have hp01 := hsym (.inl 0) (.inl 1); have hp02 := hsym (.inl 0) (.inl 2); have hp12 := hsym (.inl 1) (.inl 2)
  have hm01 := hsym (.inr 0) (.inr 1); have hm02 := hsym (.inr 0) (.inr 2); have hm12 := hsym (.inr 1) (.inr 2)
  have hpm00 := hsym (.inl 0) (.inr 0); have hpm01 := hsym (.inl 0) (.inr 1); have hpm02 := hsym (.inl 0) (.inr 2)
  have hpm10 := hsym (.inl 1) (.inr 0); have hpm11 := hsym (.inl 1) (.inr 1); have hpm12 := hsym (.inl 1) (.inr 2)
  have hpm20 := hsym (.inl 2) (.inr 0); have hpm21 := hsym (.inl 2) (.inr 1); have hpm22 := hsym (.inl 2) (.inr 2)
  simp only [LieAlgebra.Orthogonal.indefiniteDiagonal, Matrix.diagonal_apply_eq, Sum.elim_inl, Sum.elim_inr]
    at hp00 hp11 hp22 hm00 hm11 hm22 hp01 hp02 hp12 hm01 hm02 hm12 hpm00 hpm01 hpm02 hpm10 hpm11 hpm12 hpm20 hpm21 hpm22
  have h3 : (3 : Fin 4).val = 3 := rfl
  have h0_3 : (⟨0, by omega⟩ : Fin 3) = 0 := rfl
  have h1_3 : (⟨1, by omega⟩ : Fin 3) = 1 := rfl
  have h2_3 : (⟨2, by omega⟩ : Fin 3) = 2 := rfl
  rcases b with b | b <;> fin_cases b <;>
    simp only [sl4ToSo33Mat, sl4OfSo33Mat, so33SkewAct, vec33OfSkew4, skew4OfVec33,
      sl4SkewBasis, Matrix.mul_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_four,
      Fintype.sum_sum_type, Fin.sum_univ_three, Pi.single_apply, Matrix.transpose_apply,
      Matrix.sub_apply, Matrix.add_apply, Sum.elim_inl, Sum.elim_inr,
      Matrix.single_apply, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.cons_val_three, Matrix.cons_val_fin_one,
      Matrix.vecHead, Matrix.vecTail, Function.comp_apply,
      Fin.succ_zero_eq_one, Fin.succ_one_eq_two, Fin.ext_iff,
      Fin.val_zero, Fin.val_one, Fin.val_two, h3, Fin.val_mk,
      h0_3, h1_3, h2_3, zero_mul, mul_zero, zero_add, add_zero, zero_sub, sub_zero,
      neg_zero, mul_one, one_mul, neg_neg, Nat.succ.injEq, Nat.zero_ne_one,
      Nat.one_ne_zero, if_true, if_false, Bool.false_eq_true, and_true, true_and,
      and_false, false_and, not_true_eq_false, not_false_eq_true, Fin.isValue,
      Fin.reduceEq, reduceCtorEq, Sum.inl.injEq, Sum.inr.injEq, or_self, true_or,
      or_true, false_or, or_false] <;> linarith

set_option maxHeartbeats 400000 in
private lemma sl4ToSo33Mat_sl4OfSo33Mat_inr1 {M : Matrix (Fin 3 ⊕ Fin 3) (Fin 3 ⊕ Fin 3) ℝ}
    (hM : M ∈ LieAlgebra.Orthogonal.so' (Fin 3) (Fin 3) ℝ) (a b : Fin 3 ⊕ Fin 3) (ha : a = .inr 1) :
    sl4ToSo33Mat (sl4OfSo33Mat M) a b = M a b := by
  subst ha
  have hsym := so33_entry_sym hM
  have hp00 := hsym (.inl 0) (.inl 0); have hp11 := hsym (.inl 1) (.inl 1); have hp22 := hsym (.inl 2) (.inl 2)
  have hm00 := hsym (.inr 0) (.inr 0); have hm11 := hsym (.inr 1) (.inr 1); have hm22 := hsym (.inr 2) (.inr 2)
  have hp01 := hsym (.inl 0) (.inl 1); have hp02 := hsym (.inl 0) (.inl 2); have hp12 := hsym (.inl 1) (.inl 2)
  have hm01 := hsym (.inr 0) (.inr 1); have hm02 := hsym (.inr 0) (.inr 2); have hm12 := hsym (.inr 1) (.inr 2)
  have hpm00 := hsym (.inl 0) (.inr 0); have hpm01 := hsym (.inl 0) (.inr 1); have hpm02 := hsym (.inl 0) (.inr 2)
  have hpm10 := hsym (.inl 1) (.inr 0); have hpm11 := hsym (.inl 1) (.inr 1); have hpm12 := hsym (.inl 1) (.inr 2)
  have hpm20 := hsym (.inl 2) (.inr 0); have hpm21 := hsym (.inl 2) (.inr 1); have hpm22 := hsym (.inl 2) (.inr 2)
  simp only [LieAlgebra.Orthogonal.indefiniteDiagonal, Matrix.diagonal_apply_eq, Sum.elim_inl, Sum.elim_inr]
    at hp00 hp11 hp22 hm00 hm11 hm22 hp01 hp02 hp12 hm01 hm02 hm12 hpm00 hpm01 hpm02 hpm10 hpm11 hpm12 hpm20 hpm21 hpm22
  have h3 : (3 : Fin 4).val = 3 := rfl
  have h0_3 : (⟨0, by omega⟩ : Fin 3) = 0 := rfl
  have h1_3 : (⟨1, by omega⟩ : Fin 3) = 1 := rfl
  have h2_3 : (⟨2, by omega⟩ : Fin 3) = 2 := rfl
  rcases b with b | b <;> fin_cases b <;>
    simp only [sl4ToSo33Mat, sl4OfSo33Mat, so33SkewAct, vec33OfSkew4, skew4OfVec33,
      sl4SkewBasis, Matrix.mul_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_four,
      Fintype.sum_sum_type, Fin.sum_univ_three, Pi.single_apply, Matrix.transpose_apply,
      Matrix.sub_apply, Matrix.add_apply, Sum.elim_inl, Sum.elim_inr,
      Matrix.single_apply, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.cons_val_three, Matrix.cons_val_fin_one,
      Matrix.vecHead, Matrix.vecTail, Function.comp_apply,
      Fin.succ_zero_eq_one, Fin.succ_one_eq_two, Fin.ext_iff,
      Fin.val_zero, Fin.val_one, Fin.val_two, h3, Fin.val_mk,
      h0_3, h1_3, h2_3, zero_mul, mul_zero, zero_add, add_zero, zero_sub, sub_zero,
      neg_zero, mul_one, one_mul, neg_neg, Nat.succ.injEq, Nat.zero_ne_one,
      Nat.one_ne_zero, if_true, if_false, Bool.false_eq_true, and_true, true_and,
      and_false, false_and, not_true_eq_false, not_false_eq_true, Fin.isValue,
      Fin.reduceEq, reduceCtorEq, Sum.inl.injEq, Sum.inr.injEq, or_self, true_or,
      or_true, false_or, or_false] <;> linarith

set_option maxHeartbeats 400000 in
private lemma sl4ToSo33Mat_sl4OfSo33Mat_inr2 {M : Matrix (Fin 3 ⊕ Fin 3) (Fin 3 ⊕ Fin 3) ℝ}
    (hM : M ∈ LieAlgebra.Orthogonal.so' (Fin 3) (Fin 3) ℝ) (a b : Fin 3 ⊕ Fin 3) (ha : a = .inr 2) :
    sl4ToSo33Mat (sl4OfSo33Mat M) a b = M a b := by
  subst ha
  have hsym := so33_entry_sym hM
  have hp00 := hsym (.inl 0) (.inl 0); have hp11 := hsym (.inl 1) (.inl 1); have hp22 := hsym (.inl 2) (.inl 2)
  have hm00 := hsym (.inr 0) (.inr 0); have hm11 := hsym (.inr 1) (.inr 1); have hm22 := hsym (.inr 2) (.inr 2)
  have hp01 := hsym (.inl 0) (.inl 1); have hp02 := hsym (.inl 0) (.inl 2); have hp12 := hsym (.inl 1) (.inl 2)
  have hm01 := hsym (.inr 0) (.inr 1); have hm02 := hsym (.inr 0) (.inr 2); have hm12 := hsym (.inr 1) (.inr 2)
  have hpm00 := hsym (.inl 0) (.inr 0); have hpm01 := hsym (.inl 0) (.inr 1); have hpm02 := hsym (.inl 0) (.inr 2)
  have hpm10 := hsym (.inl 1) (.inr 0); have hpm11 := hsym (.inl 1) (.inr 1); have hpm12 := hsym (.inl 1) (.inr 2)
  have hpm20 := hsym (.inl 2) (.inr 0); have hpm21 := hsym (.inl 2) (.inr 1); have hpm22 := hsym (.inl 2) (.inr 2)
  simp only [LieAlgebra.Orthogonal.indefiniteDiagonal, Matrix.diagonal_apply_eq, Sum.elim_inl, Sum.elim_inr]
    at hp00 hp11 hp22 hm00 hm11 hm22 hp01 hp02 hp12 hm01 hm02 hm12 hpm00 hpm01 hpm02 hpm10 hpm11 hpm12 hpm20 hpm21 hpm22
  have h3 : (3 : Fin 4).val = 3 := rfl
  have h0_3 : (⟨0, by omega⟩ : Fin 3) = 0 := rfl
  have h1_3 : (⟨1, by omega⟩ : Fin 3) = 1 := rfl
  have h2_3 : (⟨2, by omega⟩ : Fin 3) = 2 := rfl
  rcases b with b | b <;> fin_cases b <;>
    simp only [sl4ToSo33Mat, sl4OfSo33Mat, so33SkewAct, vec33OfSkew4, skew4OfVec33,
      sl4SkewBasis, Matrix.mul_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_four,
      Fintype.sum_sum_type, Fin.sum_univ_three, Pi.single_apply, Matrix.transpose_apply,
      Matrix.sub_apply, Matrix.add_apply, Sum.elim_inl, Sum.elim_inr,
      Matrix.single_apply, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.cons_val_three, Matrix.cons_val_fin_one,
      Matrix.vecHead, Matrix.vecTail, Function.comp_apply,
      Fin.succ_zero_eq_one, Fin.succ_one_eq_two, Fin.ext_iff,
      Fin.val_zero, Fin.val_one, Fin.val_two, h3, Fin.val_mk,
      h0_3, h1_3, h2_3, zero_mul, mul_zero, zero_add, add_zero, zero_sub, sub_zero,
      neg_zero, mul_one, one_mul, neg_neg, Nat.succ.injEq, Nat.zero_ne_one,
      Nat.one_ne_zero, if_true, if_false, Bool.false_eq_true, and_true, true_and,
      and_false, false_and, not_true_eq_false, not_false_eq_true, Fin.isValue,
      Fin.reduceEq, reduceCtorEq, Sum.inl.injEq, Sum.inr.injEq, or_self, true_or,
      or_true, false_or, or_false] <;> linarith

private lemma sl4ToSo33Mat_sl4OfSo33Mat {M : Matrix (Fin 3 ⊕ Fin 3) (Fin 3 ⊕ Fin 3) ℝ}
    (hM : M ∈ LieAlgebra.Orthogonal.so' (Fin 3) (Fin 3) ℝ) :
    sl4ToSo33Mat (sl4OfSo33Mat M) = M := by
  ext a b
  rcases a with a | a <;> fin_cases a
  · exact sl4ToSo33Mat_sl4OfSo33Mat_inl0 hM (.inl 0) b rfl
  · exact sl4ToSo33Mat_sl4OfSo33Mat_inl1 hM (.inl 1) b rfl
  · exact sl4ToSo33Mat_sl4OfSo33Mat_inl2 hM (.inl 2) b rfl
  · exact sl4ToSo33Mat_sl4OfSo33Mat_inr0 hM (.inr 0) b rfl
  · exact sl4ToSo33Mat_sl4OfSo33Mat_inr1 hM (.inr 1) b rfl
  · exact sl4ToSo33Mat_sl4OfSo33Mat_inr2 hM (.inr 2) b rfl

/-- Explicit Lie algebra isomorphism `sl(4, ℝ) ≃ₗ⁅ℝ⁆ so(3, 3)` via `∧² ℝ⁴` Plücker bivectors. -/
noncomputable def sl4EquivSo33 :
    LieAlgebra.SpecialLinear.sl (Fin 4) ℝ ≃ₗ⁅ℝ⁆
      LieAlgebra.Orthogonal.so' (Fin 3) (Fin 3) ℝ where
  toFun X := ⟨sl4ToSo33Mat X.1, sl4ToSo33Mat_mem X⟩
  invFun M := ⟨sl4OfSo33Mat M.1, sl4OfSo33Mat_trace M.2⟩
  map_add' X Y := by
    ext a b
    simp [sl4ToSo33Mat, Matrix.add_mul, Matrix.mul_add, Matrix.transpose_add]
    rw [add_add_add_comm]
    change vec33OfSkew4LM ((X.1 * skew4OfVec33 (Pi.single b 1) + skew4OfVec33 (Pi.single b 1) * X.1ᵀ) +
        (Y.1 * skew4OfVec33 (Pi.single b 1) + skew4OfVec33 (Pi.single b 1) * Y.1ᵀ)) a =
      vec33OfSkew4LM (X.1 * skew4OfVec33 (Pi.single b 1) + skew4OfVec33 (Pi.single b 1) * X.1ᵀ) a +
      vec33OfSkew4LM (Y.1 * skew4OfVec33 (Pi.single b 1) + skew4OfVec33 (Pi.single b 1) * Y.1ᵀ) a
    rw [map_add]; rfl
  map_smul' c X := by
    ext a b
    simp only [LieHom.coe_mk, AddHom.coe_mk, RingHom.id_apply, sl4ToSo33Mat,
      SetLike.val_smul, Matrix.smul_mul, Matrix.mul_smul, Matrix.transpose_smul, ← smul_add]
    change vec33OfSkew4LM (c • (X.1 * skew4OfVec33 (Pi.single b 1) +
        skew4OfVec33 (Pi.single b 1) * X.1ᵀ)) a =
      c * vec33OfSkew4LM (X.1 * skew4OfVec33 (Pi.single b 1) +
        skew4OfVec33 (Pi.single b 1) * X.1ᵀ) a
    rw [map_smul]; rfl
  map_lie' {X Y} := by
    ext a b
    exact congrFun (congrFun (sl4ToSo33Mat_bracket X.1 Y.1) a) b
  left_inv X := Subtype.ext (sl4OfSo33Mat_sl4ToSo33Mat X)
  right_inv M := Subtype.ext (sl4ToSo33Mat_sl4OfSo33Mat M.2)

/-! ### `sp(4, ℝ) ≃ₗ⁅ℝ⁆ so(3, 2)` by Restricting `sl4EquivSo33` to `ker(J₄)` -/

private def fin2SumFin2EquivFin4 : Fin 2 ⊕ Fin 2 ≃ Fin 4 where
  toFun := Sum.elim (fun i => ⟨i.1, by omega⟩) (fun i => ⟨i.1 + 2, by omega⟩)
  invFun i := if h : i.1 < 2 then .inl ⟨i.1, h⟩ else .inr ⟨i.1 - 2, by omega⟩
  left_inv x := by rcases x with i | i <;> fin_cases i <;> simp
  right_inv i := by fin_cases i <;> simp

private def fin2CastFin3 (i : Fin 2) : Fin 3 := if i = 0 then 0 else 2

private def restrict33To32 (M : Matrix (Fin 3 ⊕ Fin 3) (Fin 3 ⊕ Fin 3) ℝ) :
    Matrix (Fin 3 ⊕ Fin 2) (Fin 3 ⊕ Fin 2) ℝ :=
  Matrix.submatrix M (Sum.map id fin2CastFin3) (Sum.map id fin2CastFin3)

private def pad32To33 (M : Matrix (Fin 3 ⊕ Fin 2) (Fin 3 ⊕ Fin 2) ℝ) :
    Matrix (Fin 3 ⊕ Fin 3) (Fin 3 ⊕ Fin 3) ℝ :=
  fun a b => match a, b with
  | .inl i, .inl j => M (.inl i) (.inl j)
  | .inl i, .inr 0 => M (.inl i) (.inr 0)
  | .inl i, .inr 2 => M (.inl i) (.inr 1)
  | .inr 0, .inl j => M (.inr 0) (.inl j)
  | .inr 2, .inl j => M (.inr 1) (.inl j)
  | .inr 0, .inr 0 => M (.inr 0) (.inr 0)
  | .inr 0, .inr 2 => M (.inr 0) (.inr 1)
  | .inr 2, .inr 0 => M (.inr 1) (.inr 0)
  | .inr 2, .inr 2 => M (.inr 1) (.inr 1)
  | _, _ => 0

private lemma sp4_mem_sl4 (X : LieAlgebra.Symplectic.sp (Fin 2) ℝ) :
    (Matrix.reindex fin2SumFin2EquivFin4 fin2SumFin2EquivFin4 X.1).trace = 0 := by
  have hX : X.1 ∈ skewAdjointMatricesLieSubalgebra (Matrix.J (Fin 2) ℝ) := X.2
  rw [mem_skewAdjointMatricesLieSubalgebra,
    mem_skewAdjointMatricesSubmodule, Matrix.IsSkewAdjoint, Matrix.IsAdjointPair] at hX
  have h02 := congrFun (congrFun hX (.inl 0)) (.inr 0)
  have h13 := congrFun (congrFun hX (.inl 1)) (.inr 1)
  simp [Matrix.J, Matrix.mul_apply, Fin.sum_univ_add] at h02 h13
  simp [Matrix.trace, Fin.sum_univ_four, Matrix.reindex_apply, fin2SumFin2EquivFin4]
  linarith

private lemma sp4_kills_e_inr1 (X : LieAlgebra.Symplectic.sp (Fin 2) ℝ) :
    let X4 := Matrix.reindex fin2SumFin2EquivFin4 fin2SumFin2EquivFin4 X.1
    (∀ a : Fin 3 ⊕ Fin 3, sl4ToSo33Mat X4 a (.inr 1) = 0) ∧
    (∀ b : Fin 3 ⊕ Fin 3, sl4ToSo33Mat X4 (.inr 1) b = 0) := by
  intro X4
  have hX : X.1 ∈ skewAdjointMatricesLieSubalgebra (Matrix.J (Fin 2) ℝ) := X.2
  rw [mem_skewAdjointMatricesLieSubalgebra,
    mem_skewAdjointMatricesSubmodule, Matrix.IsSkewAdjoint, Matrix.IsAdjointPair] at hX
  have heq : ∀ p q : Fin 2 ⊕ Fin 2,
      (X.1ᵀ * Matrix.J (Fin 2) ℝ + Matrix.J (Fin 2) ℝ * X.1) p q = 0 := fun p q => by
    have h := congrFun (congrFun hX p) q
    simp only [Matrix.mul_neg, Matrix.neg_apply] at h
    simpa [Matrix.add_apply] using add_eq_zero_iff_eq_neg.mpr h
  have h00 := heq (.inl 0) (.inl 0); have h01 := heq (.inl 0) (.inl 1)
  have h10 := heq (.inl 1) (.inl 0); have h11 := heq (.inl 1) (.inl 1)
  have h02 := heq (.inl 0) (.inr 0); have h03 := heq (.inl 0) (.inr 1)
  have h12 := heq (.inl 1) (.inr 0); have h13 := heq (.inl 1) (.inr 1)
  have h22 := heq (.inr 0) (.inr 0); have h23 := heq (.inr 0) (.inr 1)
  have h32 := heq (.inr 1) (.inr 0); have h33 := heq (.inr 1) (.inr 1)
  simp [Matrix.J, Matrix.mul_apply, Fin.sum_univ_add, Fin.sum_univ_two]
    at h00 h01 h10 h11 h02 h03 h12 h13 h22 h23 h32 h33
  have e01 : X.1 (.inr 1) (.inl 0) = X.1 (.inr 0) (.inl 1) :=
    sub_eq_zero.mp (by simpa [sub_eq_add_neg] using h01)
  have e02 : X.1 (.inr 0) (.inr 0) = -X.1 (.inl 0) (.inl 0) := by
    have h := eq_neg_of_add_eq_zero_right h02
    rw [neg_neg] at h
    exact neg_eq_iff_eq_neg.mp h
  have e03 : X.1 (.inr 0) (.inr 1) = -X.1 (.inl 1) (.inl 0) := by
    have h := eq_neg_of_add_eq_zero_right h03
    rw [neg_neg] at h
    exact neg_eq_iff_eq_neg.mp h
  have e12 : X.1 (.inr 1) (.inr 0) = -X.1 (.inl 0) (.inl 1) := by
    have h := eq_neg_of_add_eq_zero_right h12
    rw [neg_neg] at h
    exact neg_eq_iff_eq_neg.mp h
  have e13 : X.1 (.inr 1) (.inr 1) = -X.1 (.inl 1) (.inl 1) := by
    have h := eq_neg_of_add_eq_zero_right h13
    rw [neg_neg] at h
    exact neg_eq_iff_eq_neg.mp h
  have e23 : X.1 (.inl 1) (.inr 0) = X.1 (.inl 0) (.inr 1) :=
    eq_of_neg_add_eq_zero (by simpa using h23)
  refine ⟨fun a => ?_, fun b => ?_⟩
  · rcases a with a | a <;> fin_cases a <;>
      simp [X4, sl4ToSo33Mat, vec33OfSkew4, skew4OfVec33, Matrix.mul_apply, Fin.sum_univ_four,
        Matrix.reindex_apply, fin2SumFin2EquivFin4, Pi.single_apply,
        Matrix.vecMul, dotProduct, Matrix.transpose_apply,
        e01, e02, e03, e12, e13, e23] <;>
      ring1
  · rcases b with b | b <;> fin_cases b <;>
      simp [X4, sl4ToSo33Mat, vec33OfSkew4, skew4OfVec33, Matrix.mul_apply, Fin.sum_univ_four,
        Matrix.reindex_apply, fin2SumFin2EquivFin4, Pi.single_apply,
        Matrix.vecMul, dotProduct, Matrix.transpose_apply,
        e01, e02, e03, e12, e13, e23] <;>
      ring1

set_option maxHeartbeats 400000 in
private lemma sp4EquivSo32_invFun_mem_inl_inl (M : LieAlgebra.Orthogonal.so' (Fin 3) (Fin 2) ℝ)
    (p q : Fin 2) (a b : Fin 2 ⊕ Fin 2) (ha : a = .inl p) (hb : b = .inl q) :
    ((Matrix.reindex fin2SumFin2EquivFin4.symm fin2SumFin2EquivFin4.symm
        (sl4OfSo33Mat (pad32To33 M.1)))ᵀ * Matrix.J (Fin 2) ℝ) a b =
      (Matrix.J (Fin 2) ℝ * -(Matrix.reindex fin2SumFin2EquivFin4.symm fin2SumFin2EquivFin4.symm
        (sl4OfSo33Mat (pad32To33 M.1)))) a b := by
  subst ha; subst hb
  have hM := M.2
  unfold LieAlgebra.Orthogonal.so' at hM
  rw [mem_skewAdjointMatricesLieSubalgebra,
    mem_skewAdjointMatricesSubmodule, Matrix.IsSkewAdjoint, Matrix.IsAdjointPair] at hM
  have hsym : ∀ a b : Fin 3 ⊕ Fin 2,
      M.1 b a * (LieAlgebra.Orthogonal.indefiniteDiagonal (Fin 3) (Fin 2) ℝ) b b +
        (LieAlgebra.Orthogonal.indefiniteDiagonal (Fin 3) (Fin 2) ℝ) a a * M.1 a b = 0 :=
    fun a b => by
      simpa [LieAlgebra.Orthogonal.indefiniteDiagonal, Matrix.mul_diagonal,
        Matrix.diagonal_mul, Matrix.diagonal_apply_eq, eq_neg_iff_add_eq_zero] using
        congrFun (congrFun hM a) b
  have hp00 := hsym (.inl 0) (.inl 0); have hp11 := hsym (.inl 1) (.inl 1); have hp22 := hsym (.inl 2) (.inl 2)
  have hm00 := hsym (.inr 0) (.inr 0); have hm11 := hsym (.inr 1) (.inr 1)
  have hp01 := hsym (.inl 0) (.inl 1); have hp02 := hsym (.inl 0) (.inl 2); have hp12 := hsym (.inl 1) (.inl 2)
  have hm01 := hsym (.inr 0) (.inr 1)
  have hpm00 := hsym (.inl 0) (.inr 0); have hpm01 := hsym (.inl 0) (.inr 1)
  have hpm10 := hsym (.inl 1) (.inr 0); have hpm11 := hsym (.inl 1) (.inr 1)
  have hpm20 := hsym (.inl 2) (.inr 0); have hpm21 := hsym (.inl 2) (.inr 1)
  simp only [LieAlgebra.Orthogonal.indefiniteDiagonal, Matrix.diagonal_apply_eq, Sum.elim_inl,
    Sum.elim_inr] at hp00 hp11 hp22 hm00 hm11 hp01 hp02 hp12 hm01 hpm00 hpm01 hpm10 hpm11 hpm20 hpm21
  have h3 : (3 : Fin 4).val = 3 := rfl
  have h0_3 : (⟨0, by omega⟩ : Fin 3) = 0 := rfl
  have h1_3 : (⟨1, by omega⟩ : Fin 3) = 1 := rfl
  have h2_3 : (⟨2, by omega⟩ : Fin 3) = 2 := rfl
  have h0_2 : (⟨0, by omega⟩ : Fin 2) = 0 := rfl
  have h1_2 : (⟨1, by omega⟩ : Fin 2) = 1 := rfl
  have h0_4 : (⟨0, by omega⟩ : Fin 4) = 0 := rfl
  have h1_4 : (⟨1, by omega⟩ : Fin 4) = 1 := rfl
  have h2_4 : (⟨2, by omega⟩ : Fin 4) = 2 := rfl
  have h3_4 : (⟨3, by omega⟩ : Fin 4) = 3 := rfl
  fin_cases p <;> fin_cases q <;>
    simp only [Matrix.J, Matrix.mul_apply, Fin.sum_univ_add, Fin.sum_univ_two, Matrix.reindex_apply,
      Matrix.submatrix_apply, Equiv.symm_symm, Equiv.coe_fn_mk,
      fin2SumFin2EquivFin4, sl4OfSo33Mat, pad32To33, so33SkewAct, skew4OfVec33, vec33OfSkew4,
      sl4SkewBasis, Matrix.mulVec, dotProduct, Fin.sum_univ_three, Fin.sum_univ_four,
      Fintype.sum_sum_type, Matrix.add_apply, Matrix.sub_apply, Matrix.neg_apply, Matrix.transpose_apply,
      Matrix.single_apply, Matrix.of_apply, Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂,
      Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂, Matrix.zero_apply, Matrix.one_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three,
      Matrix.cons_val_fin_one, Matrix.vecHead, Matrix.vecTail,
      Function.comp_apply, Fin.succ_zero_eq_one, Fin.succ_one_eq_two,
      Sum.elim_inl, Sum.elim_inr, Equiv.symm_apply_apply,
      Equiv.coe_fn_symm_mk, Fin.ext_iff, Fin.val_zero, Fin.val_one, Fin.val_two, h3, Fin.val_mk,
      h0_3, h1_3, h2_3, h0_2, h1_2, h0_4, h1_4, h2_4, h3_4,
      Nat.succ.injEq, Nat.zero_ne_one, Nat.one_ne_zero, ite_true, ite_false, Bool.false_eq_true,
      and_true, true_and, and_false, false_and, not_true_eq_false, not_false_eq_true,
      Fin.isValue, Fin.reduceEq, reduceCtorEq, Sum.inl.injEq, Sum.inr.injEq,
      or_self, true_or, or_true, false_or, or_false, zero_mul, mul_zero,
      zero_add, add_zero, zero_sub, sub_zero, neg_zero, mul_one, one_mul, neg_neg,
      Nat.lt_succ_self, Nat.zero_lt_succ, not_lt_of_ge, Nat.le_refl, Nat.succ_le_succ_iff,
      Nat.zero_le, Nat.sub_self, Nat.add_sub_cancel, dite_true, dite_false] <;> linarith

set_option maxHeartbeats 400000 in
private lemma sp4EquivSo32_invFun_mem_inl_inr (M : LieAlgebra.Orthogonal.so' (Fin 3) (Fin 2) ℝ)
    (p q : Fin 2) (a b : Fin 2 ⊕ Fin 2) (ha : a = .inl p) (hb : b = .inr q) :
    ((Matrix.reindex fin2SumFin2EquivFin4.symm fin2SumFin2EquivFin4.symm
        (sl4OfSo33Mat (pad32To33 M.1)))ᵀ * Matrix.J (Fin 2) ℝ) a b =
      (Matrix.J (Fin 2) ℝ * -(Matrix.reindex fin2SumFin2EquivFin4.symm fin2SumFin2EquivFin4.symm
        (sl4OfSo33Mat (pad32To33 M.1)))) a b := by
  subst ha; subst hb
  have hM := M.2
  unfold LieAlgebra.Orthogonal.so' at hM
  rw [mem_skewAdjointMatricesLieSubalgebra,
    mem_skewAdjointMatricesSubmodule, Matrix.IsSkewAdjoint, Matrix.IsAdjointPair] at hM
  have hsym : ∀ a b : Fin 3 ⊕ Fin 2,
      M.1 b a * (LieAlgebra.Orthogonal.indefiniteDiagonal (Fin 3) (Fin 2) ℝ) b b +
        (LieAlgebra.Orthogonal.indefiniteDiagonal (Fin 3) (Fin 2) ℝ) a a * M.1 a b = 0 :=
    fun a b => by
      simpa [LieAlgebra.Orthogonal.indefiniteDiagonal, Matrix.mul_diagonal,
        Matrix.diagonal_mul, Matrix.diagonal_apply_eq, eq_neg_iff_add_eq_zero] using
        congrFun (congrFun hM a) b
  have hp00 := hsym (.inl 0) (.inl 0); have hp11 := hsym (.inl 1) (.inl 1); have hp22 := hsym (.inl 2) (.inl 2)
  have hm00 := hsym (.inr 0) (.inr 0); have hm11 := hsym (.inr 1) (.inr 1)
  have hp01 := hsym (.inl 0) (.inl 1); have hp02 := hsym (.inl 0) (.inl 2); have hp12 := hsym (.inl 1) (.inl 2)
  have hm01 := hsym (.inr 0) (.inr 1)
  have hpm00 := hsym (.inl 0) (.inr 0); have hpm01 := hsym (.inl 0) (.inr 1)
  have hpm10 := hsym (.inl 1) (.inr 0); have hpm11 := hsym (.inl 1) (.inr 1)
  have hpm20 := hsym (.inl 2) (.inr 0); have hpm21 := hsym (.inl 2) (.inr 1)
  simp only [LieAlgebra.Orthogonal.indefiniteDiagonal, Matrix.diagonal_apply_eq, Sum.elim_inl,
    Sum.elim_inr] at hp00 hp11 hp22 hm00 hm11 hp01 hp02 hp12 hm01 hpm00 hpm01 hpm10 hpm11 hpm20 hpm21
  have h3 : (3 : Fin 4).val = 3 := rfl
  have h0_3 : (⟨0, by omega⟩ : Fin 3) = 0 := rfl
  have h1_3 : (⟨1, by omega⟩ : Fin 3) = 1 := rfl
  have h2_3 : (⟨2, by omega⟩ : Fin 3) = 2 := rfl
  have h0_2 : (⟨0, by omega⟩ : Fin 2) = 0 := rfl
  have h1_2 : (⟨1, by omega⟩ : Fin 2) = 1 := rfl
  have h0_4 : (⟨0, by omega⟩ : Fin 4) = 0 := rfl
  have h1_4 : (⟨1, by omega⟩ : Fin 4) = 1 := rfl
  have h2_4 : (⟨2, by omega⟩ : Fin 4) = 2 := rfl
  have h3_4 : (⟨3, by omega⟩ : Fin 4) = 3 := rfl
  fin_cases p <;> fin_cases q <;>
    simp only [Matrix.J, Matrix.mul_apply, Fin.sum_univ_add, Fin.sum_univ_two, Matrix.reindex_apply,
      Matrix.submatrix_apply, Equiv.symm_symm, Equiv.coe_fn_mk,
      fin2SumFin2EquivFin4, sl4OfSo33Mat, pad32To33, so33SkewAct, skew4OfVec33, vec33OfSkew4,
      sl4SkewBasis, Matrix.mulVec, dotProduct, Fin.sum_univ_three, Fin.sum_univ_four,
      Fintype.sum_sum_type, Matrix.add_apply, Matrix.sub_apply, Matrix.neg_apply, Matrix.transpose_apply,
      Matrix.single_apply, Matrix.of_apply, Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂,
      Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂, Matrix.zero_apply, Matrix.one_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three,
      Matrix.cons_val_fin_one, Matrix.vecHead, Matrix.vecTail,
      Function.comp_apply, Fin.succ_zero_eq_one, Fin.succ_one_eq_two,
      Sum.elim_inl, Sum.elim_inr, Equiv.symm_apply_apply,
      Equiv.coe_fn_symm_mk, Fin.ext_iff, Fin.val_zero, Fin.val_one, Fin.val_two, h3, Fin.val_mk,
      h0_3, h1_3, h2_3, h0_2, h1_2, h0_4, h1_4, h2_4, h3_4,
      Nat.succ.injEq, Nat.zero_ne_one, Nat.one_ne_zero, ite_true, ite_false, Bool.false_eq_true,
      and_true, true_and, and_false, false_and, not_true_eq_false, not_false_eq_true,
      Fin.isValue, Fin.reduceEq, reduceCtorEq, Sum.inl.injEq, Sum.inr.injEq,
      or_self, true_or, or_true, false_or, or_false, zero_mul, mul_zero,
      zero_add, add_zero, zero_sub, sub_zero, neg_zero, mul_one, one_mul, neg_neg,
      Nat.lt_succ_self, Nat.zero_lt_succ, not_lt_of_ge, Nat.le_refl, Nat.succ_le_succ_iff,
      Nat.zero_le, Nat.sub_self, Nat.add_sub_cancel, dite_true, dite_false] <;> linarith

set_option maxHeartbeats 400000 in
private lemma sp4EquivSo32_invFun_mem_inr_inl (M : LieAlgebra.Orthogonal.so' (Fin 3) (Fin 2) ℝ)
    (p q : Fin 2) (a b : Fin 2 ⊕ Fin 2) (ha : a = .inr p) (hb : b = .inl q) :
    ((Matrix.reindex fin2SumFin2EquivFin4.symm fin2SumFin2EquivFin4.symm
        (sl4OfSo33Mat (pad32To33 M.1)))ᵀ * Matrix.J (Fin 2) ℝ) a b =
      (Matrix.J (Fin 2) ℝ * -(Matrix.reindex fin2SumFin2EquivFin4.symm fin2SumFin2EquivFin4.symm
        (sl4OfSo33Mat (pad32To33 M.1)))) a b := by
  subst ha; subst hb
  have hM := M.2
  unfold LieAlgebra.Orthogonal.so' at hM
  rw [mem_skewAdjointMatricesLieSubalgebra,
    mem_skewAdjointMatricesSubmodule, Matrix.IsSkewAdjoint, Matrix.IsAdjointPair] at hM
  have hsym : ∀ a b : Fin 3 ⊕ Fin 2,
      M.1 b a * (LieAlgebra.Orthogonal.indefiniteDiagonal (Fin 3) (Fin 2) ℝ) b b +
        (LieAlgebra.Orthogonal.indefiniteDiagonal (Fin 3) (Fin 2) ℝ) a a * M.1 a b = 0 :=
    fun a b => by
      simpa [LieAlgebra.Orthogonal.indefiniteDiagonal, Matrix.mul_diagonal,
        Matrix.diagonal_mul, Matrix.diagonal_apply_eq, eq_neg_iff_add_eq_zero] using
        congrFun (congrFun hM a) b
  have hp00 := hsym (.inl 0) (.inl 0); have hp11 := hsym (.inl 1) (.inl 1); have hp22 := hsym (.inl 2) (.inl 2)
  have hm00 := hsym (.inr 0) (.inr 0); have hm11 := hsym (.inr 1) (.inr 1)
  have hp01 := hsym (.inl 0) (.inl 1); have hp02 := hsym (.inl 0) (.inl 2); have hp12 := hsym (.inl 1) (.inl 2)
  have hm01 := hsym (.inr 0) (.inr 1)
  have hpm00 := hsym (.inl 0) (.inr 0); have hpm01 := hsym (.inl 0) (.inr 1)
  have hpm10 := hsym (.inl 1) (.inr 0); have hpm11 := hsym (.inl 1) (.inr 1)
  have hpm20 := hsym (.inl 2) (.inr 0); have hpm21 := hsym (.inl 2) (.inr 1)
  simp only [LieAlgebra.Orthogonal.indefiniteDiagonal, Matrix.diagonal_apply_eq, Sum.elim_inl,
    Sum.elim_inr] at hp00 hp11 hp22 hm00 hm11 hp01 hp02 hp12 hm01 hpm00 hpm01 hpm10 hpm11 hpm20 hpm21
  have h3 : (3 : Fin 4).val = 3 := rfl
  have h0_3 : (⟨0, by omega⟩ : Fin 3) = 0 := rfl
  have h1_3 : (⟨1, by omega⟩ : Fin 3) = 1 := rfl
  have h2_3 : (⟨2, by omega⟩ : Fin 3) = 2 := rfl
  have h0_2 : (⟨0, by omega⟩ : Fin 2) = 0 := rfl
  have h1_2 : (⟨1, by omega⟩ : Fin 2) = 1 := rfl
  have h0_4 : (⟨0, by omega⟩ : Fin 4) = 0 := rfl
  have h1_4 : (⟨1, by omega⟩ : Fin 4) = 1 := rfl
  have h2_4 : (⟨2, by omega⟩ : Fin 4) = 2 := rfl
  have h3_4 : (⟨3, by omega⟩ : Fin 4) = 3 := rfl
  fin_cases p <;> fin_cases q <;>
    simp only [Matrix.J, Matrix.mul_apply, Fin.sum_univ_add, Fin.sum_univ_two, Matrix.reindex_apply,
      Matrix.submatrix_apply, Equiv.symm_symm, Equiv.coe_fn_mk,
      fin2SumFin2EquivFin4, sl4OfSo33Mat, pad32To33, so33SkewAct, skew4OfVec33, vec33OfSkew4,
      sl4SkewBasis, Matrix.mulVec, dotProduct, Fin.sum_univ_three, Fin.sum_univ_four,
      Fintype.sum_sum_type, Matrix.add_apply, Matrix.sub_apply, Matrix.neg_apply, Matrix.transpose_apply,
      Matrix.single_apply, Matrix.of_apply, Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂,
      Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂, Matrix.zero_apply, Matrix.one_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three,
      Matrix.cons_val_fin_one, Matrix.vecHead, Matrix.vecTail,
      Function.comp_apply, Fin.succ_zero_eq_one, Fin.succ_one_eq_two,
      Sum.elim_inl, Sum.elim_inr, Equiv.symm_apply_apply,
      Equiv.coe_fn_symm_mk, Fin.ext_iff, Fin.val_zero, Fin.val_one, Fin.val_two, h3, Fin.val_mk,
      h0_3, h1_3, h2_3, h0_2, h1_2, h0_4, h1_4, h2_4, h3_4,
      Nat.succ.injEq, Nat.zero_ne_one, Nat.one_ne_zero, ite_true, ite_false, Bool.false_eq_true,
      and_true, true_and, and_false, false_and, not_true_eq_false, not_false_eq_true,
      Fin.isValue, Fin.reduceEq, reduceCtorEq, Sum.inl.injEq, Sum.inr.injEq,
      or_self, true_or, or_true, false_or, or_false, zero_mul, mul_zero,
      zero_add, add_zero, zero_sub, sub_zero, neg_zero, mul_one, one_mul, neg_neg,
      Nat.lt_succ_self, Nat.zero_lt_succ, not_lt_of_ge, Nat.le_refl, Nat.succ_le_succ_iff,
      Nat.zero_le, Nat.sub_self, Nat.add_sub_cancel, dite_true, dite_false] <;> linarith

set_option maxHeartbeats 400000 in
private lemma sp4EquivSo32_invFun_mem_inr_inr (M : LieAlgebra.Orthogonal.so' (Fin 3) (Fin 2) ℝ)
    (p q : Fin 2) (a b : Fin 2 ⊕ Fin 2) (ha : a = .inr p) (hb : b = .inr q) :
    ((Matrix.reindex fin2SumFin2EquivFin4.symm fin2SumFin2EquivFin4.symm
        (sl4OfSo33Mat (pad32To33 M.1)))ᵀ * Matrix.J (Fin 2) ℝ) a b =
      (Matrix.J (Fin 2) ℝ * -(Matrix.reindex fin2SumFin2EquivFin4.symm fin2SumFin2EquivFin4.symm
        (sl4OfSo33Mat (pad32To33 M.1)))) a b := by
  subst ha; subst hb
  have hM := M.2
  unfold LieAlgebra.Orthogonal.so' at hM
  rw [mem_skewAdjointMatricesLieSubalgebra,
    mem_skewAdjointMatricesSubmodule, Matrix.IsSkewAdjoint, Matrix.IsAdjointPair] at hM
  have hsym : ∀ a b : Fin 3 ⊕ Fin 2,
      M.1 b a * (LieAlgebra.Orthogonal.indefiniteDiagonal (Fin 3) (Fin 2) ℝ) b b +
        (LieAlgebra.Orthogonal.indefiniteDiagonal (Fin 3) (Fin 2) ℝ) a a * M.1 a b = 0 :=
    fun a b => by
      simpa [LieAlgebra.Orthogonal.indefiniteDiagonal, Matrix.mul_diagonal,
        Matrix.diagonal_mul, Matrix.diagonal_apply_eq, eq_neg_iff_add_eq_zero] using
        congrFun (congrFun hM a) b
  have hp00 := hsym (.inl 0) (.inl 0); have hp11 := hsym (.inl 1) (.inl 1); have hp22 := hsym (.inl 2) (.inl 2)
  have hm00 := hsym (.inr 0) (.inr 0); have hm11 := hsym (.inr 1) (.inr 1)
  have hp01 := hsym (.inl 0) (.inl 1); have hp02 := hsym (.inl 0) (.inl 2); have hp12 := hsym (.inl 1) (.inl 2)
  have hm01 := hsym (.inr 0) (.inr 1)
  have hpm00 := hsym (.inl 0) (.inr 0); have hpm01 := hsym (.inl 0) (.inr 1)
  have hpm10 := hsym (.inl 1) (.inr 0); have hpm11 := hsym (.inl 1) (.inr 1)
  have hpm20 := hsym (.inl 2) (.inr 0); have hpm21 := hsym (.inl 2) (.inr 1)
  simp only [LieAlgebra.Orthogonal.indefiniteDiagonal, Matrix.diagonal_apply_eq, Sum.elim_inl,
    Sum.elim_inr] at hp00 hp11 hp22 hm00 hm11 hp01 hp02 hp12 hm01 hpm00 hpm01 hpm10 hpm11 hpm20 hpm21
  have h3 : (3 : Fin 4).val = 3 := rfl
  have h0_3 : (⟨0, by omega⟩ : Fin 3) = 0 := rfl
  have h1_3 : (⟨1, by omega⟩ : Fin 3) = 1 := rfl
  have h2_3 : (⟨2, by omega⟩ : Fin 3) = 2 := rfl
  have h0_2 : (⟨0, by omega⟩ : Fin 2) = 0 := rfl
  have h1_2 : (⟨1, by omega⟩ : Fin 2) = 1 := rfl
  have h0_4 : (⟨0, by omega⟩ : Fin 4) = 0 := rfl
  have h1_4 : (⟨1, by omega⟩ : Fin 4) = 1 := rfl
  have h2_4 : (⟨2, by omega⟩ : Fin 4) = 2 := rfl
  have h3_4 : (⟨3, by omega⟩ : Fin 4) = 3 := rfl
  fin_cases p <;> fin_cases q <;>
    simp only [Matrix.J, Matrix.mul_apply, Fin.sum_univ_add, Fin.sum_univ_two, Matrix.reindex_apply,
      Matrix.submatrix_apply, Equiv.symm_symm, Equiv.coe_fn_mk,
      fin2SumFin2EquivFin4, sl4OfSo33Mat, pad32To33, so33SkewAct, skew4OfVec33, vec33OfSkew4,
      sl4SkewBasis, Matrix.mulVec, dotProduct, Fin.sum_univ_three, Fin.sum_univ_four,
      Fintype.sum_sum_type, Matrix.add_apply, Matrix.sub_apply, Matrix.neg_apply, Matrix.transpose_apply,
      Matrix.single_apply, Matrix.of_apply, Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂,
      Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂, Matrix.zero_apply, Matrix.one_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three,
      Matrix.cons_val_fin_one, Matrix.vecHead, Matrix.vecTail,
      Function.comp_apply, Fin.succ_zero_eq_one, Fin.succ_one_eq_two,
      Sum.elim_inl, Sum.elim_inr, Equiv.symm_apply_apply,
      Equiv.coe_fn_symm_mk, Fin.ext_iff, Fin.val_zero, Fin.val_one, Fin.val_two, h3, Fin.val_mk,
      h0_3, h1_3, h2_3, h0_2, h1_2, h0_4, h1_4, h2_4, h3_4,
      Nat.succ.injEq, Nat.zero_ne_one, Nat.one_ne_zero, ite_true, ite_false, Bool.false_eq_true,
      and_true, true_and, and_false, false_and, not_true_eq_false, not_false_eq_true,
      Fin.isValue, Fin.reduceEq, reduceCtorEq, Sum.inl.injEq, Sum.inr.injEq,
      or_self, true_or, or_true, false_or, or_false, zero_mul, mul_zero,
      zero_add, add_zero, zero_sub, sub_zero, neg_zero, mul_one, one_mul, neg_neg,
      Nat.lt_succ_self, Nat.zero_lt_succ, not_lt_of_ge, Nat.le_refl, Nat.succ_le_succ_iff,
      Nat.zero_le, Nat.sub_self, Nat.add_sub_cancel, dite_true, dite_false] <;> linarith

private lemma sp4EquivSo32_invFun_mem (M : LieAlgebra.Orthogonal.so' (Fin 3) (Fin 2) ℝ) :
    Matrix.reindex fin2SumFin2EquivFin4.symm fin2SumFin2EquivFin4.symm
        (sl4OfSo33Mat (pad32To33 M.1)) ∈
      LieAlgebra.Symplectic.sp (Fin 2) ℝ := by
  rw [LieAlgebra.Symplectic.sp, mem_skewAdjointMatricesLieSubalgebra,
    mem_skewAdjointMatricesSubmodule, Matrix.IsSkewAdjoint, Matrix.IsAdjointPair]
  ext p q
  rcases p with p | p <;> rcases q with q | q
  · exact sp4EquivSo32_invFun_mem_inl_inl M p q (.inl p) (.inl q) rfl rfl
  · exact sp4EquivSo32_invFun_mem_inl_inr M p q (.inl p) (.inr q) rfl rfl
  · exact sp4EquivSo32_invFun_mem_inr_inl M p q (.inr p) (.inl q) rfl rfl
  · exact sp4EquivSo32_invFun_mem_inr_inr M p q (.inr p) (.inr q) rfl rfl

private lemma sp4EquivSo32_pad_mem (M : LieAlgebra.Orthogonal.so' (Fin 3) (Fin 2) ℝ) :
    pad32To33 M.1 ∈ LieAlgebra.Orthogonal.so' (Fin 3) (Fin 3) ℝ := by
  have hM := M.2
  unfold LieAlgebra.Orthogonal.so' at hM ⊢
  rw [mem_skewAdjointMatricesLieSubalgebra,
    mem_skewAdjointMatricesSubmodule, Matrix.IsSkewAdjoint, Matrix.IsAdjointPair] at hM ⊢
  have hsub : ∀ p q : Fin 3 ⊕ Fin 2,
      M.1 q p * (LieAlgebra.Orthogonal.indefiniteDiagonal (Fin 3) (Fin 2) ℝ) q q =
        (LieAlgebra.Orthogonal.indefiniteDiagonal (Fin 3) (Fin 2) ℝ) p p * (-M.1 p q) :=
    fun p q => by
      simpa [LieAlgebra.Orthogonal.indefiniteDiagonal, Matrix.mul_diagonal,
        Matrix.diagonal_mul, Matrix.diagonal_apply_eq] using
        congrFun (congrFun hM p) q
  simp only [LieAlgebra.Orthogonal.indefiniteDiagonal, Matrix.diagonal_apply_eq,
    Sum.elim_inl, Sum.elim_inr] at hsub
  ext a b
  simp only [LieAlgebra.Orthogonal.indefiniteDiagonal, Matrix.mul_diagonal,
    Matrix.diagonal_mul, Matrix.diagonal_apply_eq, Matrix.transpose_apply, Matrix.neg_apply]
  rcases a with a | a
  · rcases b with b | b
    · simpa [pad32To33] using hsub (.inl a) (.inl b)
    · fin_cases b
      · simpa [pad32To33] using hsub (.inl a) (.inr 0)
      · simp [pad32To33]
      · simpa [pad32To33] using hsub (.inl a) (.inr 1)
  · fin_cases a
    · rcases b with b | b
      · simpa [pad32To33] using hsub (.inr 0) (.inl b)
      · fin_cases b
        · simpa [pad32To33] using hsub (.inr 0) (.inr 0)
        · simp [pad32To33]
        · simpa [pad32To33] using hsub (.inr 0) (.inr 1)
    · rcases b with b | b
      · simp [pad32To33]
      · fin_cases b <;> simp [pad32To33]
    · rcases b with b | b
      · simpa [pad32To33] using hsub (.inr 1) (.inl b)
      · fin_cases b
        · simpa [pad32To33] using hsub (.inr 1) (.inr 0)
        · simp [pad32To33]
        · simpa [pad32To33] using hsub (.inr 1) (.inr 1)

private lemma sp4EquivSo32_toFun_mem (X : LieAlgebra.Symplectic.sp (Fin 2) ℝ) :
    let X4 := Matrix.reindex fin2SumFin2EquivFin4 fin2SumFin2EquivFin4 X.1
    restrict33To32 (sl4ToSo33Mat X4) ∈ LieAlgebra.Orthogonal.so' (Fin 3) (Fin 2) ℝ := by
  intro X4
  have hmem := sl4ToSo33Mat_mem ⟨X4, sp4_mem_sl4 X⟩
  rw [LieAlgebra.Orthogonal.so', mem_skewAdjointMatricesLieSubalgebra,
    mem_skewAdjointMatricesSubmodule, Matrix.IsSkewAdjoint, Matrix.IsAdjointPair] at hmem ⊢
  have hk := (sp4_kills_e_inr1 X).2
  ext a b
  have h1 := congrFun (congrFun hmem (Sum.map id fin2CastFin3 a)) (Sum.map id fin2CastFin3 b)
  rcases a with a | a <;> rcases b with b | b <;> fin_cases a <;> fin_cases b <;>
    simp [restrict33To32, fin2CastFin3, LieAlgebra.Orthogonal.indefiniteDiagonal,
      Matrix.mul_apply, Fin.sum_univ_add, Fin.sum_univ_three, Fin.sum_univ_two] at h1 ⊢ <;>
    linarith [hk (.inl 0), hk (.inl 1), hk (.inl 2), hk (.inr 0), hk (.inr 1), hk (.inr 2)]

private lemma sl4ToSo33Mat_add (X Y : Matrix (Fin 4) (Fin 4) ℝ) :
    sl4ToSo33Mat (X + Y) = sl4ToSo33Mat X + sl4ToSo33Mat Y := by
  ext a b
  change vec33OfSkew4LM ((X + Y) * skew4OfVec33 (Pi.single b 1) +
      skew4OfVec33 (Pi.single b 1) * (X + Y)ᵀ) a =
    vec33OfSkew4LM (X * skew4OfVec33 (Pi.single b 1) +
      skew4OfVec33 (Pi.single b 1) * Xᵀ) a +
    vec33OfSkew4LM (Y * skew4OfVec33 (Pi.single b 1) +
      skew4OfVec33 (Pi.single b 1) * Yᵀ) a
  have h : (X + Y) * skew4OfVec33 (Pi.single b 1) +
      skew4OfVec33 (Pi.single b 1) * (X + Y)ᵀ =
      (X * skew4OfVec33 (Pi.single b 1) + skew4OfVec33 (Pi.single b 1) * Xᵀ) +
      (Y * skew4OfVec33 (Pi.single b 1) + skew4OfVec33 (Pi.single b 1) * Yᵀ) := by
    rw [Matrix.add_mul, Matrix.transpose_add, Matrix.mul_add]; abel
  rw [h, map_add, Pi.add_apply]

private lemma sl4ToSo33Mat_smul (c : ℝ) (X : Matrix (Fin 4) (Fin 4) ℝ) :
    sl4ToSo33Mat (c • X) = c • sl4ToSo33Mat X := by
  ext a b
  change vec33OfSkew4LM ((c • X) * skew4OfVec33 (Pi.single b 1) +
      skew4OfVec33 (Pi.single b 1) * (c • X)ᵀ) a =
    c * vec33OfSkew4LM (X * skew4OfVec33 (Pi.single b 1) +
      skew4OfVec33 (Pi.single b 1) * Xᵀ) a
  have h : (c • X) * skew4OfVec33 (Pi.single b 1) +
      skew4OfVec33 (Pi.single b 1) * (c • X)ᵀ =
      c • (X * skew4OfVec33 (Pi.single b 1) + skew4OfVec33 (Pi.single b 1) * Xᵀ) := by
    rw [Matrix.smul_mul, Matrix.transpose_smul, Matrix.mul_smul, smul_add]
  rw [h, map_smul, Pi.smul_apply, smul_eq_mul]

private lemma sp4EquivSo32_map_add (X Y : LieAlgebra.Symplectic.sp (Fin 2) ℝ) :
    restrict33To32 (sl4ToSo33Mat (Matrix.reindex fin2SumFin2EquivFin4 fin2SumFin2EquivFin4 (X.1 + Y.1))) =
      restrict33To32 (sl4ToSo33Mat (Matrix.reindex fin2SumFin2EquivFin4 fin2SumFin2EquivFin4 X.1)) +
      restrict33To32 (sl4ToSo33Mat (Matrix.reindex fin2SumFin2EquivFin4 fin2SumFin2EquivFin4 Y.1)) := by
  rw [show Matrix.reindex fin2SumFin2EquivFin4 fin2SumFin2EquivFin4 (X.1 + Y.1) =
      Matrix.reindex fin2SumFin2EquivFin4 fin2SumFin2EquivFin4 X.1 +
      Matrix.reindex fin2SumFin2EquivFin4 fin2SumFin2EquivFin4 Y.1 from by ext i j; rfl]
  rw [sl4ToSo33Mat_add]
  ext a b; rcases a with a | a <;> rcases b with b | b <;> rfl

private lemma sp4EquivSo32_map_smul (c : ℝ) (X : LieAlgebra.Symplectic.sp (Fin 2) ℝ) :
    restrict33To32 (sl4ToSo33Mat (Matrix.reindex fin2SumFin2EquivFin4 fin2SumFin2EquivFin4 (c • X.1))) =
      c • restrict33To32 (sl4ToSo33Mat (Matrix.reindex fin2SumFin2EquivFin4 fin2SumFin2EquivFin4 X.1)) := by
  rw [show Matrix.reindex fin2SumFin2EquivFin4 fin2SumFin2EquivFin4 (c • X.1) =
      c • Matrix.reindex fin2SumFin2EquivFin4 fin2SumFin2EquivFin4 X.1 from by ext i j; rfl]
  rw [sl4ToSo33Mat_smul]
  ext a b; rcases a with a | a <;> rcases b with b | b <;> rfl

private lemma sp4EquivSo32_map_lie (X Y : LieAlgebra.Symplectic.sp (Fin 2) ℝ) :
    restrict33To32 (sl4ToSo33Mat (Matrix.reindex fin2SumFin2EquivFin4 fin2SumFin2EquivFin4 (X.1 * Y.1 - Y.1 * X.1))) =
      restrict33To32 (sl4ToSo33Mat (Matrix.reindex fin2SumFin2EquivFin4 fin2SumFin2EquivFin4 X.1)) *
        restrict33To32 (sl4ToSo33Mat (Matrix.reindex fin2SumFin2EquivFin4 fin2SumFin2EquivFin4 Y.1)) -
      restrict33To32 (sl4ToSo33Mat (Matrix.reindex fin2SumFin2EquivFin4 fin2SumFin2EquivFin4 Y.1)) *
        restrict33To32 (sl4ToSo33Mat (Matrix.reindex fin2SumFin2EquivFin4 fin2SumFin2EquivFin4 X.1)) := by
  let X4 := Matrix.reindex fin2SumFin2EquivFin4 fin2SumFin2EquivFin4 X.1
  let Y4 := Matrix.reindex fin2SumFin2EquivFin4 fin2SumFin2EquivFin4 Y.1
  have hre : Matrix.reindex fin2SumFin2EquivFin4 fin2SumFin2EquivFin4 (X.1 * Y.1 - Y.1 * X.1) =
      X4 * Y4 - Y4 * X4 := by
    ext i j
    simp [X4, Y4, Matrix.reindex_apply, Matrix.sub_apply, Matrix.mul_apply,
      Equiv.sum_comp fin2SumFin2EquivFin4.symm]
  have hkX1 := (sp4_kills_e_inr1 X).1
  have hkX2 := (sp4_kills_e_inr1 X).2
  have hkY1 := (sp4_kills_e_inr1 Y).1
  have hkY2 := (sp4_kills_e_inr1 Y).2
  have hbr := sl4ToSo33Mat_bracket X4 Y4
  simp only [Matrix.reindex_apply] at hkX1 hkX2 hkY1 hkY2
  ext a b
  have h1 := congrFun (congrFun hbr (Sum.map id fin2CastFin3 a)) (Sum.map id fin2CastFin3 b)
  rw [← hre] at h1
  rcases a with a | a <;> rcases b with b | b <;> fin_cases a <;> fin_cases b <;>
    simp [restrict33To32, fin2CastFin3, LieSubalgebra.coe_bracket, Ring.lie_def,
      Matrix.mul_apply, Fintype.sum_sum_type, Fin.sum_univ_three, Fin.sum_univ_two,
      Matrix.reindex_apply, X4, Y4] at h1 ⊢ <;>
    simp only [hkX1, hkX2, hkY1, hkY2, zero_mul, mul_zero, add_zero, zero_add, sub_zero, zero_sub] at h1 <;>
    linarith

private lemma sp4EquivSo32_left_inv (X : LieAlgebra.Symplectic.sp (Fin 2) ℝ) :
    Matrix.reindex fin2SumFin2EquivFin4.symm fin2SumFin2EquivFin4.symm
      (sl4OfSo33Mat (pad32To33 (restrict33To32 (sl4ToSo33Mat
        (Matrix.reindex fin2SumFin2EquivFin4 fin2SumFin2EquivFin4 X.1))))) = X.1 := by
  let X4 := Matrix.reindex fin2SumFin2EquivFin4 fin2SumFin2EquivFin4 X.1
  have hk1 := (sp4_kills_e_inr1 X).1
  have hk2 := (sp4_kills_e_inr1 X).2
  simp only [Matrix.reindex_apply] at hk1 hk2
  have hpad : pad32To33 (restrict33To32 (sl4ToSo33Mat X4)) = sl4ToSo33Mat X4 := by
    ext a b
    rcases a with a | a <;> rcases b with b | b <;> fin_cases a <;> fin_cases b <;>
      simp [pad32To33, restrict33To32, fin2CastFin3, X4, Matrix.reindex_apply, hk1, hk2]
  ext p q
  have hrec := congrFun (congrFun (sl4OfSo33Mat_sl4ToSo33Mat ⟨X4, sp4_mem_sl4 X⟩)
    (fin2SumFin2EquivFin4 p)) (fin2SumFin2EquivFin4 q)
  change sl4OfSo33Mat (pad32To33 (restrict33To32 (sl4ToSo33Mat X4)))
    (fin2SumFin2EquivFin4 p) (fin2SumFin2EquivFin4 q) = X.1 p q
  rw [hpad]
  simpa [X4, Matrix.reindex_apply] using hrec

private lemma sp4EquivSo32_right_inv (M : LieAlgebra.Orthogonal.so' (Fin 3) (Fin 2) ℝ) :
    restrict33To32 (sl4ToSo33Mat (Matrix.reindex fin2SumFin2EquivFin4 fin2SumFin2EquivFin4
      (Matrix.reindex fin2SumFin2EquivFin4.symm fin2SumFin2EquivFin4.symm
        (sl4OfSo33Mat (pad32To33 M.1))))) = M.1 := by
  have hrec := sl4ToSo33Mat_sl4OfSo33Mat (sp4EquivSo32_pad_mem M)
  ext a b
  have hreindex : Matrix.reindex fin2SumFin2EquivFin4 fin2SumFin2EquivFin4
      (Matrix.reindex fin2SumFin2EquivFin4.symm fin2SumFin2EquivFin4.symm
        (sl4OfSo33Mat (pad32To33 M.1))) = sl4OfSo33Mat (pad32To33 M.1) := by
    ext i j; simp [Matrix.reindex_apply]
  change restrict33To32 (sl4ToSo33Mat (Matrix.reindex fin2SumFin2EquivFin4 fin2SumFin2EquivFin4
      (Matrix.reindex fin2SumFin2EquivFin4.symm fin2SumFin2EquivFin4.symm
        (sl4OfSo33Mat (pad32To33 M.1))))) a b = M.1 a b
  rw [hreindex]
  change restrict33To32 (sl4ToSo33Mat (sl4OfSo33Mat (pad32To33 M.1))) a b = M.1 a b
  rw [hrec]
  rcases a with a | a <;> rcases b with b | b <;> fin_cases a <;> fin_cases b <;> rfl

/-- Explicit Lie algebra isomorphism `sp (Fin 2) ℝ ≃ₗ⁅ℝ⁆ so' (Fin 3) (Fin 2) ℝ` (`sp(4,ℝ) ≅ so(3,2)`). -/
noncomputable def sp4EquivSo32 :
    LieAlgebra.Symplectic.sp (Fin 2) ℝ ≃ₗ⁅ℝ⁆
      LieAlgebra.Orthogonal.so' (Fin 3) (Fin 2) ℝ where
  toFun X :=
    let X4 := Matrix.reindex fin2SumFin2EquivFin4 fin2SumFin2EquivFin4 X.1
    ⟨restrict33To32 (sl4ToSo33Mat X4), sp4EquivSo32_toFun_mem X⟩
  invFun M :=
    ⟨Matrix.reindex fin2SumFin2EquivFin4.symm fin2SumFin2EquivFin4.symm (sl4OfSo33Mat (pad32To33 M.1)),
      sp4EquivSo32_invFun_mem M⟩
  map_add' X Y := Subtype.ext (sp4EquivSo32_map_add X Y)
  map_smul' c X := Subtype.ext (sp4EquivSo32_map_smul c X)
  map_lie' {X Y} := Subtype.ext (sp4EquivSo32_map_lie X Y)
  left_inv X := Subtype.ext (sp4EquivSo32_left_inv X)
  right_inv M := Subtype.ext (sp4EquivSo32_right_inv M)

/-! ### `e₈(8) = so(8, 8) ⊕ 128_s` Connecting `Cl11SplitTowerMatrixEquiv`, `MagicSquareTitsBracket`,
### `SplitTitsE8MixedBracketClosure`, and `E8ExceptionalLieAlgebraTriality` -/

section E8SplitSpin128

open InfoGeometry.Clifford.Cl11SplitTowerMatrixEquiv
open InfoGeometry.CliffordTower
open InfoGeometry.Algebra.MagicSquareTitsBracket
open InfoGeometry.Canonical.SplitTitsE8MixedBracketClosure

private def splitChiralityMat (n : ℕ) : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℝ :=
  Matrix.diagonal fun i => if i.1 % 2 = 0 then 1 else -1

private noncomputable def majoranaProj (n : ℕ) (σ : ℝ) : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℝ :=
  (1 / 2 : ℝ) • (1 + σ • splitChiralityMat n)

private def chiralSpinorDim (n : ℕ) : ℕ := 2 ^ (n - 1)

private theorem majoranaProj_laws (n : ℕ) :
    majoranaProj n 1 * majoranaProj n 1 = majoranaProj n 1 := by
  have hsq : splitChiralityMat n * splitChiralityMat n = 1 := by
    ext i j
    simp only [splitChiralityMat, Matrix.mul_apply, Matrix.diagonal_apply, Matrix.one_apply]
    by_cases hij : i = j
    · subst hij
      rw [Finset.sum_eq_single i (fun k _ hk => by simp [hk])
        (fun hi => absurd (Finset.mem_univ i) hi)]
      simp only [ite_true]
      split_ifs <;> norm_num
    · simp only [hij, ite_false]
      rw [Finset.sum_eq_zero]
      intro k _
      by_cases hik : i = k
      · subst hik; simp [hij]
      · simp [hik]
  unfold majoranaProj
  rw [one_smul]
  calc ((1 / 2 : ℝ) • (1 + splitChiralityMat n)) * ((1 / 2 : ℝ) • (1 + splitChiralityMat n))
      = (1 / 4 : ℝ) • ((1 + splitChiralityMat n) * (1 + splitChiralityMat n)) := by
          rw [Algebra.smul_mul_assoc, Algebra.mul_smul_comm, smul_smul]; norm_num
    _ = (1 / 4 : ℝ) • (1 + splitChiralityMat n + splitChiralityMat n +
          splitChiralityMat n * splitChiralityMat n) := by
          congr 1; noncomm_ring
    _ = (1 / 4 : ℝ) • ((2 : ℝ) • (1 + splitChiralityMat n)) := by
          rw [hsq, two_smul]; congr 1; abel
    _ = (1 / 2 : ℝ) • (1 + splitChiralityMat n) := by
          rw [smul_smul]; norm_num

private theorem majoranaProj_pos_trace (n : ℕ) (hn : 1 ≤ n) :
    (majoranaProj n 1).trace = (chiralSpinorDim n : ℝ) := by
  have hpow : 2 ^ n = 2 * 2 ^ (n - 1) := by
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
    simp [pow_succ, Nat.mul_comm]
  have htr_chi : (splitChiralityMat n).trace = 0 := by
    unfold splitChiralityMat
    rw [Matrix.trace_diagonal]
    have hev : (∑ i : Fin (2 ^ n), if i.1 % 2 = 0 then (1 : ℝ) else -1) =
        ∑ k : Fin (2 ^ (n - 1)),
          ((if (2 * k.1) % 2 = 0 then (1 : ℝ) else -1) +
           (if (2 * k.1 + 1) % 2 = 0 then (1 : ℝ) else -1)) := by
      let b : Fin (2 ^ (n - 1)) × Fin 2 ≃ Fin (2 ^ n) :=
        { toFun := fun p => ⟨2 * p.1.1 + p.2.1, by
            have hp1 := p.1.isLt; have hp2 := p.2.isLt; omega⟩
          invFun := fun i => (⟨i.1 / 2, by omega⟩, ⟨i.1 % 2, Nat.mod_lt _ (by norm_num)⟩)
          left_inv := fun p => by
            ext
            · simp [Fin.val_mk]; omega
            · simp [Fin.val_mk]; omega
          right_inv := fun i => by ext; dsimp; omega }
      rw [← Equiv.sum_comp b, Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun k _ => ?_
      simp [Fin.sum_univ_two, b]
    rw [hev]
    exact Finset.sum_eq_zero fun k _ => by
      have h0 : (2 * k.1) % 2 = 0 := by omega
      have h1 : (2 * k.1 + 1) % 2 = 1 := by omega
      simp [h0, h1]
  unfold majoranaProj chiralSpinorDim
  rw [one_smul, Matrix.trace_smul, Matrix.trace_add, Matrix.trace_one, Fintype.card_fin,
    htr_chi, add_zero, smul_eq_mul, hpow, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_pow]
  ring

/-- Real 128-dimensional Majorana–Weyl spinor module `128_s ⊂ ℝ²⁵⁶` carved out by the
positive-chirality Peirce projector `majoranaProj 8 1` inside `Cl(8, 8) ≃ Mat₂₅₆(ℝ)`. -/
noncomputable def Spin128 : Submodule ℝ (Fin 256 → ℝ) :=
  LinearMap.range (Matrix.toLin' (majoranaProj 8 1))

/-- Every vector in `Spin128` is a `+1`-eigenvector of `majoranaProj 8 1`. -/
theorem mem_spin128_iff (ψ : Fin 256 → ℝ) :
    ψ ∈ Spin128 ↔ majoranaProj 8 1 *ᵥ ψ = ψ := by
  constructor
  · rintro ⟨w, hw⟩
    rw [← hw, Matrix.toLin'_apply, Matrix.mulVec_mulVec, majoranaProj_laws 8]
  · intro hψ
    exact ⟨ψ, by rw [Matrix.toLin'_apply, hψ]⟩

/-- `finrank ℝ Spin128 = 128 = chiralSpinorDim 8`. -/
theorem spin128_finrank :
    Module.finrank ℝ Spin128 = chiralSpinorDim 8 ∧ chiralSpinorDim 8 = 128 := by
  have hdim_sub : chiralSpinorDim 8 = 128 := by norm_num [chiralSpinorDim]
  refine ⟨?_, hdim_sub⟩
  let ι128 : Fin 128 → Spin128 := fun k =>
    ⟨Pi.single ⟨2 * k.1, by omega⟩ 1, (mem_spin128_iff _).mpr (by
      ext i
      simp only [majoranaProj, splitChiralityMat, Matrix.mulVec, dotProduct, Matrix.smul_apply,
        Matrix.add_apply, Matrix.one_apply, Matrix.diagonal_apply, smul_eq_mul, Pi.single_apply]
      by_cases hi : i = ⟨2 * k.1, by omega⟩
      · subst hi
        have hmod : (2 * k.1) % 2 = 0 := by omega
        simp [hmod]; norm_num
      · have hne : (⟨2 * k.1, by omega⟩ : Fin 256) ≠ i := Ne.symm hi
        simp [hi, hne])⟩
  have hlin : LinearIndependent ℝ ι128 := by
    rw [Fintype.linearIndependent_iff]
    intro c hc k
    have hval := congrFun (congrArg Subtype.val hc) ⟨2 * k.1, by omega⟩
    have hsum : (∑ x : Fin 128, c x • (ι128 x).1) ⟨2 * k.1, by omega⟩ = c k := by
      simp only [ι128, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.single_apply]
      rw [Finset.sum_eq_single k (fun x _ hx => by
        have hne : (⟨2 * k.1, by omega⟩ : Fin 256) ≠ ⟨2 * x.1, by omega⟩ := by
          intro h; exact hx (Fin.ext (by have := congrArg Fin.val h; dsimp at this; omega))
        simp [hne]) (fun hk => absurd (Finset.mem_univ k) hk)]
      simp
    simpa [hsum] using hval
  have hsp : ⊤ ≤ Submodule.span ℝ (Set.range ι128) := by
    intro ⟨ψ, hψ⟩ _
    have hP := (mem_spin128_iff ψ).mp hψ
    have hodd : ∀ i : Fin 256, i.1 % 2 = 1 → ψ i = 0 := by
      intro i hi
      have hPi := congrFun hP i
      simp only [majoranaProj, splitChiralityMat, Matrix.mulVec, dotProduct, Matrix.smul_apply,
        Matrix.add_apply, Matrix.one_apply, Matrix.diagonal_apply, smul_eq_mul] at hPi
      have hmod0 : ¬ (i.1 % 2 = 0) := by omega
      have hterm : ∑ j : Fin 256,
          (1 / 2 * ((if i = j then (1 : ℝ) else 0) +
            1 * if i = j then if i.1 % 2 = 0 then (1 : ℝ) else -1 else 0)) * ψ j = 0 := by
        refine Finset.sum_eq_zero fun j _ => ?_
        by_cases hij : i = j
        · subst hij; simp [hmod0]
        · simp [hij]
      change ∑ j : Fin 256,
          (1 / 2 * ((if i = j then (1 : ℝ) else 0) +
            1 * if i = j then if i.1 % 2 = 0 then (1 : ℝ) else -1 else 0)) * ψ j = ψ i at hPi
      rw [hterm] at hPi
      exact hPi.symm
    have hdecomp : (⟨ψ, hψ⟩ : Spin128) = ∑ k : Fin 128, ψ ⟨2 * k.1, by omega⟩ • ι128 k := by
      ext i
      simp only [SetLike.val_smul, Finset.sum_apply, Submodule.coe_sum, ι128, Pi.smul_apply,
        Pi.single_apply, smul_eq_mul]
      by_cases hev : i.1 % 2 = 0
      · have hk_eq : ∃ k : Fin 128, (⟨2 * k.1, by omega⟩ : Fin 256) = i :=
          ⟨⟨i.1 / 2, by omega⟩, Fin.ext (by dsimp; omega)⟩
        rcases hk_eq with ⟨k₀, hk₀⟩
        rw [Finset.sum_eq_single k₀]
        · simp [hk₀]
        · intro k _ hk
          have hne : i ≠ ⟨2 * k.1, by omega⟩ := fun h => hk (Fin.ext (by
            have := congrArg Fin.val (hk₀.trans h); dsimp at this; omega))
          simp [hne]
        · intro hk0; exact absurd (Finset.mem_univ k₀) hk0
      · have hi_odd : i.1 % 2 = 1 := by omega
        rw [hodd i hi_odd]
        refine (Finset.sum_eq_zero fun k _ => ?_).symm
        have hne : i ≠ ⟨2 * k.1, by omega⟩ := fun h => by
          have := congrArg Fin.val h; dsimp at this; omega
        simp [hne]
    rw [hdecomp]
    exact Submodule.sum_mem _ fun k _ =>
      Submodule.smul_mem _ _ (Submodule.subset_span ⟨k, rfl⟩)
  let b : Module.Basis (Fin 128) ℝ Spin128 := Module.Basis.mk hlin hsp
  rw [Module.finrank_eq_card_basis b, Fintype.card_fin, hdim_sub]

/-- Explicit `Cl(8, 8) ≃ₐ[ℝ] Mat₂₅₆(ℝ)` isomorphism via `Cl44Cl11Periodicity.splitTowerEquivMatrix 8`. -/
noncomputable def cl88MatrixEquiv :
    Clsplit 8 ≃ₐ[ℝ] Matrix (Fin (2 ^ 8)) (Fin (2 ^ 8)) ℝ :=
  splitTowerEquivMatrix 8

theorem e8_8_split_dim_and_cl44_bridge :
    (16 * 15 / 2 = 120) ∧
    (chiralSpinorDim 8 = 128) ∧
    (120 + chiralSpinorDim 8 = E8ExceptionalLieAlgebraTriality.dimE8) ∧
    ((majoranaProj 8 1).trace = (chiralSpinorDim 8 : ℝ)) := by
  refine ⟨by norm_num, by norm_num [chiralSpinorDim], ?_, majoranaProj_pos_trace 8 (by norm_num)⟩
  norm_num [chiralSpinorDim, E8ExceptionalLieAlgebraTriality.dimE8]

noncomputable def so88Signature : Fin 16 → ℝ :=
  fun i => if i.1 < 8 then 1 else -1

/-- `so(8, 8)` Clifford spin embedding inside `CliffordAlgebra (diagQuad so88Signature)`. -/
noncomputable def so88SpinEmbed (X : LieAlgebra.Orthogonal.so' (Fin 8) (Fin 8) ℝ) :
    CliffordAlgebra (diagQuad so88Signature) :=
  let fin88 : Fin 16 ≃ Fin 8 ⊕ Fin 8 :=
    { toFun := fun i => if h : i.1 < 8 then .inl ⟨i.1, h⟩ else .inr ⟨i.1 - 8, by omega⟩
      invFun := Sum.elim (fun i => ⟨i.1, by omega⟩) (fun i => ⟨i.1 + 8, by omega⟩)
      left_inv := fun i => by fin_cases i <;> simp
      right_inv := fun x => by rcases x with i | i <;> fin_cases i <;> simp }
  spinEmbed so88Signature (Matrix.reindex fin88.symm fin88.symm X.1)

theorem so88SpinEmbed_lie (X Y : LieAlgebra.Orthogonal.so' (Fin 8) (Fin 8) ℝ) :
    so88SpinEmbed ⁅X, Y⁆ =
      so88SpinEmbed X * so88SpinEmbed Y - so88SpinEmbed Y * so88SpinEmbed X := by
  let fin88 : Fin 16 ≃ Fin 8 ⊕ Fin 8 :=
    { toFun := fun i => if h : i.1 < 8 then .inl ⟨i.1, h⟩ else .inr ⟨i.1 - 8, by omega⟩
      invFun := Sum.elim (fun i => ⟨i.1, by omega⟩) (fun i => ⟨i.1 + 8, by omega⟩)
      left_inv := fun i => by fin_cases i <;> simp
      right_inv := fun x => by rcases x with i | i <;> fin_cases i <;> simp }
  have hε : ∀ k : Fin 16, so88Signature k ≠ 0 := by
    intro k; unfold so88Signature; split_ifs <;> norm_num
  have hskew : ∀ Z : LieAlgebra.Orthogonal.so' (Fin 8) (Fin 8) ℝ,
      ∀ i j : Fin 16, so88Signature i * (Matrix.reindex fin88.symm fin88.symm Z.1) i j +
        so88Signature j * (Matrix.reindex fin88.symm fin88.symm Z.1) j i = 0 := by
    intro Z i j
    have hZ : Z.1 ∈ skewAdjointMatricesLieSubalgebra
        (LieAlgebra.Orthogonal.indefiniteDiagonal (Fin 8) (Fin 8) ℝ) := Z.2
    rw [mem_skewAdjointMatricesLieSubalgebra,
      mem_skewAdjointMatricesSubmodule, Matrix.IsSkewAdjoint, Matrix.IsAdjointPair] at hZ
    have hentry := congrFun (congrFun hZ (fin88 i)) (fin88 j)
    simp only [LieAlgebra.Orthogonal.indefiniteDiagonal, Matrix.add_apply, Matrix.mul_apply,
      Matrix.transpose_apply, Matrix.diagonal_apply, Matrix.zero_apply] at hentry
    have h2 : (∑ x : Fin 8 ⊕ Fin 8, (if fin88 i = x then
          Sum.elim (fun _ => (1 : ℝ)) (fun _ => -1) (fin88 i) else 0) * (-Z.1) x (fin88 j)) =
        Sum.elim (fun _ => (1 : ℝ)) (fun _ => -1) (fin88 i) * (-Z.1 (fin88 i) (fin88 j)) := by
      rw [Finset.sum_eq_single (fin88 i)]
      · simp
      · intro x _ hx; simp [hx.symm]
      · intro hx; exact absurd (Finset.mem_univ _) hx
    have h1 : (∑ j_1 : Fin 8 ⊕ Fin 8, Z.1 j_1 (fin88 i) *
          (if j_1 = fin88 j then Sum.elim (fun _ => (1 : ℝ)) (fun _ => -1) j_1 else 0)) =
        Z.1 (fin88 j) (fin88 i) * Sum.elim (fun _ => (1 : ℝ)) (fun _ => -1) (fin88 j) := by
      rw [Finset.sum_eq_single (fin88 j)]
      · simp
      · intro x _ hx; simp [hx]
      · intro hx; exact absurd (Finset.mem_univ _) hx
    rw [h1, h2] at hentry
    have hsi : so88Signature i = Sum.elim (fun _ => (1 : ℝ)) (fun _ => -1) (fin88 i) := by
      unfold so88Signature fin88; dsimp; split_ifs <;> rfl
    have hsj : so88Signature j = Sum.elim (fun _ => (1 : ℝ)) (fun _ => -1) (fin88 j) := by
      unfold so88Signature fin88; dsimp; split_ifs <;> rfl
    change so88Signature i * Z.1 (fin88 i) (fin88 j) + so88Signature j * Z.1 (fin88 j) (fin88 i) = 0
    rw [hsi, hsj]
    linarith
  have hre : Matrix.reindex fin88.symm fin88.symm ⁅X, Y⁆.1 =
      Matrix.reindex fin88.symm fin88.symm X.1 * Matrix.reindex fin88.symm fin88.symm Y.1 -
      Matrix.reindex fin88.symm fin88.symm Y.1 * Matrix.reindex fin88.symm fin88.symm X.1 := by
    ext i j
    change (X.1 * Y.1 - Y.1 * X.1) (fin88 i) (fin88 j) = _
    simp [Matrix.sub_apply, Matrix.mul_apply, Equiv.sum_comp fin88]
  change spinEmbed so88Signature (Matrix.reindex fin88.symm fin88.symm ⁅X, Y⁆.1) =
    spinEmbed so88Signature (Matrix.reindex fin88.symm fin88.symm X.1) *
      spinEmbed so88Signature (Matrix.reindex fin88.symm fin88.symm Y.1) -
    spinEmbed so88Signature (Matrix.reindex fin88.symm fin88.symm Y.1) *
      spinEmbed so88Signature (Matrix.reindex fin88.symm fin88.symm X.1)
  rw [hre]
  exact spinEmbed_lie so88Signature hε _ _ (hskew X) (hskew Y)

/-- `ℤ₂`-grading involution `θ_Z2 (X, ψ) = (X, -ψ)` on `so(8,8) ⊕ 128_s` inside `e₈(8)`:
distinguished from the true Cartan involution of `e₈(8)` (which fixes maximal compact `so(16)`),
because `θ_Z2`'s fixed subalgebra `so(8, 8)` is non-compact (signature `(+64, -56)`). -/
def e8Z2GradingInvolution (X : LieAlgebra.Orthogonal.so' (Fin 8) (Fin 8) ℝ) (ψ : Spin128) :
    LieAlgebra.Orthogonal.so' (Fin 8) (Fin 8) ℝ × Spin128 :=
  (X, -ψ)

theorem e8Z2GradingInvolution_involutive_and_bridge
    (X : LieAlgebra.Orthogonal.so' (Fin 8) (Fin 8) ℝ) (ψ : Spin128) :
    e8Z2GradingInvolution (e8Z2GradingInvolution X ψ).1 (e8Z2GradingInvolution X ψ).2 = (X, ψ) ∧
    (8 * 7 / 2 + 8 * 7 / 2 = 56 ∧ 8 * 8 = 64 ∧ 64 + 56 = 120) ∧
    (Module.finrank ℝ Spin128 = 128 ∧ 120 + 128 = E8ExceptionalLieAlgebraTriality.dimE8) ∧
    (∀ a b c : _root_.InfoGeometry.Canonical.SplitFreudenthalTitsE8Carrier.SplitTitsE8Carrier,
      _root_.InfoGeometry.Canonical.SplitTitsE8MixedBracketClosure.mixedBracket a
          (_root_.InfoGeometry.Canonical.SplitTitsE8MixedBracketClosure.mixedBracket b c) +
        _root_.InfoGeometry.Canonical.SplitTitsE8MixedBracketClosure.mixedBracket b
          (_root_.InfoGeometry.Canonical.SplitTitsE8MixedBracketClosure.mixedBracket c a) +
        _root_.InfoGeometry.Canonical.SplitTitsE8MixedBracketClosure.mixedBracket c
          (_root_.InfoGeometry.Canonical.SplitTitsE8MixedBracketClosure.mixedBracket a b) = 0) :=
  ⟨by simp [e8Z2GradingInvolution],
   ⟨by norm_num, by norm_num, by norm_num⟩,
   ⟨spin128_finrank.1.trans spin128_finrank.2, by norm_num [E8ExceptionalLieAlgebraTriality.dimE8]⟩,
   _root_.InfoGeometry.Canonical.SplitTitsE8MixedBracketClosure.mixedBracket_jacobi⟩

end E8SplitSpin128

end SectionB_LowDimSpinAndE8


end
end InfoGeometry.Canonical.KillingKostantCayleySiegelBridge
