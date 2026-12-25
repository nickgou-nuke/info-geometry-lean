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

/-!
# Killing–Kostant Cartan/Krein Embedding, Kostant Cubic Dirac, Harish-Chandra Cayley,
# and Siegel–Dikin–Shilov–Bruhat Unification

Epistemically compiles into Lean 4.36.0 / Mathlib v4.28.1 and connects across all 11
existing lanes and supporting Berezinian/Siegel/Erlangen/Clifford owners:

1. **Cartan Involution `g = k ⊕ p` & Killing–Krein Signature (`CartanKillingKrein`)**:
   - Bracket closure `[k, k] ⊆ k`, `[k, p] ⊆ p`, `[p, p] ⊆ k`, concrete `sl₂(ℝ)` basis `{H, E, K}`,
     non-commutativity `H E ≠ E H`, Killing–Krein signature `(+8, +8, -8)`, and low-dim spin coincidences.
2. **Cartan Spin Coincidences & Universal Killing-Form Adjoint Lift (`CartanSpinCoincidences`)**:
   - Explicit homomorphisms and quadratic-form preservation theorems for all 5 low-dim coincidences:
     `SL(2, ℝ) → SO(2, 1)` (+ `Cl(2,1) ≅ M₂(ℝ) × M₂(ℝ)`), `SL(2, ℂ) → SO(3, 1)`,
     `Sp(4, ℝ) → SO(3, 2)`, `SL(4, ℝ) → SO(3, 3)` (via `secondCompoundSL4ToO33`), and
     `SU(2, 2) → SO(4, 2)` (congruence `M A Mᵀ` on the 6D Hodge-real skew `4×4` matrices preserving `-Pf(A)`).
   - Universal Killing-form adjoint invariance, `cartan_killing_kp_orthogonal`, and `CliffordAlgebra`
     bivector `Spin(𝔤, κ) ⊂ Cl(𝔤, κ)` commutation law.
3. **Kostant's Cubic Dirac Operator & `osp(2N|2B)` (`KostantCubicDirac`)**:
   - General associative-algebra Kostant cubic Dirac square cancellation theorem for arbitrary `c_cliff ≠ 0`
     and nondegenerate `κ`, scalar collapse of `kostantCubic^2` via total antisymmetry + Jacobi,
     specializations `c_cliff = 2` (`-1/12`) and `c_cliff = -1` (`+1/6`), relative `(𝔤, 𝔨)` theorem,
     concrete `su(2)` and `sl₂(ℝ)` matrix witnesses, and `osp(2N|2B)` superalgebra extension with
     concrete `OSpMat 1 1 ℝ` (`osp(2|2)`) super-Casimir witness.
4. **Harish-Chandra / Siegel Cayley, Automorphy Cocycles, & Dikin–Shilov–Bruhat Unification**:
   - Bridges `opCayley` to `CayleyPenroseCompactification`, `HestenesKreinHopfLoxodromicTube`,
     `DualFAMContourCayleyBridge`, `OperatorSiegelModularForms`, `OperatorSiegelLoxodromicParaKahler`,
     and `ComplexSL2IwasawaAndHyperbolicPolar`.
   - Matrix determinant weight-`k` automorphy cocycle connected to `ThermodynamicSL2MobiusFlow`,
     `FierzQuillenBerezinianBundleBridge`, and `OrthosymplecticSupermatrixBerezinian`.
   - Unification of `T > 0` Dikin KMS interior, `T = 0` Shilov boundary, and Bruhat horizon `Ber(CZ + D) = 0`.
-/

set_option autoImplicit false

namespace InfoGeometry.Canonical.KillingKostantCayleySiegelBridge

open Matrix
open scoped BigOperators Matrix ComplexConjugate

noncomputable section

-- ============================================================================
-- Section 1: Preserved Core — Cartan Involution & sl₂(ℝ) Killing–Krein
-- ============================================================================

section CartanKillingKrein

variable {A : Type*} [Ring A] [Algebra ℝ A]

/-- Compact rotation projection `(X + θ X) / 2` under a Cartan involution `θ`. -/
noncomputable def cartanK (θ : A → A) (X : A) : A := (1 / 2 : ℝ) • (X + θ X)

/-- Non-compact boost projection `(X - θ X) / 2` under a Cartan involution `θ`. -/
noncomputable def cartanP (θ : A → A) (X : A) : A := (1 / 2 : ℝ) • (X - θ X)

/-- Cartan decomposition `X = k + p`. -/
theorem cartan_split (θ : A → A) (X : A) :
    cartanK θ X + cartanP θ X = X := by
  unfold cartanK cartanP
  rw [← smul_add]
  have h : (X + θ X) + (X - θ X) = (2 : ℝ) • X := by
    rw [two_smul]; abel
  rw [h, smul_smul]
  norm_num

/-- Bracket of two compact rotations stays compact (`θ [X, Y] = [X, Y]`). -/
theorem cartan_bracket_kk (θ : A → A)
    (h_add : ∀ x y, θ (x + y) = θ x + θ y)
    (h_neg : ∀ x, θ (-x) = -θ x)
    (h_mul : ∀ x y, θ (x * y) = θ x * θ y)
    {X Y : A} (hX : θ X = X) (hY : θ Y = Y) :
    θ (X * Y - Y * X) = X * Y - Y * X := by
  rw [sub_eq_add_neg, h_add, h_neg, h_mul, h_mul, hX, hY, ← sub_eq_add_neg]

/-- Bracket of a rotation and a boost stays a boost (`θ [X, Y] = -[X, Y]`). -/
theorem cartan_bracket_kp (θ : A → A)
    (h_add : ∀ x y, θ (x + y) = θ x + θ y)
    (h_neg : ∀ x, θ (-x) = -θ x)
    (h_mul : ∀ x y, θ (x * y) = θ x * θ y)
    {X Y : A} (hX : θ X = X) (hY : θ Y = -Y) :
    θ (X * Y - Y * X) = -(X * Y - Y * X) := by
  rw [sub_eq_add_neg, h_add, h_neg, h_mul, h_mul, hX, hY]
  noncomm_ring

/-- Bracket of two boosts produces a compact rotation (`θ [X, Y] = [X, Y]`). -/
theorem cartan_bracket_pp (θ : A → A)
    (h_add : ∀ x y, θ (x + y) = θ x + θ y)
    (h_neg : ∀ x, θ (-x) = -θ x)
    (h_mul : ∀ x y, θ (x * y) = θ x * θ y)
    {X Y : A} (hX : θ X = -X) (hY : θ Y = -Y) :
    θ (X * Y - Y * X) = X * Y - Y * X := by
  rw [sub_eq_add_neg, h_add, h_neg, h_mul, h_mul, hX, hY]
  noncomm_ring

/-- Concrete `sl₂(ℝ)` Cartan basis: non-compact boosts `H, E` and compact rotation `K`. -/
def sl2H : Matrix (Fin 2) (Fin 2) ℝ := !![1, 0; 0, -1]
def sl2E : Matrix (Fin 2) (Fin 2) ℝ := !![0, 1; 1, 0]
def sl2K : Matrix (Fin 2) (Fin 2) ℝ := !![0, 1; -1, 0]

/-- Adjoint Killing form `B(X, Y) = Tr(ad X ad Y) = 4 Tr(X Y)` on `sl₂(ℝ)`. -/
def killingSl2 (X Y : Matrix (Fin 2) (Fin 2) ℝ) : ℝ := 4 * (X * Y).trace

/-- Two `sl₂(ℝ)` boosts generate a compact rotation: `[H, E] = 2 K`. -/
theorem sl2_boost_comm_eq_rot :
    sl2H * sl2E - sl2E * sl2H = (2 : ℝ) • sl2K := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [sl2H, sl2E, sl2K, Matrix.mul_apply, Fin.sum_univ_two] <;> norm_num

/-- Explicit `Mat₂(ℝ)` non-commutativity witness `H E ≠ E H`. -/
theorem sl2_noncomm_witness : sl2H * sl2E ≠ sl2E * sl2H := by
  intro h
  have h01 := congrFun (congrFun h 0) 1
  simp [sl2H, sl2E, Matrix.mul_apply, Fin.sum_univ_two] at h01
  norm_num at h01

/-- Indefinite Killing–Krein signature `(+8, +8, -8)` separating boosts `(H, E)` from rotation `K`. -/
theorem sl2_killing_krein_signature :
    killingSl2 sl2H sl2H = 8 ∧
    killingSl2 sl2E sl2E = 8 ∧
    killingSl2 sl2K sl2K = -8 := by
  refine ⟨?_, ?_, ?_⟩ <;>
    simp [killingSl2, sl2H, sl2E, sl2K, Matrix.trace, Matrix.mul_apply, Fin.sum_univ_two] <;>
    norm_num

/-- Cartan-Killing orthogonality among `{H, E, K}`. -/
theorem sl2_killing_orthogonal :
    killingSl2 sl2H sl2E = 0 ∧
    killingSl2 sl2H sl2K = 0 ∧
    killingSl2 sl2E sl2K = 0 := by
  refine ⟨?_, ?_, ?_⟩ <;>
    simp [killingSl2, sl2H, sl2E, sl2K, Matrix.trace, Matrix.mul_apply, Fin.sum_univ_two] <;>
    norm_num

/-- Low-dimensional Cartan spin-group coincidences and `E₈ = so(8,8) ⊕ 128_s`. -/
theorem cartan_low_dim_spin_coincidences :
    (2 * 2 - 1 = 3 * 2 / 2) ∧
    (2 * (2 * 2 - 1) = 4 * 3 / 2) ∧
    (2 * 2 * (2 * 2 + 1) / 2 = 5 * 4 / 2) ∧
    (4 * 4 - 1 = 6 * 5 / 2) ∧
    (16 * 15 / 2 + 128 = 248) := by
  norm_num

end CartanKillingKrein

-- ============================================================================
-- Section 2: Low-Dimensional Cartan Spin Coincidences & Universal Killing Lift
-- ============================================================================

section CartanSpinCoincidences

open InfoGeometry.Algebra.BrauerWallPeriodicity
open InfoGeometry.Erlangen.GrassmannPluckerKleinCrossPillarBridges
open InfoGeometry.Algebraic.QLambdaTwistorZornBridge

/-! ### 2.1 `SL(2, ℝ) → SO(2, 1)` & `Cl(2, 1)` -/

/-- Adjoint conjugation action of `SL(2, ℝ)` on `2 × 2` real matrices. -/
def sl2AdjAction (M : Matrix.SpecialLinearGroup (Fin 2) ℝ)
    (X : Matrix (Fin 2) (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  M.1 * X * (M⁻¹).1

theorem sl2AdjAction_one (X : Matrix (Fin 2) (Fin 2) ℝ) :
    sl2AdjAction 1 X = X := by
  simp [sl2AdjAction]

theorem sl2AdjAction_mul (M N : Matrix.SpecialLinearGroup (Fin 2) ℝ)
    (X : Matrix (Fin 2) (Fin 2) ℝ) :
    sl2AdjAction (M * N) X = sl2AdjAction M (sl2AdjAction N X) := by
  simp only [sl2AdjAction, Matrix.SpecialLinearGroup.coe_mul, _root_.mul_inv_rev, Matrix.mul_assoc]

theorem sl2AdjAction_trace (M : Matrix.SpecialLinearGroup (Fin 2) ℝ)
    (X : Matrix (Fin 2) (Fin 2) ℝ) :
    (sl2AdjAction M X).trace = X.trace := by
  unfold sl2AdjAction
  have hinv : (M⁻¹).1 * M.1 = 1 := by
    rw [← Matrix.SpecialLinearGroup.coe_mul, inv_mul_cancel, Matrix.SpecialLinearGroup.coe_one]
  rw [Matrix.trace_mul_comm (M.1 * X) (M⁻¹).1, ← Matrix.mul_assoc, hinv, Matrix.one_mul]

theorem sl2AdjAction_det (M : Matrix.SpecialLinearGroup (Fin 2) ℝ)
    (X : Matrix (Fin 2) (Fin 2) ℝ) :
    (sl2AdjAction M X).det = X.det := by
  unfold sl2AdjAction
  have hM : M.1.det = 1 := M.prop
  have hMinv : (M⁻¹).1.det = 1 := (M⁻¹).prop
  rw [Matrix.det_mul, Matrix.det_mul, hM, hMinv, one_mul, mul_one]

theorem sl2AdjAction_killing (M : Matrix.SpecialLinearGroup (Fin 2) ℝ)
    (X Y : Matrix (Fin 2) (Fin 2) ℝ) :
    killingSl2 (sl2AdjAction M X) (sl2AdjAction M Y) = killingSl2 X Y := by
  unfold killingSl2 sl2AdjAction
  have hinv : (M⁻¹).1 * M.1 = 1 := by
    rw [← Matrix.SpecialLinearGroup.coe_mul, inv_mul_cancel, Matrix.SpecialLinearGroup.coe_one]
  have hmul : (M.1 * X * (M⁻¹).1) * (M.1 * Y * (M⁻¹).1) = M.1 * (X * Y) * (M⁻¹).1 := by
    calc (M.1 * X * (M⁻¹).1) * (M.1 * Y * (M⁻¹).1)
        = M.1 * X * ((M⁻¹).1 * M.1) * Y * (M⁻¹).1 := by noncomm_ring
      _ = M.1 * (X * Y) * (M⁻¹).1 := by rw [hinv]; noncomm_ring
  rw [hmul, show (M.1 * (X * Y) * (M⁻¹).1).trace = (X * Y).trace from sl2AdjAction_trace M (X * Y)]

/-- Real `(2, 1)` Lorentz/Killing quadratic form `x² + y² - z²` on `Fin 3 → ℝ`. -/
def so21Form : QuadraticForm ℝ (Fin 3 → ℝ) :=
  QuadraticMap.weightedSumSquares ℝ ![1, 1, -1]

theorem so21Form_apply (v : Fin 3 → ℝ) :
    so21Form v = v 0 * v 0 + v 1 * v 1 - v 2 * v 2 := by
  simp [so21Form, QuadraticMap.weightedSumSquares_apply, Fin.sum_univ_three]
  ring

/-- Linear parameterization of `sl₂(ℝ)` by `Fin 3 → ℝ`: `v ↦ v₀ H + v₁ E + v₂ K`. -/
def sl2Vec (v : Fin 3 → ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  v 0 • sl2H + v 1 • sl2E + v 2 • sl2K

theorem sl2Vec_trace (v : Fin 3 → ℝ) : (sl2Vec v).trace = 0 := by
  simp [sl2Vec, sl2H, sl2E, sl2K, Matrix.trace, Fin.sum_univ_two]

theorem sl2Vec_det (v : Fin 3 → ℝ) :
    (sl2Vec v).det = -(v 0 * v 0 + v 1 * v 1 - v 2 * v 2) := by
  simp [sl2Vec, sl2H, sl2E, sl2K, Matrix.det_fin_two]
  ring

theorem sl2Vec_killing_sq (v : Fin 3 → ℝ) :
    killingSl2 (sl2Vec v) (sl2Vec v) = 8 * so21Form v := by
  rw [so21Form_apply]
  simp [killingSl2, sl2Vec, sl2H, sl2E, sl2K, Matrix.trace, Matrix.mul_apply, Fin.sum_univ_two]
  ring

/-- Coordinate extraction `sl₂(ℝ) → Fin 3 → ℝ` using Killing orthogonality. -/
def sl2Coords (X : Matrix (Fin 2) (Fin 2) ℝ) : Fin 3 → ℝ :=
  ![killingSl2 X sl2H / 8, killingSl2 X sl2E / 8, -killingSl2 X sl2K / 8]

theorem sl2Coords_sl2Vec (v : Fin 3 → ℝ) : sl2Coords (sl2Vec v) = v := by
  ext i
  fin_cases i <;>
    simp [sl2Coords, sl2Vec, killingSl2, sl2H, sl2E, sl2K, Matrix.trace, Matrix.mul_apply,
      Fin.sum_univ_two] <;> ring

theorem sl2Vec_sl2Coords {X : Matrix (Fin 2) (Fin 2) ℝ} (htr : X.trace = 0) :
    sl2Vec (sl2Coords X) = X := by
  have h11 : X 1 1 = -X 0 0 := by
    have ht : X 0 0 + X 1 1 = 0 := by simpa [Matrix.trace, Fin.sum_univ_two] using htr
    linarith
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [sl2Vec, sl2Coords, killingSl2, sl2H, sl2E, sl2K, Matrix.trace, Matrix.mul_apply,
      Fin.sum_univ_two, h11] <;> ring

/-- Linear map on `Fin 3 → ℝ` induced by `SL(2, ℝ)` adjoint conjugation. -/
def sl2AdjVecMap (M : Matrix.SpecialLinearGroup (Fin 2) ℝ) : (Fin 3 → ℝ) →ₗ[ℝ] (Fin 3 → ℝ) where
  toFun v := sl2Coords (sl2AdjAction M (sl2Vec v))
  map_add' u v := by
    ext i
    fin_cases i <;>
      simp [sl2Coords, sl2Vec, sl2AdjAction, killingSl2, smul_add, add_smul,
        Matrix.mul_add, Matrix.add_mul, Matrix.trace_add] <;> ring
  map_smul' c v := by
    ext i
    fin_cases i <;>
      simp [sl2Coords, sl2Vec, sl2AdjAction, killingSl2, ← smul_smul, ← smul_add,
        Matrix.mul_smul, Matrix.smul_mul, Matrix.trace_smul] <;> ring

theorem sl2Vec_sl2AdjVecMap (M : Matrix.SpecialLinearGroup (Fin 2) ℝ) (v : Fin 3 → ℝ) :
    sl2Vec (sl2AdjVecMap M v) = sl2AdjAction M (sl2Vec v) := by
  apply sl2Vec_sl2Coords
  rw [sl2AdjAction_trace]
  exact sl2Vec_trace v

theorem sl2AdjVecMap_preserves_so21 (M : Matrix.SpecialLinearGroup (Fin 2) ℝ) (v : Fin 3 → ℝ) :
    so21Form (sl2AdjVecMap M v) = so21Form v := by
  have h8 : 8 * so21Form (sl2AdjVecMap M v) = 8 * so21Form v := by
    rw [← sl2Vec_killing_sq, sl2Vec_sl2AdjVecMap, sl2AdjAction_killing, sl2Vec_killing_sq]
  exact mul_left_cancel₀ (by norm_num : (8 : ℝ) ≠ 0) h8

/-- Explicit Cartan spin homomorphism `SL(2, ℝ) →* O(2, 1)` (`so21Form`). -/
def sl2ToO21Hom :
    Matrix.SpecialLinearGroup (Fin 2) ℝ →* so21Form.IsometryEquiv so21Form where
  toFun M :=
    { toLinearEquiv :=
        { toFun := sl2AdjVecMap M
          invFun := sl2AdjVecMap M⁻¹
          map_add' := (sl2AdjVecMap M).map_add
          map_smul' := (sl2AdjVecMap M).map_smul
          left_inv := fun v => by
            dsimp [sl2AdjVecMap]
            rw [sl2Vec_sl2Coords (by rw [sl2AdjAction_trace]; exact sl2Vec_trace v),
              ← sl2AdjAction_mul, inv_mul_cancel, sl2AdjAction_one, sl2Coords_sl2Vec]
          right_inv := fun v => by
            dsimp [sl2AdjVecMap]
            rw [sl2Vec_sl2Coords (by rw [sl2AdjAction_trace]; exact sl2Vec_trace v),
              ← sl2AdjAction_mul, mul_inv_cancel, sl2AdjAction_one, sl2Coords_sl2Vec] }
      map_app' := sl2AdjVecMap_preserves_so21 M }
  map_one' := by
    apply DFunLike.ext
    intro v
    change sl2Coords (sl2AdjAction 1 (sl2Vec v)) = v
    rw [sl2AdjAction_one, sl2Coords_sl2Vec]
  map_mul' M N := by
    apply DFunLike.ext
    intro v
    change sl2Coords (sl2AdjAction (M * N) (sl2Vec v)) =
      sl2Coords (sl2AdjAction M (sl2Vec (sl2Coords (sl2AdjAction N (sl2Vec v)))))
    rw [sl2AdjAction_mul, sl2Vec_sl2Coords (by rw [sl2AdjAction_trace]; exact sl2Vec_trace v)]

theorem sl2H_sq : sl2H * sl2H = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [sl2H, Matrix.mul_apply, Fin.sum_univ_two]

theorem sl2E_sq : sl2E * sl2E = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [sl2E, Matrix.mul_apply, Fin.sum_univ_two]

theorem sl2K_sq : sl2K * sl2K = -1 := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [sl2K, Matrix.mul_apply, Fin.sum_univ_two]

theorem sl2H_sl2E_anticomm : sl2H * sl2E + sl2E * sl2H = 0 := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [sl2H, sl2E, Matrix.mul_apply, Fin.sum_univ_two]

theorem sl2H_sl2K_anticomm : sl2H * sl2K + sl2K * sl2H = 0 := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [sl2H, sl2K, Matrix.mul_apply, Fin.sum_univ_two]

theorem sl2E_sl2K_anticomm : sl2E * sl2K + sl2K * sl2E = 0 := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [sl2E, sl2K, Matrix.mul_apply, Fin.sum_univ_two]

/-- `Cl(2, 1) →ₐ[ℝ] M₂(ℝ)` algebra homomorphism via `cliffordPQLift` / `CliffordAlgebra.lift`
sending `e₀ ↦ sl2H`, `e₁ ↦ sl2E`, `e₂ ↦ sl2K`. -/
def cl21ToMat2Hom : ClPQ 2 1 →ₐ[ℝ] Matrix (Fin 2) (Fin 2) ℝ :=
  cliffordPQLift ![sl2H, sl2E] ![sl2K]
    (fun i => by fin_cases i; exact sl2H_sq; exact sl2E_sq)
    (fun j => by fin_cases j; exact sl2K_sq)
    (fun i₁ i₂ h => by
      fin_cases i₁ <;> fin_cases i₂
      · exact absurd rfl h
      · exact sl2H_sl2E_anticomm
      · rw [add_comm]; exact sl2H_sl2E_anticomm
      · exact absurd rfl h)
    (fun j₁ j₂ h => by fin_cases j₁; fin_cases j₂; exact absurd rfl h)
    (fun i j => by
      fin_cases i <;> fin_cases j
      · exact sl2H_sl2K_anticomm
      · exact sl2E_sl2K_anticomm)

/-- Opposite-sign `Cl(2, 1) →ₐ[ℝ] M₂(ℝ)` factor realizing the Wedderburn decomposition
`Cl(2, 1) ≃ₐ[ℝ] M₂(ℝ) × M₂(ℝ)`. -/
def cl21ToMat2NegHom : ClPQ 2 1 →ₐ[ℝ] Matrix (Fin 2) (Fin 2) ℝ :=
  cliffordPQLift ![-sl2H, -sl2E] ![-sl2K]
    (fun i => by fin_cases i <;> simp [sl2H_sq, sl2E_sq])
    (fun j => by fin_cases j; simp [sl2K_sq])
    (fun i₁ i₂ h => by
      fin_cases i₁ <;> fin_cases i₂
      · exact absurd rfl h
      · simp [neg_mul_neg, sl2H_sl2E_anticomm]
      · simp [neg_mul_neg, add_comm (sl2E * sl2H), sl2H_sl2E_anticomm]
      · exact absurd rfl h)
    (fun j₁ j₂ h => by fin_cases j₁; fin_cases j₂; exact absurd rfl h)
    (fun i j => by
      fin_cases i <;> fin_cases j <;> simp [sl2H_sl2K_anticomm, sl2E_sl2K_anticomm])

private lemma cl21ToMat2Hom_basis (M : Matrix (Fin 2) (Fin 2) ℝ) :
    ∃ x : ClPQ 2 1, cl21ToMat2Hom x = M := by
  let e0 : ClPQ 2 1 := CliffordAlgebra.ι (realQuad 2 1) (Pi.single 0 1, 0)
  let e1 : ClPQ 2 1 := CliffordAlgebra.ι (realQuad 2 1) (Pi.single 1 1, 0)
  let e2 : ClPQ 2 1 := CliffordAlgebra.ι (realQuad 2 1) (0, Pi.single 0 1)
  have h0 : cl21ToMat2Hom e0 = sl2H := by
    simp [cl21ToMat2Hom, cliffordPQLift, CliffordAlgebra.lift_ι_apply, e0, Fin.sum_univ_two]
  have h1 : cl21ToMat2Hom e1 = sl2E := by
    simp [cl21ToMat2Hom, cliffordPQLift, CliffordAlgebra.lift_ι_apply, e1, Fin.sum_univ_two]
  have h2 : cl21ToMat2Hom e2 = sl2K := by
    simp [cl21ToMat2Hom, cliffordPQLift, CliffordAlgebra.lift_ι_apply, e2]
  let x : ClPQ 2 1 :=
    ((M 0 0 + M 1 1) / 2) • (1 : ClPQ 2 1) +
    ((M 0 0 - M 1 1) / 2) • e0 +
    ((M 0 1 + M 1 0) / 2) • e1 +
    ((M 0 1 - M 1 0) / 2) • e2
  refine ⟨x, ?_⟩
  simp only [x, map_add, map_smul, map_one, h0, h1, h2]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [sl2H, sl2E, sl2K] <;> ring

theorem cl21ToMat2Hom_surjective : Function.Surjective cl21ToMat2Hom :=
  cl21ToMat2Hom_basis

/-- Full Wedderburn algebra equivalence `Cl(2, 1) ≃ₐ[ℝ] M₂(ℝ) × M₂(ℝ)` (`dim = 8 = 4 + 4`). -/
def cl21EquivMat2Prod :
    ClPQ 2 1 ≃ₐ[ℝ] Matrix (Fin 2) (Fin 2) ℝ × Matrix (Fin 2) (Fin 2) ℝ :=
  let φ : ClPQ 2 1 →ₐ[ℝ] Matrix (Fin 2) (Fin 2) ℝ × Matrix (Fin 2) (Fin 2) ℝ :=
    AlgHom.prod cl21ToMat2Hom cl21ToMat2NegHom
  have hsurj : Function.Surjective φ := by
    intro ⟨A, B⟩
    let e0 : ClPQ 2 1 := CliffordAlgebra.ι (realQuad 2 1) (Pi.single 0 1, 0)
    let e1 : ClPQ 2 1 := CliffordAlgebra.ι (realQuad 2 1) (Pi.single 1 1, 0)
    let e2 : ClPQ 2 1 := CliffordAlgebra.ι (realQuad 2 1) (0, Pi.single 0 1)
    let ω : ClPQ 2 1 := e0 * e1 * e2
    have hp0 : cl21ToMat2Hom e0 = sl2H := by
      simp [cl21ToMat2Hom, cliffordPQLift, CliffordAlgebra.lift_ι_apply, e0, Fin.sum_univ_two]
    have hp1 : cl21ToMat2Hom e1 = sl2E := by
      simp [cl21ToMat2Hom, cliffordPQLift, CliffordAlgebra.lift_ι_apply, e1, Fin.sum_univ_two]
    have hp2 : cl21ToMat2Hom e2 = sl2K := by
      simp [cl21ToMat2Hom, cliffordPQLift, CliffordAlgebra.lift_ι_apply, e2]
    have hm0 : cl21ToMat2NegHom e0 = -sl2H := by
      simp [cl21ToMat2NegHom, cliffordPQLift, CliffordAlgebra.lift_ι_apply, e0, Fin.sum_univ_two]
    have hm1 : cl21ToMat2NegHom e1 = -sl2E := by
      simp [cl21ToMat2NegHom, cliffordPQLift, CliffordAlgebra.lift_ι_apply, e1, Fin.sum_univ_two]
    have hm2 : cl21ToMat2NegHom e2 = -sl2K := by
      simp [cl21ToMat2NegHom, cliffordPQLift, CliffordAlgebra.lift_ι_apply, e2]
    have hω_pos : cl21ToMat2Hom ω = -1 := by
      simp only [ω, map_mul, hp0, hp1, hp2]
      ext i j; fin_cases i <;> fin_cases j <;>
        simp [sl2H, sl2E, sl2K, Matrix.mul_apply, Fin.sum_univ_two]
    have hω_neg : cl21ToMat2NegHom ω = 1 := by
      simp only [ω, map_mul, hm0, hm1, hm2]
      ext i j; fin_cases i <;> fin_cases j <;>
        simp [sl2H, sl2E, sl2K, Matrix.mul_apply, Fin.sum_univ_two]
    let pPos : ClPQ 2 1 := (1 / 2 : ℝ) • ((1 : ClPQ 2 1) - ω)
    let pNeg : ClPQ 2 1 := (1 / 2 : ℝ) • ((1 : ClPQ 2 1) + ω)
    have hpPos : φ pPos = (1, 0) := by
      apply Prod.ext
      · change cl21ToMat2Hom pPos = 1
        dsimp [pPos]
        rw [map_smul, map_sub, map_one, hω_pos]
        ext i j; fin_cases i <;> fin_cases j <;> simp <;> norm_num
      · change cl21ToMat2NegHom pPos = 0
        dsimp [pPos]
        rw [map_smul, map_sub, map_one, hω_neg]
        simp
    have hpNeg : φ pNeg = (0, 1) := by
      apply Prod.ext
      · change cl21ToMat2Hom pNeg = 0
        dsimp [pNeg]
        rw [map_smul, map_add, map_one, hω_pos]
        simp
      · change cl21ToMat2NegHom pNeg = 1
        dsimp [pNeg]
        rw [map_smul, map_add, map_one, hω_neg]
        ext i j; fin_cases i <;> fin_cases j <;> simp <;> norm_num
    have hA_pre : ∃ xA : ClPQ 2 1, cl21ToMat2Hom xA = A := cl21ToMat2Hom_surjective A
    have hB_pre : ∃ xB : ClPQ 2 1, cl21ToMat2NegHom xB = B := by
      obtain ⟨y, hy⟩ := cl21ToMat2Hom_surjective B
      -- Use explicit basis for M₂(ℝ) in cl21ToMat2NegHom directly:
      refine ⟨((B 0 0 + B 1 1) / 2) • 1 - ((B 0 0 - B 1 1) / 2) • e0 -
        ((B 0 1 + B 1 0) / 2) • e1 - ((B 0 1 - B 1 0) / 2) • e2, ?_⟩
      simp only [map_sub, map_smul, map_one, hm0, hm1, hm2]
      ext i j; fin_cases i <;> fin_cases j <;> simp [sl2H, sl2E, sl2K] <;> ring
    rcases hA_pre with ⟨xA, hxA⟩
    rcases hB_pre with ⟨xB, hxB⟩
    refine ⟨xA * pPos + xB * pNeg, ?_⟩
    have hφA : φ (xA * pPos) = (A, 0) := by
      rw [map_mul, hpPos]
      ext <;> simp [φ, hxA]
    have hφB : φ (xB * pNeg) = (0, B) := by
      rw [map_mul, hpNeg]
      ext <;> simp [φ, hxB]
    rw [map_add, hφA, hφB]
    ext <;> simp
  have hfin : Module.finrank ℝ (ClPQ 2 1) =
      Module.finrank ℝ (Matrix (Fin 2) (Fin 2) ℝ × Matrix (Fin 2) (Fin 2) ℝ) := by
    rw [(clPQ_finrank 2 1).2, Module.finrank_prod, Module.finrank_matrix,
      Fintype.card_fin, Module.finrank_self]
    norm_num
  haveI : FiniteDimensional ℝ (ClPQ 2 1) := (clPQ_finrank 2 1).1
  have hinj : Function.Injective φ :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (f := φ.toLinearMap) hfin).mpr hsurj
  AlgEquiv.ofBijective φ ⟨hinj, hsurj⟩

/-! ### 2.2 `SL(2, ℂ) → SO(3, 1)` -/

/-- Spinor Lorentz action of `SL(2, ℂ)` on `2 × 2` complex Hermitian matrices: `X ↦ M X Mᴴ`. -/
def sl2cLorentzAction (M : Matrix.SpecialLinearGroup (Fin 2) ℂ)
    (X : Matrix (Fin 2) (Fin 2) ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  M.1 * X * M.1ᴴ

theorem sl2cLorentzAction_one (X : Matrix (Fin 2) (Fin 2) ℂ) :
    sl2cLorentzAction 1 X = X := by
  simp [sl2cLorentzAction]

theorem sl2cLorentzAction_mul (M N : Matrix.SpecialLinearGroup (Fin 2) ℂ)
    (X : Matrix (Fin 2) (Fin 2) ℂ) :
    sl2cLorentzAction (M * N) X = sl2cLorentzAction M (sl2cLorentzAction N X) := by
  simp only [sl2cLorentzAction, Matrix.SpecialLinearGroup.coe_mul,
    Matrix.conjTranspose_mul, Matrix.mul_assoc]

theorem sl2cLorentzAction_isHermitian (M : Matrix.SpecialLinearGroup (Fin 2) ℂ)
    {X : Matrix (Fin 2) (Fin 2) ℂ} (hX : X.IsHermitian) :
    (sl2cLorentzAction M X).IsHermitian := by
  change (M.1 * X * M.1ᴴ)ᴴ = M.1 * X * M.1ᴴ
  rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
    hX.eq, Matrix.mul_assoc]

theorem sl2cLorentzAction_det (M : Matrix.SpecialLinearGroup (Fin 2) ℂ)
    (X : Matrix (Fin 2) (Fin 2) ℂ) :
    (sl2cLorentzAction M X).det = X.det := by
  unfold sl2cLorentzAction
  rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_conjTranspose, M.prop, star_one, one_mul, mul_one]

/-- Minkowski `(1, 3)` quadratic form `t² - x² - y² - z²` on `Fin 4 → ℝ`. -/
def minkowskiQuadForm : QuadraticForm ℝ (Fin 4 → ℝ) :=
  QuadraticMap.weightedSumSquares ℝ ![1, -1, -1, -1]

theorem minkowskiQuadForm_apply (v : Fin 4 → ℝ) :
    minkowskiQuadForm v = v 0 * v 0 - v 1 * v 1 - v 2 * v 2 - v 3 * v 3 := by
  simp [minkowskiQuadForm, QuadraticMap.weightedSumSquares_apply, Fin.sum_univ_four]
  ring

/-- Hermitian `2 × 2` Minkowski spinor matrix `t I + x σ₁ + y σ₂ + z σ₃`. -/
def minkowskiHermitian (v : Fin 4 → ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  !![(v 0 + v 3 : ℂ), (v 1 : ℂ) - (v 2 : ℂ) * Complex.I;
     (v 1 : ℂ) + (v 2 : ℂ) * Complex.I, (v 0 - v 3 : ℂ)]

theorem minkowskiHermitian_isHermitian (v : Fin 4 → ℝ) :
    (minkowskiHermitian v).IsHermitian := by
  change (minkowskiHermitian v)ᴴ = minkowskiHermitian v
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [minkowskiHermitian, Matrix.conjTranspose_apply, Complex.star_def, sub_eq_add_neg]

theorem minkowskiHermitian_det (v : Fin 4 → ℝ) :
    (minkowskiHermitian v).det = (minkowskiQuadForm v : ℂ) := by
  rw [minkowskiQuadForm_apply]
  simp [minkowskiHermitian, Matrix.det_fin_two]
  push_cast
  have hi : Complex.I * Complex.I = -1 := Complex.I_mul_I
  calc ((v 0 : ℂ) + (v 3 : ℂ)) * ((v 0 : ℂ) - (v 3 : ℂ)) -
        ((v 1 : ℂ) - (v 2 : ℂ) * Complex.I) * ((v 1 : ℂ) + (v 2 : ℂ) * Complex.I)
      = (v 0 : ℂ) * (v 0 : ℂ) - (v 3 : ℂ) * (v 3 : ℂ) -
          ((v 1 : ℂ) * (v 1 : ℂ) - (v 2 : ℂ) * (v 2 : ℂ) * (Complex.I * Complex.I)) := by ring
    _ = (v 0 : ℂ) * (v 0 : ℂ) - (v 1 : ℂ) * (v 1 : ℂ) -
          (v 2 : ℂ) * (v 2 : ℂ) - (v 3 : ℂ) * (v 3 : ℂ) := by rw [hi]; ring

/-- Coordinate inverse from `2 × 2` Hermitian matrices to `Fin 4 → ℝ`. -/
def hermitianCoords (X : Matrix (Fin 2) (Fin 2) ℂ) : Fin 4 → ℝ :=
  ![((X 0 0 + X 1 1).re) / 2,
    ((X 0 1 + X 1 0).re) / 2,
    ((X 1 0 - X 0 1).im) / 2,
    ((X 0 0 - X 1 1).re) / 2]

theorem hermitianCoords_minkowskiHermitian (v : Fin 4 → ℝ) :
    hermitianCoords (minkowskiHermitian v) = v := by
  ext i
  fin_cases i <;>
    simp [hermitianCoords, minkowskiHermitian] <;> ring

theorem minkowskiHermitian_hermitianCoords {X : Matrix (Fin 2) (Fin 2) ℂ}
    (hX : X.IsHermitian) :
    minkowskiHermitian (hermitianCoords X) = X := by
  have h00 : (X 0 0).im = 0 := by
    have h := congrArg Complex.im (congrFun (congrFun hX.eq 0) 0)
    simp [Matrix.conjTranspose_apply] at h; linarith
  have h11 : (X 1 1).im = 0 := by
    have h := congrArg Complex.im (congrFun (congrFun hX.eq 1) 1)
    simp [Matrix.conjTranspose_apply] at h; linarith
  have h10 : star (X 0 1) = X 1 0 := by
    simpa [Matrix.conjTranspose_apply] using congrFun (congrFun hX.eq 1) 0
  have h10re : (X 1 0).re = (X 0 1).re := by
    simpa [Complex.star_def] using congrArg Complex.re h10.symm
  have h10im : (X 1 0).im = -(X 0 1).im := by
    simpa [Complex.star_def] using congrArg Complex.im h10.symm
  ext i j
  fin_cases i <;> fin_cases j <;> apply Complex.ext <;>
    simp [minkowskiHermitian, hermitianCoords, h00, h11, h10re, h10im] <;> ring

/-- Linear map on Minkowski `Fin 4 → ℝ` induced by `SL(2, ℂ)` action `M X Mᴴ`. -/
def sl2cLorentzVecMap (M : Matrix.SpecialLinearGroup (Fin 2) ℂ) :
    (Fin 4 → ℝ) →ₗ[ℝ] (Fin 4 → ℝ) where
  toFun v := hermitianCoords (sl2cLorentzAction M (minkowskiHermitian v))
  map_add' u v := by
    have hadd : minkowskiHermitian (u + v) = minkowskiHermitian u + minkowskiHermitian v := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [minkowskiHermitian] <;> ring
    have hact : sl2cLorentzAction M (minkowskiHermitian (u + v)) =
        sl2cLorentzAction M (minkowskiHermitian u) + sl2cLorentzAction M (minkowskiHermitian v) := by
      simp [sl2cLorentzAction, hadd, Matrix.mul_add, Matrix.add_mul]
    rw [hact]
    ext i
    fin_cases i <;> simp [hermitianCoords] <;> ring
  map_smul' c v := by
    have hsm : minkowskiHermitian (c • v) = (c : ℂ) • minkowskiHermitian v := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [minkowskiHermitian] <;> ring
    have hact : sl2cLorentzAction M (minkowskiHermitian (c • v)) =
        (c : ℂ) • sl2cLorentzAction M (minkowskiHermitian v) := by
      simp [sl2cLorentzAction, hsm, Matrix.mul_smul, Matrix.smul_mul]
    rw [hact]
    ext i
    fin_cases i <;> simp [hermitianCoords] <;> ring

theorem sl2cLorentzVecMap_preserves_minkowski (M : Matrix.SpecialLinearGroup (Fin 2) ℂ)
    (v : Fin 4 → ℝ) :
    minkowskiQuadForm (sl2cLorentzVecMap M v) = minkowskiQuadForm v := by
  have hc : (minkowskiQuadForm (sl2cLorentzVecMap M v) : ℂ) = (minkowskiQuadForm v : ℂ) := by
    rw [← minkowskiHermitian_det, ← minkowskiHermitian_det]
    dsimp [sl2cLorentzVecMap]
    rw [minkowskiHermitian_hermitianCoords
      (sl2cLorentzAction_isHermitian M (minkowskiHermitian_isHermitian v)),
      sl2cLorentzAction_det]
  exact Complex.ofReal_injective hc

/-- Explicit Cartan spin homomorphism `SL(2, ℂ) →* O(1, 3)` (`minkowskiQuadForm`). -/
def sl2cToO13Hom :
    Matrix.SpecialLinearGroup (Fin 2) ℂ →* minkowskiQuadForm.IsometryEquiv minkowskiQuadForm where
  toFun M :=
    { toLinearEquiv :=
        { toFun := sl2cLorentzVecMap M
          invFun := sl2cLorentzVecMap M⁻¹
          map_add' := (sl2cLorentzVecMap M).map_add
          map_smul' := (sl2cLorentzVecMap M).map_smul
          left_inv := fun v => by
            dsimp [sl2cLorentzVecMap]
            rw [minkowskiHermitian_hermitianCoords
                (sl2cLorentzAction_isHermitian M (minkowskiHermitian_isHermitian v)),
              ← sl2cLorentzAction_mul, inv_mul_cancel, sl2cLorentzAction_one,
              hermitianCoords_minkowskiHermitian]
          right_inv := fun v => by
            dsimp [sl2cLorentzVecMap]
            rw [minkowskiHermitian_hermitianCoords
                (sl2cLorentzAction_isHermitian M⁻¹ (minkowskiHermitian_isHermitian v)),
              ← sl2cLorentzAction_mul, mul_inv_cancel, sl2cLorentzAction_one,
              hermitianCoords_minkowskiHermitian] }
      map_app' := sl2cLorentzVecMap_preserves_minkowski M }
  map_one' := by
    apply DFunLike.ext
    intro v
    change hermitianCoords (sl2cLorentzAction 1 (minkowskiHermitian v)) = v
    rw [sl2cLorentzAction_one, hermitianCoords_minkowskiHermitian]
  map_mul' M N := by
    apply DFunLike.ext
    intro v
    change hermitianCoords (sl2cLorentzAction (M * N) (minkowskiHermitian v)) =
      hermitianCoords (sl2cLorentzAction M (minkowskiHermitian
        (hermitianCoords (sl2cLorentzAction N (minkowskiHermitian v)))))
    rw [sl2cLorentzAction_mul, minkowskiHermitian_hermitianCoords
      (sl2cLorentzAction_isHermitian N (minkowskiHermitian_isHermitian v))]

/-- Cross-lane connection to `CayleyPenroseCompactification`: every `SL(2, ℂ)`-boosted
Minkowski matrix `M * minkowskiHermitian v * Mᴴ` compactifies via `cayleyPenrose` into `U(2)`,
and bridges `ComplexSL2IwasawaAndHyperbolicPolar.ComplexSL2KAN`. -/
theorem sl2cLorentz_cayleyPenrose_unitary (M : Matrix.SpecialLinearGroup (Fin 2) ℂ)
    (v : Fin 4 → ℝ) :
    InfoGeometry.Twistor.CayleyPenroseCompactification.cayleyPenrose
        (sl2cLorentzAction M (minkowskiHermitian v)) ∈ Matrix.unitaryGroup (Fin 2) ℂ ∧
      (sl2cLorentzAction M (minkowskiHermitian v)).det = (minkowskiQuadForm v : ℂ) := by
  refine ⟨InfoGeometry.Twistor.CayleyPenroseCompactification.cayleyPenrose_mem_unitaryGroup
    (sl2cLorentzAction_isHermitian M (minkowskiHermitian_isHermitian v)), ?_⟩
  rw [sl2cLorentzAction_det, minkowskiHermitian_det]

theorem sl2c_iwasawa_lorentz_det_pres (I : InfoGeometry.Algebra.ComplexSL2IwasawaAndHyperbolicPolar.ComplexSL2KAN)
    (v : Fin 4 → ℝ) :
    (I.product * minkowskiHermitian v * I.productᴴ).det = (minkowskiQuadForm v : ℂ) := by
  have hprod_det : I.product.det = 1 := by
    dsimp [InfoGeometry.Algebra.ComplexSL2IwasawaAndHyperbolicPolar.ComplexSL2KAN.product,
      InfoGeometry.Algebra.ComplexSL2IwasawaAndHyperbolicPolar.ComplexSL2KAN.A_mat,
      InfoGeometry.Algebra.ComplexSL2IwasawaAndHyperbolicPolar.ComplexSL2KAN.N_mat]
    rw [Matrix.det_mul, Matrix.det_mul, I.k_det]
    simp only [Matrix.det_fin_two, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
    have ha_ne : (I.a : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr I.a_pos.ne'
    field_simp [ha_ne]
    ring
  rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_conjTranspose, hprod_det, star_one,
    one_mul, mul_one, minkowskiHermitian_det]

/-! ### 2.3 `Sp(4, ℝ) → SO(3, 2)` -/

/-- Canonical symplectic form `Ω₄ = [[0, I₂], [-I₂, 0]]` on `ℝ⁴`. -/
def sp4Omega : Matrix (Fin 4) (Fin 4) ℝ :=
  !![0, 0, 1, 0;
     0, 0, 0, 1;
    -1, 0, 0, 0;
     0, -1, 0, 0]

theorem sp4Omega_transpose : sp4Omegaᵀ = -sp4Omega := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [sp4Omega]

theorem sp4Omega_sq : sp4Omega * sp4Omega = -1 := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [sp4Omega, Matrix.mul_apply, Fin.sum_univ_four]

/-- Real symplectic group `Sp(4, ℝ) = { M ∈ M₄(ℝ) | Mᵀ Ω₄ M = Ω₄ }`. -/
@[ext]
structure Sp4Group where
  val : Matrix (Fin 4) (Fin 4) ℝ
  symp : valᵀ * sp4Omega * val = sp4Omega

instance : Inhabited Sp4Group :=
  ⟨⟨1, by simp⟩⟩

/-- Explicit symplectic inverse `M⁻¹ = -Ω₄ Mᵀ Ω₄` in `Sp(4, ℝ)`. -/
def Sp4Group.sympInv (M : Sp4Group) : Matrix (Fin 4) (Fin 4) ℝ :=
  -sp4Omega * M.valᵀ * sp4Omega

theorem Sp4Group.sympInv_mul (M : Sp4Group) : M.sympInv * M.val = 1 := by
  unfold Sp4Group.sympInv
  calc (-sp4Omega * M.valᵀ * sp4Omega) * M.val
      = -sp4Omega * (M.valᵀ * sp4Omega * M.val) := by noncomm_ring
    _ = -sp4Omega * sp4Omega := by rw [M.symp]
    _ = -(sp4Omega * sp4Omega) := by noncomm_ring
    _ = -(-1) := by rw [sp4Omega_sq]
    _ = 1 := neg_neg 1

theorem Sp4Group.mul_sympInv (M : Sp4Group) : M.val * M.sympInv = 1 :=
  mul_eq_one_comm.mp M.sympInv_mul

theorem Sp4Group.symp_right (M : Sp4Group) : M.val * sp4Omega * M.valᵀ = sp4Omega := by
  have h2 : -(M.val * sp4Omega * M.valᵀ * sp4Omega) = 1 := by
    simpa [Sp4Group.sympInv, Matrix.mul_assoc] using M.mul_sympInv
  have h3 := congrArg (· * sp4Omega) h2
  simpa only [Matrix.one_mul, Matrix.neg_mul, Matrix.mul_assoc, sp4Omega_sq,
    Matrix.mul_neg, Matrix.mul_one, neg_neg] using h3

/-- Real `(3, 2)` quadratic form `x₀² + x₁² + x₂² - y₀² - y₁²` on `Fin 5 → ℝ`. -/
def so32Form : QuadraticForm ℝ (Fin 5 → ℝ) :=
  QuadraticMap.weightedSumSquares ℝ ![1, 1, 1, -1, -1]

theorem so32Form_apply (v : Fin 5 → ℝ) :
    so32Form v = v 0 * v 0 + v 1 * v 1 + v 2 * v 2 - v 3 * v 3 - v 4 * v 4 := by
  simp [so32Form, QuadraticMap.weightedSumSquares_apply, Fin.sum_univ_five]
  ring

/-- Symplectic-traceless skew `4×4` matrix parameterized by `v : Fin 5 → ℝ` in the
`(e₀₁ ± e₂₃, e₀₃ ± e₁₂, e₀₂ - e₁₃)` basis (where `Tr(Ω₄ A) = 0`). -/
def sp4SkewOfVec (v : Fin 5 → ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  !![0, v 0 + v 3, v 1, v 2 + v 4;
     -(v 0 + v 3), 0, v 2 - v 4, -v 1;
     -v 1, -(v 2 - v 4), 0, v 0 - v 3;
     -(v 2 + v 4), v 1, -(v 0 - v 3), 0]

theorem sp4SkewOfVec_skew (v : Fin 5 → ℝ) : (sp4SkewOfVec v)ᵀ = -(sp4SkewOfVec v) := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [sp4SkewOfVec]

theorem sp4SkewOfVec_symp_trace (v : Fin 5 → ℝ) :
    (sp4Omega * sp4SkewOfVec v).trace = 0 := by
  simp [sp4Omega, sp4SkewOfVec, Matrix.trace, Fin.sum_univ_four]

/-- Pfaffian invariant on `sp4SkewOfVec v`: `-Pf(A) = so32Form v`. -/
theorem sp4SkewOfVec_pfaffian (v : Fin 5 → ℝ) :
    -(sp4SkewOfVec v 0 1 * sp4SkewOfVec v 2 3 -
      sp4SkewOfVec v 0 2 * sp4SkewOfVec v 1 3 +
      sp4SkewOfVec v 0 3 * sp4SkewOfVec v 1 2) = -so32Form v := by
  rw [so32Form_apply]
  simp [sp4SkewOfVec]
  ring

/-- Coordinate extraction from symplectic-traceless skew `4×4` matrices to `Fin 5 → ℝ`. -/
def vecOfSp4Skew (A : Matrix (Fin 4) (Fin 4) ℝ) : Fin 5 → ℝ :=
  ![(A 0 1 + A 2 3) / 2, (A 0 2 - A 1 3) / 2, (A 0 3 + A 1 2) / 2,
    (A 0 1 - A 2 3) / 2, (A 0 3 - A 1 2) / 2]

theorem vecOfSp4Skew_sp4SkewOfVec (v : Fin 5 → ℝ) :
    vecOfSp4Skew (sp4SkewOfVec v) = v := by
  ext i; fin_cases i <;> simp [vecOfSp4Skew, sp4SkewOfVec] <;> ring

theorem sp4SkewOfVec_vecOfSp4Skew {A : Matrix (Fin 4) (Fin 4) ℝ}
    (hskew : Aᵀ = -A) (htr : (sp4Omega * A).trace = 0) :
    sp4SkewOfVec (vecOfSp4Skew A) = A := by
  have hdiag : ∀ i : Fin 4, A i i = 0 := by
    intro i
    have hi := congrFun (congrFun hskew i) i
    simp only [Matrix.transpose_apply, Matrix.neg_apply] at hi
    linarith
  have hsym : ∀ i j : Fin 4, A j i = -A i j := fun i j => by
    have hij := congrFun (congrFun hskew i) j
    simp only [Matrix.transpose_apply, Matrix.neg_apply] at hij
    exact hij
  have h02_13 : A 0 2 + A 1 3 = 0 := by
    have htr' := htr
    simp [sp4Omega, Matrix.trace, Matrix.vecMul, dotProduct, Fin.sum_univ_four] at htr'
    linarith [htr', hsym 2 0, hsym 3 1]
  have h20_31 : A 2 0 + A 3 1 = 0 := by
    linarith [h02_13, hsym 2 0, hsym 3 1]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [sp4SkewOfVec, vecOfSp4Skew, hdiag, hsym 1 0, hsym 2 0, hsym 3 0,
      hsym 2 1, hsym 3 1, hsym 3 2] <;> linarith [h20_31]

/-- Congruence action of `Sp(4, ℝ)` on skew `4×4` matrices preserving `Tr(Ω₄ A) = 0`. -/
def sp4SkewAction (M : Sp4Group) (A : Matrix (Fin 4) (Fin 4) ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  M.val * A * M.valᵀ

theorem sp4SkewAction_one (A : Matrix (Fin 4) (Fin 4) ℝ) :
    sp4SkewAction ⟨1, by simp⟩ A = A := by
  simp [sp4SkewAction]

theorem sp4SkewAction_mul (M N : Sp4Group) (A : Matrix (Fin 4) (Fin 4) ℝ) :
    sp4SkewAction ⟨M.val * N.val, by
      calc (M.val * N.val)ᵀ * sp4Omega * (M.val * N.val)
          = N.valᵀ * (M.valᵀ * sp4Omega * M.val) * N.val := by
              rw [Matrix.transpose_mul]; noncomm_ring
        _ = N.valᵀ * sp4Omega * N.val := by rw [M.symp]
        _ = sp4Omega := N.symp⟩ A =
      sp4SkewAction M (sp4SkewAction N A) := by
  simp [sp4SkewAction, Matrix.transpose_mul, Matrix.mul_assoc]

theorem sp4SkewAction_skew (M : Sp4Group) {A : Matrix (Fin 4) (Fin 4) ℝ} (hA : Aᵀ = -A) :
    (sp4SkewAction M A)ᵀ = -(sp4SkewAction M A) := by
  simp [sp4SkewAction, Matrix.transpose_mul, hA, Matrix.mul_assoc]

theorem sp4SkewAction_symp_trace (M : Sp4Group) {A : Matrix (Fin 4) (Fin 4) ℝ}
    (htr : (sp4Omega * A).trace = 0) :
    (sp4Omega * sp4SkewAction M A).trace = 0 := by
  unfold sp4SkewAction
  have h1 : (sp4Omega * (M.val * A * M.valᵀ)).trace =
      ((M.valᵀ * sp4Omega * M.val) * A).trace := by
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc,
      Matrix.trace_mul_comm (sp4Omega * M.val * A) M.valᵀ, Matrix.mul_assoc, Matrix.mul_assoc]
    congr 1; noncomm_ring
  rw [h1, M.symp, htr]

section UniversalPfaffian4

/-- Hodge dual `*(B)` on skew-symmetric `4×4` matrices over any commutative ring `R`. -/
def hodgeStar4 {R : Type*} [CommRing R] (B : Matrix (Fin 4) (Fin 4) R) :
    Matrix (Fin 4) (Fin 4) R :=
  !![0,       B 2 3,   -(B 1 3), B 1 2;
     -(B 2 3), 0,       B 0 3,   -(B 0 2);
     B 1 3,   -(B 0 3), 0,       B 0 1;
     -(B 1 2), B 0 2,   -(B 0 1), 0]

/-- Pfaffian `B₀₁ B₂₃ - B₀₂ B₁₃ + B₀₃ B₁₂` of a skew-symmetric `4×4` matrix. -/
def pfaffian4 {R : Type*} [CommRing R] (B : Matrix (Fin 4) (Fin 4) R) : R :=
  B 0 1 * B 2 3 - B 0 2 * B 1 3 + B 0 3 * B 1 2

theorem hodgeStar4_skew {R : Type*} [CommRing R] (B : Matrix (Fin 4) (Fin 4) R) :
    (hodgeStar4 B)ᵀ = -hodgeStar4 B := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [hodgeStar4]

theorem hodgeStar4_add {R : Type*} [CommRing R] (A B : Matrix (Fin 4) (Fin 4) R) :
    hodgeStar4 (A + B) = hodgeStar4 A + hodgeStar4 B := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [hodgeStar4] <;> ring

theorem hodgeStar4_smul {R : Type*} [CommRing R] (c : R) (B : Matrix (Fin 4) (Fin 4) R) :
    hodgeStar4 (c • B) = c • hodgeStar4 B := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [hodgeStar4] <;> ring

theorem trace_mul_hodgeStar4_of_skew {R : Type*} [CommRing R]
    {B : Matrix (Fin 4) (Fin 4) R}
    (hdiag : ∀ i : Fin 4, B i i = 0)
    (hsym : ∀ i j : Fin 4, B j i = -B i j) :
    (B * hodgeStar4 B).trace = -(4 : R) * pfaffian4 B := by
  simp [hodgeStar4, pfaffian4, Matrix.trace, Matrix.mul_apply, Fin.sum_univ_four,
    hdiag 0, hdiag 1, hdiag 2, hdiag 3, hsym 1 0, hsym 2 0, hsym 3 0,
    hsym 2 1, hsym 3 1, hsym 3 2]
  ring

private def skewBasis4 {R : Type*} [CommRing R] (i j : Fin 4) : Matrix (Fin 4) (Fin 4) R :=
  Matrix.single i j 1 - Matrix.single j i 1

private def det4ColsExpr {R : Type*} [CommRing R] (x y u v : Fin 4 → R) : R :=
  (x 0 * y 1 - x 1 * y 0) * (u 2 * v 3 - u 3 * v 2) -
  (x 0 * y 2 - x 2 * y 0) * (u 1 * v 3 - u 3 * v 1) +
  (x 0 * y 3 - x 3 * y 0) * (u 1 * v 2 - u 2 * v 1) +
  (x 1 * y 2 - x 2 * y 1) * (u 0 * v 3 - u 3 * v 0) -
  (x 1 * y 3 - x 3 * y 1) * (u 0 * v 2 - u 2 * v 0) +
  (x 2 * y 3 - x 3 * y 2) * (u 0 * v 1 - u 1 * v 0)

private lemma det_of_fourCols {R : Type*} [CommRing R] (x y u v : Fin 4 → R) :
    (Matrix.of fun r (k : Fin 4) => ![x, y, u, v] k r).det = det4ColsExpr x y u v := by
  rw [Matrix.det_succ_row_zero]
  simp only [Fin.sum_univ_four, Matrix.det_fin_three, Matrix.submatrix_apply,
    Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.cons_val_three, Fin.succAbove]
  norm_num [Fin.lt_def]
  dsimp [det4ColsExpr]
  ring

private def colSelect4 {R : Type*} [CommRing R] (p q i j : Fin 4) : Matrix (Fin 4) (Fin 4) R :=
  Matrix.of fun r k => if r = ![p, q, i, j] k then 1 else 0

set_option maxHeartbeats 400000 in
private lemma det_colSelect4_eq_hodge {R : Type*} [CommRing R]
    (i j p q : Fin 4) (hij : i < j) :
    (colSelect4 (R := R) p q i j).det = hodgeStar4 (skewBasis4 i j) p q := by
  have hcol : colSelect4 (R := R) p q i j =
      Matrix.of (fun r k => ![fun r : Fin 4 => if r = p then (1 : R) else 0,
                               fun r : Fin 4 => if r = q then (1 : R) else 0,
                               fun r : Fin 4 => if r = i then (1 : R) else 0,
                               fun r : Fin 4 => if r = j then (1 : R) else 0] k r) := by
    ext r k
    fin_cases k <;> simp [colSelect4, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.cons_val_three] <;> rfl
  rw [hcol, det_of_fourCols]
  fin_cases i <;> fin_cases j <;>
    first
    | exact False.elim (by simp [Fin.lt_def] at hij; omega)
    | (fin_cases p <;> fin_cases q <;>
        simp [det4ColsExpr, hodgeStar4, skewBasis4, Matrix.sub_apply, Matrix.single_apply])

private lemma transpose_mul_hodgeStar4_skewBasis4 {R : Type*} [CommRing R]
    (M : Matrix (Fin 4) (Fin 4) R) (i j : Fin 4) (hij : i < j) :
    Mᵀ * hodgeStar4 (M * skewBasis4 i j * Mᵀ) * M = M.det • hodgeStar4 (skewBasis4 i j) := by
  ext p q
  have hmul_det : M.det * (colSelect4 (R := R) p q i j).det =
      (M * colSelect4 (R := R) p q i j).det := (Matrix.det_mul M (colSelect4 p q i j)).symm
  have hmat : M * colSelect4 (R := R) p q i j =
      Matrix.of (fun r k => ![fun r => M r p, fun r => M r q, fun r => M r i, fun r => M r j] k r) := by
    ext r k
    fin_cases k <;>
      (simp [colSelect4, Matrix.mul_apply, Fin.sum_univ_four]
       first | (fin_cases p <;> simp) | (fin_cases q <;> simp) |
         (fin_cases i <;> simp) | (fin_cases j <;> simp))
  have hdet_eq : (M * colSelect4 (R := R) p q i j).det =
      det4ColsExpr (fun r => M r p) (fun r => M r q) (fun r => M r i) (fun r => M r j) := by
    rw [hmat, det_of_fourCols]
  have hlhs : (Mᵀ * hodgeStar4 (M * skewBasis4 (R := R) i j * Mᵀ) * M) p q =
      det4ColsExpr (fun r => M r p) (fun r => M r q) (fun r => M r i) (fun r => M r j) := by
    have hA : ∀ c d : Fin 4, (M * skewBasis4 (R := R) i j * Mᵀ) c d = M c i * M d j - M c j * M d i := by
      intro c d
      rw [skewBasis4, Matrix.mul_sub, Matrix.sub_mul, Matrix.sub_apply]
      simp [Matrix.mul_apply, Matrix.single_apply, ite_and]
    simp [Matrix.mul_apply, hodgeStar4, hA, det4ColsExpr, Fin.sum_univ_four]
    ring
  rw [hlhs, ← hdet_eq, ← hmul_det, det_colSelect4_eq_hodge i j p q hij, Matrix.smul_apply,
    smul_eq_mul]

private lemma skew_diag_zero {R : Type*} [CommRing R] [IsDomain R] [CharZero R]
    {B : Matrix (Fin 4) (Fin 4) R} (hB : Bᵀ = -B) (i : Fin 4) : B i i = 0 := by
  have hi : B i i = -B i i := by
    simpa [Matrix.transpose_apply, Matrix.neg_apply] using congrFun (congrFun hB i) i
  have h2 : (2 : R) * B i i = 0 := by
    calc (2 : R) * B i i = B i i + B i i := two_mul _
      _ = B i i + -B i i := by rw [← hi]
      _ = 0 := add_neg_cancel _
  exact (mul_eq_zero.mp h2).resolve_left (by norm_num)

private lemma skew_decomp4 {R : Type*} [CommRing R] [IsDomain R] [CharZero R]
    {B : Matrix (Fin 4) (Fin 4) R} (hB : Bᵀ = -B) :
    B = B 0 1 • skewBasis4 0 1 + B 0 2 • skewBasis4 0 2 + B 0 3 • skewBasis4 0 3 +
        B 1 2 • skewBasis4 1 2 + B 1 3 • skewBasis4 1 3 + B 2 3 • skewBasis4 2 3 := by
  have hd := skew_diag_zero hB
  have hsym : ∀ i j : Fin 4, B j i = -B i j := fun i j => by
    simpa [Matrix.transpose_apply, Matrix.neg_apply] using congrFun (congrFun hB i) j
  ext r s
  fin_cases r <;> fin_cases s <;>
    simp [skewBasis4, Matrix.single_apply, hd 0, hd 1, hd 2, hd 3,
      hsym 1 0, hsym 2 0, hsym 3 0, hsym 2 1, hsym 3 1, hsym 3 2]

theorem transpose_mul_hodgeStar4_congruence {R : Type*} [CommRing R] [IsDomain R] [CharZero R]
    (M : Matrix (Fin 4) (Fin 4) R) {B : Matrix (Fin 4) (Fin 4) R} (hB : Bᵀ = -B) :
    Mᵀ * hodgeStar4 (M * B * Mᵀ) * M = M.det • hodgeStar4 B := by
  have hdec := skew_decomp4 hB
  conv_lhs => rw [hdec]
  conv_rhs => rw [hdec]
  simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul,
    hodgeStar4_add, hodgeStar4_smul, smul_add]
  rw [transpose_mul_hodgeStar4_skewBasis4 M 0 1 (by norm_num),
      transpose_mul_hodgeStar4_skewBasis4 M 0 2 (by norm_num),
      transpose_mul_hodgeStar4_skewBasis4 M 0 3 (by norm_num),
      transpose_mul_hodgeStar4_skewBasis4 M 1 2 (by norm_num),
      transpose_mul_hodgeStar4_skewBasis4 M 1 3 (by norm_num),
      transpose_mul_hodgeStar4_skewBasis4 M 2 3 (by norm_num)]
  simp only [smul_comm M.det]

theorem pfaffian4_congruence {R : Type*} [CommRing R] [IsDomain R] [CharZero R]
    (M : Matrix (Fin 4) (Fin 4) R) {B : Matrix (Fin 4) (Fin 4) R} (hB : Bᵀ = -B) :
    pfaffian4 (M * B * Mᵀ) = M.det * pfaffian4 B := by
  have hMBM_skew : (M * B * Mᵀ)ᵀ = -(M * B * Mᵀ) := by
    rw [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose, hB]
    noncomm_ring
  have hsym1 : ∀ i j : Fin 4, (M * B * Mᵀ) j i = -(M * B * Mᵀ) i j := fun i j => by
    simpa [Matrix.transpose_apply, Matrix.neg_apply] using congrFun (congrFun hMBM_skew i) j
  have hsym2 : ∀ i j : Fin 4, B j i = -B i j := fun i j => by
    simpa [Matrix.transpose_apply, Matrix.neg_apply] using congrFun (congrFun hB i) j
  have hlhs : ((M * B * Mᵀ) * hodgeStar4 (M * B * Mᵀ)).trace =
      -(4 : R) * pfaffian4 (M * B * Mᵀ) :=
    trace_mul_hodgeStar4_of_skew (skew_diag_zero hMBM_skew) hsym1
  have hrhs : (B * (Mᵀ * hodgeStar4 (M * B * Mᵀ) * M)).trace =
      -(4 : R) * (M.det * pfaffian4 B) := by
    rw [transpose_mul_hodgeStar4_congruence M hB, Matrix.mul_smul, Matrix.trace_smul,
      trace_mul_hodgeStar4_of_skew (skew_diag_zero hB) hsym2, smul_eq_mul]
    ring
  have hcyc : ((M * B * Mᵀ) * hodgeStar4 (M * B * Mᵀ)).trace =
      (B * (Mᵀ * hodgeStar4 (M * B * Mᵀ) * M)).trace := by
    calc ((M * B * Mᵀ) * hodgeStar4 (M * B * Mᵀ)).trace
        = (M * (B * (Mᵀ * hodgeStar4 (M * B * Mᵀ)))).trace := by
            congr 1; noncomm_ring
      _ = ((B * (Mᵀ * hodgeStar4 (M * B * Mᵀ))) * M).trace := Matrix.trace_mul_comm _ _
      _ = (B * (Mᵀ * hodgeStar4 (M * B * Mᵀ) * M)).trace := by
            congr 1; noncomm_ring
  rw [hcyc, hrhs] at hlhs
  have hneg : (4 : R) * pfaffian4 (M * B * Mᵀ) = (4 : R) * (M.det * pfaffian4 B) := by
    calc (4 : R) * pfaffian4 (M * B * Mᵀ)
        = -(-(4 : R) * pfaffian4 (M * B * Mᵀ)) := by ring
      _ = -(-(4 : R) * (M.det * pfaffian4 B)) := congrArg Neg.neg hlhs.symm
      _ = (4 : R) * (M.det * pfaffian4 B) := by ring
  exact mul_left_cancel₀ (by norm_num : (4 : R) ≠ 0) hneg

theorem pfaffian4_congruence_left {R : Type*} [CommRing R] [IsDomain R] [CharZero R]
    (M : Matrix (Fin 4) (Fin 4) R) {B : Matrix (Fin 4) (Fin 4) R} (hB : Bᵀ = -B) :
    pfaffian4 (Mᵀ * B * M) = M.det * pfaffian4 B := by
  have h := pfaffian4_congruence Mᵀ hB
  simpa [Matrix.transpose_transpose, Matrix.det_transpose] using h

end UniversalPfaffian4

theorem Sp4Group.det_one (M : Sp4Group) : M.val.det = 1 := by
  have hpf := pfaffian4_congruence_left M.val sp4Omega_transpose
  rw [M.symp] at hpf
  have homega : pfaffian4 sp4Omega = -1 := by
    simp [pfaffian4, sp4Omega]
  rw [homega, mul_neg_one] at hpf
  exact neg_inj.mp hpf.symm

theorem sp4SkewAction_pfaffian (M : Sp4Group) (v : Fin 5 → ℝ) :
    so32Form (vecOfSp4Skew (sp4SkewAction M (sp4SkewOfVec v))) = so32Form v := by
  have hskew : (sp4SkewAction M (sp4SkewOfVec v))ᵀ = -(sp4SkewAction M (sp4SkewOfVec v)) :=
    sp4SkewAction_skew M (sp4SkewOfVec_skew v)
  have htr : (sp4Omega * sp4SkewAction M (sp4SkewOfVec v)).trace = 0 :=
    sp4SkewAction_symp_trace M (sp4SkewOfVec_symp_trace v)
  have hback : sp4SkewOfVec (vecOfSp4Skew (sp4SkewAction M (sp4SkewOfVec v))) =
      sp4SkewAction M (sp4SkewOfVec v) :=
    sp4SkewOfVec_vecOfSp4Skew hskew htr
  have hpf1 := sp4SkewOfVec_pfaffian (vecOfSp4Skew (sp4SkewAction M (sp4SkewOfVec v)))
  have hpf2 := sp4SkewOfVec_pfaffian v
  have hcong' : pfaffian4 (sp4SkewAction M (sp4SkewOfVec v)) = pfaffian4 (sp4SkewOfVec v) := by
    unfold sp4SkewAction
    rw [pfaffian4_congruence M.val (sp4SkewOfVec_skew v), M.det_one, one_mul]
  set w := vecOfSp4Skew (sp4SkewAction M (sp4SkewOfVec v))
  have hpf1' : -pfaffian4 (sp4SkewAction M (sp4SkewOfVec v)) = -so32Form w := by
    calc -pfaffian4 (sp4SkewAction M (sp4SkewOfVec v))
        = -pfaffian4 (sp4SkewOfVec w) := by rw [← hback]
      _ = -so32Form w := sp4SkewOfVec_pfaffian w
  have hpf2' : -pfaffian4 (sp4SkewOfVec v) = -so32Form v := hpf2
  calc so32Form w
      = -(-so32Form w) := by ring
    _ = -(-pfaffian4 (sp4SkewAction M (sp4SkewOfVec v))) := by rw [hpf1']
    _ = pfaffian4 (sp4SkewAction M (sp4SkewOfVec v)) := by ring
    _ = pfaffian4 (sp4SkewOfVec v) := hcong'
    _ = -(-pfaffian4 (sp4SkewOfVec v)) := by ring
    _ = -(-so32Form v) := by rw [hpf2']
    _ = so32Form v := by ring

instance : Monoid Sp4Group where
  one := ⟨1, by simp⟩
  mul M N := ⟨M.val * N.val, by
    calc (M.val * N.val)ᵀ * sp4Omega * (M.val * N.val)
        = N.valᵀ * (M.valᵀ * sp4Omega * M.val) * N.val := by
            rw [Matrix.transpose_mul]; noncomm_ring
      _ = N.valᵀ * sp4Omega * N.val := by rw [M.symp]
      _ = sp4Omega := N.symp⟩
  one_mul M := by apply Sp4Group.ext; exact Matrix.one_mul M.val
  mul_one M := by apply Sp4Group.ext; exact Matrix.mul_one M.val
  mul_assoc M N K := by apply Sp4Group.ext; exact Matrix.mul_assoc M.val N.val K.val

private theorem sp4_sympInv_symp (M : Sp4Group) :
    M.sympInvᵀ * sp4Omega * M.sympInv = sp4Omega := by
  have hT : M.sympInvᵀ * sp4Omega = sp4Omega * M.val := by
    unfold Sp4Group.sympInv
    simp only [Matrix.transpose_mul, Matrix.transpose_neg, sp4Omega_transpose, neg_neg,
      Matrix.transpose_transpose, Matrix.mul_assoc, sp4Omega_sq, Matrix.mul_neg,
      Matrix.neg_mul, Matrix.mul_one]
  calc M.sympInvᵀ * sp4Omega * M.sympInv
      = (sp4Omega * M.val) * M.sympInv := by rw [hT]
    _ = sp4Omega * (M.val * M.sympInv) := by rw [Matrix.mul_assoc]
    _ = sp4Omega := by rw [M.mul_sympInv, Matrix.mul_one]

/-- Explicit Cartan spin homomorphism `Sp(4, ℝ) →* O(3, 2)` (`so32Form`) via congruence on
5D symplectic-traceless skew `4×4` matrices. -/
def sp4ToO32Hom : Sp4Group →* so32Form.IsometryEquiv so32Form where
  toFun M :=
    { toLinearEquiv :=
        { toFun := fun v => vecOfSp4Skew (sp4SkewAction M (sp4SkewOfVec v))
          invFun := fun v => vecOfSp4Skew (sp4SkewAction ⟨M.sympInv, sp4_sympInv_symp M⟩ (sp4SkewOfVec v))
          map_add' := fun u v => by
            have hadd : sp4SkewOfVec (u + v) = sp4SkewOfVec u + sp4SkewOfVec v := by
              ext i j; fin_cases i <;> fin_cases j <;> simp [sp4SkewOfVec] <;> ring
            simp only [sp4SkewAction, hadd, Matrix.mul_add, Matrix.add_mul]
            ext i; fin_cases i <;> simp [vecOfSp4Skew] <;> ring
          map_smul' := fun c v => by
            have hsm : sp4SkewOfVec (c • v) = c • sp4SkewOfVec v := by
              ext i j; fin_cases i <;> fin_cases j <;> simp [sp4SkewOfVec] <;> ring
            simp only [sp4SkewAction, hsm, Matrix.mul_smul, Matrix.smul_mul]
            ext i; fin_cases i <;> simp [vecOfSp4Skew] <;> ring
          left_inv := fun v => by
            have hskew : (sp4SkewAction M (sp4SkewOfVec v))ᵀ =
                -(sp4SkewAction M (sp4SkewOfVec v)) :=
              sp4SkewAction_skew M (sp4SkewOfVec_skew v)
            have htr : (sp4Omega * sp4SkewAction M (sp4SkewOfVec v)).trace = 0 :=
              sp4SkewAction_symp_trace M (sp4SkewOfVec_symp_trace v)
            change vecOfSp4Skew (sp4SkewAction ⟨M.sympInv, sp4_sympInv_symp M⟩
              (sp4SkewOfVec (vecOfSp4Skew (sp4SkewAction M (sp4SkewOfVec v))))) = v
            rw [sp4SkewOfVec_vecOfSp4Skew hskew htr]
            have hmul : M.sympInv * M.val = 1 := M.sympInv_mul
            have hact : M.sympInv * sp4SkewAction M (sp4SkewOfVec v) * M.sympInvᵀ =
                sp4SkewOfVec v := by
              unfold sp4SkewAction
              have hT : (M.sympInv * M.val)ᵀ = 1 := by
                rw [M.sympInv_mul, Matrix.transpose_one]
              rw [Matrix.transpose_mul] at hT
              calc M.sympInv * (M.val * sp4SkewOfVec v * M.valᵀ) * M.sympInvᵀ
                  = (M.sympInv * M.val) * sp4SkewOfVec v * (M.valᵀ * M.sympInvᵀ) := by
                      simp only [Matrix.mul_assoc]
                _ = 1 * sp4SkewOfVec v * 1 := by rw [hmul, hT]
                _ = sp4SkewOfVec v := by noncomm_ring
            simp only [sp4SkewAction] at hact ⊢
            rw [hact, vecOfSp4Skew_sp4SkewOfVec]
          right_inv := fun v => by
            let Minv : Sp4Group := ⟨M.sympInv, sp4_sympInv_symp M⟩
            have hskew : (sp4SkewAction Minv (sp4SkewOfVec v))ᵀ =
                -(sp4SkewAction Minv (sp4SkewOfVec v)) :=
              sp4SkewAction_skew Minv (sp4SkewOfVec_skew v)
            have htr : (sp4Omega * sp4SkewAction Minv (sp4SkewOfVec v)).trace = 0 :=
              sp4SkewAction_symp_trace Minv (sp4SkewOfVec_symp_trace v)
            change vecOfSp4Skew (sp4SkewAction M (sp4SkewOfVec
              (vecOfSp4Skew (sp4SkewAction Minv (sp4SkewOfVec v))))) = v
            rw [sp4SkewOfVec_vecOfSp4Skew hskew htr]
            have hact : sp4SkewAction M (sp4SkewAction Minv (sp4SkewOfVec v)) =
                sp4SkewOfVec v := by
              unfold sp4SkewAction
              have hT : (M.val * Minv.val)ᵀ = 1 := by
                change (M.val * M.sympInv)ᵀ = 1
                rw [M.mul_sympInv, Matrix.transpose_one]
              rw [Matrix.transpose_mul] at hT
              calc M.val * (Minv.val * sp4SkewOfVec v * Minv.valᵀ) * M.valᵀ
                  = (M.val * M.sympInv) * sp4SkewOfVec v * (Minv.valᵀ * M.valᵀ) := by
                      simp only [Matrix.mul_assoc]; rfl
                _ = 1 * sp4SkewOfVec v * 1 := by rw [M.mul_sympInv, hT]
                _ = sp4SkewOfVec v := by rw [Matrix.one_mul, Matrix.mul_one]
            rw [hact, vecOfSp4Skew_sp4SkewOfVec] }
      map_app' := sp4SkewAction_pfaffian M }
  map_one' := by
    apply DFunLike.ext; intro v
    change vecOfSp4Skew (sp4SkewAction ⟨1, by simp⟩ (sp4SkewOfVec v)) = v
    rw [sp4SkewAction_one, vecOfSp4Skew_sp4SkewOfVec]
  map_mul' M N := by
    apply DFunLike.ext; intro v
    change vecOfSp4Skew (sp4SkewAction ⟨M.val * N.val, _⟩ (sp4SkewOfVec v)) =
      vecOfSp4Skew (sp4SkewAction M (sp4SkewOfVec
        (vecOfSp4Skew (sp4SkewAction N (sp4SkewOfVec v)))))
    rw [sp4SkewOfVec_vecOfSp4Skew (sp4SkewAction_skew N (sp4SkewOfVec_skew v))
      (sp4SkewAction_symp_trace N (sp4SkewOfVec_symp_trace v)), sp4SkewAction_mul]

/-! ### 2.4 `SL(4, ℝ) → SO(3, 3)` via `GrassmannPluckerKleinCrossPillarBridges` -/

open InfoGeometry.Erlangen.GrassmannPluckerKleinCrossPillarBridges in
/-- Direct bridge to `secondCompoundSL4ToO33` and `sl4CliffordSymmetryAction` in
`GrassmannPluckerKleinCrossPillarBridges`: `SL(4, ℝ)` acts by isometries on the `(3, 3)`
Klein quadric `kleinQuadricForm ℝ` and lifts to automorphisms of `Cl(3, 3)`. -/
theorem sl4_secondCompound_preserves_o33_plucker
    (g h : Matrix.SpecialLinearGroup (Fin 4) ℝ) (v : Fin 6 → ℝ)
    (x : CliffordAlgebra (kleinQuadricForm ℝ)) :
    kleinQuadricForm ℝ (secondCompoundSL4ToO33 ℝ g v) = kleinQuadricForm ℝ v ∧
    (sl4CliffordSymmetryAction ℝ).act (g * h) x =
      (sl4CliffordSymmetryAction ℝ).act g ((sl4CliffordSymmetryAction ℝ).act h x) := by
  refine ⟨(secondCompoundSL4ToO33 ℝ g).map_app v,
    (sl4CliffordSymmetryAction ℝ).act_mul g h x⟩

/-! ### 2.5 `SU(2, 2) → SO(4, 2)` -/

/-- Canonical `(2, 2)` indefinite signature matrix `η₂₂ = diag(1, 1, -1, -1)` for `SU(2, 2)`,
wired directly from `QLambdaTwistorZornBridge.su22KreinMetric`. -/
def su22Eta : Matrix (Fin 4) (Fin 4) ℂ :=
  Matrix.diagonal (InfoGeometry.Algebraic.QLambdaTwistorZornBridge.su22KreinMetric ℂ)

@[simp] theorem su22Eta_sq : su22Eta * su22Eta = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [su22Eta, InfoGeometry.Algebraic.QLambdaTwistorZornBridge.su22KreinMetric,
      Matrix.mul_apply, Fin.sum_univ_four]

@[simp] theorem su22Eta_transpose : su22Etaᵀ = su22Eta := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [su22Eta, InfoGeometry.Algebraic.QLambdaTwistorZornBridge.su22KreinMetric]

@[simp] theorem su22Eta_conjTranspose : su22Etaᴴ = su22Eta := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [su22Eta, InfoGeometry.Algebraic.QLambdaTwistorZornBridge.su22KreinMetric,
      Matrix.conjTranspose_apply]

@[simp] theorem su22Eta_det : su22Eta.det = 1 := by
  simp [su22Eta, InfoGeometry.Algebraic.QLambdaTwistorZornBridge.su22KreinMetric,
    Matrix.det_diagonal, Fin.prod_univ_four]

local instance : LieRing (Matrix (Fin 4) (Fin 4) ℂ) := LieRing.ofAssociativeRing
local instance : LieAlgebra ℝ (Matrix (Fin 4) (Fin 4) ℂ) := LieAlgebra.ofAssociativeAlgebra

/-- Lie subalgebra `su(2, 2)` of traceless `η₂₂`-skew-Hermitian `4×4` complex matrices:
`Xᴴ η₂₂ + η₂₂ X = 0 ∧ Tr(X) = 0`. -/
def su22LieSubalgebra : LieSubalgebra ℝ (Matrix (Fin 4) (Fin 4) ℂ) where
  carrier := { X | Xᴴ * su22Eta + su22Eta * X = 0 ∧ X.trace = 0 }
  zero_mem' := by simp
  add_mem' {X Y} hX hY := by
    refine ⟨?_, by simp [Matrix.trace_add, hX.2, hY.2]⟩
    rw [Matrix.conjTranspose_add, Matrix.add_mul, Matrix.mul_add]
    calc Xᴴ * su22Eta + Yᴴ * su22Eta + (su22Eta * X + su22Eta * Y)
        = (Xᴴ * su22Eta + su22Eta * X) + (Yᴴ * su22Eta + su22Eta * Y) := by abel
      _ = 0 := by rw [hX.1, hY.1, add_zero]
  smul_mem' c {X} hX := by
    refine ⟨?_, by simp [Matrix.trace_smul, hX.2]⟩
    have hconj : Matrix.conjTranspose ((c : ℝ) • X) = (c : ℂ) • Xᴴ := by
      ext i j; simp [Matrix.conjTranspose_apply]
    rw [hconj, show (c : ℝ) • X = (c : ℂ) • X from rfl]
    simp only [Matrix.smul_mul, Matrix.mul_smul, ← smul_add, hX.1, smul_zero]
  lie_mem' {X Y} hX hY := by
    refine ⟨?_, by
      change (X * Y - Y * X).trace = 0
      rw [Matrix.trace_sub, Matrix.trace_mul_comm, sub_self]⟩
    change (X * Y - Y * X)ᴴ * su22Eta + su22Eta * (X * Y - Y * X) = 0
    have hXa : Xᴴ * su22Eta = -(su22Eta * X) := eq_neg_of_add_eq_zero_left hX.1
    have hYa : Yᴴ * su22Eta = -(su22Eta * Y) := eq_neg_of_add_eq_zero_left hY.1
    rw [Matrix.conjTranspose_sub, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
      Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_assoc Yᴴ Xᴴ su22Eta, hXa,
      Matrix.mul_neg, ← Matrix.mul_assoc Yᴴ su22Eta X, hYa,
      Matrix.mul_assoc Xᴴ Yᴴ su22Eta, hYa, Matrix.mul_neg,
      ← Matrix.mul_assoc Xᴴ su22Eta Y, hXa]
    noncomm_ring

theorem su22_dim_coincidence : 4 * 4 - 1 = 6 * 5 / 2 := by norm_num

/-- Cross-lane bridge to `CayleyPenroseCompactification`: for any `X ∈ su22LieSubalgebra`,
`i • (η₂₂ X)` is Hermitian and therefore compactifies via `cayleyPenrose` into `U(4)`. -/
theorem su22_lie_cayleyPenrose_unitary {X : Matrix (Fin 4) (Fin 4) ℂ}
    (hX : X ∈ su22LieSubalgebra) :
    let H := Complex.I • (su22Eta * X)
    H.IsHermitian ∧
      ∀ u : Matrix (Fin 4) (Fin 4) ℂ, u * (H + Complex.I • (1 : Matrix (Fin 4) (Fin 4) ℂ)) = 1 →
        (H - Complex.I • (1 : Matrix (Fin 4) (Fin 4) ℂ)) * u ∈ Matrix.unitaryGroup (Fin 4) ℂ := by
  intro H
  have hH : H.IsHermitian := by
    change Hᴴ = H
    dsimp [H]
    rw [Matrix.conjTranspose_smul, Complex.star_def, Complex.conj_I,
      Matrix.conjTranspose_mul, su22Eta_conjTranspose]
    have hXa : Xᴴ * su22Eta = -(su22Eta * X) := eq_neg_of_add_eq_zero_left hX.1
    calc (-Complex.I) • (Xᴴ * su22Eta)
        = (-Complex.I) • (-(su22Eta * X)) := by rw [hXa]
      _ = Complex.I • (su22Eta * X) := by rw [smul_neg, neg_smul, neg_neg]
  refine ⟨hH, fun u hu => ?_⟩
  have huR : (H + Complex.I • (1 : Matrix (Fin 4) (Fin 4) ℂ)) * u = 1 :=
    mul_eq_one_comm.mp hu
  have hu_conj : (H - Complex.I • (1 : Matrix (Fin 4) (Fin 4) ℂ)) * uᴴ = 1 := by
    have hc := congrArg Matrix.conjTranspose hu
    rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_add H _, hH.eq, Matrix.conjTranspose_smul,
      Matrix.conjTranspose_one, Complex.star_def, Complex.conj_I, neg_smul, ← sub_eq_add_neg] at hc
    exact hc
  have hcomm : (H - Complex.I • (1 : Matrix (Fin 4) (Fin 4) ℂ)) * u =
      u * (H - Complex.I • (1 : Matrix (Fin 4) (Fin 4) ℂ)) := by
    set J : Matrix (Fin 4) (Fin 4) ℂ := Complex.I • 1
    have h1 : (H - J) * (H + J) = (H + J) * (H - J) := by
      calc (H - J) * (H + J) = H * H + (H * J - J * H) - J * J := by noncomm_ring
        _ = H * H + (J * H - H * J) - J * J := by
              have hHJ : H * J = J * H := by
                simp only [J, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, Matrix.one_mul]
              rw [hHJ]
        _ = (H + J) * (H - J) := by noncomm_ring
    calc (H - Complex.I • 1) * u
        = (u * (H + Complex.I • 1)) * (H - Complex.I • 1) * u := by rw [hu, Matrix.one_mul]
      _ = u * ((H + Complex.I • 1) * (H - Complex.I • 1)) * u := by noncomm_ring
      _ = u * ((H - Complex.I • 1) * (H + Complex.I • 1)) * u := by rw [← h1]
      _ = u * (H - Complex.I • 1) * ((H + Complex.I • 1) * u) := by noncomm_ring
      _ = u * (H - Complex.I • 1) := by rw [huR, Matrix.mul_one]
  rw [Matrix.mem_unitaryGroup_iff]
  calc ((H - Complex.I • 1) * u) * ((H - Complex.I • 1) * u)ᴴ
      = (H - Complex.I • 1) * u * (uᴴ * (H - Complex.I • 1)ᴴ) := by rw [Matrix.conjTranspose_mul]
    _ = (H - Complex.I • 1) * u * (uᴴ * (H + Complex.I • 1)) := by
          rw [Matrix.conjTranspose_sub H _, hH.eq, Matrix.conjTranspose_smul,
            Matrix.conjTranspose_one, Complex.star_def, Complex.conj_I, neg_smul, sub_neg_eq_add]
    _ = u * ((H - Complex.I • 1) * uᴴ) * (H + Complex.I • 1) := by
          calc (H - Complex.I • 1) * u * (uᴴ * (H + Complex.I • 1))
              = (u * (H - Complex.I • 1)) * (uᴴ * (H + Complex.I • 1)) := by rw [hcomm]
            _ = u * ((H - Complex.I • 1) * uᴴ) * (H + Complex.I • 1) := by noncomm_ring
    _ = u * (H + Complex.I • 1) := by rw [hu_conj, Matrix.mul_one]
    _ = 1 := hu

/-- Indefinite special unitary group `SU(2, 2) = { M ∈ SL(4, ℂ) | Mᴴ η₂₂ M = η₂₂ }`. -/
@[ext]
structure SU22Group where
  val : Matrix (Fin 4) (Fin 4) ℂ
  unitary : valᴴ * su22Eta * val = su22Eta
  det_one : val.det = 1

instance : Inhabited SU22Group :=
  ⟨⟨1, by simp, Matrix.det_one⟩⟩

/-- Explicit inverse `M⁻¹ = η₂₂ Mᴴ η₂₂` in `SU(2, 2)`. -/
def SU22Group.kreinInv (M : SU22Group) : Matrix (Fin 4) (Fin 4) ℂ :=
  su22Eta * M.valᴴ * su22Eta

theorem SU22Group.kreinInv_mul (M : SU22Group) : M.kreinInv * M.val = 1 := by
  unfold SU22Group.kreinInv
  calc (su22Eta * M.valᴴ * su22Eta) * M.val
      = su22Eta * (M.valᴴ * su22Eta * M.val) := by noncomm_ring
    _ = su22Eta * su22Eta := by rw [M.unitary]
    _ = 1 := su22Eta_sq

theorem SU22Group.mul_kreinInv (M : SU22Group) : M.val * M.kreinInv = 1 :=
  mul_eq_one_comm.mp M.kreinInv_mul

set_option maxHeartbeats 400000 in
theorem SU22Group.kreinInv_mem (M : SU22Group) :
    M.kreinInvᴴ * su22Eta * M.kreinInv = su22Eta ∧ M.kreinInv.det = 1 := by
  refine ⟨?_, ?_⟩
  · have hMK : M.val * M.kreinInv = 1 := M.mul_kreinInv
    have h1 : M.kreinInvᴴ * su22Eta = su22Eta * M.val := by
      unfold SU22Group.kreinInv
      rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, su22Eta_conjTranspose,
        Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc, Matrix.mul_assoc,
        su22Eta_sq, Matrix.mul_one]
    rw [h1, Matrix.mul_assoc, hMK, Matrix.mul_one]
  · unfold SU22Group.kreinInv
    rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_conjTranspose, M.det_one, star_one,
      su22Eta_det]
    ring

/-- Real `(4, 2)` quadratic form `v₀² + v₁² + v₂² + v₃² - v₄² - v₅²` on `Fin 6 → ℝ`. -/
def so42Form : QuadraticForm ℝ (Fin 6 → ℝ) :=
  QuadraticMap.weightedSumSquares ℝ ![1, 1, 1, 1, -1, -1]

theorem so42Form_apply (v : Fin 6 → ℝ) :
    so42Form v =
      v 0 * v 0 + v 1 * v 1 + v 2 * v 2 + v 3 * v 3 - v 4 * v 4 - v 5 * v 5 := by
  simp [so42Form, QuadraticMap.weightedSumSquares_apply, Fin.sum_univ_six]
  ring

/-- Canonical 6D real slice of skew-symmetric `4×4` complex matrices satisfying the
`SU(2, 2)` Hodge reality condition `Ā = *(η₂₂ A η₂₂)`. -/
def su22SkewOfVec (v : Fin 6 → ℝ) : Matrix (Fin 4) (Fin 4) ℂ :=
  !![0,
     (v 4 : ℂ) + (v 5 : ℂ) * Complex.I,
     (v 0 : ℂ) + (v 1 : ℂ) * Complex.I,
     (v 2 : ℂ) + (v 3 : ℂ) * Complex.I;
    -((v 4 : ℂ) + (v 5 : ℂ) * Complex.I),
     0,
     -(v 2 : ℂ) + (v 3 : ℂ) * Complex.I,
     (v 0 : ℂ) - (v 1 : ℂ) * Complex.I;
    -((v 0 : ℂ) + (v 1 : ℂ) * Complex.I),
     (v 2 : ℂ) - (v 3 : ℂ) * Complex.I,
     0,
     (v 4 : ℂ) - (v 5 : ℂ) * Complex.I;
    -((v 2 : ℂ) + (v 3 : ℂ) * Complex.I),
    -((v 0 : ℂ) - (v 1 : ℂ) * Complex.I),
    -((v 4 : ℂ) - (v 5 : ℂ) * Complex.I),
     0]

theorem su22SkewOfVec_skew (v : Fin 6 → ℝ) :
    (su22SkewOfVec v)ᵀ = -(su22SkewOfVec v) := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [su22SkewOfVec] <;> ring

theorem su22SkewOfVec_hodgeReal (v : Fin 6 → ℝ) :
    (su22SkewOfVec v).map star = hodgeStar4 (su22Eta * su22SkewOfVec v * su22Eta) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [su22SkewOfVec, hodgeStar4, su22Eta,
      InfoGeometry.Algebraic.QLambdaTwistorZornBridge.su22KreinMetric,
      Matrix.mul_apply, Fin.sum_univ_four, Complex.star_def] <;> ring

/-- Real coordinate inverse from Hodge-real skew-symmetric `4×4` matrices to `Fin 6 → ℝ`. -/
def vecOfSu22Skew (A : Matrix (Fin 4) (Fin 4) ℂ) : Fin 6 → ℝ :=
  ![(A 0 2).re, (A 0 2).im, (A 0 3).re, (A 0 3).im, (A 0 1).re, (A 0 1).im]

theorem vecOfSu22Skew_su22SkewOfVec (v : Fin 6 → ℝ) :
    vecOfSu22Skew (su22SkewOfVec v) = v := by
  ext i; fin_cases i <;> simp [vecOfSu22Skew, su22SkewOfVec]

theorem su22SkewOfVec_vecOfSu22Skew {A : Matrix (Fin 4) (Fin 4) ℂ}
    (hskew : Aᵀ = -A) (hreal : A.map star = hodgeStar4 (su22Eta * A * su22Eta)) :
    su22SkewOfVec (vecOfSu22Skew A) = A := by
  have hdiag : ∀ i : Fin 4, A i i = 0 := skew_diag_zero hskew
  have hsym : ∀ i j : Fin 4, A j i = -A i j := fun i j => by
    simpa [Matrix.transpose_apply, Matrix.neg_apply] using congrFun (congrFun hskew i) j
  have h23 : star (A 2 3) = A 0 1 := by
    have h := congrFun (congrFun hreal 2) 3
    simpa [hodgeStar4, su22Eta, InfoGeometry.Algebraic.QLambdaTwistorZornBridge.su22KreinMetric,
      Matrix.diagonal_mul, Matrix.mul_diagonal] using h
  have h13 : star (A 1 3) = A 0 2 := by
    have h := congrFun (congrFun hreal 1) 3
    simpa [hodgeStar4, su22Eta, InfoGeometry.Algebraic.QLambdaTwistorZornBridge.su22KreinMetric,
      Matrix.diagonal_mul, Matrix.mul_diagonal] using h
  have h12 : star (A 1 2) = -(A 0 3) := by
    have h := congrFun (congrFun hreal 1) 2
    simpa [hodgeStar4, su22Eta, InfoGeometry.Algebraic.QLambdaTwistorZornBridge.su22KreinMetric,
      Matrix.diagonal_mul, Matrix.mul_diagonal] using h
  have h23' : A 2 3 = star (A 0 1) := by simpa using congrArg star h23
  have h13' : A 1 3 = star (A 0 2) := by simpa using congrArg star h13
  have h12' : A 1 2 = -(star (A 0 3)) := by simpa using congrArg star h12
  ext i j
  fin_cases i <;> fin_cases j <;> apply Complex.ext <;>
    simp [su22SkewOfVec, vecOfSu22Skew, hdiag, hsym 0 1, hsym 0 2, hsym 0 3,
      hsym 1 2, hsym 1 3, hsym 2 3, h23', h13', h12', Complex.star_def,
      Complex.conj_re, Complex.conj_im] <;> ring

theorem su22SkewOfVec_pfaffian (v : Fin 6 → ℝ) :
    -pfaffian4 (su22SkewOfVec v) = (so42Form v : ℂ) := by
  rw [so42Form_apply]
  simp only [pfaffian4, su22SkewOfVec, Matrix.of_apply, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three]
  push_cast
  have hi : Complex.I * Complex.I = -1 := Complex.I_mul_I
  calc -(((v 4 : ℂ) + (v 5 : ℂ) * Complex.I) * ((v 4 : ℂ) - (v 5 : ℂ) * Complex.I) -
        ((v 0 : ℂ) + (v 1 : ℂ) * Complex.I) * ((v 0 : ℂ) - (v 1 : ℂ) * Complex.I) +
        ((v 2 : ℂ) + (v 3 : ℂ) * Complex.I) * (-(v 2 : ℂ) + (v 3 : ℂ) * Complex.I))
      = (v 0 : ℂ) * (v 0 : ℂ) - (v 1 : ℂ) * (v 1 : ℂ) * (Complex.I * Complex.I) +
        (v 2 : ℂ) * (v 2 : ℂ) - (v 3 : ℂ) * (v 3 : ℂ) * (Complex.I * Complex.I) -
        ((v 4 : ℂ) * (v 4 : ℂ) - (v 5 : ℂ) * (v 5 : ℂ) * (Complex.I * Complex.I)) := by ring
    _ = (v 0 : ℂ) * (v 0 : ℂ) + (v 1 : ℂ) * (v 1 : ℂ) + (v 2 : ℂ) * (v 2 : ℂ) +
        (v 3 : ℂ) * (v 3 : ℂ) - (v 4 : ℂ) * (v 4 : ℂ) - (v 5 : ℂ) * (v 5 : ℂ) := by
          rw [hi]; ring

/-- Congruence action `A ↦ M A Mᵀ` of `SU(2, 2)` on Hodge-real skew `4×4` matrices. -/
def su22SkewAction (M : SU22Group) (A : Matrix (Fin 4) (Fin 4) ℂ) : Matrix (Fin 4) (Fin 4) ℂ :=
  M.val * A * M.valᵀ

theorem su22SkewAction_skew (M : SU22Group) {A : Matrix (Fin 4) (Fin 4) ℂ} (hA : Aᵀ = -A) :
    (su22SkewAction M A)ᵀ = -(su22SkewAction M A) := by
  simp [su22SkewAction, Matrix.transpose_mul, hA, Matrix.mul_assoc]

set_option maxHeartbeats 400000 in
theorem su22SkewAction_hodgeReal (M : SU22Group) {A : Matrix (Fin 4) (Fin 4) ℂ}
    (hA : Aᵀ = -A) (hreal : A.map star = hodgeStar4 (su22Eta * A * su22Eta)) :
    (su22SkewAction M A).map star =
      hodgeStar4 (su22Eta * su22SkewAction M A * su22Eta) := by
  have hη2 : su22Eta * su22Eta = 1 := su22Eta_sq
  have hηT : su22Etaᵀ = su22Eta := su22Eta_transpose
  have hMunit : M.valᴴ * su22Eta * M.val = su22Eta := M.unitary
  generalize su22Eta = η at hη2 hηT hMunit hreal ⊢
  let N : Matrix (Fin 4) (Fin 4) ℂ := η * M.val * η
  let B : Matrix (Fin 4) (Fin 4) ℂ := η * A * η
  have hB_skew : Bᵀ = -B := by
    dsimp [B]
    rw [Matrix.transpose_mul, Matrix.transpose_mul, hηT, hA]
    noncomm_ring
  have hN_det : N.det = 1 := by
    dsimp [N]
    rw [Matrix.det_mul, Matrix.det_mul, M.det_one]
    have hη_det : η.det * η.det = 1 := by
      calc η.det * η.det = (η * η).det := by rw [Matrix.det_mul]
        _ = 1 := by rw [hη2, Matrix.det_one]
    calc η.det * 1 * η.det = η.det * η.det := by ring
      _ = 1 := hη_det
  have hM_T_star : M.valᴴᵀ = M.val.map star := by
    ext i j; rfl
  have hNT_Mstar : Nᵀ * M.val.map star = 1 := by
    dsimp [N]
    rw [Matrix.transpose_mul, Matrix.transpose_mul, hηT]
    have hunitT : M.valᵀ * η * M.val.map star = η := by
      have h := congrArg Matrix.transpose hMunit
      rw [Matrix.transpose_mul, Matrix.transpose_mul, hηT, hM_T_star] at h
      calc M.valᵀ * η * M.val.map star
          = M.valᵀ * (η * M.val.map star) := by simp only [Matrix.mul_assoc]
        _ = η := h
    calc η * (M.valᵀ * η) * M.val.map star
        = η * (M.valᵀ * η * M.val.map star) := by simp only [Matrix.mul_assoc]
      _ = η * η := by rw [hunitT]
      _ = 1 := hη2
  have hMstar_NT : M.val.map star * Nᵀ = 1 :=
    mul_eq_one_comm.mp hNT_Mstar
  have hN_MstarT : N * (M.val.map star)ᵀ = 1 := by
    have h := congrArg Matrix.transpose hNT_Mstar
    exact mul_eq_one_comm.mp (by simpa [Matrix.transpose_mul, Matrix.transpose_transpose] using h)
  have hconj_eq : η * su22SkewAction M A * η = N * B * Nᵀ := by
    dsimp [su22SkewAction, N, B]
    rw [Matrix.transpose_mul, Matrix.transpose_mul, hηT]
    calc η * (M.val * A * M.valᵀ) * η
        = η * M.val * 1 * A * 1 * M.valᵀ * η := by
            simp only [Matrix.mul_one, Matrix.one_mul, Matrix.mul_assoc]
      _ = η * M.val * (η * η) * A * (η * η) * M.valᵀ * η := by rw [hη2]
      _ = (η * M.val * η) * (η * A * η) * (η * (M.valᵀ * η)) := by
            simp only [Matrix.mul_assoc]
  have hhod := transpose_mul_hodgeStar4_congruence N hB_skew
  rw [hN_det, one_smul, ← hreal] at hhod
  have hstep : hodgeStar4 (N * B * Nᵀ) =
      M.val.map star * A.map star * (M.val.map star)ᵀ := by
    calc hodgeStar4 (N * B * Nᵀ)
        = (M.val.map star * Nᵀ) * hodgeStar4 (N * B * Nᵀ) * (N * (M.val.map star)ᵀ) := by
            rw [hMstar_NT, hN_MstarT, Matrix.one_mul, Matrix.mul_one]
      _ = M.val.map star * (Nᵀ * hodgeStar4 (N * B * Nᵀ) * N) * (M.val.map star)ᵀ := by
            simp only [Matrix.mul_assoc]
      _ = M.val.map star * A.map star * (M.val.map star)ᵀ := by rw [hhod]
  have hmap : (M.val * A * M.valᵀ).map star =
      M.val.map star * A.map star * (M.val.map star)ᵀ := by
    ext i j
    simp [Matrix.mul_apply, Matrix.transpose_apply, Finset.mul_sum, Finset.sum_mul,
      map_sum, map_mul]
  rw [hconj_eq, hstep, ← hmap]
  rfl

theorem su22SkewAction_pfaffian (M : SU22Group) (v : Fin 6 → ℝ) :
    so42Form (vecOfSu22Skew (su22SkewAction M (su22SkewOfVec v))) = so42Form v := by
  have hskew : (su22SkewAction M (su22SkewOfVec v))ᵀ =
      -(su22SkewAction M (su22SkewOfVec v)) :=
    su22SkewAction_skew M (su22SkewOfVec_skew v)
  have hreal : (su22SkewAction M (su22SkewOfVec v)).map star =
      hodgeStar4 (su22Eta * su22SkewAction M (su22SkewOfVec v) * su22Eta) :=
    su22SkewAction_hodgeReal M (su22SkewOfVec_skew v) (su22SkewOfVec_hodgeReal v)
  have hback : su22SkewOfVec (vecOfSu22Skew (su22SkewAction M (su22SkewOfVec v))) =
      su22SkewAction M (su22SkewOfVec v) :=
    su22SkewOfVec_vecOfSu22Skew hskew hreal
  have hc : (so42Form (vecOfSu22Skew (su22SkewAction M (su22SkewOfVec v))) : ℂ) =
      (so42Form v : ℂ) := by
    rw [← su22SkewOfVec_pfaffian, hback, ← su22SkewOfVec_pfaffian v]
    unfold su22SkewAction
    rw [pfaffian4_congruence M.val (su22SkewOfVec_skew v), M.det_one, one_mul]
  exact Complex.ofReal_injective hc

instance : Monoid SU22Group where
  one := ⟨1, by simp, Matrix.det_one⟩
  mul M N := ⟨M.val * N.val, by
    calc (M.val * N.val)ᴴ * su22Eta * (M.val * N.val)
        = N.valᴴ * (M.valᴴ * su22Eta * M.val) * N.val := by
            rw [Matrix.conjTranspose_mul]; simp only [Matrix.mul_assoc]
      _ = N.valᴴ * su22Eta * N.val := by rw [M.unitary]
      _ = su22Eta := N.unitary, by
    rw [Matrix.det_mul, M.det_one, N.det_one, mul_one]⟩
  one_mul M := by apply SU22Group.ext; exact Matrix.one_mul M.val
  mul_one M := by apply SU22Group.ext; exact Matrix.mul_one M.val
  mul_assoc M N K := by apply SU22Group.ext; exact Matrix.mul_assoc M.val N.val K.val

set_option maxHeartbeats 400000 in
/-- Explicit Cartan spin homomorphism `SU(2, 2) →* O(4, 2)` (`so42Form`) via congruence
`A ↦ M A Mᵀ` on 6D Hodge-real skew-symmetric `4×4` matrices. -/
def su22ToO42Hom : SU22Group →* so42Form.IsometryEquiv so42Form where
  toFun M :=
    { toLinearEquiv :=
        { toFun := fun v => vecOfSu22Skew (su22SkewAction M (su22SkewOfVec v))
          invFun := fun v => vecOfSu22Skew (su22SkewAction ⟨M.kreinInv,
            (M.kreinInv_mem).1, (M.kreinInv_mem).2⟩ (su22SkewOfVec v))
          map_add' := fun u v => by
            have hadd : su22SkewOfVec (u + v) = su22SkewOfVec u + su22SkewOfVec v := by
              ext i j; fin_cases i <;> fin_cases j <;> simp [su22SkewOfVec] <;> ring
            simp only [su22SkewAction, hadd, Matrix.mul_add, Matrix.add_mul]
            ext i; fin_cases i <;> simp [vecOfSu22Skew]
          map_smul' := fun c v => by
            have hsm : su22SkewOfVec (c • v) = (c : ℂ) • su22SkewOfVec v := by
              ext i j; fin_cases i <;> fin_cases j <;> simp [su22SkewOfVec] <;> ring
            simp only [su22SkewAction, hsm, Matrix.mul_smul, Matrix.smul_mul]
            ext i; fin_cases i <;> simp [vecOfSu22Skew]
          left_inv := fun v => by
            have hskew : (su22SkewAction M (su22SkewOfVec v))ᵀ =
                -(su22SkewAction M (su22SkewOfVec v)) :=
              su22SkewAction_skew M (su22SkewOfVec_skew v)
            have hreal : (su22SkewAction M (su22SkewOfVec v)).map star =
                hodgeStar4 (su22Eta * su22SkewAction M (su22SkewOfVec v) * su22Eta) :=
              su22SkewAction_hodgeReal M (su22SkewOfVec_skew v) (su22SkewOfVec_hodgeReal v)
            change vecOfSu22Skew (su22SkewAction ⟨M.kreinInv, (M.kreinInv_mem).1, (M.kreinInv_mem).2⟩
              (su22SkewOfVec (vecOfSu22Skew (su22SkewAction M (su22SkewOfVec v))))) = v
            rw [su22SkewOfVec_vecOfSu22Skew hskew hreal]
            have hact : M.kreinInv * (M.val * su22SkewOfVec v * M.valᵀ) * M.kreinInvᵀ =
                su22SkewOfVec v := by
              have hT : (M.kreinInv * M.val)ᵀ = 1 := by
                rw [M.kreinInv_mul, Matrix.transpose_one]
              rw [Matrix.transpose_mul] at hT
              calc M.kreinInv * (M.val * su22SkewOfVec v * M.valᵀ) * M.kreinInvᵀ
                  = (M.kreinInv * M.val) * su22SkewOfVec v * (M.valᵀ * M.kreinInvᵀ) := by
                      noncomm_ring
                _ = 1 * su22SkewOfVec v * 1 := by rw [M.kreinInv_mul, hT]
                _ = su22SkewOfVec v := by noncomm_ring
            simp only [su22SkewAction] at hact ⊢
            rw [hact, vecOfSu22Skew_su22SkewOfVec]
          right_inv := fun v => by
            let Minv : SU22Group := ⟨M.kreinInv, (M.kreinInv_mem).1, (M.kreinInv_mem).2⟩
            have hskew : (su22SkewAction Minv (su22SkewOfVec v))ᵀ =
                -(su22SkewAction Minv (su22SkewOfVec v)) :=
              su22SkewAction_skew Minv (su22SkewOfVec_skew v)
            have hreal : (su22SkewAction Minv (su22SkewOfVec v)).map star =
                hodgeStar4 (su22Eta * su22SkewAction Minv (su22SkewOfVec v) * su22Eta) :=
              su22SkewAction_hodgeReal Minv (su22SkewOfVec_skew v) (su22SkewOfVec_hodgeReal v)
            change vecOfSu22Skew (su22SkewAction M (su22SkewOfVec
              (vecOfSu22Skew (su22SkewAction Minv (su22SkewOfVec v))))) = v
            rw [su22SkewOfVec_vecOfSu22Skew hskew hreal]
            have hact : M.val * (Minv.val * su22SkewOfVec v * Minv.valᵀ) * M.valᵀ =
                su22SkewOfVec v := by
              have hT : (M.val * M.kreinInv)ᵀ = 1 := by
                rw [M.mul_kreinInv, Matrix.transpose_one]
              rw [Matrix.transpose_mul] at hT
              calc M.val * (Minv.val * su22SkewOfVec v * Minv.valᵀ) * M.valᵀ
                  = (M.val * M.kreinInv) * su22SkewOfVec v * (M.kreinInvᵀ * M.valᵀ) := by
                      change M.val * (M.kreinInv * su22SkewOfVec v * M.kreinInvᵀ) * M.valᵀ = _
                      simp only [Matrix.mul_assoc]
                _ = 1 * su22SkewOfVec v * 1 := by rw [M.mul_kreinInv, hT]
                _ = su22SkewOfVec v := by simp only [Matrix.one_mul, Matrix.mul_one]
            simp only [su22SkewAction] at hact ⊢
            rw [hact, vecOfSu22Skew_su22SkewOfVec] }
      map_app' := su22SkewAction_pfaffian M }
  map_one' := by
    apply DFunLike.ext; intro v
    change vecOfSu22Skew ((1 : Matrix (Fin 4) (Fin 4) ℂ) * su22SkewOfVec v *
      (1 : Matrix (Fin 4) (Fin 4) ℂ)ᵀ) = v
    simp [vecOfSu22Skew_su22SkewOfVec]
  map_mul' M N := by
    apply DFunLike.ext; intro v
    let MN : SU22Group :=
      { val := M.val * N.val
        unitary := by
          calc (M.val * N.val)ᴴ * su22Eta * (M.val * N.val)
              = N.valᴴ * (M.valᴴ * su22Eta * M.val) * N.val := by
                  rw [Matrix.conjTranspose_mul]; noncomm_ring
            _ = N.valᴴ * su22Eta * N.val := by rw [M.unitary]
            _ = su22Eta := N.unitary
        det_one := by rw [Matrix.det_mul, M.det_one, N.det_one, one_mul] }
    change vecOfSu22Skew (su22SkewAction MN (su22SkewOfVec v)) =
      vecOfSu22Skew (su22SkewAction M (su22SkewOfVec
        (vecOfSu22Skew (su22SkewAction N (su22SkewOfVec v)))))
    rw [su22SkewOfVec_vecOfSu22Skew (su22SkewAction_skew N (su22SkewOfVec_skew v))
      (su22SkewAction_hodgeReal N (su22SkewOfVec_skew v) (su22SkewOfVec_hodgeReal v))]
    simp [su22SkewAction, MN, Matrix.transpose_mul, Matrix.mul_assoc]

theorem mat3R_noncomm_witness :
    ∃ A B : Matrix (Fin 3) (Fin 3) ℝ, A * B ≠ B * A := by
  let A : Matrix (Fin 3) (Fin 3) ℝ := Matrix.single 0 1 1
  let B : Matrix (Fin 3) (Fin 3) ℝ := Matrix.single 1 0 1
  refine ⟨A, B, fun h => ?_⟩
  have h00 := congrFun (congrFun h 0) 0
  simp [A, B, Matrix.mul_apply, Fin.sum_univ_three] at h00

theorem mat4R_noncomm_witness :
    ∃ A B : Matrix (Fin 4) (Fin 4) ℝ, A * B ≠ B * A := by
  let A : Matrix (Fin 4) (Fin 4) ℝ := Matrix.single 0 1 1
  let B : Matrix (Fin 4) (Fin 4) ℝ := Matrix.single 1 0 1
  refine ⟨A, B, fun h => ?_⟩
  have h00 := congrFun (congrFun h 0) 0
  simp [A, B, Matrix.mul_apply, Fin.sum_univ_four] at h00

theorem mat4C_noncomm_witness :
    ∃ A B : Matrix (Fin 4) (Fin 4) ℂ, A * B ≠ B * A := by
  let A : Matrix (Fin 4) (Fin 4) ℂ := Matrix.single 0 1 1
  let B : Matrix (Fin 4) (Fin 4) ℂ := Matrix.single 1 0 1
  refine ⟨A, B, fun h => ?_⟩
  have h00 := congrFun (congrFun h 0) 0
  simp [A, B, Matrix.mul_apply, Fin.sum_univ_four] at h00

theorem mat4Generic_noncomm_witness {R : Type*} [Ring R] [Nontrivial R] :
    ∃ A B : Matrix (Fin 4) (Fin 4) R, A * B ≠ B * A := by
  let A : Matrix (Fin 4) (Fin 4) R := Matrix.single 0 1 1
  let B : Matrix (Fin 4) (Fin 4) R := Matrix.single 1 0 1
  refine ⟨A, B, fun h => ?_⟩
  have h00 := congrFun (congrFun h 0) 0
  simp [A, B, Matrix.mul_apply, Fin.sum_univ_four] at h00

theorem mat4Complex_noncomm_witness :
    ∃ A B : Matrix (Fin 4) (Fin 4) ℂ, A * B ≠ B * A :=
  mat4Generic_noncomm_witness

theorem mat2Generic_noncomm_witness {R : Type*} [Ring R] [Nontrivial R] :
    ∃ A B : Matrix (Fin 2) (Fin 2) R, A * B ≠ B * A := by
  let A : Matrix (Fin 2) (Fin 2) R := Matrix.single 0 1 1
  let B : Matrix (Fin 2) (Fin 2) R := Matrix.single 1 0 1
  refine ⟨A, B, fun h => ?_⟩
  have h00 := congrFun (congrFun h 0) 0
  simp [A, B, Matrix.mul_apply, Fin.sum_univ_two] at h00

theorem mat2Complex_noncomm_witness :
    ∃ A B : Matrix (Fin 2) (Fin 2) ℂ, A * B ≠ B * A :=
  mat2Generic_noncomm_witness

/-! ### 2.6 Universal Killing-Form Adjoint Lift & `Spin(𝔤, κ) ⊂ Cl(𝔤, κ)` -/

section UniversalKillingAdjointLift

/-- Matrix adjoint action `Ad_g(X) = g * X * g⁻¹` preserves Lie brackets `[X, Y]`. -/
theorem matAd_lie {n : ℕ} (g ginv X Y : Matrix (Fin n) (Fin n) ℝ)
    (hinv : ginv * g = 1) :
    g * (X * Y - Y * X) * ginv =
      (g * X * ginv) * (g * Y * ginv) - (g * Y * ginv) * (g * X * ginv) := by
  calc g * (X * Y - Y * X) * ginv
      = g * X * 1 * Y * ginv - g * Y * 1 * X * ginv := by noncomm_ring
    _ = g * X * (ginv * g) * Y * ginv - g * Y * (ginv * g) * X * ginv := by rw [hinv]
    _ = (g * X * ginv) * (g * Y * ginv) - (g * Y * ginv) * (g * X * ginv) := by noncomm_ring

/-- Matrix adjoint action preserves trace bilinear forms `Tr(Ad_g X * Ad_g Y) = Tr(X * Y)`. -/
theorem matAd_trace_invariant {n : ℕ} (g ginv X Y : Matrix (Fin n) (Fin n) ℝ)
    (hinv : ginv * g = 1) :
    ((g * X * ginv) * (g * Y * ginv)).trace = (X * Y).trace := by
  calc ((g * X * ginv) * (g * Y * ginv)).trace
      = (g * (X * (ginv * g) * Y) * ginv).trace := by congr 1; noncomm_ring
    _ = (g * (X * Y) * ginv).trace := by rw [hinv, Matrix.mul_one]
    _ = ((X * Y * ginv) * g).trace := by
          rw [Matrix.mul_assoc g (X * Y) ginv, Matrix.trace_mul_comm g ((X * Y) * ginv)]
    _ = (X * Y).trace := by rw [Matrix.mul_assoc (X * Y) ginv g, hinv, Matrix.mul_one]

/-- Adjoint endomorphism `ad_B(X) : Y ↦ B X Y` for any bilinear bracket `B : V →ₗ[ℝ] V →ₗ[ℝ] V`. -/
noncomputable def adOp {V : Type*} [AddCommGroup V] [Module ℝ V]
    (B : V →ₗ[ℝ] V →ₗ[ℝ] V) (X : V) : V →ₗ[ℝ] V := B X

/-- Killing trace form `κ_B(X, Y) = Tr(ad_B(X) ∘ ad_B(Y))`. -/
noncomputable def killingTraceForm {V : Type*} [AddCommGroup V] [Module ℝ V]
    (B : V →ₗ[ℝ] V →ₗ[ℝ] V) (X Y : V) : ℝ :=
  LinearMap.trace ℝ V ((adOp B X).comp (adOp B Y))

/-- Universal Killing-form invariance under any Lie-bracket automorphism `Φ : V ≃ₗ[ℝ] V`. -/
theorem adOp_conj_killingTrace {V : Type*} [AddCommGroup V] [Module ℝ V] [Module.Finite ℝ V]
    (B : V →ₗ[ℝ] V →ₗ[ℝ] V) (Φ : V ≃ₗ[ℝ] V)
    (hΦ : ∀ X Y : V, Φ (B X Y) = B (Φ X) (Φ Y)) (X Y : V) :
    killingTraceForm B (Φ X) (Φ Y) = killingTraceForm B X Y := by
  unfold killingTraceForm adOp
  have hconj : (B (Φ X)).comp (B (Φ Y)) = Φ.conj ((B X).comp (B Y)) := by
    ext Z
    simp only [LinearEquiv.conj_apply, LinearMap.comp_apply]
    calc (B (Φ X)) ((B (Φ Y)) Z)
        = (B (Φ X)) ((B (Φ Y)) (Φ (Φ.symm Z))) := by rw [LinearEquiv.apply_symm_apply]
      _ = (B (Φ X)) (Φ ((B Y) (Φ.symm Z))) := by rw [← hΦ Y (Φ.symm Z)]
      _ = Φ ((B X) ((B Y) (Φ.symm Z))) := by rw [← hΦ X ((B Y) (Φ.symm Z))]
  rw [hconj, LinearMap.trace_conj']

/-- Universal Cartan–Killing orthogonality `κ(k, p) = 0`:
under any involutive bracket automorphism `θ` (`θ² = id`), every `k` with `θ k = k`
and `p` with `θ p = -p` are Killing-orthogonal (`κ(k, p) = 0`). -/
theorem cartan_killing_kp_orthogonal {V : Type*} [AddCommGroup V] [Module ℝ V] [Module.Finite ℝ V]
    (B : V →ₗ[ℝ] V →ₗ[ℝ] V) (θ : V ≃ₗ[ℝ] V)
    (hθ_lie : ∀ X Y : V, θ (B X Y) = B (θ X) (θ Y))
    {k p : V} (hk : θ k = k) (hp : θ p = -p) :
    killingTraceForm B k p = 0 := by
  have hk' : killingTraceForm B (θ k) (θ p) = killingTraceForm B k p :=
    adOp_conj_killingTrace B θ hθ_lie k p
  have hneg : killingTraceForm B k p = -killingTraceForm B k p := by
    unfold killingTraceForm adOp at hk' ⊢
    rw [hk, hp, map_neg, LinearMap.comp_neg, map_neg (LinearMap.trace ℝ V)] at hk'
    exact hk'.symm
  linarith

/-- Clifford bivector generator `B_ab := (1/2) • (ι(e_a) * ι(e_b))` for orthogonal basis vectors
in `CliffordAlgebra Q`. -/
noncomputable def cliffordBivector {V : Type*} [AddCommGroup V] [Module ℝ V]
    (Q : QuadraticForm ℝ V) (u v : V) : CliffordAlgebra Q :=
  (1 / 2 : ℝ) • (CliffordAlgebra.ι Q u * CliffordAlgebra.ι Q v)

/-- Fundamental Clifford-algebraic identity in `Cl(V, Q)` for pairwise orthogonal generators:
if `Q(e_i + e_j) - Q(e_i) - Q(e_j) = 0` for `i ≠ j`, then `ι(e_i) * ι(e_j) = - ι(e_j) * ι(e_i)`
and `ι(e_i)^2 = Q(e_i) • 1`. -/
theorem clifford_orthogonal_relations {V : Type*} [AddCommGroup V] [Module ℝ V]
    (Q : QuadraticForm ℝ V) {ι : Type*} (e : ι → V)
    (horth : ∀ i j, i ≠ j → QuadraticMap.polar Q (e i) (e j) = 0) :
    (∀ i, CliffordAlgebra.ι Q (e i) * CliffordAlgebra.ι Q (e i) = (Q (e i)) • (1 : CliffordAlgebra Q)) ∧
    (∀ i j, i ≠ j →
      CliffordAlgebra.ι Q (e i) * CliffordAlgebra.ι Q (e j) =
        -(CliffordAlgebra.ι Q (e j) * CliffordAlgebra.ι Q (e i))) := by
  refine ⟨fun i => by rw [CliffordAlgebra.ι_sq_scalar, Algebra.algebraMap_eq_smul_one], fun i j hij => ?_⟩
  have hp := CliffordAlgebra.ι_mul_ι_add_swap (Q := Q) (e i) (e j)
  rw [horth i j hij, map_zero] at hp
  exact eq_neg_of_add_eq_zero_left hp

/-- Universal `Spin(𝔤, κ) ⊂ Cl(𝔤, κ)` bivector commutation law:
for any orthogonal generators `{ι(e_i)}` with `ι(e_i)^2 = q_i • 1`, the bivectors
`M_{ij} := (1/2) • (ι(e_i) * ι(e_j))` (`i ≠ j`) satisfy the exact orthogonal Lie algebra
bracket `[M_{ij}, M_{jk}] = -q_j • M_{ik}` whenever `i, j, k` are pairwise distinct. -/
theorem spin_bivector_commutator {V : Type*} [AddCommGroup V] [Module ℝ V]
    (Q : QuadraticForm ℝ V) {ι : Type*} (e : ι → V)
    (horth : ∀ a b, a ≠ b → QuadraticMap.polar Q (e a) (e b) = 0)
    {i j k : ι} (hij : i ≠ j) (hjk : j ≠ k) (hik : i ≠ k) :
    cliffordBivector Q (e i) (e j) * cliffordBivector Q (e j) (e k) -
      cliffordBivector Q (e j) (e k) * cliffordBivector Q (e i) (e j) =
        (Q (e j)) • cliffordBivector Q (e i) (e k) := by
  obtain ⟨hsq, hanti⟩ := clifford_orthogonal_relations Q e horth
  have h1 : (CliffordAlgebra.ι Q (e i) * CliffordAlgebra.ι Q (e j)) *
      (CliffordAlgebra.ι Q (e j) * CliffordAlgebra.ι Q (e k)) =
      Q (e j) • (CliffordAlgebra.ι Q (e i) * CliffordAlgebra.ι Q (e k)) := by
    calc (CliffordAlgebra.ι Q (e i) * CliffordAlgebra.ι Q (e j)) *
          (CliffordAlgebra.ι Q (e j) * CliffordAlgebra.ι Q (e k))
        = CliffordAlgebra.ι Q (e i) *
            (CliffordAlgebra.ι Q (e j) * CliffordAlgebra.ι Q (e j)) *
            CliffordAlgebra.ι Q (e k) := by noncomm_ring
      _ = CliffordAlgebra.ι Q (e i) * (Q (e j) • (1 : CliffordAlgebra Q)) *
            CliffordAlgebra.ι Q (e k) := by rw [hsq j]
      _ = Q (e j) • (CliffordAlgebra.ι Q (e i) * CliffordAlgebra.ι Q (e k)) := by
            rw [mul_smul_comm, smul_mul_assoc, mul_one]
  have h2 : (CliffordAlgebra.ι Q (e j) * CliffordAlgebra.ι Q (e k)) *
      (CliffordAlgebra.ι Q (e i) * CliffordAlgebra.ι Q (e j)) =
      (-Q (e j)) • (CliffordAlgebra.ι Q (e i) * CliffordAlgebra.ι Q (e k)) := by
    have hik_swap : CliffordAlgebra.ι Q (e k) * CliffordAlgebra.ι Q (e i) =
        -(CliffordAlgebra.ι Q (e i) * CliffordAlgebra.ι Q (e k)) := hanti k i hik.symm
    have hkj_swap : CliffordAlgebra.ι Q (e k) * CliffordAlgebra.ι Q (e j) =
        -(CliffordAlgebra.ι Q (e j) * CliffordAlgebra.ι Q (e k)) := hanti k j hjk.symm
    have hij_swap : CliffordAlgebra.ι Q (e j) * CliffordAlgebra.ι Q (e i) =
        -(CliffordAlgebra.ι Q (e i) * CliffordAlgebra.ι Q (e j)) := hanti j i hij.symm
    calc (CliffordAlgebra.ι Q (e j) * CliffordAlgebra.ι Q (e k)) *
          (CliffordAlgebra.ι Q (e i) * CliffordAlgebra.ι Q (e j))
        = CliffordAlgebra.ι Q (e j) *
            ((CliffordAlgebra.ι Q (e k) * CliffordAlgebra.ι Q (e i)) *
              CliffordAlgebra.ι Q (e j)) := by noncomm_ring
      _ = -(CliffordAlgebra.ι Q (e j) *
            ((CliffordAlgebra.ι Q (e i) * CliffordAlgebra.ι Q (e k)) *
              CliffordAlgebra.ι Q (e j))) := by rw [hik_swap]; noncomm_ring
      _ = -(CliffordAlgebra.ι Q (e j) *
            (CliffordAlgebra.ι Q (e i) *
              (CliffordAlgebra.ι Q (e k) * CliffordAlgebra.ι Q (e j)))) := by noncomm_ring
      _ = (CliffordAlgebra.ι Q (e j) * CliffordAlgebra.ι Q (e i)) *
            (CliffordAlgebra.ι Q (e j) * CliffordAlgebra.ι Q (e k)) := by
            rw [hkj_swap]; noncomm_ring
      _ = -((CliffordAlgebra.ι Q (e i) * CliffordAlgebra.ι Q (e j)) *
            (CliffordAlgebra.ι Q (e j) * CliffordAlgebra.ι Q (e k))) := by
            rw [hij_swap]; noncomm_ring
      _ = -(Q (e j) • (CliffordAlgebra.ι Q (e i) * CliffordAlgebra.ι Q (e k))) := by rw [h1]
      _ = (-Q (e j)) • (CliffordAlgebra.ι Q (e i) * CliffordAlgebra.ι Q (e k)) := by
            rw [neg_smul]
  unfold cliffordBivector
  rw [smul_mul_smul_comm, smul_mul_smul_comm, h1, h2, ← smul_sub]
  have hdiff : Q (e j) • (CliffordAlgebra.ι Q (e i) * CliffordAlgebra.ι Q (e k)) -
      (-Q (e j)) • (CliffordAlgebra.ι Q (e i) * CliffordAlgebra.ι Q (e k)) =
      (2 * Q (e j)) • (CliffordAlgebra.ι Q (e i) * CliffordAlgebra.ι Q (e k)) := by
    rw [neg_smul, sub_neg_eq_add, ← add_smul, two_mul]
  rw [hdiff, smul_smul, smul_smul]
  congr 1
  ring

/-- Explicit `(dim 𝔭, dim 𝔨) = (2, 1)` `sl₂(ℝ)` instance of `spin_bivector_commutator` inside
`ClPQ 2 1` (`BrauerWallPeriodicity`), recovering the two boost generators `[B₀₂, B₂₁] = -B₀₁`
and `[B₀₁, B₁₂] = +B₀₂`. -/
theorem sl2_spin21_bivector_brackets :
    let e : Fin 3 → (Fin 2 → ℝ) × (Fin 1 → ℝ) :=
      ![(Pi.single 0 1, 0), (Pi.single 1 1, 0), (0, Pi.single 0 1)]
    cliffordBivector (InfoGeometry.Algebra.BrauerWallPeriodicity.realQuad 2 1) (e 0) (e 1) *
        cliffordBivector (InfoGeometry.Algebra.BrauerWallPeriodicity.realQuad 2 1) (e 1) (e 2) -
      cliffordBivector (InfoGeometry.Algebra.BrauerWallPeriodicity.realQuad 2 1) (e 1) (e 2) *
        cliffordBivector (InfoGeometry.Algebra.BrauerWallPeriodicity.realQuad 2 1) (e 0) (e 1) =
        (1 : ℝ) • cliffordBivector (InfoGeometry.Algebra.BrauerWallPeriodicity.realQuad 2 1)
          (e 0) (e 2) ∧
    cliffordBivector (InfoGeometry.Algebra.BrauerWallPeriodicity.realQuad 2 1) (e 0) (e 2) *
        cliffordBivector (InfoGeometry.Algebra.BrauerWallPeriodicity.realQuad 2 1) (e 2) (e 1) -
      cliffordBivector (InfoGeometry.Algebra.BrauerWallPeriodicity.realQuad 2 1) (e 2) (e 1) *
        cliffordBivector (InfoGeometry.Algebra.BrauerWallPeriodicity.realQuad 2 1) (e 0) (e 2) =
        (-1 : ℝ) • cliffordBivector (InfoGeometry.Algebra.BrauerWallPeriodicity.realQuad 2 1)
          (e 0) (e 1) := by
  intro e
  have horth : ∀ a b : Fin 3, a ≠ b →
      QuadraticMap.polar (InfoGeometry.Algebra.BrauerWallPeriodicity.realQuad 2 1) (e a) (e b) = 0 := by
    intro a b hab
    have hsum : ∀ x : (Fin 2) ⊕ (Fin 1), True := fun _ => trivial
    fin_cases a <;> fin_cases b <;>
      first
      | exact absurd rfl hab
      | simp [e, QuadraticMap.polar, InfoGeometry.Algebra.BrauerWallPeriodicity.realQuad,
          QuadraticMap.weightedSumSquares_apply, Fin.sum_univ_two, Pi.single_apply] <;> ring
  have hQ1 : InfoGeometry.Algebra.BrauerWallPeriodicity.realQuad 2 1 (e 1) = 1 := by
    simp [e, InfoGeometry.Algebra.BrauerWallPeriodicity.realQuad,
      QuadraticMap.weightedSumSquares_apply, Fin.sum_univ_two]
  have hQ2 : InfoGeometry.Algebra.BrauerWallPeriodicity.realQuad 2 1 (e 2) = -1 := by
    simp [e, InfoGeometry.Algebra.BrauerWallPeriodicity.realQuad,
      QuadraticMap.weightedSumSquares_apply]
  refine ⟨?_, ?_⟩
  · simpa [hQ1] using
      spin_bivector_commutator (InfoGeometry.Algebra.BrauerWallPeriodicity.realQuad 2 1)
        e horth (i := 0) (j := 1) (k := 2) (by norm_num) (by norm_num) (by norm_num)
  · simpa [hQ2] using
      spin_bivector_commutator (InfoGeometry.Algebra.BrauerWallPeriodicity.realQuad 2 1)
        e horth (i := 0) (j := 2) (k := 1) (by norm_num) (by norm_num) (by norm_num)

end UniversalKillingAdjointLift

theorem sl2_mat2_noncomm_witness :
    ∃ A B : Matrix (Fin 2) (Fin 2) ℝ, A * B ≠ B * A := by
  let A : Matrix (Fin 2) (Fin 2) ℝ := !![1, 0; 0, -1]
  let B : Matrix (Fin 2) (Fin 2) ℝ := !![0, 1; 0, 0]
  refine ⟨A, B, fun h => ?_⟩
  have h01 := congrFun (congrFun h 0) 1
  simp [A, B, Matrix.mul_apply, Fin.sum_univ_two] at h01
  norm_num at h01

theorem cl21_noncomm_witness :
    ∃ x y : ClPQ 2 1, x * y ≠ y * x := by
  let e0 : ClPQ 2 1 := CliffordAlgebra.ι (realQuad 2 1) (Pi.single 0 1, 0)
  let e1 : ClPQ 2 1 := CliffordAlgebra.ι (realQuad 2 1) (Pi.single 1 1, 0)
  refine ⟨e0, e1, fun h => ?_⟩
  have hm := congrArg cl21ToMat2Hom h
  have hp0 : cl21ToMat2Hom e0 = sl2H := by
    simp [cl21ToMat2Hom, cliffordPQLift, CliffordAlgebra.lift_ι_apply, e0, Fin.sum_univ_two]
  have hp1 : cl21ToMat2Hom e1 = sl2E := by
    simp [cl21ToMat2Hom, cliffordPQLift, CliffordAlgebra.lift_ι_apply, e1, Fin.sum_univ_two]
  rw [map_mul, map_mul, hp0, hp1] at hm
  have h01 := congrFun (congrFun hm 0) 1
  simp [sl2H, sl2E, Matrix.mul_apply, Fin.sum_univ_two] at h01
  norm_num at h01

end CartanSpinCoincidences


end
end InfoGeometry.Canonical.KillingKostantCayleySiegelBridge
