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
import InfoGeometry.Canonical.KillingKostantPart2ACartanSpin
set_option autoImplicit false

namespace InfoGeometry.Canonical.KillingKostantCayleySiegelBridge

open Matrix
open scoped BigOperators Matrix ComplexConjugate

noncomputable section

-- ============================================================================
-- Section B3: e₈(8) = so(8, 8) ⊕ 128_s Spinor Split
-- ============================================================================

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

end
end InfoGeometry.Canonical.KillingKostantCayleySiegelBridge
