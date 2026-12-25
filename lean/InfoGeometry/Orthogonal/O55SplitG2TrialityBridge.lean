/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import Mathlib.Algebra.Lie.Basic
import Mathlib.Algebra.Lie.Killing
import Mathlib.Algebra.Lie.OfAssociative
import Mathlib.Algebra.Lie.Subalgebra
import Mathlib.LinearAlgebra.Alternating.Basic
import Mathlib.LinearAlgebra.CliffordAlgebra.Basic
import Mathlib.LinearAlgebra.CliffordAlgebra.Conjugation
import Mathlib.LinearAlgebra.CliffordAlgebra.Equivs
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.QuadraticForm.Basic
import Mathlib.Tactic
import InfoGeometry.Clifford.Clifford55
import InfoGeometry.Clifford.Cl55TensorPinRealization
import InfoGeometry.Orthogonal.O55RelativisticSubalgebras
import InfoGeometry.Lie.G2SplitChevalley
import InfoGeometry.Lie.SplitG2RealFormCapstone
import InfoGeometry.Lie.CanonicalZornIsKilling
import InfoGeometry.Lie.SplitOctonionImaginaryCircularExterior
import InfoGeometry.Algebra.ManivelG2SplitOctonions
import InfoGeometry.Algebra.SplitOctonionSO44TrialityBridge
import InfoGeometry.Exceptional.DiagonalCompositionTriality
import InfoGeometry.Lie.TrialitySpin44Action
import InfoGeometry.KK.G2IntegratedKasparovEquivarianceBridge

/-!
# Split $G_2' \subset \mathfrak{so}(4,3) \subset \mathfrak{so}(5,5)$, $\mathrm{Spin}(4,4)$ Triality, and $\mathrm{Cl}(5,5)$ Kasparov Covariance

This module constructs and bridges:
1. The $(3,4)$ imaginary split-octonion carrier `R34 ≃ₗ[ℝ] Im(𝕆')` embedded isometrically into
   `Clifford55.V55`, together with the canonical split associative 3-form
   $\varphi' \in \Lambda^3(\mathbb{R}^{3,4})^*$ (`splitAssociativeThreeForm`), bridged to
   `ManivelG2SplitOctonions` and `SplitOctonionImaginaryCircularExterior`.
2. The exact Lie algebra isomorphism `RealSplitG2LieAlgebra ≃ₗ⁅ℝ⁆ splitThreeFormStabilizer`
   between `Der(𝕆')` (`G2SplitChevalley.RealSplitG2LieAlgebra`, `Module.finrank ℝ = 14`) and
   the stabilizer of $\varphi'$ inside `so43Subalgebra ≤ so44LeviSubalgebra ≤ so55KreinLieSubalgebra`,
   together with an explicit indefinite Killing-form signature witness (`0 < κ(H, H)` and
   `κ(K, K) < 0`) distinguishing $\mathfrak{g}_2'$ from compact $\mathfrak{g}_2$.
3. `Cl(5,5)` Kasparov covariance for $\mathfrak{g}_2'$ and the equivariant stabilizer group
   `Cl55KasparovStabilizer`, instantiating `G2IntegratedKasparovEquivarianceBridge`.
4. The `so(4,4) ↪ so(5,5)` (`finrank = 28`) and `Cl(4,4) ⊂ Cl(5,5)` embeddings, the three
   8-dimensional representations `8_v, 8_s, 8_c` (`Cl(4,4)` spinor representation on
   `8_s ⊕ 8_c`), and the order-3 triality outer automorphism `τ` (`τ³ = id`) permuting
   `(8_v, 8_s, 8_c)` and preserving the invariant trilinear pairing.
-/

set_option autoImplicit false

noncomputable section

namespace InfoGeometry.Orthogonal.O55SplitG2TrialityBridge

open scoped BigOperators
open Matrix
open InfoGeometry.Clifford.Clifford55
open InfoGeometry.Clifford.Cl55TensorPinRealization
open InfoGeometry.Orthogonal.O55RelativisticSubalgebras
open InfoGeometry.Lie.Pin55NondegenerateKreinBridge
open InfoGeometry.Lie.G2SplitChevalley
open InfoGeometry.Lie.SplitG2RealFormCapstone
open InfoGeometry.Lie.CanonicalZornDerivation hiding CZ VZ VDer
open InfoGeometry.Lie.CanonicalZornDerivationDimension hiding VZ VDer
open InfoGeometry.Lie.CanonicalZornCartanAdjointAction hiding Der
open InfoGeometry.Lie.CanonicalZornCartanAdjointRootDecomposition hiding Der
open InfoGeometry.Lie.SplitOctonionAxialCartanErlangen hiding CZ
open InfoGeometry.Lie.CanonicalZornIsKilling hiding Der
open InfoGeometry.Lie.SplitOctonionImaginaryAction hiding Imaginary
open InfoGeometry.Lie.SplitOctonionImaginaryTensor hiding CZ Imaginary imaginaryCross
open InfoGeometry.Lie.SplitOctonionImaginaryThreeForm hiding Imaginary imaginaryCross
open InfoGeometry.Lie.SplitOctonionImaginaryCircularExterior
open InfoGeometry.Algebra
open InfoGeometry.Algebra.Zorn.KingdonCanonicalBridge hiding realZornTrace
open InfoGeometry.Algebra.Zorn.CanonicalVectorMatrixBridge hiding CZ VZ
open InfoGeometry.Algebra.ManivelG2
open InfoGeometry.Algebra.SplitOctonionSO44TrialityBridge
open InfoGeometry.Exceptional.CompositionTriality
open InfoGeometry.Lie.TrialitySpin44Action
open InfoGeometry.KK.G2IntegratedKasparovEquivarianceBridge
open InfoGeometry.Canonical.Cl55MasterWittSpinorEnvelopeBridge hiding Mat32
open InfoGeometry.Canonical.Cl55MasterParityOddnessBridge
open InfoGeometry.Canonical.G2Cl55ChiralHodgeEquivarianceBridge hiding Mat32
open InfoGeometry.KK.RealCl55KasparovCycleBridge hiding Mat32

attribute [local instance 100] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

abbrev ImO := InfoGeometry.Lie.SplitOctonionImaginaryAction.Imaginary
abbrev CZ := InfoGeometry.Lie.CanonicalZornDerivation.CZ
abbrev VZ := InfoGeometry.Algebra.ZornVectorMatrix ℝ
abbrev VDer := InfoGeometry.Algebra.ZornVectorMatrix.Derivation (R := ℝ)
abbrev G2Der := InfoGeometry.Lie.G2SplitChevalley.RealSplitG2LieAlgebra
abbrev ImCross := InfoGeometry.Lie.SplitOctonionImaginaryTensor.imaginaryCross

private lemma real_skew_add {a b c d : ℝ} (h1 : a + b = 0) (h2 : c + d = 0) :
    (a + c) + (b + d) = 0 := by linear_combination h1 + h2

private lemma real_skew_smul {r a b : ℝ} (h : a + b = 0) : r * a + r * b = 0 := by
  linear_combination r * h

private lemma real_skew_lie4 {a b c d e f : ℝ}
    (h1 : a + b = 0) (h2 : b + c = 0) (h3 : d + e = 0) (h4 : e + f = 0) :
    (a - d) + (f - c) = 0 := by linear_combination h1 - h2 - h3 + h4

private lemma real_three_add {a1 a2 a3 b1 b2 b3 : ℝ}
    (ha : a1 + a2 + a3 = 0) (hb : b1 + b2 + b3 = 0) :
    (a1 + b1) + (a2 + b2) + (a3 + b3) = 0 := by linear_combination ha + hb

private lemma real_three_smul {r a1 a2 a3 : ℝ} (ha : a1 + a2 + a3 = 0) :
    r * a1 + r * a2 + r * a3 = 0 := by linear_combination r * ha

private lemma real_neg_half_skew {a b : ℝ} (h : a + b = 0) :
    -(1 / 2 : ℝ) * a + -(1 / 2 : ℝ) * b = 0 := by linear_combination -(1 / 2 : ℝ) * h

private lemma real_sub_half_add_zero (x : ℝ) : x - (x / 2) * 2 = 0 := by ring

private lemma real_add_sub_half_add_zero (x y : ℝ) : (x + y) - ((x + y) / 2) * 2 = 0 := by ring

private lemma real_double_neg_eq_zero {a : ℝ} (h : a = -a) : a = 0 := by
  linear_combination (1 / 2 : ℝ) * h

private lemma real_two_sum_eq_zero {a b : ℝ} (h1 : a + b = 0) : -a + -b = 0 := by
  linear_combination -h1

private lemma real_skew_mat_entry {s1 s2 a b : ℝ} (h1 : 2 * s2 * b + 2 * s1 * a = 0) :
    b * s2 + s1 * a = 0 := by linear_combination (1 / 2 : ℝ) * h1

private lemma real_leibniz_cancel {a b c : ℝ} (h : -a + (b + c) = 0) : a - (b + c) = 0 := by
  linear_combination -h

/-! ## Section 1: Signature `(3,4)` Imaginary Split Octonions in `V55` and Split 3-Form `φ'` -/

/-- Carrier of signature `(3,4)` real space `ℝ^{3,4} ≅ Im(𝕆')`. -/
abbrev R34 := (Fin 3 → ℝ) × (Fin 4 → ℝ)

private def coord3 (i : Fin 3) : (Fin 3 → ℝ) →ₗ[ℝ] ℝ where
  toFun x := x i
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private def coord4 (j : Fin 4) : (Fin 4 → ℝ) →ₗ[ℝ] ℝ where
  toFun y := y j
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private def qPos3 : QuadraticForm ℝ (Fin 3 → ℝ) :=
  ∑ i : Fin 3, QuadraticMap.linMulLin (coord3 i) (coord3 i)

private def qNeg4 : QuadraticForm ℝ (Fin 4 → ℝ) :=
  ∑ j : Fin 4, QuadraticMap.linMulLin (coord4 j) (coord4 j)

/-- Signature `(3,4)` quadratic form on `R34`. -/
def Q34 : QuadraticForm ℝ R34 :=
  qPos3.comp (LinearMap.fst ℝ (Fin 3 → ℝ) (Fin 4 → ℝ)) -
    qNeg4.comp (LinearMap.snd ℝ (Fin 3 → ℝ) (Fin 4 → ℝ))

@[simp] theorem Q34_apply (v : R34) :
    Q34 v = (∑ i : Fin 3, v.1 i ^ 2) - (∑ j : Fin 4, v.2 j ^ 2) := by
  simp [Q34, qPos3, qNeg4, QuadraticMap.linMulLin, coord3, coord4, pow_two]

@[simp] theorem Q34_polar_apply (u v : R34) :
    QuadraticMap.polar Q34 u v =
      2 * ((∑ i : Fin 3, u.1 i * v.1 i) - (∑ j : Fin 4, u.2 j * v.2 j)) := by
  simp only [QuadraticMap.polar, Q34_apply, Prod.fst_add, Prod.snd_add, Pi.add_apply]
  simp only [Fin.sum_univ_three, Fin.sum_univ_four]
  ring

/-- Isometric embedding `R34 →ₗ[ℝ] V55` landing on positive indices `{1,2,3}` and
negative indices `{1,2,3,4}` (corresponding to `{1,2,3,6,7,8,9} ⊂ Fin 10`). -/
def r34ToV55 : R34 →ₗ[ℝ] V55 where
  toFun v :=
    (fun i => if h : 1 ≤ i.val ∧ i.val ≤ 3 then v.1 ⟨i.val - 1, by omega⟩ else 0,
     fun j => if h : 1 ≤ j.val ∧ j.val ≤ 4 then v.2 ⟨j.val - 1, by omega⟩ else 0)
  map_add' u v := by
    apply Prod.ext <;> funext i
    · by_cases h : 1 ≤ i.val ∧ i.val ≤ 3 <;> simp [h]
    · by_cases h : 1 ≤ i.val ∧ i.val ≤ 4 <;> simp [h]
  map_smul' r v := by
    apply Prod.ext <;> funext i
    · by_cases h : 1 ≤ i.val ∧ i.val ≤ 3 <;> simp [h]
    · by_cases h : 1 ≤ i.val ∧ i.val ≤ 4 <;> simp [h]

theorem r34ToV55_isometry (v : R34) : Q55 (r34ToV55 v) = Q34 v := by
  simp only [Q55_apply, Q34_apply, r34ToV55, LinearMap.coe_mk, AddHom.coe_mk]
  simp only [Fin.sum_univ_five, Fin.sum_univ_three, Fin.sum_univ_four]
  norm_num

theorem r34ToV55_injective : Function.Injective r34ToV55 := by
  intro u v h
  apply Prod.ext <;> funext k
  · have h1 := congrArg (fun w : V55 => w.1 ⟨k.val + 1, by omega⟩) h
    fin_cases k <;> simpa [r34ToV55] using h1
  · have h2 := congrArg (fun w : V55 => w.2 ⟨k.val + 1, by omega⟩) h
    fin_cases k <;> simpa [r34ToV55] using h2

/-- Support `S43 = {1, 2, 3, 6, 7, 8, 9} ⊂ S44` of signature `(3,4)` inside `Fin 10`. -/
def S43 : Finset (Fin 10) := {1, 2, 3, 6, 7, 8, 9}

theorem S43_subset_S44 : S43 ⊆ S44 := by
  intro x hx
  simp only [S43, S44, Finset.mem_insert, Finset.mem_singleton] at hx ⊢
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

/-- The 21-dimensional Lie subalgebra `so(4,3) ≅ so(3,4)` inside `so(4,4) ⊂ so(5,5)`. -/
def so43Subalgebra : LieSubalgebra ℝ (Matrix (Fin 10) (Fin 10) ℝ) :=
  soBlockSubalgebra S43

theorem so43Subalgebra_le_so44 : so43Subalgebra ≤ so44LeviSubalgebra :=
  soBlockSubalgebra_mono S43_subset_S44

theorem so43Subalgebra_le_so55 : so43Subalgebra ≤ so55KreinLieSubalgebra :=
  soBlockSubalgebra_le_so55 S43

theorem so43Subalgebra_finrank : Module.finrank ℝ ↥so43Subalgebra = 21 := by
  rw [so43Subalgebra, soBlockSubalgebra_finrank]
  decide

/-- Linear embedding `R34 →ₗ[ℝ] (Fin 10 → ℝ)` matching `J55` on support `S43`. -/
def r34ToFin10 : R34 →ₗ[ℝ] (Fin 10 → ℝ) where
  toFun v i :=
    if i = 1 then v.1 0
    else if i = 2 then v.1 1
    else if i = 3 then v.1 2
    else if i = 6 then v.2 0
    else if i = 7 then v.2 1
    else if i = 8 then v.2 2
    else if i = 9 then v.2 3
    else 0
  map_add' u v := by
    funext i; fin_cases i <;> simp
  map_smul' r v := by
    funext i; fin_cases i <;> simp

/-- Exact rational coordinate projection from `Fin 10 → ℝ` back to `R34`. -/
def fin10ToR34 : (Fin 10 → ℝ) →ₗ[ℝ] R34 where
  toFun x := (![x 1, x 2, x 3], ![x 6, x 7, x 8, x 9])
  map_add' _ _ := by apply Prod.ext <;> funext i <;> fin_cases i <;> simp
  map_smul' _ _ := by apply Prod.ext <;> funext i <;> fin_cases i <;> simp

@[simp] theorem fin10ToR34_r34ToFin10 (v : R34) :
    fin10ToR34 (r34ToFin10 v) = v := by
  apply Prod.ext <;> funext i <;> fin_cases i <;> simp [fin10ToR34, r34ToFin10]

theorem r34ToFin10_injective : Function.Injective r34ToFin10 :=
  Function.LeftInverse.injective fin10ToR34_r34ToFin10

@[simp] theorem r34ToFin10_mem_S43_zero {v : R34} {i : Fin 10} (hi : i ∉ S43) :
    r34ToFin10 v i = 0 := by
  fin_cases i <;> simp [S43, r34ToFin10] at hi ⊢

/-- Exact rational isometry `R34 ≃ₗ[ℝ] Im(𝕆')` (`SplitOctonionImaginaryAction.Imaginary`). -/
def r34ToImZorn : R34 ≃ₗ[ℝ] ImO where
  toFun v :=
    imaginaryCoordLinearEquiv.symm
      (v.2 0,
       fun i => v.1 i - v.2 ⟨i.val + 1, by omega⟩,
       fun i => -(v.1 i + v.2 ⟨i.val + 1, by omega⟩))
  invFun X :=
    (fun i => (X.1.x i - X.1.y i) / 2,
     fun j => match j with
       | 0 => X.1.a
       | 1 => -(X.1.x 0 + X.1.y 0) / 2
       | 2 => -(X.1.x 1 + X.1.y 1) / 2
       | 3 => -(X.1.x 2 + X.1.y 2) / 2)
  left_inv v := by
    apply Prod.ext <;> funext i <;> fin_cases i <;>
      simp [imaginaryCoordLinearEquiv] <;> ring
  right_inv X := by
    apply Subtype.ext
    apply InfoGeometry.Canonical.ZornMatrix.ext
    · simp [imaginaryCoordLinearEquiv]
    · have ht : X.1.a + X.1.b = 0 := X.2
      simp [imaginaryCoordLinearEquiv]
      linarith
    · funext i; fin_cases i <;> simp [imaginaryCoordLinearEquiv] <;> ring
    · funext i; fin_cases i <;> simp [imaginaryCoordLinearEquiv] <;> ring
  map_add' u v := by
    apply Subtype.ext
    apply InfoGeometry.Canonical.ZornMatrix.ext
    · simp [imaginaryCoordLinearEquiv]
    · simp [imaginaryCoordLinearEquiv]; ring
    · funext i; fin_cases i <;> simp [imaginaryCoordLinearEquiv] <;> ring
    · funext i; fin_cases i <;> simp [imaginaryCoordLinearEquiv] <;> ring
  map_smul' r v := by
    apply Subtype.ext
    apply InfoGeometry.Canonical.ZornMatrix.ext
    · simp [imaginaryCoordLinearEquiv]
    · simp [imaginaryCoordLinearEquiv]
    · funext i; fin_cases i <;> simp [imaginaryCoordLinearEquiv] <;> ring
    · funext i; fin_cases i <;> simp [imaginaryCoordLinearEquiv] <;> ring

theorem r34ToImZorn_detZ (v : R34) :
    InfoGeometry.Algebra.Zorn.ZornMatrix.detZ
      InfoGeometry.Algebra.Zorn.KingdonCanonicalBridge.realCrossProduct3
      (r34ToImZorn v).1 = Q34 v := by
  have hr : (r34ToImZorn v).1 =
      { a := v.2 0
        b := -(v.2 0)
        x := fun i => v.1 i - v.2 ⟨i.val + 1, by omega⟩
        y := fun i => -(v.1 i + v.2 ⟨i.val + 1, by omega⟩) } :=
    imaginaryCoordLinearEquiv_symm_val _
  rw [hr]
  simp only [InfoGeometry.Algebra.Zorn.ZornMatrix.detZ,
    InfoGeometry.Algebra.Zorn.KingdonCanonicalBridge.realCrossProduct3,
    InfoGeometry.Canonical.ZornMatrix.dot,
    Q34_apply, Fin.sum_univ_three, Fin.sum_univ_four]
  norm_num
  ring

theorem r34ToImZorn_polar (u v : R34) :
    imaginaryPolarBilin (r34ToImZorn u) (r34ToImZorn v) = QuadraticMap.polar Q34 u v := by
  rw [imaginaryPolarBilin_apply]
  unfold imaginaryPolar
  have hadd : (r34ToImZorn u).1 + (r34ToImZorn v).1 = (r34ToImZorn (u + v)).1 := by
    rw [← Submodule.coe_add, ← map_add]
  rw [hadd, r34ToImZorn_detZ, r34ToImZorn_detZ, r34ToImZorn_detZ]
  rfl

/-- Nondegeneracy of `imaginaryPolarBilin` on `Im(𝕆')`. -/
theorem imaginaryPolarBilin_nondegenerate :
    ∀ X : ImO, (∀ Y : ImO, imaginaryPolarBilin X Y = 0) → X = 0 := by
  intro X hX
  obtain ⟨u, rfl⟩ := r34ToImZorn.surjective X
  have hu : u = 0 := by
    apply Prod.ext <;> funext i
    · have h := hX (r34ToImZorn (Pi.single i 1, 0))
      rw [r34ToImZorn_polar, Q34_polar_apply] at h
      fin_cases i <;> simp [Fin.sum_univ_three] at h ⊢ <;> linarith
    · have h := hX (r34ToImZorn (0, Pi.single i 1))
      rw [r34ToImZorn_polar, Q34_polar_apply] at h
      fin_cases i <;> simp [Fin.sum_univ_four] at h ⊢
      all_goals linarith
  rw [hu, map_zero]

/-- Explicit `ManivelG2.CompositionAlgebra ℝ (ZornVectorMatrix ℝ)` instance bridging
the split-octonion composition-algebra theory (`ManivelG2SplitOctonions`). -/
def zornCompositionAlgebra : CompositionAlgebra ℝ (ZornVectorMatrix ℝ) where
  mul := ZornVectorMatrix.mul
  one := ZornVectorMatrix.one
  q := ZornVectorMatrix.norm
  re x := (1 / 2 : ℝ) * ZornVectorMatrix.trace x
  conj := ZornVectorMatrix.conj
  mul_one := ZornVectorMatrix.mul_one
  one_mul := ZornVectorMatrix.one_mul
  mul_zero := ZornVectorMatrix.mul_zero
  zero_mul := ZornVectorMatrix.zero_mul
  mul_add := ZornVectorMatrix.mul_add
  add_mul := ZornVectorMatrix.add_mul
  mul_smul := ZornVectorMatrix.mul_smul
  smul_mul := ZornVectorMatrix.smul_mul
  q_mul := ZornVectorMatrix.norm_mul
  q_one := ZornVectorMatrix.norm_one
  q_zero := ZornVectorMatrix.norm_zero
  re_add x y := by
    change (1 / 2 : ℝ) * ZornVectorMatrix.trace (ZornVectorMatrix.add x y) = _
    rw [ZornVectorMatrix.trace_add]
    exact mul_add (1 / 2 : ℝ) x.trace y.trace
  re_smul c x := by
    change (1 / 2 : ℝ) * ZornVectorMatrix.trace (ZornVectorMatrix.smul c x) = _
    rw [ZornVectorMatrix.trace_smul]; ring
  re_one := by
    change (1 / 2 : ℝ) * ZornVectorMatrix.trace (ZornVectorMatrix.one (R := ℝ)) = 1
    simp [ZornVectorMatrix.trace, ZornVectorMatrix.one]
    norm_num
  conj_def x := by
    change ZornVectorMatrix.conj x =
      ZornVectorMatrix.sub
        (ZornVectorMatrix.smul (2 * ((1 / 2 : ℝ) * ZornVectorMatrix.trace x)) ZornVectorMatrix.one) x
    apply ZornVectorMatrix.ext
    · simp [ZornVectorMatrix.conj, ZornVectorMatrix.sub, ZornVectorMatrix.add, ZornVectorMatrix.neg,
        ZornVectorMatrix.smul, ZornVectorMatrix.trace, ZornVectorMatrix.one]
    · funext i; simp [ZornVectorMatrix.conj, ZornVectorMatrix.sub, ZornVectorMatrix.add,
        ZornVectorMatrix.neg, ZornVectorMatrix.smul, ZornVectorMatrix.one]
    · funext i; simp [ZornVectorMatrix.conj, ZornVectorMatrix.sub, ZornVectorMatrix.add,
        ZornVectorMatrix.neg, ZornVectorMatrix.smul, ZornVectorMatrix.one]
    · simp [ZornVectorMatrix.conj, ZornVectorMatrix.sub, ZornVectorMatrix.add, ZornVectorMatrix.neg,
        ZornVectorMatrix.smul, ZornVectorMatrix.trace, ZornVectorMatrix.one]
  conj_conj := ZornVectorMatrix.conj_conj
  conj_mul_anti := ZornVectorMatrix.conj_mul
  mul_conj x := by
    rw [ZornVectorMatrix.conj_norm_identity_left]
    apply ZornVectorMatrix.ext <;>
      simp [ZornVectorMatrix.scalar, ZornVectorMatrix.smul, ZornVectorMatrix.one]
  conj_mul x := by
    rw [ZornVectorMatrix.conj_norm_identity_right]
    apply ZornVectorMatrix.ext <;>
      simp [ZornVectorMatrix.scalar, ZornVectorMatrix.smul, ZornVectorMatrix.one]
  mul_mul_conj_right x y := by
    change ZornVectorMatrix.mul (ZornVectorMatrix.mul x y) (ZornVectorMatrix.conj y) =
      ZornVectorMatrix.smul (ZornVectorMatrix.norm y) x
    have hconj : ZornVectorMatrix.conj y =
        ZornVectorMatrix.sub (ZornVectorMatrix.smul (ZornVectorMatrix.trace y) ZornVectorMatrix.one) y := by
      apply ZornVectorMatrix.ext <;>
        simp [ZornVectorMatrix.conj, ZornVectorMatrix.sub, ZornVectorMatrix.add,
          ZornVectorMatrix.neg, ZornVectorMatrix.smul, ZornVectorMatrix.trace, ZornVectorMatrix.one]
    have hright : ZornVectorMatrix.mul (ZornVectorMatrix.mul x y) y =
        ZornVectorMatrix.mul x (ZornVectorMatrix.mul y y) := by
      have ha := ZornVectorMatrix.associator_right_alternative x y
      change ZornVectorMatrix.sub (ZornVectorMatrix.mul (ZornVectorMatrix.mul x y) y)
          (ZornVectorMatrix.mul x (ZornVectorMatrix.mul y y)) = ZornVectorMatrix.zero at ha
      apply ZornVectorMatrix.ext
      · have h0 := congrArg ZornVectorMatrix.a ha
        simp only [ZornVectorMatrix.sub, ZornVectorMatrix.add, ZornVectorMatrix.neg, ZornVectorMatrix.zero] at h0
        linarith
      · funext i
        have h0 := congrFun (congrArg ZornVectorMatrix.v ha) i
        dsimp only [ZornVectorMatrix.sub, ZornVectorMatrix.add, ZornVectorMatrix.neg,
          ZornVectorMatrix.zero] at h0
        linarith
      · funext i
        have h0 := congrFun (congrArg ZornVectorMatrix.w ha) i
        dsimp only [ZornVectorMatrix.sub, ZornVectorMatrix.add, ZornVectorMatrix.neg,
          ZornVectorMatrix.zero] at h0
        linarith
      · have h0 := congrArg ZornVectorMatrix.b ha
        dsimp only [ZornVectorMatrix.sub, ZornVectorMatrix.add, ZornVectorMatrix.neg,
          ZornVectorMatrix.zero] at h0
        linarith
    have hsub_r : ∀ a b c : ZornVectorMatrix ℝ,
        ZornVectorMatrix.mul a (ZornVectorMatrix.sub b c) =
          ZornVectorMatrix.sub (ZornVectorMatrix.mul a b) (ZornVectorMatrix.mul a c) := by
      intro a b c
      apply ZornVectorMatrix.ext
      · simp [ZornVectorMatrix.sub, ZornVectorMatrix.mul, ZornVectorMatrix.add, ZornVectorMatrix.neg,
          ZornVec3.dot, Fin.sum_univ_three]; ring
      · funext i; fin_cases i <;>
          simp [ZornVectorMatrix.sub, ZornVectorMatrix.mul, ZornVectorMatrix.add, ZornVectorMatrix.neg,
            ZornVec3.cross] <;> ring
      · funext i; fin_cases i <;>
          simp [ZornVectorMatrix.sub, ZornVectorMatrix.mul, ZornVectorMatrix.add, ZornVectorMatrix.neg,
            ZornVec3.cross] <;> ring
      · simp [ZornVectorMatrix.sub, ZornVectorMatrix.mul, ZornVectorMatrix.add, ZornVectorMatrix.neg,
          ZornVec3.dot, Fin.sum_univ_three]; ring
    have hone_r : ∀ a : ZornVectorMatrix ℝ, ∀ r : ℝ,
        ZornVectorMatrix.mul a (ZornVectorMatrix.smul r ZornVectorMatrix.one) =
          ZornVectorMatrix.smul r a := by
      intro a r
      rw [ZornVectorMatrix.mul_smul, ZornVectorMatrix.mul_one]
    have hmul_conj : ZornVectorMatrix.mul y (ZornVectorMatrix.conj y) =
        ZornVectorMatrix.smul (ZornVectorMatrix.norm y) ZornVectorMatrix.one := by
      rw [ZornVectorMatrix.conj_norm_identity_left]
      apply ZornVectorMatrix.ext <;>
        simp [ZornVectorMatrix.scalar, ZornVectorMatrix.smul, ZornVectorMatrix.one]
    have hsmul_r : ∀ r : ℝ, ∀ a b : ZornVectorMatrix ℝ,
        ZornVectorMatrix.mul a (ZornVectorMatrix.smul r b) =
          ZornVectorMatrix.smul r (ZornVectorMatrix.mul a b) :=
      fun r a b => ZornVectorMatrix.mul_smul r a b
    have hsmul_l : ∀ r : ℝ, ∀ a b : ZornVectorMatrix ℝ,
        ZornVectorMatrix.mul (ZornVectorMatrix.smul r a) b =
          ZornVectorMatrix.smul r (ZornVectorMatrix.mul a b) :=
      fun r a b => ZornVectorMatrix.smul_mul r a b
    calc
      ZornVectorMatrix.mul (ZornVectorMatrix.mul x y) (ZornVectorMatrix.conj y)
          = ZornVectorMatrix.mul (ZornVectorMatrix.mul x y)
              (ZornVectorMatrix.sub (ZornVectorMatrix.smul (ZornVectorMatrix.trace y) ZornVectorMatrix.one) y) := by
                rw [hconj]
      _ = ZornVectorMatrix.sub
              (ZornVectorMatrix.smul (ZornVectorMatrix.trace y) (ZornVectorMatrix.mul x y))
              (ZornVectorMatrix.mul (ZornVectorMatrix.mul x y) y) := by
                rw [hsub_r, hone_r]
      _ = ZornVectorMatrix.sub (ZornVectorMatrix.mul x (ZornVectorMatrix.smul (ZornVectorMatrix.trace y) y))
              (ZornVectorMatrix.mul x (ZornVectorMatrix.mul y y)) := by
                rw [← hsmul_r, hright]
      _ = ZornVectorMatrix.mul x (ZornVectorMatrix.sub
              (ZornVectorMatrix.smul (ZornVectorMatrix.trace y) y) (ZornVectorMatrix.mul y y)) := by
                rw [← hsub_r]
      _ = ZornVectorMatrix.mul x (ZornVectorMatrix.mul y
              (ZornVectorMatrix.sub (ZornVectorMatrix.smul (ZornVectorMatrix.trace y) ZornVectorMatrix.one) y)) := by
                rw [hsub_r y, hone_r y]
      _ = ZornVectorMatrix.mul x (ZornVectorMatrix.mul y (ZornVectorMatrix.conj y)) := by
                rw [← hconj]
      _ = ZornVectorMatrix.smul (ZornVectorMatrix.norm y) x := by
                rw [hmul_conj, hone_r]
  conj_mul_mul_left x y := by
    change ZornVectorMatrix.mul (ZornVectorMatrix.conj x) (ZornVectorMatrix.mul x y) =
      ZornVectorMatrix.smul (ZornVectorMatrix.norm x) y
    have hconj : ZornVectorMatrix.conj x =
        ZornVectorMatrix.sub (ZornVectorMatrix.smul (ZornVectorMatrix.trace x) ZornVectorMatrix.one) x := by
      apply ZornVectorMatrix.ext <;>
        simp [ZornVectorMatrix.conj, ZornVectorMatrix.sub, ZornVectorMatrix.add,
          ZornVectorMatrix.neg, ZornVectorMatrix.smul, ZornVectorMatrix.trace, ZornVectorMatrix.one]
    have hleft : ZornVectorMatrix.mul x (ZornVectorMatrix.mul x y) =
        ZornVectorMatrix.mul (ZornVectorMatrix.mul x x) y := by
      have ha := ZornVectorMatrix.associator_left_alternative x y
      change ZornVectorMatrix.sub (ZornVectorMatrix.mul (ZornVectorMatrix.mul x x) y)
          (ZornVectorMatrix.mul x (ZornVectorMatrix.mul x y)) = ZornVectorMatrix.zero at ha
      apply ZornVectorMatrix.ext
      · have h0 := congrArg ZornVectorMatrix.a ha
        dsimp only [ZornVectorMatrix.sub, ZornVectorMatrix.add, ZornVectorMatrix.neg,
          ZornVectorMatrix.zero] at h0
        linarith
      · funext i
        have h0 := congrFun (congrArg ZornVectorMatrix.v ha) i
        dsimp only [ZornVectorMatrix.sub, ZornVectorMatrix.add, ZornVectorMatrix.neg,
          ZornVectorMatrix.zero] at h0
        linarith
      · funext i
        have h0 := congrFun (congrArg ZornVectorMatrix.w ha) i
        dsimp only [ZornVectorMatrix.sub, ZornVectorMatrix.add, ZornVectorMatrix.neg,
          ZornVectorMatrix.zero] at h0
        linarith
      · have h0 := congrArg ZornVectorMatrix.b ha
        dsimp only [ZornVectorMatrix.sub, ZornVectorMatrix.add, ZornVectorMatrix.neg,
          ZornVectorMatrix.zero] at h0
        linarith
    have hsub_l : ∀ a b c : ZornVectorMatrix ℝ,
        ZornVectorMatrix.mul (ZornVectorMatrix.sub a b) c =
          ZornVectorMatrix.sub (ZornVectorMatrix.mul a c) (ZornVectorMatrix.mul b c) := by
      intro a b c
      apply ZornVectorMatrix.ext
      · simp [ZornVectorMatrix.sub, ZornVectorMatrix.mul, ZornVectorMatrix.add, ZornVectorMatrix.neg,
          ZornVec3.dot, Fin.sum_univ_three]; ring
      · funext i; fin_cases i <;>
          simp [ZornVectorMatrix.sub, ZornVectorMatrix.mul, ZornVectorMatrix.add, ZornVectorMatrix.neg,
            ZornVec3.cross] <;> ring
      · funext i; fin_cases i <;>
          simp [ZornVectorMatrix.sub, ZornVectorMatrix.mul, ZornVectorMatrix.add, ZornVectorMatrix.neg,
            ZornVec3.cross] <;> ring
      · simp [ZornVectorMatrix.sub, ZornVectorMatrix.mul, ZornVectorMatrix.add, ZornVectorMatrix.neg,
          ZornVec3.dot, Fin.sum_univ_three]; ring
    have hone_l : ∀ a : ZornVectorMatrix ℝ, ∀ r : ℝ,
        ZornVectorMatrix.mul (ZornVectorMatrix.smul r ZornVectorMatrix.one) a =
          ZornVectorMatrix.smul r a := by
      intro a r
      rw [ZornVectorMatrix.smul_mul, ZornVectorMatrix.one_mul]
    have hconj_mul : ZornVectorMatrix.mul (ZornVectorMatrix.conj x) x =
        ZornVectorMatrix.smul (ZornVectorMatrix.norm x) ZornVectorMatrix.one := by
      rw [ZornVectorMatrix.conj_norm_identity_right]
      apply ZornVectorMatrix.ext <;>
        simp [ZornVectorMatrix.scalar, ZornVectorMatrix.smul, ZornVectorMatrix.one]
    have hsmul_r : ∀ r : ℝ, ∀ a b : ZornVectorMatrix ℝ,
        ZornVectorMatrix.mul a (ZornVectorMatrix.smul r b) =
          ZornVectorMatrix.smul r (ZornVectorMatrix.mul a b) :=
      fun r a b => ZornVectorMatrix.mul_smul r a b
    have hsmul_l : ∀ r : ℝ, ∀ a b : ZornVectorMatrix ℝ,
        ZornVectorMatrix.mul (ZornVectorMatrix.smul r a) b =
          ZornVectorMatrix.smul r (ZornVectorMatrix.mul a b) :=
      fun r a b => ZornVectorMatrix.smul_mul r a b
    calc
      ZornVectorMatrix.mul (ZornVectorMatrix.conj x) (ZornVectorMatrix.mul x y)
          = ZornVectorMatrix.mul
              (ZornVectorMatrix.sub (ZornVectorMatrix.smul (ZornVectorMatrix.trace x) ZornVectorMatrix.one) x)
              (ZornVectorMatrix.mul x y) := by rw [hconj]
      _ = ZornVectorMatrix.sub
              (ZornVectorMatrix.smul (ZornVectorMatrix.trace x) (ZornVectorMatrix.mul x y))
              (ZornVectorMatrix.mul x (ZornVectorMatrix.mul x y)) := by rw [hsub_l, hone_l]
      _ = ZornVectorMatrix.sub
              (ZornVectorMatrix.mul (ZornVectorMatrix.smul (ZornVectorMatrix.trace x) x) y)
              (ZornVectorMatrix.mul (ZornVectorMatrix.mul x x) y) := by
                rw [← hsmul_l, hleft]
      _ = ZornVectorMatrix.mul
              (ZornVectorMatrix.sub (ZornVectorMatrix.smul (ZornVectorMatrix.trace x) x)
                (ZornVectorMatrix.mul x x)) y := by rw [← hsub_l]
      _ = ZornVectorMatrix.mul (ZornVectorMatrix.mul (ZornVectorMatrix.conj x) x) y := by
            rw [hconj,
              hsub_l (ZornVectorMatrix.smul (ZornVectorMatrix.trace x) ZornVectorMatrix.one) x x,
              hone_l x]
      _ = ZornVectorMatrix.smul (ZornVectorMatrix.norm x) y := by
            rw [hconj_mul, hone_l]

/-- Canonical split associative 3-form $\varphi' \in \Lambda^3 (\mathbb{R}^{3,4})^*$
induced from the imaginary split-octonion commutator cross product. -/
def splitAssociativeThreeForm : AlternatingMap ℝ R34 ℝ (Fin 3) :=
  imaginaryCommutatorExteriorMap.compAlternatingMap
    ((exteriorPower.ιMulti ℝ 3).compLinearMap r34ToImZorn.toLinearMap)

@[simp] theorem splitAssociativeThreeForm_apply (v : Fin 3 → R34) :
    splitAssociativeThreeForm v =
      imaginaryThreeForm (r34ToImZorn (v 0)) (r34ToImZorn (v 1)) (r34ToImZorn (v 2)) := by
  simp only [splitAssociativeThreeForm, LinearMap.compAlternatingMap_apply,
    AlternatingMap.compLinearMap_apply, LinearEquiv.coe_coe]
  have hvec : (fun k : Fin 3 => r34ToImZorn (v k)) =
      ![r34ToImZorn (v 0), r34ToImZorn (v 1), r34ToImZorn (v 2)] := by
    funext k; fin_cases k <;> rfl
  rw [hvec, imaginaryCommutatorExteriorMap_ιMulti, ← imaginaryThreeForm_eq_imaginaryCommutatorForm]

theorem splitAssociativeThreeForm_eq_exteriorMap (v : Fin 3 → R34) :
    splitAssociativeThreeForm v =
      imaginaryCommutatorExteriorMap
        (exteriorPower.ιMulti ℝ 3
          ![r34ToImZorn (v 0), r34ToImZorn (v 1), r34ToImZorn (v 2)]) := by
  rw [imaginaryCommutatorExteriorMap_ιMulti, ← imaginaryThreeForm_eq_imaginaryCommutatorForm,
    splitAssociativeThreeForm_apply]

theorem splitAssociativeThreeForm_nontrivial :
    splitAssociativeThreeForm
        ![(![1, 0, 0], (0 : Fin 4 → ℝ)), (![0, 1, 0], 0), (![0, 0, 1], 0)] ≠ 0 := by
  rw [splitAssociativeThreeForm_apply]
  have hr0 : r34ToImZorn (![1, 0, 0], (0 : Fin 4 → ℝ)) =
      ⟨{ a := 0, b := 0, x := ![1, 0, 0], y := ![-1, 0, 0] }, by
        rw [mem_imaginary_iff]; change (0 : ℝ) + 0 = 0; ring⟩ := by
    apply Subtype.ext; apply InfoGeometry.Canonical.ZornMatrix.ext
    · simp [r34ToImZorn, imaginaryCoordLinearEquiv_symm_val]
    · simp [r34ToImZorn, imaginaryCoordLinearEquiv_symm_val]
    · funext i; fin_cases i <;> simp [r34ToImZorn, imaginaryCoordLinearEquiv_symm_val]
    · funext i; fin_cases i <;> simp [r34ToImZorn, imaginaryCoordLinearEquiv_symm_val]
  have hr1 : r34ToImZorn (![0, 1, 0], (0 : Fin 4 → ℝ)) =
      ⟨{ a := 0, b := 0, x := ![0, 1, 0], y := ![0, -1, 0] }, by
        rw [mem_imaginary_iff]; change (0 : ℝ) + 0 = 0; ring⟩ := by
    apply Subtype.ext; apply InfoGeometry.Canonical.ZornMatrix.ext
    · simp [r34ToImZorn, imaginaryCoordLinearEquiv_symm_val]
    · simp [r34ToImZorn, imaginaryCoordLinearEquiv_symm_val]
    · funext i; fin_cases i <;> simp [r34ToImZorn, imaginaryCoordLinearEquiv_symm_val]
    · funext i; fin_cases i <;> simp [r34ToImZorn, imaginaryCoordLinearEquiv_symm_val]
  have hr2 : r34ToImZorn (![0, 0, 1], (0 : Fin 4 → ℝ)) =
      ⟨{ a := 0, b := 0, x := ![0, 0, 1], y := ![0, 0, -1] }, by
        rw [mem_imaginary_iff]; change (0 : ℝ) + 0 = 0; ring⟩ := by
    apply Subtype.ext; apply InfoGeometry.Canonical.ZornMatrix.ext
    · simp [r34ToImZorn, imaginaryCoordLinearEquiv_symm_val]
    · simp [r34ToImZorn, imaginaryCoordLinearEquiv_symm_val]
    · funext i; fin_cases i <;> simp [r34ToImZorn, imaginaryCoordLinearEquiv_symm_val]
    · funext i; fin_cases i <;> simp [r34ToImZorn, imaginaryCoordLinearEquiv_symm_val]
  have harg : (![(![1, 0, 0], (0 : Fin 4 → ℝ)), (![0, 1, 0], 0), (![0, 0, 1], 0)] : Fin 3 → R34) 0 =
        (![1, 0, 0], (0 : Fin 4 → ℝ)) ∧
      (![(![1, 0, 0], (0 : Fin 4 → ℝ)), (![0, 1, 0], 0), (![0, 0, 1], 0)] : Fin 3 → R34) 1 =
        (![0, 1, 0], (0 : Fin 4 → ℝ)) ∧
      (![(![1, 0, 0], (0 : Fin 4 → ℝ)), (![0, 1, 0], 0), (![0, 0, 1], 0)] : Fin 3 → R34) 2 =
        (![0, 0, 1], (0 : Fin 4 → ℝ)) :=
    ⟨rfl, rfl, rfl⟩
  rw [harg.1, harg.2.1, harg.2.2, hr0, hr1, hr2]
  have hval :
      imaginaryThreeForm
        ⟨{ a := 0, b := 0, x := ![1, 0, 0], y := ![-1, 0, 0] }, by
          rw [mem_imaginary_iff]; change (0 : ℝ) + 0 = 0; ring⟩
        ⟨{ a := 0, b := 0, x := ![0, 1, 0], y := ![0, -1, 0] }, by
          rw [mem_imaginary_iff]; change (0 : ℝ) + 0 = 0; ring⟩
        ⟨{ a := 0, b := 0, x := ![0, 0, 1], y := ![0, 0, -1] }, by
          rw [mem_imaginary_iff]; change (0 : ℝ) + 0 = 0; ring⟩ = -2 := by
    let z0 : InfoGeometry.Canonical.ZornMatrix ℝ := { a := 0, b := 0, x := ![1, 0, 0], y := ![-1, 0, 0] }
    let z1 : InfoGeometry.Canonical.ZornMatrix ℝ := { a := 0, b := 0, x := ![0, 1, 0], y := ![0, -1, 0] }
    have hz01 : z0.mul z1 = { a := 0, b := 0, x := ![0, 0, -1], y := ![0, 0, 1] } := by
      apply InfoGeometry.Canonical.ZornMatrix.ext
      · simp [z0, z1, InfoGeometry.Canonical.ZornMatrix.mul, InfoGeometry.Canonical.ZornMatrix.dot]
      · simp [z0, z1, InfoGeometry.Canonical.ZornMatrix.mul, InfoGeometry.Canonical.ZornMatrix.dot]
      · funext i; fin_cases i <;>
          simp [z0, z1, InfoGeometry.Canonical.ZornMatrix.mul, InfoGeometry.Canonical.ZornMatrix.cross]
      · funext i; fin_cases i <;>
          simp [z0, z1, InfoGeometry.Canonical.ZornMatrix.mul, InfoGeometry.Canonical.ZornMatrix.cross]
    have hz10 : z1.mul z0 = { a := 0, b := 0, x := ![0, 0, 1], y := ![0, 0, -1] } := by
      apply InfoGeometry.Canonical.ZornMatrix.ext
      · simp [z0, z1, InfoGeometry.Canonical.ZornMatrix.mul, InfoGeometry.Canonical.ZornMatrix.dot]
      · simp [z0, z1, InfoGeometry.Canonical.ZornMatrix.mul, InfoGeometry.Canonical.ZornMatrix.dot]
      · funext i; fin_cases i <;>
          simp [z0, z1, InfoGeometry.Canonical.ZornMatrix.mul, InfoGeometry.Canonical.ZornMatrix.cross]
      · funext i; fin_cases i <;>
          simp [z0, z1, InfoGeometry.Canonical.ZornMatrix.mul, InfoGeometry.Canonical.ZornMatrix.cross]
    simp only [imaginaryThreeForm,
      InfoGeometry.Lie.SplitOctonionImaginaryThreeForm.imaginaryCross,
      imaginaryPolarBilin_apply, InfoGeometry.Lie.SplitOctonionImaginaryAction.imaginaryPolar,
      InfoGeometry.Algebra.Zorn.ZornMatrix.detZ,
      InfoGeometry.Algebra.Zorn.KingdonCanonicalBridge.realCrossProduct3,
      InfoGeometry.Canonical.ZornMatrix.dot]
    rw [show ({ a := (0 : ℝ), b := 0, x := ![1, 0, 0], y := ![-1, 0, 0] } :
            InfoGeometry.Canonical.ZornMatrix ℝ) *
          { a := 0, b := 0, x := ![0, 1, 0], y := ![0, -1, 0] } = z0.mul z1 from rfl,
      show ({ a := (0 : ℝ), b := 0, x := ![0, 1, 0], y := ![0, -1, 0] } :
            InfoGeometry.Canonical.ZornMatrix ℝ) *
          { a := 0, b := 0, x := ![1, 0, 0], y := ![-1, 0, 0] } = z1.mul z0 from rfl,
      hz01, hz10]
    simp [InfoGeometry.Canonical.ZornMatrix.sub_def, InfoGeometry.Canonical.ZornMatrix.add_def]
    norm_num
  rw [hval]
  norm_num

/-! ## Section 2: Stabilizer `g₂' = Der(𝕆') ↪ so(4,3) ↪ so(5,5)` (`finrank = 14`) & Killing Signature -/

/-- The 21-dimensional orthogonal Lie algebra `so(Im(𝕆'))` of endomorphisms skew-adjoint
with respect to `imaginaryPolarBilin`. -/
def soImO : LieSubalgebra ℝ (Module.End ℝ ImO) where
  carrier := {T | ∀ X Y : ImO, imaginaryPolarBilin (T X) Y + imaginaryPolarBilin X (T Y) = 0}
  zero_mem' X Y := by
    simp only [LinearMap.zero_apply, LinearMap.map_zero, add_zero]
  add_mem' {T U} hT hU X Y := by
    simp only [LinearMap.add_apply, map_add]
    exact real_skew_add (hT X Y) (hU X Y)
  smul_mem' r {T} hT X Y := by
    simp only [LinearMap.smul_apply, map_smul, smul_eq_mul]
    exact real_skew_smul (hT X Y)
  lie_mem' {T U} hT hU X Y := by
    rw [LieRing.of_associative_ring_bracket]
    change imaginaryPolarBilin (T (U X) - U (T X)) Y +
        imaginaryPolarBilin X (T (U Y) - U (T Y)) = 0
    rw [map_sub, map_sub]
    have h1 := hT (U X) Y
    have h2 := hU X (T Y)
    have h3 := hU (T X) Y
    have h4 := hT X (U Y)
    change imaginaryPolarBilin (T (U X)) Y + imaginaryPolarBilin (U X) (T Y) = 0 at h1
    change imaginaryPolarBilin (U X) (T Y) + imaginaryPolarBilin X (U (T Y)) = 0 at h2
    change imaginaryPolarBilin (U (T X)) Y + imaginaryPolarBilin (T X) (U Y) = 0 at h3
    change imaginaryPolarBilin (T X) (U Y) + imaginaryPolarBilin X (T (U Y)) = 0 at h4
    exact real_skew_lie4 h1 h2 h3 h4

/-- Stabilizer Lie subalgebra of the split associative 3-form `φ'` inside `so(Im(𝕆')) ≅ so(4,3)`. -/
def splitThreeFormStabilizer : LieSubalgebra ℝ (Module.End ℝ ImO) where
  carrier := {T | T ∈ soImO ∧ ∀ X Y Z : ImO,
    imaginaryThreeForm (T X) Y Z + imaginaryThreeForm X (T Y) Z + imaginaryThreeForm X Y (T Z) = 0}
  zero_mem' := ⟨soImO.zero_mem, fun X Y Z => by
    have hzL : ∀ A : ImO, ImCross (0 : ImO) A = 0 := fun A => by
      apply Subtype.ext
      change (1 / 2 : ℝ) • ((0 : CZ) * A.1 - A.1 * 0) = 0
      rw [InfoGeometry.Algebra.Zorn.CanonicalVectorMatrixBridge.zero_mul,
        InfoGeometry.Algebra.Zorn.CanonicalVectorMatrixBridge.mul_zero, sub_self, smul_zero]
    have hzR : ∀ A : ImO, ImCross A (0 : ImO) = 0 := fun A => by
      apply Subtype.ext
      change (1 / 2 : ℝ) • (A.1 * (0 : CZ) - 0 * A.1) = 0
      rw [InfoGeometry.Algebra.Zorn.CanonicalVectorMatrixBridge.zero_mul,
        InfoGeometry.Algebra.Zorn.CanonicalVectorMatrixBridge.mul_zero, sub_self, smul_zero]
    change imaginaryPolarBilin (ImCross (0 : ImO) Y) Z +
      imaginaryPolarBilin (ImCross X 0) Z +
      imaginaryPolarBilin (ImCross X Y) 0 = 0
    rw [hzL Y, hzR X, map_zero, LinearMap.zero_apply, LinearMap.map_zero,
      add_zero, add_zero]⟩
  add_mem' {T U} hT hU := ⟨soImO.add_mem hT.1 hU.1, fun X Y Z => by
    have hT' := hT.2 X Y Z
    have hU' := hU.2 X Y Z
    simp only [LinearMap.add_apply, imaginaryThreeForm_eq_imaginaryCommutatorForm] at hT' hU' ⊢
    rw [imaginaryCommutatorForm_add_left, imaginaryCommutatorForm_add_middle,
      imaginaryCommutatorForm_add_last]
    exact real_three_add hT' hU'⟩
  smul_mem' r {T} hT := ⟨soImO.smul_mem r hT.1, fun X Y Z => by
    have hT' := hT.2 X Y Z
    simp only [LinearMap.smul_apply, imaginaryThreeForm_eq_imaginaryCommutatorForm] at hT' ⊢
    rw [imaginaryCommutatorForm_smul_left, imaginaryCommutatorForm_smul_middle,
      imaginaryCommutatorForm_smul_last]
    exact real_three_smul hT'⟩
  lie_mem' {T U} hT hU := by
    refine ⟨soImO.lie_mem hT.1 hU.1, fun X Y Z => ?_⟩
    rw [LieRing.of_associative_ring_bracket]
    have h3 : ∀ (A : Module.End ℝ ImO) (a b c : ImO),
        (∀ x y z, imaginaryThreeForm (A x) y z + imaginaryThreeForm x (A y) z +
          imaginaryThreeForm x y (A z) = 0) →
        imaginaryThreeForm (A a) b c + imaginaryThreeForm a (A b) c +
          imaginaryThreeForm a b (A c) = 0 := fun A a b c h => h a b c
    have hTU1 := h3 T (U X) Y Z hT.2
    have hTU2 := h3 T X (U Y) Z hT.2
    have hTU3 := h3 T X Y (U Z) hT.2
    have hUT1 := h3 U (T X) Y Z hU.2
    have hUT2 := h3 U X (T Y) Z hU.2
    have hUT3 := h3 U X Y (T Z) hU.2
    simp only [LinearMap.sub_apply, Module.End.mul_apply,
      imaginaryThreeForm_eq_imaginaryCommutatorForm] at hTU1 hTU2 hTU3 hUT1 hUT2 hUT3 ⊢
    have hsub1 : imaginaryCommutatorForm (T (U X) - U (T X)) Y Z =
        imaginaryCommutatorForm (T (U X)) Y Z - imaginaryCommutatorForm (U (T X)) Y Z := by
      rw [sub_eq_add_neg, imaginaryCommutatorForm_add_left,
        show -U (T X) = (-1 : ℝ) • U (T X) by module, imaginaryCommutatorForm_smul_left]
      simp [sub_eq_add_neg]
    have hsub2 : imaginaryCommutatorForm X (T (U Y) - U (T Y)) Z =
        imaginaryCommutatorForm X (T (U Y)) Z - imaginaryCommutatorForm X (U (T Y)) Z := by
      rw [sub_eq_add_neg, imaginaryCommutatorForm_add_middle,
        show -U (T Y) = (-1 : ℝ) • U (T Y) by module, imaginaryCommutatorForm_smul_middle]
      simp [sub_eq_add_neg]
    have hsub3 : imaginaryCommutatorForm X Y (T (U Z) - U (T Z)) =
        imaginaryCommutatorForm X Y (T (U Z)) - imaginaryCommutatorForm X Y (U (T Z)) := by
      rw [sub_eq_add_neg, imaginaryCommutatorForm_add_last,
        show -U (T Z) = (-1 : ℝ) • U (T Z) by module, imaginaryCommutatorForm_smul_last]
      simp [sub_eq_add_neg]
    rw [hsub1, hsub2, hsub3]
    -- Reassemble the 6 terms: (TU1 + TU2 + TU3) - (UT1 + UT2 + UT3)
    have hcomb : (imaginaryCommutatorForm (T (U X)) Y Z - imaginaryCommutatorForm (U (T X)) Y Z) +
        (imaginaryCommutatorForm X (T (U Y)) Z - imaginaryCommutatorForm X (U (T Y)) Z) +
        (imaginaryCommutatorForm X Y (T (U Z)) - imaginaryCommutatorForm X Y (U (T Z))) =
        (imaginaryCommutatorForm (T (U X)) Y Z + imaginaryCommutatorForm (U X) (T Y) Z +
          imaginaryCommutatorForm (U X) Y (T Z)) +
        (imaginaryCommutatorForm (T X) (U Y) Z + imaginaryCommutatorForm X (T (U Y)) Z +
          imaginaryCommutatorForm X (U Y) (T Z)) +
        (imaginaryCommutatorForm (T X) Y (U Z) + imaginaryCommutatorForm X (T Y) (U Z) +
          imaginaryCommutatorForm X Y (T (U Z))) -
        (imaginaryCommutatorForm (U (T X)) Y Z + imaginaryCommutatorForm (T X) (U Y) Z +
          imaginaryCommutatorForm (T X) Y (U Z)) -
        (imaginaryCommutatorForm (U X) (T Y) Z + imaginaryCommutatorForm X (U (T Y)) Z +
          imaginaryCommutatorForm X (T Y) (U Z)) -
        (imaginaryCommutatorForm (U X) Y (T Z) + imaginaryCommutatorForm X (U Y) (T Z) +
          imaginaryCommutatorForm X Y (U (T Z))) := by abel
    rw [hcomb, hTU1, hTU2, hTU3, hUT1, hUT2, hUT3]
    norm_num

theorem splitThreeFormStabilizer_le_soImO : splitThreeFormStabilizer ≤ soImO :=
  fun _ h => h.1

private lemma derivation_trace_zero (D : G2Der) (X : CZ) :
    InfoGeometry.Algebra.Zorn.KingdonCanonicalBridge.realZornTrace (D.1 X) = 0 := by
  let p := derivationParameters (canonicalToVectorDerivation D)
  have hp : parameterDerivation p = canonicalToVectorDerivation D :=
    parameterLinearEquiv.right_inv (canonicalToVectorDerivation D)
  have h1 : canonicalVectorEquiv (D.1 X) =
      (parameterAction p) (canonicalVectorEquiv X) := by
    have h := congrArg (fun f : VDer => f (canonicalVectorEquiv X)) hp
    simpa [canonicalToVectorDerivation_apply, parameterDerivation] using h.symm
  change InfoGeometry.Algebra.ZornVectorMatrix.trace (canonicalVectorEquiv (D.1 X)) = 0
  rw [h1]
  simp [parameterAction, InfoGeometry.Algebra.ZornVectorMatrix.trace]

private lemma derivation_polar_skew (D : G2Der) (X Y : ImO) :
    imaginaryPolarBilin ⟨D.1 X.1, by rw [mem_imaginary_iff]; exact derivation_trace_zero D X.1⟩ Y +
      imaginaryPolarBilin X ⟨D.1 Y.1, by rw [mem_imaginary_iff]; exact derivation_trace_zero D Y.1⟩ = 0 := by
  change -traceLinear (D.1 X.1 * Y.1) + -traceLinear (X.1 * D.1 Y.1) = 0
  have h := derivation_trace_zero D (X.1 * Y.1)
  rw [D.2 X.1 Y.1] at h
  change traceLinear (D.1 X.1 * Y.1 + X.1 * D.1 Y.1) = 0 at h
  rw [map_add] at h
  exact real_two_sum_eq_zero h

private def restrictDerivationToIm (D : G2Der) : Module.End ℝ ImO where
  toFun X := ⟨D.1 X.1, by rw [mem_imaginary_iff]; exact derivation_trace_zero D X.1⟩
  map_add' X Y := by apply Subtype.ext; exact D.1.map_add X.1 Y.1
  map_smul' r X := by apply Subtype.ext; exact D.1.map_smul r X.1

private lemma restrictDerivationToIm_cross (D : G2Der) (X Y : ImO) :
    restrictDerivationToIm D (ImCross X Y) =
      ImCross (restrictDerivationToIm D X) Y +
        ImCross X (restrictDerivationToIm D Y) := by
  apply Subtype.ext
  change D.1 ((1 / 2 : ℝ) • (X.1 * Y.1 - Y.1 * X.1)) =
    (1 / 2 : ℝ) • (D.1 X.1 * Y.1 - Y.1 * D.1 X.1) +
      (1 / 2 : ℝ) • (X.1 * D.1 Y.1 - D.1 Y.1 * X.1)
  rw [map_smul, map_sub, D.2 X.1 Y.1, D.2 Y.1 X.1]
  module

private lemma restrictDerivationToIm_mem (D : G2Der) :
    restrictDerivationToIm D ∈ splitThreeFormStabilizer := by
  refine ⟨fun X Y => derivation_polar_skew D X Y, fun X Y Z => ?_⟩
  simp only [imaginaryThreeForm_eq_imaginaryCommutatorForm]
  exact commutatorForm_lieDerivative_eq_zero_of_cross_derivation
    (restrictDerivationToIm D) (restrictDerivationToIm_cross D)
    (fun A B => derivation_polar_skew D A B) X Y Z

private lemma traceLinear_one_eq_two : traceLinear (1 : CZ) = 2 := by
  change (1 : CZ).a + (1 : CZ).b = 2
  have ha : (1 : CZ).a = 1 := rfl
  have hb : (1 : CZ).b = 1 := rfl
  rw [ha, hb]
  norm_num

private def czImProj (X : CZ) : ImO :=
  ⟨X - (InfoGeometry.Algebra.Zorn.KingdonCanonicalBridge.realZornTrace X / 2) • (1 : CZ), by
    rw [mem_imaginary_iff]; change traceLinear _ = 0
    rw [map_sub, map_smul, smul_eq_mul, traceLinear_one_eq_two]
    exact real_sub_half_add_zero _⟩

private def extendImToCZ (T : Module.End ℝ ImO) : EndCZ where
  toFun X := (T (czImProj X)).1
  map_add' X Y := by
    have htr : InfoGeometry.Algebra.Zorn.KingdonCanonicalBridge.realZornTrace (X + Y) =
        InfoGeometry.Algebra.Zorn.KingdonCanonicalBridge.realZornTrace X +
          InfoGeometry.Algebra.Zorn.KingdonCanonicalBridge.realZornTrace Y :=
      traceLinear.map_add X Y
    have him : czImProj (X + Y) = czImProj X + czImProj Y := by
      apply Subtype.ext
      change (X + Y) - (InfoGeometry.Algebra.Zorn.KingdonCanonicalBridge.realZornTrace (X + Y) / 2) • (1 : CZ) =
        (X - (InfoGeometry.Algebra.Zorn.KingdonCanonicalBridge.realZornTrace X / 2) • (1 : CZ)) +
          (Y - (InfoGeometry.Algebra.Zorn.KingdonCanonicalBridge.realZornTrace Y / 2) • (1 : CZ))
      rw [htr]
      module
    rw [him, T.map_add]
    rfl
  map_smul' r X := by
    have htr : InfoGeometry.Algebra.Zorn.KingdonCanonicalBridge.realZornTrace (r • X) =
        r * InfoGeometry.Algebra.Zorn.KingdonCanonicalBridge.realZornTrace X :=
      traceLinear.map_smul r X
    have him : czImProj (r • X) = r • czImProj X := by
      apply Subtype.ext
      change r • X - (InfoGeometry.Algebra.Zorn.KingdonCanonicalBridge.realZornTrace (r • X) / 2) • (1 : CZ) =
        r • (X - (InfoGeometry.Algebra.Zorn.KingdonCanonicalBridge.realZornTrace X / 2) • (1 : CZ))
      rw [htr]
      module
    rw [him, T.map_smul]
    rfl

private lemma extendImToCZ_one (T : Module.End ℝ ImO) : extendImToCZ T (1 : CZ) = 0 := by
  change (T (czImProj (1 : CZ))).1 = 0
  have h0 : czImProj (1 : CZ) = 0 := by
    apply Subtype.ext
    have htr : InfoGeometry.Algebra.Zorn.KingdonCanonicalBridge.realZornTrace (1 : CZ) = 2 :=
      traceLinear_one_eq_two
    change (1 : CZ) - (InfoGeometry.Algebra.Zorn.KingdonCanonicalBridge.realZornTrace (1 : CZ) / 2) • (1 : CZ) = 0
    rw [htr]
    module
  rw [h0, T.map_zero]
  rfl

private lemma extendImToCZ_im (T : Module.End ℝ ImO) (X : ImO) :
    extendImToCZ T X.1 = (T X).1 := by
  change (T (czImProj X.1)).1 = (T X).1
  have him : czImProj X.1 = X := by
    apply Subtype.ext
    have hx : InfoGeometry.Algebra.Zorn.KingdonCanonicalBridge.realZornTrace X.1 = 0 :=
      (mem_imaginary_iff X.1).mp X.2
    change X.1 - (InfoGeometry.Algebra.Zorn.KingdonCanonicalBridge.realZornTrace X.1 / 2) • (1 : CZ) = X.1
    rw [hx]
    module
  rw [him]

private lemma stabilizer_cross_leibniz (T : splitThreeFormStabilizer) (X Y : ImO) :
    T.1 (ImCross X Y) =
      ImCross (T.1 X) Y + ImCross X (T.1 Y) := by
  have hd : T.1 (ImCross X Y) -
      (ImCross (T.1 X) Y + ImCross X (T.1 Y)) = 0 := by
    apply imaginaryPolarBilin_nondegenerate
    intro Z
    rw [map_sub, map_add]
    have h3 := T.2.2 X Y Z
    have hskew := T.2.1 (ImCross X Y) Z
    change imaginaryThreeForm (T.1 X) Y Z + imaginaryThreeForm X (T.1 Y) Z +
      imaginaryThreeForm X Y (T.1 Z) = 0 at h3
    change imaginaryPolarBilin (T.1 (ImCross X Y)) Z +
      imaginaryPolarBilin (ImCross X Y) (T.1 Z) = 0 at hskew
    unfold imaginaryThreeForm at h3
    change imaginaryPolarBilin (ImCross (T.1 X) Y) Z +
        imaginaryPolarBilin (ImCross X (T.1 Y)) Z +
        imaginaryPolarBilin (ImCross X Y) (T.1 Z) = 0 at h3
    have h3' : imaginaryPolarBilin (ImCross X Y) (T.1 Z) =
        -(imaginaryPolarBilin (ImCross (T.1 X) Y) Z +
          imaginaryPolarBilin (ImCross X (T.1 Y)) Z) :=
      eq_neg_of_add_eq_zero_right h3
    rw [h3'] at hskew
    have hskew' : -imaginaryPolarBilin (T.1 (ImCross X Y)) Z +
        (imaginaryPolarBilin (ImCross (T.1 X) Y) Z + imaginaryPolarBilin (ImCross X (T.1 Y)) Z) = 0 := by
      linear_combination -hskew
    exact real_leibniz_cancel hskew'
  exact sub_eq_zero.mp hd

private lemma extendImToCZ_isDerivation (T : splitThreeFormStabilizer) :
    IsDerivation (extendImToCZ T.1) := by
  intro X Y
  let a : ℝ := InfoGeometry.Algebra.Zorn.KingdonCanonicalBridge.realZornTrace X / 2
  let b : ℝ := InfoGeometry.Algebra.Zorn.KingdonCanonicalBridge.realZornTrace Y / 2
  let X₀ : ImO := ⟨X - a • (1 : CZ), by
    rw [mem_imaginary_iff]; change traceLinear _ = 0
    rw [map_sub, map_smul, smul_eq_mul, traceLinear_one_eq_two]
    change InfoGeometry.Algebra.Zorn.KingdonCanonicalBridge.realZornTrace X -
      (InfoGeometry.Algebra.Zorn.KingdonCanonicalBridge.realZornTrace X / 2) * 2 = 0
    exact real_sub_half_add_zero _⟩
  let Y₀ : ImO := ⟨Y - b • (1 : CZ), by
    rw [mem_imaginary_iff]; change traceLinear _ = 0
    rw [map_sub, map_smul, smul_eq_mul, traceLinear_one_eq_two]
    change InfoGeometry.Algebra.Zorn.KingdonCanonicalBridge.realZornTrace Y -
      (InfoGeometry.Algebra.Zorn.KingdonCanonicalBridge.realZornTrace Y / 2) * 2 = 0
    exact real_sub_half_add_zero _⟩
  have hX : X = a • (1 : CZ) + X₀.1 := by
    change X = a • (1 : CZ) + (X - a • (1 : CZ)); module
  have hY : Y = b • (1 : CZ) + Y₀.1 := by
    change Y = b • (1 : CZ) + (Y - b • (1 : CZ)); module
  have him_prod : X₀.1 * Y₀.1 =
      (-(1 / 2 : ℝ) * imaginaryPolarBilin X₀ Y₀) • (1 : CZ) +
        (ImCross X₀ Y₀).1 := by
    rw [imaginaryPolarBilin_apply]
    exact imaginary_mul_decomposition X₀ Y₀
  have hmul_XY : X * Y =
      (a * b) • (1 : CZ) + a • Y₀.1 + b • X₀.1 +
        (-(1 / 2 : ℝ) * imaginaryPolarBilin X₀ Y₀) • (1 : CZ) +
        (ImCross X₀ Y₀).1 := by
    conv_lhs => rw [hX, hY]
    change (a • (1 : CZ) + X₀.1) * (b • (1 : CZ) + Y₀.1) = _
    simp only [InfoGeometry.Algebra.Zorn.CanonicalVectorMatrixBridge.add_mul,
      InfoGeometry.Algebra.Zorn.CanonicalVectorMatrixBridge.mul_add,
      InfoGeometry.Algebra.Zorn.CanonicalVectorMatrixBridge.smul_mul,
      InfoGeometry.Algebra.Zorn.CanonicalVectorMatrixBridge.mul_smul,
      InfoGeometry.Algebra.Zorn.CanonicalVectorMatrixBridge.one_mul,
      InfoGeometry.Algebra.Zorn.CanonicalVectorMatrixBridge.mul_one, him_prod]
    module
  have hLHS : extendImToCZ T.1 (X * Y) =
      a • (T.1 Y₀).1 + b • (T.1 X₀).1 + (T.1 (ImCross X₀ Y₀)).1 := by
    rw [hmul_XY]
    simp only [map_add, map_smul, extendImToCZ_one, smul_zero, zero_add, add_zero,
      extendImToCZ_im]
  have hTX : extendImToCZ T.1 X = (T.1 X₀).1 := by
    conv_lhs => rw [hX]
    rw [map_add, map_smul, extendImToCZ_one, smul_zero, zero_add, extendImToCZ_im]
  have hTY : extendImToCZ T.1 Y = (T.1 Y₀).1 := by
    conv_lhs => rw [hY]
    rw [map_add, map_smul, extendImToCZ_one, smul_zero, zero_add, extendImToCZ_im]
  have hTX_Y : extendImToCZ T.1 X * Y =
      b • (T.1 X₀).1 +
        (-(1 / 2 : ℝ) * imaginaryPolarBilin (T.1 X₀) Y₀) • (1 : CZ) +
        (ImCross (T.1 X₀) Y₀).1 := by
    rw [hTX]
    conv_lhs => rw [hY]
    rw [InfoGeometry.Algebra.Zorn.CanonicalVectorMatrixBridge.mul_add,
      InfoGeometry.Algebra.Zorn.CanonicalVectorMatrixBridge.mul_smul,
      InfoGeometry.Algebra.Zorn.CanonicalVectorMatrixBridge.mul_one]
    have hm := imaginary_mul_decomposition (T.1 X₀) Y₀
    rw [← imaginaryPolarBilin_apply] at hm
    change b • (T.1 X₀).1 + (T.1 X₀).1 * Y₀.1 = _
    rw [hm]
    module
  have hX_TY : X * extendImToCZ T.1 Y =
      a • (T.1 Y₀).1 +
        (-(1 / 2 : ℝ) * imaginaryPolarBilin X₀ (T.1 Y₀)) • (1 : CZ) +
        (ImCross X₀ (T.1 Y₀)).1 := by
    rw [hTY]
    conv_lhs => rw [hX]
    rw [InfoGeometry.Algebra.Zorn.CanonicalVectorMatrixBridge.add_mul,
      InfoGeometry.Algebra.Zorn.CanonicalVectorMatrixBridge.smul_mul,
      InfoGeometry.Algebra.Zorn.CanonicalVectorMatrixBridge.one_mul]
    have hm := imaginary_mul_decomposition X₀ (T.1 Y₀)
    rw [← imaginaryPolarBilin_apply] at hm
    change a • (T.1 Y₀).1 + X₀.1 * (T.1 Y₀).1 = _
    rw [hm]
    module
  rw [hLHS, hTX_Y, hX_TY]
  have hskew := T.2.1 X₀ Y₀
  have hcross := stabilizer_cross_leibniz T X₀ Y₀
  have hcross_coe : (T.1 (ImCross X₀ Y₀)).1 =
      (ImCross (T.1 X₀) Y₀).1 + (ImCross X₀ (T.1 Y₀)).1 := by
    rw [hcross]; rfl
  rw [hcross_coe]
  have hscalar : (-(1 / 2 : ℝ) * imaginaryPolarBilin (T.1 X₀) Y₀) • (1 : CZ) +
      (-(1 / 2 : ℝ) * imaginaryPolarBilin X₀ (T.1 Y₀)) • (1 : CZ) = 0 := by
    rw [← add_smul, real_neg_half_skew hskew, zero_smul]
  calc
    a • (T.1 Y₀).1 + b • (T.1 X₀).1 +
        ((ImCross (T.1 X₀) Y₀).1 + (ImCross X₀ (T.1 Y₀)).1)
        = (b • (T.1 X₀).1 + (ImCross (T.1 X₀) Y₀).1) +
            (a • (T.1 Y₀).1 + (ImCross X₀ (T.1 Y₀)).1) + 0 := by module
    _ = _ := by rw [← hscalar]; module

/-- Exact Lie algebra isomorphism `RealSplitG2LieAlgebra ≃ₗ⁅ℝ⁆ splitThreeFormStabilizer`,
proving that the stabilizer of `φ'` inside `so(4,3)` is `Der(𝕆') = g₂'`. -/
def realSplitG2EquivStabilizer :
    G2Der ≃ₗ⁅ℝ⁆ splitThreeFormStabilizer where
  toFun D := ⟨restrictDerivationToIm D, restrictDerivationToIm_mem D⟩
  invFun T := ⟨extendImToCZ T.1, extendImToCZ_isDerivation T⟩
  left_inv D := by
    apply Subtype.ext
    apply LinearMap.ext
    intro X
    have h1 : D.1 (1 : CZ) = 0 := by
      have hsq := D.2 (1 : CZ) (1 : CZ)
      simp only [InfoGeometry.Algebra.Zorn.CanonicalVectorMatrixBridge.one_mul,
        InfoGeometry.Algebra.Zorn.CanonicalVectorMatrixBridge.mul_one] at hsq
      have h0 : (0 : CZ) = D.1 (1 : CZ) := by
        calc (0 : CZ) = D.1 (1 : CZ) - D.1 (1 : CZ) := (sub_self _).symm
          _ = (D.1 (1 : CZ) + D.1 (1 : CZ)) - D.1 (1 : CZ) := by rw [← hsq]
          _ = D.1 (1 : CZ) := by abel
      exact h0.symm
    let a : ℝ := InfoGeometry.Algebra.Zorn.KingdonCanonicalBridge.realZornTrace X / 2
    have him : InfoGeometry.Algebra.Zorn.KingdonCanonicalBridge.realZornTrace (X - a • (1 : CZ)) = 0 := by
      change traceLinear (X - a • (1 : CZ)) = 0
      rw [map_sub, map_smul, smul_eq_mul, traceLinear_one_eq_two]
      change InfoGeometry.Algebra.Zorn.KingdonCanonicalBridge.realZornTrace X -
        (InfoGeometry.Algebra.Zorn.KingdonCanonicalBridge.realZornTrace X / 2) * 2 = 0
      exact real_sub_half_add_zero _
    have hdecomp : X = a • (1 : CZ) + (⟨X - a • (1 : CZ), him⟩ : ImO).1 := by
      change X = a • (1 : CZ) + (X - a • (1 : CZ))
      module
    change extendImToCZ (restrictDerivationToIm D) X = D.1 X
    conv_lhs => rw [hdecomp]
    rw [map_add, map_smul, extendImToCZ_one, smul_zero, zero_add, extendImToCZ_im]
    conv_rhs => rw [hdecomp]
    rw [map_add, map_smul, h1, smul_zero, zero_add]
    rfl
  right_inv T := by
    apply Subtype.ext
    apply LinearMap.ext
    intro X
    apply Subtype.ext
    exact extendImToCZ_im T.1 X
  map_add' D E := by
    apply Subtype.ext; apply LinearMap.ext; intro X; apply Subtype.ext; rfl
  map_smul' r D := by
    apply Subtype.ext; apply LinearMap.ext; intro X; apply Subtype.ext; rfl
  map_lie' {D E} := by
    apply Subtype.ext; apply LinearMap.ext; intro X; apply Subtype.ext
    change D.1 (E.1 X.1) - E.1 (D.1 X.1) = _
    rfl

/-- Faithful embedding of `Module.End ℝ R34` into `Matrix (Fin 10) (Fin 10) ℝ`
supported on `S43 = {1, 2, 3, 6, 7, 8, 9}`. -/
def mat10OfR34End : Module.End ℝ R34 →ₗ⁅ℝ⁆ Matrix (Fin 10) (Fin 10) ℝ where
  toFun T := LinearMap.toMatrixAlgEquiv (Pi.basisFun ℝ (Fin 10))
    (r34ToFin10.comp (T.comp fin10ToR34))
  map_add' T U := by
    rw [← map_add]
    congr 1
    apply LinearMap.ext; intro x
    simp
  map_smul' r T := by
    rw [← map_smul]
    congr 1
    apply LinearMap.ext; intro x
    simp
  map_lie' {T U} := by
    rw [LieRing.of_associative_ring_bracket, LieRing.of_associative_ring_bracket]
    have hcomp : r34ToFin10.comp ((T * U - U * T).comp fin10ToR34) =
        (r34ToFin10.comp (T.comp fin10ToR34)) * (r34ToFin10.comp (U.comp fin10ToR34)) -
        (r34ToFin10.comp (U.comp fin10ToR34)) * (r34ToFin10.comp (T.comp fin10ToR34)) := by
      apply LinearMap.ext; intro x
      change r34ToFin10 (T (U (fin10ToR34 x)) - U (T (fin10ToR34 x))) =
        r34ToFin10 (T (fin10ToR34 (r34ToFin10 (U (fin10ToR34 x))))) -
        r34ToFin10 (U (fin10ToR34 (r34ToFin10 (T (fin10ToR34 x)))))
      rw [fin10ToR34_r34ToFin10, fin10ToR34_r34ToFin10, map_sub]
    change LinearMap.toMatrixAlgEquiv (Pi.basisFun ℝ (Fin 10))
        (r34ToFin10.comp ((T * U - U * T).comp fin10ToR34)) = _
    rw [hcomp, map_sub, map_mul, map_mul]

theorem mat10OfR34End_injective : Function.Injective mat10OfR34End := by
  intro T U h
  have hlm := (LinearMap.toMatrixAlgEquiv (Pi.basisFun ℝ (Fin 10))).injective h
  apply LinearMap.ext
  intro v
  have hv := congrArg (fun f : Module.End ℝ (Fin 10 → ℝ) => fin10ToR34 (f (r34ToFin10 v))) hlm
  simpa [fin10ToR34_r34ToFin10] using hv

private def imEndToR34End :
    Module.End ℝ ImO ≃ₗ⁅ℝ⁆ Module.End ℝ R34 where
  toFun T := r34ToImZorn.symm.toLinearMap.comp (T.comp r34ToImZorn.toLinearMap)
  invFun S := r34ToImZorn.toLinearMap.comp (S.comp r34ToImZorn.symm.toLinearMap)
  left_inv T := by apply LinearMap.ext; intro X; simp
  right_inv S := by apply LinearMap.ext; intro v; simp
  map_add' T U := by apply LinearMap.ext; intro v; simp
  map_smul' r T := by apply LinearMap.ext; intro v; simp
  map_lie' {T U} := by
    apply LinearMap.ext; intro v
    simp [LieRing.of_associative_ring_bracket]

private lemma polar_Q34_fin10ToR34 (b : Fin 10) (u : R34) :
    QuadraticMap.polar Q34 u (fin10ToR34 (Pi.single b 1)) =
      2 * sign55 b * r34ToFin10 u b := by
  fin_cases b <;>
    simp [Q34_polar_apply, fin10ToR34, r34ToFin10, sign55,
      Fin.sum_univ_three, Fin.sum_univ_four] <;> ring

private lemma imEndToR34End_mem_so43 {T : Module.End ℝ ImO} (hT : T ∈ soImO) :
    mat10OfR34End (imEndToR34End T) ∈ so43Subalgebra := by
  refine ⟨?_, ?_⟩
  · rw [isSO55KreinMatrix_iff_entry]
    intro i j
    have hskew := hT (r34ToImZorn (fin10ToR34 (Pi.single i 1)))
      (r34ToImZorn (fin10ToR34 (Pi.single j 1)))
    have hp1 : imaginaryPolarBilin
        (T (r34ToImZorn (fin10ToR34 (Pi.single i 1))))
        (r34ToImZorn (fin10ToR34 (Pi.single j 1))) =
        QuadraticMap.polar Q34 (imEndToR34End T (fin10ToR34 (Pi.single i 1)))
          (fin10ToR34 (Pi.single j 1)) := by
      rw [← r34ToImZorn_polar]
      simp [imEndToR34End]
    have hp2 : imaginaryPolarBilin
        (r34ToImZorn (fin10ToR34 (Pi.single i 1)))
        (T (r34ToImZorn (fin10ToR34 (Pi.single j 1)))) =
        QuadraticMap.polar Q34 (fin10ToR34 (Pi.single i 1))
          (imEndToR34End T (fin10ToR34 (Pi.single j 1))) := by
      rw [← r34ToImZorn_polar]
      simp [imEndToR34End]
    rw [hp1, hp2] at hskew
    have he1 : QuadraticMap.polar Q34 (imEndToR34End T (fin10ToR34 (Pi.single i 1)))
        (fin10ToR34 (Pi.single j 1)) =
        2 * sign55 j * (mat10OfR34End (imEndToR34End T)) j i := by
      rw [polar_Q34_fin10ToR34 j]
      simp [mat10OfR34End, LinearMap.toMatrixAlgEquiv_apply]
    have he2 : QuadraticMap.polar Q34 (fin10ToR34 (Pi.single i 1))
        (imEndToR34End T (fin10ToR34 (Pi.single j 1))) =
        2 * sign55 i * (mat10OfR34End (imEndToR34End T)) i j := by
      rw [QuadraticMap.polar_comm, polar_Q34_fin10ToR34 i]
      simp [mat10OfR34End, LinearMap.toMatrixAlgEquiv_apply]
    rw [he1, he2] at hskew
    exact real_skew_mat_entry hskew
  · intro i j hij
    simp only [mat10OfR34End, LieHom.coe_mk, LinearMap.toMatrixAlgEquiv_apply,
      LinearMap.comp_apply, Pi.basisFun_repr, Pi.basisFun_apply]
    rcases hij with hi | hj
    · exact r34ToFin10_mem_S43_zero hi
    · have h0 : fin10ToR34 (Pi.single j (1 : ℝ)) = 0 := by
        fin_cases j <;> simp [S43, fin10ToR34] at hj ⊢
      rw [h0, map_zero, map_zero, Pi.zero_apply]

/-- Injective Lie algebra embedding `g₂' →ₗ⁅ℝ⁆ so(4,3)` (`so43Subalgebra`). -/
def g2SplitInSO43 : G2Der →ₗ⁅ℝ⁆ so43Subalgebra where
  toFun D := ⟨mat10OfR34End (imEndToR34End (realSplitG2EquivStabilizer D).1),
    imEndToR34End_mem_so43 (realSplitG2EquivStabilizer D).2.1⟩
  map_add' D E := by
    apply Subtype.ext
    dsimp only
    have h1 : (realSplitG2EquivStabilizer (D + E)).1 =
        (realSplitG2EquivStabilizer D).1 + (realSplitG2EquivStabilizer E).1 := by
      apply LinearMap.ext; intro X; apply Subtype.ext; rfl
    rw [h1, _root_.map_add, _root_.map_add]
    rfl
  map_smul' r D := by
    apply Subtype.ext
    dsimp only
    have h1 : (realSplitG2EquivStabilizer (r • D)).1 =
        r • (realSplitG2EquivStabilizer D).1 := by
      apply LinearMap.ext; intro X; apply Subtype.ext; rfl
    rw [h1, _root_.map_smul, _root_.map_smul]
    rfl
  map_lie' {D E} := by
    apply Subtype.ext
    dsimp only
    have h1 : (realSplitG2EquivStabilizer ⁅D, E⁆).1 =
        ⁅(realSplitG2EquivStabilizer D).1, (realSplitG2EquivStabilizer E).1⁆ := by
      apply LinearMap.ext; intro X; apply Subtype.ext
      change D.1 (E.1 X.1) - E.1 (D.1 X.1) = _
      rfl
    rw [h1, LieEquiv.map_lie, LieHom.map_lie]
    rfl

theorem g2SplitInSO43_injective : Function.Injective g2SplitInSO43 := by
  intro D E h
  have h1 : mat10OfR34End (imEndToR34End (realSplitG2EquivStabilizer D).1) =
      mat10OfR34End (imEndToR34End (realSplitG2EquivStabilizer E).1) :=
    congrArg Subtype.val h
  have h2 := imEndToR34End.injective (mat10OfR34End_injective h1)
  exact realSplitG2EquivStabilizer.injective (Subtype.ext h2)

/-- Injective Lie algebra embedding `g₂' →ₗ⁅ℝ⁆ so(5,5)` (`so55KreinLieSubalgebra`). -/
def g2SplitInSO55 : G2Der →ₗ⁅ℝ⁆ so55KreinLieSubalgebra :=
  (LieSubalgebra.inclusion so43Subalgebra_le_so55).comp g2SplitInSO43

theorem g2SplitInSO55_injective : Function.Injective g2SplitInSO55 :=
  (LieSubalgebra.inclusion_injective so43Subalgebra_le_so55).comp g2SplitInSO43_injective

/-- Exact dimension 14 of the 3-form stabilizer `splitThreeFormStabilizer` and `g2SplitInSO55.range`. -/
theorem finrank_splitThreeFormStabilizer :
    Module.finrank ℝ ↥splitThreeFormStabilizer = 14 := by
  rw [← realSplitG2EquivStabilizer.toLinearEquiv.finrank_eq]
  exact real_split_g2_derivation_finrank

theorem finrank_g2SplitInSO55_range :
    Module.finrank ℝ ↥g2SplitInSO55.range = 14 := by
  have heq : (G2Der ≃ₗ⁅ℝ⁆ g2SplitInSO55.range) :=
    LieEquiv.ofInjective g2SplitInSO55 g2SplitInSO55_injective
  rw [← heq.toLinearEquiv.finrank_eq]
  exact parameter_model_is_fourteen_dimensional

/-! ### Indefinite Killing Signature Witness Distinguishing `g₂'` from Compact `g₂` -/

private def splitCartanWitnessWeight : TracelessWeight :=
  ⟨![1, 0, -1], by simp [weightSum, Fin.sum_univ_three]⟩

/-- Nonzero split Cartan element `H ∈ g₂'` with strictly positive Killing norm `κ(H, H) > 0`. -/
def g2SplitCartanWitness : G2Der :=
  axialCartanLieEquiv splitCartanWitnessWeight

theorem g2SplitCartanWitness_ne_zero : g2SplitCartanWitness ≠ 0 := by
  intro h
  have hbr : ⁅g2SplitCartanWitness, rootDerivation 0⁆ = 0 := by
    rw [h, zero_lie]
  have hcoef : ⁅g2SplitCartanWitness, rootDerivation 0⁆ =
      (rootWeight 0 splitCartanWitnessWeight) • rootDerivation 0 :=
    adCartan_rootDerivation splitCartanWitnessWeight 0
  rw [hcoef] at hbr
  have hw : rootWeight 0 splitCartanWitnessWeight = -1 := by
    simp [rootWeight, coordWeight, splitCartanWitnessWeight]
  rw [hw, neg_one_smul, neg_eq_zero] at hbr
  exact rootDerivation_ne_zero 0 hbr

theorem g2Split_killingForm_positive_witness :
    0 < killingForm ℝ G2Der
      g2SplitCartanWitness g2SplitCartanWitness := by
  have had : ∀ j : Fin 14,
      (LieAlgebra.ad ℝ G2Der g2SplitCartanWitness) (rootDerivationBasis j) =
        (rootWeight j splitCartanWitnessWeight) • rootDerivationBasis j := by
    intro j
    rw [rootDerivationBasis_apply]
    exact adCartan_rootDerivation splitCartanWitnessWeight j
  have hkill : killingForm ℝ G2Der
      g2SplitCartanWitness g2SplitCartanWitness =
      ∑ j : Fin 14, (rootWeight j splitCartanWitnessWeight) ^ 2 := by
    change LinearMap.trace ℝ G2Der
        (LieAlgebra.ad ℝ G2Der g2SplitCartanWitness *
          LieAlgebra.ad ℝ G2Der g2SplitCartanWitness) = _
    rw [LinearMap.trace_eq_matrix_trace ℝ rootDerivationBasis]
    simp only [Matrix.trace, Matrix.diag_apply, LinearMap.toMatrix_apply,
      mul_apply_eq_comp, had, map_smul, Finsupp.smul_apply,
      Module.Basis.repr_self, Finsupp.single_eq_same, smul_eq_mul]
    refine Finset.sum_congr rfl fun j _ => ?_
    ring
  rw [hkill]
  have h10 : (rootWeight 10 splitCartanWitnessWeight) ^ 2 = 1 := by
    simp [rootWeight, coordWeight, splitCartanWitnessWeight]
  have hsum : (0 : ℝ) < ∑ j : Fin 14, (rootWeight j splitCartanWitnessWeight) ^ 2 := by
    have hge : ∀ j ∈ (Finset.univ : Finset (Fin 14)),
        (0 : ℝ) ≤ (rootWeight j splitCartanWitnessWeight) ^ 2 := fun j _ => sq_nonneg _
    have hmem : (10 : Fin 14) ∈ (Finset.univ : Finset (Fin 14)) := Finset.mem_univ 10
    have hlt := Finset.single_le_sum hge hmem
    linarith
  exact hsum

/-- Compact-sector element `K = rootDerivation 0 - rootDerivation 10 ∈ g₂'` with negative
Killing norm `κ(K, K) < 0` (witnessing indefinite Killing signature together with `H`). -/
def g2SplitCompactWitness : G2Der :=
  rootDerivation 0 - rootDerivation 10

private lemma rootDerivationBasis_repr_eq (X : G2Der) (j : Fin 14) :
    rootDerivationBasis.repr X j =
      derivationParameters (canonicalToVectorDerivation X) j := by
  change ((Pi.basisFun ℝ (Fin 14)).repr (canonicalParameterLinearEquiv.symm X)) j = _
  rw [Pi.basisFun_repr]
  rfl

private lemma ad_rootDerivation_bracket (X Y : G2Der) :
    (LieAlgebra.ad ℝ G2Der X) Y = ⁅X, Y⁆ := rfl

private lemma ctvd_bracket_apply (A B : G2Der) (Z : VZ) :
    canonicalToVectorDerivation ⁅A, B⁆ Z =
      canonicalToVectorDerivation A (canonicalToVectorDerivation B Z) -
        canonicalToVectorDerivation B (canonicalToVectorDerivation A Z) := by
  change canonicalVectorEquiv (A.1 (B.1 (canonicalVectorEquiv.symm Z)) -
      B.1 (A.1 (canonicalVectorEquiv.symm Z))) = _
  rw [canonicalVectorEquiv_sub]
  simp only [canonicalToVectorDerivation_apply, canonicalVectorEquiv.symm_apply_apply]
  rfl

private lemma ctvd_sub_apply (A B : G2Der) (Z : VZ) :
    canonicalToVectorDerivation (A - B) Z =
      canonicalToVectorDerivation A Z - canonicalToVectorDerivation B Z := by
  rw [canonicalToVectorDerivation_apply, canonicalToVectorDerivation_apply,
    canonicalToVectorDerivation_apply]
  change canonicalVectorEquiv (A.1 (canonicalVectorEquiv.symm Z) -
      B.1 (canonicalVectorEquiv.symm Z)) = _
  rw [canonicalVectorEquiv_sub]
  rfl

private lemma ctvd_root_apply (j : Fin 14) (Z : VZ) :
    canonicalToVectorDerivation (rootDerivation j) Z =
      parameterAction (parameterUnit j) Z := by
  have h : canonicalToVectorDerivation (rootDerivation j) = parameterDerivation (parameterUnit j) := by
    dsimp [rootDerivation, canonicalParameterLinearEquiv]
    exact vectorCanonicalLinearEquiv.symm_apply_apply (parameterLinearEquiv (parameterUnit j))
  rw [h]
  rfl

private def dKFun (Z : VZ) : VZ :=
  ⟨Z.v 0 + Z.w 0,
   fun i => if i = 0 then -Z.a + Z.b else if i = 1 then Z.w 2 else -Z.w 1,
   fun i => if i = 0 then -Z.a + Z.b else if i = 1 then Z.v 2 else -Z.v 1,
   -(Z.v 0 + Z.w 0)⟩

private lemma dK_apply (Z : VZ) :
    canonicalToVectorDerivation g2SplitCompactWitness Z = dKFun Z := by
  change canonicalToVectorDerivation (rootDerivation 0 - rootDerivation 10) Z = _
  rw [ctvd_sub_apply, ctvd_root_apply, ctvd_root_apply]
  apply ZornVectorMatrix.ext
  · change (parameterAction (parameterUnit 0) Z).a - (parameterAction (parameterUnit 10) Z).a = _
    simp [parameterAction, parameterUnit, dKFun]
  · funext i; fin_cases i
    · change (parameterAction (parameterUnit 0) Z).v 0 -
        (parameterAction (parameterUnit 10) Z).v 0 = _
      simp [parameterAction, parameterUnit, dKFun]; ring
    · change (parameterAction (parameterUnit 0) Z).v 1 -
        (parameterAction (parameterUnit 10) Z).v 1 = _
      simp [parameterAction, parameterUnit, dKFun]
    · change (parameterAction (parameterUnit 0) Z).v 2 -
        (parameterAction (parameterUnit 10) Z).v 2 = _
      simp [parameterAction, parameterUnit, dKFun]
  · funext i; fin_cases i
    · change (parameterAction (parameterUnit 0) Z).w 0 -
        (parameterAction (parameterUnit 10) Z).w 0 = _
      simp [parameterAction, parameterUnit, dKFun]
    · change (parameterAction (parameterUnit 0) Z).w 1 -
        (parameterAction (parameterUnit 10) Z).w 1 = _
      simp [parameterAction, parameterUnit, dKFun]
    · change (parameterAction (parameterUnit 0) Z).w 2 -
        (parameterAction (parameterUnit 10) Z).w 2 = _
      simp [parameterAction, parameterUnit, dKFun]
  · change (parameterAction (parameterUnit 0) Z).b - (parameterAction (parameterUnit 10) Z).b = _
    simp [parameterAction, parameterUnit, dKFun]; ring

private lemma dKFun_a (Z : VZ) : (dKFun Z).a = Z.v 0 + Z.w 0 := rfl
private lemma dKFun_v (Z : VZ) (i : Fin 3) :
    (dKFun Z).v i = if i = 0 then -Z.a + Z.b else if i = 1 then Z.w 2 else -Z.w 1 := rfl
private lemma dKFun_w (Z : VZ) (i : Fin 3) :
    (dKFun Z).w i = if i = 0 then -Z.a + Z.b else if i = 1 then Z.v 2 else -Z.v 1 := rfl
private lemma dKFun_b (Z : VZ) : (dKFun Z).b = -(Z.v 0 + Z.w 0) := rfl

private lemma zvm_sub_a (X Y : VZ) : (X - Y).a = X.a - Y.a := rfl
private lemma zvm_sub_v (X Y : VZ) (i : Fin 3) : (X - Y).v i = X.v i - Y.v i := rfl
private lemma zvm_sub_w (X Y : VZ) (i : Fin 3) : (X - Y).w i = X.w i - Y.w i := rfl
private lemma zvm_sub_b (X Y : VZ) : (X - Y).b = X.b - Y.b := rfl

private lemma derivationParameters_eq (D : VDer) (j : Fin 14) :
    derivationParameters D j = match j.val with
      | 0 => (D ZornVectorMatrix.E22).w 0
      | 1 => (D (ZornVectorMatrix.V 1)).w 0
      | 2 => (D (ZornVectorMatrix.V 2)).w 0
      | 3 => (D ZornVectorMatrix.E22).w 1
      | 4 => (D (ZornVectorMatrix.U 0)).w 1
      | 5 => (D (ZornVectorMatrix.V 0)).w 1
      | 6 => (D (ZornVectorMatrix.V 1)).w 1
      | 7 => (D (ZornVectorMatrix.V 2)).w 1
      | 8 => (D ZornVectorMatrix.E22).w 2
      | 9 => (D (ZornVectorMatrix.U 0)).w 2
      | 10 => (D (ZornVectorMatrix.U 1)).w 2
      | 11 => (D (ZornVectorMatrix.V 0)).w 2
      | 12 => (D (ZornVectorMatrix.V 1)).w 2
      | _ => (D (ZornVectorMatrix.V 2)).w 2 := by
  fin_cases j <;> simp [derivationParameters]

private lemma ctvd_adK2_apply (j : Fin 14) (Z : VZ) :
    canonicalToVectorDerivation
      ⁅g2SplitCompactWitness, ⁅g2SplitCompactWitness, rootDerivation j⁆⁆ Z =
    dKFun (dKFun (parameterAction (parameterUnit j) Z) -
        parameterAction (parameterUnit j) (dKFun Z)) -
      (dKFun (parameterAction (parameterUnit j) (dKFun Z)) -
        parameterAction (parameterUnit j) (dKFun (dKFun Z))) := by
  rw [ctvd_bracket_apply, ctvd_bracket_apply, ctvd_bracket_apply]
  simp only [dK_apply, ctvd_root_apply]

private lemma ad_compact_sq_0 :
    derivationParameters (canonicalToVectorDerivation
      ⁅g2SplitCompactWitness, ⁅g2SplitCompactWitness, rootDerivation 0⁆⁆) 0 = -2 := by
  have hdp (D : VDer) : derivationParameters D 0 = (D ZornVectorMatrix.E22).w 0 := by
    simp [derivationParameters]
  rw [hdp, ctvd_adK2_apply]
  simp [dKFun_a, dKFun_v, dKFun_w, dKFun_b, parameterAction, parameterUnit,
    ZornVectorMatrix.E22, zvm_sub_a, zvm_sub_b, zvm_sub_w]

private lemma ad_compact_sq_1 :
    derivationParameters (canonicalToVectorDerivation
      ⁅g2SplitCompactWitness, ⁅g2SplitCompactWitness, rootDerivation 1⁆⁆) 1 = -3 := by
  have hdp (D : VDer) : derivationParameters D 1 = (D (ZornVectorMatrix.V 1)).w 0 := by
    simp [derivationParameters]
  rw [hdp, ctvd_adK2_apply]
  simp [dKFun_a, dKFun_v, dKFun_w, dKFun_b, parameterAction, parameterUnit,
    ZornVectorMatrix.V, ZornVec3.basis, zvm_sub_a, zvm_sub_b, zvm_sub_w]; norm_num

private lemma ad_compact_sq_2 :
    derivationParameters (canonicalToVectorDerivation
      ⁅g2SplitCompactWitness, ⁅g2SplitCompactWitness, rootDerivation 2⁆⁆) 2 = -3 := by
  have hdp (D : VDer) : derivationParameters D 2 = (D (ZornVectorMatrix.V 2)).w 0 := by
    simp [derivationParameters]
  rw [hdp, ctvd_adK2_apply]
  simp [dKFun_a, dKFun_v, dKFun_w, dKFun_b, parameterAction, parameterUnit,
    ZornVectorMatrix.V, ZornVec3.basis, zvm_sub_a, zvm_sub_b, zvm_sub_w]; norm_num

private lemma ad_compact_sq_3 :
    derivationParameters (canonicalToVectorDerivation
      ⁅g2SplitCompactWitness, ⁅g2SplitCompactWitness, rootDerivation 3⁆⁆) 3 = -7 := by
  have hdp (D : VDer) : derivationParameters D 3 = (D ZornVectorMatrix.E22).w 1 := by
    simp [derivationParameters]
  rw [hdp, ctvd_adK2_apply]
  simp [dKFun_a, dKFun_v, dKFun_w, dKFun_b, parameterAction, parameterUnit,
    ZornVectorMatrix.E22, zvm_sub_v, zvm_sub_w]; norm_num

private lemma ad_compact_sq_4 :
    derivationParameters (canonicalToVectorDerivation
      ⁅g2SplitCompactWitness, ⁅g2SplitCompactWitness, rootDerivation 4⁆⁆) 4 = -7 := by
  have hdp (D : VDer) : derivationParameters D 4 = (D (ZornVectorMatrix.U 0)).w 1 := by
    simp [derivationParameters]
  rw [hdp, ctvd_adK2_apply]
  simp [dKFun_a, dKFun_v, dKFun_w, dKFun_b, parameterAction, parameterUnit,
    ZornVectorMatrix.U, ZornVec3.basis, zvm_sub_v, zvm_sub_w]; norm_num

private lemma ad_compact_sq_5 :
    derivationParameters (canonicalToVectorDerivation
      ⁅g2SplitCompactWitness, ⁅g2SplitCompactWitness, rootDerivation 5⁆⁆) 5 = -3 := by
  have hdp (D : VDer) : derivationParameters D 5 = (D (ZornVectorMatrix.V 0)).w 1 := by
    simp [derivationParameters]
  rw [hdp, ctvd_adK2_apply]
  simp [dKFun_a, dKFun_v, dKFun_w, dKFun_b, parameterAction, parameterUnit,
    ZornVectorMatrix.V, ZornVec3.basis, zvm_sub_v, zvm_sub_w]; norm_num

private lemma ad_compact_sq_6 :
    derivationParameters (canonicalToVectorDerivation
      ⁅g2SplitCompactWitness, ⁅g2SplitCompactWitness, rootDerivation 6⁆⁆) 6 = -2 := by
  have hdp (D : VDer) : derivationParameters D 6 = (D (ZornVectorMatrix.V 1)).w 1 := by
    simp [derivationParameters]
  rw [hdp, ctvd_adK2_apply]
  simp [dKFun_a, dKFun_v, dKFun_w, dKFun_b, parameterAction, parameterUnit,
    ZornVectorMatrix.V, ZornVec3.basis, zvm_sub_v, zvm_sub_w]; norm_num

private lemma ad_compact_sq_7 :
    derivationParameters (canonicalToVectorDerivation
      ⁅g2SplitCompactWitness, ⁅g2SplitCompactWitness, rootDerivation 7⁆⁆) 7 = 0 := by
  have hdp (D : VDer) : derivationParameters D 7 = (D (ZornVectorMatrix.V 2)).w 1 := by
    simp [derivationParameters]
  rw [hdp, ctvd_adK2_apply]
  simp [dKFun_a, dKFun_v, dKFun_w, dKFun_b, parameterAction, parameterUnit,
    ZornVectorMatrix.V, ZornVec3.basis, zvm_sub_v, zvm_sub_w]

private lemma ad_compact_sq_8 :
    derivationParameters (canonicalToVectorDerivation
      ⁅g2SplitCompactWitness, ⁅g2SplitCompactWitness, rootDerivation 8⁆⁆) 8 = -7 := by
  have hdp (D : VDer) : derivationParameters D 8 = (D ZornVectorMatrix.E22).w 2 := by
    simp [derivationParameters]
  rw [hdp, ctvd_adK2_apply]
  simp [dKFun_a, dKFun_v, dKFun_w, dKFun_b, parameterAction, parameterUnit,
    ZornVectorMatrix.E22, zvm_sub_v, zvm_sub_w]; norm_num

private lemma ad_compact_sq_9 :
    derivationParameters (canonicalToVectorDerivation
      ⁅g2SplitCompactWitness, ⁅g2SplitCompactWitness, rootDerivation 9⁆⁆) 9 = -7 := by
  have hdp (D : VDer) : derivationParameters D 9 = (D (ZornVectorMatrix.U 0)).w 2 := by
    simp [derivationParameters]
  rw [hdp, ctvd_adK2_apply]
  simp [dKFun_a, dKFun_v, dKFun_w, dKFun_b, parameterAction, parameterUnit,
    ZornVectorMatrix.U, ZornVec3.basis, zvm_sub_v, zvm_sub_w]; norm_num

private lemma ad_compact_sq_10 :
    derivationParameters (canonicalToVectorDerivation
      ⁅g2SplitCompactWitness, ⁅g2SplitCompactWitness, rootDerivation 10⁆⁆) 10 = -2 := by
  have hdp (D : VDer) : derivationParameters D 10 = (D (ZornVectorMatrix.U 1)).w 2 := by
    simp [derivationParameters]
  rw [hdp, ctvd_adK2_apply]
  simp [dKFun_a, dKFun_v, dKFun_w, dKFun_b, parameterAction, parameterUnit,
    ZornVectorMatrix.U, ZornVec3.basis, zvm_sub_v, zvm_sub_w]; norm_num

private lemma ad_compact_sq_11 :
    derivationParameters (canonicalToVectorDerivation
      ⁅g2SplitCompactWitness, ⁅g2SplitCompactWitness, rootDerivation 11⁆⁆) 11 = -3 := by
  have hdp (D : VDer) : derivationParameters D 11 = (D (ZornVectorMatrix.V 0)).w 2 := by
    simp [derivationParameters]
  rw [hdp, ctvd_adK2_apply]
  simp [dKFun_a, dKFun_v, dKFun_w, dKFun_b, parameterAction, parameterUnit,
    ZornVectorMatrix.V, ZornVec3.basis, zvm_sub_v, zvm_sub_w]; norm_num

private lemma ad_compact_sq_12 :
    derivationParameters (canonicalToVectorDerivation
      ⁅g2SplitCompactWitness, ⁅g2SplitCompactWitness, rootDerivation 12⁆⁆) 12 = 0 := by
  have hdp (D : VDer) : derivationParameters D 12 = (D (ZornVectorMatrix.V 1)).w 2 := by
    simp [derivationParameters]
  rw [hdp, ctvd_adK2_apply]
  simp [dKFun_a, dKFun_v, dKFun_w, dKFun_b, parameterAction, parameterUnit,
    ZornVectorMatrix.V, ZornVec3.basis, zvm_sub_v, zvm_sub_w]

private lemma ad_compact_sq_13 :
    derivationParameters (canonicalToVectorDerivation
      ⁅g2SplitCompactWitness, ⁅g2SplitCompactWitness, rootDerivation 13⁆⁆) 13 = -2 := by
  have hdp (D : VDer) : derivationParameters D 13 = (D (ZornVectorMatrix.V 2)).w 2 := by
    simp [derivationParameters]
  rw [hdp, ctvd_adK2_apply]
  simp [dKFun_a, dKFun_v, dKFun_w, dKFun_b, parameterAction, parameterUnit,
    ZornVectorMatrix.V, ZornVec3.basis, zvm_sub_v, zvm_sub_w]; norm_num

private lemma ad_compact_sq_diag (j : Fin 14) :
    derivationParameters (canonicalToVectorDerivation
      ⁅g2SplitCompactWitness, ⁅g2SplitCompactWitness, rootDerivation j⁆⁆) j =
      match j.val with
      | 0 => -2
      | 1 => -3
      | 2 => -3
      | 3 => -7
      | 4 => -7
      | 5 => -3
      | 6 => -2
      | 8 => -7
      | 9 => -7
      | 10 => -2
      | 11 => -3
      | 13 => -2
      | _ => 0 := by
  rcases j with ⟨k, hk⟩
  interval_cases k
  · rw [show (⟨0, hk⟩ : Fin 14) = 0 from rfl]; exact ad_compact_sq_0
  · rw [show (⟨1, hk⟩ : Fin 14) = 1 from rfl]; exact ad_compact_sq_1
  · rw [show (⟨2, hk⟩ : Fin 14) = 2 from rfl]; exact ad_compact_sq_2
  · rw [show (⟨3, hk⟩ : Fin 14) = 3 from rfl]; exact ad_compact_sq_3
  · rw [show (⟨4, hk⟩ : Fin 14) = 4 from rfl]; exact ad_compact_sq_4
  · rw [show (⟨5, hk⟩ : Fin 14) = 5 from rfl]; exact ad_compact_sq_5
  · rw [show (⟨6, hk⟩ : Fin 14) = 6 from rfl]; exact ad_compact_sq_6
  · rw [show (⟨7, hk⟩ : Fin 14) = 7 from rfl]; exact ad_compact_sq_7
  · rw [show (⟨8, hk⟩ : Fin 14) = 8 from rfl]; exact ad_compact_sq_8
  · rw [show (⟨9, hk⟩ : Fin 14) = 9 from rfl]; exact ad_compact_sq_9
  · rw [show (⟨10, hk⟩ : Fin 14) = 10 from rfl]; exact ad_compact_sq_10
  · rw [show (⟨11, hk⟩ : Fin 14) = 11 from rfl]; exact ad_compact_sq_11
  · rw [show (⟨12, hk⟩ : Fin 14) = 12 from rfl]; exact ad_compact_sq_12
  · rw [show (⟨13, hk⟩ : Fin 14) = 13 from rfl]; exact ad_compact_sq_13

theorem g2Split_killingForm_negative_witness :
    killingForm ℝ G2Der
      g2SplitCompactWitness g2SplitCompactWitness < 0 := by
  have hkill : killingForm ℝ G2Der
      g2SplitCompactWitness g2SplitCompactWitness =
      ∑ j : Fin 14,
        derivationParameters (canonicalToVectorDerivation
          ⁅g2SplitCompactWitness, ⁅g2SplitCompactWitness, rootDerivation j⁆⁆) j := by
    change LinearMap.trace ℝ G2Der
        (LieAlgebra.ad ℝ G2Der g2SplitCompactWitness *
          LieAlgebra.ad ℝ G2Der g2SplitCompactWitness) = _
    rw [LinearMap.trace_eq_matrix_trace ℝ rootDerivationBasis]
    simp only [Matrix.trace, Matrix.diag_apply, LinearMap.toMatrix_apply,
      mul_apply_eq_comp, ad_rootDerivation_bracket,
      rootDerivationBasis_apply, rootDerivationBasis_repr_eq]
  rw [hkill]
  have hsum : (∑ j : Fin 14,
      derivationParameters (canonicalToVectorDerivation
        ⁅g2SplitCompactWitness, ⁅g2SplitCompactWitness, rootDerivation j⁆⁆) j) = -48 := by
    rw [Finset.sum_congr rfl fun j _ => ad_compact_sq_diag j]
    simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero, Fin.val_zero, Fin.val_succ]
    norm_num
  rw [hsum]
  norm_num

/-- Indefinite Killing-form signature witness distinguishing `g₂'` from compact `g₂`
(compact `g₂` has negative-definite Killing form, whereas `g₂'` has both positive
and negative Killing norms). -/
theorem g2Split_indefinite_killing_signature :
    (0 < killingForm ℝ G2Der
      g2SplitCartanWitness g2SplitCartanWitness) ∧
    (killingForm ℝ G2Der
      g2SplitCompactWitness g2SplitCompactWitness < 0) :=
  ⟨g2Split_killingForm_positive_witness, g2Split_killingForm_negative_witness⟩

/-! ## Section 3: Kasparov Covariance for `g₂'` and `Cl(5,5)` (`G2IntegratedKasparovEquivarianceBridge`) -/

/-- The master Hodge-Dirac vector `v_H = e_pos 0 + e_pos 1 + e_pos 2 ∈ V55`. -/
def masterHodgeVector : V55 :=
  e_pos 0 + e_pos 1 + e_pos 2

theorem cl55PlusToMat32_masterHodgeVector :
    cl55PlusToMat32 (ι55 masterHodgeVector) = embeddedSplitOctonionHodgeDirac := by
  dsimp [masterHodgeVector, embeddedSplitOctonionHodgeDirac, masterCreation, masterAnnihilation]
  rw [map_add, map_add, map_add, map_add]
  rw [cl55PlusToMat32_e_pos 0, cl55PlusToMat32_e_pos 1, cl55PlusToMat32_e_pos 2]
  rw [E_gen_eq_creation_add_annihilation 0, E_gen_eq_creation_add_annihilation 1,
    E_gen_eq_creation_add_annihilation 2]
  abel

/-- Any `Cl55` element commuting with `ι55 masterHodgeVector` and having even parity
(commuting with `MasterChirality`) yields a `G2SpinorRepresentation` on `Mat32`. -/
def g2SpinorRepOfCl55Bivector (B : Cl55)
    (hParity : cl55PlusToMat32 B * MasterChirality = MasterChirality * cl55PlusToMat32 B)
    (hHodge : B * ι55 masterHodgeVector = ι55 masterHodgeVector * B) :
    G2SpinorRepresentation where
  rho := cl55PlusToMat32 B
  even_parity := hParity
  commutes_hodge := by
    rw [← cl55PlusToMat32_masterHodgeVector, ← map_mul, ← map_mul, hHodge]

/-- Concrete `g₂'`-channel bivector `B_compact = ι55 (f_neg 0) * ι55 (f_neg 1)` in `Cl55`,
commuting with both `MasterChirality` and `embeddedSplitOctonionHodgeDirac`. -/
def cl55HodgeCommBivectorCompact : Cl55 :=
  ι55 (f_neg 0) * ι55 (f_neg 1)

theorem cl55PlusToMat32_f_neg_anticomm_masterChirality (k : Fin 5) :
    F_gen k * MasterChirality + MasterChirality * F_gen k = 0 := by
  rw [F_gen_eq_neg_creation_add_annihilation]
  dsimp [MasterChirality]
  have h1 := InfoGeometry.Canonical.Cl11TensorTowerGlobalParity.globalChirality_anticomm_jwCreation 5 k
  have h2 := InfoGeometry.Canonical.Cl11TensorTowerGlobalParity.globalChirality_anticomm_jwAnnihilation 5 k
  calc
    (-InfoGeometry.Canonical.Cl55WittCAR.creation k + InfoGeometry.Canonical.Cl55WittCAR.annihilation k) *
          InfoGeometry.Clifford.Cl11TensorTower.globalChirality 5 +
        InfoGeometry.Clifford.Cl11TensorTower.globalChirality 5 *
          (-InfoGeometry.Canonical.Cl55WittCAR.creation k + InfoGeometry.Canonical.Cl55WittCAR.annihilation k) =
      -(InfoGeometry.Canonical.Cl55WittCAR.creation k * InfoGeometry.Clifford.Cl11TensorTower.globalChirality 5 +
          InfoGeometry.Clifford.Cl11TensorTower.globalChirality 5 * InfoGeometry.Canonical.Cl55WittCAR.creation k) +
        (InfoGeometry.Canonical.Cl55WittCAR.annihilation k * InfoGeometry.Clifford.Cl11TensorTower.globalChirality 5 +
          InfoGeometry.Clifford.Cl11TensorTower.globalChirality 5 * InfoGeometry.Canonical.Cl55WittCAR.annihilation k) := by
          simp only [Matrix.neg_mul, Matrix.mul_neg, Matrix.add_mul, Matrix.mul_add]
          abel
    _ = 0 := by
      rw [add_comm (InfoGeometry.Canonical.Cl55WittCAR.creation k *
            InfoGeometry.Clifford.Cl11TensorTower.globalChirality 5), h1,
        add_comm (InfoGeometry.Canonical.Cl55WittCAR.annihilation k *
            InfoGeometry.Clifford.Cl11TensorTower.globalChirality 5), h2]
      simp

theorem cl55HodgeCommBivectorCompact_comm_chirality :
    cl55PlusToMat32 cl55HodgeCommBivectorCompact * MasterChirality =
      MasterChirality * cl55PlusToMat32 cl55HodgeCommBivectorCompact := by
  dsimp [cl55HodgeCommBivectorCompact]
  rw [map_mul, cl55PlusToMat32_f_neg 0, cl55PlusToMat32_f_neg 1]
  have h0 := cl55PlusToMat32_f_neg_anticomm_masterChirality 0
  have h1 := cl55PlusToMat32_f_neg_anticomm_masterChirality 1
  have h0' : F_gen 0 * MasterChirality = -(MasterChirality * F_gen 0) :=
    eq_neg_of_add_eq_zero_left h0
  have h1' : F_gen 1 * MasterChirality = -(MasterChirality * F_gen 1) :=
    eq_neg_of_add_eq_zero_left h1
  calc
    (F_gen 0 * F_gen 1) * MasterChirality =
        F_gen 0 * (F_gen 1 * MasterChirality) := by rw [Matrix.mul_assoc]
    _ = F_gen 0 * (-(MasterChirality * F_gen 1)) := by rw [h1']
    _ = -((F_gen 0 * MasterChirality) * F_gen 1) := by
          simp only [Matrix.mul_neg, Matrix.mul_assoc]
    _ = -((-(MasterChirality * F_gen 0)) * F_gen 1) := by rw [h0']
    _ = MasterChirality * (F_gen 0 * F_gen 1) := by
          simp only [Matrix.neg_mul, neg_neg, Matrix.mul_assoc]

theorem cl55HodgeCommBivectorCompact_comm_hodge :
    cl55HodgeCommBivectorCompact * ι55 masterHodgeVector =
      ι55 masterHodgeVector * cl55HodgeCommBivectorCompact := by
  dsimp [cl55HodgeCommBivectorCompact, masterHodgeVector]
  rw [map_add, map_add]
  have hanti (i j : Fin 5) : ι55 (f_neg i) * ι55 (e_pos j) = -(ι55 (e_pos j) * ι55 (f_neg i)) := by
    have h := orthogonal_anticomm j i
    exact eq_neg_of_add_eq_zero_right h
  calc
    (ι55 (f_neg 0) * ι55 (f_neg 1)) * (ι55 (e_pos 0) + ι55 (e_pos 1) + ι55 (e_pos 2)) =
        ι55 (f_neg 0) * (ι55 (f_neg 1) * ι55 (e_pos 0)) +
        ι55 (f_neg 0) * (ι55 (f_neg 1) * ι55 (e_pos 1)) +
        ι55 (f_neg 0) * (ι55 (f_neg 1) * ι55 (e_pos 2)) := by
          simp only [_root_.mul_add, _root_.mul_assoc]
    _ = -((ι55 (f_neg 0) * ι55 (e_pos 0)) * ι55 (f_neg 1)) -
        ((ι55 (f_neg 0) * ι55 (e_pos 1)) * ι55 (f_neg 1)) -
        ((ι55 (f_neg 0) * ι55 (e_pos 2)) * ι55 (f_neg 1)) := by
          rw [hanti 1 0, hanti 1 1, hanti 1 2]
          simp only [mul_neg, ← mul_assoc, sub_eq_add_neg]
    _ = ((ι55 (e_pos 0) * ι55 (f_neg 0)) * ι55 (f_neg 1)) +
        ((ι55 (e_pos 1) * ι55 (f_neg 0)) * ι55 (f_neg 1)) +
        ((ι55 (e_pos 2) * ι55 (f_neg 0)) * ι55 (f_neg 1)) := by
          rw [hanti 0 0, hanti 0 1, hanti 0 2]
          simp only [neg_mul, sub_neg_eq_add, neg_neg]
    _ = (ι55 (e_pos 0) + ι55 (e_pos 1) + ι55 (e_pos 2)) * (ι55 (f_neg 0) * ι55 (f_neg 1)) := by
          simp only [_root_.add_mul, _root_.mul_assoc]

/-- The subgroup of `GL32` preserving `MasterChirality` and `embeddedSplitOctonionHodgeDirac`. -/
def Cl55KasparovStabilizer : Type :=
  { u : GL32 //
    (u : Mat32) * MasterChirality = MasterChirality * (u : Mat32) ∧
    (u : Mat32) * embeddedSplitOctonionHodgeDirac =
      embeddedSplitOctonionHodgeDirac * (u : Mat32) }

instance : Group Cl55KasparovStabilizer where
  mul u v := ⟨u.1 * v.1, by
    constructor
    · change (u.1 : Mat32) * (v.1 : Mat32) * MasterChirality =
        MasterChirality * ((u.1 : Mat32) * (v.1 : Mat32))
      rw [Matrix.mul_assoc, v.2.1, ← Matrix.mul_assoc, u.2.1, Matrix.mul_assoc]
    · change (u.1 : Mat32) * (v.1 : Mat32) * embeddedSplitOctonionHodgeDirac =
        embeddedSplitOctonionHodgeDirac * ((u.1 : Mat32) * (v.1 : Mat32))
      rw [Matrix.mul_assoc, v.2.2, ← Matrix.mul_assoc, u.2.2, Matrix.mul_assoc]⟩
  one := ⟨1, by constructor <;> simp⟩
  inv u := ⟨u.1⁻¹, by
    constructor
    · calc
        ((u.1⁻¹ : GL32) : Mat32) * MasterChirality =
            ((u.1⁻¹ : GL32) : Mat32) * (MasterChirality * (u.1 : Mat32)) *
              ((u.1⁻¹ : GL32) : Mat32) := by
                rw [Matrix.mul_assoc, Matrix.mul_assoc, coe_mul_inv, _root_.mul_one]
        _ = ((u.1⁻¹ : GL32) : Mat32) * ((u.1 : Mat32) * MasterChirality) *
              ((u.1⁻¹ : GL32) : Mat32) := by rw [u.2.1]
        _ = MasterChirality * ((u.1⁻¹ : GL32) : Mat32) := by
                rw [← Matrix.mul_assoc, coe_inv_mul, _root_.one_mul]
    · calc
        ((u.1⁻¹ : GL32) : Mat32) * embeddedSplitOctonionHodgeDirac =
            ((u.1⁻¹ : GL32) : Mat32) * (embeddedSplitOctonionHodgeDirac * (u.1 : Mat32)) *
              ((u.1⁻¹ : GL32) : Mat32) := by
                rw [Matrix.mul_assoc, Matrix.mul_assoc, coe_mul_inv, _root_.mul_one]
        _ = ((u.1⁻¹ : GL32) : Mat32) * ((u.1 : Mat32) * embeddedSplitOctonionHodgeDirac) *
              ((u.1⁻¹ : GL32) : Mat32) := by rw [u.2.2]
        _ = embeddedSplitOctonionHodgeDirac * ((u.1⁻¹ : GL32) : Mat32) := by
                rw [← Matrix.mul_assoc, coe_inv_mul, _root_.one_mul]⟩
  mul_assoc a b c := Subtype.ext (mul_assoc a.1 b.1 c.1)
  one_mul a := Subtype.ext (one_mul a.1)
  mul_one a := Subtype.ext (mul_one a.1)
  inv_mul_cancel a := Subtype.ext (inv_mul_cancel a.1)

/-- Canonical nontrivial `IntegratedCl55ActionDatum` for `Cl55KasparovStabilizer`,
bridging `G2IntegratedKasparovEquivarianceBridge`. -/
def cl55KasparovActionDatum : IntegratedCl55ActionDatum Cl55KasparovStabilizer where
  U :=
    { toFun := Subtype.val
      map_one' := rfl
      map_mul' _ _ := rfl }
  preserves_chirality g := g.2.1
  preserves_hodge g := g.2.2

/-- Canonical `IntegratedGroupKasparovDatum` for `Cl55KasparovStabilizer`. -/
def cl55KasparovCycleDatum : IntegratedGroupKasparovDatum Cl55KasparovStabilizer :=
  canonicalIntegratedGroupKasparovDatum cl55KasparovActionDatum

theorem splitG2_kasparov_bridge_summary (D : G2Der) (s t : ℝ) :
    (Module.finrank ℝ G2Der = 14) ∧
    (InfoGeometry.Lie.CanonicalZornDerivationRealAutBridge.zornFlowRealAut D (s + t) =
      InfoGeometry.Lie.CanonicalZornDerivationRealAutBridge.zornFlowRealAut D s *
        InfoGeometry.Lie.CanonicalZornDerivationRealAutBridge.zornFlowRealAut D t) ∧
    (cl55KasparovCycleDatum.gamma * cl55KasparovCycleDatum.gamma = 1) ∧
    (cl55KasparovCycleDatum.F * cl55KasparovCycleDatum.gamma +
      cl55KasparovCycleDatum.gamma * cl55KasparovCycleDatum.F = 0) :=
  ⟨real_split_g2_derivation_finrank,
   split_g2_flow_is_one_parameter_subgroup D s t,
   cl55KasparovCycleDatum.gamma_sq,
   cl55KasparovCycleDatum.anticomm⟩

/-! ## Section 4: `so(4,4) ↪ so(5,5)`, `Cl(4,4) ⊂ Cl(5,5)`, `8_v, 8_s, 8_c`, and Order-3 `Spin(4,4)` Triality -/

/-- Signature `(4,4)` real vector carrier `ℝ^{4,4}`. -/
abbrev V44 := (Fin 4 → ℝ) × (Fin 4 → ℝ)

/-- Signature `(4,4)` quadratic form on `V44`. -/
def Q44 : QuadraticForm ℝ V44 :=
  qNeg4.comp (LinearMap.fst ℝ (Fin 4 → ℝ) (Fin 4 → ℝ)) -
    qNeg4.comp (LinearMap.snd ℝ (Fin 4 → ℝ) (Fin 4 → ℝ))

@[simp] theorem Q44_apply (v : V44) :
    Q44 v = (∑ i : Fin 4, v.1 i ^ 2) - (∑ j : Fin 4, v.2 j ^ 2) := by
  simp [Q44, qNeg4, QuadraticMap.linMulLin, coord4, pow_two]

/-- Isometric embedding `V44 →ₗ[ℝ] V55` landing on indices `{1,2,3,4}` in both slots
(corresponding to `S44 = {1,2,3,4,6,7,8,9} ⊂ Fin 10`). -/
def v44ToV55 : V44 →ₗ[ℝ] V55 where
  toFun v :=
    (fun i => if h : 1 ≤ i.val then v.1 ⟨i.val - 1, by omega⟩ else 0,
     fun j => if h : 1 ≤ j.val then v.2 ⟨j.val - 1, by omega⟩ else 0)
  map_add' u v := by
    apply Prod.ext <;> funext i <;> by_cases h : 1 ≤ i.val <;> simp [h]
  map_smul' r v := by
    apply Prod.ext <;> funext i <;> by_cases h : 1 ≤ i.val <;> simp [h]

theorem v44ToV55_isometry (v : V44) : Q55 (v44ToV55 v) = Q44 v := by
  simp only [Q55_apply, Q44_apply, v44ToV55, LinearMap.coe_mk, AddHom.coe_mk]
  simp only [Fin.sum_univ_five, Fin.sum_univ_four]
  norm_num

/-- Canonical algebra inclusion `Cl(4,4) →ₐ[ℝ] Cl(5,5)` via `CliffordAlgebra.map`. -/
def cl44ToCl55 : CliffordAlgebra Q44 →ₐ[ℝ] Cl55 :=
  CliffordAlgebra.map ⟨v44ToV55, v44ToV55_isometry⟩

private lemma e_pos_isOrtho {i j : Fin 5} (hij : i ≠ j) :
    QuadraticMap.IsOrtho Q55 (e_pos i) (e_pos j) := by
  rw [QuadraticMap.isOrtho_def]
  fin_cases i <;> fin_cases j
  all_goals try exact False.elim (hij rfl)
  all_goals simp [Q55_apply, e_pos, Fin.sum_univ_five]

private lemma f_neg_isOrtho {i j : Fin 5} (hij : i ≠ j) :
    QuadraticMap.IsOrtho Q55 (f_neg i) (f_neg j) := by
  rw [QuadraticMap.isOrtho_def]
  fin_cases i <;> fin_cases j
  all_goals try exact False.elim (hij rfl)
  all_goals simp [Q55_apply, f_neg, Fin.sum_univ_five]

private lemma cl55_anticomm_of_isOrtho {u v : V55} (h : QuadraticMap.IsOrtho Q55 u v) :
    ι55 u * ι55 v + ι55 v * ι55 u = 0 := by
  have hsq : ι55 (u + v) * ι55 (u + v) = ι55 u * ι55 u + ι55 v * ι55 v := by
    simp only [ι55, CliffordAlgebra.ι_sq_scalar]
    have ho : Q55 (u + v) = Q55 u + Q55 v := by
      have h' := QuadraticMap.isOrtho_def.mp h
      linarith
    rw [ho, map_add]
  have hmul : ι55 (u + v) * ι55 (u + v) =
      ι55 u * ι55 u + (ι55 u * ι55 v + ι55 v * ι55 u) + ι55 v * ι55 v := by
    rw [map_add]
    noncomm_ring
  rw [hmul] at hsq
  have h0 : (ι55 u * ι55 u + (ι55 u * ι55 v + ι55 v * ι55 u) + ι55 v * ι55 v) -
      (ι55 u * ι55 u + ι55 v * ι55 v) = 0 := sub_eq_zero.mpr hsq
  calc ι55 u * ι55 v + ι55 v * ι55 u
      = (ι55 u * ι55 u + (ι55 u * ι55 v + ι55 v * ι55 u) + ι55 v * ι55 v) -
          (ι55 u * ι55 u + ι55 v * ι55 v) := by abel
    _ = 0 := h0

/-- Explicit `SplitOctonionSO44TrialityBridge.Cl44Generators` inside `Cl55`
corresponding to `S44 = {1,2,3,4,6,7,8,9}`. -/
def cl44GeneratorsInCl55 : Cl44Generators Cl55 where
  gamma k :=
    if h : k.val < 4 then ι55 (e_pos ⟨k.val + 1, by omega⟩)
    else ι55 (f_neg ⟨k.val - 3, by omega⟩)
  sq_pos i := by
    have hi : i.val < 4 := i.isLt
    simp only [hi, ↓reduceDIte]
    exact e_pos_mul_self ⟨i.val + 1, by omega⟩
  sq_neg j := by
    have hj : ¬ (j.val + 4 < 4) := by omega
    simp only [hj, ↓reduceDIte]
    exact f_neg_mul_self ⟨j.val + 4 - 3, by omega⟩
  anticomm i j hij := by
    by_cases hi : i.val < 4 <;> by_cases hj : j.val < 4
    · simp only [hi, hj, ↓reduceDIte]
      have hne : (⟨i.val + 1, by omega⟩ : Fin 5) ≠ ⟨j.val + 1, by omega⟩ := by
        intro heq; apply hij; ext
        have hval := congrArg Fin.val heq
        dsimp at hval; omega
      exact cl55_anticomm_of_isOrtho (e_pos_isOrtho hne)
    · simp only [hi, hj, ↓reduceDIte]
      exact orthogonal_anticomm ⟨i.val + 1, by omega⟩ ⟨j.val - 3, by omega⟩
    · simp only [hi, hj, ↓reduceDIte]
      rw [add_comm]
      exact orthogonal_anticomm ⟨j.val + 1, by omega⟩ ⟨i.val - 3, by omega⟩
    · simp only [hi, hj, ↓reduceDIte]
      have hne : (⟨i.val - 3, by omega⟩ : Fin 5) ≠ ⟨j.val - 3, by omega⟩ := by
        intro heq; apply hij; ext
        have hval := congrArg Fin.val heq
        dsimp at hval; omega
      exact cl55_anticomm_of_isOrtho (f_neg_isOrtho hne)

@[instance_reducible] noncomputable def invertibleTwoCl55 : Invertible (2 : Cl55) :=
  ⟨algebraMap ℝ Cl55 (1 / 2),
   by rw [← map_ofNat (algebraMap ℝ Cl55) 2, ← map_mul]; norm_num,
   by rw [← map_ofNat (algebraMap ℝ Cl55) 2, ← map_mul]; norm_num⟩

theorem cl44GeneratorsInCl55_proj_completeness :
    @Cl44Generators.projPlus Cl55 _ cl44GeneratorsInCl55 invertibleTwoCl55 +
      @Cl44Generators.projMinus Cl55 _ cl44GeneratorsInCl55 invertibleTwoCl55 = 1 :=
  @Cl44Generators.proj_completeness Cl55 _ cl44GeneratorsInCl55 invertibleTwoCl55

theorem so44_le_so55_finrank :
    so44LeviSubalgebra ≤ so55KreinLieSubalgebra ∧
      Module.finrank ℝ ↥so44LeviSubalgebra = 28 :=
  ⟨so44LeviSubalgebra_le_so55, so44LeviSubalgebra_finrank⟩

/-- Exact rational isometry `V44 ≃ₗ[ℝ] ZornVectorMatrix ℝ` (bridging `8_v` and `𝕆'`). -/
def v44ToZorn : V44 ≃ₗ[ℝ] ZornVectorMatrix ℝ where
  toFun v :=
    ⟨v.1 0 + v.2 0,
     fun i => v.1 ⟨i.val + 1, by omega⟩ - v.2 ⟨i.val + 1, by omega⟩,
     fun i => -(v.1 ⟨i.val + 1, by omega⟩ + v.2 ⟨i.val + 1, by omega⟩),
     v.1 0 - v.2 0⟩
  invFun z :=
    (![(z.a + z.b) / 2, (z.v 0 - z.w 0) / 2, (z.v 1 - z.w 1) / 2, (z.v 2 - z.w 2) / 2],
     ![(z.a - z.b) / 2, -(z.v 0 + z.w 0) / 2, -(z.v 1 + z.w 1) / 2, -(z.v 2 + z.w 2) / 2])
  left_inv v := by
    apply Prod.ext <;> funext i <;> fin_cases i <;> dsimp <;> ring
  right_inv z := by
    apply ZornVectorMatrix.ext
    · dsimp; ring
    · funext i; fin_cases i <;> dsimp <;> ring
    · funext i; fin_cases i <;> dsimp <;> ring
    · dsimp; ring
  map_add' u v := by
    apply ZornVectorMatrix.ext
    · dsimp [ZornVectorMatrix.add]; ring
    · funext i; fin_cases i <;> dsimp [ZornVectorMatrix.add] <;> ring
    · funext i; fin_cases i <;> dsimp [ZornVectorMatrix.add] <;> ring
    · dsimp [ZornVectorMatrix.add]; ring
  map_smul' r v := by
    apply ZornVectorMatrix.ext
    · dsimp [ZornVectorMatrix.smul]; ring
    · funext i; fin_cases i <;> dsimp [ZornVectorMatrix.smul] <;> ring
    · funext i; fin_cases i <;> dsimp [ZornVectorMatrix.smul] <;> ring
    · dsimp [ZornVectorMatrix.smul]; ring

theorem v44ToZorn_norm (v : V44) :
    ZornVectorMatrix.norm (v44ToZorn v) = Q44 v := by
  simp [v44ToZorn, ZornVectorMatrix.norm, ZornVec3.dot, Q44_apply, Fin.sum_univ_three,
    Fin.sum_univ_four]
  ring

/-- 16-dimensional spinor space `Spinor44 = 8_s ⊕ 8_c` of `Cl(4,4)`. -/
abbrev Spinor44 := ZornVectorMatrix ℝ × ZornVectorMatrix ℝ

/-- The three 8-dimensional `SO(4,4)` representation carriers: `8_v`, `8_s`, `8_c`. -/
abbrev Rep8v := ZornVectorMatrix ℝ
abbrev Rep8s := ZornVectorMatrix ℝ
abbrev Rep8c := ZornVectorMatrix ℝ

theorem finrank_triality_reps :
    Module.finrank ℝ Rep8v = 8 ∧
    Module.finrank ℝ Rep8s = 8 ∧
    Module.finrank ℝ Rep8c = 8 := by
  have h8 : Module.finrank ℝ (ZornVectorMatrix ℝ) = 8 := by
    rw [← v44ToZorn.finrank_eq]
    simp [V44]
  exact ⟨h8, h8, h8⟩

private lemma zvm_conj_add (x y : VZ) :
    ZornVectorMatrix.conj (x + y) = ZornVectorMatrix.conj x + ZornVectorMatrix.conj y := by
  change ZornVectorMatrix.conj (ZornVectorMatrix.add x y) = _
  exact ZornVectorMatrix.conj_add x y

private lemma zvm_conj_smul (r : ℝ) (x : VZ) :
    ZornVectorMatrix.conj (r • x) = r • ZornVectorMatrix.conj x := by
  change ZornVectorMatrix.conj (ZornVectorMatrix.smul r x) = _
  exact ZornVectorMatrix.conj_smul r x

private lemma zvm_mul_add (x y z : VZ) :
    ZornVectorMatrix.mul x (y + z) = ZornVectorMatrix.mul x y + ZornVectorMatrix.mul x z := by
  change ZornVectorMatrix.mul x (ZornVectorMatrix.add y z) = _
  exact ZornVectorMatrix.mul_add x y z

private lemma zvm_add_mul (x y z : VZ) :
    ZornVectorMatrix.mul (x + y) z = ZornVectorMatrix.mul x z + ZornVectorMatrix.mul y z := by
  change ZornVectorMatrix.mul (ZornVectorMatrix.add x y) z = _
  exact ZornVectorMatrix.add_mul x y z

private lemma zvm_sub_mul (x y z : VZ) :
    ZornVectorMatrix.mul (x - y) z = ZornVectorMatrix.mul x z - ZornVectorMatrix.mul y z := by
  change ZornVectorMatrix.mul (ZornVectorMatrix.sub x y) z =
    ZornVectorMatrix.sub (ZornVectorMatrix.mul x z) (ZornVectorMatrix.mul y z)
  apply ZornVectorMatrix.ext
  · simp [ZornVectorMatrix.sub, ZornVectorMatrix.mul, ZornVectorMatrix.add, ZornVectorMatrix.neg,
      ZornVec3.dot, Fin.sum_univ_three]; ring
  · funext i; fin_cases i <;>
      simp [ZornVectorMatrix.sub, ZornVectorMatrix.mul, ZornVectorMatrix.add, ZornVectorMatrix.neg,
        ZornVec3.cross] <;> ring
  · funext i; fin_cases i <;>
      simp [ZornVectorMatrix.sub, ZornVectorMatrix.mul, ZornVectorMatrix.add, ZornVectorMatrix.neg,
        ZornVec3.cross] <;> ring
  · simp [ZornVectorMatrix.sub, ZornVectorMatrix.mul, ZornVectorMatrix.add, ZornVectorMatrix.neg,
      ZornVec3.dot, Fin.sum_univ_three]; ring

private lemma zvm_mul_smul (r : ℝ) (x y : VZ) :
    ZornVectorMatrix.mul x (r • y) = r • ZornVectorMatrix.mul x y := by
  change ZornVectorMatrix.mul x (ZornVectorMatrix.smul r y) = _
  exact ZornVectorMatrix.mul_smul r x y

private lemma zvm_smul_mul (r : ℝ) (x y : VZ) :
    ZornVectorMatrix.mul (r • x) y = r • ZornVectorMatrix.mul x y := by
  change ZornVectorMatrix.mul (ZornVectorMatrix.smul r x) y = _
  exact ZornVectorMatrix.smul_mul r x y

private lemma zvm_trace_add (x y : VZ) :
    ZornVectorMatrix.trace (x + y) = ZornVectorMatrix.trace x + ZornVectorMatrix.trace y := by
  change ZornVectorMatrix.trace (ZornVectorMatrix.add x y) = _
  exact ZornVectorMatrix.trace_add x y

private lemma zvm_trace_sub (x y : VZ) :
    ZornVectorMatrix.trace (x - y) = ZornVectorMatrix.trace x - ZornVectorMatrix.trace y := by
  change ZornVectorMatrix.trace (ZornVectorMatrix.sub x y) = _
  simp [ZornVectorMatrix.trace, ZornVectorMatrix.sub, ZornVectorMatrix.add, ZornVectorMatrix.neg]
  ring

private lemma zvm_trace_smul (r : ℝ) (x : VZ) :
    ZornVectorMatrix.trace (r • x) = r * ZornVectorMatrix.trace x := by
  change ZornVectorMatrix.trace (ZornVectorMatrix.smul r x) = _
  exact ZornVectorMatrix.trace_smul r x

private def zornStdBasis (i : Fin 8) : ZornVectorMatrix ℝ :=
  match i with
  | 0 => ZornVectorMatrix.E11
  | 1 => ZornVectorMatrix.U 0
  | 2 => ZornVectorMatrix.U 1
  | 3 => ZornVectorMatrix.U 2
  | 4 => ZornVectorMatrix.V 0
  | 5 => ZornVectorMatrix.V 1
  | 6 => ZornVectorMatrix.V 2
  | 7 => ZornVectorMatrix.E22

private def gamma44SpinorLin : V44 →ₗ[ℝ] Module.End ℝ Spinor44 where
  toFun v :=
    { toFun := fun ⟨s, c⟩ =>
        (ZornVectorMatrix.mul (v44ToZorn v) c,
         ZornVectorMatrix.mul (ZornVectorMatrix.conj (v44ToZorn v)) s)
      map_add' := fun ⟨s₁, c₁⟩ ⟨s₂, c₂⟩ => by
        apply Prod.ext <;> exact zvm_mul_add _ _ _
      map_smul' := fun r ⟨s, c⟩ => by
        apply Prod.ext <;> exact zvm_mul_smul _ _ _ }
  map_add' u v := by
    apply LinearMap.ext; rintro ⟨s, c⟩
    rw [map_add]
    apply Prod.ext
    · exact zvm_add_mul _ _ _
    · change ZornVectorMatrix.mul (ZornVectorMatrix.conj (v44ToZorn u + v44ToZorn v)) s = _
      rw [zvm_conj_add]
      exact zvm_add_mul _ _ _
  map_smul' r v := by
    apply LinearMap.ext; rintro ⟨s, c⟩
    rw [map_smul]
    apply Prod.ext
    · exact zvm_smul_mul _ _ _
    · change ZornVectorMatrix.mul (ZornVectorMatrix.conj (r • v44ToZorn v)) s = _
      rw [zvm_conj_smul]
      exact zvm_smul_mul _ _ _

private lemma gamma44SpinorLin_sq (v : V44) :
    gamma44SpinorLin v * gamma44SpinorLin v = algebraMap ℝ (Module.End ℝ Spinor44) (Q44 v) := by
  apply LinearMap.ext
  rintro ⟨s, c⟩
  rw [Module.End.mul_apply]
  change (ZornVectorMatrix.mul (v44ToZorn v)
        (ZornVectorMatrix.mul (ZornVectorMatrix.conj (v44ToZorn v)) s),
      ZornVectorMatrix.mul (ZornVectorMatrix.conj (v44ToZorn v))
        (ZornVectorMatrix.mul (v44ToZorn v) c)) =
    Q44 v • (s, c)
  rw [← v44ToZorn_norm v]
  have h1 := (zornCompositionAlgebra.conj_mul_mul_left (ZornVectorMatrix.conj (v44ToZorn v)) s)
  have h2 := (zornCompositionAlgebra.conj_mul_mul_left (v44ToZorn v) c)
  simp only [zornCompositionAlgebra, ZornVectorMatrix.conj_conj, ZornVectorMatrix.norm_conj] at h1 h2
  rw [h1, h2]
  rfl

/-- Exact `Cl(4,4)` spinor representation on `Spinor44 = 8_s ⊕ 8_c` (`dim = 16`). -/
def cl44SpinorRep : CliffordAlgebra Q44 →ₐ[ℝ] Module.End ℝ Spinor44 :=
  CliffordAlgebra.lift Q44 ⟨gamma44SpinorLin, gamma44SpinorLin_sq⟩

/-- The `zornBilin` inner product on `ZornVectorMatrix ℝ` (signature `(4,4)`). -/
def zornBilin44 (x y : ZornVectorMatrix ℝ) : ℝ :=
  ZornVectorMatrix.trace (ZornVectorMatrix.mul x (ZornVectorMatrix.conj y))

theorem zornBilin44_symm (x y : ZornVectorMatrix ℝ) :
    zornBilin44 x y = zornBilin44 y x := by
  dsimp [zornBilin44]
  rw [← ZornVectorMatrix.trace_conj (ZornVectorMatrix.mul x (ZornVectorMatrix.conj y)),
    ZornVectorMatrix.conj_mul, ZornVectorMatrix.conj_conj, ZornVectorMatrix.trace_mul_comm]

theorem zornBilin44_nondegenerate :
    ∀ x : ZornVectorMatrix ℝ, (∀ y : ZornVectorMatrix ℝ, zornBilin44 x y = 0) → x = 0 := by
  intro x hx
  have h1 : ∀ i : Fin 8, zornBilin44 x (zornStdBasis i) = 0 := fun i => hx (zornStdBasis i)
  apply ZornVectorMatrix.ext
  · have h := h1 7; simp [zornBilin44, zornStdBasis, ZornVectorMatrix.E22,
      ZornVectorMatrix.trace, ZornVectorMatrix.mul, ZornVectorMatrix.conj, ZornVec3.dot] at h
    exact h
  · funext i; fin_cases i
    · have h := h1 4; simp [zornBilin44, zornStdBasis, ZornVectorMatrix.V, ZornVec3.basis,
        ZornVectorMatrix.trace, ZornVectorMatrix.mul, ZornVectorMatrix.conj, ZornVec3.dot] at h
      exact h
    · have h := h1 5; simp [zornBilin44, zornStdBasis, ZornVectorMatrix.V, ZornVec3.basis,
        ZornVectorMatrix.trace, ZornVectorMatrix.mul, ZornVectorMatrix.conj, ZornVec3.dot] at h
      exact h
    · have h := h1 6; simp [zornBilin44, zornStdBasis, ZornVectorMatrix.V, ZornVec3.basis,
        ZornVectorMatrix.trace, ZornVectorMatrix.mul, ZornVectorMatrix.conj, ZornVec3.dot] at h
      exact h
  · funext i; fin_cases i
    · have h := h1 1; simp [zornBilin44, zornStdBasis, ZornVectorMatrix.U, ZornVec3.basis,
        ZornVectorMatrix.trace, ZornVectorMatrix.mul, ZornVectorMatrix.conj, ZornVec3.dot] at h
      exact h
    · have h := h1 2; simp [zornBilin44, zornStdBasis, ZornVectorMatrix.U, ZornVec3.basis,
        ZornVectorMatrix.trace, ZornVectorMatrix.mul, ZornVectorMatrix.conj, ZornVec3.dot] at h
      exact h
    · have h := h1 3; simp [zornBilin44, zornStdBasis, ZornVectorMatrix.U, ZornVec3.basis,
        ZornVectorMatrix.trace, ZornVectorMatrix.mul, ZornVectorMatrix.conj, ZornVec3.dot] at h
      exact h
  · have h := h1 0; simp [zornBilin44, zornStdBasis, ZornVectorMatrix.E11,
      ZornVectorMatrix.trace, ZornVectorMatrix.mul, ZornVectorMatrix.conj, ZornVec3.dot] at h
    exact h

/-- Invariant triality trilinear pairing `T₃(x, y, z) = tr((x * y) * z)` on `(8_v, 8_s, 8_c)`. -/
def trialityTrilinear :
    ZornVectorMatrix ℝ →ₗ[ℝ] ZornVectorMatrix ℝ →ₗ[ℝ] ZornVectorMatrix ℝ →ₗ[ℝ] ℝ where
  toFun x :=
    { toFun := fun y =>
        { toFun := fun z => ZornVectorMatrix.trace (ZornVectorMatrix.mul (ZornVectorMatrix.mul x y) z)
          map_add' z₁ z₂ := by rw [zvm_mul_add, zvm_trace_add]
          map_smul' r z := by rw [zvm_mul_smul, zvm_trace_smul]; rfl }
      map_add' y₁ y₂ := by
        apply LinearMap.ext; intro z
        change ZornVectorMatrix.trace (ZornVectorMatrix.mul (ZornVectorMatrix.mul x (y₁ + y₂)) z) =
          ZornVectorMatrix.trace (ZornVectorMatrix.mul (ZornVectorMatrix.mul x y₁) z) +
          ZornVectorMatrix.trace (ZornVectorMatrix.mul (ZornVectorMatrix.mul x y₂) z)
        rw [zvm_mul_add, zvm_add_mul, zvm_trace_add]
      map_smul' r y := by
        apply LinearMap.ext; intro z
        change ZornVectorMatrix.trace (ZornVectorMatrix.mul (ZornVectorMatrix.mul x (r • y)) z) =
          r * ZornVectorMatrix.trace (ZornVectorMatrix.mul (ZornVectorMatrix.mul x y) z)
        rw [zvm_mul_smul, zvm_smul_mul, zvm_trace_smul] }
  map_add' x₁ x₂ := by
    apply LinearMap.ext; intro y; apply LinearMap.ext; intro z
    change ZornVectorMatrix.trace (ZornVectorMatrix.mul (ZornVectorMatrix.mul (x₁ + x₂) y) z) =
      ZornVectorMatrix.trace (ZornVectorMatrix.mul (ZornVectorMatrix.mul x₁ y) z) +
      ZornVectorMatrix.trace (ZornVectorMatrix.mul (ZornVectorMatrix.mul x₂ y) z)
    rw [zvm_add_mul, zvm_add_mul, zvm_trace_add]
  map_smul' r x := by
    apply LinearMap.ext; intro y; apply LinearMap.ext; intro z
    change ZornVectorMatrix.trace (ZornVectorMatrix.mul (ZornVectorMatrix.mul (r • x) y) z) =
      r * ZornVectorMatrix.trace (ZornVectorMatrix.mul (ZornVectorMatrix.mul x y) z)
    rw [zvm_smul_mul, zvm_smul_mul, zvm_trace_smul]

theorem trialityTrilinear_cyclic (x y z : ZornVectorMatrix ℝ) :
    trialityTrilinear x y z = trialityTrilinear y z x := by
  dsimp [trialityTrilinear]
  rw [ZornVectorMatrix.trace_mul_comm (ZornVectorMatrix.mul x y) z]
  have ha := ZornVectorMatrix.trace_associator z x y
  dsimp [ZornVectorMatrix.associator, ZornVectorMatrix.sub, ZornVectorMatrix.add,
    ZornVectorMatrix.neg] at ha
  have hsub : ZornVectorMatrix.trace (ZornVectorMatrix.mul (ZornVectorMatrix.mul z x) y) -
      ZornVectorMatrix.trace (ZornVectorMatrix.mul z (ZornVectorMatrix.mul x y)) = 0 := by
    rw [← ZornVectorMatrix.trace_sub]; exact ha
  have h1 : ZornVectorMatrix.trace (ZornVectorMatrix.mul z (ZornVectorMatrix.mul x y)) =
      ZornVectorMatrix.trace (ZornVectorMatrix.mul (ZornVectorMatrix.mul z x) y) :=
    (sub_eq_zero.mp hsub).symm
  rw [h1, ZornVectorMatrix.trace_mul_comm (ZornVectorMatrix.mul z x) y]
  have ha2 := ZornVectorMatrix.trace_associator y z x
  have hsub2 : ZornVectorMatrix.trace (ZornVectorMatrix.mul (ZornVectorMatrix.mul y z) x) -
      ZornVectorMatrix.trace (ZornVectorMatrix.mul y (ZornVectorMatrix.mul z x)) = 0 := by
    rw [← ZornVectorMatrix.trace_sub]; exact ha2
  exact (sub_eq_zero.mp hsub2).symm

/-- Predicate that a linear endomorphism of `ZornVectorMatrix ℝ` lies in `so(4,4)` (skew for `zornBilin44`). -/
def IsSO44Zorn (A : Module.End ℝ (ZornVectorMatrix ℝ)) : Prop :=
  ∀ x y : ZornVectorMatrix ℝ, zornBilin44 (A x) y + zornBilin44 x (A y) = 0

/-- The Lie algebra `so(4,4)` on `ZornVectorMatrix ℝ`. -/
def so44ZornLie : LieSubalgebra ℝ (Module.End ℝ (ZornVectorMatrix ℝ)) where
  carrier := {A | IsSO44Zorn A}
  zero_mem' x y := by simp [zornBilin44, ZornVectorMatrix.zero_mul, ZornVectorMatrix.mul_zero,
    ZornVectorMatrix.trace_zero]
  add_mem' {A B} hA hB x y := by
    change zornBilin44 (A x + B x) y + zornBilin44 x (A y + B y) = 0
    have ha : zornBilin44 (A x + B x) y = zornBilin44 (A x) y + zornBilin44 (B x) y := by
      dsimp [zornBilin44]; rw [ZornVectorMatrix.add_mul, ZornVectorMatrix.trace_add]
    have hb : zornBilin44 x (A y + B y) = zornBilin44 x (A y) + zornBilin44 x (B y) := by
      dsimp [zornBilin44]; rw [ZornVectorMatrix.conj_add, ZornVectorMatrix.mul_add,
        ZornVectorMatrix.trace_add]
    rw [ha, hb]
    exact real_skew_add (hA x y) (hB x y)
  smul_mem' r {A} hA x y := by
    change zornBilin44 (r • A x) y + zornBilin44 x (r • A y) = 0
    have ha : zornBilin44 (r • A x) y = r * zornBilin44 (A x) y := by
      dsimp [zornBilin44]; rw [ZornVectorMatrix.smul_mul, ZornVectorMatrix.trace_smul]
    have hb : zornBilin44 x (r • A y) = r * zornBilin44 x (A y) := by
      dsimp [zornBilin44]; rw [ZornVectorMatrix.conj_smul, ZornVectorMatrix.mul_smul,
        ZornVectorMatrix.trace_smul]
    rw [ha, hb]
    exact real_skew_smul (hA x y)
  lie_mem' {A B} hA hB x y := by
    rw [LieRing.of_associative_ring_bracket]
    have hsub (u v : ZornVectorMatrix ℝ) : zornBilin44 (A (B u) - B (A u)) v =
        zornBilin44 (A (B u)) v - zornBilin44 (B (A u)) v := by
      dsimp [zornBilin44]; rw [zvm_sub_mul, zvm_trace_sub]
    have hsubr (u v : ZornVectorMatrix ℝ) : zornBilin44 u (A (B v) - B (A v)) =
        zornBilin44 u (A (B v)) - zornBilin44 u (B (A v)) := by
      rw [zornBilin44_symm u (A (B v) - B (A v)), zornBilin44_symm u (A (B v)),
        zornBilin44_symm u (B (A v))]
      dsimp [zornBilin44]; rw [zvm_sub_mul, zvm_trace_sub]
    change zornBilin44 (A (B x) - B (A x)) y + zornBilin44 x (A (B y) - B (A y)) = 0
    rw [hsub, hsubr]
    have h1 := hA (B x) y
    have h2 := hB x (A y)
    have h3 := hB (A x) y
    have h4 := hA x (B y)
    exact real_skew_lie4 h1 h2 h3 h4

/-- Conjugation-conjugated endomorphism `κ(A) x := conj (A (conj x))`. -/
private def zornConjLM : ZornVectorMatrix ℝ ≃ₗ[ℝ] ZornVectorMatrix ℝ where
  toFun := ZornVectorMatrix.conj
  invFun := ZornVectorMatrix.conj
  left_inv := ZornVectorMatrix.conj_conj
  right_inv := ZornVectorMatrix.conj_conj
  map_add' := ZornVectorMatrix.conj_add
  map_smul' := ZornVectorMatrix.conj_smul

private lemma zornBilin44_conj (x y : ZornVectorMatrix ℝ) :
    zornBilin44 (ZornVectorMatrix.conj x) (ZornVectorMatrix.conj y) = zornBilin44 x y := by
  have h : zornBilin44 (ZornVectorMatrix.conj x) (ZornVectorMatrix.conj y) = zornBilin44 y x := by
    dsimp [zornBilin44]
    rw [ZornVectorMatrix.conj_conj, ZornVectorMatrix.trace_mul_comm]
  exact h.trans (zornBilin44_symm y x)

/-- Lie subalgebra of `so(4,4)³` consisting of related triality triples `(A_v, A_s, A_c)`
preserving the invariant trilinear pairing `trialityTrilinear`. -/
def SO44TrialityTriple :
    LieSubalgebra ℝ (so44ZornLie × so44ZornLie × so44ZornLie) where
  carrier := {T | ∀ x y z : ZornVectorMatrix ℝ,
    trialityTrilinear (T.1.1 x) y z + trialityTrilinear x (T.2.1.1 y) z +
      trialityTrilinear x y (T.2.2.1 z) = 0}
  zero_mem' x y z := by
    simp [trialityTrilinear, ZornVectorMatrix.zero_mul, ZornVectorMatrix.mul_zero,
      ZornVectorMatrix.trace_zero]
  add_mem' {T U} hT hU x y z := by
    have hT' := hT x y z; have hU' := hU x y z
    change trialityTrilinear (T.1.1 x + U.1.1 x) y z +
        trialityTrilinear x (T.2.1.1 y + U.2.1.1 y) z +
        trialityTrilinear x y (T.2.2.1 z + U.2.2.1 z) = 0
    simp only [map_add, LinearMap.add_apply]
    linarith
  smul_mem' r {T} hT x y z := by
    have hT' := hT x y z
    change trialityTrilinear (r • T.1.1 x) y z +
        trialityTrilinear x (r • T.2.1.1 y) z +
        trialityTrilinear x y (r • T.2.2.1 z) = 0
    simp only [map_smul, LinearMap.smul_apply, smul_eq_mul]
    linear_combination r * hT'
  lie_mem' {T U} hT hU x y z := by
    have hT1 := hT (U.1.1 x) y z
    have hT2 := hT x (U.2.1.1 y) z
    have hT3 := hT x y (U.2.2.1 z)
    have hU1 := hU (T.1.1 x) y z
    have hU2 := hU x (T.2.1.1 y) z
    have hU3 := hU x y (T.2.2.1 z)
    change trialityTrilinear (T.1.1 (U.1.1 x) - U.1.1 (T.1.1 x)) y z +
        trialityTrilinear x (T.2.1.1 (U.2.1.1 y) - U.2.1.1 (T.2.1.1 y)) z +
        trialityTrilinear x y (T.2.2.1 (U.2.2.1 z) - U.2.2.1 (T.2.2.1 z)) = 0
    simp only [map_sub, LinearMap.sub_apply]
    linarith

/-- Bridge from `SO44TrialityTriple` to `TrialitySpin44Action.InfinitesimalTriality`:
every `(A_v, A_s, A_c)` satisfies `κ(A_c)(x * y) = (A_v x) * y + x * (A_s y)`. -/
def so44TrialityToInfinitesimal (T : SO44TrialityTriple) : InfinitesimalTriality ℝ where
  D₁ := T.1.1.1
  D₂ := zornConjLM.toLinearMap.comp (T.1.2.2.1.comp zornConjLM.toLinearMap)
  D₃ := T.1.2.1.1

theorem so44TrialityToInfinitesimal_leibniz (T : SO44TrialityTriple) (x y : ZornVectorMatrix ℝ) :
    infinitesimalTrialityLeibniz (so44TrialityToInfinitesimal T) x y := by
  dsimp [infinitesimalTrialityLeibniz, so44TrialityToInfinitesimal]
  apply sub_eq_zero.mp
  apply zornBilin44_nondegenerate
  intro w
  have h1 : zornBilin44 (zornConjLM (T.1.2.2.1 (zornConjLM (ZornVectorMatrix.mul x y)))) w =
      -trialityTrilinear x y (T.1.2.2.1 (ZornVectorMatrix.conj w)) := by
    change zornBilin44 (ZornVectorMatrix.conj (T.1.2.2.1 (ZornVectorMatrix.conj (ZornVectorMatrix.mul x y)))) w = _
    rw [← zornBilin44_conj _ w, ZornVectorMatrix.conj_conj]
    have hskew := T.1.2.2.2 (ZornVectorMatrix.conj (ZornVectorMatrix.mul x y)) (ZornVectorMatrix.conj w)
    have hneg : zornBilin44 (T.1.2.2.1 (ZornVectorMatrix.conj (ZornVectorMatrix.mul x y)))
        (ZornVectorMatrix.conj w) =
        -zornBilin44 (ZornVectorMatrix.conj (ZornVectorMatrix.mul x y))
          (T.1.2.2.1 (ZornVectorMatrix.conj w)) := by linarith
    rw [hneg]
    dsimp [zornBilin44, trialityTrilinear]
    rw [ZornVectorMatrix.trace_mul_comm (ZornVectorMatrix.conj (ZornVectorMatrix.mul x y)),
      ← ZornVectorMatrix.trace_conj, ZornVectorMatrix.conj_mul,
      ZornVectorMatrix.conj_conj, ZornVectorMatrix.conj_conj,
      ZornVectorMatrix.trace_mul_comm]
  have h2 : zornBilin44 (ZornVectorMatrix.mul (T.1.1.1 x) y + ZornVectorMatrix.mul x (T.1.2.1.1 y)) w =
      trialityTrilinear (T.1.1.1 x) y (ZornVectorMatrix.conj w) +
        trialityTrilinear x (T.1.2.1.1 y) (ZornVectorMatrix.conj w) := by
    dsimp [zornBilin44, trialityTrilinear]
    change ZornVectorMatrix.trace (ZornVectorMatrix.mul (ZornVectorMatrix.mul (T.1.1.1 x) y +
      ZornVectorMatrix.mul x (T.1.2.1.1 y)) (ZornVectorMatrix.conj w)) = _
    rw [zvm_add_mul, zvm_trace_add]
  have hsub : ∀ a b : ZornVectorMatrix ℝ, zornBilin44 (a - b) w = zornBilin44 a w - zornBilin44 b w := by
    intro a b
    dsimp [zornBilin44]
    rw [zvm_sub_mul, zvm_trace_sub]
  change zornBilin44 (zornConjLM (T.1.2.2.1 (zornConjLM (ZornVectorMatrix.mul x y))) -
      (ZornVectorMatrix.mul (T.1.1.1 x) y + ZornVectorMatrix.mul x (T.1.2.1.1 y))) w = 0
  rw [hsub, h1, h2]
  have ht := T.2 x y (ZornVectorMatrix.conj w)
  linear_combination -ht

/-- Order-3 triality outer automorphism `τ : SO44TrialityTriple ≃ₗ⁅ℝ⁆ SO44TrialityTriple`
cyclically permuting `(8_v, 8_s, 8_c)`. -/
def trialityTau : SO44TrialityTriple ≃ₗ⁅ℝ⁆ SO44TrialityTriple where
  toFun T := ⟨(T.1.2.1, T.1.2.2, T.1.1), fun x y z => by
    have hzxy := T.2 z x y
    have hc1 : trialityTrilinear (T.1.1.1 z) x y = trialityTrilinear x y (T.1.1.1 z) :=
      trialityTrilinear_cyclic (T.1.1.1 z) x y
    have hc2 : trialityTrilinear z (T.1.2.1.1 x) y = trialityTrilinear (T.1.2.1.1 x) y z :=
      trialityTrilinear_cyclic z (T.1.2.1.1 x) y
    have hc3 : trialityTrilinear z x (T.1.2.2.1 y) = trialityTrilinear x (T.1.2.2.1 y) z :=
      trialityTrilinear_cyclic z x (T.1.2.2.1 y)
    change trialityTrilinear (T.1.2.1.1 x) y z + trialityTrilinear x (T.1.2.2.1 y) z +
      trialityTrilinear x y (T.1.1.1 z) = 0
    linear_combination hzxy - hc1 - hc2 - hc3⟩
  invFun T := ⟨(T.1.2.2, T.1.1, T.1.2.1), fun x y z => by
    have hyzx := T.2 y z x
    have hc1 : trialityTrilinear (T.1.1.1 y) z x = trialityTrilinear x (T.1.1.1 y) z :=
      (trialityTrilinear_cyclic x (T.1.1.1 y) z).symm
    have hc2 : trialityTrilinear y (T.1.2.1.1 z) x = trialityTrilinear x y (T.1.2.1.1 z) :=
      (trialityTrilinear_cyclic x y (T.1.2.1.1 z)).symm
    have hc3 : trialityTrilinear y z (T.1.2.2.1 x) = trialityTrilinear (T.1.2.2.1 x) y z :=
      (trialityTrilinear_cyclic (T.1.2.2.1 x) y z).symm
    change trialityTrilinear (T.1.2.2.1 x) y z + trialityTrilinear x (T.1.1.1 y) z +
      trialityTrilinear x y (T.1.2.1.1 z) = 0
    linear_combination hyzx - hc1 - hc2 - hc3⟩
  left_inv T := by apply Subtype.ext; rfl
  right_inv T := by apply Subtype.ext; rfl
  map_add' T U := by apply Subtype.ext; rfl
  map_smul' r T := by apply Subtype.ext; rfl
  map_lie' {T U} := by apply Subtype.ext; rfl

theorem trialityTau_cubed (T : SO44TrialityTriple) :
    trialityTau (trialityTau (trialityTau T)) = T := by
  apply Subtype.ext
  rfl

theorem trialityTau_preserves_trilinear (T : SO44TrialityTriple) (x y z : ZornVectorMatrix ℝ) :
    trialityTrilinear ((trialityTau T).1.1.1 x) y z +
      trialityTrilinear x ((trialityTau T).1.2.1.1 y) z +
      trialityTrilinear x y ((trialityTau T).1.2.2.1 z) = 0 :=
  (trialityTau T).2 x y z

/-- Explicit `SO44TrialityTriple` witness `T_outer` where `A_v` has a non-trivial kernel
(rank 2 on `8_v`) while `τ(T_outer).A_v = A_s` is invertible (`A_s² = -(1/4) I` on `8_s`),
proving `trialityTau` is a genuine outer automorphism of `so(4,4)`. -/
private def uOuter : VZ := ⟨0, ![1, 0, 0], ![-1, 0, 0], 0⟩
private def vOuter : VZ := ⟨1, 0, 0, 1⟩

private lemma uOuter_mul_eq (y : VZ) :
    ZornVectorMatrix.mul uOuter y =
      ⟨y.w 0, ![y.b, -y.w 2, y.w 1], ![-y.a, -y.v 2, y.v 1], -y.v 0⟩ := by
  apply ZornVectorMatrix.ext
  · simp [uOuter, ZornVectorMatrix.mul, ZornVec3.dot, Fin.sum_univ_three]
  · funext i; fin_cases i <;>
      simp [uOuter, ZornVectorMatrix.mul, ZornVec3.cross]
  · funext i; fin_cases i <;>
      simp [uOuter, ZornVectorMatrix.mul, ZornVec3.cross]
  · simp [uOuter, ZornVectorMatrix.mul, ZornVec3.dot, Fin.sum_univ_three]

private lemma mul_uOuter_eq (z : VZ) :
    ZornVectorMatrix.mul z uOuter =
      ⟨-z.v 0, ![z.a, z.w 2, -z.w 1], ![-z.b, z.v 2, -z.v 1], z.w 0⟩ := by
  apply ZornVectorMatrix.ext
  · simp [uOuter, ZornVectorMatrix.mul, ZornVec3.dot, Fin.sum_univ_three]
  · funext i; fin_cases i <;>
      simp [uOuter, ZornVectorMatrix.mul, ZornVec3.cross]
  · funext i; fin_cases i <;>
      simp [uOuter, ZornVectorMatrix.mul, ZornVec3.cross]
  · simp [uOuter, ZornVectorMatrix.mul, ZornVec3.dot, Fin.sum_univ_three]

private lemma zornBilin44_uOuter (x : VZ) :
    zornBilin44 uOuter x = x.v 0 - x.w 0 := by
  simp [zornBilin44, uOuter, ZornVectorMatrix.mul, ZornVectorMatrix.conj,
    ZornVectorMatrix.trace, ZornVec3.dot, Fin.sum_univ_three]
  ring

private lemma zornBilin44_vOuter (x : VZ) :
    zornBilin44 vOuter x = x.a + x.b := by
  simp [zornBilin44, vOuter, ZornVectorMatrix.mul, ZornVectorMatrix.conj,
    ZornVectorMatrix.trace, ZornVec3.dot]
  ring

def trialityOuterWitness : SO44TrialityTriple where
  val :=
    (⟨{ toFun := fun x =>
          (1 / 2 : ℝ) • (zornBilin44 uOuter x • vOuter - zornBilin44 vOuter x • uOuter)
        map_add' x y := by
          have hlin1 (a u v : VZ) : zornBilin44 a (u + v) = zornBilin44 a u + zornBilin44 a v := by
            dsimp [zornBilin44]
            rw [ZornVectorMatrix.conj_add, ZornVectorMatrix.mul_add, ZornVectorMatrix.trace_add]
          rw [hlin1, hlin1]
          module
        map_smul' r x := by
          have hlin1 (a b : VZ) : zornBilin44 a (r • b) = r * zornBilin44 a b := by
            dsimp [zornBilin44]
            rw [ZornVectorMatrix.conj_smul, ZornVectorMatrix.mul_smul, ZornVectorMatrix.trace_smul]
          rw [hlin1, hlin1]
          simp only [RingHom.id_apply]
          module },
      by
        intro x y
        change zornBilin44
            ((1 / 2 : ℝ) • (zornBilin44 uOuter x • vOuter - zornBilin44 vOuter x • uOuter)) y +
          zornBilin44 x
            ((1 / 2 : ℝ) • (zornBilin44 uOuter y • vOuter - zornBilin44 vOuter y • uOuter)) = 0
        rw [zornBilin44_symm x]
        have hlin (a b : ZornVectorMatrix ℝ) (c : ℝ) :
            zornBilin44 (c • a) b = c * zornBilin44 a b := by
          change ZornVectorMatrix.trace (ZornVectorMatrix.mul (ZornVectorMatrix.smul c a)
            (ZornVectorMatrix.conj b)) = c * zornBilin44 a b
          rw [ZornVectorMatrix.smul_mul, ZornVectorMatrix.trace_smul]
          rfl
        have hsub (a b c : ZornVectorMatrix ℝ) :
            zornBilin44 (a - b) c = zornBilin44 a c - zornBilin44 b c := by
          have hsm := zvm_sub_mul a b (ZornVectorMatrix.conj c)
          have hts := zvm_trace_sub (ZornVectorMatrix.mul a (ZornVectorMatrix.conj c))
            (ZornVectorMatrix.mul b (ZornVectorMatrix.conj c))
          change ZornVectorMatrix.trace (ZornVectorMatrix.mul (a - b) (ZornVectorMatrix.conj c)) = _
          rw [hsm, hts]
          rfl
        rw [hlin, hsub, hlin, hlin, hlin, hsub, hlin, hlin,
          zornBilin44_symm uOuter y, zornBilin44_symm vOuter y,
          zornBilin44_symm uOuter x, zornBilin44_symm vOuter x]
        ring⟩,
     ⟨{ toFun := fun y => (1 / 2 : ℝ) • ZornVectorMatrix.mul uOuter y
        map_add' x y := by rw [zvm_mul_add, smul_add]
        map_smul' r x := by
          rw [zvm_mul_smul]
          simp only [RingHom.id_apply]
          module },
      by
        intro x y
        change zornBilin44 ((1 / 2 : ℝ) • ZornVectorMatrix.mul uOuter x) y +
          zornBilin44 x ((1 / 2 : ℝ) • ZornVectorMatrix.mul uOuter y) = 0
        rw [zornBilin44_symm x]
        dsimp [zornBilin44]
        rw [ZornVectorMatrix.smul_mul, ZornVectorMatrix.smul_mul,
          ZornVectorMatrix.trace_smul, ZornVectorMatrix.trace_smul,
          uOuter_mul_eq x, uOuter_mul_eq y]
        simp only [ZornVectorMatrix.mul, ZornVectorMatrix.conj, ZornVectorMatrix.trace,
          ZornVec3.dot, ZornVec3.cross, Fin.sum_univ_three,
          Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
          Matrix.vecHead, Matrix.vecTail, Function.comp_apply,
          Matrix.cons_val_succ, Fin.isValue]
        ring⟩,
     ⟨{ toFun := fun z => (1 / 2 : ℝ) • ZornVectorMatrix.mul z uOuter
        map_add' x y := by rw [zvm_add_mul, smul_add]
        map_smul' r x := by
          rw [zvm_smul_mul]
          simp only [RingHom.id_apply]
          module },
      by
        intro x y
        change zornBilin44 ((1 / 2 : ℝ) • ZornVectorMatrix.mul x uOuter) y +
          zornBilin44 x ((1 / 2 : ℝ) • ZornVectorMatrix.mul y uOuter) = 0
        rw [zornBilin44_symm x]
        dsimp [zornBilin44]
        rw [ZornVectorMatrix.smul_mul, ZornVectorMatrix.smul_mul,
          ZornVectorMatrix.trace_smul, ZornVectorMatrix.trace_smul,
          mul_uOuter_eq x, mul_uOuter_eq y]
        simp only [ZornVectorMatrix.mul, ZornVectorMatrix.conj, ZornVectorMatrix.trace,
          ZornVec3.dot, ZornVec3.cross, Fin.sum_univ_three,
          Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
          Matrix.vecHead, Matrix.vecTail, Function.comp_apply,
          Matrix.cons_val_succ, Fin.isValue]
        ring⟩)
  property := by
    intro x y z
    dsimp [trialityTrilinear]
    have hxAv : ZornVectorMatrix.smul (1 / 2 : ℝ)
          (ZornVectorMatrix.smul (zornBilin44 uOuter x) vOuter -
            ZornVectorMatrix.smul (zornBilin44 vOuter x) uOuter) =
        ⟨(1 / 2 : ℝ) * (x.v 0 - x.w 0),
          ![-(1 / 2 : ℝ) * (x.a + x.b), 0, 0],
          ![(1 / 2 : ℝ) * (x.a + x.b), 0, 0],
          (1 / 2 : ℝ) * (x.v 0 - x.w 0)⟩ := by
      rw [zornBilin44_uOuter, zornBilin44_vOuter]
      apply ZornVectorMatrix.ext
      · simp [uOuter, vOuter, ZornVectorMatrix.smul, zvm_sub_a]
      · funext i; fin_cases i <;>
          simp [uOuter, vOuter, ZornVectorMatrix.smul, zvm_sub_v]
      · funext i; fin_cases i <;>
          · simp [uOuter, vOuter, ZornVectorMatrix.smul, zvm_sub_w]; try ring
      · simp [uOuter, vOuter, ZornVectorMatrix.smul, zvm_sub_b]
    rw [hxAv]
    simp only [ZornVectorMatrix.mul_smul, ZornVectorMatrix.smul_mul,
      ZornVectorMatrix.trace_smul, uOuter_mul_eq y, mul_uOuter_eq z]
    simp [ZornVectorMatrix.mul, ZornVectorMatrix.trace, ZornVec3.dot,
      ZornVec3.cross, Fin.sum_univ_three]
    ring

theorem trialityOuterWitness_is_outer :
    (trialityOuterWitness.1.1.1 (zornStdBasis 2) = 0) ∧
    ((trialityTau trialityOuterWitness).1.1.1
        ((trialityTau trialityOuterWitness).1.1.1 (zornStdBasis 2)) =
      -(1 / 4 : ℝ) • zornStdBasis 2) := by
  constructor
  · change (1 / 2 : ℝ) • (zornBilin44 uOuter (zornStdBasis 2) • vOuter -
        zornBilin44 vOuter (zornStdBasis 2) • uOuter) = 0
    rw [zornBilin44_uOuter, zornBilin44_vOuter]
    have h0 : (zornStdBasis 2).v 0 - (zornStdBasis 2).w 0 = 0 := by
      simp [zornStdBasis, ZornVectorMatrix.U, ZornVec3.basis]
    have h1 : (zornStdBasis 2).a + (zornStdBasis 2).b = 0 := by
      simp [zornStdBasis, ZornVectorMatrix.U]
    rw [h0, h1, zero_smul, zero_smul, sub_self, smul_zero]
  · change (1 / 2 : ℝ) • ZornVectorMatrix.mul uOuter ((1 / 2 : ℝ) • ZornVectorMatrix.mul uOuter (zornStdBasis 2)) =
      -(1 / 4 : ℝ) • zornStdBasis 2
    rw [zvm_mul_smul, uOuter_mul_eq (zornStdBasis 2)]
    apply ZornVectorMatrix.ext
    · simp [zornStdBasis, ZornVectorMatrix.U, ZornVec3.basis, uOuter,
        ZornVectorMatrix.mul, ZornVectorMatrix.neg, ZornVectorMatrix.smul,
        ZornVec3.dot, Fin.sum_univ_three]
    · funext i; fin_cases i
      · simp [zornStdBasis, ZornVectorMatrix.U, ZornVec3.basis, uOuter,
          ZornVectorMatrix.mul, ZornVectorMatrix.neg, ZornVectorMatrix.smul, ZornVec3.cross]
      · simp [zornStdBasis, ZornVectorMatrix.U, ZornVec3.basis, uOuter,
          ZornVectorMatrix.mul, ZornVectorMatrix.neg, ZornVectorMatrix.smul, ZornVec3.cross]
        norm_num
      · simp [zornStdBasis, ZornVectorMatrix.U, ZornVec3.basis, uOuter,
          ZornVectorMatrix.mul, ZornVectorMatrix.neg, ZornVectorMatrix.smul, ZornVec3.cross]
    · funext i; fin_cases i <;>
        simp [zornStdBasis, ZornVectorMatrix.U, ZornVec3.basis, uOuter,
          ZornVectorMatrix.mul, ZornVectorMatrix.neg, ZornVectorMatrix.smul,
          ZornVec3.cross]
    · simp [zornStdBasis, ZornVectorMatrix.U, ZornVec3.basis, uOuter,
        ZornVectorMatrix.mul, ZornVectorMatrix.neg, ZornVectorMatrix.smul,
        ZornVec3.dot, Fin.sum_univ_three]

/-- Explicit T16 non-commutativity witnesses across `Cl55`, `so43Subalgebra`, `so44LeviSubalgebra`,
and `SO44TrialityTriple`. -/
theorem noncommutativity_witnesses_g2_triality :
    (ι55 (e_pos 0) * ι55 (f_neg 0) ≠ ι55 (f_neg 0) * ι55 (e_pos 0)) ∧
    (⁅g2SplitCartanWitness, rootDerivation 0⁆ ≠ 0) ∧
    (⁅j55Unit 1 2, j55Unit 2 3⁆ ≠ 0) := by
  refine ⟨?_, ?_, ?_⟩
  · intro h
    have hanti := orthogonal_anticomm 0 0
    rw [← h] at hanti
    have h2 : (2 : ℝ) • (ι55 (e_pos 0) * ι55 (f_neg 0)) = 0 := by
      rw [two_smul]; exact hanti
    have hz : ι55 (e_pos 0) * ι55 (f_neg 0) = 0 :=
      (smul_eq_zero.mp h2).resolve_left two_ne_zero
    have h1 : (1 : Cl55) = 0 := by
      calc
        (1 : Cl55) = (ι55 (e_pos 0) * ι55 (e_pos 0)) * (-(ι55 (f_neg 0) * ι55 (f_neg 0))) := by
          rw [e_pos_mul_self 0, f_neg_mul_self 0]; simp
        _ = -(ι55 (e_pos 0) * (ι55 (e_pos 0) * ι55 (f_neg 0)) * ι55 (f_neg 0)) := by noncomm_ring
        _ = 0 := by rw [hz]; simp
    have hne : (1 : Cl55) ≠ 0 := by
      intro hc
      have h0 := congrArg (fun x : Cl55 => cl55SpinorRepresentation x 0 0) hc
      rw [_root_.map_one, map_zero, Matrix.one_apply_eq, Matrix.zero_apply] at h0
      exact one_ne_zero h0
    exact hne h1
  · have h := adCartan_rootDerivation splitCartanWitnessWeight 0
    change ⁅g2SplitCartanWitness, rootDerivation 0⁆ =
      (rootWeight 0 splitCartanWitnessWeight) • rootDerivation 0 at h
    rw [h]
    have hw : rootWeight 0 splitCartanWitnessWeight = -1 := by
      simp [rootWeight, coordWeight, splitCartanWitnessWeight]
    rw [hw, neg_one_smul, neg_ne_zero]
    exact rootDerivation_ne_zero 0
  · intro h
    exact so44Levi_noncomm_witness.1 (sub_eq_zero.mp h)

end InfoGeometry.Orthogonal.O55SplitG2TrialityBridge

