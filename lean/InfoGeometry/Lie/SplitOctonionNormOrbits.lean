/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import InfoGeometry.Lie.SplitOctonionImaginaryAction
import InfoGeometry.Lie.SplitOctonionImaginaryTensor
import InfoGeometry.Lie.SplitOctonionCliffordAction
import InfoGeometry.Lie.SplitOctonionAnnihilatorDimension
import InfoGeometry.Lie.SplitOctonionImaginaryThreeForm
import InfoGeometry.Lie.SplitOctonionNullPlaneCovariance
import InfoGeometry.Lie.SplitOctonionQuaternionZornCoordinates
import InfoGeometry.Lie.CanonicalZornPeirceSL3Bridge
import InfoGeometry.Lie.CanonicalZornDerivationRealAutBridge
import InfoGeometry.Canonical.SplitOctonionAutomorphismCore
import InfoGeometry.Canonical.SplitOctonionAutomorphism
import InfoGeometry.Canonical.MoorePenroseDrazin
import Mathlib.LinearAlgebra.QuadraticForm.Basic
import Mathlib.LinearAlgebra.Dimension.Finrank

/-!
# Split-octonion `(3, 4)` norm orbits and null-ray index-2 nilpotency

This module formalizes the `(3, 4)` signature quadratic form `Q34` on the
seven-dimensional imaginary split-octonion space `Imaginary`, the Wigner orbit
trichotomy (`SO(3)`, `E(2)`, `SO(2,1)`) with `RealSplitOctonionAut` and
derivation-flow invariance, the stratum-by-stratum orthogonal-complement
signatures (`(2, 4)` with almost-complex `J^2 = -I`, `(3, 3)` with
para-complex `K^2 = +I` and `SL(3, ℝ)` Peirce bridge, and isotropic null self-orthogonality),
and exact Drazin index-2 nilpotency for nonzero null rays.
-/

noncomputable section

namespace InfoGeometry.Lie.SplitOctonionNormOrbits

open InfoGeometry.Algebra.Zorn
open InfoGeometry.Algebra.Zorn.KingdonCanonicalBridge hiding CanonicalZorn
open InfoGeometry.Algebra.Zorn.CanonicalVectorMatrixBridge hiding mul_zero zero_mul
open InfoGeometry.Algebra.Zorn.G2TrifactorSU3
open InfoGeometry.Canonical
open InfoGeometry.Canonical.Drazin
open InfoGeometry.Canonical.MoorePenroseDrazin
open InfoGeometry.Lie.SplitOctonionImaginaryAction
open InfoGeometry.Lie.SplitOctonionImaginaryTensor
open InfoGeometry.Lie.SplitOctonionImaginaryThreeForm hiding imaginaryCross
open InfoGeometry.Lie.SplitOctonionNullPlaneCovariance
open InfoGeometry.Lie.SplitOctonionQuaternionZornCoordinates
open InfoGeometry.Lie.CanonicalZornDerivation
open InfoGeometry.Lie.CanonicalZornDerivationRealAutBridge
open InfoGeometry.Lie.CanonicalZornPeirceStabilizer
open InfoGeometry.Lie.CanonicalZornPeirceSL3Bridge
open InfoGeometry.Lie.SplitOctonionEllCircularPeirceBasis hiding CanonicalZorn

abbrev CZ := InfoGeometry.Algebra.Zorn.KingdonCanonicalBridge.CanonicalZorn
abbrev Imaginary := SplitOctonionImaginaryAction.Imaginary

/-! ## Section 1: Signature `(3, 4)` Quadratic Form `Q34` on `Imaginary` -/

/-- The native `(3, 4)`-signature quadratic form on imaginary split octonions,
normalized so `Q34 X = detZ X.1` and `X.1 * X.1 = -(Q34 X) • 1`. -/
noncomputable def Q34 : QuadraticForm ℝ Imaginary :=
  (1 / 2 : ℝ) • imaginaryPolarBilin.toQuadraticMap

/-- Associated symmetric bilinear form of `Q34`. -/
noncomputable def Q34Bilin : LinearMap.BilinForm ℝ Imaginary :=
  (1 / 2 : ℝ) • imaginaryPolarBilin

@[simp] theorem Q34_apply_polar (X : Imaginary) :
    Q34 X = (1 / 2 : ℝ) * imaginaryPolar X X := by
  simp [Q34, imaginaryPolarBilin_apply]

@[simp] theorem Q34_eq_neg_leftCliffordQuadratic (X : Imaginary) :
    Q34 X = -leftCliffordQuadratic X := by
  rw [Q34_apply_polar, leftCliffordQuadratic_apply]
  ring

@[simp] theorem Q34_apply (X : Imaginary) :
    Q34 X = InfoGeometry.Algebra.Zorn.ZornMatrix.detZ realCrossProduct3 X.1 := by
  rw [Q34_eq_neg_leftCliffordQuadratic, leftCliffordQuadratic_eq_neg_det, neg_neg]

theorem Q34_coord (X : Imaginary) :
    Q34 X = -X.1.a ^ 2 - InfoGeometry.Canonical.ZornMatrix.dot X.1.x X.1.y := by
  rw [Q34_apply]
  have hb : X.1.b = -X.1.a := by
    have ht : realZornTrace X.1 = 0 := (mem_imaginary_iff X.1).mp X.2
    change X.1.a + X.1.b = 0 at ht
    linarith
  simp only [InfoGeometry.Algebra.Zorn.ZornMatrix.detZ, realCrossProduct3, hb]
  ring

/-- Fundamental quadratic identity for imaginary split octonions in terms of `Q34`. -/
theorem imaginary_sq_eq_neg_Q34 (X : Imaginary) :
    X.1 * X.1 = -(Q34 X) • (1 : InfoGeometry.Algebra.Zorn.ZornMatrix ℝ) := by
  rw [imaginary_sq_eq_leftCliffordQuadratic, Q34_eq_neg_leftCliffordQuadratic, neg_neg]

@[simp] theorem Q34Bilin_apply (X Y : Imaginary) :
    Q34Bilin X Y = (1 / 2 : ℝ) * imaginaryPolar X Y := by
  simp [Q34Bilin, imaginaryPolarBilin_apply]

theorem Q34Bilin_isSymm : Q34Bilin.IsSymm := by
  refine ⟨fun X Y => ?_⟩
  simp only [Q34Bilin_apply]
  unfold imaginaryPolar
  rw [add_comm X.1 Y.1]
  ring

@[simp] theorem Q34_polar_eq_imaginaryPolar (X Y : Imaginary) :
    QuadraticMap.polar Q34 X Y = imaginaryPolar X Y := by
  unfold QuadraticMap.polar imaginaryPolar
  rw [Q34_apply, Q34_apply, Q34_apply]
  rfl

@[simp] theorem Q34Bilin_toQuadraticMap :
    Q34Bilin.toQuadraticMap = Q34 := by
  ext X
  simp [Q34Bilin, Q34]

private theorem Q34_map_add (x y : Imaginary) :
    Q34 (x + y) = Q34 x + Q34 y + QuadraticMap.polar Q34 x y := by
  unfold QuadraticMap.polar
  ring

/-! ### Canonical basis elements inside `Imaginary` -/

/-- Upper off-diagonal chiral basis vector in `Imaginary`. -/
def imU (i : Fin 3) : Imaginary :=
  ⟨InfoGeometry.Canonical.ZornMatrix.chiralUpperBasis i, by
    rw [mem_imaginary_iff]
    change (InfoGeometry.Canonical.ZornMatrix.chiralUpperBasis (R := ℝ) i).a +
      (InfoGeometry.Canonical.ZornMatrix.chiralUpperBasis (R := ℝ) i).b = 0
    simp [InfoGeometry.Canonical.ZornMatrix.chiralUpperBasis]⟩

/-- Lower off-diagonal chiral basis vector in `Imaginary`. -/
def imV (i : Fin 3) : Imaginary :=
  ⟨InfoGeometry.Canonical.ZornMatrix.chiralLowerBasis i, by
    rw [mem_imaginary_iff]
    change (InfoGeometry.Canonical.ZornMatrix.chiralLowerBasis (R := ℝ) i).a +
      (InfoGeometry.Canonical.ZornMatrix.chiralLowerBasis (R := ℝ) i).b = 0
    simp [InfoGeometry.Canonical.ZornMatrix.chiralLowerBasis]⟩

/-- Diagonal traceless basis element `E11 - E22` in `Imaginary`. -/
def imE11SubE22 : Imaginary :=
  ⟨peircePlus - peirceMinus, by
    rw [mem_imaginary_iff]
    change (peircePlus - peirceMinus).a + (peircePlus - peirceMinus).b = 0
    simp [peircePlus, peirceMinus]⟩

@[simp] theorem imU_val (i : Fin 3) :
    (imU i).1 = InfoGeometry.Canonical.ZornMatrix.chiralUpperBasis i := rfl

@[simp] theorem imV_val (i : Fin 3) :
    (imV i).1 = InfoGeometry.Canonical.ZornMatrix.chiralLowerBasis i := rfl

@[simp] theorem imE11SubE22_val :
    imE11SubE22.1 = peircePlus - peirceMinus := rfl

@[simp] theorem imU_canonicalVector (i : Fin 3) :
    canonicalVectorEquiv (imU i).1 = InfoGeometry.Algebra.ZornVectorMatrix.U i := by
  fin_cases i <;> ext <;> simp [imU, InfoGeometry.Canonical.ZornMatrix.chiralUpperBasis,
    InfoGeometry.Algebra.ZornVectorMatrix.U, InfoGeometry.Algebra.ZornVec3.basis,
    Pi.single_apply]

@[simp] theorem imV_canonicalVector (i : Fin 3) :
    canonicalVectorEquiv (imV i).1 = InfoGeometry.Algebra.ZornVectorMatrix.V i := by
  fin_cases i <;> ext <;> simp [imV, InfoGeometry.Canonical.ZornMatrix.chiralLowerBasis,
    InfoGeometry.Algebra.ZornVectorMatrix.V, InfoGeometry.Algebra.ZornVec3.basis,
    Pi.single_apply]

@[simp] theorem imE11SubE22_canonicalVector :
    canonicalVectorEquiv imE11SubE22.1 =
      InfoGeometry.Algebra.ZornVectorMatrix.E11 -
        InfoGeometry.Algebra.ZornVectorMatrix.E22 := by
  ext <;> simp [imE11SubE22, peircePlus, peirceMinus,
    canonicalVectorEquiv,
    ZornMatrix.coordEquiv,
    InfoGeometry.Algebra.ZornVectorMatrix.E11,
    InfoGeometry.Algebra.ZornVectorMatrix.E22,
    SubNegMonoid.sub',
    HSub.hSub, Sub.sub, InfoGeometry.Algebra.ZornVectorMatrix.sub,
    InfoGeometry.Algebra.ZornVectorMatrix.add,
    InfoGeometry.Algebra.ZornVectorMatrix.neg] <;> norm_num

/-- Explicit `Q34`-orthogonal basis vectors of `Imaginary`:
`U i - V i` (`i = 0,1,2`) with `Q34 = +1`, followed by `E11 - E22` and
`U i + V i` (`i = 0,1,2`) with `Q34 = -1`. -/
def q34BasisVec (k : Fin 7) : Imaginary :=
  match k with
  | 0 => imU 0 - imV 0
  | 1 => imU 1 - imV 1
  | 2 => imU 2 - imV 2
  | 3 => imE11SubE22
  | 4 => imU 0 + imV 0
  | 5 => imU 1 + imV 1
  | 6 => imU 2 + imV 2

/-- Signature signs `(+1, +1, +1, -1, -1, -1, -1)` matching `q34BasisVec`. -/
def q34SignatureSign (k : Fin 7) : ℝ :=
  if k.1 < 3 then 1 else -1

@[simp] theorem q34BasisVec_Q34 (k : Fin 7) :
    Q34 (q34BasisVec k) = q34SignatureSign k := by
  fin_cases k <;>
    simp [q34BasisVec, q34SignatureSign, Q34_apply, imaginaryPolar,
      InfoGeometry.Algebra.Zorn.ZornMatrix.detZ,
      realCrossProduct3, imU, imV, imE11SubE22, peircePlus, peirceMinus,
      InfoGeometry.Canonical.ZornMatrix.chiralUpperBasis,
      InfoGeometry.Canonical.ZornMatrix.chiralLowerBasis,
      InfoGeometry.Canonical.ZornMatrix.dot, Pi.single_apply] <;>
    norm_num

theorem q34BasisVec_orthogonal {i j : Fin 7} (hij : i ≠ j) :
    imaginaryPolar (q34BasisVec i) (q34BasisVec j) = 0 := by
  fin_cases i <;> fin_cases j
  all_goals try exact absurd rfl hij
  all_goals
    simp [imaginaryPolar, q34BasisVec, InfoGeometry.Algebra.Zorn.ZornMatrix.detZ, realCrossProduct3,
      imU, imV, imE11SubE22, peircePlus, peirceMinus,
      InfoGeometry.Canonical.ZornMatrix.chiralUpperBasis,
      InfoGeometry.Canonical.ZornMatrix.chiralLowerBasis,
      InfoGeometry.Canonical.ZornMatrix.dot, Pi.single_apply] <;>
    norm_num

@[simp] theorem imaginaryPolarBilin_q34BasisVec_of_ne {i j : Fin 7} (hij : i ≠ j) :
    imaginaryPolarBilin (q34BasisVec i) (q34BasisVec j) = 0 := by
  rw [imaginaryPolarBilin_apply]
  exact q34BasisVec_orthogonal hij

@[simp] theorem imaginaryPolarBilin_q34BasisVec_self (k : Fin 7) :
    imaginaryPolarBilin (q34BasisVec k) (q34BasisVec k) = 2 * q34SignatureSign k := by
  rw [imaginaryPolarBilin_apply]
  have hq : Q34 (q34BasisVec k) = (1 / 2 : ℝ) * imaginaryPolar (q34BasisVec k) (q34BasisVec k) :=
    Q34_apply_polar (q34BasisVec k)
  rw [q34BasisVec_Q34] at hq
  linarith

theorem q34BasisVec_linearIndependent : LinearIndependent ℝ q34BasisVec := by
  rw [Fintype.linearIndependent_iff]
  intro c hc k
  have hpolar := congrArg (fun X : Imaginary => imaginaryPolarBilin X (q34BasisVec k)) hc
  simp only [map_sum, LinearMap.sum_apply, map_smul, LinearMap.smul_apply,
    map_zero, LinearMap.zero_apply, smul_eq_mul] at hpolar
  have hterm : ∑ i : Fin 7, c i * imaginaryPolarBilin (q34BasisVec i) (q34BasisVec k) =
      c k * (2 * q34SignatureSign k) := by
    rw [Finset.sum_eq_single k]
    · rw [imaginaryPolarBilin_q34BasisVec_self]
    · intro i _ hik
      rw [imaginaryPolarBilin_q34BasisVec_of_ne hik]
      simp
    · intro hk
      exact False.elim (hk (Finset.mem_univ k))
  rw [hterm] at hpolar
  have hsign : 2 * q34SignatureSign k ≠ 0 := by
    fin_cases k <;> norm_num [q34SignatureSign]
  exact (mul_eq_zero.mp hpolar).resolve_right hsign

/-- Explicit `Q34`-orthogonal basis of `Imaginary` exhibiting signature `(3, 4)`. -/
noncomputable def q34Basis : Module.Basis (Fin 7) ℝ Imaginary :=
  basisOfLinearIndependentOfCardEqFinrank q34BasisVec_linearIndependent
    (by simp [finrank_imaginary])

@[simp] theorem q34Basis_apply (k : Fin 7) :
    q34Basis k = q34BasisVec k := by
  simp [q34Basis]

/-- Exact diagonalization of `Q34` in `q34Basis`. -/
theorem Q34_basis_combination (c : Fin 7 → ℝ) :
    Q34 (∑ k : Fin 7, c k • q34Basis k) =
      ∑ k : Fin 7, q34SignatureSign k * c k ^ 2 := by
  have hfun : ∀ S : Finset (Fin 7),
      Q34 (∑ k ∈ S, c k • q34Basis k) =
        ∑ k ∈ S, q34SignatureSign k * c k ^ 2 := by
    intro S
    induction S using Finset.induction_on with
    | empty =>
      simp [Q34_apply, imaginaryPolar, InfoGeometry.Algebra.Zorn.ZornMatrix.detZ,
        realCrossProduct3, InfoGeometry.Canonical.ZornMatrix.dot]
    | @insert k S hk ih =>
      rw [Finset.sum_insert hk, Finset.sum_insert hk]
      have hadd : Q34 (c k • q34Basis k + ∑ j ∈ S, c j • q34Basis j) =
          Q34 (c k • q34Basis k) + Q34 (∑ j ∈ S, c j • q34Basis j) +
            QuadraticMap.polar Q34 (c k • q34Basis k) (∑ j ∈ S, c j • q34Basis j) := by
        unfold QuadraticMap.polar
        ring
      have hpolar : QuadraticMap.polar Q34 (c k • q34Basis k) (∑ j ∈ S, c j • q34Basis j) = 0 := by
        rw [Q34_polar_eq_imaginaryPolar, ← imaginaryPolarBilin_apply]
        simp only [map_smul, map_sum, LinearMap.smul_apply, LinearMap.sum_apply, smul_eq_mul]
        apply Finset.sum_eq_zero
        intro j hj
        have hne : k ≠ j := fun h => hk (h ▸ hj)
        rw [q34Basis_apply, q34Basis_apply, imaginaryPolarBilin_q34BasisVec_of_ne hne]
        ring
      rw [hpolar, add_zero] at hadd
      rw [hadd, ih, QuadraticMap.map_smul, smul_eq_mul, q34Basis_apply, q34BasisVec_Q34]
      ring
  exact hfun Finset.univ

/-- Explicit expanded `(3, 4)` signature formula for `Q34`. -/
theorem Q34_signature_expansion (c : Fin 7 → ℝ) :
    Q34 (∑ k : Fin 7, c k • q34Basis k) =
      c 0 ^ 2 + c 1 ^ 2 + c 2 ^ 2 -
        c 3 ^ 2 - c 4 ^ 2 - c 5 ^ 2 - c 6 ^ 2 := by
  rw [Q34_basis_combination]
  simp [Fin.sum_univ_seven, q34SignatureSign]
  ring

/-- `Q34` is nondegenerate (via `imaginaryPolarBilin`). -/
theorem imaginaryPolarBilin_nondegenerate {X : Imaginary}
    (h : ∀ Y : Imaginary, imaginaryPolarBilin X Y = 0) : X = 0 := by
  have hrepr : X = ∑ k : Fin 7, q34Basis.repr X k • q34Basis k :=
    (q34Basis.sum_repr X).symm
  have hcoeff : ∀ k : Fin 7, q34Basis.repr X k = 0 := by
    intro k
    have hk := h (q34Basis k)
    rw [hrepr] at hk
    simp only [map_sum, LinearMap.sum_apply, map_smul, LinearMap.smul_apply,
      smul_eq_mul, q34Basis_apply] at hk
    have hterm : ∑ i : Fin 7, q34Basis.repr X i *
        imaginaryPolarBilin (q34BasisVec i) (q34BasisVec k) =
        q34Basis.repr X k * (2 * q34SignatureSign k) := by
      rw [Finset.sum_eq_single k]
      · rw [imaginaryPolarBilin_q34BasisVec_self]
      · intro i _ hik
        rw [imaginaryPolarBilin_q34BasisVec_of_ne hik]
        simp
      · intro hkmem
        exact False.elim (hkmem (Finset.mem_univ k))
    rw [hterm] at hk
    have hsign : 2 * q34SignatureSign k ≠ 0 := by
      fin_cases k <;> norm_num [q34SignatureSign]
    exact (mul_eq_zero.mp hk).resolve_right hsign
  rw [hrepr]
  apply Finset.sum_eq_zero
  intro k _
  rw [hcoeff k, zero_smul]

/-! ### Coordinate-free Signature Predicate and Sylvester Uniqueness -/

/-- A subspace `W` has signature `(p, q)` for `Q` if `W` splits orthogonally into
a `p`-dimensional positive-definite subspace and a `q`-dimensional negative-definite subspace. -/
def HasSignature {V : Type*} [AddCommGroup V] [Module ℝ V]
    (Q : QuadraticForm ℝ V) (W : Submodule ℝ V) (p q : ℕ) : Prop :=
  ∃ P N : Submodule ℝ V,
    P ≤ W ∧ N ≤ W ∧
    P ⊔ N = W ∧ Disjoint P N ∧
    (∀ x ∈ P, ∀ y ∈ N, QuadraticMap.polar Q x y = 0) ∧
    Module.finrank ℝ P = p ∧ Module.finrank ℝ N = q ∧
    (∀ x ∈ P, x ≠ 0 → 0 < Q x) ∧
    (∀ x ∈ N, x ≠ 0 → Q x < 0)

/-- Sylvester's law of inertia for `HasSignature` on finite-dimensional subspaces. -/
theorem HasSignature.unique {V : Type*} [AddCommGroup V] [Module ℝ V]
    [FiniteDimensional ℝ V]
    {Q : QuadraticForm ℝ V} {W : Submodule ℝ V} {p₁ q₁ p₂ q₂ : ℕ}
    (h₁ : HasSignature Q W p₁ q₁) (h₂ : HasSignature Q W p₂ q₂) :
    p₁ = p₂ ∧ q₁ = q₂ := by
  rcases h₁ with ⟨P₁, N₁, hP₁W, hN₁W, hsup₁, hdisj₁, _, hp₁, hq₁, hpos₁, hneg₁⟩
  rcases h₂ with ⟨P₂, N₂, hP₂W, hN₂W, hsup₂, hdisj₂, _, hp₂, hq₂, hpos₂, hneg₂⟩
  have hdisj_12 : Disjoint P₁ N₂ := by
    rw [Submodule.disjoint_def]
    intro x hxP hxN
    by_contra hx0
    have hgt := hpos₁ x hxP hx0
    have hlt := hneg₂ x hxN hx0
    linarith
  have hdisj_21 : Disjoint P₂ N₁ := by
    rw [Submodule.disjoint_def]
    intro x hxP hxN
    by_contra hx0
    have hgt := hpos₂ x hxP hx0
    have hlt := hneg₁ x hxN hx0
    linarith
  have hdim₁ : p₁ + q₁ = Module.finrank ℝ W := by
    rw [← hp₁, ← hq₁]
    have h := Submodule.finrank_sup_add_finrank_inf_eq P₁ N₁
    rw [hsup₁, hdisj₁.eq_bot, finrank_bot, add_zero] at h
    exact h.symm
  have hdim₂ : p₂ + q₂ = Module.finrank ℝ W := by
    rw [← hp₂, ← hq₂]
    have h := Submodule.finrank_sup_add_finrank_inf_eq P₂ N₂
    rw [hsup₂, hdisj₂.eq_bot, finrank_bot, add_zero] at h
    exact h.symm
  have hle₁ : p₁ + q₂ ≤ Module.finrank ℝ W := by
    rw [← hp₁, ← hq₂]
    have h := Submodule.finrank_sup_add_finrank_inf_eq P₁ N₂
    rw [hdisj_12.eq_bot, finrank_bot, add_zero] at h
    rw [← h]
    exact Submodule.finrank_mono (sup_le hP₁W hN₂W)
  have hle₂ : p₂ + q₁ ≤ Module.finrank ℝ W := by
    rw [← hp₂, ← hq₁]
    have h := Submodule.finrank_sup_add_finrank_inf_eq P₂ N₁
    rw [hdisj_21.eq_bot, finrank_bot, add_zero] at h
    rw [← h]
    exact Submodule.finrank_mono (sup_le hP₂W hN₁W)
  omega

/-- The canonical 3D positive-definite subspace of `Imaginary`. -/
def posSubspace3 : Submodule ℝ Imaginary :=
  Submodule.span ℝ ({q34Basis 0, q34Basis 1, q34Basis 2} : Set Imaginary)

/-- The canonical 4D negative-definite subspace of `Imaginary`. -/
def negSubspace4 : Submodule ℝ Imaginary :=
  Submodule.span ℝ ({q34Basis 3, q34Basis 4, q34Basis 5, q34Basis 6} : Set Imaginary)

private theorem mem_posSubspace3_iff (X : Imaginary) :
    X ∈ posSubspace3 ↔
      q34Basis.repr X 3 = 0 ∧ q34Basis.repr X 4 = 0 ∧
      q34Basis.repr X 5 = 0 ∧ q34Basis.repr X 6 = 0 := by
  constructor
  · intro hX
    unfold posSubspace3 at hX
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hX
    · intro y hy
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hy
      rcases hy with rfl | rfl | rfl <;>
        simp only [Module.Basis.repr_self, Finsupp.single_apply, Fin.reduceEq, ite_false, and_self]
    · simp
    · intro a b _ _ ha hb
      simp [map_add, ha.1, ha.2.1, ha.2.2.1, ha.2.2.2,
        hb.1, hb.2.1, hb.2.2.1, hb.2.2.2]
    · intro r a _ ha
      simp [map_smul, ha.1, ha.2.1, ha.2.2.1, ha.2.2.2]
  · rintro ⟨h3, h4, h5, h6⟩
    have hsum : X = q34Basis.repr X 0 • q34Basis 0 +
        q34Basis.repr X 1 • q34Basis 1 + q34Basis.repr X 2 • q34Basis 2 := by
      calc
        X = ∑ k : Fin 7, q34Basis.repr X k • q34Basis k := (q34Basis.sum_repr X).symm
        _ = q34Basis.repr X 0 • q34Basis 0 + q34Basis.repr X 1 • q34Basis 1 +
            q34Basis.repr X 2 • q34Basis 2 := by
          simp [Fin.sum_univ_seven, h3, h4, h5, h6]
    rw [hsum]
    refine Submodule.add_mem _ (Submodule.add_mem _ ?_ ?_) ?_
    · exact Submodule.smul_mem _ _ (Submodule.subset_span (by simp))
    · exact Submodule.smul_mem _ _ (Submodule.subset_span (by simp))
    · exact Submodule.smul_mem _ _ (Submodule.subset_span (by simp))

private theorem mem_negSubspace4_iff (X : Imaginary) :
    X ∈ negSubspace4 ↔
      q34Basis.repr X 0 = 0 ∧ q34Basis.repr X 1 = 0 ∧ q34Basis.repr X 2 = 0 := by
  constructor
  · intro hX
    unfold negSubspace4 at hX
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hX
    · intro y hy
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hy
      rcases hy with rfl | rfl | rfl | rfl <;>
        simp only [Module.Basis.repr_self, Finsupp.single_apply, Fin.reduceEq, ite_false, and_self]
    · simp
    · intro a b _ _ ha hb
      simp [map_add, ha.1, ha.2.1, ha.2.2, hb.1, hb.2.1, hb.2.2]
    · intro r a _ ha
      simp [map_smul, ha.1, ha.2.1, ha.2.2]
  · rintro ⟨h0, h1, h2⟩
    have hsum : X = q34Basis.repr X 3 • q34Basis 3 +
        q34Basis.repr X 4 • q34Basis 4 + q34Basis.repr X 5 • q34Basis 5 +
        q34Basis.repr X 6 • q34Basis 6 := by
      calc
        X = ∑ k : Fin 7, q34Basis.repr X k • q34Basis k := (q34Basis.sum_repr X).symm
        _ = q34Basis.repr X 3 • q34Basis 3 + q34Basis.repr X 4 • q34Basis 4 +
            q34Basis.repr X 5 • q34Basis 5 + q34Basis.repr X 6 • q34Basis 6 := by
          simp [Fin.sum_univ_seven, h0, h1, h2]
    rw [hsum]
    refine Submodule.add_mem _ (Submodule.add_mem _ (Submodule.add_mem _ ?_ ?_) ?_) ?_
    · exact Submodule.smul_mem _ _ (Submodule.subset_span (by simp))
    · exact Submodule.smul_mem _ _ (Submodule.subset_span (by simp))
    · exact Submodule.smul_mem _ _ (Submodule.subset_span (by simp))
    · exact Submodule.smul_mem _ _ (Submodule.subset_span (by simp))

theorem posSubspace3_finrank : Module.finrank ℝ posSubspace3 = 3 := by
  let v : Fin 3 → Imaginary := fun i => q34Basis ⟨i.1, by omega⟩
  have hv : LinearIndependent ℝ v :=
    q34Basis.linearIndependent.comp (fun i : Fin 3 => (⟨i.1, by omega⟩ : Fin 7))
      (fun a b h => Fin.ext (by simpa using congrArg Fin.val h))
  have hrange : Set.range v = ({q34Basis 0, q34Basis 1, q34Basis 2} : Set Imaginary) := by
    ext x
    simp only [Set.mem_range, v, Set.mem_insert_iff, Set.mem_singleton_iff]
    constructor
    · rintro ⟨i, rfl⟩
      fin_cases i
      · left; rfl
      · right; left; rfl
      · right; right; rfl
    · rintro (rfl | rfl | rfl)
      · exact ⟨0, rfl⟩
      · exact ⟨1, rfl⟩
      · exact ⟨2, rfl⟩
  unfold posSubspace3
  rw [← hrange, finrank_span_eq_card hv, Fintype.card_fin]

theorem negSubspace4_finrank : Module.finrank ℝ negSubspace4 = 4 := by
  let v : Fin 4 → Imaginary := fun i => q34Basis ⟨i.1 + 3, by omega⟩
  have hv : LinearIndependent ℝ v :=
    q34Basis.linearIndependent.comp (fun i : Fin 4 => (⟨i.1 + 3, by omega⟩ : Fin 7))
      (fun a b h => Fin.ext (by have hv' : a.1 + 3 = b.1 + 3 := congrArg Fin.val h; omega))
  have hrange : Set.range v =
      ({q34Basis 3, q34Basis 4, q34Basis 5, q34Basis 6} : Set Imaginary) := by
    ext x
    simp only [Set.mem_range, Set.mem_insert_iff, Set.mem_singleton_iff]
    constructor
    · rintro ⟨i, rfl⟩
      fin_cases i
      · left; rfl
      · right; left; rfl
      · right; right; left; rfl
      · right; right; right; rfl
    · rintro (rfl | rfl | rfl | rfl)
      · exact ⟨0, rfl⟩
      · exact ⟨1, rfl⟩
      · exact ⟨2, rfl⟩
      · exact ⟨3, rfl⟩
  unfold negSubspace4
  rw [← hrange, finrank_span_eq_card hv, Fintype.card_fin]

theorem posSubspace3_pos_def {X : Imaginary} (hX : X ∈ posSubspace3) (hX0 : X ≠ 0) :
    0 < Q34 X := by
  rw [mem_posSubspace3_iff] at hX
  rcases hX with ⟨h3, h4, h5, h6⟩
  have hrepr : X = ∑ k : Fin 7, q34Basis.repr X k • q34Basis k := (q34Basis.sum_repr X).symm
  have hq : Q34 X = q34Basis.repr X 0 ^ 2 + q34Basis.repr X 1 ^ 2 + q34Basis.repr X 2 ^ 2 := by
    conv_lhs => rw [hrepr]
    rw [Q34_signature_expansion, h3, h4, h5, h6]
    ring
  rw [hq]
  by_contra hle
  push_neg at hle
  have h0 : q34Basis.repr X 0 = 0 := by
    nlinarith [sq_nonneg (q34Basis.repr X 1), sq_nonneg (q34Basis.repr X 2)]
  have h1 : q34Basis.repr X 1 = 0 := by
    nlinarith [sq_nonneg (q34Basis.repr X 0), sq_nonneg (q34Basis.repr X 2)]
  have h2 : q34Basis.repr X 2 = 0 := by
    nlinarith [sq_nonneg (q34Basis.repr X 0), sq_nonneg (q34Basis.repr X 1)]
  apply hX0
  rw [hrepr]
  simp [Fin.sum_univ_seven, h0, h1, h2, h3, h4, h5, h6]

theorem negSubspace4_neg_def {X : Imaginary} (hX : X ∈ negSubspace4) (hX0 : X ≠ 0) :
    Q34 X < 0 := by
  rw [mem_negSubspace4_iff] at hX
  rcases hX with ⟨h0, h1, h2⟩
  have hrepr : X = ∑ k : Fin 7, q34Basis.repr X k • q34Basis k := (q34Basis.sum_repr X).symm
  have hq : Q34 X = -(q34Basis.repr X 3 ^ 2 + q34Basis.repr X 4 ^ 2 +
      q34Basis.repr X 5 ^ 2 + q34Basis.repr X 6 ^ 2) := by
    conv_lhs => rw [hrepr]
    rw [Q34_signature_expansion, h0, h1, h2]
    ring
  rw [hq]
  by_contra hle
  push_neg at hle
  have h3 : q34Basis.repr X 3 = 0 := by
    nlinarith [sq_nonneg (q34Basis.repr X 4), sq_nonneg (q34Basis.repr X 5), sq_nonneg (q34Basis.repr X 6)]
  have h4 : q34Basis.repr X 4 = 0 := by
    nlinarith [sq_nonneg (q34Basis.repr X 3), sq_nonneg (q34Basis.repr X 5), sq_nonneg (q34Basis.repr X 6)]
  have h5 : q34Basis.repr X 5 = 0 := by
    nlinarith [sq_nonneg (q34Basis.repr X 3), sq_nonneg (q34Basis.repr X 4), sq_nonneg (q34Basis.repr X 6)]
  have h6 : q34Basis.repr X 6 = 0 := by
    nlinarith [sq_nonneg (q34Basis.repr X 3), sq_nonneg (q34Basis.repr X 4), sq_nonneg (q34Basis.repr X 5)]
  apply hX0
  rw [hrepr]
  simp [Fin.sum_univ_seven, h0, h1, h2, h3, h4, h5, h6]

theorem posSubspace3_ortho_negSubspace4 {X Y : Imaginary}
    (hX : X ∈ posSubspace3) (hY : Y ∈ negSubspace4) :
    QuadraticMap.polar Q34 X Y = 0 := by
  rw [Q34_polar_eq_imaginaryPolar, ← imaginaryPolarBilin_apply]
  rw [mem_posSubspace3_iff] at hX
  rw [mem_negSubspace4_iff] at hY
  rcases hX with ⟨hx3, hx4, hx5, hx6⟩
  rcases hY with ⟨hy0, hy1, hy2⟩
  have hXrepr : X = ∑ i : Fin 7, q34Basis.repr X i • q34Basis i := (q34Basis.sum_repr X).symm
  have hYrepr : Y = ∑ j : Fin 7, q34Basis.repr Y j • q34Basis j := (q34Basis.sum_repr Y).symm
  rw [hXrepr, hYrepr]
  simp only [map_sum, LinearMap.sum_apply, map_smul, LinearMap.smul_apply, smul_eq_mul]
  apply Finset.sum_eq_zero
  intro i _
  fin_cases i
  · change q34Basis.repr Y 0 * _ = 0; rw [hy0, zero_mul]
  · change q34Basis.repr Y 1 * _ = 0; rw [hy1, zero_mul]
  · change q34Basis.repr Y 2 * _ = 0; rw [hy2, zero_mul]
  all_goals
    refine mul_eq_zero_of_right _ (Finset.sum_eq_zero fun j _ => ?_)
    fin_cases j
    · dsimp only; rw [q34Basis_apply, q34Basis_apply, imaginaryPolarBilin_q34BasisVec_of_ne (by decide), mul_zero]
    · dsimp only; rw [q34Basis_apply, q34Basis_apply, imaginaryPolarBilin_q34BasisVec_of_ne (by decide), mul_zero]
    · dsimp only; rw [q34Basis_apply, q34Basis_apply, imaginaryPolarBilin_q34BasisVec_of_ne (by decide), mul_zero]
    · change q34Basis.repr X 3 * _ = 0; rw [hx3, zero_mul]
    · change q34Basis.repr X 4 * _ = 0; rw [hx4, zero_mul]
    · change q34Basis.repr X 5 * _ = 0; rw [hx5, zero_mul]
    · change q34Basis.repr X 6 * _ = 0; rw [hx6, zero_mul]

theorem posSubspace3_isCompl_negSubspace4 : IsCompl posSubspace3 negSubspace4 := by
  constructor
  · rw [Submodule.disjoint_def]
    intro X hP hN
    by_contra hX0
    have hgt := posSubspace3_pos_def hP hX0
    have hlt := negSubspace4_neg_def hN hX0
    linarith
  · rw [codisjoint_iff]
    letI : FiniteDimensional ℝ Imaginary :=
      FiniteDimensional.of_finrank_eq_succ finrank_imaginary
    apply Submodule.eq_top_of_finrank_eq
    have hdisj : Disjoint posSubspace3 negSubspace4 := by
      rw [Submodule.disjoint_def]
      intro X hP hN
      by_contra hX0
      linarith [posSubspace3_pos_def hP hX0, negSubspace4_neg_def hN hX0]
    have h := Submodule.finrank_sup_add_finrank_inf_eq posSubspace3 negSubspace4
    rw [hdisj.eq_bot, finrank_bot, add_zero, posSubspace3_finrank, negSubspace4_finrank] at h
    rw [h, finrank_imaginary]

/-- Exact `(3, 4)` signature of `Q34` on all of `Imaginary`. -/
theorem Q34_hasSignature_3_4 : HasSignature Q34 ⊤ 3 4 := by
  refine ⟨posSubspace3, negSubspace4, le_top, le_top,
    posSubspace3_isCompl_negSubspace4.sup_eq_top,
    posSubspace3_isCompl_negSubspace4.disjoint,
    fun x hx y hy => posSubspace3_ortho_negSubspace4 hx hy,
    posSubspace3_finrank, negSubspace4_finrank,
    fun x hx hx0 => posSubspace3_pos_def hx hx0,
    fun x hx hx0 => negSubspace4_neg_def hx hx0⟩

/-! ### Compatibility with `cartesianZornLinearEquiv` -/

/-- Embedding of `(q, (r₀, r)) ∈ ℝ³ × ℝ × ℝ³` into `Imaginary` via `cartesianZornLinearEquiv`
at `q₀ = 0`. -/
def imaginaryOfCartesian (q : Vec3) (r₀ : ℝ) (r : Vec3) : Imaginary :=
  ⟨cartesianZornLinearEquiv ((0, q), (r₀, r)), by
    rw [mem_imaginary_iff]
    change (0 + r₀) + (0 - r₀) = 0
    ring⟩

@[simp] theorem imaginaryOfCartesian_val (q : Vec3) (r₀ : ℝ) (r : Vec3) :
    (imaginaryOfCartesian q r₀ r).1 = cartesianZornLinearEquiv ((0, q), (r₀, r)) := rfl

/-- Linear equivalence `(Vec3 × ℝ × Vec3) ≃ₗ[ℝ] Imaginary` induced by `cartesianZornLinearEquiv`. -/
noncomputable def imaginaryCartesianEquiv : (Vec3 × ℝ × Vec3) ≃ₗ[ℝ] Imaginary where
  toFun qr := imaginaryOfCartesian qr.1 qr.2.1 qr.2.2
  invFun X :=
    ((cartesianZornLinearEquiv.symm X.1).1.2,
      (cartesianZornLinearEquiv.symm X.1).2.1,
      (cartesianZornLinearEquiv.symm X.1).2.2)
  left_inv qr := by
    rcases qr with ⟨q, r₀, r⟩
    simp only [imaginaryOfCartesian, LinearEquiv.symm_apply_apply]
  right_inv X := by
    apply Subtype.ext
    have htrace : realZornTrace X.1 = 0 := (mem_imaginary_iff X.1).mp X.2
    have hq0 : (cartesianZornLinearEquiv.symm X.1).1.1 = 0 := by
      change (X.1.a + X.1.b) / 2 = 0
      change X.1.a + X.1.b = 0 at htrace
      linarith
    calc
      (imaginaryOfCartesian (cartesianZornLinearEquiv.symm X.1).1.2
          (cartesianZornLinearEquiv.symm X.1).2.1
          (cartesianZornLinearEquiv.symm X.1).2.2).1 =
          cartesianZornLinearEquiv
            ((0, (cartesianZornLinearEquiv.symm X.1).1.2),
              ((cartesianZornLinearEquiv.symm X.1).2.1,
                (cartesianZornLinearEquiv.symm X.1).2.2)) := rfl
      _ = cartesianZornLinearEquiv (cartesianZornLinearEquiv.symm X.1) := by
          congr 2
          ext
          · exact hq0.symm
          · rfl
      _ = X.1 := cartesianZornLinearEquiv.apply_symm_apply X.1
  map_add' x y := by
    apply Subtype.ext
    change cartesianZornLinearEquiv ((0, x.1 + y.1), (x.2.1 + y.2.1, x.2.2 + y.2.2)) =
      cartesianZornLinearEquiv ((0, x.1), (x.2.1, x.2.2)) +
      cartesianZornLinearEquiv ((0, y.1), (y.2.1, y.2.2))
    rw [← map_add]
    congr 1
    ext <;> simp
  map_smul' c x := by
    apply Subtype.ext
    change cartesianZornLinearEquiv ((0, c • x.1), (c * x.2.1, c • x.2.2)) =
      c • cartesianZornLinearEquiv ((0, x.1), (x.2.1, x.2.2))
    rw [← map_smul]
    congr 1
    ext <;> simp

/-- Exact `cartesianZornLinearEquiv` compatibility: `Q34` restricts to `‖q‖² - (r₀² + ‖r‖²)`. -/
theorem Q34_cartesianZorn (q : Vec3) (r₀ : ℝ) (r : Vec3) :
    Q34 (imaginaryOfCartesian q r₀ r) =
      InfoGeometry.Canonical.ZornMatrix.dot q q -
        (r₀ ^ 2 + InfoGeometry.Canonical.ZornMatrix.dot r r) := by
  rw [Q34_apply, imaginaryOfCartesian_val, detZ_cartesianZornLinearEquiv]
  simp [quaternionNorm]

/-! ## Section 2: Wigner Orbit Trichotomy & Canonical Representatives -/

/-- The three nonzero Wigner little-group orbit sectors on `Imaginary`. -/
inductive WignerOrbitSector
  | massiveSO3
  | masslessE2
  | tachyonicSO21
  deriving DecidableEq, Repr

/-- Orbit sector classification on `Imaginary` by the sign of `Q34`. -/
noncomputable def classifyOrbit (v : Imaginary) : WignerOrbitSector :=
  if 0 < Q34 v then .massiveSO3
  else if Q34 v < 0 then .tachyonicSO21
  else .masslessE2

@[simp] theorem classifyOrbit_eq_massiveSO3_iff (v : Imaginary) :
    classifyOrbit v = .massiveSO3 ↔ 0 < Q34 v := by
  unfold classifyOrbit
  by_cases h1 : 0 < Q34 v
  · rw [if_pos h1]; exact iff_of_true rfl h1
  · rw [if_neg h1]
    by_cases h2 : Q34 v < 0
    · rw [if_pos h2]; exact iff_of_false (by decide) h1
    · rw [if_neg h2]; exact iff_of_false (by decide) h1

@[simp] theorem classifyOrbit_eq_tachyonicSO21_iff (v : Imaginary) :
    classifyOrbit v = .tachyonicSO21 ↔ Q34 v < 0 := by
  unfold classifyOrbit
  by_cases h1 : 0 < Q34 v
  · rw [if_pos h1]; exact iff_of_false (by decide) (not_lt.mpr h1.le)
  · rw [if_neg h1]
    by_cases h2 : Q34 v < 0
    · rw [if_pos h2]; exact iff_of_true rfl h2
    · rw [if_neg h2]; exact iff_of_false (by decide) h2

@[simp] theorem classifyOrbit_eq_masslessE2_iff (v : Imaginary) :
    classifyOrbit v = .masslessE2 ↔ Q34 v = 0 := by
  unfold classifyOrbit
  by_cases h1 : 0 < Q34 v
  · rw [if_pos h1]; exact iff_of_false (by decide) h1.ne'
  · rw [if_neg h1]
    by_cases h2 : Q34 v < 0
    · rw [if_pos h2]; exact iff_of_false (by decide) h2.ne
    · rw [if_neg h2]; exact iff_of_true rfl (le_antisymm (not_lt.mp h1) (not_lt.mp h2))

/-- Orbit trichotomy and mutual exclusivity for nonzero imaginary split octonions. -/
theorem orbit_trichotomy (v : Imaginary) (hv : v ≠ 0) :
    (0 < Q34 v ∧ classifyOrbit v = .massiveSO3) ∨
    (Q34 v = 0 ∧ v ≠ 0 ∧ classifyOrbit v = .masslessE2) ∨
    (Q34 v < 0 ∧ classifyOrbit v = .tachyonicSO21) := by
  rcases lt_trichotomy (Q34 v) 0 with hlt | heq | hgt
  · right; right
    exact ⟨hlt, (classifyOrbit_eq_tachyonicSO21_iff v).mpr hlt⟩
  · right; left
    exact ⟨heq, hv, (classifyOrbit_eq_masslessE2_iff v).mpr heq⟩
  · left
    exact ⟨hgt, (classifyOrbit_eq_massiveSO3_iff v).mpr hgt⟩

/-- The three nonzero orbit strata are pairwise disjoint. -/
theorem orbit_strata_mutually_exclusive (v : Imaginary) :
    ¬ (0 < Q34 v ∧ Q34 v < 0) ∧
    ¬ (0 < Q34 v ∧ Q34 v = 0) ∧
    ¬ (Q34 v < 0 ∧ Q34 v = 0) := by
  refine ⟨fun h => ?_, fun h => ?_, fun h => ?_⟩ <;> linarith

/-- Canonical representative `U 0 - V 0` in the massive `SO(3)` (`SU(2,1)`) stratum (`Q34 = +1`). -/
def repMassive : Imaginary := imU 0 - imV 0

/-- Canonical representative `E11 - E22` in the tachyonic `SO(2,1)` (`SL(3,ℝ)`) stratum (`Q34 = -1`). -/
def repTachyonic : Imaginary := imE11SubE22

/-- Canonical representative `U 0` in the massless `E(2)` null stratum (`Q34 = 0, v ≠ 0`). -/
def repMassless : Imaginary := imU 0

@[simp] theorem Q34_repMassive : Q34 repMassive = 1 := by
  change Q34 (q34BasisVec 0) = 1
  rw [q34BasisVec_Q34]
  simp [q34SignatureSign]

@[simp] theorem Q34_repTachyonic : Q34 repTachyonic = -1 := by
  change Q34 (q34BasisVec 3) = -1
  rw [q34BasisVec_Q34]
  simp [q34SignatureSign]

@[simp] theorem Q34_repMassless : Q34 repMassless = 0 := by
  rw [Q34_apply]
  simp only [repMassless, InfoGeometry.Algebra.Zorn.ZornMatrix.detZ, realCrossProduct3, imU,
    InfoGeometry.Canonical.ZornMatrix.chiralUpperBasis,
    InfoGeometry.Canonical.ZornMatrix.dot, Pi.zero_apply, mul_zero, zero_mul, add_zero, sub_zero]

theorem repMassive_ne_zero : repMassive ≠ 0 := by
  intro h
  have hq := congrArg Q34 h
  rw [Q34_repMassive, map_zero] at hq
  norm_num at hq

theorem repTachyonic_ne_zero : repTachyonic ≠ 0 := by
  intro h
  have hq := congrArg Q34 h
  rw [Q34_repTachyonic, map_zero] at hq
  norm_num at hq

theorem repMassless_ne_zero : repMassless ≠ 0 := by
  intro h
  have hx := congrArg (fun X : Imaginary => X.1.x 0) h
  simp [repMassless, imU, InfoGeometry.Canonical.ZornMatrix.chiralUpperBasis,
    Pi.single_apply] at hx

@[simp] theorem classifyOrbit_repMassive : classifyOrbit repMassive = .massiveSO3 := by
  rw [classifyOrbit_eq_massiveSO3_iff, Q34_repMassive]
  norm_num

@[simp] theorem classifyOrbit_repTachyonic : classifyOrbit repTachyonic = .tachyonicSO21 := by
  rw [classifyOrbit_eq_tachyonicSO21_iff, Q34_repTachyonic]
  norm_num

@[simp] theorem classifyOrbit_repMassless : classifyOrbit repMassless = .masslessE2 := by
  rw [classifyOrbit_eq_masslessE2_iff, Q34_repMassless]

/-! ## Section 3: `MulAction RealSplitOctonionAut Imaginary` & Flow Invariance -/

/-- Explicit group isomorphism between `RealSplitOctonionAut` and `realZornCompositionAut`. -/
noncomputable def realSplitAutEquivCompositionAut :
    RealSplitOctonionAut ≃* realZornCompositionAut where
  toFun φ := ⟨(φ : SplitOctonionAutCandidate ℝ), by
    intro X Y
    exact φ.2.2 X Y⟩
  invFun ψ := ⟨(ψ : CanonicalLinearAut),
    realZornCompositionAut_fix_one ψ,
    fun X Y => ψ.2 X Y⟩
  left_inv φ := Subtype.ext rfl
  right_inv ψ := Subtype.ext rfl
  map_mul' φ ψ := Subtype.ext rfl

@[simp] theorem realSplitAutEquivCompositionAut_apply_coe
    (φ : RealSplitOctonionAut) :
    ((realSplitAutEquivCompositionAut φ : realZornCompositionAut) : CanonicalLinearAut) =
      (φ : SplitOctonionAutCandidate ℝ) := rfl

/-- Every `RealSplitOctonionAut` preserves the intrinsic scalar trace. -/
@[simp] theorem realSplitAut_preserves_trace
    (φ : RealSplitOctonionAut) (X : CZ) :
    realZornTrace ((φ : SplitOctonionAutCandidate ℝ) X) = realZornTrace X :=
  realZornCompositionAut_preserves_trace (realSplitAutEquivCompositionAut φ) X

/-- Restriction of a `RealSplitOctonionAut` to a linear automorphism of `Imaginary`. -/
noncomputable def realSplitAutImaginaryEquiv
    (φ : RealSplitOctonionAut) : Imaginary ≃ₗ[ℝ] Imaginary :=
  imaginaryAut (realSplitAutEquivCompositionAut φ)

@[simp] theorem realSplitAutImaginaryEquiv_val
    (φ : RealSplitOctonionAut) (X : Imaginary) :
    (realSplitAutImaginaryEquiv φ X).1 = (φ : SplitOctonionAutCandidate ℝ) X.1 := rfl

instance : SMul RealSplitOctonionAut Imaginary where
  smul φ X := realSplitAutImaginaryEquiv φ X

instance : MulAction RealSplitOctonionAut Imaginary where
  one_smul X := by
    apply Subtype.ext
    rfl
  mul_smul φ ψ X := by
    apply Subtype.ext
    rfl

@[simp] theorem realSplitAut_smul_val (φ : RealSplitOctonionAut) (X : Imaginary) :
    (φ • X).1 = (φ : SplitOctonionAutCandidate ℝ) X.1 := rfl

/-- `Q34` is invariant under every `RealSplitOctonionAut`. -/
@[simp] theorem Q34_smul (φ : RealSplitOctonionAut) (v : Imaginary) :
    Q34 (φ • v) = Q34 v := by
  rw [Q34_apply, Q34_apply, realSplitAut_smul_val]
  exact RealSplitOctonionAut.preserves_detZ φ v.1

/-- `classifyOrbit` is invariant under every `RealSplitOctonionAut`. -/
@[simp] theorem classifyOrbit_smul (φ : RealSplitOctonionAut) (v : Imaginary) :
    classifyOrbit (φ • v) = classifyOrbit v := by
  unfold classifyOrbit
  rw [Q34_smul]

/-- `Q34` is invariant under every canonical-derivation exponential flow `zornFlowRealAut D t`. -/
@[simp] theorem Q34_zornFlowRealAut
    (D : canonicalZornDerivations) (t : ℝ) (v : Imaginary) :
    Q34 (zornFlowRealAut D t • v) = Q34 v :=
  Q34_smul (zornFlowRealAut D t) v

/-- `classifyOrbit` is invariant under every canonical-derivation exponential flow `zornFlowRealAut D t`. -/
@[simp] theorem classifyOrbit_zornFlowRealAut
    (D : canonicalZornDerivations) (t : ℝ) (v : Imaginary) :
    classifyOrbit (zornFlowRealAut D t • v) = classifyOrbit v :=
  classifyOrbit_smul (zornFlowRealAut D t) v

/-- Every Wigner norm stratum (`> 0`, `< 0`, `= 0 ∧ ≠ 0`) is invariant under `zornFlowRealAut D t`. -/
theorem zornFlowRealAut_preserves_strata
    (D : canonicalZornDerivations) (t : ℝ) (v : Imaginary) :
    (0 < Q34 (zornFlowRealAut D t • v) ↔ 0 < Q34 v) ∧
    (Q34 (zornFlowRealAut D t • v) < 0 ↔ Q34 v < 0) ∧
    ((Q34 (zornFlowRealAut D t • v) = 0 ∧ zornFlowRealAut D t • v ≠ 0) ↔
      (Q34 v = 0 ∧ v ≠ 0)) := by
  refine ⟨?_, ?_, ?_⟩
  · rw [Q34_zornFlowRealAut]
  · rw [Q34_zornFlowRealAut]
  · rw [Q34_zornFlowRealAut]
    have hne : zornFlowRealAut D t • v ≠ 0 ↔ v ≠ 0 := by
      constructor
      · intro h hv
        apply h
        rw [hv]
        exact map_zero (realSplitAutImaginaryEquiv (zornFlowRealAut D t))
      · intro hv h
        apply hv
        have h1 := congrArg (fun x : Imaginary => (zornFlowRealAut D t)⁻¹ • x) h
        have h0 : (zornFlowRealAut D t)⁻¹ • (0 : Imaginary) = 0 :=
          map_zero (realSplitAutImaginaryEquiv (zornFlowRealAut D t)⁻¹)
        rw [h0] at h1
        simpa [smul_smul] using h1
    rw [hne]

/-! ## Section 4: Orthogonal Complement Signature & Structure by Stratum -/

/-- The `Q34`-orthogonal complement of `v` inside `Imaginary`. -/
noncomputable def orthoComplement (v : Imaginary) : Submodule ℝ Imaginary :=
  LinearMap.ker (imaginaryPolarBilin v)

@[simp] theorem mem_orthoComplement_iff (v w : Imaginary) :
    w ∈ orthoComplement v ↔ imaginaryPolarBilin v w = 0 := Iff.rfl

theorem mem_orthoComplement_iff_polar_zero (v w : Imaginary) :
    w ∈ orthoComplement v ↔ QuadraticMap.polar Q34 v w = 0 := by
  rw [mem_orthoComplement_iff, imaginaryPolarBilin_apply, Q34_polar_eq_imaginaryPolar]

/-- For every nonzero `v : Imaginary`, `v⊥` has dimension 6. -/
theorem orthoComplement_finrank {v : Imaginary} (hv : v ≠ 0) :
    Module.finrank ℝ (orthoComplement v) = 6 := by
  letI : FiniteDimensional ℝ Imaginary :=
    FiniteDimensional.of_finrank_eq_succ finrank_imaginary
  have hne : imaginaryPolarBilin v ≠ 0 := by
    intro h0
    apply hv
    exact imaginaryPolarBilin_nondegenerate (fun Y => LinearMap.congr_fun h0 Y)
  have hdim := Module.Dual.finrank_ker_add_one_of_ne_zero hne
  rw [finrank_imaginary] at hdim
  change Module.finrank ℝ (orthoComplement v) + 1 = 7 at hdim
  omega

/-- For any non-null `v : Imaginary`, `Imaginary = (ℝ ∙ v) ⊕ v⊥`. -/
theorem orthoComplement_isCompl {v : Imaginary} (hv : Q34 v ≠ 0) :
    IsCompl (ℝ ∙ v) (orthoComplement v) := by
  letI : FiniteDimensional ℝ Imaginary :=
    FiniteDimensional.of_finrank_eq_succ finrank_imaginary
  have hv0 : v ≠ 0 := by
    intro h
    rw [h, map_zero] at hv
    exact hv rfl
  have hdisj : Disjoint (ℝ ∙ v) (orthoComplement v) := by
    rw [Submodule.disjoint_def]
    intro x hx1 hx2
    rcases Submodule.mem_span_singleton.mp hx1 with ⟨c, rfl⟩
    rw [mem_orthoComplement_iff, map_smul, smul_eq_mul,
      imaginaryPolarBilin_apply] at hx2
    have hself : imaginaryPolar v v = 2 * Q34 v := by
      have h := Q34_apply_polar v
      linarith
    rw [hself] at hx2
    have hc : c = 0 := by
      rcases mul_eq_zero.mp hx2 with hc | h2q
      · exact hc
      · exact False.elim (hv (by linarith))
    rw [hc, zero_smul]
  refine ⟨hdisj, codisjoint_iff.mpr ?_⟩
  apply Submodule.eq_top_of_finrank_eq
  have h := Submodule.finrank_sup_add_finrank_inf_eq (ℝ ∙ v) (orthoComplement v)
  rw [hdisj.eq_bot, finrank_bot, add_zero, finrank_span_singleton hv0,
    orthoComplement_finrank hv0] at h
  rw [h, finrank_imaginary]

/-- Left multiplication by `v` maps `v⊥` into itself, giving an endomorphism of `v⊥`. -/
theorem leftMul_mem_orthoComplement {v : Imaginary} {w : Imaginary}
    (hw : w ∈ orthoComplement v) :
    ∃ u : Imaginary, u.1 = v.1 * w.1 ∧ u ∈ orthoComplement v := by
  have hpolar : imaginaryPolar v w = 0 := by
    simpa [mem_orthoComplement_iff, imaginaryPolarBilin_apply] using hw
  have hmul : v.1 * w.1 = (imaginaryCross v w).1 := by
    rw [imaginary_mul_decomposition, hpolar]
    rw [show (-(1 / 2 : ℝ) * 0) = 0 by ring, zero_smul, zero_add]
  refine ⟨imaginaryCross v w, hmul.symm, ?_⟩
  rw [mem_orthoComplement_iff]
  have hsymm := imaginaryPolarBilin_isSymm.eq v (imaginaryCross v w)
  rw [hsymm]
  change imaginaryThreeForm v w v = 0
  rw [imaginaryThreeForm_cyclic, imaginaryThreeForm_cyclic, imaginaryThreeForm_self]

/-- Left multiplication by `v` restricted to `orthoComplement v`. -/
noncomputable def orthoComplementLeftMul (v : Imaginary) :
    Module.End ℝ (orthoComplement v) where
  toFun w :=
    ⟨imaginaryCross v w.1, (leftMul_mem_orthoComplement w.2).elim fun u hu => by
      have hpolar : imaginaryPolar v w.1 = 0 := by
        rw [← imaginaryPolarBilin_apply]
        exact w.2
      have hmul : v.1 * w.1.1 = (imaginaryCross v w.1).1 := by
        rw [imaginary_mul_decomposition, hpolar, show (-(1 / 2 : ℝ) * 0) = 0 by ring,
          zero_smul, zero_add]
      have heq : u = imaginaryCross v w.1 := Subtype.ext (hu.1.trans hmul)
      exact heq ▸ hu.2⟩
  map_add' w₁ w₂ := by
    apply Subtype.ext
    exact SplitOctonionImaginaryTensor.imaginaryCross_add_right v w₁.1 w₂.1
  map_smul' r w := by
    apply Subtype.ext
    exact SplitOctonionImaginaryTensor.imaginaryCross_smul_right r v w.1

@[simp] theorem orthoComplementLeftMul_apply_val (v : Imaginary) (w : orthoComplement v) :
    (orthoComplementLeftMul v w).1.1 = v.1 * w.1.1 := by
  have hpolar : imaginaryPolar v w.1 = 0 := by
    rw [← imaginaryPolarBilin_apply]
    exact w.2
  change (imaginaryCross v w.1).1 = v.1 * w.1.1
  rw [imaginary_mul_decomposition, hpolar, show (-(1 / 2 : ℝ) * 0) = 0 by ring,
    zero_smul, zero_add]

/-- On `v⊥`, `L_v^2 = -(Q34 v) • I`. -/
theorem orthoComplementLeftMul_sq (v : Imaginary) :
    orthoComplementLeftMul v * orthoComplementLeftMul v =
      -(Q34 v) • (1 : Module.End ℝ (orthoComplement v)) := by
  apply LinearMap.ext
  intro w
  apply Subtype.ext
  apply Subtype.ext
  rw [Module.End.mul_apply]
  change (orthoComplementLeftMul v (orthoComplementLeftMul v w)).1.1 =
    (-(Q34 v) • (1 : Module.End ℝ (orthoComplement v)) w).1.1
  rw [orthoComplementLeftMul_apply_val, orthoComplementLeftMul_apply_val,
    imaginary_leftMul_self_apply, imaginary_sq_eq_neg_Q34, smul_mul]
  change (-(Q34 v)) • zMul (1 : CZ) w.1.1 = (-(Q34 v)) • w.1.1
  rw [one_zMul]

/-- Multiplicativity of `Q34` under `L_v` on `v⊥`. -/
theorem Q34_orthoComplementLeftMul (v : Imaginary) (w : orthoComplement v) :
    Q34 (orthoComplementLeftMul v w).1 = Q34 v * Q34 w.1 := by
  rw [Q34_apply, orthoComplementLeftMul_apply_val, Q34_apply, Q34_apply]
  exact realZornCompositionDatum.detZ_mul v.1 w.1

/-! ### Signature `(2, 4)` and almost-complex structure for `Q34 v > 0` -/

private theorem orthoComplement_hasSignature_split_aux
    {v : Imaginary} (hv : 0 < Q34 v) :
    HasSignature Q34 (orthoComplement v) 2 4 := by
  letI : FiniteDimensional ℝ Imaginary :=
    FiniteDimensional.of_finrank_eq_succ finrank_imaginary
  let U := orthoComplement v
  -- Decompose v = vP + vN along posSubspace3 ⊕ negSubspace4
  have hv_mem : v ∈ posSubspace3 ⊔ negSubspace4 := by
    rw [posSubspace3_isCompl_negSubspace4.sup_eq_top]
    trivial
  rcases Submodule.mem_sup.mp hv_mem with ⟨vP, hvP, vN, hvN, hv_eq⟩
  have hpolar_PN : QuadraticMap.polar Q34 vP vN = 0 :=
    posSubspace3_ortho_negSubspace4 hvP hvN
  have hqv_sum : Q34 v = Q34 vP + Q34 vN := by
    rw [← hv_eq]
    have h := Q34_map_add vP vN
    rw [hpolar_PN, add_zero] at h
    exact h
  have hvN_le : Q34 vN ≤ 0 := by
    by_cases h0 : vN = 0
    · rw [h0, map_zero]
    · exact le_of_lt (negSubspace4_neg_def hvN h0)
  have hvP_pos : 0 < Q34 vP := by linarith
  have hvP0 : vP ≠ 0 := by
    intro h0
    rw [h0, map_zero] at hvP_pos
    exact lt_irrefl 0 hvP_pos
  -- P' := posSubspace3 ⊓ U has dimension 2
  let P' : Submodule ℝ Imaginary := posSubspace3 ⊓ U
  have hP'_le_U : P' ≤ U := inf_le_right
  have hP'_le_P : P' ≤ posSubspace3 := inf_le_left
  have hP'_eq_ker : ∀ x : posSubspace3, x.1 ∈ P' ↔ imaginaryPolarBilin vP x.1 = 0 := by
    intro x
    change (x.1 ∈ posSubspace3 ∧ x.1 ∈ U) ↔ _
    simp only [x.2, true_and, U, mem_orthoComplement_iff, ← hv_eq, map_add, LinearMap.add_apply]
    have h0 : imaginaryPolarBilin vN x.1 = 0 := by
      rw [imaginaryPolarBilin_isSymm.eq, imaginaryPolarBilin_apply, ← Q34_polar_eq_imaginaryPolar]
      exact posSubspace3_ortho_negSubspace4 x.2 hvN
    rw [h0, add_zero]
  let fP : posSubspace3 →ₗ[ℝ] ℝ := (imaginaryPolarBilin vP).domRestrict posSubspace3
  have hfP_ne : fP ≠ 0 := by
    intro h0
    have hval := LinearMap.congr_fun h0 ⟨vP, hvP⟩
    change imaginaryPolarBilin vP vP = 0 at hval
    rw [imaginaryPolarBilin_apply] at hval
    have hq := Q34_apply_polar vP
    linarith
  have hP'_equiv : P' ≃ₗ[ℝ] LinearMap.ker fP :=
    { toFun := fun x => ⟨⟨x.1, hP'_le_P x.2⟩, (hP'_eq_ker ⟨x.1, hP'_le_P x.2⟩).mp x.2⟩
      invFun := fun x => ⟨x.1.1, (hP'_eq_ker x.1).mpr x.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have hP'_finrank : Module.finrank ℝ P' = 2 := by
    rw [hP'_equiv.finrank_eq]
    have hdim := Module.Dual.finrank_ker_add_one_of_ne_zero hfP_ne
    rw [posSubspace3_finrank] at hdim
    omega
  have hP'_pos : ∀ x ∈ P', x ≠ 0 → 0 < Q34 x := fun x hx hx0 =>
    posSubspace3_pos_def (hP'_le_P hx) hx0
  -- Construct N' ≤ U of finrank 4 and negative definite
  by_cases hvN0 : vN = 0
  · -- v = vP ∈ posSubspace3, so negSubspace4 ≤ U
    have hN4_le_U : negSubspace4 ≤ U := by
      intro y hy
      rw [mem_orthoComplement_iff, ← hv_eq, hvN0, add_zero, imaginaryPolarBilin_apply,
        ← Q34_polar_eq_imaginaryPolar]
      exact posSubspace3_ortho_negSubspace4 hvP hy
    have hP'_ortho_N4 : ∀ x ∈ P', ∀ y ∈ negSubspace4, QuadraticMap.polar Q34 x y = 0 :=
      fun x hx y hy => posSubspace3_ortho_negSubspace4 (hP'_le_P hx) hy
    have hdisj : Disjoint P' negSubspace4 := by
      rw [Submodule.disjoint_def]
      intro x hxP hxN
      by_contra hx0
      linarith [hP'_pos x hxP hx0, negSubspace4_neg_def hxN hx0]
    have hsup : P' ⊔ negSubspace4 = U := by
      apply Submodule.eq_of_le_of_finrank_eq (sup_le hP'_le_U hN4_le_U)
      have h := Submodule.finrank_sup_add_finrank_inf_eq P' negSubspace4
      rw [hdisj.eq_bot, finrank_bot, add_zero, hP'_finrank, negSubspace4_finrank] at h
      have hv0 : v ≠ 0 := by intro h0; rw [h0, map_zero] at hv; exact lt_irrefl 0 hv
      rw [h, orthoComplement_finrank hv0]
    exact ⟨P', negSubspace4, hP'_le_U, hN4_le_U, hsup, hdisj, hP'_ortho_N4,
      hP'_finrank, negSubspace4_finrank, hP'_pos,
      fun x hx hx0 => negSubspace4_neg_def hx hx0⟩
  · have hvN_neg : Q34 vN < 0 := negSubspace4_neg_def hvN hvN0
    let N₀ : Submodule ℝ Imaginary := negSubspace4 ⊓ U
    have hN₀_le_U : N₀ ≤ U := inf_le_right
    have hN₀_le_N : N₀ ≤ negSubspace4 := inf_le_left
    have hN₀_eq_ker : ∀ y : negSubspace4, y.1 ∈ N₀ ↔ imaginaryPolarBilin vN y.1 = 0 := by
      intro y
      change (y.1 ∈ negSubspace4 ∧ y.1 ∈ U) ↔ _
      simp only [y.2, true_and, U, mem_orthoComplement_iff, ← hv_eq, map_add, LinearMap.add_apply]
      have h0 : imaginaryPolarBilin vP y.1 = 0 := by
        rw [imaginaryPolarBilin_apply, ← Q34_polar_eq_imaginaryPolar]
        exact posSubspace3_ortho_negSubspace4 hvP y.2
      rw [h0, zero_add]
    let fN : negSubspace4 →ₗ[ℝ] ℝ := (imaginaryPolarBilin vN).domRestrict negSubspace4
    have hfN_ne : fN ≠ 0 := by
      intro h0
      have hval := LinearMap.congr_fun h0 ⟨vN, hvN⟩
      change imaginaryPolarBilin vN vN = 0 at hval
      rw [imaginaryPolarBilin_apply] at hval
      have hq := Q34_apply_polar vN
      linarith
    have hN₀_equiv : N₀ ≃ₗ[ℝ] LinearMap.ker fN :=
      { toFun := fun y => ⟨⟨y.1, hN₀_le_N y.2⟩, (hN₀_eq_ker ⟨y.1, hN₀_le_N y.2⟩).mp y.2⟩
        invFun := fun y => ⟨y.1.1, (hN₀_eq_ker y.1).mpr y.2⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl }
    have hN₀_finrank : Module.finrank ℝ N₀ = 3 := by
      rw [hN₀_equiv.finrank_eq]
      have hdim := Module.Dual.finrank_ker_add_one_of_ne_zero hfN_ne
      rw [negSubspace4_finrank] at hdim
      omega
    -- Orthogonal mix vector u := (Q34 vN) • vP - (Q34 vP) • vN
    let u : Imaginary := (Q34 vN) • vP - (Q34 vP) • vN
    have hu_U : u ∈ U := by
      rw [mem_orthoComplement_iff, ← hv_eq]
      have hpol_PP : imaginaryPolarBilin vP vP = 2 * Q34 vP := by
        rw [imaginaryPolarBilin_apply]; have h := Q34_apply_polar vP; linarith
      have hpol_NN : imaginaryPolarBilin vN vN = 2 * Q34 vN := by
        rw [imaginaryPolarBilin_apply]; have h := Q34_apply_polar vN; linarith
      have hpol_PN : imaginaryPolarBilin vP vN = 0 := by
        rw [imaginaryPolarBilin_apply, ← Q34_polar_eq_imaginaryPolar]; exact hpolar_PN
      have hpol_NP : imaginaryPolarBilin vN vP = 0 := by
        rw [imaginaryPolarBilin_isSymm.eq]; exact hpol_PN
      simp only [u, map_add, map_sub, map_smul, LinearMap.add_apply, LinearMap.sub_apply,
        LinearMap.smul_apply, smul_eq_mul, hpol_PP, hpol_NN, hpol_PN, hpol_NP]
      ring
    have hu_Q34 : Q34 u = Q34 vP * Q34 vN * Q34 v := by
      have hadd := Q34_map_add ((Q34 vN) • vP) (-(Q34 vP) • vN)
      have hpol : QuadraticMap.polar Q34 ((Q34 vN) • vP) (-(Q34 vP) • vN) = 0 := by
        rw [Q34_polar_eq_imaginaryPolar, ← imaginaryPolarBilin_apply]
        simp only [map_smul, LinearMap.smul_apply, smul_eq_mul]
        rw [imaginaryPolarBilin_apply, ← Q34_polar_eq_imaginaryPolar, hpolar_PN]
        simp
      rw [hpol, add_zero] at hadd
      have hu_eq : u = (Q34 vN) • vP + (-(Q34 vP)) • vN := by
        simp [u, sub_eq_add_neg, neg_smul]
      rw [hu_eq, hadd, QuadraticMap.map_smul, QuadraticMap.map_smul, smul_eq_mul, smul_eq_mul, hqv_sum]
      ring
    have hu_neg : Q34 u < 0 := by
      rw [hu_Q34]
      have h1 : Q34 vP * Q34 vN < 0 := mul_neg_of_pos_of_neg hvP_pos hvN_neg
      exact mul_neg_of_neg_of_pos h1 hv
    have hu_ortho_N₀ : ∀ y ∈ N₀, QuadraticMap.polar Q34 y u = 0 := by
      intro y hy
      rw [Q34_polar_eq_imaginaryPolar, ← imaginaryPolarBilin_apply]
      have hyP : imaginaryPolarBilin y vP = 0 := by
        rw [imaginaryPolarBilin_apply, ← Q34_polar_eq_imaginaryPolar, QuadraticMap.polar_comm]
        exact posSubspace3_ortho_negSubspace4 hvP (hN₀_le_N hy)
      have hyN : imaginaryPolarBilin y vN = 0 := by
        rw [imaginaryPolarBilin_isSymm.eq]
        exact (hN₀_eq_ker ⟨y, hN₀_le_N hy⟩).mp hy
      simp only [u, map_sub, map_smul, smul_eq_mul, hyP, hyN, mul_zero, sub_self]
    have hu_ortho_P' : ∀ x ∈ P', QuadraticMap.polar Q34 x u = 0 := by
      intro x hx
      rw [Q34_polar_eq_imaginaryPolar, ← imaginaryPolarBilin_apply]
      have hxN : imaginaryPolarBilin x vN = 0 := by
        rw [imaginaryPolarBilin_apply, ← Q34_polar_eq_imaginaryPolar]
        exact posSubspace3_ortho_negSubspace4 (hP'_le_P hx) hvN
      have hxP : imaginaryPolarBilin x vP = 0 := by
        rw [imaginaryPolarBilin_isSymm.eq]
        exact (hP'_eq_ker ⟨x, hP'_le_P hx⟩).mp hx
      simp only [u, map_sub, map_smul, smul_eq_mul, hxP, hxN, mul_zero, sub_self]
    let N' : Submodule ℝ Imaginary := N₀ ⊔ (ℝ ∙ u)
    have hN'_le_U : N' ≤ U := sup_le hN₀_le_U (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hu_U))
    have hu0 : u ≠ 0 := by
      intro h0
      rw [h0, map_zero] at hu_neg
      exact lt_irrefl 0 hu_neg
    have hN₀_disj_u : Disjoint N₀ (ℝ ∙ u) := by
      rw [Submodule.disjoint_def]
      intro y hyN hyu
      rcases Submodule.mem_span_singleton.mp hyu with ⟨c, rfl⟩
      by_cases hc : c = 0
      · rw [hc, zero_smul]
      · exfalso
        have hmem_N4 : (c * Q34 vN) • vP ∈ negSubspace4 := by
          have hsub : c • u + (c * Q34 vP) • vN ∈ negSubspace4 :=
            negSubspace4.add_mem (hN₀_le_N hyN) (negSubspace4.smul_mem _ hvN)
          have heq : (c * Q34 vN) • vP = c • u + (c * Q34 vP) • vN := by
            simp only [u, smul_sub, smul_smul]
            abel
          rw [heq]
          exact hsub
        have hmem_P3 : (c * Q34 vN) • vP ∈ posSubspace3 := posSubspace3.smul_mem _ hvP
        have hzero : (c * Q34 vN) • vP = 0 :=
          Submodule.disjoint_def.mp posSubspace3_isCompl_negSubspace4.disjoint _ hmem_P3 hmem_N4
        have hmul0 : c * Q34 vN = 0 := (smul_eq_zero.mp hzero).resolve_right hvP0
        rcases mul_eq_zero.mp hmul0 with hc0 | hvN_q0
        · exact hc hc0
        · linarith
    have hN'_finrank : Module.finrank ℝ N' = 4 := by
      have h := Submodule.finrank_sup_add_finrank_inf_eq N₀ (ℝ ∙ u)
      rw [hN₀_disj_u.eq_bot, finrank_bot, add_zero, hN₀_finrank, finrank_span_singleton hu0] at h
      exact h
    have hN'_neg : ∀ x ∈ N', x ≠ 0 → Q34 x < 0 := by
      intro x hx hx0
      rcases Submodule.mem_sup.mp hx with ⟨y, hy, z, hz, rfl⟩
      rcases Submodule.mem_span_singleton.mp hz with ⟨c, rfl⟩
      have hadd := Q34_map_add y (c • u)
      have hpol : QuadraticMap.polar Q34 y (c • u) = 0 := by
        rw [Q34_polar_eq_imaginaryPolar, ← imaginaryPolarBilin_apply, map_smul, smul_eq_mul,
          imaginaryPolarBilin_apply, ← Q34_polar_eq_imaginaryPolar, hu_ortho_N₀ y hy, mul_zero]
      rw [hpol, add_zero, QuadraticMap.map_smul, smul_eq_mul] at hadd
      rw [hadd]
      have hy_le : Q34 y ≤ 0 := by
        by_cases hy0 : y = 0
        · rw [hy0, map_zero]
        · exact le_of_lt (negSubspace4_neg_def (hN₀_le_N hy) hy0)
      have hcu_le : (c * c) * Q34 u ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos (mul_self_nonneg c) (le_of_lt hu_neg)
      by_cases hy0 : y = 0
      · subst y
        have hc0 : c ≠ 0 := fun h => hx0 (by simp [h])
        have hcc : 0 < c * c := mul_self_pos.mpr hc0
        have hcu_lt : (c * c) * Q34 u < 0 := mul_neg_of_pos_of_neg hcc hu_neg
        rw [map_zero, zero_add]
        exact hcu_lt
      · have hy_lt : Q34 y < 0 := negSubspace4_neg_def (hN₀_le_N hy) hy0
        linarith
    have hP'_ortho_N' : ∀ x ∈ P', ∀ z ∈ N', QuadraticMap.polar Q34 x z = 0 := by
      intro x hx z hz
      rcases Submodule.mem_sup.mp hz with ⟨y, hy, w, hw, rfl⟩
      rcases Submodule.mem_span_singleton.mp hw with ⟨c, rfl⟩
      rw [Q34_polar_eq_imaginaryPolar, ← imaginaryPolarBilin_apply, map_add,
        map_smul, smul_eq_mul]
      have h1 : imaginaryPolarBilin x y = 0 := by
        rw [imaginaryPolarBilin_apply, ← Q34_polar_eq_imaginaryPolar]
        exact posSubspace3_ortho_negSubspace4 (hP'_le_P hx) (hN₀_le_N hy)
      have h2 : imaginaryPolarBilin x u = 0 := by
        rw [imaginaryPolarBilin_apply, ← Q34_polar_eq_imaginaryPolar]
        exact hu_ortho_P' x hx
      rw [h1, h2, mul_zero, add_zero]
    have hdisj : Disjoint P' N' := by
      rw [Submodule.disjoint_def]
      intro x hxP hxN
      by_contra hx0
      linarith [hP'_pos x hxP hx0, hN'_neg x hxN hx0]
    have hsup : P' ⊔ N' = U := by
      apply Submodule.eq_of_le_of_finrank_eq (sup_le hP'_le_U hN'_le_U)
      have h := Submodule.finrank_sup_add_finrank_inf_eq P' N'
      rw [hdisj.eq_bot, finrank_bot, add_zero, hP'_finrank, hN'_finrank] at h
      have hv0 : v ≠ 0 := by intro h0; rw [h0, map_zero] at hv; exact lt_irrefl 0 hv
      rw [h, orthoComplement_finrank hv0]
    exact ⟨P', N', hP'_le_U, hN'_le_U, hsup, hdisj, hP'_ortho_N',
      hP'_finrank, hN'_finrank, hP'_pos, hN'_neg⟩

/-- In the massive `Q34 v > 0` stratum, `v⊥` has exact signature `(2, 4)`. -/
theorem orthoComplement_hasSignature_pos {v : Imaginary} (hv : 0 < Q34 v) :
    HasSignature Q34 (orthoComplement v) 2 4 :=
  orthoComplement_hasSignature_split_aux hv

/-- Normalized left multiplication `J_v = L_v / √(Q34 v)` on `v⊥` when `Q34 v > 0`. -/
noncomputable def almostComplexOp (v : Imaginary) :
    Module.End ℝ (orthoComplement v) :=
  (1 / Real.sqrt (Q34 v)) • orthoComplementLeftMul v

/-- `J_v^2 = -I` on `v⊥` for `Q34 v > 0` (the `(1, 2)` complex structure of `SU(2,1)`). -/
theorem almostComplexOp_sq {v : Imaginary} (hv : 0 < Q34 v) :
    almostComplexOp v * almostComplexOp v =
      -(1 : Module.End ℝ (orthoComplement v)) := by
  unfold almostComplexOp
  rw [smul_mul_assoc, mul_smul_comm, orthoComplementLeftMul_sq, smul_smul, smul_smul]
  have hsq : Real.sqrt (Q34 v) * Real.sqrt (Q34 v) = Q34 v := Real.mul_self_sqrt (le_of_lt hv)
  have hq0 : Q34 v ≠ 0 := ne_of_gt hv
  have hcoeff : 1 / Real.sqrt (Q34 v) * (1 / Real.sqrt (Q34 v)) * -(Q34 v) = -1 := by
    calc
      1 / Real.sqrt (Q34 v) * (1 / Real.sqrt (Q34 v)) * -(Q34 v) =
          -(Q34 v) / (Real.sqrt (Q34 v) * Real.sqrt (Q34 v)) := by ring
      _ = -(Q34 v) / Q34 v := by rw [hsq]
      _ = -1 := by field_simp [hq0]
  rw [hcoeff]; exact neg_one_smul ℝ (1 : Module.End ℝ (orthoComplement v))

/-- `J_v` preserves `Q34` on `v⊥` when `Q34 v > 0`. -/
theorem Q34_almostComplexOp {v : Imaginary} (hv : 0 < Q34 v) (w : orthoComplement v) :
    Q34 (almostComplexOp v w).1 = Q34 w.1 := by
  change Q34 (((1 / Real.sqrt (Q34 v)) • orthoComplementLeftMul v w).1) = Q34 w.1
  change Q34 ((1 / Real.sqrt (Q34 v)) • (orthoComplementLeftMul v w).1) = Q34 w.1
  rw [QuadraticMap.map_smul, smul_eq_mul, Q34_orthoComplementLeftMul]
  have hsq : Real.sqrt (Q34 v) * Real.sqrt (Q34 v) = Q34 v := Real.mul_self_sqrt (le_of_lt hv)
  have hq0 : Q34 v ≠ 0 := ne_of_gt hv
  calc
    1 / Real.sqrt (Q34 v) * (1 / Real.sqrt (Q34 v)) * (Q34 v * Q34 w.1) =
        (Q34 v / (Real.sqrt (Q34 v) * Real.sqrt (Q34 v))) * Q34 w.1 := by ring
    _ = (Q34 v / Q34 v) * Q34 w.1 := by rw [hsq]
    _ = Q34 w.1 := by field_simp [hq0]

/-- `J_v` is skew-adjoint with respect to `imaginaryPolarBilin` on `v⊥`. -/
theorem polar_almostComplexOp_skew {v : Imaginary} (hv : 0 < Q34 v)
    (w₁ w₂ : orthoComplement v) :
    imaginaryPolarBilin (almostComplexOp v w₁).1 w₂.1 =
      -imaginaryPolarBilin w₁.1 (almostComplexOp v w₂).1 := by
  have hpolar_iso (x y : orthoComplement v) :
      imaginaryPolarBilin (almostComplexOp v x).1 (almostComplexOp v y).1 =
        imaginaryPolarBilin x.1 y.1 := by
    rw [imaginaryPolarBilin_apply, imaginaryPolarBilin_apply,
      ← Q34_polar_eq_imaginaryPolar, ← Q34_polar_eq_imaginaryPolar]
    unfold QuadraticMap.polar
    have hadd : (almostComplexOp v (x + y)).1 =
        (almostComplexOp v x).1 + (almostComplexOp v y).1 := by
      rw [map_add]
      rfl
    rw [← hadd, Q34_almostComplexOp hv (x + y), Q34_almostComplexOp hv x, Q34_almostComplexOp hv y]
    rfl
  have hsq := hpolar_iso (almostComplexOp v w₁) w₂
  have hj2 : almostComplexOp v (almostComplexOp v w₁) = -w₁ := by
    have h := LinearMap.congr_fun (almostComplexOp_sq hv) w₁
    simpa [Module.End.mul_apply] using h
  rw [hj2] at hsq
  change imaginaryPolarBilin (-w₁.1) (almostComplexOp v w₂).1 =
    imaginaryPolarBilin (almostComplexOp v w₁).1 w₂.1 at hsq
  rw [map_neg] at hsq
  exact hsq.symm

/-! ### Signature `(3, 3)`, para-complex splitting `v⊥ = T⁺ ⊕ T⁻`, and `SL(3, ℝ)` bridge for `Q34 v < 0` -/

/-- In the tachyonic `Q34 v < 0` stratum, `v⊥` has exact signature `(3, 3)`. -/
theorem orthoComplement_hasSignature_neg {v : Imaginary} (hv : Q34 v < 0) :
    HasSignature Q34 (orthoComplement v) 3 3 := by
  letI : FiniteDimensional ℝ Imaginary :=
    FiniteDimensional.of_finrank_eq_succ finrank_imaginary
  let U := orthoComplement v
  have hv_mem : v ∈ posSubspace3 ⊔ negSubspace4 := by
    rw [posSubspace3_isCompl_negSubspace4.sup_eq_top]
    trivial
  rcases Submodule.mem_sup.mp hv_mem with ⟨vP, hvP, vN, hvN, hv_eq⟩
  have hpolar_PN : QuadraticMap.polar Q34 vP vN = 0 :=
    posSubspace3_ortho_negSubspace4 hvP hvN
  have hqv_sum : Q34 v = Q34 vP + Q34 vN := by
    rw [← hv_eq]
    have h := Q34_map_add vP vN
    rw [hpolar_PN, add_zero] at h
    exact h
  have hvP_ge : 0 ≤ Q34 vP := by
    by_cases h0 : vP = 0
    · rw [h0, map_zero]
    · exact le_of_lt (posSubspace3_pos_def hvP h0)
  have hvN_neg : Q34 vN < 0 := by linarith
  have hvN0 : vN ≠ 0 := by
    intro h0
    rw [h0, map_zero] at hvN_neg
    exact lt_irrefl 0 hvN_neg
  let N' : Submodule ℝ Imaginary := negSubspace4 ⊓ U
  have hN'_le_U : N' ≤ U := inf_le_right
  have hN'_le_N : N' ≤ negSubspace4 := inf_le_left
  have hN'_eq_ker : ∀ y : negSubspace4, y.1 ∈ N' ↔ imaginaryPolarBilin vN y.1 = 0 := by
    intro y
    change (y.1 ∈ negSubspace4 ∧ y.1 ∈ U) ↔ _
    simp only [y.2, true_and, U, mem_orthoComplement_iff, ← hv_eq, map_add, LinearMap.add_apply]
    have h0 : imaginaryPolarBilin vP y.1 = 0 := by
      rw [imaginaryPolarBilin_apply, ← Q34_polar_eq_imaginaryPolar]
      exact posSubspace3_ortho_negSubspace4 hvP y.2
    rw [h0, zero_add]
  let fN : negSubspace4 →ₗ[ℝ] ℝ := (imaginaryPolarBilin vN).domRestrict negSubspace4
  have hfN_ne : fN ≠ 0 := by
    intro h0
    have hval := LinearMap.congr_fun h0 ⟨vN, hvN⟩
    change imaginaryPolarBilin vN vN = 0 at hval
    rw [imaginaryPolarBilin_apply] at hval
    have hq := Q34_apply_polar vN
    linarith
  have hN'_equiv : N' ≃ₗ[ℝ] LinearMap.ker fN :=
    { toFun := fun y => ⟨⟨y.1, hN'_le_N y.2⟩, (hN'_eq_ker ⟨y.1, hN'_le_N y.2⟩).mp y.2⟩
      invFun := fun y => ⟨y.1.1, (hN'_eq_ker y.1).mpr y.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have hN'_finrank : Module.finrank ℝ N' = 3 := by
    rw [hN'_equiv.finrank_eq]
    have hdim := Module.Dual.finrank_ker_add_one_of_ne_zero hfN_ne
    rw [negSubspace4_finrank] at hdim
    omega
  have hN'_neg : ∀ y ∈ N', y ≠ 0 → Q34 y < 0 := fun y hy hy0 =>
    negSubspace4_neg_def (hN'_le_N hy) hy0
  by_cases hvP0 : vP = 0
  · have hP3_le_U : posSubspace3 ≤ U := by
      intro x hx
      rw [mem_orthoComplement_iff, ← hv_eq, hvP0, zero_add, imaginaryPolarBilin_isSymm.eq,
        imaginaryPolarBilin_apply, ← Q34_polar_eq_imaginaryPolar]
      exact posSubspace3_ortho_negSubspace4 hx hvN
    have hP3_ortho_N' : ∀ x ∈ posSubspace3, ∀ y ∈ N', QuadraticMap.polar Q34 x y = 0 :=
      fun x hx y hy => posSubspace3_ortho_negSubspace4 hx (hN'_le_N hy)
    have hdisj : Disjoint posSubspace3 N' := by
      rw [Submodule.disjoint_def]
      intro x hxP hxN
      by_contra hx0
      linarith [posSubspace3_pos_def hxP hx0, hN'_neg x hxN hx0]
    have hsup : posSubspace3 ⊔ N' = U := by
      apply Submodule.eq_of_le_of_finrank_eq (sup_le hP3_le_U hN'_le_U)
      have h := Submodule.finrank_sup_add_finrank_inf_eq posSubspace3 N'
      rw [hdisj.eq_bot, finrank_bot, add_zero, posSubspace3_finrank, hN'_finrank] at h
      have hv0 : v ≠ 0 := by intro h0; rw [h0, map_zero] at hv; exact lt_irrefl 0 hv
      rw [h, orthoComplement_finrank hv0]
    exact ⟨posSubspace3, N', hP3_le_U, hN'_le_U, hsup, hdisj, hP3_ortho_N',
      posSubspace3_finrank, hN'_finrank,
      fun x hx hx0 => posSubspace3_pos_def hx hx0, hN'_neg⟩
  · have hvP_pos : 0 < Q34 vP := posSubspace3_pos_def hvP hvP0
    let P₀ : Submodule ℝ Imaginary := posSubspace3 ⊓ U
    have hP₀_le_U : P₀ ≤ U := inf_le_right
    have hP₀_le_P : P₀ ≤ posSubspace3 := inf_le_left
    have hP₀_eq_ker : ∀ x : posSubspace3, x.1 ∈ P₀ ↔ imaginaryPolarBilin vP x.1 = 0 := by
      intro x
      change (x.1 ∈ posSubspace3 ∧ x.1 ∈ U) ↔ _
      simp only [x.2, true_and, U, mem_orthoComplement_iff, ← hv_eq, map_add, LinearMap.add_apply]
      have h0 : imaginaryPolarBilin vN x.1 = 0 := by
        rw [imaginaryPolarBilin_isSymm.eq, imaginaryPolarBilin_apply, ← Q34_polar_eq_imaginaryPolar]
        exact posSubspace3_ortho_negSubspace4 x.2 hvN
      rw [h0, add_zero]
    let fP : posSubspace3 →ₗ[ℝ] ℝ := (imaginaryPolarBilin vP).domRestrict posSubspace3
    have hfP_ne : fP ≠ 0 := by
      intro h0
      have hval := LinearMap.congr_fun h0 ⟨vP, hvP⟩
      change imaginaryPolarBilin vP vP = 0 at hval
      rw [imaginaryPolarBilin_apply] at hval
      have hq := Q34_apply_polar vP
      linarith
    have hP₀_equiv : P₀ ≃ₗ[ℝ] LinearMap.ker fP :=
      { toFun := fun x => ⟨⟨x.1, hP₀_le_P x.2⟩, (hP₀_eq_ker ⟨x.1, hP₀_le_P x.2⟩).mp x.2⟩
        invFun := fun x => ⟨x.1.1, (hP₀_eq_ker x.1).mpr x.2⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl }
    have hP₀_finrank : Module.finrank ℝ P₀ = 2 := by
      rw [hP₀_equiv.finrank_eq]
      have hdim := Module.Dual.finrank_ker_add_one_of_ne_zero hfP_ne
      rw [posSubspace3_finrank] at hdim
      omega
    let u : Imaginary := (Q34 vN) • vP - (Q34 vP) • vN
    have hu_U : u ∈ U := by
      rw [mem_orthoComplement_iff, ← hv_eq]
      have hpol_PP : imaginaryPolarBilin vP vP = 2 * Q34 vP := by
        rw [imaginaryPolarBilin_apply]; have h := Q34_apply_polar vP; linarith
      have hpol_NN : imaginaryPolarBilin vN vN = 2 * Q34 vN := by
        rw [imaginaryPolarBilin_apply]; have h := Q34_apply_polar vN; linarith
      have hpol_PN : imaginaryPolarBilin vP vN = 0 := by
        rw [imaginaryPolarBilin_apply, ← Q34_polar_eq_imaginaryPolar]; exact hpolar_PN
      have hpol_NP : imaginaryPolarBilin vN vP = 0 := by
        rw [imaginaryPolarBilin_isSymm.eq]; exact hpol_PN
      simp only [u, map_add, map_sub, map_smul, LinearMap.add_apply, LinearMap.sub_apply,
        LinearMap.smul_apply, smul_eq_mul, hpol_PP, hpol_NN, hpol_PN, hpol_NP]
      ring
    have hu_Q34 : Q34 u = Q34 vP * Q34 vN * Q34 v := by
      have hadd := Q34_map_add ((Q34 vN) • vP) (-(Q34 vP) • vN)
      have hpol : QuadraticMap.polar Q34 ((Q34 vN) • vP) (-(Q34 vP) • vN) = 0 := by
        rw [Q34_polar_eq_imaginaryPolar, ← imaginaryPolarBilin_apply]
        simp only [map_smul, LinearMap.smul_apply, smul_eq_mul]
        rw [imaginaryPolarBilin_apply, ← Q34_polar_eq_imaginaryPolar, hpolar_PN]
        simp
      rw [hpol, add_zero] at hadd
      have hu_eq : u = (Q34 vN) • vP + (-(Q34 vP)) • vN := by
        simp [u, sub_eq_add_neg, neg_smul]
      rw [hu_eq, hadd, QuadraticMap.map_smul, QuadraticMap.map_smul, smul_eq_mul, smul_eq_mul, hqv_sum]
      ring
    have hu_pos : 0 < Q34 u := by
      rw [hu_Q34]
      have h1 : Q34 vP * Q34 vN < 0 := mul_neg_of_pos_of_neg hvP_pos hvN_neg
      exact mul_pos_of_neg_of_neg h1 hv
    have hu_ortho_P₀ : ∀ x ∈ P₀, QuadraticMap.polar Q34 x u = 0 := by
      intro x hx
      rw [Q34_polar_eq_imaginaryPolar, ← imaginaryPolarBilin_apply]
      have hxN : imaginaryPolarBilin x vN = 0 := by
        rw [imaginaryPolarBilin_apply, ← Q34_polar_eq_imaginaryPolar]
        exact posSubspace3_ortho_negSubspace4 (hP₀_le_P hx) hvN
      have hxP : imaginaryPolarBilin x vP = 0 := by
        rw [imaginaryPolarBilin_isSymm.eq]
        exact (hP₀_eq_ker ⟨x, hP₀_le_P hx⟩).mp hx
      simp only [u, map_sub, map_smul, smul_eq_mul, hxP, hxN, mul_zero, sub_self]
    have hu_ortho_N' : ∀ y ∈ N', QuadraticMap.polar Q34 y u = 0 := by
      intro y hy
      rw [Q34_polar_eq_imaginaryPolar, ← imaginaryPolarBilin_apply]
      have hyP : imaginaryPolarBilin y vP = 0 := by
        rw [imaginaryPolarBilin_apply, ← Q34_polar_eq_imaginaryPolar, QuadraticMap.polar_comm]
        exact posSubspace3_ortho_negSubspace4 hvP (hN'_le_N hy)
      have hyN : imaginaryPolarBilin y vN = 0 := by
        rw [imaginaryPolarBilin_isSymm.eq]
        exact (hN'_eq_ker ⟨y, hN'_le_N hy⟩).mp hy
      simp only [u, map_sub, map_smul, smul_eq_mul, hyP, hyN, mul_zero, sub_self]
    let P' : Submodule ℝ Imaginary := P₀ ⊔ (ℝ ∙ u)
    have hP'_le_U : P' ≤ U := sup_le hP₀_le_U (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hu_U))
    have hu0 : u ≠ 0 := by
      intro h0
      rw [h0, map_zero] at hu_pos
      exact lt_irrefl 0 hu_pos
    have hP₀_disj_u : Disjoint P₀ (ℝ ∙ u) := by
      rw [Submodule.disjoint_def]
      intro x hxP hxu
      rcases Submodule.mem_span_singleton.mp hxu with ⟨c, rfl⟩
      by_cases hc : c = 0
      · rw [hc, zero_smul]
      · exfalso
        have hmem_P3 : (c * Q34 vP) • vN ∈ posSubspace3 := by
          have hsub : (c * Q34 vN) • vP - c • u ∈ posSubspace3 :=
            posSubspace3.sub_mem (posSubspace3.smul_mem _ hvP) (hP₀_le_P hxP)
          have heq : (c * Q34 vP) • vN = (c * Q34 vN) • vP - c • u := by
            simp only [u, smul_sub, smul_smul]
            abel
          rw [heq]
          exact hsub
        have hmem_N4 : (c * Q34 vP) • vN ∈ negSubspace4 := negSubspace4.smul_mem _ hvN
        have hzero : (c * Q34 vP) • vN = 0 :=
          Submodule.disjoint_def.mp posSubspace3_isCompl_negSubspace4.disjoint _ hmem_P3 hmem_N4
        have hmul0 : c * Q34 vP = 0 := (smul_eq_zero.mp hzero).resolve_right hvN0
        rcases mul_eq_zero.mp hmul0 with hc0 | hvP_q0
        · exact hc hc0
        · linarith
    have hP'_finrank : Module.finrank ℝ P' = 3 := by
      have h := Submodule.finrank_sup_add_finrank_inf_eq P₀ (ℝ ∙ u)
      rw [hP₀_disj_u.eq_bot, finrank_bot, add_zero, hP₀_finrank, finrank_span_singleton hu0] at h
      exact h
    have hP'_pos : ∀ x ∈ P', x ≠ 0 → 0 < Q34 x := by
      intro x hx hx0
      rcases Submodule.mem_sup.mp hx with ⟨y, hy, z, hz, rfl⟩
      rcases Submodule.mem_span_singleton.mp hz with ⟨c, rfl⟩
      have hadd := Q34_map_add y (c • u)
      have hpol : QuadraticMap.polar Q34 y (c • u) = 0 := by
        rw [Q34_polar_eq_imaginaryPolar, ← imaginaryPolarBilin_apply, map_smul, smul_eq_mul,
          imaginaryPolarBilin_apply, ← Q34_polar_eq_imaginaryPolar, hu_ortho_P₀ y hy, mul_zero]
      rw [hpol, add_zero, QuadraticMap.map_smul, smul_eq_mul] at hadd
      rw [hadd]
      have hy_ge : 0 ≤ Q34 y := by
        by_cases hy0 : y = 0
        · rw [hy0, map_zero]
        · exact le_of_lt (posSubspace3_pos_def (hP₀_le_P hy) hy0)
      have hcu_ge : 0 ≤ (c * c) * Q34 u :=
        mul_nonneg (mul_self_nonneg c) (le_of_lt hu_pos)
      by_cases hy0 : y = 0
      · subst y
        have hc0 : c ≠ 0 := fun h => hx0 (by simp [h])
        have hcc : 0 < c * c := mul_self_pos.mpr hc0
        have hcu_gt : 0 < (c * c) * Q34 u := mul_pos hcc hu_pos
        rw [map_zero, zero_add]
        exact hcu_gt
      · have hy_gt : 0 < Q34 y := posSubspace3_pos_def (hP₀_le_P hy) hy0
        linarith
    have hP'_ortho_N' : ∀ x ∈ P', ∀ y ∈ N', QuadraticMap.polar Q34 x y = 0 := by
      intro x hx y hy
      rcases Submodule.mem_sup.mp hx with ⟨x₀, hx₀, w, hw, rfl⟩
      rcases Submodule.mem_span_singleton.mp hw with ⟨c, rfl⟩
      rw [Q34_polar_eq_imaginaryPolar, ← imaginaryPolarBilin_apply]
      simp only [map_add, LinearMap.add_apply, map_smul, LinearMap.smul_apply, smul_eq_mul]
      have h1 : imaginaryPolarBilin x₀ y = 0 := by
        rw [imaginaryPolarBilin_apply, ← Q34_polar_eq_imaginaryPolar]
        exact posSubspace3_ortho_negSubspace4 (hP₀_le_P hx₀) (hN'_le_N hy)
      have h2 : imaginaryPolarBilin u y = 0 := by
        rw [imaginaryPolarBilin_isSymm.eq, imaginaryPolarBilin_apply, ← Q34_polar_eq_imaginaryPolar]
        exact hu_ortho_N' y hy
      rw [h1, h2, mul_zero, add_zero]
    have hdisj : Disjoint P' N' := by
      rw [Submodule.disjoint_def]
      intro x hxP hxN
      by_contra hx0
      linarith [hP'_pos x hxP hx0, hN'_neg x hxN hx0]
    have hsup : P' ⊔ N' = U := by
      apply Submodule.eq_of_le_of_finrank_eq (sup_le hP'_le_U hN'_le_U)
      have h := Submodule.finrank_sup_add_finrank_inf_eq P' N'
      rw [hdisj.eq_bot, finrank_bot, add_zero, hP'_finrank, hN'_finrank] at h
      have hv0 : v ≠ 0 := by intro h0; rw [h0, map_zero] at hv; exact lt_irrefl 0 hv
      rw [h, orthoComplement_finrank hv0]
    exact ⟨P', N', hP'_le_U, hN'_le_U, hsup, hdisj, hP'_ortho_N',
      hP'_finrank, hN'_finrank, hP'_pos, hN'_neg⟩

/-- Normalized left multiplication `K_v = L_v / √(-Q34 v)` on `v⊥` when `Q34 v < 0`. -/
noncomputable def paraComplexOp (v : Imaginary) :
    Module.End ℝ (orthoComplement v) :=
  (1 / Real.sqrt (-Q34 v)) • orthoComplementLeftMul v

/-- `K_v^2 = +I` on `v⊥` for `Q34 v < 0` (the para-complex structure of `SL(3, ℝ)`). -/
theorem paraComplexOp_sq {v : Imaginary} (hv : Q34 v < 0) :
    paraComplexOp v * paraComplexOp v = (1 : Module.End ℝ (orthoComplement v)) := by
  unfold paraComplexOp
  rw [smul_mul_assoc, mul_smul_comm, orthoComplementLeftMul_sq, smul_smul, smul_smul]
  have hneg : 0 < -Q34 v := by linarith
  have hsq : Real.sqrt (-Q34 v) * Real.sqrt (-Q34 v) = -Q34 v :=
    Real.mul_self_sqrt (le_of_lt hneg)
  have hq0 : Q34 v ≠ 0 := ne_of_lt hv
  have hcoeff : 1 / Real.sqrt (-Q34 v) * (1 / Real.sqrt (-Q34 v)) * -(Q34 v) = 1 := by
    calc
      1 / Real.sqrt (-Q34 v) * (1 / Real.sqrt (-Q34 v)) * -(Q34 v) =
          (-Q34 v) / (Real.sqrt (-Q34 v) * Real.sqrt (-Q34 v)) := by ring
      _ = (-Q34 v) / (-Q34 v) := by rw [hsq]
      _ = 1 := by field_simp [hq0]
  rw [hcoeff, one_smul]

/-- `K_v` is an anti-isometry of `Q34` on `v⊥` when `Q34 v < 0`. -/
theorem Q34_paraComplexOp {v : Imaginary} (hv : Q34 v < 0) (w : orthoComplement v) :
    Q34 (paraComplexOp v w).1 = -Q34 w.1 := by
  change Q34 ((1 / Real.sqrt (-Q34 v)) • (orthoComplementLeftMul v w).1) = -Q34 w.1
  rw [QuadraticMap.map_smul, smul_eq_mul, Q34_orthoComplementLeftMul]
  have hneg : 0 < -Q34 v := by linarith
  have hsq : Real.sqrt (-Q34 v) * Real.sqrt (-Q34 v) = -Q34 v :=
    Real.mul_self_sqrt (le_of_lt hneg)
  have hq0 : Q34 v ≠ 0 := ne_of_lt hv
  calc
    1 / Real.sqrt (-Q34 v) * (1 / Real.sqrt (-Q34 v)) * (Q34 v * Q34 w.1) =
        -((-Q34 v) / (Real.sqrt (-Q34 v) * Real.sqrt (-Q34 v))) * Q34 w.1 := by ring
    _ = -((-Q34 v) / (-Q34 v)) * Q34 w.1 := by rw [hsq]
    _ = -Q34 w.1 := by field_simp [hq0]

/-- The `+1` eigenspace `T⁺` of `K_v` inside `v⊥`. -/
noncomputable def paraPlusSheet (v : Imaginary) : Submodule ℝ (orthoComplement v) :=
  LinearMap.ker (paraComplexOp v - 1)

/-- The `-1` eigenspace `T⁻` of `K_v` inside `v⊥`. -/
noncomputable def paraMinusSheet (v : Imaginary) : Submodule ℝ (orthoComplement v) :=
  LinearMap.ker (paraComplexOp v + 1)

@[simp] theorem mem_paraPlusSheet_iff (v : Imaginary) (w : orthoComplement v) :
    w ∈ paraPlusSheet v ↔ paraComplexOp v w = w := by
  change (paraComplexOp v - 1) w = 0 ↔ _
  simp [sub_eq_zero]

@[simp] theorem mem_paraMinusSheet_iff (v : Imaginary) (w : orthoComplement v) :
    w ∈ paraMinusSheet v ↔ paraComplexOp v w = -w := by
  change (paraComplexOp v + 1) w = 0 ↔ _
  simp [add_eq_zero_iff_eq_neg]

/-- When `Q34 v < 0`, `v⊥ = T⁺ ⊕ T⁻` splits into the two eigenspaces of `K_v`. -/
theorem paraSheets_isCompl {v : Imaginary} (hv : Q34 v < 0) :
    IsCompl (paraPlusSheet v) (paraMinusSheet v) := by
  constructor
  · rw [Submodule.disjoint_def]
    intro w hwP hwM
    rw [mem_paraPlusSheet_iff] at hwP
    rw [mem_paraMinusSheet_iff] at hwM
    have h2 : (2 : ℝ) • w = 0 := by
      rw [two_smul]
      calc
        w + w = paraComplexOp v w - (-w) := by rw [hwP]; abel
        _ = paraComplexOp v w - paraComplexOp v w := by rw [← hwM]
        _ = 0 := sub_self _
    exact (smul_eq_zero.mp h2).resolve_left (by norm_num)
  · rw [codisjoint_iff, eq_top_iff]
    intro w _
    let wp : orthoComplement v := (1 / 2 : ℝ) • (w + paraComplexOp v w)
    let wm : orthoComplement v := (1 / 2 : ℝ) • (w - paraComplexOp v w)
    have hK2 : paraComplexOp v (paraComplexOp v w) = w := by
      have h := LinearMap.congr_fun (paraComplexOp_sq hv) w
      simpa [Module.End.mul_apply] using h
    have hwp : wp ∈ paraPlusSheet v := by
      rw [mem_paraPlusSheet_iff]
      simp only [wp, map_smul, map_add, hK2]
      rw [add_comm (paraComplexOp v w) w]
    have hwm : wm ∈ paraMinusSheet v := by
      rw [mem_paraMinusSheet_iff]
      simp only [wm, map_smul, map_sub, hK2]
      module
    have hsum : wp + wm = w := by
      dsimp [wp, wm]
      module
    rw [← hsum]
    exact Submodule.add_mem_sup hwp hwm

/-- `T⁺` is totally isotropic for `Q34`. -/
theorem paraPlusSheet_isotropic {v : Imaginary} (hv : Q34 v < 0) :
    ∀ w ∈ paraPlusSheet v, Q34 w.1 = 0 := by
  intro w hw
  rw [mem_paraPlusSheet_iff] at hw
  have h := Q34_paraComplexOp hv w
  rw [hw] at h
  linarith

/-- `T⁻` is totally isotropic for `Q34`. -/
theorem paraMinusSheet_isotropic {v : Imaginary} (hv : Q34 v < 0) :
    ∀ w ∈ paraMinusSheet v, Q34 w.1 = 0 := by
  intro w hw
  rw [mem_paraMinusSheet_iff] at hw
  have h := Q34_paraComplexOp hv w
  rw [hw] at h
  have hneg : Q34 (-w).1 = Q34 w.1 := by
    change Q34 (-w.1) = Q34 w.1
    exact Q34.map_neg w.1
  rw [hneg] at h
  linarith

private theorem isotropic_subspace_orthoComplement_finrank_le_three
    {v : Imaginary} (hv : Q34 v < 0)
    (T : Submodule ℝ (orthoComplement v))
    (hT : ∀ w ∈ T, Q34 w.1 = 0) :
    Module.finrank ℝ T ≤ 3 := by
  letI : FiniteDimensional ℝ Imaginary :=
    FiniteDimensional.of_finrank_eq_succ finrank_imaginary
  rcases orthoComplement_hasSignature_neg hv with
    ⟨_, N', _, hN'U, _, _, _, _, hN'dim, _, hN'neg⟩
  let T_im : Submodule ℝ Imaginary := T.map (orthoComplement v).subtype
  have hT_im_dim : Module.finrank ℝ T_im = Module.finrank ℝ T :=
    (Submodule.equivMapOfInjective _ (Submodule.injective_subtype _) _).symm.finrank_eq
  have hT_le_U : T_im ≤ orthoComplement v := by
    rintro x ⟨w, _, rfl⟩
    exact w.2
  have hdisj : Disjoint T_im N' := by
    rw [Submodule.disjoint_def]
    rintro x ⟨w, hw, rfl⟩ hxN
    by_contra hw0
    have hq0 : Q34 w.1 = 0 := hT w hw
    have hqneg : Q34 w.1 < 0 := hN'neg w.1 hxN hw0
    linarith
  have hsum := Submodule.finrank_sup_add_finrank_inf_eq T_im N'
  rw [hdisj.eq_bot, finrank_bot ℝ Imaginary, add_zero] at hsum
  have hle : Module.finrank ℝ (T_im ⊔ N' : Submodule ℝ Imaginary) ≤
      Module.finrank ℝ (orthoComplement v) :=
    Submodule.finrank_mono (sup_le hT_le_U hN'U)
  have hv0 : v ≠ 0 := by intro h0; rw [h0, map_zero] at hv; exact lt_irrefl 0 hv
  rw [orthoComplement_finrank hv0] at hle
  omega

/-- Both isotropic sheets `T⁺` and `T⁻` have exact dimension 3. -/
theorem paraPlusSheet_finrank {v : Imaginary} (hv : Q34 v < 0) :
    Module.finrank ℝ (paraPlusSheet v) = 3 := by
  letI : FiniteDimensional ℝ Imaginary :=
    FiniteDimensional.of_finrank_eq_succ finrank_imaginary
  have hp_le : Module.finrank ℝ (paraPlusSheet v) ≤ 3 :=
    isotropic_subspace_orthoComplement_finrank_le_three hv _ (paraPlusSheet_isotropic hv)
  have hm_le : Module.finrank ℝ (paraMinusSheet v) ≤ 3 :=
    isotropic_subspace_orthoComplement_finrank_le_three hv _ (paraMinusSheet_isotropic hv)
  have hcompl := paraSheets_isCompl hv
  have hsum := Submodule.finrank_sup_add_finrank_inf_eq (paraPlusSheet v) (paraMinusSheet v)
  rw [hcompl.sup_eq_top, hcompl.disjoint.eq_bot, finrank_top, finrank_bot, add_zero] at hsum
  have hv0 : v ≠ 0 := by intro h0; rw [h0, map_zero] at hv; exact lt_irrefl 0 hv
  rw [orthoComplement_finrank hv0] at hsum
  omega

theorem paraMinusSheet_finrank {v : Imaginary} (hv : Q34 v < 0) :
    Module.finrank ℝ (paraMinusSheet v) = 3 := by
  letI : FiniteDimensional ℝ Imaginary :=
    FiniteDimensional.of_finrank_eq_succ finrank_imaginary
  have hp_dim := paraPlusSheet_finrank hv
  have hcompl := paraSheets_isCompl hv
  have hsum := Submodule.finrank_sup_add_finrank_inf_eq (paraPlusSheet v) (paraMinusSheet v)
  rw [hcompl.sup_eq_top, hcompl.disjoint.eq_bot, finrank_top, finrank_bot, add_zero] at hsum
  have hv0 : v ≠ 0 := by intro h0; rw [h0, map_zero] at hv; exact lt_irrefl 0 hv
  rw [orthoComplement_finrank hv0, hp_dim] at hsum
  omega

/-! ### Bridge to `CanonicalZornPeirceSL3Bridge` at `repTachyonic` -/

/-- For `repTachyonic = E11 - E22`, `orthoComplement repTachyonic` coincides with
`CanonicalZornPeirceStabilizer.offDiagonal`. -/
theorem mem_orthoComplement_repTachyonic_iff (X : Imaginary) :
    X ∈ orthoComplement repTachyonic ↔ X.1 ∈ offDiagonal := by
  rw [mem_orthoComplement_iff]
  have htrace : realZornTrace X.1 = 0 := (mem_imaginary_iff X.1).mp X.2
  have hb : X.1.b = -X.1.a := by
    change X.1.a + X.1.b = 0 at htrace
    linarith
  have hpolar : imaginaryPolarBilin repTachyonic X = -2 * X.1.a := by
    rw [imaginaryPolarBilin_apply]
    unfold imaginaryPolar
    simp [repTachyonic, imE11SubE22, peircePlus, peirceMinus, InfoGeometry.Algebra.Zorn.ZornMatrix.detZ,
      realCrossProduct3, InfoGeometry.Canonical.ZornMatrix.dot, hb]
    ring
  rw [hpolar]
  constructor
  · intro ha
    have ha0 : X.1.a = 0 := by linarith
    exact ⟨ha0, by rw [ha0, neg_zero] at hb; exact hb⟩
  · rintro ⟨ha, _⟩
    rw [ha, mul_zero]

/-- On `repTachyonic⊥`, the para-complex operator `K` acts as `diag(+1, -1)` on
the upper and lower off-diagonal slots. -/
theorem paraComplexOp_repTachyonic_apply (w : orthoComplement repTachyonic) :
    (paraComplexOp repTachyonic w).1.1 =
      { a := 0, b := 0, x := w.1.1.x, y := -w.1.1.y } := by
  have hoff : w.1.1 ∈ offDiagonal := (mem_orthoComplement_repTachyonic_iff w.1).mp w.2
  have hsqrt : Real.sqrt (-Q34 repTachyonic) = 1 := by
    rw [Q34_repTachyonic]
    norm_num
  change ((1 / Real.sqrt (-Q34 repTachyonic)) • orthoComplementLeftMul repTachyonic w).1.1 = _
  rw [hsqrt, div_one, one_smul, orthoComplementLeftMul_apply_val]
  ext i <;>
    simp [repTachyonic, imE11SubE22, peircePlus, peirceMinus, hoff.1, hoff.2,
      ZornMatrix.mul_def, ZornMatrix.mul, ZornMatrix.dot, ZornMatrix.cross]
  · fin_cases i <;> simp
  · fin_cases i <;> simp

theorem mem_paraPlusSheet_repTachyonic_iff (w : orthoComplement repTachyonic) :
    w ∈ paraPlusSheet repTachyonic ↔ w.1.1.y = 0 := by
  rw [mem_paraPlusSheet_iff]
  constructor
  · intro h
    have hy := congrArg (fun u : orthoComplement repTachyonic => u.1.1.y) h
    rw [paraComplexOp_repTachyonic_apply] at hy
    ext i
    have hyi := congrFun hy i
    simp only [Pi.neg_apply] at hyi
    change -(w.1.1.y i) = w.1.1.y i at hyi
    rw [Pi.zero_apply]
    linarith
  · intro hy
    apply Subtype.ext
    apply Subtype.ext
    rw [paraComplexOp_repTachyonic_apply]
    have hoff : w.1.1 ∈ offDiagonal := (mem_orthoComplement_repTachyonic_iff w.1).mp w.2
    ext i <;> simp [hoff.1, hoff.2, hy]

theorem mem_paraMinusSheet_repTachyonic_iff (w : orthoComplement repTachyonic) :
    w ∈ paraMinusSheet repTachyonic ↔ w.1.1.x = 0 := by
  rw [mem_paraMinusSheet_iff]
  constructor
  · intro h
    have hx := congrArg (fun u : orthoComplement repTachyonic => u.1.1.x) h
    rw [paraComplexOp_repTachyonic_apply] at hx
    ext i
    have hxi := congrFun hx i
    change w.1.1.x i = -(w.1.1.x i) at hxi
    rw [Pi.zero_apply]
    linarith
  · intro hx
    apply Subtype.ext
    apply Subtype.ext
    rw [paraComplexOp_repTachyonic_apply]
    have hoff : w.1.1 ∈ offDiagonal := (mem_orthoComplement_repTachyonic_iff w.1).mp w.2
    ext i <;> simp [hoff.1, hoff.2, hx]

/-- Every `SL₃(ℝ)` derivation from `CanonicalZornPeirceSL3Bridge` annihilates `repTachyonic`. -/
theorem sl3ToPeirceStabilizer_annihilates_repTachyonic (M : SL3) :
    (sl3ToPeirceStabilizer M).1.1 repTachyonic.1 = 0 := by
  change (sl3ToPeirceStabilizer M).1.1 (peircePlus - peirceMinus) = 0
  rw [map_sub, (sl3ToPeirceStabilizer M).2.1, (sl3ToPeirceStabilizer M).2.2, sub_zero]

/-- Every `SL₃(ℝ)` derivation preserves `repTachyonic⊥` and both 3D isotropic sheets
`T⁺` and `T⁻`, acting by `M` on `T⁺` and `-Mᵀ` on `T⁻`. -/
theorem sl3ToPeirceStabilizer_preserves_paraSheets (M : SL3) :
    (∀ w : orthoComplement repTachyonic,
      ∃ w' : orthoComplement repTachyonic,
        w'.1.1 = (sl3ToPeirceStabilizer M).1.1 w.1.1) ∧
    (∀ w ∈ paraPlusSheet repTachyonic,
      ∀ w' : orthoComplement repTachyonic,
        w'.1.1 = (sl3ToPeirceStabilizer M).1.1 w.1.1 →
        w' ∈ paraPlusSheet repTachyonic ∧
          w'.1.1.x = M.1.mulVec w.1.1.x) ∧
    (∀ w ∈ paraMinusSheet repTachyonic,
      ∀ w' : orthoComplement repTachyonic,
        w'.1.1 = (sl3ToPeirceStabilizer M).1.1 w.1.1 →
        w' ∈ paraMinusSheet repTachyonic ∧
          w'.1.1.y = (-Matrix.transpose M.1).mulVec w.1.1.y) := by
  have him (w : orthoComplement repTachyonic) :
      (sl3ToPeirceStabilizer M).1.1 w.1.1 ∈ Imaginary := by
    have hoff : w.1.1 ∈ offDiagonal := (mem_orthoComplement_repTachyonic_iff w.1).mp w.2
    have hpres := peirceStabilizer_preserves_offDiagonal (sl3ToPeirceStabilizer M) ⟨w.1.1, hoff⟩
    rw [mem_imaginary_iff]
    change ((sl3ToPeirceStabilizer M).1.1 w.1.1).a +
      ((sl3ToPeirceStabilizer M).1.1 w.1.1).b = 0
    rw [hpres.1, hpres.2, add_zero]
  have hortho (w : orthoComplement repTachyonic) :
      (⟨(sl3ToPeirceStabilizer M).1.1 w.1.1, him w⟩ : Imaginary) ∈
        orthoComplement repTachyonic := by
    rw [mem_orthoComplement_repTachyonic_iff]
    have hoff : w.1.1 ∈ offDiagonal := (mem_orthoComplement_repTachyonic_iff w.1).mp w.2
    exact peirceStabilizer_preserves_offDiagonal (sl3ToPeirceStabilizer M) ⟨w.1.1, hoff⟩
  refine ⟨fun w => ⟨⟨⟨_, him w⟩, hortho w⟩, rfl⟩, ?_, ?_⟩
  · intro w hw w' hw'
    have hoff : w.1.1 ∈ offDiagonal := (mem_orthoComplement_repTachyonic_iff w.1).mp w.2
    have hact := sl3ToPeirceStabilizer_restrictOffDiagonal_apply M ⟨w.1.1, hoff⟩
    have hx := congrArg Prod.fst hact
    have hy := congrArg Prod.snd hact
    change (restrictOffDiagonal (sl3ToPeirceStabilizer M) ⟨w.1.1, hoff⟩).1.x = M.1.mulVec w.1.1.x at hx
    change (restrictOffDiagonal (sl3ToPeirceStabilizer M) ⟨w.1.1, hoff⟩).1.y =
      (-Matrix.transpose M.1).mulVec w.1.1.y at hy
    rw [restrictOffDiagonal_apply, ← hw'] at hx hy
    have hwy : w.1.1.y = 0 := (mem_paraPlusSheet_repTachyonic_iff w).mp hw
    rw [hwy, Matrix.mulVec_zero] at hy
    exact ⟨(mem_paraPlusSheet_repTachyonic_iff w').mpr hy, hx⟩
  · intro w hw w' hw'
    have hoff : w.1.1 ∈ offDiagonal := (mem_orthoComplement_repTachyonic_iff w.1).mp w.2
    have hact := sl3ToPeirceStabilizer_restrictOffDiagonal_apply M ⟨w.1.1, hoff⟩
    have hx := congrArg Prod.fst hact
    have hy := congrArg Prod.snd hact
    change (restrictOffDiagonal (sl3ToPeirceStabilizer M) ⟨w.1.1, hoff⟩).1.x = M.1.mulVec w.1.1.x at hx
    change (restrictOffDiagonal (sl3ToPeirceStabilizer M) ⟨w.1.1, hoff⟩).1.y =
      (-Matrix.transpose M.1).mulVec w.1.1.y at hy
    rw [restrictOffDiagonal_apply, ← hw'] at hx hy
    have hwx : w.1.1.x = 0 := (mem_paraMinusSheet_repTachyonic_iff w).mp hw
    rw [hwx, Matrix.mulVec_zero] at hx
    exact ⟨(mem_paraMinusSheet_repTachyonic_iff w').mpr hx, hy⟩

/-! ### Isotropic null-ray self-orthogonality for `Q34 v = 0, v ≠ 0` -/

/-- Every null vector `v` (`Q34 v = 0`) is isotropic in its own orthogonal complement `v ∈ v⊥`. -/
theorem mem_orthoComplement_self_of_null {v : Imaginary} (hnull : Q34 v = 0) :
    v ∈ orthoComplement v := by
  rw [mem_orthoComplement_iff, imaginaryPolarBilin_apply]
  have hq := Q34_apply_polar v
  rw [hnull] at hq
  linarith

/-! ## Section 5: Null-Ray Index-2 Nilpotency & Drazin Characterization -/

/-- Left multiplication by an imaginary split octonion as an endomorphism of `CanonicalZorn`. -/
noncomputable def leftMulEnd (v : Imaginary) : Module.End ℝ CZ :=
  leftMultiplication v.1

/-- Right multiplication by an imaginary split octonion as an endomorphism of `CanonicalZorn`. -/
noncomputable def rightMulEnd (v : Imaginary) : Module.End ℝ CZ :=
  fullRightMulLinear v.1

@[simp] theorem leftMulEnd_apply (v : Imaginary) (Z : CZ) :
    leftMulEnd v Z = v.1 * Z := rfl

@[simp] theorem rightMulEnd_apply (v : Imaginary) (Z : CZ) :
    rightMulEnd v Z = Z * v.1 := rfl

theorem leftMulEnd_eq_imaginaryLeftMul (v : Imaginary) :
    leftMulEnd v = imaginaryLeftMul v := by
  apply LinearMap.ext
  intro _
  rfl

/-- On the imaginary hyperplane, `Q34 v = 0` iff `v.1 * v.1 = 0`. -/
theorem v_sq_zero_iff_Q34_zero (v : Imaginary) :
    v.1 * v.1 = 0 ↔ Q34 v = 0 := by
  rw [Q34_apply, ← mem_normLevel_iff 0]
  exact (mem_null_iff_square_zero v).symm

theorem leftMulEnd_ne_zero {v : Imaginary} (hv : v ≠ 0) :
    leftMulEnd v ≠ 0 := by
  intro h0
  apply hv
  apply Subtype.ext
  have h1 := LinearMap.congr_fun h0 (1 : CZ)
  rw [leftMulEnd_apply, mul_one] at h1
  exact h1

theorem rightMulEnd_ne_zero {v : Imaginary} (hv : v ≠ 0) :
    rightMulEnd v ≠ 0 := by
  intro h0
  apply hv
  apply Subtype.ext
  have h1 := LinearMap.congr_fun h0 (1 : CZ)
  rw [rightMulEnd_apply, one_mul] at h1
  exact h1

theorem leftMulEnd_sq_zero {v : Imaginary} (hnull : Q34 v = 0) :
    leftMulEnd v * leftMulEnd v = 0 := by
  rw [leftMulEnd_eq_imaginaryLeftMul, imaginaryLeftMul_sq_eq_zero_iff_mem_null,
    mem_normLevel_iff, ← Q34_apply]
  exact hnull

theorem rightMulEnd_sq_zero {v : Imaginary} (hnull : Q34 v = 0) :
    rightMulEnd v * rightMulEnd v = 0 := by
  apply LinearMap.ext
  intro Z
  rw [Module.End.mul_apply]
  change (Z * v.1) * v.1 = 0
  rw [canonical_right_alternative, (v_sq_zero_iff_Q34_zero v).mpr hnull,
    InfoGeometry.Algebra.Zorn.CanonicalVectorMatrixBridge.mul_zero]

/-- For nonzero null `v`, `finrank (ker (leftMulEnd v)) = 4`. -/
theorem leftMulEnd_ker_finrank {v : Imaginary} (hv0 : v ≠ 0) (hnull : Q34 v = 0) :
    Module.finrank ℝ (LinearMap.ker (leftMulEnd v)) = 4 := by
  apply canonical_leftKernel_finrank
  · intro h
    apply hv0
    exact Subtype.ext h
  · change v.1.a * v.1.b - ZornMatrix.dot v.1.x v.1.y = 0
    have hq : InfoGeometry.Algebra.Zorn.ZornMatrix.detZ realCrossProduct3 v.1 = 0 := by
      rw [← Q34_apply]
      exact hnull
    exact hq

/-- For nonzero null `v`, `range (leftMulEnd v) = ker (leftMulEnd v)` (four `2×2` Jordan blocks). -/
theorem leftMulEnd_range_eq_ker {v : Imaginary} (hv0 : v ≠ 0) (hnull : Q34 v = 0) :
    LinearMap.range (leftMulEnd v) = LinearMap.ker (leftMulEnd v) := by
  letI : FiniteDimensional ℝ CZ :=
    FiniteDimensional.of_finrank_eq_succ SplitOctonionQuaternionZornCoordinates.canonicalZorn_finrank
  have hle : LinearMap.range (leftMulEnd v) ≤ LinearMap.ker (leftMulEnd v) := by
    rintro y ⟨x, rfl⟩
    change leftMulEnd v (leftMulEnd v x) = 0
    have hsq := leftMulEnd_sq_zero hnull
    exact LinearMap.congr_fun hsq x
  apply Submodule.eq_of_le_of_finrank_eq hle
  have hrk := LinearMap.finrank_range_add_finrank_ker (leftMulEnd v)
  rw [leftMulEnd_ker_finrank hv0 hnull, SplitOctonionQuaternionZornCoordinates.canonicalZorn_finrank] at hrk
  rw [leftMulEnd_ker_finrank hv0 hnull]
  omega

/-- For nonzero null `v`, `finrank (ker (rightMulEnd v)) = 4`. -/
theorem rightMulEnd_ker_finrank {v : Imaginary} (hv0 : v ≠ 0) (hnull : Q34 v = 0) :
    Module.finrank ℝ (LinearMap.ker (rightMulEnd v)) = 4 :=
  fullRightMul_ker_finrank hv0 (by rw [mem_normLevel_iff, ← Q34_apply]; exact hnull)

/-- For nonzero null `v`, `range (rightMulEnd v) = ker (rightMulEnd v)`. -/
theorem rightMulEnd_range_eq_ker {v : Imaginary} (hv0 : v ≠ 0) (hnull : Q34 v = 0) :
    LinearMap.range (rightMulEnd v) = LinearMap.ker (rightMulEnd v) :=
  fullRightMul_range_eq_ker hv0 (by rw [mem_normLevel_iff, ← Q34_apply]; exact hnull)

/-! ### Exact Drazin Index-2 Characterization -/

theorem leftMulEnd_isDrazinInverse_zero_two {v : Imaginary} (hnull : Q34 v = 0) :
    IsDrazinInverse (leftMulEnd v) 0 2 := by
  refine IsDrazinInverse.mk (by simp) (by simp) ?_
  have hsq : leftMulEnd v ^ 2 = 0 := by
    rw [pow_two]
    exact leftMulEnd_sq_zero hnull
  rw [hsq, mul_zero]

theorem leftMulEnd_drazin_three_zero_eq_two {v : Imaginary} (hnull : Q34 v = 0) :
    leftMulEnd v ^ 3 * 0 = leftMulEnd v ^ 2 :=
  (leftMulEnd_isDrazinInverse_zero_two hnull).power

theorem leftMulEnd_not_isDrazinInverse_one {v : Imaginary}
    (hv0 : v ≠ 0) (hnull : Q34 v = 0) (d : Module.End ℝ CZ) :
    ¬ IsDrazinInverse (leftMulEnd v) d 1 := by
  intro hd
  have hpow := hd.power
  have hsq : leftMulEnd v ^ 2 = 0 := by
    rw [pow_two]
    exact leftMulEnd_sq_zero hnull
  rw [show (1 + 1 : ℕ) = 2 by rfl, hsq, zero_mul, pow_one] at hpow
  exact leftMulEnd_ne_zero hv0 hpow.symm

theorem leftMulEnd_not_isDrazinInverse_zero {v : Imaginary}
    (hv0 : v ≠ 0) (hnull : Q34 v = 0) (d : Module.End ℝ CZ) :
    ¬ IsDrazinInverse (leftMulEnd v) d 0 := by
  intro hd
  have hpow := hd.power
  rw [zero_add, pow_one, pow_zero] at hpow
  have hL : leftMulEnd v * (leftMulEnd v * d) = leftMulEnd v := by
    rw [hpow, show (1 : Module.End ℝ CZ) = LinearMap.id from rfl]
    exact LinearMap.comp_id _
  rw [← mul_assoc, leftMulEnd_sq_zero hnull, zero_mul] at hL
  exact leftMulEnd_ne_zero hv0 hL.symm

theorem leftMulEnd_drazinIndex_exact {v : Imaginary}
    (hv0 : v ≠ 0) (hnull : Q34 v = 0)
    (d : Module.End ℝ CZ) (k : ℕ)
    (h : IsDrazinInverse (leftMulEnd v) d k) :
    d = 0 ∧ 2 ≤ k := by
  refine ⟨IsDrazinInverse.unique_of_indices h (leftMulEnd_isDrazinInverse_zero_two hnull), ?_⟩
  by_contra hlt
  have hk : k = 0 ∨ k = 1 := by omega
  rcases hk with rfl | rfl
  · exact leftMulEnd_not_isDrazinInverse_zero hv0 hnull d h
  · exact leftMulEnd_not_isDrazinInverse_one hv0 hnull d h

theorem leftMulEnd_drazinNilp_eq_self (v : Imaginary) :
    drazinNilp (leftMulEnd v) 0 = leftMulEnd v := by
  simp [drazinNilp]

theorem rightMulEnd_isDrazinInverse_zero_two {v : Imaginary} (hnull : Q34 v = 0) :
    IsDrazinInverse (rightMulEnd v) 0 2 := by
  refine IsDrazinInverse.mk (by simp) (by simp) ?_
  have hsq : rightMulEnd v ^ 2 = 0 := by
    rw [pow_two]
    exact rightMulEnd_sq_zero hnull
  rw [hsq, mul_zero]

theorem rightMulEnd_not_isDrazinInverse_one {v : Imaginary}
    (hv0 : v ≠ 0) (hnull : Q34 v = 0) (d : Module.End ℝ CZ) :
    ¬ IsDrazinInverse (rightMulEnd v) d 1 := by
  intro hd
  have hpow := hd.power
  have hsq : rightMulEnd v ^ 2 = 0 := by
    rw [pow_two]
    exact rightMulEnd_sq_zero hnull
  rw [show (1 + 1 : ℕ) = 2 by rfl, hsq, zero_mul, pow_one] at hpow
  exact rightMulEnd_ne_zero hv0 hpow.symm

theorem rightMulEnd_not_isDrazinInverse_zero {v : Imaginary}
    (hv0 : v ≠ 0) (hnull : Q34 v = 0) (d : Module.End ℝ CZ) :
    ¬ IsDrazinInverse (rightMulEnd v) d 0 := by
  intro hd
  have hpow := hd.power
  rw [zero_add, pow_one, pow_zero] at hpow
  have hR : rightMulEnd v * (rightMulEnd v * d) = rightMulEnd v := by
    rw [hpow, show (1 : Module.End ℝ CZ) = LinearMap.id from rfl]
    exact LinearMap.comp_id _
  rw [← mul_assoc, rightMulEnd_sq_zero hnull, zero_mul] at hR
  exact rightMulEnd_ne_zero hv0 hR.symm

theorem rightMulEnd_drazinIndex_exact {v : Imaginary}
    (hv0 : v ≠ 0) (hnull : Q34 v = 0)
    (d : Module.End ℝ CZ) (k : ℕ)
    (h : IsDrazinInverse (rightMulEnd v) d k) :
    d = 0 ∧ 2 ≤ k := by
  refine ⟨IsDrazinInverse.unique_of_indices h (rightMulEnd_isDrazinInverse_zero_two hnull), ?_⟩
  by_contra hlt
  have hk : k = 0 ∨ k = 1 := by omega
  rcases hk with rfl | rfl
  · exact rightMulEnd_not_isDrazinInverse_zero hv0 hnull d h
  · exact rightMulEnd_not_isDrazinInverse_one hv0 hnull d h

theorem rightMulEnd_drazinNilp_eq_self (v : Imaginary) :
    drazinNilp (rightMulEnd v) 0 = rightMulEnd v := by
  simp [drazinNilp]

end InfoGeometry.Lie.SplitOctonionNormOrbits

end
