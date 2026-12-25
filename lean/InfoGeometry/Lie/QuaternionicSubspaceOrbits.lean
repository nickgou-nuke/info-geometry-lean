/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import InfoGeometry.Lie.G22StabilizerHorizonBridge
import InfoGeometry.Lie.SplitOctonionNormOrbits
import InfoGeometry.Lie.CanonicalZornPeirceSL3Bridge
import InfoGeometry.Lie.CanonicalZornPeirceStabilizer
import InfoGeometry.Lie.SplitOctonionImaginaryAction
import InfoGeometry.Lie.SplitOctonionImaginaryThreeForm
import InfoGeometry.Canonical.Barbaresco2020Souriau
import Mathlib.Algebra.Lie.SkewAdjoint
import Mathlib.Algebra.Lie.OfAssociative
import Mathlib.Algebra.Lie.Subalgebra
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.LinearAlgebra.Dimension.Finrank

/-!
# Harvey–Lawson 3D Associative Quaternionic Sub-Planes and $\mathfrak{g}_{2(2)}$ Stabilizers

This module resolves the dimension reconciliation between Wigner's 3-dimensional Little Groups
($\mathfrak{so}(3)$, $\mathfrak{e}(2)$, $\mathfrak{so}(2,1)$) and the 8- / 9-dimensional
single-vector / single-ray stabilizers inside $\mathfrak{g}_{2(2)} = \operatorname{Der}(\mathbb{O}')$
($\mathfrak{su}(2,1)$, $\mathfrak{sl}(3,\mathbb{R})$, and the 9D maximal parabolic):

1. **Harvey–Lawson 3D associative sub-planes (`IsAssociativeSubplane`)**:
   - `subplaneH` ($\mathbb{H}$, definite signature $(3,0)$): `span {U 0 - V 0, U 1 - V 1, U 2 - V 2}`
   - `subplaneHNull` ($\mathbb{H}_{\mathrm{null}}$, degenerate signature $(1,0,2)$):
     `span {U 0 - V 0, U 1, V 2}`, with 2D null radical `span {U 1, V 2}` (`IsNullLine`)
     and exact $E(2)$-type multiplication.
   - `subplaneHPrime` ($\mathbb{H}'$, split signature $(1,2)$):
     `span {E11 - E22, U 0, V 0}`, with $\mathbb{R}\cdot 1 \oplus \mathbb{H}' \cong M_2(\mathbb{R})$.
2. **8D / 9D single-vector & single-ray stabilizers**:
   - `vecStabilizer (imU 0 - imV 0)` (`dim = 8`, `≃ₗ⁅ℝ⁆ su21`)
   - `vecStabilizer imE11SubE22` (`dim = 8`, `= peirceStabilizer`, `≃ₗ⁅ℝ⁆ sl3Subalgebra`)
   - `vecStabilizer (imU 0)` (`dim = 8`), `rayStabilizer (imU 0)` (`dim = 9`),
     and `contactParabolic = g22GradeSubmodule 0 ⊔ g22GradeSubmodule 1 ⊔ g22GradeSubmodule 2`
     (`dim = 9`, stabilizing the 2D null line `span {imU 1, imV 2}`).
3. **Pointwise, setwise, and restricted stabilizers of sub-planes**:
   - `subplaneH`: pointwise dim `3` (`≃ₗ⁅ℝ⁆ SO3`), setwise dim `6`, restriction image dim `3` (`≃ₗ⁅ℝ⁆ SO3`).
   - `subplaneHNull`: pointwise dim `3` (`≃ₗ⁅ℝ⁆ heis3`), setwise dim `7`, intrinsic unimodular
     `unimodSetwiseStabilizerHNull` dim `6`, restriction image dim `3` (`≃ₗ⁅ℝ⁆ E2`), plus the
     4D Nappi–Witten central extension `[nwP1, nwP2] = 12 • rootDerivation 12`.
   - `subplaneHPrime`: pointwise dim `3` (`≃ₗ⁅ℝ⁆ SO21`), setwise dim `6`, restriction image dim `3` (`≃ₗ⁅ℝ⁆ SO21`).
4. **Paradox-resolution reductions**:
   Two-vector intersections cut `8 → 3` (`subplaneH`, `subplaneHPrime`) and `9 → 3` (`subplaneHNull`),
   whereas `(E11 - E22, U 0)` only reduces `8 → 5`.
-/

noncomputable section

namespace InfoGeometry.Lie.QuaternionicSubspaceOrbits

open scoped BigOperators Matrix
open InfoGeometry.Canonical
open InfoGeometry.Algebra.Zorn.KingdonCanonicalBridge
open InfoGeometry.Canonical.ZornMatrix
open InfoGeometry.Algebra.ZornVectorMatrix hiding
  add_zero sub_self neg_mul smul_zero add_smul smul_add mul_neg sub_zero
open InfoGeometry.Algebra.ZornVec3
open InfoGeometry.Algebra.Zorn.CanonicalVectorMatrixBridge
open InfoGeometry.Lie.CanonicalZornDerivation
open InfoGeometry.Lie.CanonicalZornDerivationDimension
open InfoGeometry.Lie.CanonicalZornCartanAdjointRootDecomposition
open InfoGeometry.Lie.CanonicalZornPeirceStabilizer
open InfoGeometry.Lie.CanonicalZornPeirceSL3Bridge
open InfoGeometry.Lie.SplitOctonionImaginaryAction
open InfoGeometry.Lie.SplitOctonionImaginaryThreeForm
open InfoGeometry.Lie.G22StabilizerHorizonBridge
open InfoGeometry.Lie.SplitOctonionNormOrbits

abbrev Der := CanonicalZornCartanAdjointRootDecomposition.Der
abbrev CZ := InfoGeometry.Canonical.ZornMatrix ℝ
abbrev VZ := InfoGeometry.Algebra.ZornVectorMatrix ℝ
abbrev EndCZ := InfoGeometry.Lie.CanonicalZornDerivation.EndCZ
abbrev Imaginary := SplitOctonionImaginaryAction.Imaginary

attribute [local instance 100] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

/-! ### Internal Coordinate Helpers -/

private theorem vz_sub_a (X Y : InfoGeometry.Algebra.ZornVectorMatrix ℝ) :
    (X - Y).a = X.a - Y.a := rfl
private theorem vz_sub_b (X Y : InfoGeometry.Algebra.ZornVectorMatrix ℝ) :
    (X - Y).b = X.b - Y.b := rfl
private theorem vz_sub_v (X Y : InfoGeometry.Algebra.ZornVectorMatrix ℝ) (i : Fin 3) :
    (X - Y).v i = X.v i - Y.v i := rfl
private theorem vz_sub_w (X Y : InfoGeometry.Algebra.ZornVectorMatrix ℝ) (i : Fin 3) :
    (X - Y).w i = X.w i - Y.w i := rfl

private theorem canonicalVectorEquiv_der_apply (D : Der) (X : CZ) :
    canonicalVectorEquiv (D.1 X) =
      parameterAction (canonicalParameterLinearEquiv.symm D) (canonicalVectorEquiv X) := by
  conv_lhs => rw [← canonicalParameterLinearEquiv.apply_symm_apply D]
  change canonicalVectorEquiv
    (vectorToCanonicalEnd (parameterDerivation (canonicalParameterLinearEquiv.symm D)) X) = _
  rw [vectorToCanonicalEnd_apply, Equiv.apply_symm_apply]
  rfl

private theorem der_apply_mem_imaginary (D : Der) (Z : CZ) : D.1 Z ∈ Imaginary := by
  rw [mem_imaginary_iff]
  change (D.1 Z).a + (D.1 Z).b = 0
  have ha : (D.1 Z).a = (canonicalVectorEquiv (D.1 Z)).a := rfl
  have hb : (D.1 Z).b = (canonicalVectorEquiv (D.1 Z)).b := rfl
  rw [ha, hb, canonicalVectorEquiv_der_apply]
  simp [parameterAction]

private theorem derivation_maps_one_zero (D : Der) : D.1 (1 : CZ) = 0 := by
  have h := D.2 (1 : CZ) (1 : CZ)
  have h2 : D.1 (1 : CZ) + D.1 (1 : CZ) = D.1 (1 : CZ) := by
    simpa only [InfoGeometry.Algebra.Zorn.CanonicalVectorMatrixBridge.mul_one,
      InfoGeometry.Algebra.Zorn.CanonicalVectorMatrixBridge.one_mul] using h.symm
  calc
    D.1 (1 : CZ) = (D.1 (1 : CZ) + D.1 (1 : CZ)) - D.1 (1 : CZ) := by abel
    _ = D.1 (1 : CZ) - D.1 (1 : CZ) := by rw [h2]
    _ = 0 := sub_self _

private theorem parameterLinearEquiv_bracket_coord (p q : Params) (k : Fin 14) :
    (canonicalParameterLinearEquiv.symm
      ⁅canonicalParameterLinearEquiv p, canonicalParameterLinearEquiv q⁆) k =
      (derivationParameters (InfoGeometry.Algebra.ZornVectorMatrix.Derivation.bracket
        (parameterDerivation p) (parameterDerivation q))) k := by
  change (parameterLinearEquiv.symm (vectorCanonicalLinearEquiv.symm
      ⁅vectorCanonicalLieEquiv (parameterDerivation p),
       vectorCanonicalLieEquiv (parameterDerivation q)⁆)) k = _
  rw [← vectorCanonicalLieEquiv.map_lie]
  rfl

private theorem rootDerivation_decomp_local (D : Der) :
    D = ∑ j : Fin 14, (canonicalParameterLinearEquiv.symm D) j • rootDerivation j := by
  let p := canonicalParameterLinearEquiv.symm D
  have hp : p = ∑ j : Fin 14, p j • parameterUnit j := by
    funext i
    simp [parameterUnit]
  calc
    D = canonicalParameterLinearEquiv p := (canonicalParameterLinearEquiv.apply_symm_apply D).symm
    _ = canonicalParameterLinearEquiv (∑ j : Fin 14, p j • parameterUnit j) :=
      congrArg canonicalParameterLinearEquiv hp
    _ = ∑ j : Fin 14, p j • rootDerivation j := by
      simp [rootDerivation, map_sum, map_smul]

private theorem imaginary_add_val (X Y : Imaginary) : (X + Y).1 = X.1 + Y.1 := rfl
private theorem imaginary_sub_val (X Y : Imaginary) : (X - Y).1 = X.1 - Y.1 := rfl
private theorem imaginary_neg_val (X : Imaginary) : (-X).1 = -X.1 := rfl
private theorem imaginary_smul_val (r : ℝ) (X : Imaginary) : (r • X).1 = r • X.1 := rfl

private theorem algEquiv_lie_map {A B : Type*} [Ring A] [Ring B] [Algebra ℝ A] [Algebra ℝ B]
    (e : A ≃ₐ[ℝ] B) (x y : A) :
    e ⁅x, y⁆ = ⁅e x, e y⁆ := by
  change e (x * y - y * x) = e x * e y - e y * e x
  rw [map_sub, map_mul, map_mul]

/-! ## Section 1: Harvey–Lawson 3D Associative Sub-Planes -/

/-- A 3-dimensional subspace `W ≤ Imaginary` is a Harvey–Lawson associative sub-plane if
it has dimension 3, is closed under `imaginaryCross` (so `ℝ·1 ⊕ W` is multiplicatively closed),
and the Zorn associator vanishes identically on `W`. -/
def IsAssociativeSubplane (W : Submodule ℝ Imaginary) : Prop :=
  Module.finrank ℝ W = 3 ∧
  (∀ x ∈ W, ∀ y ∈ W, imaginaryCross x y ∈ W) ∧
  (∀ x ∈ W, ∀ y ∈ W, ∀ z ∈ W, (x.1 * y.1) * z.1 - x.1 * (y.1 * z.1) = 0)

/-! ### 1.1 The definite associative sub-plane `subplaneH` (`H`, signature `(3, 0)`) -/

/-- The canonical positive-definite 3D associative sub-plane
`ℍ = span {U 0 - V 0, U 1 - V 1, U 2 - V 2}`. -/
def subplaneH : Submodule ℝ Imaginary :=
  Submodule.span ℝ ({imU 0 - imV 0, imU 1 - imV 1, imU 2 - imV 2} : Set Imaginary)

theorem mem_subplaneH_iff (X : Imaginary) :
    X ∈ subplaneH ↔ X.1.a = 0 ∧ X.1.b = 0 ∧ X.1.y = -X.1.x := by
  constructor
  · intro hX
    unfold subplaneH at hX
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hX
    · intro y hy
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hy
      rcases hy with rfl | rfl | rfl
      · refine ⟨by simp [imU, imV, chiralUpperBasis, chiralLowerBasis],
          by simp [imU, imV, chiralUpperBasis, chiralLowerBasis], ?_⟩
        funext i; fin_cases i <;>
          simp [imU, imV, chiralUpperBasis, chiralLowerBasis, Pi.single_apply]
      · refine ⟨by simp [imU, imV, chiralUpperBasis, chiralLowerBasis],
          by simp [imU, imV, chiralUpperBasis, chiralLowerBasis], ?_⟩
        funext i; fin_cases i <;>
          simp [imU, imV, chiralUpperBasis, chiralLowerBasis, Pi.single_apply]
      · refine ⟨by simp [imU, imV, chiralUpperBasis, chiralLowerBasis],
          by simp [imU, imV, chiralUpperBasis, chiralLowerBasis], ?_⟩
        funext i; fin_cases i <;>
          simp [imU, imV, chiralUpperBasis, chiralLowerBasis, Pi.single_apply]
    · exact ⟨rfl, rfl, by funext i; simp⟩
    · rintro u v _ _ ⟨hua, hub, huy⟩ ⟨hva, hvb, hvy⟩
      refine ⟨by simp [hua, hva], by simp [hub, hvb], ?_⟩
      funext i
      have hyu := congrFun huy i
      have hyv := congrFun hvy i
      change u.1.y i + v.1.y i = -(u.1.x i + v.1.x i)
      simp only [Pi.neg_apply] at hyu hyv
      linarith
    · rintro r u _ ⟨hua, hub, huy⟩
      refine ⟨by simp [hua], by simp [hub], ?_⟩
      funext i
      have hyu := congrFun huy i
      change r * u.1.y i = -(r * u.1.x i)
      simp only [Pi.neg_apply] at hyu
      rw [hyu, _root_.mul_neg]
  · rintro ⟨ha, hb, hy⟩
    have hsum : X = (X.1.x 0) • (imU 0 - imV 0) + (X.1.x 1) • (imU 1 - imV 1) +
        (X.1.x 2) • (imU 2 - imV 2) := by
      apply Subtype.ext
      apply ZornMatrix.ext
      · simp [ha, imU, imV, chiralUpperBasis, chiralLowerBasis]
      · simp [hb, imU, imV, chiralUpperBasis, chiralLowerBasis]
      · funext i; fin_cases i <;>
          simp [imU, imV, chiralUpperBasis, chiralLowerBasis, Pi.single_apply]
      · funext i
        have hyi := congrFun hy i
        simp only [Pi.neg_apply] at hyi
        fin_cases i <;> rw [hyi] <;>
          simp [imU, imV, chiralUpperBasis, chiralLowerBasis, Pi.single_apply]
    rw [hsum]
    refine Submodule.add_mem _ (Submodule.add_mem _ ?_ ?_) ?_
    · exact Submodule.smul_mem _ _ (Submodule.subset_span (by simp))
    · exact Submodule.smul_mem _ _ (Submodule.subset_span (by simp))
    · exact Submodule.smul_mem _ _ (Submodule.subset_span (by simp))

def subplaneHBasisVec : Fin 3 → subplaneH
  | 0 => ⟨imU 0 - imV 0, Submodule.subset_span (by simp [subplaneH])⟩
  | 1 => ⟨imU 1 - imV 1, Submodule.subset_span (by simp [subplaneH])⟩
  | 2 => ⟨imU 2 - imV 2, Submodule.subset_span (by simp [subplaneH])⟩

private theorem subplaneHBasisVec_linearIndependent :
    LinearIndependent ℝ subplaneHBasisVec := by
  rw [Fintype.linearIndependent_iff]
  intro c hc i
  have hval := congrArg (fun u : subplaneH => u.1.1.x i) hc
  fin_cases i <;>
    simp [subplaneHBasisVec, Fin.sum_univ_three, imU, imV,
      chiralUpperBasis, chiralLowerBasis, Pi.single_apply] at hval <;>
    exact hval

private theorem subplaneHBasisVec_span :
    Submodule.span ℝ (Set.range subplaneHBasisVec) = ⊤ := by
  rw [eq_top_iff]
  intro x _
  have hx := (mem_subplaneH_iff x.1).mp x.2
  have hsum : x = (x.1.1.x 0) • subplaneHBasisVec 0 + (x.1.1.x 1) • subplaneHBasisVec 1 +
      (x.1.1.x 2) • subplaneHBasisVec 2 := by
    apply Subtype.ext; apply Subtype.ext
    apply ZornMatrix.ext
    · simp [hx.1, subplaneHBasisVec, imU, imV, chiralUpperBasis, chiralLowerBasis]
    · simp [hx.2.1, subplaneHBasisVec, imU, imV, chiralUpperBasis, chiralLowerBasis]
    · funext i; fin_cases i <;>
        simp [subplaneHBasisVec, imU, imV, chiralUpperBasis, chiralLowerBasis, Pi.single_apply]
    · funext i
      have hyi := congrFun hx.2.2 i
      simp only [Pi.neg_apply] at hyi
      fin_cases i <;> rw [hyi] <;>
        simp [subplaneHBasisVec, imU, imV, chiralUpperBasis, chiralLowerBasis,
          Pi.single_apply]
  rw [hsum]
  refine Submodule.add_mem _ (Submodule.add_mem _ ?_ ?_) ?_
  · exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨0, rfl⟩)
  · exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨1, rfl⟩)
  · exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨2, rfl⟩)

/-- Canonical orthonormal basis of `subplaneH`. -/
def subplaneHBasis : Module.Basis (Fin 3) ℝ subplaneH :=
  Module.Basis.mk subplaneHBasisVec_linearIndependent (by rw [subplaneHBasisVec_span])

@[simp] theorem subplaneHBasis_apply (i : Fin 3) :
    subplaneHBasis i = subplaneHBasisVec i :=
  Module.Basis.mk_apply _ _ i

theorem subplaneH_finrank : Module.finrank ℝ subplaneH = 3 := by
  rw [Module.finrank_eq_card_basis subplaneHBasis, Fintype.card_fin]

theorem subplaneH_pos_def (x : Imaginary) (hx : x ∈ subplaneH) (hx0 : x ≠ 0) :
    0 < Q34 x := by
  rcases (mem_subplaneH_iff x).mp hx with ⟨ha, _, hy⟩
  rw [Q34_coord, ha, hy]
  simp only [ZornMatrix.dot, Fin.sum_univ_three, Pi.neg_apply]
  have hsq : -((0 : ℝ) ^ 2) - (x.1.x 0 * -(x.1.x 0) + x.1.x 1 * -(x.1.x 1) +
      x.1.x 2 * -(x.1.x 2)) =
      x.1.x 0 ^ 2 + x.1.x 1 ^ 2 + x.1.x 2 ^ 2 := by ring
  rw [hsq]
  by_contra hle
  push_neg at hle
  have hx_zero : x.1.x 0 = 0 ∧ x.1.x 1 = 0 ∧ x.1.x 2 = 0 := by
    refine ⟨?_, ?_, ?_⟩ <;> nlinarith [sq_nonneg (x.1.x 0), sq_nonneg (x.1.x 1), sq_nonneg (x.1.x 2)]
  apply hx0
  apply Subtype.ext
  apply ZornMatrix.ext
  · exact ha
  · exact ((mem_subplaneH_iff x).mp hx).2.1
  · funext i; fin_cases i <;> simp [hx_zero]
  · funext i
    have hyi := congrFun hy i
    simp only [Pi.neg_apply] at hyi
    fin_cases i <;> simpa [hx_zero] using hyi

theorem subplaneH_hasSignature : HasSignature Q34 subplaneH 3 0 := by
  refine ⟨subplaneH, ⊥, le_rfl, bot_le, sup_bot_eq _, disjoint_bot_right, ?_,
    subplaneH_finrank, finrank_bot _ _, subplaneH_pos_def, fun _ h hx0 => absurd h hx0⟩
  intro x _ y hy
  have hy0 : y = 0 := by simpa using hy
  rw [hy0, QuadraticMap.polar_zero_right]

theorem subplaneH_isAssociativeSubplane : IsAssociativeSubplane subplaneH := by
  refine ⟨subplaneH_finrank, ?_, ?_⟩
  · intro x hx y hy
    rcases (mem_subplaneH_iff x).mp hx with ⟨hxa, hxb, hxy⟩
    rcases (mem_subplaneH_iff y).mp hy with ⟨hya, hyb, hyy⟩
    rw [mem_subplaneH_iff]
    refine ⟨?_, ?_, ?_⟩
    · simp only [imaginaryCross, ZornMatrix.smul_a, ZornMatrix.sub_def, ZornMatrix.mul_def,
        ZornMatrix.mul, hxa, hxb, hya, hyb, hxy, hyy, ZornMatrix.dot, Fin.sum_univ_three,
        Pi.neg_apply]
      ring_nf
    · simp only [imaginaryCross, ZornMatrix.smul_b, ZornMatrix.sub_def, ZornMatrix.mul_def,
        ZornMatrix.mul, hxa, hxb, hya, hyb, hxy, hyy, ZornMatrix.dot, Fin.sum_univ_three,
        Pi.neg_apply]
      ring_nf
    · funext i
      simp only [Pi.neg_apply, imaginaryCross, ZornMatrix.smul_x, ZornMatrix.smul_y,
        ZornMatrix.sub_def, ZornMatrix.mul_def, ZornMatrix.mul,
        hxa, hxb, hya, hyb, hxy, hyy, ZornMatrix.cross]
      fin_cases i <;> simp <;> ring
  · intro x hx y hy z hz
    rcases (mem_subplaneH_iff x).mp hx with ⟨hxa, hxb, hxy⟩
    rcases (mem_subplaneH_iff y).mp hy with ⟨hya, hyb, hyy⟩
    rcases (mem_subplaneH_iff z).mp hz with ⟨hza, hzb, hzy⟩
    apply ZornMatrix.ext
    · simp only [ZornMatrix.sub_def, ZornMatrix.zero_a, ZornMatrix.mul_def, ZornMatrix.mul,
        hxa, hxb, hya, hyb, hza, hzb, hxy, hyy, hzy, ZornMatrix.dot, ZornMatrix.cross,
        Fin.sum_univ_three, Pi.neg_apply]
      simp
      ring
    · simp only [ZornMatrix.sub_def, ZornMatrix.zero_b, ZornMatrix.mul_def, ZornMatrix.mul,
        hxa, hxb, hya, hyb, hza, hzb, hxy, hyy, hzy, ZornMatrix.dot, ZornMatrix.cross,
        Fin.sum_univ_three, Pi.neg_apply]
      simp
      ring
    · funext i
      fin_cases i <;>
        simp [ZornMatrix.sub_def, ZornMatrix.zero_x, ZornMatrix.mul_def, ZornMatrix.mul,
          hxa, hxb, hya, hyb, hza, hzb, hxy, hyy, hzy, ZornMatrix.dot, ZornMatrix.cross,
          Fin.sum_univ_three] <;>
        ring
    · funext i
      fin_cases i <;>
        simp [ZornMatrix.sub_def, ZornMatrix.zero_y, ZornMatrix.mul_def, ZornMatrix.mul,
          hxa, hxb, hya, hyb, hza, hzb, hxy, hyy, hzy, ZornMatrix.dot, ZornMatrix.cross,
          Fin.sum_univ_three] <;>
        ring

/-! ### 1.2 The degenerate associative sub-plane `subplaneHNull` (`H_null`, signature `(1, 0, 2)`) -/

/-- The canonical null associative 3D sub-plane
`ℍ_null = span {U 0 - V 0, U 1, V 2}` with signature `(1, 0, 2)`. -/
def subplaneHNull : Submodule ℝ Imaginary :=
  Submodule.span ℝ ({imU 0 - imV 0, imU 1, imV 2} : Set Imaginary)

/-- The 2-dimensional null radical `span {U 1, V 2} ⊂ subplaneHNull`. -/
def subplaneHNull_nullRadical : Submodule ℝ Imaginary :=
  Submodule.span ℝ ({imU 1, imV 2} : Set Imaginary)

theorem mem_subplaneHNull_iff (X : Imaginary) :
    X ∈ subplaneHNull ↔
      X.1.a = 0 ∧ X.1.b = 0 ∧ X.1.x 2 = 0 ∧ X.1.y 0 = -X.1.x 0 ∧ X.1.y 1 = 0 := by
  constructor
  · intro hX
    unfold subplaneHNull at hX
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hX
    · intro y hy
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hy
      rcases hy with rfl | rfl | rfl <;>
        simp [imU, imV, chiralUpperBasis, chiralLowerBasis, Pi.single_apply]
    · exact ⟨rfl, rfl, rfl, by simp, rfl⟩
    · rintro u v _ _ ⟨hua, hub, hux2, huy0, huy1⟩ ⟨hva, hvb, hvx2, hvy0, hvy1⟩
      refine ⟨by simp [hua, hva], by simp [hub, hvb], by simp [hux2, hvx2], ?_, by simp [huy1, hvy1]⟩
      change u.1.y 0 + v.1.y 0 = -(u.1.x 0 + v.1.x 0)
      linarith
    · rintro r u _ ⟨hua, hub, hux2, huy0, huy1⟩
      refine ⟨by simp [hua], by simp [hub], by simp [hux2], ?_, by simp [huy1]⟩
      change r * u.1.y 0 = -(r * u.1.x 0)
      rw [huy0, _root_.mul_neg]
  · rintro ⟨ha, hb, hx2, hy0, hy1⟩
    have hsum : X = (X.1.x 0) • (imU 0 - imV 0) + (X.1.x 1) • imU 1 + (X.1.y 2) • imV 2 := by
      apply Subtype.ext
      apply ZornMatrix.ext
      · simp [ha, imU, imV, chiralUpperBasis, chiralLowerBasis]
      · simp [hb, imU, imV, chiralUpperBasis, chiralLowerBasis]
      · funext i; fin_cases i <;>
          simp [hx2, imU, imV, chiralUpperBasis, chiralLowerBasis, Pi.single_apply]
      · funext i; fin_cases i <;>
          simp [hy0, hy1, imU, imV, chiralUpperBasis, chiralLowerBasis, Pi.single_apply]
    rw [hsum]
    refine Submodule.add_mem _ (Submodule.add_mem _ ?_ ?_) ?_
    · exact Submodule.smul_mem _ _ (Submodule.subset_span (by simp))
    · exact Submodule.smul_mem _ _ (Submodule.subset_span (by simp))
    · exact Submodule.smul_mem _ _ (Submodule.subset_span (by simp))

/-- Basis `(U 1, -V 2, U 0 - V 0)` of `subplaneHNull` (ordered so that `E(2)` matrices
match `Barbaresco2020Souriau.se2LieMatrix`). -/
def subplaneHNullBasisVec : Fin 3 → subplaneHNull
  | 0 => ⟨imU 1, Submodule.subset_span (by simp [subplaneHNull])⟩
  | 1 => ⟨-imV 2, Submodule.neg_mem _ (Submodule.subset_span (by simp [subplaneHNull]))⟩
  | 2 => ⟨imU 0 - imV 0, Submodule.subset_span (by simp [subplaneHNull])⟩

private theorem subplaneHNullBasisVec_linearIndependent :
    LinearIndependent ℝ subplaneHNullBasisVec := by
  rw [Fintype.linearIndependent_iff]
  intro c hc i
  fin_cases i
  · have h := congrArg (fun u : subplaneHNull => u.1.1.x 1) hc
    simp [subplaneHNullBasisVec, Fin.sum_univ_three, imU, imV,
      chiralUpperBasis, chiralLowerBasis, Pi.single_apply] at h
    exact h
  · have h := congrArg (fun u : subplaneHNull => u.1.1.y 2) hc
    simp [subplaneHNullBasisVec, Fin.sum_univ_three, imU, imV,
      chiralUpperBasis, chiralLowerBasis, Pi.single_apply] at h
    exact h
  · have h := congrArg (fun u : subplaneHNull => u.1.1.x 0) hc
    simp [subplaneHNullBasisVec, Fin.sum_univ_three, imU, imV,
      chiralUpperBasis, chiralLowerBasis, Pi.single_apply] at h
    exact h

private theorem subplaneHNullBasisVec_span :
    Submodule.span ℝ (Set.range subplaneHNullBasisVec) = ⊤ := by
  rw [eq_top_iff]
  intro x _
  have hx := (mem_subplaneHNull_iff x.1).mp x.2
  have hsum : x = (x.1.1.x 1) • subplaneHNullBasisVec 0 +
      (-x.1.1.y 2) • subplaneHNullBasisVec 1 +
      (x.1.1.x 0) • subplaneHNullBasisVec 2 := by
    apply Subtype.ext; apply Subtype.ext
    apply ZornMatrix.ext
    · simp [hx.1, subplaneHNullBasisVec, imU, imV, chiralUpperBasis, chiralLowerBasis]
    · simp [hx.2.1, subplaneHNullBasisVec, imU, imV, chiralUpperBasis, chiralLowerBasis]
    · funext i; fin_cases i <;>
        simp [hx.2.2.1, subplaneHNullBasisVec, imU, imV, chiralUpperBasis, chiralLowerBasis,
          Pi.single_apply]
    · funext i; fin_cases i <;>
        simp [hx.2.2.2.1, hx.2.2.2.2, subplaneHNullBasisVec, imU, imV,
          chiralUpperBasis, chiralLowerBasis, Pi.single_apply]
  rw [hsum]
  refine Submodule.add_mem _ (Submodule.add_mem _ ?_ ?_) ?_
  · exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨0, rfl⟩)
  · exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨1, rfl⟩)
  · exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨2, rfl⟩)

def subplaneHNullBasis : Module.Basis (Fin 3) ℝ subplaneHNull :=
  Module.Basis.mk subplaneHNullBasisVec_linearIndependent (by rw [subplaneHNullBasisVec_span])

@[simp] theorem subplaneHNullBasis_apply (i : Fin 3) :
    subplaneHNullBasis i = subplaneHNullBasisVec i :=
  Module.Basis.mk_apply _ _ i

theorem subplaneHNull_finrank : Module.finrank ℝ subplaneHNull = 3 := by
  rw [Module.finrank_eq_card_basis subplaneHNullBasis, Fintype.card_fin]

theorem subplaneHNull_Q34_restrict (c₀ c₁ c₂ : ℝ) :
    Q34 (c₀ • (imU 0 - imV 0) + c₁ • imU 1 + c₂ • imV 2) = c₀ ^ 2 := by
  rw [Q34_coord]
  simp [imU, imV, chiralUpperBasis, chiralLowerBasis, ZornMatrix.dot,
    Fin.sum_univ_three, Pi.single_apply]
  ring

theorem subplaneHNull_nullRadical_le : subplaneHNull_nullRadical ≤ subplaneHNull := by
  rw [subplaneHNull_nullRadical, Submodule.span_le]
  intro y hy
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hy
  rcases hy with rfl | rfl <;> exact Submodule.subset_span (by simp [subplaneHNull])

theorem subplaneHNull_nullRadical_isNullLine :
    IsNullLine subplaneHNull_nullRadical := by
  have h1 : imU 1 ≠ 0 := by
    intro h
    have hx := congrArg (fun X : Imaginary => X.1.x 1) h
    simp [imU, chiralUpperBasis, Pi.single_apply] at hx
  have h1null : imU 1 ∈ NormLevel 0 := by
    rw [mem_normLevel_iff]
    dsimp [InfoGeometry.Algebra.Zorn.ZornMatrix.detZ, realCrossProduct3]
    simp [imU, chiralUpperBasis, InfoGeometry.Canonical.ZornMatrix.dot, Fin.sum_univ_three]
  have h2ann : imV 2 ∈ Annihilator (imU 1) := by
    rw [mem_annihilator_iff]
    apply ZornMatrix.ext <;>
      simp [imU, imV, chiralUpperBasis, chiralLowerBasis, ZornMatrix.mul_def, ZornMatrix.mul,
        ZornMatrix.dot, ZornMatrix.cross, Pi.single_apply]
  have hLI : LinearIndependent ℝ ![imU 1, imV 2] := by
    rw [linearIndependent_fin2]
    refine ⟨?_, fun a ha => ?_⟩
    · intro h
      have hy := congrArg (fun X : Imaginary => X.1.y 2) h
      simp [imV, chiralLowerBasis, Pi.single_apply] at hy
    · have hx := congrArg (fun X : Imaginary => X.1.x 1) ha
      simp [imU, imV, chiralUpperBasis, chiralLowerBasis, Pi.single_apply] at hx
  exact annihilator_pair_span_isNullLine h1 h1null h2ann hLI

theorem subplaneHNull_nullRadical_polar_zero :
    ∀ x ∈ subplaneHNull, ∀ n ∈ subplaneHNull_nullRadical,
      imaginaryPolarBilin x n = 0 := by
  intro x hx n hn
  rcases (mem_subplaneHNull_iff x).mp hx with ⟨hxa, hxb, hxx2, hxy0, hxy1⟩
  have hn_span : n ∈ Submodule.span ℝ ({imU 1, imV 2} : Set Imaginary) := hn
  rw [Submodule.mem_span_pair] at hn_span
  rcases hn_span with ⟨c₁, c₂, rfl⟩
  rw [imaginaryPolarBilin_apply]
  unfold imaginaryPolar
  unfold InfoGeometry.Algebra.Zorn.ZornMatrix.detZ realCrossProduct3
  simp only [
    imaginary_add_val, imaginary_smul_val,
    ZornMatrix.add_a, ZornMatrix.add_b, ZornMatrix.add_x, ZornMatrix.add_y,
    ZornMatrix.smul_a, ZornMatrix.smul_b, ZornMatrix.smul_x, ZornMatrix.smul_y,
    imU_val, imV_val, chiralUpperBasis, chiralLowerBasis, ZornMatrix.dot,
    Fin.sum_univ_three, Pi.single_apply, hxa, hxb, hxx2, hxy0, hxy1]
  simp [Pi.add_apply, Pi.smul_apply, Pi.single_apply, smul_eq_mul, hxx2, hxy0, hxy1]

/-- Exact $E(2)$-type split-quaternion multiplication on `subplaneHNull` (`X₀ = U 0 - V 0`,
`N₁ = U 1`, `N₂ = V 2`). -/
theorem subplaneHNull_e2_multiplication :
    let X₀ := (imU 0 - imV 0).1
    let N₁ := (imU 1).1
    let N₂ := (imV 2).1
    X₀ * X₀ = -(1 : CZ) ∧
    N₁ * N₁ = 0 ∧
    N₂ * N₂ = 0 ∧
    N₁ * N₂ = 0 ∧
    N₂ * N₁ = 0 ∧
    X₀ * N₁ = N₂ ∧
    N₁ * X₀ = -N₂ ∧
    X₀ * N₂ = -N₁ ∧
    N₂ * X₀ = N₁ := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · apply ZornMatrix.ext <;> (try funext i; try fin_cases i) <;>
      simp [imU, imV, chiralUpperBasis, chiralLowerBasis, ZornMatrix.mul_def, ZornMatrix.mul,
        ZornMatrix.dot, ZornMatrix.cross, Fin.sum_univ_three, Pi.single_apply]
  · apply ZornMatrix.ext <;> (try funext i; try fin_cases i) <;>
      simp [imU, chiralUpperBasis, ZornMatrix.mul_def, ZornMatrix.mul, ZornMatrix.dot,
        ZornMatrix.cross, Fin.sum_univ_three, Pi.single_apply]
  · apply ZornMatrix.ext <;> (try funext i; try fin_cases i) <;>
      simp [imV, chiralLowerBasis, ZornMatrix.mul_def, ZornMatrix.mul, ZornMatrix.dot,
        ZornMatrix.cross, Fin.sum_univ_three, Pi.single_apply]
  · apply ZornMatrix.ext <;> (try funext i; try fin_cases i) <;>
      simp [imU, imV, chiralUpperBasis, chiralLowerBasis, ZornMatrix.mul_def, ZornMatrix.mul,
        ZornMatrix.dot, ZornMatrix.cross, Fin.sum_univ_three, Pi.single_apply]
  · apply ZornMatrix.ext <;> (try funext i; try fin_cases i) <;>
      simp [imU, imV, chiralUpperBasis, chiralLowerBasis, ZornMatrix.mul_def, ZornMatrix.mul,
        ZornMatrix.dot, ZornMatrix.cross, Fin.sum_univ_three, Pi.single_apply]
  · apply ZornMatrix.ext <;> (try funext i; try fin_cases i) <;>
      simp [imU, imV, chiralUpperBasis, chiralLowerBasis, ZornMatrix.mul_def, ZornMatrix.mul,
        ZornMatrix.dot, ZornMatrix.cross, Fin.sum_univ_three, Pi.single_apply]
  · apply ZornMatrix.ext <;> (try funext i; try fin_cases i) <;>
      simp [imU, imV, chiralUpperBasis, chiralLowerBasis, ZornMatrix.mul_def, ZornMatrix.mul,
        ZornMatrix.dot, ZornMatrix.cross, Fin.sum_univ_three, Pi.single_apply]
  · apply ZornMatrix.ext <;> (try funext i; try fin_cases i) <;>
      simp [imU, imV, chiralUpperBasis, chiralLowerBasis, ZornMatrix.mul_def, ZornMatrix.mul,
        ZornMatrix.dot, ZornMatrix.cross, Fin.sum_univ_three, Pi.single_apply]
  · apply ZornMatrix.ext <;> (try funext i; try fin_cases i) <;>
      simp [imU, imV, chiralUpperBasis, chiralLowerBasis, ZornMatrix.mul_def, ZornMatrix.mul,
        ZornMatrix.dot, ZornMatrix.cross, Fin.sum_univ_three, Pi.single_apply]

theorem subplaneHNull_isAssociativeSubplane : IsAssociativeSubplane subplaneHNull := by
  refine ⟨subplaneHNull_finrank, ?_, ?_⟩
  · intro x hx y hy
    rcases (mem_subplaneHNull_iff x).mp hx with ⟨hxa, hxb, hxx2, hxy0, hxy1⟩
    rcases (mem_subplaneHNull_iff y).mp hy with ⟨hya, hyb, hyx2, hyy0, hyy1⟩
    rw [mem_subplaneHNull_iff]
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · simp only [imaginaryCross, ZornMatrix.smul_a, ZornMatrix.sub_def, ZornMatrix.mul_def,
        ZornMatrix.mul, hxa, hxb, hya, hyb, hxx2, hyx2, hxy0, hyy0, hxy1, hyy1, ZornMatrix.dot]
      <;> ring
    · simp only [imaginaryCross, ZornMatrix.smul_b, ZornMatrix.sub_def, ZornMatrix.mul_def,
        ZornMatrix.mul, hxa, hxb, hya, hyb, hxx2, hyx2, hxy0, hyy0, hxy1, hyy1, ZornMatrix.dot]
      <;> ring
    · simp [imaginaryCross, ZornMatrix.smul_x, ZornMatrix.sub_def, ZornMatrix.mul_def, ZornMatrix.mul,
        hxa, hxb, hya, hyb, hxx2, hyx2, hxy0, hyy0, hxy1, hyy1, ZornMatrix.cross]
    · simp [imaginaryCross, ZornMatrix.smul_y, ZornMatrix.sub_def, ZornMatrix.mul_def, ZornMatrix.mul,
        hxa, hxb, hya, hyb, hxx2, hyx2, hxy0, hyy0, hxy1, hyy1, ZornMatrix.cross]
      <;> ring
    · simp [imaginaryCross, ZornMatrix.smul_y, ZornMatrix.sub_def, ZornMatrix.mul_def, ZornMatrix.mul,
        hxa, hxb, hya, hyb, hxx2, hyx2, hxy0, hyy0, hxy1, hyy1, ZornMatrix.cross]
  · intro x hx y hy z hz
    rcases (mem_subplaneHNull_iff x).mp hx with ⟨hxa, hxb, hxx2, hxy0, hxy1⟩
    rcases (mem_subplaneHNull_iff y).mp hy with ⟨hya, hyb, hyx2, hyy0, hyy1⟩
    rcases (mem_subplaneHNull_iff z).mp hz with ⟨hza, hzb, hzx2, hzy0, hzy1⟩
    apply ZornMatrix.ext
    · simp only [ZornMatrix.sub_def, ZornMatrix.zero_a, ZornMatrix.mul_def, ZornMatrix.mul,
        hxa, hxb, hya, hyb, hza, hzb, hxx2, hyx2, hzx2, hxy0, hyy0, hzy0, hxy1, hyy1, hzy1,
        ZornMatrix.dot, ZornMatrix.cross, Fin.sum_univ_three]
      simp <;> ring
    · simp only [ZornMatrix.sub_def, ZornMatrix.zero_b, ZornMatrix.mul_def, ZornMatrix.mul,
        hxa, hxb, hya, hyb, hza, hzb, hxx2, hyx2, hzx2, hxy0, hyy0, hzy0, hxy1, hyy1, hzy1,
        ZornMatrix.dot, ZornMatrix.cross, Fin.sum_univ_three]
      simp <;> ring
    · funext i; fin_cases i <;>
        simp [ZornMatrix.sub_def, ZornMatrix.zero_x, ZornMatrix.mul_def, ZornMatrix.mul,
          hxa, hxb, hya, hyb, hza, hzb, hxx2, hyx2, hzx2, hxy0, hyy0, hzy0, hxy1, hyy1, hzy1,
          ZornMatrix.dot, ZornMatrix.cross, Fin.sum_univ_three] <;>
        ring
    · funext i; fin_cases i <;>
        simp [ZornMatrix.sub_def, ZornMatrix.zero_y, ZornMatrix.mul_def, ZornMatrix.mul,
          hxa, hxb, hya, hyb, hza, hzb, hxx2, hyx2, hzx2, hxy0, hyy0, hzy0, hxy1, hyy1, hzy1,
          ZornMatrix.dot, ZornMatrix.cross, Fin.sum_univ_three] <;>
        ring

/-! ### 1.3 The split associative sub-plane `subplaneHPrime` (`H'`, signature `(1, 2)`, `ℝ·1 ⊕ H' ≅ M₂(ℝ)`) -/

/-- The canonical split-signature `(1, 2)` 3D associative sub-plane
`ℍ' = span {E11 - E22, U 0, V 0}`. -/
def subplaneHPrime : Submodule ℝ Imaginary :=
  Submodule.span ℝ ({imE11SubE22, imU 0, imV 0} : Set Imaginary)

theorem mem_subplaneHPrime_iff (X : Imaginary) :
    X ∈ subplaneHPrime ↔
      X.1.x 1 = 0 ∧ X.1.x 2 = 0 ∧ X.1.y 1 = 0 ∧ X.1.y 2 = 0 := by
  have hb : X.1.b = -X.1.a := by
    have ht : realZornTrace X.1 = 0 := (mem_imaginary_iff X.1).mp X.2
    change X.1.a + X.1.b = 0 at ht
    linarith
  constructor
  · intro hX
    unfold subplaneHPrime at hX
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hX
    · intro y hy
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hy
      rcases hy with rfl | rfl | rfl <;>
        simp [imE11SubE22, peircePlus, peirceMinus, imU, imV,
          chiralUpperBasis, chiralLowerBasis, Pi.single_apply]
    · exact ⟨rfl, rfl, rfl, rfl⟩
    · rintro u v _ _ ⟨hx1, hx2, hy1, hy2⟩ ⟨gx1, gx2, gy1, gy2⟩
      exact ⟨by simp [hx1, gx1], by simp [hx2, gx2], by simp [hy1, gy1], by simp [hy2, gy2]⟩
    · rintro r u _ ⟨hx1, hx2, hy1, hy2⟩
      exact ⟨by simp [hx1], by simp [hx2], by simp [hy1], by simp [hy2]⟩
  · rintro ⟨hx1, hx2, hy1, hy2⟩
    have hsum : X = X.1.a • imE11SubE22 + (X.1.x 0) • imU 0 + (X.1.y 0) • imV 0 := by
      apply Subtype.ext
      apply ZornMatrix.ext
      · simp [imE11SubE22, peircePlus, peirceMinus, imU, imV, chiralUpperBasis, chiralLowerBasis]
      · simp [hb, imE11SubE22, peircePlus, peirceMinus, imU, imV, chiralUpperBasis, chiralLowerBasis]
      · funext i; fin_cases i <;>
          simp [hx1, hx2, imE11SubE22, peircePlus, peirceMinus, imU, imV,
            chiralUpperBasis, chiralLowerBasis, Pi.single_apply]
      · funext i; fin_cases i <;>
          simp [hy1, hy2, imE11SubE22, peircePlus, peirceMinus, imU, imV,
            chiralUpperBasis, chiralLowerBasis, Pi.single_apply]
    rw [hsum]
    refine Submodule.add_mem _ (Submodule.add_mem _ ?_ ?_) ?_
    · exact Submodule.smul_mem _ _ (Submodule.subset_span (by simp))
    · exact Submodule.smul_mem _ _ (Submodule.subset_span (by simp))
    · exact Submodule.smul_mem _ _ (Submodule.subset_span (by simp))

/-- `eta21`-orthogonal basis `(U 0 - V 0, E11 - E22, U 0 + V 0)` of `subplaneHPrime`. -/
def subplaneHPrimeBasisVec : Fin 3 → subplaneHPrime
  | 0 => ⟨imU 0 - imV 0, by
      rw [mem_subplaneHPrime_iff]
      simp [imU, imV, chiralUpperBasis, chiralLowerBasis, Pi.single_apply]⟩
  | 1 => ⟨imE11SubE22, Submodule.subset_span (by simp [subplaneHPrime])⟩
  | 2 => ⟨imU 0 + imV 0, by
      rw [mem_subplaneHPrime_iff]
      simp [imU, imV, chiralUpperBasis, chiralLowerBasis, Pi.single_apply]⟩

private theorem subplaneHPrimeBasisVec_linearIndependent :
    LinearIndependent ℝ subplaneHPrimeBasisVec := by
  rw [Fintype.linearIndependent_iff]
  intro c hc i
  fin_cases i
  · have h1 := congrArg (fun u : subplaneHPrime => u.1.1.x 0) hc
    have h2 := congrArg (fun u : subplaneHPrime => u.1.1.y 0) hc
    simp [subplaneHPrimeBasisVec, Fin.sum_univ_three, imU, imV, imE11SubE22,
      peircePlus, peirceMinus, chiralUpperBasis, chiralLowerBasis, Pi.single_apply,
      ZornMatrix.add_x, ZornMatrix.add_y, ZornMatrix.smul_x, ZornMatrix.smul_y,
      ZornMatrix.sub_def] at h1 h2
    have h0 : c 0 = 0 := by nlinarith [h1, h2]
    simpa using h0
  · have h := congrArg (fun u : subplaneHPrime => u.1.1.a) hc
    simp [subplaneHPrimeBasisVec, Fin.sum_univ_three, imU, imV, imE11SubE22,
      peircePlus, peirceMinus, chiralUpperBasis, chiralLowerBasis, Pi.single_apply,
      ZornMatrix.add_a, ZornMatrix.smul_a, ZornMatrix.sub_def] at h
    exact h
  · have h1 := congrArg (fun u : subplaneHPrime => u.1.1.x 0) hc
    have h2 := congrArg (fun u : subplaneHPrime => u.1.1.y 0) hc
    simp [subplaneHPrimeBasisVec, Fin.sum_univ_three, imU, imV, imE11SubE22,
      peircePlus, peirceMinus, chiralUpperBasis, chiralLowerBasis, Pi.single_apply,
      ZornMatrix.add_x, ZornMatrix.add_y, ZornMatrix.smul_x, ZornMatrix.smul_y,
      ZornMatrix.sub_def] at h1 h2
    have h2' : c 2 = 0 := by nlinarith [h1, h2]
    simpa using h2'

private theorem subplaneHPrimeBasisVec_span :
    Submodule.span ℝ (Set.range subplaneHPrimeBasisVec) = ⊤ := by
  rw [eq_top_iff]
  intro x _
  have hx := (mem_subplaneHPrime_iff x.1).mp x.2
  have hb : x.1.1.b = -x.1.1.a := by
    have ht : realZornTrace x.1.1 = 0 := (mem_imaginary_iff x.1.1).mp x.1.2
    change x.1.1.a + x.1.1.b = 0 at ht
    linarith
  have hsum : x = ((x.1.1.x 0 - x.1.1.y 0) / 2) • subplaneHPrimeBasisVec 0 +
      (x.1.1.a) • subplaneHPrimeBasisVec 1 +
      ((x.1.1.x 0 + x.1.1.y 0) / 2) • subplaneHPrimeBasisVec 2 := by
    apply Subtype.ext; apply Subtype.ext
    apply ZornMatrix.ext
    · simp [subplaneHPrimeBasisVec, imU, imV, imE11SubE22, peircePlus, peirceMinus,
        chiralUpperBasis, chiralLowerBasis]
    · simp [hb, subplaneHPrimeBasisVec, imU, imV, imE11SubE22, peircePlus, peirceMinus,
        chiralUpperBasis, chiralLowerBasis]
    · funext i; fin_cases i <;>
        simp [hx.1, hx.2.1, subplaneHPrimeBasisVec, imU, imV, imE11SubE22, peircePlus, peirceMinus,
          chiralUpperBasis, chiralLowerBasis, Pi.single_apply] <;>
        ring
    · funext i; fin_cases i <;>
        simp [hx.2.2.1, hx.2.2.2, subplaneHPrimeBasisVec, imU, imV, imE11SubE22, peircePlus, peirceMinus,
          chiralUpperBasis, chiralLowerBasis, Pi.single_apply] <;>
        ring
  rw [hsum]
  refine Submodule.add_mem _ (Submodule.add_mem _ ?_ ?_) ?_
  · exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨0, rfl⟩)
  · exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨1, rfl⟩)
  · exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨2, rfl⟩)

def subplaneHPrimeBasis : Module.Basis (Fin 3) ℝ subplaneHPrime :=
  Module.Basis.mk subplaneHPrimeBasisVec_linearIndependent (by rw [subplaneHPrimeBasisVec_span])

@[simp] theorem subplaneHPrimeBasis_apply (i : Fin 3) :
    subplaneHPrimeBasis i = subplaneHPrimeBasisVec i :=
  Module.Basis.mk_apply _ _ i

theorem subplaneHPrime_finrank : Module.finrank ℝ subplaneHPrime = 3 := by
  rw [Module.finrank_eq_card_basis subplaneHPrimeBasis, Fintype.card_fin]

theorem subplaneHPrime_signature_norms :
    Q34 (imU 0 - imV 0) = 1 ∧ Q34 imE11SubE22 = -1 ∧ Q34 (imU 0 + imV 0) = -1 := by
  refine ⟨Q34_repMassive, Q34_repTachyonic, ?_⟩
  change Q34 (q34BasisVec 4) = -1
  rw [q34BasisVec_Q34]
  simp [q34SignatureSign]

theorem subplaneHPrime_hasSignature : HasSignature Q34 subplaneHPrime 1 2 := by
  let P : Submodule ℝ Imaginary := ℝ ∙ (imU 0 - imV 0)
  let N : Submodule ℝ Imaginary := Submodule.span ℝ ({imE11SubE22, imU 0 + imV 0} : Set Imaginary)
  have hP_le : P ≤ subplaneHPrime := by
    rw [Submodule.span_le, Set.singleton_subset_iff]
    exact (subplaneHPrimeBasisVec 0).2
  have hN_le : N ≤ subplaneHPrime := by
    rw [Submodule.span_le]
    intro y hy
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hy
    rcases hy with rfl | rfl
    · exact (subplaneHPrimeBasisVec 1).2
    · exact (subplaneHPrimeBasisVec 2).2
  have hP_pos : ∀ x ∈ P, x ≠ 0 → 0 < Q34 x := by
    intro x hx hx0
    rcases Submodule.mem_span_singleton.mp hx with ⟨c, rfl⟩
    have hc : c ≠ 0 := fun h => hx0 (by simp [h])
    rw [QuadraticMap.map_smul, smul_eq_mul]
    change 0 < c * c * Q34 repMassive
    rw [Q34_repMassive]
    simpa using mul_self_pos.mpr hc
  have hN_neg : ∀ y ∈ N, y ≠ 0 → Q34 y < 0 := by
    intro y hy hy0
    rcases Submodule.mem_span_pair.mp hy with ⟨a, b, rfl⟩
    have hq : Q34 (a • imE11SubE22 + b • (imU 0 + imV 0)) = -(a ^ 2 + b ^ 2) := by
      rw [Q34_coord]
      simp [imE11SubE22, peircePlus, peirceMinus, imU, imV, chiralUpperBasis, chiralLowerBasis,
        ZornMatrix.dot, Fin.sum_univ_three, Pi.single_apply]
      ring
    rw [hq]
    by_contra hle
    push_neg at hle
    have ha0 : a = 0 := by nlinarith [sq_nonneg b]
    have hb0 : b = 0 := by nlinarith [sq_nonneg a]
    apply hy0
    simp [ha0, hb0]
  have hdisj : Disjoint P N := by
    rw [Submodule.disjoint_def]
    intro x hxP hxN
    by_contra hx0
    linarith [hP_pos x hxP hx0, hN_neg x hxN hx0]
  have hP_dim : Module.finrank ℝ P = 1 :=
    finrank_span_singleton repMassive_ne_zero
  have hN_LI : LinearIndependent ℝ ![imE11SubE22, imU 0 + imV 0] := by
    rw [linearIndependent_fin2]
    refine ⟨?_, fun a ha => ?_⟩
    · intro h
      have hx := congrArg (fun X : Imaginary => X.1.x 0) h
      simp [imU, imV, chiralUpperBasis, chiralLowerBasis, Pi.single_apply] at hx
    · have ha' := congrArg (fun X : Imaginary => X.1.a) ha
      simp [imE11SubE22, peircePlus, peirceMinus, imU, imV,
        chiralUpperBasis, chiralLowerBasis] at ha'
  have hN_dim : Module.finrank ℝ N = 2 := by
    have hr : Set.range (![imE11SubE22, imU 0 + imV 0] : Fin 2 → Imaginary) =
        {imE11SubE22, imU 0 + imV 0} := by
      ext y; simp [or_comm]
    unfold N
    rw [← hr, finrank_span_eq_card hN_LI, Fintype.card_fin]
  have hsup : P ⊔ N = subplaneHPrime := by
    have : FiniteDimensional ℝ ↥subplaneHPrime :=
      Module.finite_of_finrank_pos (by rw [subplaneHPrime_finrank]; norm_num)
    have : FiniteDimensional ℝ ↥P :=
      Module.finite_of_finrank_pos (by rw [hP_dim]; norm_num)
    have : FiniteDimensional ℝ ↥N :=
      Module.finite_of_finrank_pos (by rw [hN_dim]; norm_num)
    apply Submodule.eq_of_le_of_finrank_eq (sup_le hP_le hN_le)
    have h := Submodule.finrank_sup_add_finrank_inf_eq P N
    rw [hdisj.eq_bot, finrank_bot, add_zero, hP_dim, hN_dim] at h
    rw [h, subplaneHPrime_finrank]
  have hortho : ∀ x ∈ P, ∀ y ∈ N, QuadraticMap.polar Q34 x y = 0 := by
    intro x hx y hy
    rcases Submodule.mem_span_singleton.mp hx with ⟨c, rfl⟩
    rcases Submodule.mem_span_pair.mp hy with ⟨a, b, rfl⟩
    rw [Q34_polar_eq_imaginaryPolar, ← imaginaryPolarBilin_apply]
    have h03 : imaginaryPolarBilin (imU 0 - imV 0) imE11SubE22 = 0 :=
      imaginaryPolarBilin_q34BasisVec_of_ne (i := 0) (j := 3) (by decide)
    have h04 : imaginaryPolarBilin (imU 0 - imV 0) (imU 0 + imV 0) = 0 :=
      imaginaryPolarBilin_q34BasisVec_of_ne (i := 0) (j := 4) (by decide)
    change imaginaryPolarBilin (c • (imU 0 - imV 0))
      (a • imE11SubE22 + b • (imU 0 + imV 0)) = 0
    rw [LinearMap.BilinForm.smul_left, LinearMap.BilinForm.add_right,
      LinearMap.BilinForm.smul_right, LinearMap.BilinForm.smul_right, h03, h04]
    ring
  exact ⟨P, N, hP_le, hN_le, hsup, hdisj, hortho, hP_dim, hN_dim, hP_pos, hN_neg⟩

theorem subplaneHPrime_isAssociativeSubplane : IsAssociativeSubplane subplaneHPrime := by
  refine ⟨subplaneHPrime_finrank, ?_, ?_⟩
  · intro x hx y hy
    rcases (mem_subplaneHPrime_iff x).mp hx with ⟨hx1, hx2, hy1, hy2⟩
    rcases (mem_subplaneHPrime_iff y).mp hy with ⟨gx1, gx2, gy1, gy2⟩
    rw [mem_subplaneHPrime_iff]
    refine ⟨?_, ?_, ?_, ?_⟩ <;>
      simp [imaginaryCross, ZornMatrix.smul_x, ZornMatrix.smul_y, ZornMatrix.sub_def,
        ZornMatrix.mul_def, ZornMatrix.mul,
        hx1, hx2, hy1, hy2, gx1, gx2, gy1, gy2, ZornMatrix.dot, ZornMatrix.cross, Fin.sum_univ_three]
  · intro x hx y hy z hz
    rcases (mem_subplaneHPrime_iff x).mp hx with ⟨hx1, hx2, hy1, hy2⟩
    rcases (mem_subplaneHPrime_iff y).mp hy with ⟨gx1, gx2, gy1, gy2⟩
    rcases (mem_subplaneHPrime_iff z).mp hz with ⟨zx1, zx2, zy1, zy2⟩
    have hxb : x.1.b = -x.1.a := by
      have ht : realZornTrace x.1 = 0 := (mem_imaginary_iff x.1).mp x.2
      change x.1.a + x.1.b = 0 at ht
      linarith
    have hyb : y.1.b = -y.1.a := by
      have ht : realZornTrace y.1 = 0 := (mem_imaginary_iff y.1).mp y.2
      change y.1.a + y.1.b = 0 at ht
      linarith
    have hzb : z.1.b = -z.1.a := by
      have ht : realZornTrace z.1 = 0 := (mem_imaginary_iff z.1).mp z.2
      change z.1.a + z.1.b = 0 at ht
      linarith
    apply ZornMatrix.ext
    · simp only [ZornMatrix.sub_def, ZornMatrix.zero_a, ZornMatrix.mul_def, ZornMatrix.mul,
        hxb, hyb, hzb, hx1, hx2, hy1, hy2, gx1, gx2, gy1, gy2, zx1, zx2, zy1, zy2,
        ZornMatrix.dot, ZornMatrix.cross, Fin.sum_univ_three]
      simp <;> ring
    · simp only [ZornMatrix.sub_def, ZornMatrix.zero_b, ZornMatrix.mul_def, ZornMatrix.mul,
        hxb, hyb, hzb, hx1, hx2, hy1, hy2, gx1, gx2, gy1, gy2, zx1, zx2, zy1, zy2,
        ZornMatrix.dot, ZornMatrix.cross, Fin.sum_univ_three]
      simp <;> ring
    · funext i; fin_cases i <;>
        simp [ZornMatrix.mul_def, ZornMatrix.mul, hxb, hyb, hzb,
          hx1, hx2, hy1, hy2, gx1, gx2, gy1, gy2, zx1, zx2, zy1, zy2,
          ZornMatrix.dot, ZornMatrix.cross, Fin.sum_univ_three] <;>
        ring
    · funext i; fin_cases i <;>
        simp [ZornMatrix.mul_def, ZornMatrix.mul, hxb, hyb, hzb,
          hx1, hx2, hy1, hy2, gx1, gx2, gy1, gy2, zx1, zx2, zy1, zy2,
          ZornMatrix.dot, ZornMatrix.cross, Fin.sum_univ_three] <;>
        ring

/-- The 4-dimensional associative subalgebra `ℝ·1 ⊕ subplaneHPrime` inside `CZ`. -/
def subalgebraHPrime : Submodule ℝ CZ :=
  (ℝ ∙ (1 : CZ)) ⊔ subplaneHPrime.map Imaginary.subtype

theorem mem_subalgebraHPrime_iff (Z : CZ) :
    Z ∈ subalgebraHPrime ↔ Z.x 1 = 0 ∧ Z.x 2 = 0 ∧ Z.y 1 = 0 ∧ Z.y 2 = 0 := by
  constructor
  · intro hZ
    rcases Submodule.mem_sup.mp hZ with ⟨s, hs, w, hw, rfl⟩
    rcases Submodule.mem_span_singleton.mp hs with ⟨c, rfl⟩
    rcases hw with ⟨u, hu, rfl⟩
    rcases (mem_subplaneHPrime_iff u).mp hu with ⟨hx1, hx2, hy1, hy2⟩
    refine ⟨by simp [hx1, one_x], by simp [hx2, one_x], by simp [hy1, one_y], by simp [hy2, one_y]⟩
  · rintro ⟨hx1, hx2, hy1, hy2⟩
    let c : ℝ := (Z.a + Z.b) / 2
    let u : Imaginary := ⟨{ a := (Z.a - Z.b) / 2, b := -(Z.a - Z.b) / 2, x := Z.x, y := Z.y }, by
      rw [mem_imaginary_iff]
      change (Z.a - Z.b) / 2 + -(Z.a - Z.b) / 2 = 0
      ring⟩
    have hu : u ∈ subplaneHPrime := (mem_subplaneHPrime_iff u).mpr ⟨hx1, hx2, hy1, hy2⟩
    have hsum : Z = c • (1 : CZ) + u.1 := by
      apply ZornMatrix.ext
      · simp [c, u, one_a]; ring
      · simp [c, u, one_b]; ring
      · funext i; simp [c, u, one_x]
      · funext i; simp [c, u, one_y]
    rw [hsum]
    exact Submodule.add_mem_sup (Submodule.mem_span_singleton.mpr ⟨c, rfl⟩) ⟨u, hu, rfl⟩

private theorem mat2R_noncomm_witness :
    !![(0 : ℝ), 1; 0, 0] * !![0, 0; 1, 0] ≠ !![0, 0; 1, 0] * !![0, 1; 0, 0] := by
  intro h
  have h00 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℝ => M 0 0) h
  simp [Matrix.mul_apply] at h00

private def subalgebraHPrimeToMat2 (Z : subalgebraHPrime) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![Z.1.a, Z.1.x 0; Z.1.y 0, Z.1.b]

private def mat2ToSubalgebraHPrime (M : Matrix (Fin 2) (Fin 2) ℝ) : subalgebraHPrime :=
  ⟨{ a := M 0 0, b := M 1 1, x := ![M 0 1, 0, 0], y := ![M 1 0, 0, 0] }, by
    rw [mem_subalgebraHPrime_iff]
    simp⟩

private theorem subalgebraHPrimeToMat2_injective :
    Function.Injective subalgebraHPrimeToMat2 := by
  intro X Y h
  have hx := (mem_subalgebraHPrime_iff X.1).mp X.2
  have hy := (mem_subalgebraHPrime_iff Y.1).mp Y.2
  have h00 := congrFun (congrFun h 0) 0
  have h01 := congrFun (congrFun h 0) 1
  have h10 := congrFun (congrFun h 1) 0
  have h11 := congrFun (congrFun h 1) 1
  simp only [subalgebraHPrimeToMat2, Matrix.of_apply, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.head_cons] at h00 h01 h10 h11
  apply Subtype.ext
  apply ZornMatrix.ext h00 h11
  · funext i; fin_cases i <;> simp [h01, hx.1, hx.2.1, hy.1, hy.2.1]
  · funext i; fin_cases i <;> simp [h10, hx.2.2.1, hx.2.2.2, hy.2.2.1, hy.2.2.2]

instance : One subalgebraHPrime where
  one := ⟨(1 : CZ), (mem_subalgebraHPrime_iff 1).mpr ⟨rfl, rfl, rfl, rfl⟩⟩

instance : Mul subalgebraHPrime where
  mul X Y := ⟨X.1 * Y.1, by
    have hx := (mem_subalgebraHPrime_iff X.1).mp X.2
    have hy := (mem_subalgebraHPrime_iff Y.1).mp Y.2
    rw [mem_subalgebraHPrime_iff]
    refine ⟨?_, ?_, ?_, ?_⟩ <;>
      simp [ZornMatrix.mul_def, ZornMatrix.mul, ZornMatrix.cross, Fin.sum_univ_three,
        hx.1, hx.2.1, hx.2.2.1, hx.2.2.2, hy.1, hy.2.1, hy.2.2.1, hy.2.2.2]⟩

private theorem subalgebraHPrimeToMat2_one :
    subalgebraHPrimeToMat2 1 = 1 := by
  change subalgebraHPrimeToMat2
    (⟨(1 : CZ), (mem_subalgebraHPrime_iff (1 : CZ)).mpr ⟨rfl, rfl, rfl, rfl⟩⟩ :
      subalgebraHPrime) = 1
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [subalgebraHPrimeToMat2, one_a, one_b, one_x, one_y]

private theorem subalgebraHPrimeToMat2_mul (X Y : subalgebraHPrime) :
    subalgebraHPrimeToMat2 (X * Y) =
      subalgebraHPrimeToMat2 X * subalgebraHPrimeToMat2 Y := by
  have hx := (mem_subalgebraHPrime_iff X.1).mp X.2
  have hy := (mem_subalgebraHPrime_iff Y.1).mp Y.2
  have hmul : (X * Y).1 = ZornMatrix.mul X.1 Y.1 := rfl
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [subalgebraHPrimeToMat2, hmul, ZornMatrix.mul,
      ZornMatrix.dot, ZornMatrix.cross, Fin.sum_univ_three, Fin.sum_univ_two,
      hx.1, hx.2.1, hx.2.2.1, hx.2.2.2, hy.1, hy.2.1, hy.2.2.1, hy.2.2.2] <;>
    ring

private theorem subalgebraHPrimeToMat2_add (X Y : subalgebraHPrime) :
    subalgebraHPrimeToMat2 (X + Y) =
      subalgebraHPrimeToMat2 X + subalgebraHPrimeToMat2 Y := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [subalgebraHPrimeToMat2] <;> ring

private theorem subalgebraHPrimeToMat2_smul (r : ℝ) (X : subalgebraHPrime) :
    subalgebraHPrimeToMat2 (r • X) = r • subalgebraHPrimeToMat2 X := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [subalgebraHPrimeToMat2] <;> ring

instance : Ring subalgebraHPrime :=
  { (inferInstance : AddCommGroup subalgebraHPrime) with
    one := 1
    mul := (· * ·)
    one_mul := fun X => subalgebraHPrimeToMat2_injective (by
      rw [subalgebraHPrimeToMat2_mul, subalgebraHPrimeToMat2_one, Matrix.one_mul])
    mul_one := fun X => subalgebraHPrimeToMat2_injective (by
      rw [subalgebraHPrimeToMat2_mul, subalgebraHPrimeToMat2_one, Matrix.mul_one])
    mul_assoc := fun X Y Z => subalgebraHPrimeToMat2_injective (by
      simp only [subalgebraHPrimeToMat2_mul, Matrix.mul_assoc])
    left_distrib := fun X Y Z => subalgebraHPrimeToMat2_injective (by
      simp only [subalgebraHPrimeToMat2_mul, subalgebraHPrimeToMat2_add, Matrix.mul_add])
    right_distrib := fun X Y Z => subalgebraHPrimeToMat2_injective (by
      simp only [subalgebraHPrimeToMat2_mul, subalgebraHPrimeToMat2_add, Matrix.add_mul])
    zero_mul := fun X => subalgebraHPrimeToMat2_injective (by
      have h0 : subalgebraHPrimeToMat2 0 = 0 := by ext i j; fin_cases i <;> fin_cases j <;> rfl
      rw [subalgebraHPrimeToMat2_mul, h0, Matrix.zero_mul])
    mul_zero := fun X => subalgebraHPrimeToMat2_injective (by
      have h0 : subalgebraHPrimeToMat2 0 = 0 := by ext i j; fin_cases i <;> fin_cases j <;> rfl
      rw [subalgebraHPrimeToMat2_mul, h0, Matrix.mul_zero]) }

instance : Algebra ℝ subalgebraHPrime :=
  Algebra.ofModule
    (fun r X Y => subalgebraHPrimeToMat2_injective (by
      simp only [subalgebraHPrimeToMat2_smul, subalgebraHPrimeToMat2_mul, Algebra.smul_mul_assoc]))
    (fun r X Y => subalgebraHPrimeToMat2_injective (by
      simp only [subalgebraHPrimeToMat2_smul, subalgebraHPrimeToMat2_mul, Algebra.mul_smul_comm]))

/-- Explicit real algebra isomorphism `ℝ·1 ⊕ subplaneHPrime ≃ₐ[ℝ] M₂(ℝ)`. -/
def subalgebraHPrimeEquivMat2 : subalgebraHPrime ≃ₐ[ℝ] Matrix (Fin 2) (Fin 2) ℝ where
  toFun := subalgebraHPrimeToMat2
  invFun := mat2ToSubalgebraHPrime
  left_inv X := subalgebraHPrimeToMat2_injective (by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [subalgebraHPrimeToMat2, mat2ToSubalgebraHPrime])
  right_inv M := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [subalgebraHPrimeToMat2, mat2ToSubalgebraHPrime]
  map_mul' := subalgebraHPrimeToMat2_mul
  map_add' := subalgebraHPrimeToMat2_add
  commutes' r := by
    change subalgebraHPrimeToMat2 (r • (1 : subalgebraHPrime)) = algebraMap ℝ _ r
    rw [subalgebraHPrimeToMat2_smul, subalgebraHPrimeToMat2_one, Algebra.algebraMap_eq_smul_one]

/-! ## Section 2: 8D / 9D Single-Vector & Single-Ray Stabilizers in $\mathfrak{g}_{2(2)}$ -/

/-- Single-vector stabilizer `{D ∈ Der | D(v) = 0}` as a Lie subalgebra of `Der`. -/
def vecStabilizer (v : Imaginary) : LieSubalgebra ℝ Der where
  carrier := {D | D.1 v.1 = 0}
  zero_mem' := rfl
  add_mem' := fun {D E} hD hE => by
    change D.1 v.1 + E.1 v.1 = 0
    rw [hD, hE, add_zero]
  smul_mem' := fun r {D} hD => by
    change r • D.1 v.1 = 0
    rw [hD, smul_zero]
  lie_mem' := fun {D E} hD hE => by
    change D.1 (E.1 v.1) - E.1 (D.1 v.1) = 0
    rw [hD, hE, map_zero, map_zero, sub_self]

@[simp] theorem mem_vecStabilizer_iff (v : Imaginary) (D : Der) :
    D ∈ vecStabilizer v ↔ D.1 v.1 = 0 := Iff.rfl

/-- Single-ray stabilizer `{D ∈ Der | ∃ c : ℝ, D(v) = c • v}` as a Lie subalgebra of `Der`. -/
def rayStabilizer (v : Imaginary) : LieSubalgebra ℝ Der where
  carrier := {D | ∃ c : ℝ, D.1 v.1 = c • v.1}
  zero_mem' := ⟨0, by simp⟩
  add_mem' := by
    rintro D E ⟨c₁, hD⟩ ⟨c₂, hE⟩
    refine ⟨c₁ + c₂, ?_⟩
    change D.1 v.1 + E.1 v.1 = (c₁ + c₂) • v.1
    rw [hD, hE, add_smul]
  smul_mem' := by
    rintro r D ⟨c, hD⟩
    refine ⟨r * c, ?_⟩
    change r • D.1 v.1 = (r * c) • v.1
    rw [hD, smul_smul]
  lie_mem' := by
    rintro D E ⟨c₁, hD⟩ ⟨c₂, hE⟩
    refine ⟨0, ?_⟩
    change D.1 (E.1 v.1) - E.1 (D.1 v.1) = (0 : ℝ) • v.1
    rw [hD, hE, map_smul, map_smul, hD, hE, smul_smul, smul_smul, mul_comm c₂ c₁,
      sub_self, zero_smul]

@[simp] theorem mem_rayStabilizer_iff (v : Imaginary) (D : Der) :
    D ∈ rayStabilizer v ↔ ∃ c : ℝ, D.1 v.1 = c • v.1 := Iff.rfl

theorem vecStabilizer_le_rayStabilizer (v : Imaginary) :
    vecStabilizer v ≤ rayStabilizer v := by
  intro D hD
  exact ⟨0, by simpa using hD⟩

/-! ### 2.1 `vecStabilizer (imU 0 - imV 0) ≃ₗ⁅ℝ⁆ su(2,1)` (dimension 8) -/

/-- Indefinite Hermitian metric `diag(1, -1, -1)` defining `su(2,1) ⊂ M₃(ℂ)`. -/
def J21 : Matrix (Fin 3) (Fin 3) ℂ :=
  Matrix.diagonal ![(1 : ℂ), -1, -1]

/-- Real Lie subalgebra `su(2,1)` of traceless `J21`-skew-Hermitian `3 × 3` complex matrices. -/
def su21 : LieSubalgebra ℝ (Matrix (Fin 3) (Fin 3) ℂ) where
  carrier := {M | Mᴴ * J21 + J21 * M = 0 ∧ Matrix.trace M = 0}
  zero_mem' := ⟨by simp, by simp⟩
  add_mem' := fun {A B} hA hB =>
    ⟨by
      rw [Matrix.conjTranspose_add, Matrix.add_mul, Matrix.mul_add]
      have : (Aᴴ * J21 + Bᴴ * J21) + (J21 * A + J21 * B) =
          (Aᴴ * J21 + J21 * A) + (Bᴴ * J21 + J21 * B) := by abel
      rw [this, hA.1, hB.1, add_zero],
     by rw [Matrix.trace_add, hA.2, hB.2, add_zero]⟩
  smul_mem' := fun r {A} hA =>
    ⟨by
      change (r • A)ᴴ * J21 + J21 * (r • A) = 0
      have hconj : (r • A)ᴴ = r • Aᴴ := by
        ext i j
        simp [Matrix.conjTranspose_apply, Complex.real_smul, Complex.conj_ofReal]
      rw [hconj, Matrix.smul_mul, Matrix.mul_smul, ← smul_add, hA.1, smul_zero],
     by rw [Matrix.trace_smul, hA.2, smul_zero]⟩
  lie_mem' := fun {A B} hA hB => by
    refine ⟨?_, ?_⟩
    · change (A * B - B * A)ᴴ * J21 + J21 * (A * B - B * A) = 0
      rw [Matrix.conjTranspose_sub, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
        Matrix.sub_mul, Matrix.mul_sub]
      have hAJ : Aᴴ * J21 = -J21 * A := by
        have := eq_neg_of_add_eq_zero_left hA.1
        simpa [neg_mul] using this
      have hBJ : Bᴴ * J21 = -J21 * B := by
        have := eq_neg_of_add_eq_zero_left hB.1
        simpa [neg_mul] using this
      have hJA : J21 * A = -Aᴴ * J21 := by
        have := eq_neg_of_add_eq_zero_right hA.1
        simpa [neg_mul] using this
      have hJB : J21 * B = -Bᴴ * J21 := by
        have := eq_neg_of_add_eq_zero_right hB.1
        simpa [neg_mul] using this
      calc
        (Bᴴ * Aᴴ * J21 - Aᴴ * Bᴴ * J21) + (J21 * (A * B) - J21 * (B * A)) =
            (Bᴴ * (Aᴴ * J21) - Aᴴ * (Bᴴ * J21)) + ((J21 * A) * B - (J21 * B) * A) := by
          simp only [Matrix.mul_assoc]
        _ = (Bᴴ * (-J21 * A) - Aᴴ * (-J21 * B)) + ((-Aᴴ * J21) * B - (-Bᴴ * J21) * A) := by
          rw [hAJ, hBJ, hJA, hJB]
        _ = 0 := by simp only [Matrix.neg_mul, Matrix.mul_neg, neg_mul, mul_neg, sub_neg_eq_add,
          Matrix.mul_assoc]; abel
    · change Matrix.trace (A * B - B * A) = 0
      rw [Matrix.trace_sub, Matrix.trace_mul_comm, sub_self]

theorem mem_su21_iff (M : Matrix (Fin 3) (Fin 3) ℂ) :
    M ∈ su21 ↔ Mᴴ * J21 + J21 * M = 0 ∧ Matrix.trace M = 0 := Iff.rfl

private theorem su21_matrix_coords {M : Matrix (Fin 3) (Fin 3) ℂ} (hM : M ∈ su21) :
    (M 0 0).re = 0 ∧ (M 1 1).re = 0 ∧ (M 2 2).re = 0 ∧
    (M 0 0).im + (M 1 1).im + (M 2 2).im = 0 ∧
    M 1 0 = star (M 0 1) ∧ M 2 0 = star (M 0 2) ∧ M 2 1 = -star (M 1 2) := by
  rcases (mem_su21_iff M).mp hM with ⟨hskew, htr⟩
  have h00 := congrFun (congrFun hskew 0) 0
  have h11 := congrFun (congrFun hskew 1) 1
  have h22 := congrFun (congrFun hskew 2) 2
  have h10 := congrFun (congrFun hskew 1) 0
  have h20 := congrFun (congrFun hskew 2) 0
  have h21 := congrFun (congrFun hskew 2) 1
  simp [Matrix.add_apply, Matrix.mul_apply, Matrix.conjTranspose_apply, J21,
    Matrix.diagonal_apply, Fin.sum_univ_three, Matrix.zero_apply] at h00 h11 h22 h10 h20 h21
  have h00' : (M 0 0).re = 0 := by
    have := congrArg Complex.re h00
    simp at this
    linarith
  have h11' : (M 1 1).re = 0 := by
    have := congrArg Complex.re h11
    simp at this
    linarith
  have h22' : (M 2 2).re = 0 := by
    have := congrArg Complex.re h22
    simp at this
    linarith
  have htr' : (M 0 0).im + (M 1 1).im + (M 2 2).im = 0 := by
    have htr_im := congrArg Complex.im htr
    simp only [Matrix.trace, Matrix.diag, Fin.sum_univ_three, Complex.add_im, Complex.zero_im] at htr_im
    exact htr_im
  have h10' : M 1 0 = star (M 0 1) := by
    apply Complex.ext
    · have hr := congrArg Complex.re h10
      rw [Complex.add_re, Complex.neg_re, starRingEnd_apply, Complex.star_def,
        Complex.conj_re, Complex.zero_re] at hr
      have hreal : (M 1 0).re = (M 0 1).re := by linarith
      rw [Complex.star_def, Complex.conj_re]
      exact hreal
    · have hi := congrArg Complex.im h10
      rw [Complex.add_im, Complex.neg_im, starRingEnd_apply, Complex.star_def,
        Complex.conj_im, Complex.zero_im] at hi
      have himag : (M 1 0).im = -(M 0 1).im := by linarith
      rw [Complex.star_def, Complex.conj_im]
      exact himag
  have h20' : M 2 0 = star (M 0 2) := by
    apply Complex.ext
    · have hr := congrArg Complex.re h20
      rw [Complex.add_re, Complex.neg_re, starRingEnd_apply, Complex.star_def,
        Complex.conj_re, Complex.zero_re] at hr
      have hreal : (M 2 0).re = (M 0 2).re := by linarith
      rw [Complex.star_def, Complex.conj_re]
      exact hreal
    · have hi := congrArg Complex.im h20
      rw [Complex.add_im, Complex.neg_im, starRingEnd_apply, Complex.star_def,
        Complex.conj_im, Complex.zero_im] at hi
      have himag : (M 2 0).im = -(M 0 2).im := by linarith
      rw [Complex.star_def, Complex.conj_im]
      exact himag
  have h21' : M 2 1 = -star (M 1 2) := by
    apply Complex.ext
    · have hr := congrArg Complex.re h21
      rw [Complex.add_re, Complex.neg_re, Complex.neg_re, starRingEnd_apply,
        Complex.star_def, Complex.conj_re, Complex.zero_re] at hr
      have hreal : (M 2 1).re = -(M 1 2).re := by linarith
      rw [Complex.neg_re, Complex.star_def, Complex.conj_re]
      exact hreal
    · have hi := congrArg Complex.im h21
      rw [Complex.add_im, Complex.neg_im, Complex.neg_im, starRingEnd_apply,
        Complex.star_def, Complex.conj_im, Complex.zero_im] at hi
      have himag : (M 2 1).im = (M 1 2).im := by linarith
      rw [Complex.neg_im, Complex.star_def, Complex.conj_im, neg_neg]
      exact himag
  exact ⟨h00', h11', h22', htr', h10', h20', h21'⟩

private lemma vz_ext {X Y : VZ} (ha : X.a = Y.a) (hv : X.v = Y.v)
    (hw : X.w = Y.w) (hb : X.b = Y.b) : X = Y := by
  cases X; cases Y; congr 1

theorem mem_vecStabilizer_u0SubV0_iff (D : Der) :
    D ∈ vecStabilizer (imU 0 - imV 0) ↔
      let p := canonicalParameterLinearEquiv.symm D
      p 0 = -p 10 ∧ p 1 = p 8 ∧ p 2 = -p 3 ∧ p 4 = p 5 ∧ p 6 = -p 13 ∧ p 9 = p 11 := by
  let p := canonicalParameterLinearEquiv.symm D
  rw [mem_vecStabilizer_iff]
  have hiff : D.1 (imU 0 - imV 0).1 = 0 ↔
      parameterAction p (U 0 - V 0) = 0 := by
    rw [← canonicalVectorEquiv.injective.eq_iff, canonicalVectorEquiv_der_apply,
      canonicalVectorEquiv_zero, imaginary_sub_val, canonicalVectorEquiv_sub,
      imU_canonicalVector, imV_canonicalVector]; rfl
  rw [hiff]
  constructor
  · intro h
    have ha := congrArg (fun Z : VZ => Z.a) h
    have hv0 := congrArg (fun Z : VZ => Z.v 0) h
    have hv1 := congrArg (fun Z : VZ => Z.v 1) h
    have hv2 := congrArg (fun Z : VZ => Z.v 2) h
    have hw0 := congrArg (fun Z : VZ => Z.w 0) h
    have hw1 := congrArg (fun Z : VZ => Z.w 1) h
    have hw2 := congrArg (fun Z : VZ => Z.w 2) h
    simp [parameterAction, vz_sub_a, vz_sub_b, vz_sub_v, vz_sub_w,
      U, V, InfoGeometry.Algebra.ZornVec3.basis, InfoGeometry.Algebra.ZornVectorMatrix.zero_a, InfoGeometry.Algebra.ZornVectorMatrix.zero_v, InfoGeometry.Algebra.ZornVectorMatrix.zero_w] at ha hv0 hv1 hv2 hw0 hw1 hw2
    refine ⟨by linarith, by linarith, by linarith, by linarith, by linarith, by linarith⟩
  · rintro ⟨h0, h1, h2, h4, h6, h9⟩
    refine vz_ext ?_ ?_ ?_ ?_
    · simp [p, parameterAction, vz_sub_a, vz_sub_b, vz_sub_v, vz_sub_w, U, V, InfoGeometry.Algebra.ZornVec3.basis, h0]
    · funext i; fin_cases i <;>
        simp [p, parameterAction, vz_sub_a, vz_sub_b, vz_sub_v, vz_sub_w, U, V, InfoGeometry.Algebra.ZornVec3.basis,
          h1, h2, h6]
    · funext i; fin_cases i <;>
        simp [p, parameterAction, vz_sub_a, vz_sub_b, vz_sub_v, vz_sub_w, U, V, InfoGeometry.Algebra.ZornVec3.basis,
          h4, h6, h9]
    · simp [p, parameterAction, vz_sub_a, vz_sub_b, vz_sub_v, vz_sub_w, U, V, InfoGeometry.Algebra.ZornVec3.basis, h0]

private def su21Params (c : Fin 8 → ℝ) : Params :=
  let p3 := c 0; let p5 := c 1; let p7 := c 2; let p8 := c 3
  let p10 := c 4; let p11 := c 5; let p12 := c 6; let p13 := c 7
  ![-p10, p8, -p3, p3, p5, p5, -p13, p7, p8, p11, p10, p11, p12, p13]

private def u0SubV0Coords (D : vecStabilizer (imU 0 - imV 0)) : Fin 8 → ℝ :=
  let p := canonicalParameterLinearEquiv.symm D.1
  ![p 3, p 5, p 7, p 8, p 10, p 11, p 12, p 13]

def vecStabilizerU0SubV0CoordEquiv :
    (Fin 8 → ℝ) ≃ₗ[ℝ] vecStabilizer (imU 0 - imV 0) where
  toFun c := ⟨canonicalParameterLinearEquiv (su21Params c), by
    rw [mem_vecStabilizer_u0SubV0_iff, LinearEquiv.symm_apply_apply]
    simp [su21Params]⟩
  invFun := u0SubV0Coords
  left_inv c := by
    funext i
    fin_cases i <;> simp [u0SubV0Coords, su21Params]
  right_inv D := by
    apply Subtype.ext
    apply canonicalParameterLinearEquiv.symm.injective
    rw [LinearEquiv.symm_apply_apply]
    have h := (mem_vecStabilizer_u0SubV0_iff D.1).mp D.2
    funext j
    fin_cases j <;> simp [su21Params, u0SubV0Coords, h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2]
  map_add' c₁ c₂ := by
    apply Subtype.ext
    change canonicalParameterLinearEquiv _ = canonicalParameterLinearEquiv _ + canonicalParameterLinearEquiv _
    rw [← map_add]
    congr 1
    funext j; fin_cases j <;> simp [su21Params] <;> ring
  map_smul' r c := by
    apply Subtype.ext
    change canonicalParameterLinearEquiv _ = r • canonicalParameterLinearEquiv _
    rw [← map_smul]
    congr 1
    funext j; fin_cases j <;> simp [su21Params]

theorem vecStabilizer_u0SubV0_finrank :
    Module.finrank ℝ (vecStabilizer (imU 0 - imV 0)) = 8 := by
  rw [← vecStabilizerU0SubV0CoordEquiv.finrank_eq]
  simp

private def su21MatOfParams (p : Params) : Matrix (Fin 3) (Fin 3) ℂ :=
  !![Complex.I * ((p 10 + (p 7 - p 12) / 2 : ℝ) : ℂ),
     ((p 3 - p 11 : ℝ) : ℂ) - Complex.I * ((p 5 + p 8 : ℝ) : ℂ),
     ((p 13 : ℝ) : ℂ) + Complex.I * (((p 7 + p 12) / 2 : ℝ) : ℂ);
     ((p 3 - p 11 : ℝ) : ℂ) + Complex.I * ((p 5 + p 8 : ℝ) : ℂ),
     Complex.I * ((-2 * p 10 : ℝ) : ℂ),
     ((p 3 + p 11 : ℝ) : ℂ) + Complex.I * ((p 5 - p 8 : ℝ) : ℂ);
     ((p 13 : ℝ) : ℂ) - Complex.I * (((p 7 + p 12) / 2 : ℝ) : ℂ),
     -((p 3 + p 11 : ℝ) : ℂ) + Complex.I * ((p 5 - p 8 : ℝ) : ℂ),
     Complex.I * ((p 10 - (p 7 - p 12) / 2 : ℝ) : ℂ)]

private theorem su21MatOfParams_mem (p : Params) :
    su21MatOfParams p ∈ su21 := by
  rw [mem_su21_iff]
  refine ⟨?_, ?_⟩
  · ext i j
    fin_cases i <;> fin_cases j <;>
      simp [su21MatOfParams, J21, Matrix.mul_apply, Matrix.conjTranspose_apply,
        Fin.sum_univ_three, Complex.conj_I, Complex.conj_ofNat] <;>
      ring
  · change ∑ i : Fin 3, su21MatOfParams p i i = 0
    rw [Fin.sum_univ_three]
    simp only [su21MatOfParams, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.head_cons, Matrix.cons_val_two, Matrix.tail_cons]
    push_cast
    ring

private def su21MatToU0SubV0Params (M : Matrix (Fin 3) (Fin 3) ℂ) : Params :=
  let p3  := ((M 0 1).re + (M 1 2).re) / 2
  let p5  := (-(M 0 1).im + (M 1 2).im) / 2
  let p7  := (M 0 2).im + ((M 0 0).im - (M 2 2).im) / 2
  let p8  := (-(M 0 1).im - (M 1 2).im) / 2
  let p10 := -(M 1 1).im / 2
  let p11 := ((M 1 2).re - (M 0 1).re) / 2
  let p12 := (M 0 2).im - ((M 0 0).im - (M 2 2).im) / 2
  let p13 := (M 0 2).re
  ![-p10, p8, -p3, p3, p5, p5, -p13, p7, p8, p11, p10, p11, p12, p13]

private def su21W0 : CZ := (imU 1 - imV 1).1
private def su21IW0 : CZ := (imV 2 - imU 2).1
private def su21W1 : CZ := imE11SubE22.1
private def su21IW1 : CZ := -(imU 0 + imV 0).1
private def su21W2 : CZ := (imU 1 + imV 1).1
private def su21IW2 : CZ := (imU 2 + imV 2).1

private lemma der_u0SubV0_on_w0 (D : vecStabilizer (imU 0 - imV 0)) :
    let M := su21MatOfParams (canonicalParameterLinearEquiv.symm D.1)
    D.1.1 su21W0 =
      (M 0 0).re • su21W0 + (M 0 0).im • su21IW0 +
      (M 1 0).re • su21W1 + (M 1 0).im • su21IW1 +
      (M 2 0).re • su21W2 + (M 2 0).im • su21IW2 := by
  have h := (mem_vecStabilizer_u0SubV0_iff D.1).mp D.2
  dsimp at h
  apply canonicalVectorEquiv.injective
  rw [canonicalVectorEquiv_der_apply]
  simp only [canonicalVectorEquiv_add, canonicalVectorEquiv_smul]
  refine vz_ext ?_ ?_ ?_ ?_
  · simp [su21W0, su21IW0, su21W1, su21IW1, su21W2, su21IW2, su21MatOfParams,
      parameterAction, imU, imV, imE11SubE22, peircePlus, peirceMinus,
      chiralUpperBasis, chiralLowerBasis, Pi.single_apply, h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2] <;>
    ring
  · funext i; fin_cases i <;>
      simp [su21W0, su21IW0, su21W1, su21IW1, su21W2, su21IW2, su21MatOfParams,
        parameterAction, imU, imV, imE11SubE22, peircePlus, peirceMinus,
        chiralUpperBasis, chiralLowerBasis, Pi.single_apply,
        h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2] <;>
      ring
  · funext i; fin_cases i <;>
      simp [su21W0, su21IW0, su21W1, su21IW1, su21W2, su21IW2, su21MatOfParams,
        parameterAction, imU, imV, imE11SubE22, peircePlus, peirceMinus,
        chiralUpperBasis, chiralLowerBasis, Pi.single_apply,
        h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2] <;>
      ring
  · simp [su21W0, su21IW0, su21W1, su21IW1, su21W2, su21IW2, su21MatOfParams,
      parameterAction, imU, imV, imE11SubE22, peircePlus, peirceMinus,
      chiralUpperBasis, chiralLowerBasis, Pi.single_apply, h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2] <;>
    ring

private lemma der_u0SubV0_on_iw0 (D : vecStabilizer (imU 0 - imV 0)) :
    let M := su21MatOfParams (canonicalParameterLinearEquiv.symm D.1)
    D.1.1 su21IW0 =
      -(M 0 0).im • su21W0 + (M 0 0).re • su21IW0 +
      -(M 1 0).im • su21W1 + (M 1 0).re • su21IW1 +
      -(M 2 0).im • su21W2 + (M 2 0).re • su21IW2 := by
  have h := (mem_vecStabilizer_u0SubV0_iff D.1).mp D.2
  dsimp at h
  apply canonicalVectorEquiv.injective
  rw [canonicalVectorEquiv_der_apply]
  simp only [canonicalVectorEquiv_add, canonicalVectorEquiv_smul]
  refine vz_ext ?_ ?_ ?_ ?_
  · simp [su21W0, su21IW0, su21W1, su21IW1, su21W2, su21IW2, su21MatOfParams,
      parameterAction, imU, imV, imE11SubE22, peircePlus, peirceMinus,
      chiralUpperBasis, chiralLowerBasis, Pi.single_apply, h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2] <;>
    ring
  · funext i; fin_cases i <;>
      simp [su21W0, su21IW0, su21W1, su21IW1, su21W2, su21IW2, su21MatOfParams,
        parameterAction, imU, imV, imE11SubE22, peircePlus, peirceMinus,
        chiralUpperBasis, chiralLowerBasis, Pi.single_apply,
        h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2] <;>
      ring
  · funext i; fin_cases i <;>
      simp [su21W0, su21IW0, su21W1, su21IW1, su21W2, su21IW2, su21MatOfParams,
        parameterAction, imU, imV, imE11SubE22, peircePlus, peirceMinus,
        chiralUpperBasis, chiralLowerBasis, Pi.single_apply,
        h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2] <;>
      ring
  · simp [su21W0, su21IW0, su21W1, su21IW1, su21W2, su21IW2, su21MatOfParams,
      parameterAction, imU, imV, imE11SubE22, peircePlus, peirceMinus,
      chiralUpperBasis, chiralLowerBasis, Pi.single_apply, h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2] <;>
    ring

private lemma der_u0SubV0_on_w1 (D : vecStabilizer (imU 0 - imV 0)) :
    let M := su21MatOfParams (canonicalParameterLinearEquiv.symm D.1)
    D.1.1 su21W1 =
      (M 0 1).re • su21W0 + (M 0 1).im • su21IW0 +
      (M 1 1).re • su21W1 + (M 1 1).im • su21IW1 +
      (M 2 1).re • su21W2 + (M 2 1).im • su21IW2 := by
  have h := (mem_vecStabilizer_u0SubV0_iff D.1).mp D.2
  dsimp at h
  apply canonicalVectorEquiv.injective
  rw [canonicalVectorEquiv_der_apply]
  simp only [canonicalVectorEquiv_add, canonicalVectorEquiv_smul]
  refine vz_ext ?_ ?_ ?_ ?_
  · simp [su21W0, su21IW0, su21W1, su21IW1, su21W2, su21IW2, su21MatOfParams,
      parameterAction, imU, imV, imE11SubE22, peircePlus, peirceMinus,
      chiralUpperBasis, chiralLowerBasis, Pi.single_apply]
  · funext i; fin_cases i <;>
      simp [su21W0, su21IW0, su21W1, su21IW1, su21W2, su21IW2, su21MatOfParams,
        parameterAction, imU, imV, imE11SubE22, peircePlus, peirceMinus,
        chiralUpperBasis, chiralLowerBasis, Pi.single_apply,
        h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2] <;>
      ring
  · funext i; fin_cases i <;>
      simp [su21W0, su21IW0, su21W1, su21IW1, su21W2, su21IW2, su21MatOfParams,
        parameterAction, imU, imV, imE11SubE22, peircePlus, peirceMinus,
        chiralUpperBasis, chiralLowerBasis, Pi.single_apply,
        h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2] <;>
      ring
  · simp [su21W0, su21IW0, su21W1, su21IW1, su21W2, su21IW2, su21MatOfParams,
      parameterAction, imU, imV, imE11SubE22, peircePlus, peirceMinus,
      chiralUpperBasis, chiralLowerBasis, Pi.single_apply]

private lemma der_u0SubV0_on_iw1 (D : vecStabilizer (imU 0 - imV 0)) :
    let M := su21MatOfParams (canonicalParameterLinearEquiv.symm D.1)
    D.1.1 su21IW1 =
      -(M 0 1).im • su21W0 + (M 0 1).re • su21IW0 +
      -(M 1 1).im • su21W1 + (M 1 1).re • su21IW1 +
      -(M 2 1).im • su21W2 + (M 2 1).re • su21IW2 := by
  have h := (mem_vecStabilizer_u0SubV0_iff D.1).mp D.2
  dsimp at h
  apply canonicalVectorEquiv.injective
  rw [canonicalVectorEquiv_der_apply]
  simp only [canonicalVectorEquiv_add, canonicalVectorEquiv_smul]
  refine vz_ext ?_ ?_ ?_ ?_
  · simp [su21W0, su21IW0, su21W1, su21IW1, su21W2, su21IW2, su21MatOfParams,
      parameterAction, imU, imV, imE11SubE22, peircePlus, peirceMinus,
      chiralUpperBasis, chiralLowerBasis, Pi.single_apply, h.1]
    ring
  · funext i; fin_cases i <;>
      simp [su21W0, su21IW0, su21W1, su21IW1, su21W2, su21IW2, su21MatOfParams,
        parameterAction, imU, imV, imE11SubE22, peircePlus, peirceMinus,
        chiralUpperBasis, chiralLowerBasis, Pi.single_apply,
        h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2] <;>
      ring
  · funext i; fin_cases i <;>
      simp [su21W0, su21IW0, su21W1, su21IW1, su21W2, su21IW2, su21MatOfParams,
        parameterAction, imU, imV, imE11SubE22, peircePlus, peirceMinus,
        chiralUpperBasis, chiralLowerBasis, Pi.single_apply,
        h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2] <;>
      ring
  · simp [su21W0, su21IW0, su21W1, su21IW1, su21W2, su21IW2, su21MatOfParams,
      parameterAction, imU, imV, imE11SubE22, peircePlus, peirceMinus,
      chiralUpperBasis, chiralLowerBasis, Pi.single_apply, h.1]
    ring

private lemma der_u0SubV0_on_w2 (D : vecStabilizer (imU 0 - imV 0)) :
    let M := su21MatOfParams (canonicalParameterLinearEquiv.symm D.1)
    D.1.1 su21W2 =
      (M 0 2).re • su21W0 + (M 0 2).im • su21IW0 +
      (M 1 2).re • su21W1 + (M 1 2).im • su21IW1 +
      (M 2 2).re • su21W2 + (M 2 2).im • su21IW2 := by
  have h := (mem_vecStabilizer_u0SubV0_iff D.1).mp D.2
  dsimp at h
  apply canonicalVectorEquiv.injective
  rw [canonicalVectorEquiv_der_apply]
  simp only [canonicalVectorEquiv_add, canonicalVectorEquiv_smul]
  refine vz_ext ?_ ?_ ?_ ?_
  · simp [su21W0, su21IW0, su21W1, su21IW1, su21W2, su21IW2, su21MatOfParams,
      parameterAction, imU, imV, imE11SubE22, peircePlus, peirceMinus,
      chiralUpperBasis, chiralLowerBasis, Pi.single_apply, h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2] <;>
    ring
  · funext i; fin_cases i <;>
      simp [su21W0, su21IW0, su21W1, su21IW1, su21W2, su21IW2, su21MatOfParams,
        parameterAction, imU, imV, imE11SubE22, peircePlus, peirceMinus,
        chiralUpperBasis, chiralLowerBasis, Pi.single_apply,
        h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2] <;>
      ring
  · funext i; fin_cases i <;>
      simp [su21W0, su21IW0, su21W1, su21IW1, su21W2, su21IW2, su21MatOfParams,
        parameterAction, imU, imV, imE11SubE22, peircePlus, peirceMinus,
        chiralUpperBasis, chiralLowerBasis, Pi.single_apply,
        h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2] <;>
      ring
  · simp [su21W0, su21IW0, su21W1, su21IW1, su21W2, su21IW2, su21MatOfParams,
      parameterAction, imU, imV, imE11SubE22, peircePlus, peirceMinus,
      chiralUpperBasis, chiralLowerBasis, Pi.single_apply, h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2] <;>
    ring

private lemma der_u0SubV0_on_iw2 (D : vecStabilizer (imU 0 - imV 0)) :
    let M := su21MatOfParams (canonicalParameterLinearEquiv.symm D.1)
    D.1.1 su21IW2 =
      -(M 0 2).im • su21W0 + (M 0 2).re • su21IW0 +
      -(M 1 2).im • su21W1 + (M 1 2).re • su21IW1 +
      -(M 2 2).im • su21W2 + (M 2 2).re • su21IW2 := by
  have h := (mem_vecStabilizer_u0SubV0_iff D.1).mp D.2
  dsimp at h
  apply canonicalVectorEquiv.injective
  rw [canonicalVectorEquiv_der_apply]
  simp only [canonicalVectorEquiv_add, canonicalVectorEquiv_smul]
  refine vz_ext ?_ ?_ ?_ ?_
  · simp [su21W0, su21IW0, su21W1, su21IW1, su21W2, su21IW2, su21MatOfParams,
      parameterAction, imU, imV, imE11SubE22, peircePlus, peirceMinus,
      chiralUpperBasis, chiralLowerBasis, Pi.single_apply, h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2] <;>
    ring
  · funext i; fin_cases i <;>
      simp [su21W0, su21IW0, su21W1, su21IW1, su21W2, su21IW2, su21MatOfParams,
        parameterAction, imU, imV, imE11SubE22, peircePlus, peirceMinus,
        chiralUpperBasis, chiralLowerBasis, Pi.single_apply,
        h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2] <;>
      ring
  · funext i; fin_cases i <;>
      simp [su21W0, su21IW0, su21W1, su21IW1, su21W2, su21IW2, su21MatOfParams,
        parameterAction, imU, imV, imE11SubE22, peircePlus, peirceMinus,
        chiralUpperBasis, chiralLowerBasis, Pi.single_apply,
        h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2] <;>
      ring
  · simp [su21W0, su21IW0, su21W1, su21IW1, su21W2, su21IW2, su21MatOfParams,
      parameterAction, imU, imV, imE11SubE22, peircePlus, peirceMinus,
      chiralUpperBasis, chiralLowerBasis, Pi.single_apply, h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2] <;>
    ring

private lemma der_u0SubV0_comp_on (D E : vecStabilizer (imU 0 - imV 0))
    (W : CZ) (j0 : Fin 3)
    (hEW : E.1.1 W =
      let B := su21MatOfParams (canonicalParameterLinearEquiv.symm E.1)
      (B 0 j0).re • su21W0 + (B 0 j0).im • su21IW0 +
      (B 1 j0).re • su21W1 + (B 1 j0).im • su21IW1 +
      (B 2 j0).re • su21W2 + (B 2 j0).im • su21IW2) :
    let A := su21MatOfParams (canonicalParameterLinearEquiv.symm D.1)
    let B := su21MatOfParams (canonicalParameterLinearEquiv.symm E.1)
    D.1.1 (E.1.1 W) =
      ((A * B) 0 j0).re • su21W0 + ((A * B) 0 j0).im • su21IW0 +
      ((A * B) 1 j0).re • su21W1 + ((A * B) 1 j0).im • su21IW1 +
      ((A * B) 2 j0).re • su21W2 + ((A * B) 2 j0).im • su21IW2 := by
  let A := su21MatOfParams (canonicalParameterLinearEquiv.symm D.1)
  let B := su21MatOfParams (canonicalParameterLinearEquiv.symm E.1)
  have hEW' : E.1.1 W =
      (B 0 j0).re • su21W0 + (B 0 j0).im • su21IW0 +
      (B 1 j0).re • su21W1 + (B 1 j0).im • su21IW1 +
      (B 2 j0).re • su21W2 + (B 2 j0).im • su21IW2 := by
    simpa only [B] using hEW
  change D.1.1 (E.1.1 W) =
      ((A * B) 0 j0).re • su21W0 + ((A * B) 0 j0).im • su21IW0 +
      ((A * B) 1 j0).re • su21W1 + ((A * B) 1 j0).im • su21IW1 +
      ((A * B) 2 j0).re • su21W2 + ((A * B) 2 j0).im • su21IW2
  rw [hEW']
  simp only [LinearMap.map_add, LinearMap.map_smul, der_u0SubV0_on_w0 D, der_u0SubV0_on_iw0 D,
    der_u0SubV0_on_w1 D, der_u0SubV0_on_iw1 D, der_u0SubV0_on_w2 D, der_u0SubV0_on_iw2 D,
    Matrix.mul_apply, Fin.sum_univ_three, Complex.add_re, Complex.add_im,
    Complex.mul_re, Complex.mul_im]
  set_option maxHeartbeats 400000 in
    module <;> ring

private lemma su21_basis_combination_inj (c : Fin 3 → ℂ) :
    (c 0).re • su21W0 + (c 0).im • su21IW0 +
    (c 1).re • su21W1 + (c 1).im • su21IW1 +
    (c 2).re • su21W2 + (c 2).im • su21IW2 = 0 →
    c = 0 := by
  intro h
  have ha := congrArg (fun Z : CZ => Z.a) h
  have hx0 := congrArg (fun Z : CZ => Z.x 0) h
  have hx1 := congrArg (fun Z : CZ => Z.x 1) h
  have hy1 := congrArg (fun Z : CZ => Z.y 1) h
  have hx2 := congrArg (fun Z : CZ => Z.x 2) h
  have hy2 := congrArg (fun Z : CZ => Z.y 2) h
  simp [su21W0, su21IW0, su21W1, su21IW1, su21W2, su21IW2,
    imU, imV, imE11SubE22, peircePlus, peirceMinus,
    chiralUpperBasis, chiralLowerBasis, Pi.single_apply] at ha hx0 hx1 hy1 hx2 hy2
  funext i
  fin_cases i
  · exact Complex.ext (by dsimp; linarith) (by dsimp; linarith)
  · exact Complex.ext (by dsimp; linarith) (by dsimp; linarith)
  · exact Complex.ext (by dsimp; linarith) (by dsimp; linarith)

set_option maxHeartbeats 400000 in
/-- Explicit Lie algebra isomorphism `vecStabilizer (imU 0 - imV 0) ≃ₗ⁅ℝ⁆ su21`. -/
def vecStabilizerU0SubV0LieEquivSU21 :
    vecStabilizer (imU 0 - imV 0) ≃ₗ⁅ℝ⁆ su21 where
  toFun D := ⟨su21MatOfParams (canonicalParameterLinearEquiv.symm D.1),
    su21MatOfParams_mem _⟩
  invFun M := ⟨canonicalParameterLinearEquiv (su21MatToU0SubV0Params M.1), by
    rw [mem_vecStabilizer_u0SubV0_iff, LinearEquiv.symm_apply_apply]
    simp [su21MatToU0SubV0Params]⟩
  left_inv D := by
    apply Subtype.ext
    apply canonicalParameterLinearEquiv.symm.injective
    rw [LinearEquiv.symm_apply_apply]
    have h := (mem_vecStabilizer_u0SubV0_iff D.1).mp D.2
    funext j
    fin_cases j <;>
      simp [su21MatToU0SubV0Params, su21MatOfParams,
        h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2] <;>
      ring
  right_inv M := by
    apply Subtype.ext
    have hc := su21_matrix_coords M.2
    rcases hc with ⟨h00r, h11r, h22r, htr, h10, h20, h21⟩
    have h10r := congrArg Complex.re h10
    have h10i := congrArg Complex.im h10
    have h20r := congrArg Complex.re h20
    have h20i := congrArg Complex.im h20
    have h21r := congrArg Complex.re h21
    have h21i := congrArg Complex.im h21
    simp only [Complex.conj_re, Complex.conj_im, Complex.neg_re, Complex.neg_im,
      Complex.star_def] at h10r h10i h20r h20i h21r h21i
    change su21MatOfParams (canonicalParameterLinearEquiv.symm
      (canonicalParameterLinearEquiv (su21MatToU0SubV0Params M.1))) = M.1
    rw [LinearEquiv.symm_apply_apply]
    ext i j
    fin_cases i <;> fin_cases j <;> apply Complex.ext <;>
      simp [su21MatOfParams, su21MatToU0SubV0Params, Complex.add_re, Complex.add_im,
        Complex.sub_re, Complex.sub_im, Complex.neg_re, Complex.neg_im,
        Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im,
        Complex.ofReal_re, Complex.ofReal_im, h00r, h11r, h22r, htr,
        h10r, h10i, h20r, h20i, h21r, h21i] <;>
      linarith
  map_add' D E := by
    apply Subtype.ext
    ext i j
    fin_cases i <;> fin_cases j <;> apply Complex.ext <;>
      simp [su21MatOfParams, map_add] <;> ring
  map_smul' r D := by
    apply Subtype.ext
    ext i j
    fin_cases i <;> fin_cases j <;> apply Complex.ext <;>
      simp [su21MatOfParams, map_smul] <;> ring
  map_lie' {D E} := by
    apply Subtype.ext
    let A := su21MatOfParams (canonicalParameterLinearEquiv.symm D.1)
    let B := su21MatOfParams (canonicalParameterLinearEquiv.symm E.1)
    let C := su21MatOfParams (canonicalParameterLinearEquiv.symm ⁅D, E⁆.1)
    change C = A * B - B * A
    ext i j
    have hj (j0 : Fin 3) :
        (fun k => C k j0) = fun k => (A * B - B * A) k j0 := by
      have hact (W : CZ)
          (hCW : ⁅D, E⁆.1.1 W =
            (C 0 j0).re • su21W0 + (C 0 j0).im • su21IW0 +
            (C 1 j0).re • su21W1 + (C 1 j0).im • su21IW1 +
            (C 2 j0).re • su21W2 + (C 2 j0).im • su21IW2)
          (hEW : E.1.1 W =
            (B 0 j0).re • su21W0 + (B 0 j0).im • su21IW0 +
            (B 1 j0).re • su21W1 + (B 1 j0).im • su21IW1 +
            (B 2 j0).re • su21W2 + (B 2 j0).im • su21IW2)
          (hDW : D.1.1 W =
            (A 0 j0).re • su21W0 + (A 0 j0).im • su21IW0 +
            (A 1 j0).re • su21W1 + (A 1 j0).im • su21IW1 +
            (A 2 j0).re • su21W2 + (A 2 j0).im • su21IW2) :
          (C 0 j0 - (A * B - B * A) 0 j0).re • su21W0 +
          (C 0 j0 - (A * B - B * A) 0 j0).im • su21IW0 +
          (C 1 j0 - (A * B - B * A) 1 j0).re • su21W1 +
          (C 1 j0 - (A * B - B * A) 1 j0).im • su21IW1 +
          (C 2 j0 - (A * B - B * A) 2 j0).re • su21W2 +
          (C 2 j0 - (A * B - B * A) 2 j0).im • su21IW2 = 0 := by
        have h1 : (D.1 : Der).1 ((E.1 : Der).1 W) =
            ((A * B) 0 j0).re • su21W0 + ((A * B) 0 j0).im • su21IW0 +
            ((A * B) 1 j0).re • su21W1 + ((A * B) 1 j0).im • su21IW1 +
            ((A * B) 2 j0).re • su21W2 + ((A * B) 2 j0).im • su21IW2 :=
          der_u0SubV0_comp_on D E W j0 hEW
        have h2 : (E.1 : Der).1 ((D.1 : Der).1 W) =
            ((B * A) 0 j0).re • su21W0 + ((B * A) 0 j0).im • su21IW0 +
            ((B * A) 1 j0).re • su21W1 + ((B * A) 1 j0).im • su21IW1 +
            ((B * A) 2 j0).re • su21W2 + ((B * A) 2 j0).im • su21IW2 :=
          der_u0SubV0_comp_on E D W j0 hDW
        have hbr : (⁅D, E⁆.1 : Der).1 W =
            (D.1 : Der).1 ((E.1 : Der).1 W) - (E.1 : Der).1 ((D.1 : Der).1 W) := rfl
        rw [hCW, h1, h2] at hbr
        have hsub :
            (C 0 j0).re • su21W0 + (C 0 j0).im • su21IW0 +
            (C 1 j0).re • su21W1 + (C 1 j0).im • su21IW1 +
            (C 2 j0).re • su21W2 + (C 2 j0).im • su21IW2 -
            ((((A * B) 0 j0).re • su21W0 + ((A * B) 0 j0).im • su21IW0 +
              ((A * B) 1 j0).re • su21W1 + ((A * B) 1 j0).im • su21IW1 +
              ((A * B) 2 j0).re • su21W2 + ((A * B) 2 j0).im • su21IW2) -
             (((B * A) 0 j0).re • su21W0 + ((B * A) 0 j0).im • su21IW0 +
              ((B * A) 1 j0).re • su21W1 + ((B * A) 1 j0).im • su21IW1 +
              ((B * A) 2 j0).re • su21W2 + ((B * A) 2 j0).im • su21IW2)) = 0 :=
          sub_eq_zero.mpr hbr
        simp only [Complex.sub_re, Complex.sub_im, Matrix.sub_apply, sub_smul] at hsub ⊢
        rw [← hsub]
        abel
      have hcomboZero :
          (C 0 j0 - (A * B - B * A) 0 j0).re • su21W0 +
          (C 0 j0 - (A * B - B * A) 0 j0).im • su21IW0 +
          (C 1 j0 - (A * B - B * A) 1 j0).re • su21W1 +
          (C 1 j0 - (A * B - B * A) 1 j0).im • su21IW1 +
          (C 2 j0 - (A * B - B * A) 2 j0).re • su21W2 +
          (C 2 j0 - (A * B - B * A) 2 j0).im • su21IW2 = 0 := by
        fin_cases j0
        · exact hact su21W0 (der_u0SubV0_on_w0 ⁅D, E⁆)
            (der_u0SubV0_on_w0 E) (der_u0SubV0_on_w0 D)
        · exact hact su21W1 (der_u0SubV0_on_w1 ⁅D, E⁆)
            (der_u0SubV0_on_w1 E) (der_u0SubV0_on_w1 D)
        · exact hact su21W2 (der_u0SubV0_on_w2 ⁅D, E⁆)
            (der_u0SubV0_on_w2 E) (der_u0SubV0_on_w2 D)
      have hcoeff := su21_basis_combination_inj
        (fun k => C k j0 - (A * B - B * A) k j0) hcomboZero
      funext k
      have hk := congrFun hcoeff k
      exact sub_eq_zero.mp hk
    exact congrFun (hj j) i

theorem su21_finrank : Module.finrank ℝ su21 = 8 := by
  rw [← (vecStabilizerU0SubV0LieEquivSU21 : vecStabilizer (imU 0 - imV 0) ≃ₗ[ℝ] su21).finrank_eq,
    vecStabilizer_u0SubV0_finrank]

/-! ### 2.2 `vecStabilizer imE11SubE22 = peirceStabilizer ≃ₗ⁅ℝ⁆ sl3Subalgebra` (dimension 8) -/

/-- The real Lie subalgebra of traceless `3 × 3` matrices `sl(3, ℝ)` (avoiding any orphan
`LieRing` instance on `SplitG2SL3Concrete.SL3`). -/
def sl3Subalgebra : LieSubalgebra ℝ (Matrix (Fin 3) (Fin 3) ℝ) where
  carrier := {M | Matrix.trace M = 0}
  zero_mem' := by simp
  add_mem' := fun {A B} hA hB => by
    change Matrix.trace (A + B) = 0
    rw [Matrix.trace_add, hA, hB, add_zero]
  smul_mem' := fun r {A} hA => by
    change Matrix.trace (r • A) = 0
    rw [Matrix.trace_smul, hA, smul_zero]
  lie_mem' := fun {A B} _ _ => by
    change Matrix.trace (A * B - B * A) = 0
    rw [Matrix.trace_sub, Matrix.trace_mul_comm, sub_self]

/-- Canonical value-level correspondence between `sl3Subalgebra` and `SplitG2SL3Concrete.SL3`. -/
def sl3SubalgebraToSL3 (M : sl3Subalgebra) : InfoGeometry.Physics.SplitG2SL3Concrete.SL3 :=
  ⟨M.1, M.2⟩

def sl3ToSl3Subalgebra (M : InfoGeometry.Physics.SplitG2SL3Concrete.SL3) : sl3Subalgebra :=
  ⟨M.1, M.2⟩

@[simp] theorem sl3SubalgebraToSL3_val (M : sl3Subalgebra) :
    (sl3SubalgebraToSL3 M).1 = M.1 := rfl

theorem sl3Subalgebra_bracket_eq_commutator (A B : sl3Subalgebra) :
    (⁅A, B⁆ : sl3Subalgebra).1 =
      (InfoGeometry.Physics.SplitG2SL3Concrete.commutator
        (sl3SubalgebraToSL3 A) (sl3SubalgebraToSL3 B)).1 := rfl

theorem vecStabilizer_E11SubE22_eq_peirceStabilizer :
    vecStabilizer imE11SubE22 = peirceStabilizer := by
  ext D
  rw [mem_vecStabilizer_iff, mem_peirceStabilizer]
  constructor
  · intro h
    have hsum : D.1 peircePlus + D.1 peirceMinus = 0 := by
      have h1 : peircePlus + peirceMinus = (1 : CZ) := by
        apply ZornMatrix.ext <;> simp [peircePlus, peirceMinus, one_a, one_b, one_x, one_y]
      rw [← map_add, h1, derivation_maps_one_zero]
    have hsub : D.1 peircePlus - D.1 peirceMinus = 0 := by
      change D.1 (peircePlus - peirceMinus) = 0 at h
      rw [← map_sub]
      exact h
    have h2plus : (2 : ℝ) • D.1 peircePlus = 0 := by
      rw [two_smul]
      linear_combination (norm := abel) hsum + hsub
    have hplus : D.1 peircePlus = 0 := (smul_eq_zero.mp h2plus).resolve_left (by norm_num)
    have hminus : D.1 peirceMinus = 0 := by linear_combination (norm := abel) hsum - hplus
    exact ⟨hplus, hminus⟩
  · rintro ⟨hp, hm⟩
    change D.1 (peircePlus - peirceMinus) = 0
    rw [map_sub, hp, hm, sub_zero]

theorem mem_vecStabilizer_E11SubE22_iff (D : Der) :
    D ∈ vecStabilizer imE11SubE22 ↔
      let p := canonicalParameterLinearEquiv.symm D
      p 0 = 0 ∧ p 3 = 0 ∧ p 4 = 0 ∧ p 8 = 0 ∧ p 9 = 0 ∧ p 10 = 0 := by
  let p := canonicalParameterLinearEquiv.symm D
  rw [mem_vecStabilizer_iff]
  have hiff : D.1 imE11SubE22.1 = 0 ↔ parameterAction p (E11 - E22) = 0 := by
    dsimp only [p]
    rw [← canonicalVectorEquiv.injective.eq_iff, canonicalVectorEquiv_der_apply,
      canonicalVectorEquiv_zero, imE11SubE22_canonicalVector]
    rfl
  rw [hiff]
  constructor
  · intro h
    have hv0 := congrArg (fun Z : VZ => Z.v 0) h
    have hv1 := congrArg (fun Z : VZ => Z.v 1) h
    have hv2 := congrArg (fun Z : VZ => Z.v 2) h
    have hw0 := congrArg (fun Z : VZ => Z.w 0) h
    have hw1 := congrArg (fun Z : VZ => Z.w 1) h
    have hw2 := congrArg (fun Z : VZ => Z.w 2) h
    simp [parameterAction, InfoGeometry.Algebra.ZornVectorMatrix.sub,
      vz_sub_a, vz_sub_b, vz_sub_v, vz_sub_w,
      E11, E22, InfoGeometry.Algebra.ZornVectorMatrix.zero_v,
      InfoGeometry.Algebra.ZornVectorMatrix.zero_w] at hv0 hv1 hv2 hw0 hw1 hw2
    dsimp only [p]
    refine ⟨by linarith, by linarith, by linarith, by linarith, by linarith, by linarith⟩
  · rintro ⟨h0, h3, h4, h8, h9, h10⟩
    refine vz_ext ?_ ?_ ?_ ?_
    · simp [p, parameterAction, vz_sub_a, vz_sub_b, vz_sub_v, vz_sub_w,
        E11, E22, h0, h3, h4, h8, h9, h10]
    · funext i; fin_cases i <;>
        simp [p, parameterAction, vz_sub_a, vz_sub_b, vz_sub_v, vz_sub_w,
          E11, E22, h0, h3, h4, h8, h9, h10]
    · funext i; fin_cases i <;>
        simp [p, parameterAction, vz_sub_a, vz_sub_b, vz_sub_v, vz_sub_w,
          E11, E22, h0, h3, h4, h8, h9, h10]
    · simp [p, parameterAction, vz_sub_a, vz_sub_b, vz_sub_v, vz_sub_w,
        E11, E22, h0, h3, h4, h8, h9, h10]

private theorem parameterMatrix_add (p q : Params) :
    parameterMatrix (p + q) = parameterMatrix p + parameterMatrix q := by
  ext i j
  rw [Matrix.add_apply]
  fin_cases i <;> fin_cases j <;> simp [parameterMatrix] <;> ring

private theorem parameterMatrix_smul (r : ℝ) (p : Params) :
    parameterMatrix (r • p) = r • parameterMatrix p := by
  ext i j
  rw [Matrix.smul_apply, smul_eq_mul]
  fin_cases i <;> fin_cases j <;> simp [parameterMatrix] <;> ring

/-- Explicit Lie algebra isomorphism `vecStabilizer imE11SubE22 ≃ₗ⁅ℝ⁆ sl3Subalgebra`. -/
def vecStabilizerE11SubE22LieEquivSL3 :
    vecStabilizer imE11SubE22 ≃ₗ⁅ℝ⁆ sl3Subalgebra :=
  (LieEquiv.ofEq _ _ (by
    ext D
    exact SetLike.ext_iff.mp vecStabilizer_E11SubE22_eq_peirceStabilizer D)).trans
  { toFun := fun D => ⟨(stabilizerMatrixSL3 D).1, parameterMatrix_trace_zero _⟩
    invFun := fun M => sl3ToPeirceStabilizer (sl3ToSl3Subalgebra M)
    left_inv := fun D => sl3ToPeirceStabilizer_stabilizerMatrixSL3 D
    right_inv := fun M => Subtype.ext (congrArg Subtype.val
      (stabilizerMatrixSL3_sl3ToPeirceStabilizer (sl3ToSl3Subalgebra M)))
    map_add' := fun D E => Subtype.ext (by
      change parameterMatrix (derivationParameters
        (canonicalToVectorDerivation (D.1 + E.1))) = _
      have hD : canonicalToVectorDerivation (D.1 + E.1) =
          canonicalToVectorDerivation D.1 + canonicalToVectorDerivation E.1 :=
        vectorCanonicalLinearEquiv.symm.map_add D.1 E.1
      have hp : derivationParameters (canonicalToVectorDerivation (D.1 + E.1)) =
          derivationParameters (canonicalToVectorDerivation D.1) +
            derivationParameters (canonicalToVectorDerivation E.1) := by
        rw [hD]
        funext i
        fin_cases i <;> rfl
      rw [hp]
      change parameterMatrix
          (derivationParameters (canonicalToVectorDerivation D.1) +
            derivationParameters (canonicalToVectorDerivation E.1)) =
        parameterMatrix (derivationParameters (canonicalToVectorDerivation D.1)) +
          parameterMatrix (derivationParameters (canonicalToVectorDerivation E.1))
      exact parameterMatrix_add _ _)
    map_smul' := fun r D => Subtype.ext (by
      change parameterMatrix (derivationParameters
        (canonicalToVectorDerivation (r • D.1))) = _
      have hD : canonicalToVectorDerivation (r • D.1) =
          r • canonicalToVectorDerivation D.1 :=
        vectorCanonicalLinearEquiv.symm.map_smul r D.1
      have hp : derivationParameters (canonicalToVectorDerivation (r • D.1)) =
          r • derivationParameters (canonicalToVectorDerivation D.1) := by
        rw [hD]
        funext i
        fin_cases i <;> rfl
      rw [hp]
      change parameterMatrix
          (r • derivationParameters (canonicalToVectorDerivation D.1)) =
        r • parameterMatrix (derivationParameters (canonicalToVectorDerivation D.1))
      exact parameterMatrix_smul _ _)
    map_lie' := fun {D E} => Subtype.ext (congrArg Subtype.val (stabilizerMatrixSL3_lie D E)) }

private def sl3CoordEquiv : (Fin 8 → ℝ) ≃ₗ[ℝ] sl3Subalgebra where
  toFun c :=
    ⟨!![c 0, c 1, c 2; c 3, c 4, c 5; c 6, c 7, -(c 0 + c 4)], by
      change Matrix.trace _ = 0
      rw [Matrix.trace_fin_three]
      simp⟩
  invFun M := ![M.1 0 0, M.1 0 1, M.1 0 2, M.1 1 0, M.1 1 1, M.1 1 2, M.1 2 0, M.1 2 1]
  left_inv c := by funext i; fin_cases i <;> simp
  right_inv M := by
    apply Subtype.ext
    have htr := M.2
    change Matrix.trace M.1 = 0 at htr
    rw [Matrix.trace_fin_three] at htr
    ext i j
    fin_cases i <;> fin_cases j <;> simp <;> try linarith
  map_add' c₁ c₂ := by
    apply Subtype.ext; ext i j
    fin_cases i <;> fin_cases j <;> simp <;> ring
  map_smul' r c := by
    apply Subtype.ext; ext i j
    fin_cases i <;> fin_cases j <;> simp <;> ring

theorem sl3Subalgebra_finrank : Module.finrank ℝ sl3Subalgebra = 8 := by
  rw [← sl3CoordEquiv.finrank_eq]
  simp

theorem vecStabilizer_E11SubE22_finrank :
    Module.finrank ℝ (vecStabilizer imE11SubE22) = 8 := by
  rw [(vecStabilizerE11SubE22LieEquivSL3 :
    vecStabilizer imE11SubE22 ≃ₗ[ℝ] sl3Subalgebra).finrank_eq, sl3Subalgebra_finrank]

/-! ### 2.3 Null-vector stabilizer (8D), null-ray stabilizer (9D), and 9D contact parabolic -/

theorem mem_vecStabilizer_u0_iff (D : Der) :
    D ∈ vecStabilizer (imU 0) ↔
      let p := canonicalParameterLinearEquiv.symm D
      p 0 = 0 ∧ p 1 = 0 ∧ p 2 = 0 ∧ p 4 = 0 ∧ p 6 = -p 13 ∧ p 9 = 0 := by
  let p := canonicalParameterLinearEquiv.symm D
  rw [mem_vecStabilizer_iff]
  have hiff : D.1 (imU 0).1 = 0 ↔ parameterAction p (U 0) = 0 := by
    dsimp only [p]
    rw [← canonicalVectorEquiv.injective.eq_iff, canonicalVectorEquiv_der_apply,
      canonicalVectorEquiv_zero, imU_canonicalVector]
    rfl
  rw [hiff]
  constructor
  · intro h
    have ha := congrArg (fun Z : VZ => Z.a) h
    have hv0 := congrArg (fun Z : VZ => Z.v 0) h
    have hv1 := congrArg (fun Z : VZ => Z.v 1) h
    have hv2 := congrArg (fun Z : VZ => Z.v 2) h
    have hw1 := congrArg (fun Z : VZ => Z.w 1) h
    have hw2 := congrArg (fun Z : VZ => Z.w 2) h
    simp [parameterAction, U, basis] at ha hv0 hv1 hv2 hw1 hw2
    dsimp only [p]
    refine ⟨by linarith, by linarith, by linarith, by linarith, by linarith, by linarith⟩
  · rintro ⟨h0, h1, h2, h4, h6, h9⟩
    refine vz_ext ?_ ?_ ?_ ?_
    · simp [p, parameterAction, U, basis, h0, h1, h2, h4, h6, h9]
    · funext i; fin_cases i <;>
        simp [p, parameterAction, U, basis, h0, h1, h2, h4, h6, h9]
    · funext i; fin_cases i <;>
        simp [p, parameterAction, U, basis, h0, h1, h2, h4, h6, h9]
    · simp [p, parameterAction, U, basis, h0, h1, h2, h4, h6, h9]

private def vecU0CoordEquiv : (Fin 8 → ℝ) ≃ₗ[ℝ] vecStabilizer (imU 0) where
  toFun c :=
    ⟨canonicalParameterLinearEquiv
      ![0, 0, 0, c 0, 0, c 1, -c 7, c 2, c 3, 0, c 4, c 5, c 6, c 7], by
      rw [mem_vecStabilizer_u0_iff, LinearEquiv.symm_apply_apply]
      simp⟩
  invFun D :=
    let p := canonicalParameterLinearEquiv.symm D.1
    ![p 3, p 5, p 7, p 8, p 10, p 11, p 12, p 13]
  left_inv c := by funext i; fin_cases i <;> simp
  right_inv D := by
    apply Subtype.ext
    apply canonicalParameterLinearEquiv.symm.injective
    rw [LinearEquiv.symm_apply_apply]
    have h := (mem_vecStabilizer_u0_iff D.1).mp D.2
    funext j; fin_cases j <;> simp [h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2]
  map_add' c₁ c₂ := by
    apply Subtype.ext
    change canonicalParameterLinearEquiv _ = canonicalParameterLinearEquiv _ + canonicalParameterLinearEquiv _
    rw [← map_add]; congr 1
    funext j; fin_cases j <;> simp <;> ring
  map_smul' r c := by
    apply Subtype.ext
    change canonicalParameterLinearEquiv _ = r • canonicalParameterLinearEquiv _
    rw [← map_smul]; congr 1
    funext j; fin_cases j <;> simp

theorem vecStabilizer_u0_finrank :
    Module.finrank ℝ (vecStabilizer (imU 0)) = 8 := by
  rw [← vecU0CoordEquiv.finrank_eq]
  simp

theorem mem_rayStabilizer_u0_iff (D : Der) :
    D ∈ rayStabilizer (imU 0) ↔
      let p := canonicalParameterLinearEquiv.symm D
      p 0 = 0 ∧ p 1 = 0 ∧ p 2 = 0 ∧ p 4 = 0 ∧ p 9 = 0 := by
  let p := canonicalParameterLinearEquiv.symm D
  rw [mem_rayStabilizer_iff]
  constructor
  · rintro ⟨c, hc⟩
    have hact : parameterAction p (U 0) = c • U 0 := by
      dsimp only [p]
      rw [← imU_canonicalVector 0, ← canonicalVectorEquiv_der_apply, hc,
        canonicalVectorEquiv_smul, imU_canonicalVector]
      rfl
    have ha := congrArg (fun Z : VZ => Z.a) hact
    have hv1 := congrArg (fun Z : VZ => Z.v 1) hact
    have hv2 := congrArg (fun Z : VZ => Z.v 2) hact
    have hw1 := congrArg (fun Z : VZ => Z.w 1) hact
    have hw2 := congrArg (fun Z : VZ => Z.w 2) hact
    simp [parameterAction, U, basis, smul_a', smul_v', smul_w'] at ha hv1 hv2 hw1 hw2
    dsimp only [p]
    refine ⟨by linarith, by linarith, by linarith, by linarith, by linarith⟩
  · rintro ⟨h0, h1, h2, h4, h9⟩
    refine ⟨p 6 + p 13, ?_⟩
    apply canonicalVectorEquiv.injective
    rw [canonicalVectorEquiv_der_apply, canonicalVectorEquiv_smul, imU_canonicalVector]
    refine vz_ext ?_ ?_ ?_ ?_
    · simp [p, parameterAction, U, basis, h0, h1, h2, h4, h9]
    · funext i; fin_cases i <;>
        simp [p, parameterAction, U, basis, h0, h1, h2, h4, h9]
    · funext i; fin_cases i <;>
        simp [p, parameterAction, U, basis, h0, h1, h2, h4, h9]
    · simp [p, parameterAction, U, basis, h0, h1, h2, h4, h9]

private def rayU0CoordEquiv : (Fin 9 → ℝ) ≃ₗ[ℝ] rayStabilizer (imU 0) where
  toFun c :=
    ⟨canonicalParameterLinearEquiv
      ![0, 0, 0, c 0, 0, c 1, c 2, c 3, c 4, 0, c 5, c 6, c 7, c 8], by
      rw [mem_rayStabilizer_u0_iff, LinearEquiv.symm_apply_apply]
      simp⟩
  invFun D :=
    let p := canonicalParameterLinearEquiv.symm D.1
    ![p 3, p 5, p 6, p 7, p 8, p 10, p 11, p 12, p 13]
  left_inv c := by funext i; fin_cases i <;> simp
  right_inv D := by
    apply Subtype.ext
    apply canonicalParameterLinearEquiv.symm.injective
    rw [LinearEquiv.symm_apply_apply]
    have h := (mem_rayStabilizer_u0_iff D.1).mp D.2
    funext j; fin_cases j <;> simp [h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2]
  map_add' c₁ c₂ := by
    apply Subtype.ext
    change canonicalParameterLinearEquiv _ = canonicalParameterLinearEquiv _ + canonicalParameterLinearEquiv _
    rw [← map_add]; congr 1
    funext j; fin_cases j <;> simp <;> ring
  map_smul' r c := by
    apply Subtype.ext
    change canonicalParameterLinearEquiv _ = r • canonicalParameterLinearEquiv _
    rw [← map_smul]; congr 1
    funext j; fin_cases j <;> simp

theorem rayStabilizer_u0_finrank :
    Module.finrank ℝ (rayStabilizer (imU 0)) = 9 := by
  rw [← rayU0CoordEquiv.finrank_eq]
  simp

theorem mem_rayStabilizer_u1_iff (D : Der) :
    D ∈ rayStabilizer (imU 1) ↔
      let p := canonicalParameterLinearEquiv.symm D
      p 3 = 0 ∧ p 4 = 0 ∧ p 5 = 0 ∧ p 7 = 0 ∧ p 10 = 0 := by
  let p := canonicalParameterLinearEquiv.symm D
  rw [mem_rayStabilizer_iff]
  constructor
  · rintro ⟨c, hc⟩
    have hact : parameterAction p (U 1) = c • U 1 := by
      dsimp only [p]
      rw [← imU_canonicalVector 1, ← canonicalVectorEquiv_der_apply, hc,
        canonicalVectorEquiv_smul, imU_canonicalVector]
      rfl
    have ha := congrArg (fun Z : VZ => Z.a) hact
    have hv0 := congrArg (fun Z : VZ => Z.v 0) hact
    have hv2 := congrArg (fun Z : VZ => Z.v 2) hact
    have hw0 := congrArg (fun Z : VZ => Z.w 0) hact
    have hw2 := congrArg (fun Z : VZ => Z.w 2) hact
    simp [parameterAction, U, basis, smul_a', smul_v', smul_w'] at ha hv0 hv2 hw0 hw2
    dsimp only [p]
    refine ⟨by linarith, by linarith, by linarith, by linarith, by linarith⟩
  · rintro ⟨h3, h4, h5, h7, h10⟩
    refine ⟨-p 6, ?_⟩
    apply canonicalVectorEquiv.injective
    rw [canonicalVectorEquiv_der_apply, canonicalVectorEquiv_smul, imU_canonicalVector]
    refine vz_ext ?_ ?_ ?_ ?_
    · simp [p, parameterAction, U, basis, h3, h4, h5, h7, h10]
    · funext i; fin_cases i <;>
        simp [p, parameterAction, U, basis, h3, h4, h5, h7, h10]
    · funext i; fin_cases i <;>
        simp [p, parameterAction, U, basis, h3, h4, h5, h7, h10]
    · simp [p, parameterAction, U, basis, h3, h4, h5, h7, h10]

private def rayU1CoordEquiv : (Fin 9 → ℝ) ≃ₗ[ℝ] rayStabilizer (imU 1) where
  toFun c :=
    ⟨canonicalParameterLinearEquiv
      ![c 0, c 1, c 2, 0, 0, 0, c 3, 0, c 4, c 5, 0, c 6, c 7, c 8], by
      rw [mem_rayStabilizer_u1_iff, LinearEquiv.symm_apply_apply]
      simp⟩
  invFun D :=
    let p := canonicalParameterLinearEquiv.symm D.1
    ![p 0, p 1, p 2, p 6, p 8, p 9, p 11, p 12, p 13]
  left_inv c := by funext i; fin_cases i <;> simp
  right_inv D := by
    apply Subtype.ext
    apply canonicalParameterLinearEquiv.symm.injective
    rw [LinearEquiv.symm_apply_apply]
    have h := (mem_rayStabilizer_u1_iff D.1).mp D.2
    funext j; fin_cases j <;> simp [h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2]
  map_add' c₁ c₂ := by
    apply Subtype.ext
    change canonicalParameterLinearEquiv _ = canonicalParameterLinearEquiv _ + canonicalParameterLinearEquiv _
    rw [← map_add]; congr 1
    funext j; fin_cases j <;> simp <;> ring
  map_smul' r c := by
    apply Subtype.ext
    change canonicalParameterLinearEquiv _ = r • canonicalParameterLinearEquiv _
    rw [← map_smul]; congr 1
    funext j; fin_cases j <;> simp

theorem rayStabilizer_u1_finrank :
    Module.finrank ℝ (rayStabilizer (imU 1)) = 9 := by
  rw [← rayU1CoordEquiv.finrank_eq]
  simp

/-- The 9-dimensional contact parabolic Lie subalgebra `g_0 ⊕ g_1 ⊕ g_2` of `Der`. -/
def contactParabolic : LieSubalgebra ℝ Der where
  toSubmodule := g22GradeSubmodule 0 ⊔ g22GradeSubmodule 1 ⊔ g22GradeSubmodule 2
  lie_mem' := by
    intro X Y hX hY
    rcases Submodule.mem_sup.mp hX with ⟨x01, hx01, x2, hx2, rfl⟩
    rcases Submodule.mem_sup.mp hx01 with ⟨x0, hx0, x1, hx1, rfl⟩
    rcases Submodule.mem_sup.mp hY with ⟨y01, hy01, y2, hy2, rfl⟩
    rcases Submodule.mem_sup.mp hy01 with ⟨y0, hy0, y1, hy1, rfl⟩
    have hmem (i j : ℤ) (hi : i = 0 ∨ i = 1 ∨ i = 2) (hj : j = 0 ∨ j = 1 ∨ j = 2)
        {A B : Der} (hA : A ∈ g22GradeSubmodule i) (hB : B ∈ g22GradeSubmodule j) :
        ⁅A, B⁆ ∈ g22GradeSubmodule 0 ⊔ g22GradeSubmodule 1 ⊔ g22GradeSubmodule 2 := by
      have hab := lie_mem_g22GradeSubmodule_add hA hB
      rcases hi with rfl | rfl | rfl <;> rcases hj with rfl | rfl | rfl
      · exact Submodule.mem_sup_left (Submodule.mem_sup_left hab)
      · exact Submodule.mem_sup_left (Submodule.mem_sup_right hab)
      · exact Submodule.mem_sup_right hab
      · exact Submodule.mem_sup_left (Submodule.mem_sup_right hab)
      · exact Submodule.mem_sup_right hab
      · have h0 : ⁅A, B⁆ = 0 := by
          rw [show (1 : ℤ) + 2 = 3 by norm_num,
            g22GradeSubmodule_eq_bot_of_not_mem 3 (by decide)] at hab
          exact hab
        rw [h0]; exact Submodule.zero_mem _
      · exact Submodule.mem_sup_right hab
      · have h0 : ⁅A, B⁆ = 0 := by
          rw [show (2 : ℤ) + 1 = 3 by norm_num,
            g22GradeSubmodule_eq_bot_of_not_mem 3 (by decide)] at hab
          exact hab
        rw [h0]; exact Submodule.zero_mem _
      · have h0 : ⁅A, B⁆ = 0 := by
          rw [show (2 : ℤ) + 2 = 4 by norm_num,
            g22GradeSubmodule_eq_bot_of_not_mem 4 (by decide)] at hab
          exact hab
        rw [h0]; exact Submodule.zero_mem _
    simp only [add_lie, lie_add]
    refine Submodule.add_mem _ (Submodule.add_mem _ ?_ ?_) ?_
    · refine Submodule.add_mem _ (Submodule.add_mem _ ?_ ?_) ?_
      · exact hmem 0 0 (Or.inl rfl) (Or.inl rfl) hx0 hy0
      · exact hmem 1 0 (Or.inr (Or.inl rfl)) (Or.inl rfl) hx1 hy0
      · exact hmem 2 0 (Or.inr (Or.inr rfl)) (Or.inl rfl) hx2 hy0
    · refine Submodule.add_mem _ (Submodule.add_mem _ ?_ ?_) ?_
      · exact hmem 0 1 (Or.inl rfl) (Or.inr (Or.inl rfl)) hx0 hy1
      · exact hmem 1 1 (Or.inr (Or.inl rfl)) (Or.inr (Or.inl rfl)) hx1 hy1
      · exact hmem 2 1 (Or.inr (Or.inr rfl)) (Or.inr (Or.inl rfl)) hx2 hy1
    · refine Submodule.add_mem _ (Submodule.add_mem _ ?_ ?_) ?_
      · exact hmem 0 2 (Or.inl rfl) (Or.inr (Or.inr rfl)) hx0 hy2
      · exact hmem 1 2 (Or.inr (Or.inl rfl)) (Or.inr (Or.inr rfl)) hx1 hy2
      · exact hmem 2 2 (Or.inr (Or.inr rfl)) (Or.inr (Or.inr rfl)) hx2 hy2

theorem mem_contactParabolic_iff (D : Der) :
    D ∈ contactParabolic ↔
      let p := canonicalParameterLinearEquiv.symm D
      p 2 = 0 ∧ p 3 = 0 ∧ p 4 = 0 ∧ p 5 = 0 ∧ p 7 = 0 := by
  let p := canonicalParameterLinearEquiv.symm D
  constructor
  · intro hD
    change D ∈ g22GradeSubmodule 0 ⊔ g22GradeSubmodule 1 ⊔ g22GradeSubmodule 2 at hD
    rcases Submodule.mem_sup.mp hD with ⟨d01, hd01, d2, hd2, rfl⟩
    rcases Submodule.mem_sup.mp hd01 with ⟨d0, hd0, d1, hd1, rfl⟩
    have h0 := (mem_g22GradeSubmodule_iff_coord_zero 0 d0).mp hd0
    have h1 := (mem_g22GradeSubmodule_iff_coord_zero 1 d1).mp hd1
    have h2 := (mem_g22GradeSubmodule_iff_coord_zero 2 d2).mp hd2
    refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;>
      simp [p, map_add, h0 2 (by decide), h0 3 (by decide), h0 4 (by decide), h0 5 (by decide), h0 7 (by decide),
        h1 2 (by decide), h1 3 (by decide), h1 4 (by decide), h1 5 (by decide), h1 7 (by decide),
        h2 2 (by decide), h2 3 (by decide), h2 4 (by decide), h2 5 (by decide), h2 7 (by decide)]
  · rintro ⟨h2, h3, h4, h5, h7⟩
    have h0 : p 0 • rootDerivation 0 + p 6 • rootDerivation 6 +
        p 10 • rootDerivation 10 + p 13 • rootDerivation 13 ∈ g22GradeSubmodule 0 :=
      Submodule.add_mem _ (Submodule.add_mem _ (Submodule.add_mem _
        (Submodule.smul_mem _ _ (rootDerivation_mem_g22GradeSubmodule 0))
        (Submodule.smul_mem _ _ (rootDerivation_mem_g22GradeSubmodule 6)))
        (Submodule.smul_mem _ _ (rootDerivation_mem_g22GradeSubmodule 10)))
        (Submodule.smul_mem _ _ (rootDerivation_mem_g22GradeSubmodule 13))
    have h1 : p 1 • rootDerivation 1 + p 8 • rootDerivation 8 +
        p 9 • rootDerivation 9 + p 11 • rootDerivation 11 ∈ g22GradeSubmodule 1 :=
      Submodule.add_mem _ (Submodule.add_mem _ (Submodule.add_mem _
        (Submodule.smul_mem _ _ (rootDerivation_mem_g22GradeSubmodule 1))
        (Submodule.smul_mem _ _ (rootDerivation_mem_g22GradeSubmodule 8)))
        (Submodule.smul_mem _ _ (rootDerivation_mem_g22GradeSubmodule 9)))
        (Submodule.smul_mem _ _ (rootDerivation_mem_g22GradeSubmodule 11))
    have h2mem : p 12 • rootDerivation 12 ∈ g22GradeSubmodule 2 :=
      Submodule.smul_mem _ _ (rootDerivation_mem_g22GradeSubmodule 12)
    have hdecomp : D = (p 0 • rootDerivation 0 + p 6 • rootDerivation 6 +
        p 10 • rootDerivation 10 + p 13 • rootDerivation 13) +
        (p 1 • rootDerivation 1 + p 8 • rootDerivation 8 +
        p 9 • rootDerivation 9 + p 11 • rootDerivation 11) +
        p 12 • rootDerivation 12 := by
      rw [rootDerivation_decomp_local D]
      simp [p, Fin.sum_univ_succ, Fin.sum_univ_zero, h2, h3, h4, h5, h7]
      abel
    rw [hdecomp]
    exact Submodule.add_mem_sup (Submodule.add_mem_sup h0 h1) h2mem

theorem contactParabolic_finrank : Module.finrank ℝ contactParabolic = 9 := by
  have : FiniteDimensional ℝ Der := Module.Finite.of_basis rootDerivationBasis
  have hdisj01 : Disjoint (g22GradeSubmodule 0) (g22GradeSubmodule 1) :=
    g22GradeSubmodule_pairwise_disjoint (by norm_num)
  have hdim01 := Submodule.finrank_sup_add_finrank_inf_eq (g22GradeSubmodule 0) (g22GradeSubmodule 1)
  rw [hdisj01.eq_bot, finrank_bot, add_zero, g22GradeSubmodule_zero_finrank,
    g22GradeSubmodule_one_finrank] at hdim01
  have hdisj012 : Disjoint (g22GradeSubmodule 0 ⊔ g22GradeSubmodule 1) (g22GradeSubmodule 2) := by
    rw [Submodule.disjoint_def]
    intro D h01 h2
    rcases Submodule.mem_sup.mp h01 with ⟨d0, hd0, d1, hd1, rfl⟩
    have h0 := (mem_g22GradeSubmodule_iff_coord_zero 0 d0).mp hd0 12 (by decide)
    have h1 := (mem_g22GradeSubmodule_iff_coord_zero 1 d1).mp hd1 12 (by decide)
    have h12 : (canonicalParameterLinearEquiv.symm (d0 + d1)) 12 = 0 := by
      simp [map_add, h0, h1]
    have hzero := (mem_g22GradeSubmodule_iff_coord_zero 2 (d0 + d1)).mp h2
    apply canonicalParameterLinearEquiv.symm.injective
    rw [map_zero]
    funext j
    by_cases hj : j = 12
    · subst hj; exact h12
    · exact hzero j (by fin_cases j <;> simp [contactGradeIndex] at * <;> contradiction)
  have hdim012 := Submodule.finrank_sup_add_finrank_inf_eq
    (g22GradeSubmodule 0 ⊔ g22GradeSubmodule 1) (g22GradeSubmodule 2)
  rw [hdisj012.eq_bot, finrank_bot, add_zero, hdim01, g22GradeSubmodule_two_finrank] at hdim012
  exact hdim012

/-! ## Section 3: Pointwise, Setwise, and Restricted Stabilizers of Sub-Planes -/

/-- The pointwise stabilizer `{D ∈ Der | ∀ w ∈ W, D(w) = 0}` of a subspace `W ≤ Imaginary`. -/
def pointwiseStabilizer (W : Submodule ℝ Imaginary) : LieSubalgebra ℝ Der where
  carrier := {D | ∀ w ∈ W, D.1 w.1 = 0}
  zero_mem' := fun _ _ => rfl
  add_mem' := fun {D E} hD hE w hw => by
    change D.1 w.1 + E.1 w.1 = 0
    rw [hD w hw, hE w hw, add_zero]
  smul_mem' := fun r {D} hD w hw => by
    change r • D.1 w.1 = 0
    rw [hD w hw, smul_zero]
  lie_mem' := fun {D E} hD hE w hw => by
    change D.1 (E.1 w.1) - E.1 (D.1 w.1) = 0
    rw [hD w hw, hE w hw, map_zero, map_zero, sub_self]

/-- The setwise stabilizer `{D ∈ Der | ∀ w ∈ W, ∃ w' ∈ W, D(w) = w'}` of `W ≤ Imaginary`. -/
def setwiseStabilizer (W : Submodule ℝ Imaginary) : LieSubalgebra ℝ Der where
  carrier := {D | ∀ w ∈ W, ∃ w' ∈ W, D.1 w.1 = w'.1}
  zero_mem' := fun _ _ => ⟨0, W.zero_mem, rfl⟩
  add_mem' := fun {D E} hD hE w hw => by
    rcases hD w hw with ⟨w₁, hw₁, hDw⟩
    rcases hE w hw with ⟨w₂, hw₂, hEw⟩
    refine ⟨w₁ + w₂, W.add_mem hw₁ hw₂, ?_⟩
    change D.1 w.1 + E.1 w.1 = w₁.1 + w₂.1
    rw [hDw, hEw]
  smul_mem' := fun r {D} hD w hw => by
    rcases hD w hw with ⟨w₁, hw₁, hDw⟩
    refine ⟨r • w₁, W.smul_mem r hw₁, ?_⟩
    change r • D.1 w.1 = r • w₁.1
    rw [hDw]
  lie_mem' := fun {D E} hD hE w hw => by
    rcases hE w hw with ⟨wE, hwE, hEw⟩
    rcases hD w hw with ⟨wD, hwD, hDw⟩
    rcases hD wE hwE with ⟨wDE, hwDE, hDwE⟩
    rcases hE wD hwD with ⟨wED, hwED, hEwD⟩
    refine ⟨wDE - wED, W.sub_mem hwDE hwED, ?_⟩
    change D.1 (E.1 w.1) - E.1 (D.1 w.1) = wDE.1 - wED.1
    rw [hEw, hDw, hDwE, hEwD]

@[simp] theorem mem_pointwiseStabilizer_iff (W : Submodule ℝ Imaginary) (D : Der) :
    D ∈ pointwiseStabilizer W ↔ ∀ w ∈ W, D.1 w.1 = 0 := Iff.rfl

@[simp] theorem mem_setwiseStabilizer_iff (W : Submodule ℝ Imaginary) (D : Der) :
    D ∈ setwiseStabilizer W ↔ ∀ w ∈ W, ∃ w' ∈ W, D.1 w.1 = w'.1 := Iff.rfl

theorem pointwiseStabilizer_le_setwiseStabilizer (W : Submodule ℝ Imaginary) :
    pointwiseStabilizer W ≤ setwiseStabilizer W :=
  fun _ hD w hw => ⟨0, W.zero_mem, hD w hw⟩

/-- Restriction of `setwiseStabilizer W` to `Module.End ℝ W` as a Lie algebra homomorphism. -/
def restrictToSubplane (W : Submodule ℝ Imaginary) :
    setwiseStabilizer W →ₗ⁅ℝ⁆ Module.End ℝ W where
  toFun D :=
    { toFun := fun w =>
        ⟨⟨D.1.1 w.1.1, by
          rcases D.2 w.1 w.2 with ⟨w', _, hw'⟩
          rw [hw']
          exact w'.2⟩, by
          rcases D.2 w.1 w.2 with ⟨w', hw', hw'eq⟩
          have hwsub : (⟨D.1.1 w.1.1, by rw [hw'eq]; exact w'.2⟩ : Imaginary) = w' :=
            Subtype.ext hw'eq
          rw [hwsub]
          exact hw'⟩
      map_add' := fun w₁ w₂ => by
        apply Subtype.ext; apply Subtype.ext
        exact D.1.1.map_add w₁.1.1 w₂.1.1
      map_smul' := fun r w => by
        apply Subtype.ext; apply Subtype.ext
        exact D.1.1.map_smul r w.1.1 }
  map_add' _ _ := by
    apply LinearMap.ext; intro w; apply Subtype.ext; apply Subtype.ext
    rfl
  map_smul' _ _ := by
    apply LinearMap.ext; intro w; apply Subtype.ext; apply Subtype.ext
    rfl
  map_lie' {_ _} := by
    apply LinearMap.ext; intro w; apply Subtype.ext; apply Subtype.ext
    rfl

@[simp] theorem restrictToSubplane_apply_val (W : Submodule ℝ Imaginary)
    (D : setwiseStabilizer W) (w : W) :
    (restrictToSubplane W D w).1.1 = D.1.1 w.1.1 := rfl

theorem restrictToSubplane_ker_eq_comap (W : Submodule ℝ Imaginary) :
    LinearMap.ker (restrictToSubplane W : setwiseStabilizer W →ₗ[ℝ] Module.End ℝ W) =
      (pointwiseStabilizer W).toSubmodule.comap (setwiseStabilizer W).toSubmodule.subtype := by
  ext D
  simp only [LinearMap.mem_ker, Submodule.mem_comap, Submodule.coe_subtype,
    LieSubalgebra.coe_toSubmodule, mem_pointwiseStabilizer_iff]
  constructor
  · intro hD w hw
    have h0 := LinearMap.congr_fun hD ⟨w, hw⟩
    exact congrArg (fun u : W => u.1.1) h0
  · intro hD
    apply LinearMap.ext; intro w; apply Subtype.ext; apply Subtype.ext
    exact hD w.1 w.2

theorem restrictToSubplane_ker_map (W : Submodule ℝ Imaginary) :
    (LinearMap.ker (restrictToSubplane W : setwiseStabilizer W →ₗ[ℝ] Module.End ℝ W)).map
        (setwiseStabilizer W).toSubmodule.subtype =
      (pointwiseStabilizer W).toSubmodule := by
  rw [restrictToSubplane_ker_eq_comap, Submodule.map_comap_eq,
    Submodule.range_subtype, inf_eq_right]
  exact pointwiseStabilizer_le_setwiseStabilizer W

theorem restrictToSubplane_ker_finrank (W : Submodule ℝ Imaginary) :
    Module.finrank ℝ
        (LinearMap.ker (restrictToSubplane W : setwiseStabilizer W →ₗ[ℝ] Module.End ℝ W)) =
      Module.finrank ℝ (pointwiseStabilizer W) := by
  change Module.finrank ℝ
      (LinearMap.ker (restrictToSubplane W : setwiseStabilizer W →ₗ[ℝ] Module.End ℝ W)) =
    Module.finrank ℝ (pointwiseStabilizer W).toSubmodule
  rw [← restrictToSubplane_ker_map W, Submodule.finrank_map_subtype_eq]
  rfl

/-- Contact parabolic stabilizes the 2D null line `subplaneHNull_nullRadical`. -/
theorem contactParabolic_eq_setwiseStabilizer_nullLine :
    contactParabolic = setwiseStabilizer subplaneHNull_nullRadical := by
  have hmem_null (X : Imaginary) :
      X ∈ subplaneHNull_nullRadical ↔
        X.1.a = 0 ∧ X.1.b = 0 ∧ X.1.x 0 = 0 ∧ X.1.x 2 = 0 ∧ X.1.y 0 = 0 ∧ X.1.y 1 = 0 := by
    constructor
    · intro hX
      rcases Submodule.mem_span_pair.mp hX with ⟨c₁, c₂, rfl⟩
      simp [imU, imV, chiralUpperBasis, chiralLowerBasis, Pi.single_apply]
    · rintro ⟨ha, hb, hx0, hx2, hy0, hy1⟩
      have hsum : X = (X.1.x 1) • imU 1 + (X.1.y 2) • imV 2 := by
        apply Subtype.ext; apply ZornMatrix.ext
        · simp [ha, imU, imV, chiralUpperBasis, chiralLowerBasis, Pi.single_apply]
        · simp [hb, imU, imV, chiralUpperBasis, chiralLowerBasis, Pi.single_apply]
        · funext i; fin_cases i <;>
            simp [hx0, hx2, imU, imV, chiralUpperBasis, chiralLowerBasis, Pi.single_apply]
        · funext i; fin_cases i <;>
            simp [hy0, hy1, imU, imV, chiralUpperBasis, chiralLowerBasis, Pi.single_apply]
      rw [hsum]
      exact Submodule.add_mem _ (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))
        (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))
  ext D
  rw [mem_contactParabolic_iff, mem_setwiseStabilizer_iff]
  let p := canonicalParameterLinearEquiv.symm D
  constructor
  · rintro ⟨h2, h3, h4, h5, h7⟩ w hw
    rcases (hmem_null w).mp hw with ⟨ha, hb, hx0, hx2, hy0, hy1⟩
    refine ⟨⟨D.1 w.1, der_apply_mem_imaginary D w.1⟩, ?_, rfl⟩
    rw [hmem_null]
    have hact := canonicalVectorEquiv_der_apply D w.1
    change canonicalVectorEquiv (D.1 w.1) = parameterAction p (canonicalVectorEquiv w.1) at hact
    have hca := congrArg (fun Z : VZ => Z.a) hact
    have hcb := congrArg (fun Z : VZ => Z.b) hact
    have hcx0 := congrArg (fun Z : VZ => Z.v 0) hact
    have hcx2 := congrArg (fun Z : VZ => Z.v 2) hact
    have hcy0 := congrArg (fun Z : VZ => Z.w 0) hact
    have hcy1 := congrArg (fun Z : VZ => Z.w 1) hact
    simp [canonicalVectorEquiv_apply, parameterAction, p, ha, hb, hx0, hx2, hy0, hy1,
      h2, h3, h4, h5, h7] at hca hcb hcx0 hcx2 hcy0 hcy1
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> linarith
  · intro hD
    rcases hD (imU 1) (Submodule.subset_span (by simp [subplaneHNull_nullRadical])) with ⟨w₁, hw₁, hw₁eq⟩
    rcases hD (imV 2) (Submodule.subset_span (by simp [subplaneHNull_nullRadical])) with ⟨w₂, hw₂, hw₂eq⟩
    rcases (hmem_null w₁).mp hw₁ with ⟨h1a, _, h1x0, h1x2, h1y0, h1y1⟩
    rcases (hmem_null w₂).mp hw₂ with ⟨_, _, _, _, h2y0, _⟩
    have act1 : canonicalVectorEquiv w₁.1 = parameterAction p (U 1) := by
      rw [← hw₁eq, canonicalVectorEquiv_der_apply, imU_canonicalVector]
    have act2 : canonicalVectorEquiv w₂.1 = parameterAction p (V 2) := by
      rw [← hw₂eq, canonicalVectorEquiv_der_apply, imV_canonicalVector]
    have e3 := congrArg (fun Z : VZ => Z.a) act1
    have e5 := congrArg (fun Z : VZ => Z.v 0) act1
    have e7 := congrArg (fun Z : VZ => Z.v 2) act1
    have e4 := congrArg (fun Z : VZ => Z.w 0) act1
    have e2 := congrArg (fun Z : VZ => Z.w 0) act2
    simp [canonicalVectorEquiv_apply, parameterAction, U, V, InfoGeometry.Algebra.ZornVec3.basis,
      InfoGeometry.Algebra.ZornVectorMatrix.zero_a, InfoGeometry.Algebra.ZornVectorMatrix.zero_v,
      InfoGeometry.Algebra.ZornVectorMatrix.zero_w, h1a, h1x0, h1x2, h1y0, h2y0] at e3 e5 e7 e4 e2
    dsimp only [p] at e3 e5 e7 e4 e2 ⊢
    refine ⟨by linarith, by linarith, by linarith, by linarith, by linarith⟩

/-! ### 3.1 Concrete target Lie algebras: `SO3`, `heis3`, `E2` -/

/-- Concrete `3 × 3` orthogonal Lie algebra `so(3) = skewAdjointMatricesLieSubalgebra 1`. -/
abbrev SO3 : LieSubalgebra ℝ (Matrix (Fin 3) (Fin 3) ℝ) :=
  skewAdjointMatricesLieSubalgebra (1 : Matrix (Fin 3) (Fin 3) ℝ)

theorem mem_SO3_iff (A : Matrix (Fin 3) (Fin 3) ℝ) :
    A ∈ SO3 ↔ Aᵀ + A = 0 := by
  change A ∈ skewAdjointMatricesSubmodule _ ↔ _
  rw [mem_skewAdjointMatricesSubmodule]
  change Aᵀ * 1 = 1 * (-A) ↔ _
  rw [Matrix.mul_one, Matrix.one_mul, eq_neg_iff_add_eq_zero]

private def so3CoordEquiv : (Fin 3 → ℝ) ≃ₗ[ℝ] SO3 where
  toFun c :=
    ⟨!![0, -c 0, -c 1; c 0, 0, -c 2; c 1, c 2, 0], by
      rw [mem_SO3_iff]
      ext i j
      fin_cases i <;> fin_cases j <;> simp⟩
  invFun A := ![A.1 1 0, A.1 2 0, A.1 2 1]
  left_inv c := by funext i; fin_cases i <;> simp
  right_inv A := by
    apply Subtype.ext
    have hA := (mem_SO3_iff A.1).mp A.2
    ext i j
    have hij := congrFun (congrFun hA i) j
    simp only [Matrix.add_apply, Matrix.transpose_apply, Matrix.zero_apply] at hij
    fin_cases i <;> fin_cases j <;> simp at hij ⊢ <;> linarith
  map_add' c₁ c₂ := by
    apply Subtype.ext; ext i j
    fin_cases i <;> fin_cases j <;> simp <;> ring
  map_smul' r c := by
    apply Subtype.ext; ext i j
    fin_cases i <;> fin_cases j <;> simp <;> ring

theorem SO3_finrank : Module.finrank ℝ SO3 = 3 := by
  rw [← so3CoordEquiv.finrank_eq]
  simp

private def so21CoordEquiv : (Fin 3 → ℝ) ≃ₗ[ℝ] SO21 where
  toFun c :=
    ⟨c 0 • InfoGeometry.Canonical.Barbaresco2020Souriau.so21J +
      c 1 • InfoGeometry.Canonical.Barbaresco2020Souriau.so21Kx +
      c 2 • InfoGeometry.Canonical.Barbaresco2020Souriau.so21Ky,
      SO21.add_mem (SO21.add_mem (SO21.smul_mem _ so21L0.2) (SO21.smul_mem _ so21K1.2))
        (SO21.smul_mem _ so21K2.2)⟩
  invFun A := ![A.1 2 1, A.1 0 1, A.1 0 2]
  left_inv c := by
    funext i
    fin_cases i <;>
      simp [InfoGeometry.Canonical.Barbaresco2020Souriau.so21J,
        InfoGeometry.Canonical.Barbaresco2020Souriau.so21Kx,
        InfoGeometry.Canonical.Barbaresco2020Souriau.so21Ky]
  right_inv A := by
    apply Subtype.ext
    have hA := (mem_SO21_iff A.1).mp A.2
    have h00 := congrArg (fun M : Matrix (Fin 3) (Fin 3) ℝ => M 0 0) hA
    have h11 := congrArg (fun M : Matrix (Fin 3) (Fin 3) ℝ => M 1 1) hA
    have h22 := congrArg (fun M : Matrix (Fin 3) (Fin 3) ℝ => M 2 2) hA
    have h10 := congrArg (fun M : Matrix (Fin 3) (Fin 3) ℝ => M 1 0) hA
    have h20 := congrArg (fun M : Matrix (Fin 3) (Fin 3) ℝ => M 2 0) hA
    have h12 := congrArg (fun M : Matrix (Fin 3) (Fin 3) ℝ => M 1 2) hA
    simp [InfoGeometry.Canonical.Barbaresco2020Souriau.eta21, Matrix.mul_apply,
      Matrix.vecMul, dotProduct, Fin.sum_univ_three] at h00 h11 h22 h10 h20 h12
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [InfoGeometry.Canonical.Barbaresco2020Souriau.so21J,
        InfoGeometry.Canonical.Barbaresco2020Souriau.so21Kx,
        InfoGeometry.Canonical.Barbaresco2020Souriau.so21Ky] <;>
      linarith
  map_add' c₁ c₂ := by
    apply Subtype.ext; ext i j
    fin_cases i <;> fin_cases j <;>
      simp [InfoGeometry.Canonical.Barbaresco2020Souriau.so21J,
        InfoGeometry.Canonical.Barbaresco2020Souriau.so21Kx,
        InfoGeometry.Canonical.Barbaresco2020Souriau.so21Ky] <;>
      ring
  map_smul' r c := by
    apply Subtype.ext; ext i j
    fin_cases i <;> fin_cases j <;>
      simp [InfoGeometry.Canonical.Barbaresco2020Souriau.so21J,
        InfoGeometry.Canonical.Barbaresco2020Souriau.so21Kx,
        InfoGeometry.Canonical.Barbaresco2020Souriau.so21Ky] <;>
      ring

theorem SO21_finrank : Module.finrank ℝ SO21 = 3 := by
  rw [← so21CoordEquiv.finrank_eq]
  simp

/-- 3-dimensional Heisenberg Lie algebra `heis3` of strictly upper-triangular `3 × 3` matrices. -/
def heis3 : LieSubalgebra ℝ (Matrix (Fin 3) (Fin 3) ℝ) where
  carrier := {M | M 0 0 = 0 ∧ M 1 0 = 0 ∧ M 1 1 = 0 ∧ M 2 0 = 0 ∧ M 2 1 = 0 ∧ M 2 2 = 0}
  zero_mem' := ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
  add_mem' := fun {A B} hA hB =>
    ⟨by simp [hA.1, hB.1], by simp [hA.2.1, hB.2.1], by simp [hA.2.2.1, hB.2.2.1],
     by simp [hA.2.2.2.1, hB.2.2.2.1], by simp [hA.2.2.2.2.1, hB.2.2.2.2.1],
     by simp [hA.2.2.2.2.2, hB.2.2.2.2.2]⟩
  smul_mem' := fun r {A} hA =>
    ⟨by simp [hA.1], by simp [hA.2.1], by simp [hA.2.2.1],
     by simp [hA.2.2.2.1], by simp [hA.2.2.2.2.1], by simp [hA.2.2.2.2.2]⟩
  lie_mem' := fun {A B} hA hB => by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
      simp [Ring.lie_def, Matrix.mul_apply, Fin.sum_univ_three,
        hA.1, hA.2.1, hA.2.2.1, hA.2.2.2.1, hA.2.2.2.2.1, hA.2.2.2.2.2,
        hB.1, hB.2.1, hB.2.2.1, hB.2.2.2.1, hB.2.2.2.2.1, hB.2.2.2.2.2]

private def heis3CoordEquiv : (Fin 3 → ℝ) ≃ₗ[ℝ] heis3 where
  toFun c :=
    ⟨!![0, c 0, c 2; 0, 0, c 1; 0, 0, 0], by
      refine ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩⟩
  invFun M := ![M.1 0 1, M.1 1 2, M.1 0 2]
  left_inv c := by funext i; fin_cases i <;> simp
  right_inv M := by
    apply Subtype.ext; ext i j
    fin_cases i <;> fin_cases j <;>
      simp [M.2.1, M.2.2.1, M.2.2.2.1, M.2.2.2.2.1, M.2.2.2.2.2.1, M.2.2.2.2.2.2]
  map_add' c₁ c₂ := by
    apply Subtype.ext; ext i j; fin_cases i <;> fin_cases j <;> simp
  map_smul' r c := by
    apply Subtype.ext; ext i j; fin_cases i <;> fin_cases j <;> simp

theorem heis3_finrank : Module.finrank ℝ heis3 = 3 := by
  rw [← heis3CoordEquiv.finrank_eq]
  simp

/-- 3-dimensional Euclidean Lie algebra `e(2) = so(2) ⋉ ℝ²` inside `M₃(ℝ)`
(matching `Barbaresco2020Souriau.se2LieMatrix`). -/
def E2 : LieSubalgebra ℝ (Matrix (Fin 3) (Fin 3) ℝ) where
  carrier := {M | M 0 0 = 0 ∧ M 1 1 = 0 ∧ M 0 1 + M 1 0 = 0 ∧
    M 2 0 = 0 ∧ M 2 1 = 0 ∧ M 2 2 = 0}
  zero_mem' := ⟨rfl, rfl, by simp, rfl, rfl, rfl⟩
  add_mem' := fun {A B} hA hB =>
    ⟨by simp [hA.1, hB.1], by simp [hA.2.1, hB.2.1],
     by
       change (A 0 1 + B 0 1) + (A 1 0 + B 1 0) = 0
       calc (A 0 1 + B 0 1) + (A 1 0 + B 1 0)
           = (A 0 1 + A 1 0) + (B 0 1 + B 1 0) := add_add_add_comm _ _ _ _
         _ = 0 + 0 := by rw [hA.2.2.1, hB.2.2.1]
         _ = 0 := add_zero 0,
     by simp [hA.2.2.2.1, hB.2.2.2.1], by simp [hA.2.2.2.2.1, hB.2.2.2.2.1],
     by simp [hA.2.2.2.2.2, hB.2.2.2.2.2]⟩
  smul_mem' := fun r {A} hA =>
    ⟨by simp [hA.1], by simp [hA.2.1],
     by change r * A 0 1 + r * A 1 0 = 0; linear_combination r * hA.2.2.1,
     by simp [hA.2.2.2.1], by simp [hA.2.2.2.2.1], by simp [hA.2.2.2.2.2]⟩
  lie_mem' := fun {A B} hA hB => by
    have h1 : A 1 0 = -A 0 1 := eq_neg_of_add_eq_zero_right hA.2.2.1
    have h2 : B 1 0 = -B 0 1 := eq_neg_of_add_eq_zero_right hB.2.2.1
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
      simp [Ring.lie_def, Matrix.mul_apply, Fin.sum_univ_three,
        hA.1, hA.2.1, h1, hA.2.2.2.1, hA.2.2.2.2.1, hA.2.2.2.2.2,
        hB.1, hB.2.1, h2, hB.2.2.2.1, hB.2.2.2.2.1, hB.2.2.2.2.2,
        mul_neg, neg_mul, _root_.sub_eq_add_neg, mul_comm] <;>
      abel

private def e2CoordEquiv : (Fin 3 → ℝ) ≃ₗ[ℝ] E2 where
  toFun c :=
    ⟨InfoGeometry.Canonical.Barbaresco2020Souriau.se2LieMatrix (c 0) (c 1) (c 2), by
      refine ⟨rfl, rfl, ?_, rfl, rfl, rfl⟩
      simp [InfoGeometry.Canonical.Barbaresco2020Souriau.se2LieMatrix]⟩
  invFun M := ![M.1 1 0, M.1 0 2, M.1 1 2]
  left_inv c := by
    funext i; fin_cases i <;>
      simp [InfoGeometry.Canonical.Barbaresco2020Souriau.se2LieMatrix]
  right_inv M := by
    apply Subtype.ext; ext i j
    fin_cases i <;> fin_cases j <;>
      simp [InfoGeometry.Canonical.Barbaresco2020Souriau.se2LieMatrix,
        M.2.1, M.2.2.1, M.2.2.2.2.1, M.2.2.2.2.2.1, M.2.2.2.2.2.2]
    linarith [M.2.2.2.1]
  map_add' c₁ c₂ := by
    apply Subtype.ext; ext i j; fin_cases i <;> fin_cases j <;>
      simp [InfoGeometry.Canonical.Barbaresco2020Souriau.se2LieMatrix] <;> ring
  map_smul' r c := by
    apply Subtype.ext; ext i j; fin_cases i <;> fin_cases j <;>
      simp [InfoGeometry.Canonical.Barbaresco2020Souriau.se2LieMatrix]

theorem E2_finrank : Module.finrank ℝ E2 = 3 := by
  rw [← e2CoordEquiv.finrank_eq]
  simp

/-! ### 3.2 Stabilizers of `subplaneH`: pointwise dim 3 (`so(3)`), setwise dim 6, restriction image dim 3 (`so(3)`) -/

theorem mem_pointwiseStabilizer_subplaneH_iff (D : Der) :
    D ∈ pointwiseStabilizer subplaneH ↔
      let p := canonicalParameterLinearEquiv.symm D
      p 0 = -p 12 ∧ p 1 = p 8 ∧ p 2 = -p 11 ∧ p 3 = p 11 ∧ p 4 = -p 8 ∧
      p 5 = -p 8 ∧ p 6 = 0 ∧ p 7 = -p 12 ∧ p 9 = p 11 ∧ p 10 = p 12 ∧ p 13 = 0 := by
  let p := canonicalParameterLinearEquiv.symm D
  rw [mem_pointwiseStabilizer_iff]
  constructor
  · intro hD
    have h0 : parameterAction p (U 0 - V 0) = 0 := by
      have hiff : D.1 (imU 0 - imV 0).1 = 0 ↔ parameterAction p (U 0 - V 0) = 0 := by
        rw [← canonicalVectorEquiv.injective.eq_iff, canonicalVectorEquiv_der_apply,
          canonicalVectorEquiv_zero, imaginary_sub_val, canonicalVectorEquiv_sub,
          imU_canonicalVector, imV_canonicalVector]
        rfl
      exact hiff.mp (hD _ (subplaneHBasisVec 0).2)
    have h1 : parameterAction p (U 1 - V 1) = 0 := by
      have hiff : D.1 (imU 1 - imV 1).1 = 0 ↔ parameterAction p (U 1 - V 1) = 0 := by
        rw [← canonicalVectorEquiv.injective.eq_iff, canonicalVectorEquiv_der_apply,
          canonicalVectorEquiv_zero, imaginary_sub_val, canonicalVectorEquiv_sub,
          imU_canonicalVector, imV_canonicalVector]
        rfl
      exact hiff.mp (hD _ (subplaneHBasisVec 1).2)
    have h2 : parameterAction p (U 2 - V 2) = 0 := by
      have hiff : D.1 (imU 2 - imV 2).1 = 0 ↔ parameterAction p (U 2 - V 2) = 0 := by
        rw [← canonicalVectorEquiv.injective.eq_iff, canonicalVectorEquiv_der_apply,
          canonicalVectorEquiv_zero, imaginary_sub_val, canonicalVectorEquiv_sub,
          imU_canonicalVector, imV_canonicalVector]
        rfl
      exact hiff.mp (hD _ (subplaneHBasisVec 2).2)
    have c0a := congrArg (fun Z : VZ => Z.a) h0
    have c0v1 := congrArg (fun Z : VZ => Z.v 1) h0
    have c0v2 := congrArg (fun Z : VZ => Z.v 2) h0
    have c0w0 := congrArg (fun Z : VZ => Z.w 0) h0
    have c0w1 := congrArg (fun Z : VZ => Z.w 1) h0
    have c0w2 := congrArg (fun Z : VZ => Z.w 2) h0
    have c1a := congrArg (fun Z : VZ => Z.a) h1
    have c1v0 := congrArg (fun Z : VZ => Z.v 0) h1
    have c1v1 := congrArg (fun Z : VZ => Z.v 1) h1
    have c1v2 := congrArg (fun Z : VZ => Z.v 2) h1
    have c1w0 := congrArg (fun Z : VZ => Z.w 0) h1
    have c1w2 := congrArg (fun Z : VZ => Z.w 2) h1
    have c2v2 := congrArg (fun Z : VZ => Z.v 2) h2
    simp [p, parameterAction, vz_sub_a, vz_sub_b, vz_sub_v, vz_sub_w,
      U, V, Pi.single_apply, InfoGeometry.Algebra.ZornVec3.basis,
      InfoGeometry.Algebra.ZornVectorMatrix.zero_a, InfoGeometry.Algebra.ZornVectorMatrix.zero_v,
      InfoGeometry.Algebra.ZornVectorMatrix.zero_w] at c0a c0v1 c0v2 c0w0 c0w1 c0w2 c1a c1v0 c1v1 c1v2 c1w0 c1w2 c2v2
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> linarith
  · rintro ⟨h0, h1, h2, h3, h4, h5, h6, h7, h9, h10, h13⟩ w hw
    try dsimp only [p] at h0 h1 h2 h3 h4 h5 h6 h7 h9 h10 h13
    rcases (mem_subplaneH_iff w).mp hw with ⟨hwa, hwb, hwy⟩
    apply canonicalVectorEquiv.injective
    rw [canonicalVectorEquiv_der_apply, canonicalVectorEquiv_zero]
    have hwv : canonicalVectorEquiv w.1 =
        { a := 0, v := w.1.x, w := -w.1.x, b := 0 } := by
      ext i <;> simp [canonicalVectorEquiv, hwa, hwb, hwy]
    rw [hwv]
    refine vz_ext ?_ ?_ ?_ ?_
    · simp [p, parameterAction, U, V, Pi.single_apply, h0, h3, h4, h9, h10]
      ring
    · funext i; fin_cases i <;>
        simp [parameterAction, h0, h1, h2, h3, h5, h6, h7, h13] <;> ring
    · funext i; fin_cases i <;>
        simp [parameterAction, h0, h1, h2, h3, h4, h5, h6, h7, h9, h10, h13] <;> ring
    · simp [parameterAction, h0, h3, h4, h9, h10]
      ring

private def ptStabHCoordEquiv : (Fin 3 → ℝ) ≃ₗ[ℝ] pointwiseStabilizer subplaneH where
  toFun c :=
    ⟨canonicalParameterLinearEquiv
      ![-c 2, c 0, -c 1, c 1, -c 0, -c 0, 0, -c 2, c 0, c 1, c 2, c 1, c 2, 0], by
      rw [mem_pointwiseStabilizer_subplaneH_iff, LinearEquiv.symm_apply_apply]
      simp⟩
  invFun D :=
    let p := canonicalParameterLinearEquiv.symm D.1
    ![p 8, p 11, p 12]
  left_inv c := by funext i; fin_cases i <;> simp
  right_inv D := by
    apply Subtype.ext
    apply canonicalParameterLinearEquiv.symm.injective
    rw [LinearEquiv.symm_apply_apply]
    have h := (mem_pointwiseStabilizer_subplaneH_iff D.1).mp D.2
    funext j; fin_cases j <;>
      simp [h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2.1, h.2.2.2.2.2.2.1,
        h.2.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.2.2.2]
  map_add' c₁ c₂ := by
    apply Subtype.ext
    change canonicalParameterLinearEquiv _ = canonicalParameterLinearEquiv _ + canonicalParameterLinearEquiv _
    rw [← map_add]; congr 1
    funext j; fin_cases j <;> simp <;> ring
  map_smul' r c := by
    apply Subtype.ext
    change canonicalParameterLinearEquiv _ = r • canonicalParameterLinearEquiv _
    rw [← map_smul]; congr 1
    funext j; fin_cases j <;> simp

theorem pointwiseStabilizer_subplaneH_finrank :
    Module.finrank ℝ (pointwiseStabilizer subplaneH) = 3 := by
  rw [← ptStabHCoordEquiv.finrank_eq]
  simp

private def ptStabHScaleEquiv : (Fin 3 → ℝ) ≃ₗ[ℝ] (Fin 3 → ℝ) where
  toFun c := (-4 : ℝ) • c
  invFun d := (-(1 / 4 : ℝ)) • d
  left_inv c := by funext i; simp
  right_inv d := by funext i; simp
  map_add' a b := smul_add _ _ _
  map_smul' r a := smul_comm _ _ _

/-- Explicit Lie algebra isomorphism `pointwiseStabilizer subplaneH ≃ₗ⁅ℝ⁆ SO3`. -/
def pointwiseStabilizerSubplaneHLieEquivSO3 :
    pointwiseStabilizer subplaneH ≃ₗ⁅ℝ⁆ SO3 where
  __ := ptStabHCoordEquiv.symm.trans (ptStabHScaleEquiv.trans so3CoordEquiv)
  map_lie' {D E} := by
    apply Subtype.ext
    let p := canonicalParameterLinearEquiv.symm D.1
    let q := canonicalParameterLinearEquiv.symm E.1
    have hD := (mem_pointwiseStabilizer_subplaneH_iff D.1).mp D.2
    have hE := (mem_pointwiseStabilizer_subplaneH_iff E.1).mp E.2
    have hp : D.1 = canonicalParameterLinearEquiv p :=
      (canonicalParameterLinearEquiv.apply_symm_apply D.1).symm
    have hq : E.1 = canonicalParameterLinearEquiv q :=
      (canonicalParameterLinearEquiv.apply_symm_apply E.1).symm
    have hbr8 : (canonicalParameterLinearEquiv.symm ⁅D.1, E.1⁆) 8 =
        -4 * (p 11 * q 12 - p 12 * q 11) := by
      change (canonicalParameterLinearEquiv.symm ⁅D.1, E.1⁆) 8 = _
      rw [hp, hq, parameterLinearEquiv_bracket_coord]
      simp [p, q, derivationParameters, Derivation.bracket_apply, parameterDerivation,
        parameterAction, InfoGeometry.Algebra.ZornVectorMatrix.sub,
        InfoGeometry.Algebra.ZornVectorMatrix.neg, E22, basis,
        hD.1, hD.2.1, hD.2.2.1, hD.2.2.2.1, hD.2.2.2.2.1, hD.2.2.2.2.2.1, hD.2.2.2.2.2.2.1,
        hD.2.2.2.2.2.2.2.1, hD.2.2.2.2.2.2.2.2.1, hD.2.2.2.2.2.2.2.2.2.1, hD.2.2.2.2.2.2.2.2.2.2,
        hE.1, hE.2.1, hE.2.2.1, hE.2.2.2.1, hE.2.2.2.2.1, hE.2.2.2.2.2.1, hE.2.2.2.2.2.2.1,
        hE.2.2.2.2.2.2.2.1, hE.2.2.2.2.2.2.2.2.1, hE.2.2.2.2.2.2.2.2.2.1, hE.2.2.2.2.2.2.2.2.2.2]
      ring
    have hbr11 : (canonicalParameterLinearEquiv.symm ⁅D.1, E.1⁆) 11 =
        -4 * (p 12 * q 8 - p 8 * q 12) := by
      change (canonicalParameterLinearEquiv.symm ⁅D.1, E.1⁆) 11 = _
      rw [hp, hq, parameterLinearEquiv_bracket_coord]
      simp [p, q, derivationParameters, Derivation.bracket_apply, parameterDerivation,
        parameterAction, InfoGeometry.Algebra.ZornVectorMatrix.sub,
        InfoGeometry.Algebra.ZornVectorMatrix.neg, V, basis,
        hD.1, hD.2.1, hD.2.2.1, hD.2.2.2.1, hD.2.2.2.2.1, hD.2.2.2.2.2.1, hD.2.2.2.2.2.2.1,
        hD.2.2.2.2.2.2.2.1, hD.2.2.2.2.2.2.2.2.1, hD.2.2.2.2.2.2.2.2.2.1, hD.2.2.2.2.2.2.2.2.2.2,
        hE.1, hE.2.1, hE.2.2.1, hE.2.2.2.1, hE.2.2.2.2.1, hE.2.2.2.2.2.1, hE.2.2.2.2.2.2.1,
        hE.2.2.2.2.2.2.2.1, hE.2.2.2.2.2.2.2.2.1, hE.2.2.2.2.2.2.2.2.2.1, hE.2.2.2.2.2.2.2.2.2.2]
      ring
    have hbr12 : (canonicalParameterLinearEquiv.symm ⁅D.1, E.1⁆) 12 =
        -4 * (p 8 * q 11 - p 11 * q 8) := by
      change (canonicalParameterLinearEquiv.symm ⁅D.1, E.1⁆) 12 = _
      rw [hp, hq, parameterLinearEquiv_bracket_coord]
      simp [p, q, derivationParameters, Derivation.bracket_apply, parameterDerivation,
        parameterAction, InfoGeometry.Algebra.ZornVectorMatrix.sub,
        InfoGeometry.Algebra.ZornVectorMatrix.neg, V, basis,
        hD.1, hD.2.1, hD.2.2.1, hD.2.2.2.1, hD.2.2.2.2.1, hD.2.2.2.2.2.1, hD.2.2.2.2.2.2.1,
        hD.2.2.2.2.2.2.2.1, hD.2.2.2.2.2.2.2.2.1, hD.2.2.2.2.2.2.2.2.2.1, hD.2.2.2.2.2.2.2.2.2.2,
        hE.1, hE.2.1, hE.2.2.1, hE.2.2.2.1, hE.2.2.2.2.1, hE.2.2.2.2.2.1, hE.2.2.2.2.2.2.1,
        hE.2.2.2.2.2.2.2.1, hE.2.2.2.2.2.2.2.2.1, hE.2.2.2.2.2.2.2.2.2.1, hE.2.2.2.2.2.2.2.2.2.2]
      ring
    change (so3CoordEquiv (ptStabHScaleEquiv (ptStabHCoordEquiv.symm ⁅D, E⁆))).1 =
      (⁅so3CoordEquiv (ptStabHScaleEquiv (ptStabHCoordEquiv.symm D)),
        so3CoordEquiv (ptStabHScaleEquiv (ptStabHCoordEquiv.symm E))⁆ : SO3).1
    ext i j
    fin_cases i <;> fin_cases j <;>
      (try simp [ptStabHCoordEquiv, ptStabHScaleEquiv, so3CoordEquiv,
        LieSubalgebra.coe_bracket, LieRing.of_associative_ring_bracket, Matrix.sub_apply,
        Matrix.mul_apply, Fin.sum_univ_three, Pi.smul_apply, smul_eq_mul,
        hbr8, hbr11, hbr12, p, q]) <;>
      ring

theorem mem_setwiseStabilizer_subplaneH_iff (D : Der) :
    D ∈ setwiseStabilizer subplaneH ↔
      let p := canonicalParameterLinearEquiv.symm D
      p 0 = -p 10 ∧ p 1 = -p 5 ∧ p 2 = -p 11 ∧ p 3 = p 9 ∧
      p 4 = -p 8 ∧ p 6 = 0 ∧ p 7 = -p 12 ∧ p 13 = 0 := by
  let p := canonicalParameterLinearEquiv.symm D
  rw [mem_setwiseStabilizer_iff]
  constructor
  · intro hD
    rcases hD _ (subplaneHBasisVec 0).2 with ⟨w0, hw0, hw0eq⟩
    rcases hD _ (subplaneHBasisVec 1).2 with ⟨w1, hw1, hw1eq⟩
    rcases hD _ (subplaneHBasisVec 2).2 with ⟨w2, hw2, hw2eq⟩
    rcases (mem_subplaneH_iff w0).mp hw0 with ⟨h0a, h0b, h0y⟩
    rcases (mem_subplaneH_iff w1).mp hw1 with ⟨h1a, h1b, h1y⟩
    rcases (mem_subplaneH_iff w2).mp hw2 with ⟨h2a, h2b, h2y⟩
    have act0 : canonicalVectorEquiv w0.1 = parameterAction p (U 0 - V 0) := by
      have hw0eq' : D.1 (imU 0 - imV 0).1 = w0.1 := hw0eq
      rw [← hw0eq', canonicalVectorEquiv_der_apply, imaginary_sub_val, canonicalVectorEquiv_sub,
        imU_canonicalVector, imV_canonicalVector]; rfl
    have act1 : canonicalVectorEquiv w1.1 = parameterAction p (U 1 - V 1) := by
      have hw1eq' : D.1 (imU 1 - imV 1).1 = w1.1 := hw1eq
      rw [← hw1eq', canonicalVectorEquiv_der_apply, imaginary_sub_val, canonicalVectorEquiv_sub,
        imU_canonicalVector, imV_canonicalVector]; rfl
    have act2 : canonicalVectorEquiv w2.1 = parameterAction p (U 2 - V 2) := by
      have hw2eq' : D.1 (imU 2 - imV 2).1 = w2.1 := hw2eq
      rw [← hw2eq', canonicalVectorEquiv_der_apply, imaginary_sub_val, canonicalVectorEquiv_sub,
        imU_canonicalVector, imV_canonicalVector]; rfl
    have c0a := congrArg (fun Z : VZ => Z.a) act0
    have c0v0w0 := congrArg (fun Z : VZ => Z.v 0 + Z.w 0) act0
    have c0v1w1 := congrArg (fun Z : VZ => Z.v 1 + Z.w 1) act0
    have c0v2w2 := congrArg (fun Z : VZ => Z.v 2 + Z.w 2) act0
    have c1a := congrArg (fun Z : VZ => Z.a) act1
    have c1v1w1 := congrArg (fun Z : VZ => Z.v 1 + Z.w 1) act1
    have c1v2w2 := congrArg (fun Z : VZ => Z.v 2 + Z.w 2) act1
    have c2a := congrArg (fun Z : VZ => Z.a) act2
    have c2v2w2 := congrArg (fun Z : VZ => Z.v 2 + Z.w 2) act2
    have h0y0 := congrFun h0y 0; have h0y1 := congrFun h0y 1; have h0y2 := congrFun h0y 2
    have h1y1 := congrFun h1y 1; have h1y2 := congrFun h1y 2
    have h2y2 := congrFun h2y 2
    simp only [Pi.neg_apply] at h0y0 h0y1 h0y2 h1y1 h1y2 h2y2
    simp [p, canonicalVectorEquiv_apply, parameterAction, vz_sub_a, vz_sub_b, vz_sub_v, vz_sub_w,
      U, V, Pi.single_apply, InfoGeometry.Algebra.ZornVec3.basis, h0a, h0y0, h0y1, h0y2,
      h1a, h1y1, h1y2, h2a, h2y2] at c0a c0v0w0 c0v1w1 c0v2w2 c1a c1v1w1 c1v2w2 c2a c2v2w2
    try dsimp only [p]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> try linarith
  · rintro ⟨h0, h1, h2, h3, h4, h6, h7, h13⟩ w hw
    try dsimp only [p] at h0 h1 h2 h3 h4 h6 h7 h13
    rcases (mem_subplaneH_iff w).mp hw with ⟨hwa, hwb, hwy⟩
    refine ⟨⟨D.1 w.1, der_apply_mem_imaginary D w.1⟩, ?_, rfl⟩
    rw [mem_subplaneH_iff]
    have hact := canonicalVectorEquiv_der_apply D w.1
    change canonicalVectorEquiv (D.1 w.1) = parameterAction p (canonicalVectorEquiv w.1) at hact
    have hwy0 := congrFun hwy 0; have hwy1 := congrFun hwy 1; have hwy2 := congrFun hwy 2
    simp only [Pi.neg_apply] at hwy0 hwy1 hwy2
    have ha := congrArg (fun Z : VZ => Z.a) hact
    have hb := congrArg (fun Z : VZ => Z.b) hact
    have hx0 := congrArg (fun Z : VZ => Z.v 0) hact
    have hx1 := congrArg (fun Z : VZ => Z.v 1) hact
    have hx2 := congrArg (fun Z : VZ => Z.v 2) hact
    have hy0 := congrArg (fun Z : VZ => Z.w 0) hact
    have hy1 := congrArg (fun Z : VZ => Z.w 1) hact
    have hy2 := congrArg (fun Z : VZ => Z.w 2) hact
    simp [p, canonicalVectorEquiv_apply, parameterAction, U, V, Pi.single_apply,
      hwa, hwb, hwy0, hwy1, hwy2, h0, h1, h2, h3, h4, h6, h7, h13] at ha hb hx0 hx1 hx2 hy0 hy1 hy2
    ring_nf at ha hb hx0 hx1 hx2 hy0 hy1 hy2
    refine ⟨by linarith, by linarith, ?_⟩
    funext i
    fin_cases i
    · have hcoord : (D.1 w.1 : CZ).y 0 = -(D.1 w.1 : CZ).x 0 := by
        rw [hy0, hx0]
        ring
      simpa using hcoord
    · have hcoord : (D.1 w.1 : CZ).y 1 = -(D.1 w.1 : CZ).x 1 := by
        rw [hy1, hx1]
        ring
      simpa using hcoord
    · have hcoord : (D.1 w.1 : CZ).y 2 = -(D.1 w.1 : CZ).x 2 := by
        rw [hy2, hx2]
        ring
      simpa using hcoord

private def setStabHCoordEquiv : (Fin 6 → ℝ) ≃ₗ[ℝ] setwiseStabilizer subplaneH where
  toFun c :=
    ⟨canonicalParameterLinearEquiv
      ![-c 3, -c 0, -c 4, c 2, -c 1, c 0, 0, -c 5, c 1, c 2, c 3, c 4, c 5, 0], by
      rw [mem_setwiseStabilizer_subplaneH_iff, LinearEquiv.symm_apply_apply]
      simp⟩
  invFun D :=
    let p := canonicalParameterLinearEquiv.symm D.1
    ![p 5, p 8, p 9, p 10, p 11, p 12]
  left_inv c := by funext i; fin_cases i <;> simp
  right_inv D := by
    apply Subtype.ext
    apply canonicalParameterLinearEquiv.symm.injective
    rw [LinearEquiv.symm_apply_apply]
    have h := (mem_setwiseStabilizer_subplaneH_iff D.1).mp D.2
    funext j; fin_cases j <;>
      simp [h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2.1, h.2.2.2.2.2.2.1,
        h.2.2.2.2.2.2.2]
  map_add' c₁ c₂ := by
    apply Subtype.ext
    change canonicalParameterLinearEquiv _ = canonicalParameterLinearEquiv _ + canonicalParameterLinearEquiv _
    rw [← map_add]; congr 1
    funext j; fin_cases j <;> simp <;> ring
  map_smul' r c := by
    apply Subtype.ext
    change canonicalParameterLinearEquiv _ = r • canonicalParameterLinearEquiv _
    rw [← map_smul]; congr 1
    funext j; fin_cases j <;> simp

theorem setwiseStabilizer_subplaneH_finrank :
    Module.finrank ℝ (setwiseStabilizer subplaneH) = 6 := by
  rw [← setStabHCoordEquiv.finrank_eq]
  simp

private def endHToMat3 : Module.End ℝ subplaneH ≃ₗ⁅ℝ⁆ Matrix (Fin 3) (Fin 3) ℝ where
  __ := (LinearMap.toMatrixAlgEquiv subplaneHBasis).toLinearEquiv
  map_lie' {x y} := algEquiv_lie_map (LinearMap.toMatrixAlgEquiv subplaneHBasis) x y

private theorem endHToMat3_restrict (D : setwiseStabilizer subplaneH) :
    let p := canonicalParameterLinearEquiv.symm D.1
    endHToMat3 (restrictToSubplane subplaneH D) =
      !![0, -(p 5 + p 8), p 9 - p 11;
         p 5 + p 8, 0, p 10 - p 12;
         -(p 9 - p 11), p 12 - p 10, 0] := by
  have hD := (mem_setwiseStabilizer_subplaneH_iff D.1).mp D.2
  dsimp at hD
  let p := canonicalParameterLinearEquiv.symm D.1
  dsimp only [p] at hD ⊢
  have hcol (j : Fin 3) :
      restrictToSubplane subplaneH D (subplaneHBasis j) =
        (let M := !![0, -(p 5 + p 8), p 9 - p 11;
            p 5 + p 8, 0, p 10 - p 12;
            -(p 9 - p 11), p 12 - p 10, 0]
         M 0 j • subplaneHBasis 0 + M 1 j • subplaneHBasis 1 + M 2 j • subplaneHBasis 2) := by
    apply Subtype.ext; apply Subtype.ext; apply canonicalVectorEquiv.injective
    rw [restrictToSubplane_apply_val, canonicalVectorEquiv_der_apply]
    simp only [map_add, map_smul, subplaneHBasis_apply, canonicalVectorEquiv_add,
      canonicalVectorEquiv_smul]
    fin_cases j <;> refine vz_ext ?_ ?_ ?_ ?_
    all_goals
      first
      | (funext i; fin_cases i <;>
          simp [p, subplaneHBasisVec, parameterAction, imU, imV, chiralUpperBasis, chiralLowerBasis,
            Pi.single_apply, hD.1, hD.2.1, hD.2.2.1, hD.2.2.2.1, hD.2.2.2.2.1, hD.2.2.2.2.2.1,
            hD.2.2.2.2.2.2.1, hD.2.2.2.2.2.2.2] <;> ring)
      | (simp [p, subplaneHBasisVec, parameterAction, imU, imV, chiralUpperBasis, chiralLowerBasis,
          Pi.single_apply, hD.1, hD.2.1, hD.2.2.1, hD.2.2.2.1, hD.2.2.2.2.1, hD.2.2.2.2.2.1,
          hD.2.2.2.2.2.2.1, hD.2.2.2.2.2.2.2] <;> ring)
  ext i j
  change LinearMap.toMatrixAlgEquiv subplaneHBasis (restrictToSubplane subplaneH D) i j = _
  rw [LinearMap.toMatrixAlgEquiv_apply, hcol j]
  simp only [map_add, map_smul, Module.Basis.repr_self, Finsupp.coe_add, Finsupp.coe_smul,
    Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finsupp.single_apply]
  try dsimp only [p]
  fin_cases i <;> fin_cases j <;> simp

set_option maxHeartbeats 400000 in
private lemma restrictToSubplaneSubplaneHRange_toFun_mem
    (T : (restrictToSubplane subplaneH).range) : endHToMat3 T.1 ∈ SO3 := by
  rcases T.2 with ⟨D, hD⟩
  have hT : restrictToSubplane subplaneH D = T.1 := hD
  rw [← hT, endHToMat3_restrict, mem_SO3_iff]
  ext i j; fin_cases i <;> fin_cases j <;> simp

set_option maxHeartbeats 400000 in
private lemma restrictToSubplaneSubplaneHRange_left_inv
    (T : (restrictToSubplane subplaneH).range) :
    let M : SO3 := ⟨endHToMat3 T.1, restrictToSubplaneSubplaneHRange_toFun_mem T⟩
    let D : setwiseStabilizer subplaneH := setStabHCoordEquiv ![M.1 1 0, 0, 0, 0, M.1 2 0, M.1 2 1]
    restrictToSubplane subplaneH D = T.1 := by
  intro M D
  rcases T.2 with ⟨D₀, hD₀⟩
  apply (LinearMap.toMatrixAlgEquiv subplaneHBasis).injective
  have hT : T.1 = restrictToSubplane subplaneH D₀ := hD₀.symm
  change endHToMat3 (restrictToSubplane subplaneH D) = endHToMat3 T.1
  dsimp only [D, M]
  rw [hT]
  rw [endHToMat3_restrict (setStabHCoordEquiv _), endHToMat3_restrict D₀]
  have hD_coords :
      canonicalParameterLinearEquiv.symm
        (setStabHCoordEquiv ![(let p := canonicalParameterLinearEquiv.symm D₀.1
          !![0, -(p 5 + p 8), p 9 - p 11;
             p 5 + p 8, 0, p 10 - p 12;
             -(p 9 - p 11), p 12 - p 10, 0]) 1 0, 0, 0, 0,
          (let p := canonicalParameterLinearEquiv.symm D₀.1
          !![0, -(p 5 + p 8), p 9 - p 11;
             p 5 + p 8, 0, p 10 - p 12;
             -(p 9 - p 11), p 12 - p 10, 0]) 2 0,
          (let p := canonicalParameterLinearEquiv.symm D₀.1
          !![0, -(p 5 + p 8), p 9 - p 11;
             p 5 + p 8, 0, p 10 - p 12;
             -(p 9 - p 11), p 12 - p 10, 0]) 2 1]).1 =
      ![0, -(canonicalParameterLinearEquiv.symm D₀.1 5 + canonicalParameterLinearEquiv.symm D₀.1 8),
        canonicalParameterLinearEquiv.symm D₀.1 9 - canonicalParameterLinearEquiv.symm D₀.1 11,
        0, 0, canonicalParameterLinearEquiv.symm D₀.1 5 + canonicalParameterLinearEquiv.symm D₀.1 8,
        0, -(canonicalParameterLinearEquiv.symm D₀.1 12 - canonicalParameterLinearEquiv.symm D₀.1 10),
        0, 0, 0, -(canonicalParameterLinearEquiv.symm D₀.1 9 - canonicalParameterLinearEquiv.symm D₀.1 11),
        canonicalParameterLinearEquiv.symm D₀.1 12 - canonicalParameterLinearEquiv.symm D₀.1 10, 0] := by
    simp [setStabHCoordEquiv, LinearEquiv.symm_apply_apply]
  rw [hD_coords]
  ext i j
  fin_cases i <;> fin_cases j <;> simp <;> ring

set_option maxHeartbeats 400000 in
private lemma restrictToSubplaneSubplaneHRange_right_inv (M : SO3) :
    let D : setwiseStabilizer subplaneH := setStabHCoordEquiv ![M.1 1 0, 0, 0, 0, M.1 2 0, M.1 2 1]
    endHToMat3 (restrictToSubplane subplaneH D) = M.1 := by
  intro D
  have hM := (mem_SO3_iff M.1).mp M.2
  rw [endHToMat3_restrict (setStabHCoordEquiv _)]
  have hc : canonicalParameterLinearEquiv.symm
      (setStabHCoordEquiv ![M.1 1 0, 0, 0, 0, M.1 2 0, M.1 2 1]).1 =
      ![0, -M.1 1 0, -M.1 2 0, 0, 0, M.1 1 0, 0, -M.1 2 1, 0, 0, 0, M.1 2 0, M.1 2 1, 0] := by
    simp [setStabHCoordEquiv, LinearEquiv.symm_apply_apply]
  rw [hc]
  ext i j
  have hij := congrFun (congrFun hM i) j
  simp only [Matrix.add_apply, Matrix.transpose_apply, Matrix.zero_apply] at hij
  fin_cases i <;> fin_cases j <;>
    norm_num [Matrix.cons_val_zero, Matrix.cons_val_succ,
      Matrix.cons_val_zero', Matrix.cons_val_succ'] at hij ⊢ <;>
    linarith

/-- Explicit Lie algebra isomorphism `(restrictToSubplane subplaneH).range ≃ₗ⁅ℝ⁆ SO3`. -/
def restrictToSubplaneSubplaneHRangeLieEquivSO3 :
    (restrictToSubplane subplaneH).range ≃ₗ⁅ℝ⁆ SO3 where
  toFun T := ⟨endHToMat3 T.1, restrictToSubplaneSubplaneHRange_toFun_mem T⟩
  invFun M :=
    let D : setwiseStabilizer subplaneH := setStabHCoordEquiv ![M.1 1 0, 0, 0, 0, M.1 2 0, M.1 2 1]
    ⟨restrictToSubplane subplaneH D, LieHom.mem_range_self _ D⟩
  left_inv T := Subtype.ext (restrictToSubplaneSubplaneHRange_left_inv T)
  right_inv M := Subtype.ext (restrictToSubplaneSubplaneHRange_right_inv M)
  map_add' T₁ T₂ := by apply Subtype.ext; exact map_add endHToMat3 T₁.1 T₂.1
  map_smul' r T := by apply Subtype.ext; exact map_smul endHToMat3 r T.1
  map_lie' {T₁ T₂} := by apply Subtype.ext; exact endHToMat3.map_lie T₁.1 T₂.1

theorem restrictToSubplane_subplaneH_range_finrank :
    Module.finrank ℝ (restrictToSubplane subplaneH).range = 3 := by
  rw [restrictToSubplaneSubplaneHRangeLieEquivSO3.toLinearEquiv.finrank_eq, SO3_finrank]

theorem restrictToSubplane_subplaneH_linearRange_finrank :
    Module.finrank ℝ
        (LinearMap.range (restrictToSubplane subplaneH :
          setwiseStabilizer subplaneH →ₗ[ℝ] Module.End ℝ subplaneH)) = 3 :=
  restrictToSubplane_subplaneH_range_finrank

/-! ### 3.3 Stabilizers of `subplaneHNull`: pointwise dim 3 (`heis3`), setwise dim 7, unimodular dim 6, image dim 3 (`e(2)`), Nappi–Witten -/

theorem mem_pointwiseStabilizer_subplaneHNull_iff (D : Der) :
    D ∈ pointwiseStabilizer subplaneHNull ↔
      let p := canonicalParameterLinearEquiv.symm D
      p 0 = 0 ∧ p 1 = p 8 ∧ p 2 = 0 ∧ p 3 = 0 ∧ p 4 = 0 ∧ p 5 = 0 ∧
      p 6 = 0 ∧ p 7 = 0 ∧ p 9 = p 11 ∧ p 10 = 0 ∧ p 13 = 0 := by
  let p := canonicalParameterLinearEquiv.symm D
  rw [mem_pointwiseStabilizer_iff]
  constructor
  · intro hD
    have h0 : parameterAction p (U 0 - V 0) = 0 := by
      dsimp only [p]
      have h0_val : D.1 (imU 0 - imV 0).1 = 0 := hD _ (subplaneHNullBasisVec 2).2
      have h0_act := congrArg canonicalVectorEquiv h0_val
      rw [canonicalVectorEquiv_der_apply, canonicalVectorEquiv_zero, imaginary_sub_val,
        canonicalVectorEquiv_sub, imU_canonicalVector, imV_canonicalVector] at h0_act
      exact h0_act
    have h1 : parameterAction p (U 1) = 0 := by
      dsimp only [p]
      have hu1 : D.1 (imU 1).1 = 0 := hD _ (subplaneHNullBasisVec 0).2
      rw [← imU_canonicalVector 1, ← canonicalVectorEquiv_der_apply, hu1, canonicalVectorEquiv_zero]
      rfl
    have h2 : parameterAction p (V 2) = 0 := by
      dsimp only [p]
      have hv2 : D.1 (imV 2).1 = 0 := by
        have hneg := hD _ (subplaneHNullBasisVec 1).2
        change D.1 (-(imV 2).1) = 0 at hneg
        rw [map_neg, neg_eq_zero] at hneg
        exact hneg
      rw [← imV_canonicalVector 2, ← canonicalVectorEquiv_der_apply, hv2, canonicalVectorEquiv_zero]
      rfl
    have c0a := congrArg (fun Z : VZ => Z.a) h0
    have c0v0 := congrArg (fun Z : VZ => Z.v 0) h0
    have c0v1 := congrArg (fun Z : VZ => Z.v 1) h0
    have c0v2 := congrArg (fun Z : VZ => Z.v 2) h0
    have c0w1 := congrArg (fun Z : VZ => Z.w 1) h0
    have c0w2 := congrArg (fun Z : VZ => Z.w 2) h0
    have c1a := congrArg (fun Z : VZ => Z.a) h1
    have c1v0 := congrArg (fun Z : VZ => Z.v 0) h1
    have c1v1 := congrArg (fun Z : VZ => Z.v 1) h1
    have c1v2 := congrArg (fun Z : VZ => Z.v 2) h1
    have c1w0 := congrArg (fun Z : VZ => Z.w 0) h1
    have c1w2 := congrArg (fun Z : VZ => Z.w 2) h1
    have c2w2 := congrArg (fun Z : VZ => Z.w 2) h2
    simp [parameterAction, vz_sub_a, vz_sub_b, vz_sub_v, vz_sub_w,
      U, V, InfoGeometry.Algebra.ZornVec3.basis, InfoGeometry.Algebra.ZornVectorMatrix.zero_a, InfoGeometry.Algebra.ZornVectorMatrix.zero_v,
      InfoGeometry.Algebra.ZornVectorMatrix.zero_w] at c0a c0v0 c0v1 c0v2 c0w1 c0w2 c1a c1v0 c1v1 c1v2 c1w0 c1w2 c2w2
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> linarith
  · rintro ⟨h0, h1, h2, h3, h4, h5, h6, h7, h9, h10, h13⟩ w hw
    try dsimp only [p] at h0 h1 h2 h3 h4 h5 h6 h7 h9 h10 h13
    rcases (mem_subplaneHNull_iff w).mp hw with ⟨hwa, hwb, hwx2, hwy0, hwy1⟩
    apply canonicalVectorEquiv.injective
    rw [canonicalVectorEquiv_der_apply, canonicalVectorEquiv_zero]
    have hwv : canonicalVectorEquiv w.1 =
        { a := 0, v := ![w.1.x 0, w.1.x 1, 0], w := ![-w.1.x 0, 0, w.1.y 2], b := 0 } := by
      refine vz_ext hwa ?_ ?_ hwb
      · funext i; fin_cases i <;> simp [canonicalVectorEquiv, hwx2]
      · funext i; fin_cases i <;> simp [canonicalVectorEquiv, hwy0, hwy1]
    rw [hwv]
    refine vz_ext ?_ ?_ ?_ ?_
    · simp [parameterAction, h0, h3, h4, h9, h10]
    · funext i; fin_cases i <;>
        (simp [p, parameterAction, U, V, Pi.single_apply, h0, h1, h2, h3, h5, h6, h7, h13]; try ring)
    · funext i; fin_cases i <;>
        (simp [p, parameterAction, U, V, Pi.single_apply,
          h0, h1, h2, h3, h4, h5, h6, h7, h9, h10, h13]; try ring)
    · simp [p, parameterAction, U, V, Pi.single_apply, h0, h3, h4, h9, h10]

private def ptStabHNullCoordEquiv : (Fin 3 → ℝ) ≃ₗ[ℝ] pointwiseStabilizer subplaneHNull where
  toFun c :=
    ⟨canonicalParameterLinearEquiv
      ![0, c 0, 0, 0, 0, 0, 0, 0, c 0, c 1, 0, c 1, c 2, 0], by
      rw [mem_pointwiseStabilizer_subplaneHNull_iff, LinearEquiv.symm_apply_apply]
      simp⟩
  invFun D :=
    let p := canonicalParameterLinearEquiv.symm D.1
    ![p 8, p 11, p 12]
  left_inv c := by funext i; fin_cases i <;> simp
  right_inv D := by
    apply Subtype.ext
    apply canonicalParameterLinearEquiv.symm.injective
    rw [LinearEquiv.symm_apply_apply]
    have h := (mem_pointwiseStabilizer_subplaneHNull_iff D.1).mp D.2
    funext j; fin_cases j <;>
      simp [h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2.1, h.2.2.2.2.2.2.1,
        h.2.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.2.2.2]
  map_add' c₁ c₂ := by
    apply Subtype.ext
    change canonicalParameterLinearEquiv _ = canonicalParameterLinearEquiv _ + canonicalParameterLinearEquiv _
    rw [← map_add]; congr 1
    funext j; fin_cases j <;> simp <;> ring
  map_smul' r c := by
    apply Subtype.ext
    change canonicalParameterLinearEquiv _ = r • canonicalParameterLinearEquiv _
    rw [← map_smul]; congr 1
    funext j; fin_cases j <;> simp

theorem pointwiseStabilizer_subplaneHNull_finrank :
    Module.finrank ℝ (pointwiseStabilizer subplaneHNull) = 3 := by
  rw [← ptStabHNullCoordEquiv.finrank_eq]
  simp

private def ptStabHNullScaleEquiv : (Fin 3 → ℝ) ≃ₗ[ℝ] (Fin 3 → ℝ) where
  toFun c := ![-4 * c 0, c 1, c 2]
  invFun d := ![-(1 / 4 : ℝ) * d 0, d 1, d 2]
  left_inv c := by funext i; fin_cases i <;> simp
  right_inv d := by funext i; fin_cases i <;> simp
  map_add' a b := by funext i; fin_cases i <;> simp <;> ring
  map_smul' r a := by funext i; fin_cases i <;> simp <;> ring

/-- Explicit Lie algebra isomorphism `pointwiseStabilizer subplaneHNull ≃ₗ⁅ℝ⁆ heis3`. -/
def pointwiseStabilizerSubplaneHNullLieEquivHeis3 :
    pointwiseStabilizer subplaneHNull ≃ₗ⁅ℝ⁆ heis3 where
  __ := ptStabHNullCoordEquiv.symm.trans (ptStabHNullScaleEquiv.trans heis3CoordEquiv)
  map_lie' {D E} := by
    apply Subtype.ext
    let p := canonicalParameterLinearEquiv.symm D.1
    let q := canonicalParameterLinearEquiv.symm E.1
    have hD := (mem_pointwiseStabilizer_subplaneHNull_iff D.1).mp D.2
    have hE := (mem_pointwiseStabilizer_subplaneHNull_iff E.1).mp E.2
    have hp : D.1 = canonicalParameterLinearEquiv p :=
      (canonicalParameterLinearEquiv.apply_symm_apply D.1).symm
    have hq : E.1 = canonicalParameterLinearEquiv q :=
      (canonicalParameterLinearEquiv.apply_symm_apply E.1).symm
    have hbr8 : (canonicalParameterLinearEquiv.symm ⁅D.1, E.1⁆) 8 = 0 := by
      change (canonicalParameterLinearEquiv.symm ⁅D.1, E.1⁆) 8 = 0
      rw [hp, hq, parameterLinearEquiv_bracket_coord]
      simp [p, q, derivationParameters, Derivation.bracket_apply, parameterDerivation,
        parameterAction, InfoGeometry.Algebra.ZornVectorMatrix.sub,
        InfoGeometry.Algebra.ZornVectorMatrix.neg, E22, basis,
        hD.1, hD.2.1, hD.2.2.1, hD.2.2.2.1, hD.2.2.2.2.1, hD.2.2.2.2.2.1, hD.2.2.2.2.2.2.1,
        hD.2.2.2.2.2.2.2.1, hD.2.2.2.2.2.2.2.2.1, hD.2.2.2.2.2.2.2.2.2.1, hD.2.2.2.2.2.2.2.2.2.2,
        hE.1, hE.2.1, hE.2.2.1, hE.2.2.2.1, hE.2.2.2.2.1, hE.2.2.2.2.2.1, hE.2.2.2.2.2.2.1,
        hE.2.2.2.2.2.2.2.1, hE.2.2.2.2.2.2.2.2.1, hE.2.2.2.2.2.2.2.2.2.1, hE.2.2.2.2.2.2.2.2.2.2]
    have hbr11 : (canonicalParameterLinearEquiv.symm ⁅D.1, E.1⁆) 11 = 0 := by
      change (canonicalParameterLinearEquiv.symm ⁅D.1, E.1⁆) 11 = 0
      rw [hp, hq, parameterLinearEquiv_bracket_coord]
      simp [p, q, derivationParameters, Derivation.bracket_apply, parameterDerivation,
        parameterAction, InfoGeometry.Algebra.ZornVectorMatrix.sub,
        InfoGeometry.Algebra.ZornVectorMatrix.neg, V, basis,
        hD.1, hD.2.1, hD.2.2.1, hD.2.2.2.1, hD.2.2.2.2.1, hD.2.2.2.2.2.1, hD.2.2.2.2.2.2.1,
        hD.2.2.2.2.2.2.2.1, hD.2.2.2.2.2.2.2.2.1, hD.2.2.2.2.2.2.2.2.2.1, hD.2.2.2.2.2.2.2.2.2.2,
        hE.1, hE.2.1, hE.2.2.1, hE.2.2.2.1, hE.2.2.2.2.1, hE.2.2.2.2.2.1, hE.2.2.2.2.2.2.1,
        hE.2.2.2.2.2.2.2.1, hE.2.2.2.2.2.2.2.2.1, hE.2.2.2.2.2.2.2.2.2.1, hE.2.2.2.2.2.2.2.2.2.2]
    have hbr12 : (canonicalParameterLinearEquiv.symm ⁅D.1, E.1⁆) 12 =
        -4 * (p 8 * q 11 - p 11 * q 8) := by
      change (canonicalParameterLinearEquiv.symm ⁅D.1, E.1⁆) 12 = _
      rw [hp, hq, parameterLinearEquiv_bracket_coord]
      simp [p, q, derivationParameters, Derivation.bracket_apply, parameterDerivation,
        parameterAction, InfoGeometry.Algebra.ZornVectorMatrix.sub,
        InfoGeometry.Algebra.ZornVectorMatrix.neg, V, basis,
        hD.1, hD.2.1, hD.2.2.1, hD.2.2.2.1, hD.2.2.2.2.1, hD.2.2.2.2.2.1, hD.2.2.2.2.2.2.1,
        hD.2.2.2.2.2.2.2.1, hD.2.2.2.2.2.2.2.2.1, hD.2.2.2.2.2.2.2.2.2.1, hD.2.2.2.2.2.2.2.2.2.2,
        hE.1, hE.2.1, hE.2.2.1, hE.2.2.2.1, hE.2.2.2.2.1, hE.2.2.2.2.2.1, hE.2.2.2.2.2.2.1,
        hE.2.2.2.2.2.2.2.1, hE.2.2.2.2.2.2.2.2.1, hE.2.2.2.2.2.2.2.2.2.1, hE.2.2.2.2.2.2.2.2.2.2]
      ring
    change (heis3CoordEquiv (ptStabHNullScaleEquiv (ptStabHNullCoordEquiv.symm ⁅D, E⁆))).1 =
      (⁅heis3CoordEquiv (ptStabHNullScaleEquiv (ptStabHNullCoordEquiv.symm D)),
        heis3CoordEquiv (ptStabHNullScaleEquiv (ptStabHNullCoordEquiv.symm E))⁆ : heis3).1
    ext i j
    fin_cases i <;> fin_cases j <;>
      (try simp [ptStabHNullCoordEquiv, ptStabHNullScaleEquiv, heis3CoordEquiv,
        LieSubalgebra.coe_bracket, LieRing.of_associative_ring_bracket, Matrix.sub_apply,
        Matrix.mul_apply, Fin.sum_univ_three, hbr8, hbr11, hbr12, p, q]) <;>
      ring

theorem mem_setwiseStabilizer_subplaneHNull_iff (D : Der) :
    D ∈ setwiseStabilizer subplaneHNull ↔
      let p := canonicalParameterLinearEquiv.symm D
      p 0 = -p 10 ∧ p 2 = 0 ∧ p 3 = 0 ∧ p 4 = 0 ∧ p 5 = 0 ∧ p 6 = -p 13 ∧ p 7 = 0 := by
  let p := canonicalParameterLinearEquiv.symm D
  rw [mem_setwiseStabilizer_iff]
  constructor
  · intro hD
    rcases hD _ (subplaneHNullBasisVec 2).2 with ⟨w0, hw0, hw0eq⟩
    rcases hD _ (subplaneHNullBasisVec 0).2 with ⟨w1, hw1, hw1eq⟩
    rcases hD (imV 2) (Submodule.subset_span (by simp [subplaneHNull])) with ⟨w2, hw2, hw2eq⟩
    rcases (mem_subplaneHNull_iff w0).mp hw0 with ⟨h0a, _, h0x2, h0y0, h0y1⟩
    rcases (mem_subplaneHNull_iff w1).mp hw1 with ⟨h1a, _, h1x2, h1y0, h1y1⟩
    rcases (mem_subplaneHNull_iff w2).mp hw2 with ⟨h2a, _, h2x2, h2y0, h2y1⟩
    have act0 : canonicalVectorEquiv w0.1 = parameterAction p (U 0 - V 0) := by
      have hw0eq' : D.1 (imU 0 - imV 0).1 = w0.1 := hw0eq
      rw [← hw0eq', canonicalVectorEquiv_der_apply, imaginary_sub_val, canonicalVectorEquiv_sub,
        imU_canonicalVector, imV_canonicalVector]; rfl
    have act1 : canonicalVectorEquiv w1.1 = parameterAction p (U 1) := by
      have hw1eq' : D.1 (imU 1).1 = w1.1 := hw1eq
      rw [← hw1eq', canonicalVectorEquiv_der_apply, imU_canonicalVector]
    have act2 : canonicalVectorEquiv w2.1 = parameterAction p (V 2) := by
      rw [← hw2eq, canonicalVectorEquiv_der_apply, imV_canonicalVector]
    have c0a := congrArg (fun Z : VZ => Z.a) act0
    have c0v0w0 := congrArg (fun Z : VZ => Z.v 0 + Z.w 0) act0
    have c0v2 := congrArg (fun Z : VZ => Z.v 2) act0
    have c0w1 := congrArg (fun Z : VZ => Z.w 1) act0
    have c1a := congrArg (fun Z : VZ => Z.a) act1
    have c1v0w0 := congrArg (fun Z : VZ => Z.v 0 + Z.w 0) act1
    have c1v2 := congrArg (fun Z : VZ => Z.v 2) act1
    have c1w0 := congrArg (fun Z : VZ => Z.w 0) act1
    have c2a := congrArg (fun Z : VZ => Z.a) act2
    have c2v0w0 := congrArg (fun Z : VZ => Z.v 0 + Z.w 0) act2
    have c2v2 := congrArg (fun Z : VZ => Z.v 2) act2
    have c2w0 := congrArg (fun Z : VZ => Z.w 0) act2
    have c2w1 := congrArg (fun Z : VZ => Z.w 1) act2
    simp [p, canonicalVectorEquiv_apply, parameterAction, vz_sub_a, vz_sub_b, vz_sub_v, vz_sub_w,
      U, V, Pi.single_apply, InfoGeometry.Algebra.ZornVec3.basis,
      h0a, h0x2, h0y0, h0y1, h1a, h1x2, h1y0, h1y1, h2a, h2x2, h2y0, h2y1] at c0a c0v0w0 c0v2 c0w1 c1a c1v0w0 c1v2 c1w0 c2a c2v0w0 c2v2 c2w0 c2w1
    try dsimp only [p]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> try linarith
  · rintro ⟨h0, h2, h3, h4, h5, h6, h7⟩ w hw
    try dsimp only [p] at h0 h2 h3 h4 h5 h6 h7
    rcases (mem_subplaneHNull_iff w).mp hw with ⟨hwa, hwb, hwx2, hwy0, hwy1⟩
    refine ⟨⟨D.1 w.1, der_apply_mem_imaginary D w.1⟩, ?_, rfl⟩
    rw [mem_subplaneHNull_iff]
    have hact := canonicalVectorEquiv_der_apply D w.1
    change canonicalVectorEquiv (D.1 w.1) = parameterAction p (canonicalVectorEquiv w.1) at hact
    have ha := congrArg (fun Z : VZ => Z.a) hact
    have hb := congrArg (fun Z : VZ => Z.b) hact
    have hx0 := congrArg (fun Z : VZ => Z.v 0) hact
    have hx2 := congrArg (fun Z : VZ => Z.v 2) hact
    have hy0 := congrArg (fun Z : VZ => Z.w 0) hact
    have hy1 := congrArg (fun Z : VZ => Z.w 1) hact
    simp [p, canonicalVectorEquiv_apply, parameterAction, U, V, Pi.single_apply,
      hwa, hwb, hwx2, hwy0, hwy1, h0, h2, h3, h4, h5, h6, h7] at ha hb hx0 hx2 hy0 hy1
    refine ⟨by linarith, by linarith, by linarith, by linarith, by linarith⟩

private def setStabHNullCoordEquiv : (Fin 7 → ℝ) ≃ₗ[ℝ] setwiseStabilizer subplaneHNull where
  toFun c :=
    ⟨canonicalParameterLinearEquiv
      ![-c 3, c 0, 0, 0, 0, 0, -c 6, 0, c 1, c 2, c 3, c 4, c 5, c 6], by
      rw [mem_setwiseStabilizer_subplaneHNull_iff, LinearEquiv.symm_apply_apply]
      simp⟩
  invFun D :=
    let p := canonicalParameterLinearEquiv.symm D.1
    ![p 1, p 8, p 9, p 10, p 11, p 12, p 13]
  left_inv c := by funext i; fin_cases i <;> simp
  right_inv D := by
    apply Subtype.ext
    apply canonicalParameterLinearEquiv.symm.injective
    rw [LinearEquiv.symm_apply_apply]
    have h := (mem_setwiseStabilizer_subplaneHNull_iff D.1).mp D.2
    dsimp at h
    funext j; fin_cases j <;>
      simp [h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2.1, h.2.2.2.2.2.2]
  map_add' c₁ c₂ := by
    apply Subtype.ext
    change canonicalParameterLinearEquiv _ = canonicalParameterLinearEquiv _ + canonicalParameterLinearEquiv _
    rw [← map_add]; congr 1
    funext j; fin_cases j <;> simp <;> ring
  map_smul' r c := by
    apply Subtype.ext
    change canonicalParameterLinearEquiv _ = r • canonicalParameterLinearEquiv _
    rw [← map_smul]; congr 1
    funext j; fin_cases j <;> simp

theorem setwiseStabilizer_subplaneHNull_finrank :
    Module.finrank ℝ (setwiseStabilizer subplaneHNull) = 7 := by
  rw [← setStabHNullCoordEquiv.finrank_eq]
  simp

private def endHNullToMat3 : Module.End ℝ subplaneHNull ≃ₗ⁅ℝ⁆ Matrix (Fin 3) (Fin 3) ℝ where
  __ := (LinearMap.toMatrixAlgEquiv subplaneHNullBasis).toLinearEquiv
  map_lie' {x y} := algEquiv_lie_map (LinearMap.toMatrixAlgEquiv subplaneHNullBasis) x y

private theorem endHNullToMat3_restrict (D : setwiseStabilizer subplaneHNull) :
    let p := canonicalParameterLinearEquiv.symm D.1
    endHNullToMat3 (restrictToSubplane subplaneHNull D) =
      !![p 13, p 10, p 8 - p 1;
         -p 10, p 13, p 11 - p 9;
         0, 0, 0] := by
  have hD := (mem_setwiseStabilizer_subplaneHNull_iff D.1).mp D.2
  dsimp at hD
  let p := canonicalParameterLinearEquiv.symm D.1
  have hcol (j : Fin 3) :
      restrictToSubplane subplaneHNull D (subplaneHNullBasis j) =
        (let M := !![p 13, p 10, p 8 - p 1; -p 10, p 13, p 11 - p 9; 0, 0, 0]
         M 0 j • subplaneHNullBasis 0 + M 1 j • subplaneHNullBasis 1 + M 2 j • subplaneHNullBasis 2) := by
    apply Subtype.ext; apply Subtype.ext; apply canonicalVectorEquiv.injective
    rw [restrictToSubplane_apply_val, canonicalVectorEquiv_der_apply]
    simp only [map_add, map_smul, subplaneHNullBasis_apply, canonicalVectorEquiv_add,
      canonicalVectorEquiv_smul]
    fin_cases j <;> refine vz_ext ?_ ?_ ?_ ?_
    all_goals
      first
      | (funext i; fin_cases i <;>
          simp [subplaneHNullBasisVec, parameterAction, imU, imV, chiralUpperBasis, chiralLowerBasis,
            Pi.single_apply, hD.1, hD.2.1, hD.2.2.1, hD.2.2.2.1, hD.2.2.2.2.1, hD.2.2.2.2.2.1,
            hD.2.2.2.2.2.2] <;> ring)
      | (simp [subplaneHNullBasisVec, parameterAction, imU, imV, chiralUpperBasis, chiralLowerBasis,
          Pi.single_apply, hD.1, hD.2.1, hD.2.2.1, hD.2.2.2.1, hD.2.2.2.2.1, hD.2.2.2.2.2.1,
          hD.2.2.2.2.2.2] <;> ring)
  ext i j
  change LinearMap.toMatrixAlgEquiv subplaneHNullBasis (restrictToSubplane subplaneHNull D) i j = _
  rw [LinearMap.toMatrixAlgEquiv_apply, hcol j]
  simp only [map_add, map_smul, Module.Basis.repr_self, Finsupp.coe_add, Finsupp.coe_smul,
    Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finsupp.single_apply]
  try dsimp only [p]
  fin_cases i <;> fin_cases j <;> simp

theorem trace_restrictToSubplane_subplaneHNull (D : setwiseStabilizer subplaneHNull) :
    let p := canonicalParameterLinearEquiv.symm D.1
    LinearMap.trace ℝ subplaneHNull (restrictToSubplane subplaneHNull D) = p 13 - p 6 := by
  have hD := (mem_setwiseStabilizer_subplaneHNull_iff D.1).mp D.2
  dsimp at hD
  let M := LinearMap.toMatrixAlgEquiv subplaneHNullBasis (restrictToSubplane subplaneHNull D)
  have htr : LinearMap.trace ℝ subplaneHNull (restrictToSubplane subplaneHNull D) = Matrix.trace M := by
    change LinearMap.trace ℝ subplaneHNull (restrictToSubplane subplaneHNull D) =
      Matrix.trace (LinearMap.toMatrix subplaneHNullBasis subplaneHNullBasis (restrictToSubplane subplaneHNull D))
    exact (LinearMap.trace_eq_matrix_trace ℝ subplaneHNullBasis (restrictToSubplane subplaneHNull D))
  rw [htr]
  have hM : M = endHNullToMat3 (restrictToSubplane subplaneHNull D) := rfl
  rw [hM, endHNullToMat3_restrict D]
  rw [Matrix.trace]; simp [Matrix.diag, Fin.sum_univ_three, hD.2.2.2.2.2.1]

private def hNullRangeCoordEquiv :
    (Fin 4 → ℝ) ≃ₗ[ℝ] (restrictToSubplane subplaneHNull).range where
  toFun c :=
    ⟨restrictToSubplane subplaneHNull (setStabHNullCoordEquiv ![0, c 1, 0, c 0, c 2, 0, c 3]),
      LieHom.mem_range_self _ _⟩
  invFun T :=
    let M := endHNullToMat3 T.1
    ![M 0 1, M 0 2, M 1 2, M 0 0]
  left_inv c := by
    simp only [endHNullToMat3_restrict]
    have hc : canonicalParameterLinearEquiv.symm
        (setStabHNullCoordEquiv ![0, c 1, 0, c 0, c 2, 0, c 3]).1 =
        ![-c 0, 0, 0, 0, 0, 0, -c 3, 0, c 1, 0, c 0, c 2, 0, c 3] := by
      simp [setStabHNullCoordEquiv, LinearEquiv.symm_apply_apply]
    rw [hc]
    funext i; fin_cases i <;> simp
  right_inv T := by
    apply Subtype.ext
    rcases T.2 with ⟨D, hD⟩
    apply endHNullToMat3.injective
    have hT : T.1 = restrictToSubplane subplaneHNull D := hD.symm
    change endHNullToMat3 (restrictToSubplane subplaneHNull (setStabHNullCoordEquiv
        ![0, endHNullToMat3 T.1 0 2, 0, endHNullToMat3 T.1 0 1, endHNullToMat3 T.1 1 2, 0,
          endHNullToMat3 T.1 0 0])) = endHNullToMat3 T.1
    rw [hT, endHNullToMat3_restrict, endHNullToMat3_restrict]
    have hc : canonicalParameterLinearEquiv.symm
        (setStabHNullCoordEquiv
          ![0, (endHNullToMat3 (restrictToSubplane subplaneHNull D)) 0 2, 0,
            (endHNullToMat3 (restrictToSubplane subplaneHNull D)) 0 1,
            (endHNullToMat3 (restrictToSubplane subplaneHNull D)) 1 2, 0,
            (endHNullToMat3 (restrictToSubplane subplaneHNull D)) 0 0]).1 =
        ![-(endHNullToMat3 (restrictToSubplane subplaneHNull D)) 0 1, 0, 0, 0, 0, 0,
          -(endHNullToMat3 (restrictToSubplane subplaneHNull D)) 0 0, 0,
          (endHNullToMat3 (restrictToSubplane subplaneHNull D)) 0 2, 0,
          (endHNullToMat3 (restrictToSubplane subplaneHNull D)) 0 1,
          (endHNullToMat3 (restrictToSubplane subplaneHNull D)) 1 2, 0,
          (endHNullToMat3 (restrictToSubplane subplaneHNull D)) 0 0] := by
      simp [setStabHNullCoordEquiv, LinearEquiv.symm_apply_apply]
    rw [endHNullToMat3_restrict] at hc
    rw [hc]
    ext i j; fin_cases i <;> fin_cases j <;> simp
  map_add' c₁ c₂ := by
    apply Subtype.ext
    have hsum : setStabHNullCoordEquiv ![0, c₁ 1 + c₂ 1, 0, c₁ 0 + c₂ 0, c₁ 2 + c₂ 2, 0, c₁ 3 + c₂ 3] =
        setStabHNullCoordEquiv ![0, c₁ 1, 0, c₁ 0, c₁ 2, 0, c₁ 3] +
        setStabHNullCoordEquiv ![0, c₂ 1, 0, c₂ 0, c₂ 2, 0, c₂ 3] := by
      rw [← map_add]; congr 1; funext i; fin_cases i <;> simp
    have : ![(c₁ + c₂) 0, (c₁ + c₂) 1, (c₁ + c₂) 2, (c₁ + c₂) 3] = c₁ + c₂ := by
      funext i; fin_cases i <;> rfl
    change (restrictToSubplane subplaneHNull)
        (setStabHNullCoordEquiv ![0, c₁ 1 + c₂ 1, 0, c₁ 0 + c₂ 0, c₁ 2 + c₂ 2, 0, c₁ 3 + c₂ 3]) =
      (restrictToSubplane subplaneHNull) (setStabHNullCoordEquiv ![0, c₁ 1, 0, c₁ 0, c₁ 2, 0, c₁ 3]) +
        (restrictToSubplane subplaneHNull) (setStabHNullCoordEquiv ![0, c₂ 1, 0, c₂ 0, c₂ 2, 0, c₂ 3])
    rw [hsum, map_add]
  map_smul' r c := by
    apply Subtype.ext
    have hsm : setStabHNullCoordEquiv ![0, r * c 1, 0, r * c 0, r * c 2, 0, r * c 3] =
        r • setStabHNullCoordEquiv ![0, c 1, 0, c 0, c 2, 0, c 3] := by
      rw [← map_smul]; congr 1; funext i; fin_cases i <;> simp
    change (restrictToSubplane subplaneHNull)
        (setStabHNullCoordEquiv ![0, r * c 1, 0, r * c 0, r * c 2, 0, r * c 3]) =
      r • (restrictToSubplane subplaneHNull) (setStabHNullCoordEquiv ![0, c 1, 0, c 0, c 2, 0, c 3])
    rw [hsm, map_smul]

theorem restrictToSubplane_subplaneHNull_range_finrank :
    Module.finrank ℝ (restrictToSubplane subplaneHNull).range = 4 := by
  rw [← hNullRangeCoordEquiv.finrank_eq]
  simp

/-- Intrinsic unimodular setwise stabilizer of `subplaneHNull`:
`{D ∈ setwiseStabilizer subplaneHNull | trace(restrictToSubplane subplaneHNull D) = 0}`. -/
def unimodSetwiseStabilizerHNull : LieSubalgebra ℝ Der where
  toSubmodule :=
    { carrier := {D | ∃ hD : D ∈ setwiseStabilizer subplaneHNull,
        LinearMap.trace ℝ subplaneHNull (restrictToSubplane subplaneHNull ⟨D, hD⟩) = 0}
      zero_mem' := ⟨(setwiseStabilizer subplaneHNull).zero_mem, by
        change LinearMap.trace ℝ subplaneHNull (restrictToSubplane subplaneHNull 0) = 0
        rw [map_zero, map_zero]⟩
      add_mem' := by
        rintro D E ⟨hD, htD⟩ ⟨hE, htE⟩
        refine ⟨(setwiseStabilizer subplaneHNull).add_mem hD hE, ?_⟩
        have hsum : (⟨D + E, (setwiseStabilizer subplaneHNull).add_mem hD hE⟩ :
            setwiseStabilizer subplaneHNull) = ⟨D, hD⟩ + ⟨E, hE⟩ := rfl
        rw [hsum, map_add, map_add, htD, htE, add_zero]
      smul_mem' := by
        rintro r D ⟨hD, htD⟩
        refine ⟨(setwiseStabilizer subplaneHNull).smul_mem r hD, ?_⟩
        have hsm : (⟨r • D, (setwiseStabilizer subplaneHNull).smul_mem r hD⟩ :
            setwiseStabilizer subplaneHNull) = r • ⟨D, hD⟩ := rfl
        rw [hsm, map_smul, map_smul, htD, smul_zero] }
  lie_mem' := by
    rintro D E ⟨hD, _⟩ ⟨hE, _⟩
    refine ⟨(setwiseStabilizer subplaneHNull).lie_mem hD hE, ?_⟩
    have hbr : (⟨⁅D, E⁆, (setwiseStabilizer subplaneHNull).lie_mem hD hE⟩ :
        setwiseStabilizer subplaneHNull) =
        ⁅(⟨D, hD⟩ : setwiseStabilizer subplaneHNull),
          (⟨E, hE⟩ : setwiseStabilizer subplaneHNull)⁆ := rfl
    rw [hbr, (restrictToSubplane subplaneHNull).map_lie,
      LieRing.of_associative_ring_bracket, map_sub, LinearMap.trace_mul_comm, sub_self]

theorem unimodSetwiseStabilizerHNull_le_setwise :
    unimodSetwiseStabilizerHNull ≤ setwiseStabilizer subplaneHNull :=
  fun _ h => h.1

theorem mem_unimodSetwiseStabilizerHNull_iff_coords (D : Der) :
    D ∈ unimodSetwiseStabilizerHNull ↔
      let p := canonicalParameterLinearEquiv.symm D
      p 0 = -p 10 ∧ p 2 = 0 ∧ p 3 = 0 ∧ p 4 = 0 ∧ p 5 = 0 ∧
      p 6 = 0 ∧ p 7 = 0 ∧ p 13 = 0 := by
  let p := canonicalParameterLinearEquiv.symm D
  constructor
  · rintro ⟨hD, htr⟩
    have hs := (mem_setwiseStabilizer_subplaneHNull_iff D).mp hD
    dsimp at hs
    rw [trace_restrictToSubplane_subplaneHNull (⟨D, hD⟩ : setwiseStabilizer subplaneHNull)] at htr
    dsimp only [p]
    change p 13 - p 6 = 0 at htr
    refine ⟨hs.1, hs.2.1, hs.2.2.1, hs.2.2.2.1, hs.2.2.2.2.1, ?_, hs.2.2.2.2.2.2, ?_⟩ <;>
      linarith [hs.2.2.2.2.2.1]
  · rintro ⟨h0, h2, h3, h4, h5, h6, h7, h13⟩
    have hD : D ∈ setwiseStabilizer subplaneHNull := by
      rw [mem_setwiseStabilizer_subplaneHNull_iff]
      refine ⟨h0, h2, h3, h4, h5, ?_, h7⟩
      linarith
    refine ⟨hD, ?_⟩
    rw [trace_restrictToSubplane_subplaneHNull (⟨D, hD⟩ : setwiseStabilizer subplaneHNull)]
    dsimp only [p]
    change p 13 - p 6 = 0
    linarith

theorem pointwiseStabilizer_subplaneHNull_le_unimod :
    pointwiseStabilizer subplaneHNull ≤ unimodSetwiseStabilizerHNull := by
  intro D hD
  have h := (mem_pointwiseStabilizer_subplaneHNull_iff D).mp hD
  rw [mem_unimodSetwiseStabilizerHNull_iff_coords]
  refine ⟨by linarith [h.1, h.2.2.2.2.2.2.2.2.2.1], h.2.2.1, h.2.2.2.1, h.2.2.2.2.1,
    h.2.2.2.2.2.1, h.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.2.2.2⟩

private def unimodHNullCoordEquiv : (Fin 6 → ℝ) ≃ₗ[ℝ] unimodSetwiseStabilizerHNull where
  toFun c :=
    ⟨canonicalParameterLinearEquiv
      ![-c 3, c 0, 0, 0, 0, 0, 0, 0, c 1, c 2, c 3, c 4, c 5, 0], by
      rw [mem_unimodSetwiseStabilizerHNull_iff_coords, LinearEquiv.symm_apply_apply]
      simp⟩
  invFun D :=
    let p := canonicalParameterLinearEquiv.symm D.1
    ![p 1, p 8, p 9, p 10, p 11, p 12]
  left_inv c := by funext i; fin_cases i <;> simp
  right_inv D := by
    apply Subtype.ext
    apply canonicalParameterLinearEquiv.symm.injective
    rw [LinearEquiv.symm_apply_apply]
    have h := (mem_unimodSetwiseStabilizerHNull_iff_coords D.1).mp D.2
    funext j; fin_cases j <;>
      simp [h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2.1, h.2.2.2.2.2.2.1,
        h.2.2.2.2.2.2.2]
  map_add' c₁ c₂ := by
    apply Subtype.ext
    change canonicalParameterLinearEquiv _ = canonicalParameterLinearEquiv _ + canonicalParameterLinearEquiv _
    rw [← map_add]; congr 1
    funext j; fin_cases j <;> simp <;> ring
  map_smul' r c := by
    apply Subtype.ext
    change canonicalParameterLinearEquiv _ = r • canonicalParameterLinearEquiv _
    rw [← map_smul]; congr 1
    funext j; fin_cases j <;> simp

theorem unimodSetwiseStabilizerHNull_finrank :
    Module.finrank ℝ unimodSetwiseStabilizerHNull = 6 := by
  rw [← unimodHNullCoordEquiv.finrank_eq]
  simp

/-- Restriction of `unimodSetwiseStabilizerHNull` to `Module.End ℝ subplaneHNull`. -/
def restrictUnimodHNull :
    unimodSetwiseStabilizerHNull →ₗ⁅ℝ⁆ Module.End ℝ subplaneHNull :=
  (restrictToSubplane subplaneHNull).comp
    (LieSubalgebra.inclusion unimodSetwiseStabilizerHNull_le_setwise)

/-- Explicit Lie algebra isomorphism `restrictUnimodHNull.range ≃ₗ⁅ℝ⁆ E2`. -/
def restrictUnimodHNullRangeLieEquivE2 :
    restrictUnimodHNull.range ≃ₗ⁅ℝ⁆ E2 where
  toFun T := ⟨endHNullToMat3 T.1, by
    rcases T.2 with ⟨D, hD_eq⟩
    rw [← hD_eq]
    have hD := (mem_unimodSetwiseStabilizerHNull_iff_coords D.1).mp D.2
    change endHNullToMat3 (restrictToSubplane subplaneHNull ⟨D.1, D.2.1⟩) ∈ E2
    rw [endHNullToMat3_restrict]
    simp only [hD.2.2.2.2.2.2.2]
    refine ⟨rfl, rfl, ?_, rfl, rfl, rfl⟩
    simp [Matrix.of_apply]⟩
  invFun M :=
    let D : unimodSetwiseStabilizerHNull := unimodHNullCoordEquiv ![0, M.1 0 2, 0, M.1 0 1, M.1 1 2, 0]
    ⟨restrictUnimodHNull D, LieHom.mem_range_self _ D⟩
  left_inv T := by
    apply Subtype.ext
    rcases T.2 with ⟨D, hD_eq⟩
    have hT : T.1 = restrictUnimodHNull D := hD_eq.symm
    apply endHNullToMat3.injective
    have hD := (mem_unimodSetwiseStabilizerHNull_iff_coords D.1).mp D.2
    dsimp only [LieEquiv.coe_toLieHom]
    rw [hT]
    dsimp only [restrictUnimodHNull, LieHom.coe_comp, Function.comp_apply,
      LieSubalgebra.coe_inclusion]
    have hc : canonicalParameterLinearEquiv.symm
        (unimodHNullCoordEquiv ![0,
          (endHNullToMat3 (restrictToSubplane subplaneHNull ⟨D.1, D.2.1⟩)) 0 2, 0,
          (endHNullToMat3 (restrictToSubplane subplaneHNull ⟨D.1, D.2.1⟩)) 0 1,
          (endHNullToMat3 (restrictToSubplane subplaneHNull ⟨D.1, D.2.1⟩)) 1 2, 0]).1 =
        ![-(endHNullToMat3 (restrictToSubplane subplaneHNull ⟨D.1, D.2.1⟩)) 0 1, 0, 0, 0, 0, 0,
          0, 0, (endHNullToMat3 (restrictToSubplane subplaneHNull ⟨D.1, D.2.1⟩)) 0 2, 0,
          (endHNullToMat3 (restrictToSubplane subplaneHNull ⟨D.1, D.2.1⟩)) 0 1,
          (endHNullToMat3 (restrictToSubplane subplaneHNull ⟨D.1, D.2.1⟩)) 1 2, 0, 0] := by
      simp [unimodHNullCoordEquiv, LinearEquiv.symm_apply_apply]
    rw [endHNullToMat3_restrict, endHNullToMat3_restrict]
    dsimp only [LieSubalgebra.coe_inclusion]
    rw [endHNullToMat3_restrict ⟨D.1, D.2.1⟩] at hc
    rw [hc]
    ext i j; fin_cases i <;> fin_cases j <;> simp [hD.2.2.2.2.2.2.2]
  right_inv M := by
    apply Subtype.ext
    have hM := M.2
    change endHNullToMat3 (restrictToSubplane subplaneHNull
      ⟨(unimodHNullCoordEquiv ![0, M.1 0 2, 0, M.1 0 1, M.1 1 2, 0]).1, _⟩) = M.1
    rw [endHNullToMat3_restrict]
    have hc : canonicalParameterLinearEquiv.symm
        (unimodHNullCoordEquiv ![0, M.1 0 2, 0, M.1 0 1, M.1 1 2, 0]).1 =
        ![-M.1 0 1, 0, 0, 0, 0, 0, 0, 0, M.1 0 2, 0, M.1 0 1, M.1 1 2, 0, 0] := by
      simp [unimodHNullCoordEquiv, LinearEquiv.symm_apply_apply]
    rw [hc]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [hM.1, hM.2.1, hM.2.2.2.1, hM.2.2.2.2.1, hM.2.2.2.2.2]
    linarith [hM.2.2.1]
  map_add' T₁ T₂ := by apply Subtype.ext; exact map_add endHNullToMat3 T₁.1 T₂.1
  map_smul' r T := by apply Subtype.ext; exact map_smul endHNullToMat3 r T.1
  map_lie' {T₁ T₂} := by apply Subtype.ext; exact endHNullToMat3.map_lie T₁.1 T₂.1

theorem restrictUnimodHNull_range_finrank :
    Module.finrank ℝ restrictUnimodHNull.range = 3 := by
  rw [restrictUnimodHNullRangeLieEquivE2.toLinearEquiv.finrank_eq, E2_finrank]

theorem restrictUnimodHNull_linearRange_finrank :
    Module.finrank ℝ
        (LinearMap.range (restrictUnimodHNull :
          unimodSetwiseStabilizerHNull →ₗ[ℝ] Module.End ℝ subplaneHNull)) = 3 :=
  restrictUnimodHNull_range_finrank

/-! #### Nappi–Witten Central Extension of `e(2)` inside `unimodSetwiseStabilizerHNull` -/

/-- Nappi–Witten rotation generator `J_z = E₀ - E₁₀` in `unimodSetwiseStabilizerHNull`. -/
def nwJz : Der := rootDerivation 0 - rootDerivation 10

/-- First Nappi–Witten translation generator `P₁ = -3 E₁ + E₈` in `unimodSetwiseStabilizerHNull`. -/
def nwP1 : Der := (-3 : ℝ) • rootDerivation 1 + rootDerivation 8

/-- Second Nappi–Witten translation generator `P₂ = -E₉ + 3 E₁₁` in `unimodSetwiseStabilizerHNull`. -/
def nwP2 : Der := -rootDerivation 9 + (3 : ℝ) • rootDerivation 11

theorem nwJz_mem_unimod : nwJz ∈ unimodSetwiseStabilizerHNull := by
  rw [mem_unimodSetwiseStabilizerHNull_iff_coords]
  simp [nwJz, rootDerivation, parameterUnit]

theorem nwP1_mem_unimod : nwP1 ∈ unimodSetwiseStabilizerHNull := by
  rw [mem_unimodSetwiseStabilizerHNull_iff_coords]
  simp [nwP1, rootDerivation, parameterUnit]

theorem nwP2_mem_unimod : nwP2 ∈ unimodSetwiseStabilizerHNull := by
  rw [mem_unimodSetwiseStabilizerHNull_iff_coords]
  simp [nwP2, rootDerivation, parameterUnit]

theorem rootDerivation12_mem_pointwiseStabilizer_subplaneHNull :
    rootDerivation 12 ∈ pointwiseStabilizer subplaneHNull := by
  rw [mem_pointwiseStabilizer_subplaneHNull_iff]
  simp [rootDerivation, parameterUnit]

theorem bracket_nwJz_nwP1 : ⁅nwJz, nwP1⁆ = nwP2 := by
  apply canonicalParameterLinearEquiv.symm.injective
  have h1 : nwJz = canonicalParameterLinearEquiv ![1, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1, 0, 0, 0] := by
    apply canonicalParameterLinearEquiv.symm.injective
    rw [LinearEquiv.symm_apply_apply]
    funext j; fin_cases j <;> simp [nwJz, rootDerivation, parameterUnit]
  have h2 : nwP1 = canonicalParameterLinearEquiv ![0, -3, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0] := by
    apply canonicalParameterLinearEquiv.symm.injective
    rw [LinearEquiv.symm_apply_apply]
    funext j; fin_cases j <;> simp [nwP1, rootDerivation, parameterUnit]
  funext k
  rw [h1, h2, parameterLinearEquiv_bracket_coord]
  fin_cases k <;>
    simp [nwP2, rootDerivation, parameterUnit, derivationParameters,
      Derivation.bracket_apply, parameterDerivation, parameterAction,
      InfoGeometry.Algebra.ZornVectorMatrix.sub, InfoGeometry.Algebra.ZornVectorMatrix.neg,
      E22, U, V, basis] <;>
    norm_num

theorem bracket_nwJz_nwP2 : ⁅nwJz, nwP2⁆ = -nwP1 := by
  apply canonicalParameterLinearEquiv.symm.injective
  have h1 : nwJz = canonicalParameterLinearEquiv ![1, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1, 0, 0, 0] := by
    apply canonicalParameterLinearEquiv.symm.injective
    rw [LinearEquiv.symm_apply_apply]
    funext j; fin_cases j <;> simp [nwJz, rootDerivation, parameterUnit]
  have h2 : nwP2 = canonicalParameterLinearEquiv ![0, 0, 0, 0, 0, 0, 0, 0, 0, -1, 0, 3, 0, 0] := by
    apply canonicalParameterLinearEquiv.symm.injective
    rw [LinearEquiv.symm_apply_apply]
    funext j; fin_cases j <;> simp [nwP2, rootDerivation, parameterUnit]
  funext k
  rw [h1, h2, parameterLinearEquiv_bracket_coord]
  fin_cases k <;>
    simp [nwP1, rootDerivation, parameterUnit, derivationParameters,
      Derivation.bracket_apply, parameterDerivation, parameterAction,
      InfoGeometry.Algebra.ZornVectorMatrix.sub, InfoGeometry.Algebra.ZornVectorMatrix.neg,
      E22, U, V, basis] <;>
    norm_num

/-- Nappi–Witten central extension: `[P₁, P₂] = +12 • E₁₂` in `Der` with
`E₁₂ ∈ pointwiseStabilizer subplaneHNull`, while `[P₁, P₂]` restricts to `0` on `subplaneHNull`. -/
theorem bracket_nwP1_nwP2 : ⁅nwP1, nwP2⁆ = (12 : ℝ) • rootDerivation 12 := by
  apply canonicalParameterLinearEquiv.symm.injective
  have h1 : nwP1 = canonicalParameterLinearEquiv ![0, -3, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0] := by
    apply canonicalParameterLinearEquiv.symm.injective
    rw [LinearEquiv.symm_apply_apply]
    funext j; fin_cases j <;> simp [nwP1, rootDerivation, parameterUnit]
  have h2 : nwP2 = canonicalParameterLinearEquiv ![0, 0, 0, 0, 0, 0, 0, 0, 0, -1, 0, 3, 0, 0] := by
    apply canonicalParameterLinearEquiv.symm.injective
    rw [LinearEquiv.symm_apply_apply]
    funext j; fin_cases j <;> simp [nwP2, rootDerivation, parameterUnit]
  funext k
  rw [h1, h2, parameterLinearEquiv_bracket_coord]
  fin_cases k <;>
    simp [rootDerivation, parameterUnit, derivationParameters,
      Derivation.bracket_apply, parameterDerivation, parameterAction,
      InfoGeometry.Algebra.ZornVectorMatrix.sub, InfoGeometry.Algebra.ZornVectorMatrix.neg,
      E22, U, V, basis] <;>
    norm_num

theorem nw_central_root12 :
    ⁅nwJz, rootDerivation 12⁆ = 0 ∧
    ⁅nwP1, rootDerivation 12⁆ = 0 ∧
    ⁅nwP2, rootDerivation 12⁆ = 0 := by
  have h12 : rootDerivation 12 = canonicalParameterLinearEquiv (parameterUnit 12) := rfl
  have hJz : nwJz = canonicalParameterLinearEquiv ![1, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1, 0, 0, 0] := by
    apply canonicalParameterLinearEquiv.symm.injective
    rw [LinearEquiv.symm_apply_apply]
    funext j; fin_cases j <;> simp [nwJz, rootDerivation, parameterUnit]
  have hP1 : nwP1 = canonicalParameterLinearEquiv ![0, -3, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0] := by
    apply canonicalParameterLinearEquiv.symm.injective
    rw [LinearEquiv.symm_apply_apply]
    funext j; fin_cases j <;> simp [nwP1, rootDerivation, parameterUnit]
  have hP2 : nwP2 = canonicalParameterLinearEquiv ![0, 0, 0, 0, 0, 0, 0, 0, 0, -1, 0, 3, 0, 0] := by
    apply canonicalParameterLinearEquiv.symm.injective
    rw [LinearEquiv.symm_apply_apply]
    funext j; fin_cases j <;> simp [nwP2, rootDerivation, parameterUnit]
  refine ⟨?_, ?_, ?_⟩ <;>
    · apply canonicalParameterLinearEquiv.symm.injective
      rw [map_zero]
      funext k
      first | rw [hJz, h12] | rw [hP1, h12] | rw [hP2, h12]
      rw [parameterLinearEquiv_bracket_coord]
      fin_cases k <;>
        simp [parameterUnit, derivationParameters, Derivation.bracket_apply,
          parameterDerivation, parameterAction, E22, U, V, basis]

theorem restrictUnimodHNull_nw_e2 :
    let jz := restrictUnimodHNull ⟨nwJz, nwJz_mem_unimod⟩
    let p1 := restrictUnimodHNull ⟨nwP1, nwP1_mem_unimod⟩
    let p2 := restrictUnimodHNull ⟨nwP2, nwP2_mem_unimod⟩
    ⁅jz, p1⁆ = p2 ∧ ⁅jz, p2⁆ = -p1 ∧ ⁅p1, p2⁆ = 0 := by
  refine ⟨?_, ?_, ?_⟩
  · rw [← restrictUnimodHNull.map_lie]
    congr 1; apply Subtype.ext; exact bracket_nwJz_nwP1
  · rw [← restrictUnimodHNull.map_lie, ← map_neg restrictUnimodHNull]
    congr 1; apply Subtype.ext; exact bracket_nwJz_nwP2
  · rw [← restrictUnimodHNull.map_lie]
    have h12 : ⁅(⟨nwP1, nwP1_mem_unimod⟩ : unimodSetwiseStabilizerHNull),
        (⟨nwP2, nwP2_mem_unimod⟩ : unimodSetwiseStabilizerHNull)⁆ =
        (12 : ℝ) • (⟨rootDerivation 12,
          pointwiseStabilizer_subplaneHNull_le_unimod
            rootDerivation12_mem_pointwiseStabilizer_subplaneHNull⟩ : unimodSetwiseStabilizerHNull) := by
      apply Subtype.ext; exact bracket_nwP1_nwP2
    rw [h12, map_smul]
    have hz : restrictUnimodHNull ⟨rootDerivation 12,
        pointwiseStabilizer_subplaneHNull_le_unimod
          rootDerivation12_mem_pointwiseStabilizer_subplaneHNull⟩ = 0 := by
      apply LinearMap.ext; intro w; apply Subtype.ext; apply Subtype.ext
      exact rootDerivation12_mem_pointwiseStabilizer_subplaneHNull w.1 w.2
    rw [hz, smul_zero]

/-! ### 3.4 Stabilizers of `subplaneHPrime`: pointwise dim 3 (`so(2,1)`), setwise dim 6, restriction image dim 3 (`so(2,1)`) -/

theorem mem_pointwiseStabilizer_subplaneHPrime_iff (D : Der) :
    D ∈ pointwiseStabilizer subplaneHPrime ↔
      let p := canonicalParameterLinearEquiv.symm D
      p 0 = 0 ∧ p 1 = 0 ∧ p 2 = 0 ∧ p 3 = 0 ∧ p 4 = 0 ∧ p 5 = 0 ∧
      p 6 = -p 13 ∧ p 8 = 0 ∧ p 9 = 0 ∧ p 10 = 0 ∧ p 11 = 0 := by
  let p := canonicalParameterLinearEquiv.symm D
  rw [mem_pointwiseStabilizer_iff]
  constructor
  { intro hD
    have hE : parameterAction p (E11 - E22) = 0 := by
      dsimp only [p]
      have hE1 : D.1 imE11SubE22.1 = 0 := hD _ (subplaneHPrimeBasisVec 1).2
      rw [← imE11SubE22_canonicalVector, ← canonicalVectorEquiv_der_apply,
        hE1, canonicalVectorEquiv_zero]
      rfl
    have hU : parameterAction p (U 0) = 0 := by
      dsimp only [p]
      rw [← imU_canonicalVector 0, ← canonicalVectorEquiv_der_apply,
        hD _ (Submodule.subset_span (by simp [subplaneHPrime])), canonicalVectorEquiv_zero]
      rfl
    have hV : parameterAction p (V 0) = 0 := by
      dsimp only [p]
      rw [← imV_canonicalVector 0, ← canonicalVectorEquiv_der_apply,
        hD _ (Submodule.subset_span (by simp [subplaneHPrime])), canonicalVectorEquiv_zero]
      rfl
    have e_v0 := congrArg (fun Z : VZ => Z.v 0) hE
    have e_v1 := congrArg (fun Z : VZ => Z.v 1) hE
    have e_v2 := congrArg (fun Z : VZ => Z.v 2) hE
    have e_w0 := congrArg (fun Z : VZ => Z.w 0) hE
    have e_w1 := congrArg (fun Z : VZ => Z.w 1) hE
    have e_w2 := congrArg (fun Z : VZ => Z.w 2) hE
    have u_v0 := congrArg (fun Z : VZ => Z.v 0) hU
    have u_v1 := congrArg (fun Z : VZ => Z.v 1) hU
    have u_v2 := congrArg (fun Z : VZ => Z.v 2) hU
    have u_a := congrArg (fun Z : VZ => Z.a) hU
    have v_v0 := congrArg (fun Z : VZ => Z.v 0) hV
    have v_w1 := congrArg (fun Z : VZ => Z.w 1) hV
    have v_w2 := congrArg (fun Z : VZ => Z.w 2) hV
    have v_a := congrArg (fun Z : VZ => Z.a) hV
    simp [p, parameterAction, vz_sub_a, vz_sub_b, vz_sub_v, vz_sub_w, E11, E22, U, V, Pi.single_apply,
      InfoGeometry.Algebra.ZornVec3.basis,
      InfoGeometry.Algebra.ZornVectorMatrix.zero_a,
      InfoGeometry.Algebra.ZornVectorMatrix.zero_v, InfoGeometry.Algebra.ZornVectorMatrix.zero_w] at e_v0 e_v1 e_v2 e_w0 e_w1 e_w2 u_v0 u_v1 u_v2 u_a v_v0 v_w1 v_w2 v_a
    try dsimp only [p]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> try linarith
  }
  { rintro ⟨h0, h1, h2, h3, h4, h5, h6, h8, h9, h10, h11⟩ w hw
    try dsimp only [p] at h0 h1 h2 h3 h4 h5 h6 h8 h9 h10 h11
    rcases (mem_subplaneHPrime_iff w).mp hw with ⟨hx1, hx2, hy1, hy2⟩
    have hwb : w.1.b = -w.1.a := by
      have ht : realZornTrace w.1 = 0 := (mem_imaginary_iff w.1).mp w.2
      change w.1.a + w.1.b = 0 at ht
      linarith
    apply canonicalVectorEquiv.injective
    rw [canonicalVectorEquiv_der_apply, canonicalVectorEquiv_zero]
    have hwv : canonicalVectorEquiv w.1 =
        { a := w.1.a, v := ![w.1.x 0, 0, 0], w := ![w.1.y 0, 0, 0], b := -w.1.a } := by
      refine vz_ext rfl ?_ ?_ hwb
      · funext i; fin_cases i <;> simp [canonicalVectorEquiv, hx1, hx2]
      · funext i; fin_cases i <;> simp [canonicalVectorEquiv, hy1, hy2]
    rw [hwv]
    refine vz_ext ?_ ?_ ?_ ?_
    all_goals
      first
      | (funext i; fin_cases i <;>
          (simp [parameterAction, h0, h1, h2, h3, h4, h5, h6, h8, h9, h10, h11]; try ring))
      | (simp [parameterAction, h0, h10]; try ring)
  }

private def ptStabHPrimeCoordEquiv : (Fin 3 → ℝ) ≃ₗ[ℝ] pointwiseStabilizer subplaneHPrime where
  toFun c :=
    ⟨canonicalParameterLinearEquiv
      ![0, 0, 0, 0, 0, 0, -c 2, c 0, 0, 0, 0, 0, c 1, c 2], by
      rw [mem_pointwiseStabilizer_subplaneHPrime_iff, LinearEquiv.symm_apply_apply]
      simp⟩
  invFun D :=
    let p := canonicalParameterLinearEquiv.symm D.1
    ![p 7, p 12, p 13]
  left_inv c := by funext i; fin_cases i <;> simp
  right_inv D := by
    apply Subtype.ext
    apply canonicalParameterLinearEquiv.symm.injective
    rw [LinearEquiv.symm_apply_apply]
    have h := (mem_pointwiseStabilizer_subplaneHPrime_iff D.1).mp D.2
    funext j; fin_cases j <;>
      simp [h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2.1, h.2.2.2.2.2.2.1,
        h.2.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.2.2.2]
  map_add' c₁ c₂ := by
    apply Subtype.ext
    change canonicalParameterLinearEquiv _ = canonicalParameterLinearEquiv _ + canonicalParameterLinearEquiv _
    rw [← map_add]; congr 1
    funext j; fin_cases j <;> simp <;> ring
  map_smul' r c := by
    apply Subtype.ext
    change canonicalParameterLinearEquiv _ = r • canonicalParameterLinearEquiv _
    rw [← map_smul]; congr 1
    funext j; fin_cases j <;> simp

theorem pointwiseStabilizer_subplaneHPrime_finrank :
    Module.finrank ℝ (pointwiseStabilizer subplaneHPrime) = 3 := by
  rw [← ptStabHPrimeCoordEquiv.finrank_eq]
  simp

private def ptStabHPrimeScaleEquiv : (Fin 3 → ℝ) ≃ₗ[ℝ] (Fin 3 → ℝ) where
  toFun c := ![c 0 - c 1, c 0 + c 1, -2 * c 2]
  invFun d := ![(d 0 + d 1) / 2, (d 1 - d 0) / 2, -d 2 / 2]
  left_inv c := by funext i; fin_cases i <;> simp <;> ring
  right_inv d := by funext i; fin_cases i <;> simp <;> ring
  map_add' a b := by funext i; fin_cases i <;> simp <;> ring
  map_smul' r a := by funext i; fin_cases i <;> simp <;> ring

/-- Explicit Lie algebra isomorphism `pointwiseStabilizer subplaneHPrime ≃ₗ⁅ℝ⁆ SO21`. -/
def pointwiseStabilizerSubplaneHPrimeLieEquivSO21 :
    pointwiseStabilizer subplaneHPrime ≃ₗ⁅ℝ⁆ SO21 where
  __ := ptStabHPrimeCoordEquiv.symm.trans (ptStabHPrimeScaleEquiv.trans so21CoordEquiv)
  map_lie' {D E} := by
    apply Subtype.ext
    let p := canonicalParameterLinearEquiv.symm D.1
    let q := canonicalParameterLinearEquiv.symm E.1
    have hD := (mem_pointwiseStabilizer_subplaneHPrime_iff D.1).mp D.2
    have hE := (mem_pointwiseStabilizer_subplaneHPrime_iff E.1).mp E.2
    have hp : D.1 = canonicalParameterLinearEquiv p :=
      (canonicalParameterLinearEquiv.apply_symm_apply D.1).symm
    have hq : E.1 = canonicalParameterLinearEquiv q :=
      (canonicalParameterLinearEquiv.apply_symm_apply E.1).symm
    have hbr7 : (canonicalParameterLinearEquiv.symm ⁅D.1, E.1⁆) 7 =
        2 * (p 7 * q 13 - p 13 * q 7) := by
      change (canonicalParameterLinearEquiv.symm ⁅D.1, E.1⁆) 7 = _
      rw [hp, hq, parameterLinearEquiv_bracket_coord]
      simp [p, q, derivationParameters, Derivation.bracket_apply, parameterDerivation,
        parameterAction, InfoGeometry.Algebra.ZornVectorMatrix.sub,
        InfoGeometry.Algebra.ZornVectorMatrix.neg, V, basis,
        hD.1, hD.2.1, hD.2.2.1, hD.2.2.2.1, hD.2.2.2.2.1, hD.2.2.2.2.2.1, hD.2.2.2.2.2.2.1,
        hD.2.2.2.2.2.2.2.1, hD.2.2.2.2.2.2.2.2.1, hD.2.2.2.2.2.2.2.2.2.1, hD.2.2.2.2.2.2.2.2.2.2,
        hE.1, hE.2.1, hE.2.2.1, hE.2.2.2.1, hE.2.2.2.2.1, hE.2.2.2.2.2.1, hE.2.2.2.2.2.2.1,
        hE.2.2.2.2.2.2.2.1, hE.2.2.2.2.2.2.2.2.1, hE.2.2.2.2.2.2.2.2.2.1, hE.2.2.2.2.2.2.2.2.2.2]
      ring
    have hbr12 : (canonicalParameterLinearEquiv.symm ⁅D.1, E.1⁆) 12 =
        -2 * (p 12 * q 13 - p 13 * q 12) := by
      change (canonicalParameterLinearEquiv.symm ⁅D.1, E.1⁆) 12 = _
      rw [hp, hq, parameterLinearEquiv_bracket_coord]
      simp [p, q, derivationParameters, Derivation.bracket_apply, parameterDerivation,
        parameterAction, InfoGeometry.Algebra.ZornVectorMatrix.sub,
        InfoGeometry.Algebra.ZornVectorMatrix.neg, V, basis,
        hD.1, hD.2.1, hD.2.2.1, hD.2.2.2.1, hD.2.2.2.2.1, hD.2.2.2.2.2.1, hD.2.2.2.2.2.2.1,
        hD.2.2.2.2.2.2.2.1, hD.2.2.2.2.2.2.2.2.1, hD.2.2.2.2.2.2.2.2.2.1, hD.2.2.2.2.2.2.2.2.2.2,
        hE.1, hE.2.1, hE.2.2.1, hE.2.2.2.1, hE.2.2.2.2.1, hE.2.2.2.2.2.1, hE.2.2.2.2.2.2.1,
        hE.2.2.2.2.2.2.2.1, hE.2.2.2.2.2.2.2.2.1, hE.2.2.2.2.2.2.2.2.2.1, hE.2.2.2.2.2.2.2.2.2.2]
      ring
    have hbr13 : (canonicalParameterLinearEquiv.symm ⁅D.1, E.1⁆) 13 =
        -(p 7 * q 12 - p 12 * q 7) := by
      change (canonicalParameterLinearEquiv.symm ⁅D.1, E.1⁆) 13 = _
      rw [hp, hq, parameterLinearEquiv_bracket_coord]
      simp [p, q, derivationParameters, Derivation.bracket_apply, parameterDerivation,
        parameterAction, InfoGeometry.Algebra.ZornVectorMatrix.sub,
        InfoGeometry.Algebra.ZornVectorMatrix.neg, V, basis,
        hD.1, hD.2.1, hD.2.2.1, hD.2.2.2.1, hD.2.2.2.2.1, hD.2.2.2.2.2.1, hD.2.2.2.2.2.2.1,
        hD.2.2.2.2.2.2.2.1, hD.2.2.2.2.2.2.2.2.1, hD.2.2.2.2.2.2.2.2.2.1, hD.2.2.2.2.2.2.2.2.2.2,
        hE.1, hE.2.1, hE.2.2.1, hE.2.2.2.1, hE.2.2.2.2.1, hE.2.2.2.2.2.1, hE.2.2.2.2.2.2.1,
        hE.2.2.2.2.2.2.2.1, hE.2.2.2.2.2.2.2.2.1, hE.2.2.2.2.2.2.2.2.2.1, hE.2.2.2.2.2.2.2.2.2.2]
      ring
    change (so21CoordEquiv (ptStabHPrimeScaleEquiv (ptStabHPrimeCoordEquiv.symm ⁅D, E⁆))).1 =
      (⁅so21CoordEquiv (ptStabHPrimeScaleEquiv (ptStabHPrimeCoordEquiv.symm D)),
        so21CoordEquiv (ptStabHPrimeScaleEquiv (ptStabHPrimeCoordEquiv.symm E))⁆ : SO21).1
    ext i j
    fin_cases i <;> fin_cases j <;>
      (try simp [ptStabHPrimeCoordEquiv, ptStabHPrimeScaleEquiv, so21CoordEquiv,
        LieSubalgebra.coe_bracket, LieRing.of_associative_ring_bracket, Matrix.sub_apply,
        Matrix.mul_apply, Fin.sum_univ_three, hbr7, hbr12, hbr13, p, q,
        InfoGeometry.Canonical.Barbaresco2020Souriau.so21J,
        InfoGeometry.Canonical.Barbaresco2020Souriau.so21Kx,
        InfoGeometry.Canonical.Barbaresco2020Souriau.so21Ky]) <;>
      ring

theorem mem_setwiseStabilizer_subplaneHPrime_iff (D : Der) :
    D ∈ setwiseStabilizer subplaneHPrime ↔
      let p := canonicalParameterLinearEquiv.symm D
      p 1 = 0 ∧ p 2 = 0 ∧ p 3 = 0 ∧ p 4 = 0 ∧ p 5 = 0 ∧ p 8 = 0 ∧ p 9 = 0 ∧ p 11 = 0 := by
  let p := canonicalParameterLinearEquiv.symm D
  rw [mem_setwiseStabilizer_iff]
  constructor
  { intro hD
    rcases hD _ (subplaneHPrimeBasisVec 1).2 with ⟨wE, hwE, hwEeq⟩
    rcases hD (imU 0) (Submodule.subset_span (by simp [subplaneHPrime])) with ⟨wU, hwU, hwUeq⟩
    rcases hD (imV 0) (Submodule.subset_span (by simp [subplaneHPrime])) with ⟨wV, hwV, hwVeq⟩
    rcases (mem_subplaneHPrime_iff wE).mp hwE with ⟨hEx1, hEx2, hEy1, hEy2⟩
    rcases (mem_subplaneHPrime_iff wU).mp hwU with ⟨hUx1, hUx2, hUy1, hUy2⟩
    rcases (mem_subplaneHPrime_iff wV).mp hwV with ⟨hVx1, hVx2, hVy1, hVy2⟩
    have actE : canonicalVectorEquiv wE.1 = parameterAction p (E11 - E22) := by
      dsimp only [p]
      have hwEeq' : D.1 imE11SubE22.1 = wE.1 := hwEeq
      rw [← hwEeq', canonicalVectorEquiv_der_apply, imE11SubE22_canonicalVector]
    have actU : canonicalVectorEquiv wU.1 = parameterAction p (U 0) := by
      dsimp only [p]
      rw [← hwUeq, canonicalVectorEquiv_der_apply, imU_canonicalVector]
    have actV : canonicalVectorEquiv wV.1 = parameterAction p (V 0) := by
      dsimp only [p]
      rw [← hwVeq, canonicalVectorEquiv_der_apply, imV_canonicalVector]
    have e_v1 := congrArg (fun Z : VZ => Z.v 1) actE
    have e_v2 := congrArg (fun Z : VZ => Z.v 2) actE
    have e_w1 := congrArg (fun Z : VZ => Z.w 1) actE
    have e_w2 := congrArg (fun Z : VZ => Z.w 2) actE
    have u_v1 := congrArg (fun Z : VZ => Z.v 1) actU
    have u_v2 := congrArg (fun Z : VZ => Z.v 2) actU
    have u_w1 := congrArg (fun Z : VZ => Z.w 1) actU
    have u_w2 := congrArg (fun Z : VZ => Z.w 2) actU
    have v_v1 := congrArg (fun Z : VZ => Z.v 1) actV
    have v_v2 := congrArg (fun Z : VZ => Z.v 2) actV
    have v_w1 := congrArg (fun Z : VZ => Z.w 1) actV
    have v_w2 := congrArg (fun Z : VZ => Z.w 2) actV
    simp [p, canonicalVectorEquiv_apply, parameterAction, vz_sub_a, vz_sub_b, E11, E22,
      U, V, Pi.single_apply, InfoGeometry.Algebra.ZornVec3.basis,
      hEx1, hEx2, hEy1, hEy2, hUx1, hUx2, hUy1, hUy2, hVx1, hVx2, hVy1, hVy2] at e_v1 e_v2 e_w1 e_w2 u_v1 u_v2 u_w1 u_w2 v_v1 v_v2 v_w1 v_w2
    try dsimp only [p]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> try linarith
  }
  { rintro ⟨h1, h2, h3, h4, h5, h8, h9, h11⟩ w hw
    try dsimp only [p] at h1 h2 h3 h4 h5 h8 h9 h11
    rcases (mem_subplaneHPrime_iff w).mp hw with ⟨hx1, hx2, hy1, hy2⟩
    have hwb : w.1.b = -w.1.a := by
      have ht : realZornTrace w.1 = 0 := (mem_imaginary_iff w.1).mp w.2
      change w.1.a + w.1.b = 0 at ht
      linarith
    refine ⟨⟨D.1 w.1, der_apply_mem_imaginary D w.1⟩, ?_, rfl⟩
    rw [mem_subplaneHPrime_iff]
    have hact := canonicalVectorEquiv_der_apply D w.1
    change canonicalVectorEquiv (D.1 w.1) = parameterAction p (canonicalVectorEquiv w.1) at hact
    have cx1 := congrArg (fun Z : VZ => Z.v 1) hact
    have cx2 := congrArg (fun Z : VZ => Z.v 2) hact
    have cy1 := congrArg (fun Z : VZ => Z.w 1) hact
    have cy2 := congrArg (fun Z : VZ => Z.w 2) hact
    simp [p, canonicalVectorEquiv_apply, parameterAction, U, V, Pi.single_apply,
      hx1, hx2, hy1, hy2, hwb, h1, h2, h3, h4, h5, h8, h9, h11] at cx1 cx2 cy1 cy2
    refine ⟨by linarith, by linarith, by linarith, by linarith⟩
  }

private def setStabHPrimeCoordEquiv : (Fin 6 → ℝ) ≃ₗ[ℝ] setwiseStabilizer subplaneHPrime where
  toFun c :=
    ⟨canonicalParameterLinearEquiv
      ![c 0, 0, 0, 0, 0, 0, c 1, c 2, 0, 0, c 3, 0, c 4, c 5], by
      rw [mem_setwiseStabilizer_subplaneHPrime_iff, LinearEquiv.symm_apply_apply]
      simp⟩
  invFun D :=
    let p := canonicalParameterLinearEquiv.symm D.1
    ![p 0, p 6, p 7, p 10, p 12, p 13]
  left_inv c := by funext i; fin_cases i <;> simp
  right_inv D := by
    apply Subtype.ext
    apply canonicalParameterLinearEquiv.symm.injective
    rw [LinearEquiv.symm_apply_apply]
    have h := (mem_setwiseStabilizer_subplaneHPrime_iff D.1).mp D.2
    funext j; fin_cases j <;>
      simp [h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2.1, h.2.2.2.2.2.2.1,
        h.2.2.2.2.2.2.2]
  map_add' c₁ c₂ := by
    apply Subtype.ext
    change canonicalParameterLinearEquiv _ = canonicalParameterLinearEquiv _ + canonicalParameterLinearEquiv _
    rw [← map_add]; congr 1
    funext j; fin_cases j <;> simp <;> ring
  map_smul' r c := by
    apply Subtype.ext
    change canonicalParameterLinearEquiv _ = r • canonicalParameterLinearEquiv _
    rw [← map_smul]; congr 1
    funext j; fin_cases j <;> simp

theorem setwiseStabilizer_subplaneHPrime_finrank :
    Module.finrank ℝ (setwiseStabilizer subplaneHPrime) = 6 := by
  rw [← setStabHPrimeCoordEquiv.finrank_eq]
  simp

private def endHPrimeToMat3 : Module.End ℝ subplaneHPrime ≃ₗ⁅ℝ⁆ Matrix (Fin 3) (Fin 3) ℝ where
  __ := (LinearMap.toMatrixAlgEquiv subplaneHPrimeBasis).toLinearEquiv
  map_lie' {x y} := algEquiv_lie_map (LinearMap.toMatrixAlgEquiv subplaneHPrimeBasis) x y

private theorem endHPrimeToMat3_restrict (D : setwiseStabilizer subplaneHPrime) :
    let p := canonicalParameterLinearEquiv.symm D.1
    endHPrimeToMat3 (restrictToSubplane subplaneHPrime D) =
      (p 10 - p 0) • InfoGeometry.Canonical.Barbaresco2020Souriau.so21J +
      (p 0 + p 10) • InfoGeometry.Canonical.Barbaresco2020Souriau.so21Kx +
      (p 6 + p 13) • InfoGeometry.Canonical.Barbaresco2020Souriau.so21Ky := by
  have hD := (mem_setwiseStabilizer_subplaneHPrime_iff D.1).mp D.2
  dsimp at hD
  let p := canonicalParameterLinearEquiv.symm D.1
  let M : Matrix (Fin 3) (Fin 3) ℝ :=
    (p 10 - p 0) • InfoGeometry.Canonical.Barbaresco2020Souriau.so21J +
    (p 0 + p 10) • InfoGeometry.Canonical.Barbaresco2020Souriau.so21Kx +
    (p 6 + p 13) • InfoGeometry.Canonical.Barbaresco2020Souriau.so21Ky
  have hcol (j : Fin 3) :
      restrictToSubplane subplaneHPrime D (subplaneHPrimeBasis j) =
        M 0 j • subplaneHPrimeBasis 0 + M 1 j • subplaneHPrimeBasis 1 + M 2 j • subplaneHPrimeBasis 2 := by
    apply Subtype.ext; apply Subtype.ext; apply canonicalVectorEquiv.injective
    rw [restrictToSubplane_apply_val, canonicalVectorEquiv_der_apply]
    simp only [map_add, map_smul, subplaneHPrimeBasis_apply, canonicalVectorEquiv_add,
      canonicalVectorEquiv_smul]
    fin_cases j <;> refine vz_ext ?_ ?_ ?_ ?_
    all_goals
      first
      | (funext i; fin_cases i <;>
          simp [M, InfoGeometry.Canonical.Barbaresco2020Souriau.so21J,
            InfoGeometry.Canonical.Barbaresco2020Souriau.so21Kx,
            InfoGeometry.Canonical.Barbaresco2020Souriau.so21Ky,
            subplaneHPrimeBasisVec, parameterAction, imU, imV, imE11SubE22,
            peircePlus, peirceMinus, chiralUpperBasis, chiralLowerBasis, Pi.single_apply,
            hD.1, hD.2.1, hD.2.2.1, hD.2.2.2.1, hD.2.2.2.2.1, hD.2.2.2.2.2.1,
            hD.2.2.2.2.2.2.1, hD.2.2.2.2.2.2.2] <;> ring)
      | (simp [M, InfoGeometry.Canonical.Barbaresco2020Souriau.so21J,
          InfoGeometry.Canonical.Barbaresco2020Souriau.so21Kx,
          InfoGeometry.Canonical.Barbaresco2020Souriau.so21Ky,
          subplaneHPrimeBasisVec, parameterAction, imU, imV, imE11SubE22,
          peircePlus, peirceMinus, chiralUpperBasis, chiralLowerBasis, Pi.single_apply,
          hD.1, hD.2.1, hD.2.2.1, hD.2.2.2.1, hD.2.2.2.2.1, hD.2.2.2.2.2.1,
          hD.2.2.2.2.2.2.1, hD.2.2.2.2.2.2.2] <;> ring)
  ext i j
  change LinearMap.toMatrixAlgEquiv subplaneHPrimeBasis (restrictToSubplane subplaneHPrime D) i j = M i j
  rw [LinearMap.toMatrixAlgEquiv_apply, hcol j]
  simp only [map_add, map_smul, Module.Basis.repr_self, Finsupp.coe_add, Finsupp.coe_smul,
    Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finsupp.single_apply]
  try dsimp only [p]
  fin_cases i <;> fin_cases j <;> simp

/-- Explicit Lie algebra isomorphism `(restrictToSubplane subplaneHPrime).range ≃ₗ⁅ℝ⁆ SO21`. -/
def restrictToSubplaneSubplaneHPrimeRangeLieEquivSO21 :
    (restrictToSubplane subplaneHPrime).range ≃ₗ⁅ℝ⁆ SO21 where
  toFun T := ⟨endHPrimeToMat3 T.1, by
    rcases T.2 with ⟨D, hD_eq⟩
    rw [← hD_eq]
    change endHPrimeToMat3 (restrictToSubplane subplaneHPrime D) ∈ SO21
    rw [endHPrimeToMat3_restrict D]
    exact SO21.add_mem (SO21.add_mem (SO21.smul_mem _ so21L0.2) (SO21.smul_mem _ so21K1.2))
      (SO21.smul_mem _ so21K2.2)⟩
  invFun A :=
    let D : setwiseStabilizer subplaneHPrime :=
      setStabHPrimeCoordEquiv ![(A.1 0 1 - A.1 2 1) / 2, A.1 0 2, 0, (A.1 0 1 + A.1 2 1) / 2, 0, 0]
    ⟨restrictToSubplane subplaneHPrime D, LieHom.mem_range_self _ D⟩
  left_inv T := by
    apply Subtype.ext
    rcases T.2 with ⟨D, hD_eq⟩
    have hT : T.1 = restrictToSubplane subplaneHPrime D := hD_eq.symm
    apply endHPrimeToMat3.injective
    dsimp only [LieEquiv.coe_toLieHom]
    rw [hT]
    have hc : canonicalParameterLinearEquiv.symm
        (setStabHPrimeCoordEquiv ![
          ((endHPrimeToMat3 (restrictToSubplane subplaneHPrime D)) 0 1 -
            (endHPrimeToMat3 (restrictToSubplane subplaneHPrime D)) 2 1) / 2,
          (endHPrimeToMat3 (restrictToSubplane subplaneHPrime D)) 0 2, 0,
          ((endHPrimeToMat3 (restrictToSubplane subplaneHPrime D)) 0 1 +
            (endHPrimeToMat3 (restrictToSubplane subplaneHPrime D)) 2 1) / 2, 0, 0]).1 =
        ![((endHPrimeToMat3 (restrictToSubplane subplaneHPrime D)) 0 1 -
            (endHPrimeToMat3 (restrictToSubplane subplaneHPrime D)) 2 1) / 2,
          0, 0, 0, 0, 0,
          (endHPrimeToMat3 (restrictToSubplane subplaneHPrime D)) 0 2, 0, 0, 0,
          ((endHPrimeToMat3 (restrictToSubplane subplaneHPrime D)) 0 1 +
            (endHPrimeToMat3 (restrictToSubplane subplaneHPrime D)) 2 1) / 2,
          0, 0, 0] := by
      simp [setStabHPrimeCoordEquiv, LinearEquiv.symm_apply_apply]
    rw [endHPrimeToMat3_restrict, endHPrimeToMat3_restrict]
    rw [endHPrimeToMat3_restrict D] at hc
    rw [hc]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [InfoGeometry.Canonical.Barbaresco2020Souriau.so21J,
        InfoGeometry.Canonical.Barbaresco2020Souriau.so21Kx,
        InfoGeometry.Canonical.Barbaresco2020Souriau.so21Ky] <;>
      ring
  right_inv A := by
    apply Subtype.ext
    have hA := (mem_SO21_iff A.1).mp A.2
    have h00 := congrArg (fun M : Matrix (Fin 3) (Fin 3) ℝ => M 0 0) hA
    have h11 := congrArg (fun M : Matrix (Fin 3) (Fin 3) ℝ => M 1 1) hA
    have h22 := congrArg (fun M : Matrix (Fin 3) (Fin 3) ℝ => M 2 2) hA
    have h10 := congrArg (fun M : Matrix (Fin 3) (Fin 3) ℝ => M 1 0) hA
    have h20 := congrArg (fun M : Matrix (Fin 3) (Fin 3) ℝ => M 2 0) hA
    have h12 := congrArg (fun M : Matrix (Fin 3) (Fin 3) ℝ => M 1 2) hA
    simp [InfoGeometry.Canonical.Barbaresco2020Souriau.eta21, Matrix.mul_apply,
      Matrix.vecMul, dotProduct, Fin.sum_univ_three] at h00 h11 h22 h10 h20 h12
    change endHPrimeToMat3 (restrictToSubplane subplaneHPrime
      (setStabHPrimeCoordEquiv
        ![(A.1 0 1 - A.1 2 1) / 2, A.1 0 2, 0, (A.1 0 1 + A.1 2 1) / 2, 0, 0])) = A.1
    rw [endHPrimeToMat3_restrict]
    have hc : canonicalParameterLinearEquiv.symm
        (setStabHPrimeCoordEquiv
          ![(A.1 0 1 - A.1 2 1) / 2, A.1 0 2, 0, (A.1 0 1 + A.1 2 1) / 2, 0, 0]).1 =
        ![(A.1 0 1 - A.1 2 1) / 2, 0, 0, 0, 0, 0, A.1 0 2, 0, 0, 0,
          (A.1 0 1 + A.1 2 1) / 2, 0, 0, 0] := by
      simp [setStabHPrimeCoordEquiv, LinearEquiv.symm_apply_apply]
    rw [hc]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [InfoGeometry.Canonical.Barbaresco2020Souriau.so21J,
        InfoGeometry.Canonical.Barbaresco2020Souriau.so21Kx,
        InfoGeometry.Canonical.Barbaresco2020Souriau.so21Ky] <;>
      linarith
  map_add' T₁ T₂ := by apply Subtype.ext; exact map_add endHPrimeToMat3 T₁.1 T₂.1
  map_smul' r T := by apply Subtype.ext; exact map_smul endHPrimeToMat3 r T.1
  map_lie' {T₁ T₂} := by apply Subtype.ext; exact endHPrimeToMat3.map_lie T₁.1 T₂.1

theorem restrictToSubplane_subplaneHPrime_range_finrank :
    Module.finrank ℝ (restrictToSubplane subplaneHPrime).range = 3 := by
  rw [restrictToSubplaneSubplaneHPrimeRangeLieEquivSO21.toLinearEquiv.finrank_eq, SO21_finrank]

theorem restrictToSubplane_subplaneHPrime_linearRange_finrank :
    Module.finrank ℝ
        (LinearMap.range (restrictToSubplane subplaneHPrime :
          setwiseStabilizer subplaneHPrime →ₗ[ℝ] Module.End ℝ subplaneHPrime)) = 3 :=
  restrictToSubplane_subplaneHPrime_range_finrank

/-! ## Section 4: Paradox-Resolution Inclusion and Two-Vector Reduction Theorems -/

theorem pointwiseStabilizer_subplaneH_le_vecStabilizer :
    pointwiseStabilizer subplaneH ≤ vecStabilizer (imU 0 - imV 0) :=
  fun _ hD => hD _ (subplaneHBasisVec 0).2

theorem pointwiseStabilizer_subplaneHPrime_le_vecStabilizer :
    pointwiseStabilizer subplaneHPrime ≤ vecStabilizer imE11SubE22 :=
  fun _ hD => hD _ (subplaneHPrimeBasisVec 1).2

theorem pointwiseStabilizer_subplaneHNull_le_vecStabilizer_u0SubV0 :
    pointwiseStabilizer subplaneHNull ≤ vecStabilizer (imU 0 - imV 0) :=
  fun _ hD => hD _ (subplaneHNullBasisVec 2).2

theorem pointwiseStabilizer_subplaneHNull_le_rayStabilizer_u1 :
    pointwiseStabilizer subplaneHNull ≤ rayStabilizer (imU 1) :=
  fun _ hD => ⟨0, by rw [zero_smul]; exact hD _ (subplaneHNullBasisVec 0).2⟩

/-- Two-vector reduction for `H`: fixing two orthogonal unit vectors `U 0 - V 0` and `U 1 - V 1`
in `subplaneH` already fixes `U 2 - V 2 = -(U 0 - V 0) × (U 1 - V 1)`, cutting `SU(2,1)` (dim 8)
down to `SO(3)` (dim 3). -/
theorem pointwiseStabilizer_subplaneH_eq_inf :
    pointwiseStabilizer subplaneH =
      vecStabilizer (imU 0 - imV 0) ⊓ vecStabilizer (imU 1 - imV 1) := by
  apply le_antisymm
  · exact le_inf
      (fun _ hD => hD _ (subplaneHBasisVec 0).2)
      (fun _ hD => hD _ (subplaneHBasisVec 1).2)
  · intro D ⟨h0, h1⟩
    have h0' : D.1 (imU 0 - imV 0).1 = 0 := h0
    have h1' : D.1 (imU 1 - imV 1).1 = 0 := h1
    have hprod : (imU 0 - imV 0).1 * (imU 1 - imV 1).1 = -(imU 2 - imV 2).1 := by
      apply ZornMatrix.ext <;>
        simp [imU, imV, chiralUpperBasis, chiralLowerBasis, ZornMatrix.mul_def, ZornMatrix.mul,
          ZornMatrix.dot, ZornMatrix.cross, Pi.single_apply]
      · funext i; fin_cases i <;> simp
      · funext i; fin_cases i <;> simp
    have h2' : D.1 (imU 2 - imV 2).1 = 0 := by
      have hleib := D.2 (imU 0 - imV 0).1 (imU 1 - imV 1).1
      rw [hprod, h0', h1', zero_mul, mul_zero, add_zero, map_neg, neg_eq_zero] at hleib
      exact hleib
    intro w hw
    have hw_span : w ∈ Submodule.span ℝ ({imU 0 - imV 0, imU 1 - imV 1, imU 2 - imV 2} : Set Imaginary) := hw
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hw_span
    · intro y hy
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hy
      rcases hy with rfl | rfl | rfl
      · exact h0'
      · exact h1'
      · exact h2'
    · exact D.1.map_zero
    · intro u v _ _ hu hv
      change D.1 (u.1 + v.1) = 0
      rw [D.1.map_add, hu, hv, add_zero]
    · intro r u _ hu
      change D.1 (r • u.1) = 0
      rw [D.1.map_smul, hu, smul_zero]

/-- Two-vector reduction for `H'`: fixing `E11 - E22` and `U 0 - V 0` cuts `SL(3, ℝ)` (dim 8)
down to `SO(2,1)` (dim 3). -/
theorem pointwiseStabilizer_subplaneHPrime_eq_inf :
    pointwiseStabilizer subplaneHPrime =
      vecStabilizer imE11SubE22 ⊓ vecStabilizer (imU 0 - imV 0) := by
  apply le_antisymm
  · exact le_inf
      (fun _ hD => hD _ (subplaneHPrimeBasisVec 1).2)
      (fun _ hD => hD _ (subplaneHPrimeBasisVec 0).2)
  · intro D ⟨hE, hUV⟩
    have hE' : D.1 imE11SubE22.1 = 0 := hE
    have hUV' : D.1 (imU 0 - imV 0).1 = 0 := hUV
    have hprod : imE11SubE22.1 * (imU 0 - imV 0).1 = (imU 0 + imV 0).1 := by
      apply ZornMatrix.ext <;>
        simp [imE11SubE22, peircePlus, peirceMinus, imU, imV, chiralUpperBasis, chiralLowerBasis,
          ZornMatrix.mul_def, ZornMatrix.mul, ZornMatrix.dot, ZornMatrix.cross, Pi.single_apply]
      · funext i; fin_cases i <;> simp
      · funext i; fin_cases i <;> simp
    have hadd' : D.1 (imU 0 + imV 0).1 = 0 := by
      have hleib := D.2 imE11SubE22.1 (imU 0 - imV 0).1
      rw [hprod, hE', hUV', zero_mul, mul_zero, add_zero] at hleib
      exact hleib
    have hU : D.1 (imU 0).1 = 0 := by
      have h2 : (2 : ℝ) • D.1 (imU 0).1 = 0 := by
        rw [two_smul]
        have hsum : (imU 0 + imV 0).1 + (imU 0 - imV 0).1 = (imU 0).1 + (imU 0).1 := by
          apply ZornMatrix.ext <;> simp [imU, imV] <;> ring
        rw [← D.1.map_add, ← hsum, D.1.map_add, hadd', hUV', add_zero]
      exact (smul_eq_zero.mp h2).resolve_left (by norm_num)
    have hV : D.1 (imV 0).1 = 0 := by
      have : (imV 0).1 = (imU 0 + imV 0).1 - (imU 0).1 := by
        apply ZornMatrix.ext <;> simp [imU, imV] <;> ring
      rw [this, D.1.map_sub, hadd', hU, sub_zero]
    intro w hw
    have hw_span : w ∈ Submodule.span ℝ ({imE11SubE22, imU 0, imV 0} : Set Imaginary) := hw
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hw_span
    · intro y hy
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hy
      rcases hy with rfl | rfl | rfl
      · exact hE'
      · exact hU
      · exact hV
    · exact D.1.map_zero
    · intro u v _ _ hu hv
      change D.1 (u.1 + v.1) = 0
      rw [D.1.map_add, hu, hv, add_zero]
    · intro r u _ hu
      change D.1 (r • u.1) = 0
      rw [D.1.map_smul, hu, smul_zero]

/-- Contrast with `(E11 - E22, U 0)`: fixing `E11 - E22` and the null vector `U 0` only drops
`SL(3, ℝ)` from dimension `8` to dimension `5` (not `3`). -/
theorem mem_vecStabilizer_E11SubE22_inf_u0_iff (D : Der) :
    D ∈ vecStabilizer imE11SubE22 ⊓ vecStabilizer (imU 0) ↔
      let p := canonicalParameterLinearEquiv.symm D
      p 0 = 0 ∧ p 1 = 0 ∧ p 2 = 0 ∧ p 3 = 0 ∧ p 4 = 0 ∧
      p 6 = -p 13 ∧ p 8 = 0 ∧ p 9 = 0 ∧ p 10 = 0 := by
  rw [LieSubalgebra.mem_inf, mem_vecStabilizer_E11SubE22_iff, mem_vecStabilizer_u0_iff]
  constructor
  · rintro ⟨⟨h0, h3, h4, h8, h9, h10⟩, ⟨_, h1, h2, _, h6, _⟩⟩
    exact ⟨h0, h1, h2, h3, h4, h6, h8, h9, h10⟩
  · rintro ⟨h0, h1, h2, h3, h4, h6, h8, h9, h10⟩
    exact ⟨⟨h0, h3, h4, h8, h9, h10⟩, ⟨h0, h1, h2, h4, h6, h9⟩⟩

private def infE11U0CoordEquiv :
    (Fin 5 → ℝ) ≃ₗ[ℝ] (vecStabilizer imE11SubE22 ⊓ vecStabilizer (imU 0) : LieSubalgebra ℝ Der) where
  toFun c :=
    ⟨canonicalParameterLinearEquiv
      ![0, 0, 0, 0, 0, c 0, -c 4, c 1, 0, 0, 0, c 2, c 3, c 4], by
      rw [mem_vecStabilizer_E11SubE22_inf_u0_iff, LinearEquiv.symm_apply_apply]
      simp⟩
  invFun D :=
    let p := canonicalParameterLinearEquiv.symm D.1
    ![p 5, p 7, p 11, p 12, p 13]
  left_inv c := by funext i; fin_cases i <;> simp
  right_inv D := by
    apply Subtype.ext
    apply canonicalParameterLinearEquiv.symm.injective
    rw [LinearEquiv.symm_apply_apply]
    have h := (mem_vecStabilizer_E11SubE22_inf_u0_iff D.1).mp D.2
    funext j; fin_cases j <;>
      simp [h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2.1, h.2.2.2.2.2.2.1,
        h.2.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.2]
  map_add' c₁ c₂ := by
    apply Subtype.ext
    change canonicalParameterLinearEquiv _ = canonicalParameterLinearEquiv _ + canonicalParameterLinearEquiv _
    rw [← map_add]; congr 1
    funext j; fin_cases j <;> simp <;> ring
  map_smul' r c := by
    apply Subtype.ext
    change canonicalParameterLinearEquiv _ = r • canonicalParameterLinearEquiv _
    rw [← map_smul]; congr 1
    funext j; fin_cases j <;> simp

theorem vecStabilizer_E11SubE22_inf_u0_finrank :
    Module.finrank ℝ (vecStabilizer imE11SubE22 ⊓ vecStabilizer (imU 0) : LieSubalgebra ℝ Der) = 5 := by
  rw [← infE11U0CoordEquiv.finrank_eq]
  simp

/-- Two-vector reduction for `H_null`: fixing `U 0 - V 0` and `U 1` already forces fixing
`V 2 = (U 0 - V 0) * U 1`, cutting `SU(2,1)` (dim 8) / `rayStabilizer (U 1)` (dim 9) down to
the 3D Heisenberg algebra `pointwiseStabilizer subplaneHNull`. -/
theorem pointwiseStabilizer_subplaneHNull_eq_inf :
    pointwiseStabilizer subplaneHNull =
      vecStabilizer (imU 0 - imV 0) ⊓ vecStabilizer (imU 1) := by
  apply le_antisymm
  · exact le_inf
      (fun _ hD => hD _ (subplaneHNullBasisVec 2).2)
      (fun _ hD => hD _ (subplaneHNullBasisVec 0).2)
  · intro D ⟨h0, h1⟩
    have h0' : D.1 (imU 0 - imV 0).1 = 0 := h0
    have h1' : D.1 (imU 1).1 = 0 := h1
    have hprod : (imU 0 - imV 0).1 * (imU 1).1 = (imV 2).1 :=
      subplaneHNull_e2_multiplication.2.2.2.2.2.1
    have h2' : D.1 (imV 2).1 = 0 := by
      have hleib := D.2 (imU 0 - imV 0).1 (imU 1).1
      rw [hprod, h0', h1', zero_mul, mul_zero, add_zero] at hleib
      exact hleib
    intro w hw
    have hw_span : w ∈ Submodule.span ℝ ({imU 0 - imV 0, imU 1, imV 2} : Set Imaginary) := hw
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hw_span
    · intro y hy
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hy
      rcases hy with rfl | rfl | rfl
      · exact h0'
      · exact h1'
      · exact h2'
    · exact D.1.map_zero
    · intro u v _ _ hu hv
      change D.1 (u.1 + v.1) = 0
      rw [D.1.map_add, hu, hv, add_zero]
    · intro r u _ hu
      change D.1 (r • u.1) = 0
      rw [D.1.map_smul, hu, smul_zero]

end InfoGeometry.Lie.QuaternionicSubspaceOrbits

end noncomputable section

private theorem noncomm_witness_mat_2_Real :
    ∃ X Y : Matrix (Fin 2) (Fin 2) ℝ, X * Y ≠ Y * X := by
  let X : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun i j => if i = 0 ∧ j = 1 then 1 else 0
  let Y : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun i j => if i = 1 ∧ j = 0 then 1 else 0
  refine ⟨X, Y, ?_⟩
  intro h
  have h00 : (X * Y) 0 0 = (Y * X) 0 0 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℝ => M 0 0) h
  rw [Matrix.mul_apply, Matrix.mul_apply] at h00
  have h1 : (∑ k : Fin 2, X 0 k * Y k 0) = 1 := by
    rw [Finset.sum_eq_single (1 : Fin 2)]
    · simp [X, Y]
    · intro k _ hk; simp [X, Y, hk]
    · intro hmem; exact (hmem (Finset.mem_univ _)).elim
  have h0 : (∑ k : Fin 2, Y 0 k * X k 0) = 0 := by
    simp [X, Y]
  rw [h1, h0] at h00
  exact one_ne_zero h00

private theorem noncomm_witness_mat_3_Complex :
    ∃ X Y : Matrix (Fin 3) (Fin 3) ℂ, X * Y ≠ Y * X := by
  let X : Matrix (Fin 3) (Fin 3) ℂ := Matrix.of fun i j => if i = 0 ∧ j = 1 then 1 else 0
  let Y : Matrix (Fin 3) (Fin 3) ℂ := Matrix.of fun i j => if i = 1 ∧ j = 0 then 1 else 0
  refine ⟨X, Y, ?_⟩
  intro h
  have h00 : (X * Y) 0 0 = (Y * X) 0 0 := congrArg (fun M : Matrix (Fin 3) (Fin 3) ℂ => M 0 0) h
  rw [Matrix.mul_apply, Matrix.mul_apply] at h00
  have h1 : (∑ k : Fin 3, X 0 k * Y k 0) = 1 := by
    rw [Finset.sum_eq_single (1 : Fin 3)]
    · simp [X, Y]
    · intro k _ hk; simp [X, Y, hk]
    · intro hmem; exact (hmem (Finset.mem_univ _)).elim
  have h0 : (∑ k : Fin 3, Y 0 k * X k 0) = 0 := by
    simp [X, Y]
  rw [h1, h0] at h00
  exact one_ne_zero h00

private theorem noncomm_witness_mat_3_Real :
    ∃ X Y : Matrix (Fin 3) (Fin 3) ℝ, X * Y ≠ Y * X := by
  let X : Matrix (Fin 3) (Fin 3) ℝ := Matrix.of fun i j => if i = 0 ∧ j = 1 then 1 else 0
  let Y : Matrix (Fin 3) (Fin 3) ℝ := Matrix.of fun i j => if i = 1 ∧ j = 0 then 1 else 0
  refine ⟨X, Y, ?_⟩
  intro h
  have h00 : (X * Y) 0 0 = (Y * X) 0 0 := congrArg (fun M : Matrix (Fin 3) (Fin 3) ℝ => M 0 0) h
  rw [Matrix.mul_apply, Matrix.mul_apply] at h00
  have h1 : (∑ k : Fin 3, X 0 k * Y k 0) = 1 := by
    rw [Finset.sum_eq_single (1 : Fin 3)]
    · simp [X, Y]
    · intro k _ hk; simp [X, Y, hk]
    · intro hmem; exact (hmem (Finset.mem_univ _)).elim
  have h0 : (∑ k : Fin 3, Y 0 k * X k 0) = 0 := by
    simp [X, Y]
  rw [h1, h0] at h00
  exact one_ne_zero h00
