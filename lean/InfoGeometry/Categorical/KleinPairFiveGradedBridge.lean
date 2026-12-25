/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import Mathlib.CategoryTheory.Category.Basic
import Mathlib.CategoryTheory.Functor.Basic
import Mathlib.CategoryTheory.NatIso
import InfoGeometry.Core.SymmetricSpaces
import InfoGeometry.Categorical.FiveGradedSuperalgebraCategory
import InfoGeometry.Synthesis.FiveGradedTemplateIntegration
import InfoGeometry.Quantization.ParaKahlerSuperGrassmannianKilling
import InfoGeometry.Orthogonal.O55SubgroupsAndComplexObstruction
import InfoGeometry.Algebra.FiveGradedSplit55TripotentAndSuperPoincare
import InfoGeometry.SuperGrassmannian.TripotentFrameHomogeneousOrbit

/-!
# Klein Pair Category and Functorial Bridge to 5-Graded Superalgebras

This module defines the native Mathlib category `KleinPairObj` of Klein-Cartan triples
`(G, H, θ)` with `θ : MulAut G` involutive and `H ≤ Fix(θ)`, equips it with four
canonical instances from the existing repository owners:
- `o55CompactKleinPair` (`K_O5xO5 ≤ OrthogonalGroup55`, conjugation by `splitMetric`),
- `o55LeviKleinPair` (`GL5_paraKahler_Levi ≤ OrthogonalGroup55`, outer conjugation by
  `wittMetric` / `paraKahlerK` with explicit `Q55`-invariance cancellation),
- `unifiedCartanKleinPair` (`InfoGeometry.Core.fixedSubgroup θ ≤ Aˣ`),
- `tripotentKleinPair` (`MulAction.stabilizer Aˣ F ≤ Aˣ`, `θ` conjugation by `Γ₅`),

constructs `KleinFiveGradedObj R` and the projection functor
`kleinToFiveGraded : KleinFiveGradedObj R ⥤ FiveGradedObj R`, respects the non-unital
`CoreSplitHom` boundary for `n < m` (while lifting `KleinPairHom` directly on the
square/unital subcategory `CoreSplitIsoCat R` and via canonical unit completion on
`CoreSplitCat R`), establishes the natural isomorphism
`kleinToFiveGraded_comp_coreSplit_iso`, and proves `o55_levi_no_complex_obstruction_compat`.
-/

set_option autoImplicit false

noncomputable section

namespace InfoGeometry.Categorical.KleinPairFiveGradedBridge

open CategoryTheory
open Matrix
open InfoGeometry.Core
open InfoGeometry.Categorical.FiveGradedSuperalgebraCategory
open InfoGeometry.Synthesis.FiveGradedTemplateIntegration
open InfoGeometry.Quantization.ParaKahlerSuperGrassmannianKilling
open InfoGeometry.Algebra.FiveGradedSplit55TripotentAndSuperPoincare
open InfoGeometry.Orthogonal.O55SubgroupsAndComplexObstruction
open InfoGeometry.Clifford.Clifford55
open InfoGeometry.Clifford.O55SymmetricBlockGrading
open InfoGeometry.Clifford.ParaKahler55SUSYClosure
open InfoGeometry.Canonical.O55Representation
open InfoGeometry.Canonical.Orthogonal55FourComponents
open InfoGeometry.SuperGrassmannian.TripotentFrameHomogeneousOrbit

universe u uR

/-! ## Section 1: The Category `KleinPairObj` -/

/-- A Klein-Cartan pair `(G, H, θ)` consisting of a group `G`, an involutive
multiplicative automorphism `θ : MulAut G`, and a subgroup `H ≤ Fix(θ)`. -/
structure KleinPairObj where
  G : Type u
  [groupInst : Group G]
  H : Subgroup G
  θ : MulAut G
  θ_inv : Function.Involutive θ
  H_le_fix : ∀ h ∈ H, θ h = h

attribute [instance] KleinPairObj.groupInst

namespace KleinPairObj

/-- The `Core.CartanInvolution` induced by a `KleinPairObj`. -/
def toCartanInvolution (K : KleinPairObj.{u}) : InfoGeometry.Core.CartanInvolution K.G :=
  InfoGeometry.Core.cartanInvolutionOfMulAutInvolution K.θ K.θ_inv

theorem H_le_fixedSubgroup (K : KleinPairObj.{u}) :
    K.H ≤ InfoGeometry.Core.fixedSubgroup K.θ :=
  fun h hh => (InfoGeometry.Core.mem_fixedSubgroup_iff K.θ h).mpr (K.H_le_fix h hh)

end KleinPairObj

/-- Morphism of Klein pairs `(G₁, H₁, θ₁) ⟶ (G₂, H₂, θ₂)`: a group homomorphism
preserving the distinguished subgroup and equivariant with respect to `θ`. -/
structure KleinPairHom (K₁ K₂ : KleinPairObj.{u}) where
  toMonoidHom : K₁.G →* K₂.G
  map_H : Subgroup.map toMonoidHom K₁.H ≤ K₂.H
  equivariant_θ : ∀ g : K₁.G, toMonoidHom (K₁.θ g) = K₂.θ (toMonoidHom g)

namespace KleinPairHom

@[ext]
theorem ext {K₁ K₂ : KleinPairObj.{u}} {f g : KleinPairHom K₁ K₂}
    (h : f.toMonoidHom = g.toMonoidHom) : f = g := by
  cases f
  cases g
  simp only at h
  subst h
  rfl

/-- Identity morphism in `KleinPairObj`. -/
def id (K : KleinPairObj.{u}) : KleinPairHom K K where
  toMonoidHom := MonoidHom.id K.G
  map_H := by simp
  equivariant_θ := fun _ => rfl

/-- Composition of morphisms in `KleinPairObj`. -/
def comp {K₁ K₂ K₃ : KleinPairObj.{u}}
    (f : KleinPairHom K₁ K₂) (g : KleinPairHom K₂ K₃) : KleinPairHom K₁ K₃ where
  toMonoidHom := g.toMonoidHom.comp f.toMonoidHom
  map_H := by
    rw [← Subgroup.map_map]
    exact le_trans (Subgroup.map_mono f.map_H) g.map_H
  equivariant_θ := fun x => by
    simp only [MonoidHom.comp_apply]
    rw [f.equivariant_θ, g.equivariant_θ]

end KleinPairHom

/-- Native Mathlib `CategoryTheory.Category` instance on `KleinPairObj`. -/
instance instCategoryKleinPairObj :
    CategoryTheory.Category.{u, u + 1} KleinPairObj.{u} where
  Hom K₁ K₂ := KleinPairHom K₁ K₂
  id K := KleinPairHom.id K
  comp f g := KleinPairHom.comp f g
  id_comp _ := by apply KleinPairHom.ext; ext x; rfl
  comp_id _ := by apply KleinPairHom.ext; ext x; rfl
  assoc _ _ _ := by apply KleinPairHom.ext; ext x; rfl

/-! ## Section 2: Concrete `KleinPairObj` Instances from Repository Owners -/

section ConcreteKleinPairs

/-! ### 2.1 Compact Maximal Pair `(O(5,5), K_O5xO5, conj splitMetric)` -/

private theorem splitMetric_transpose : (splitMetric : Mat55)ᵀ = splitMetric := by
  rw [splitMetric, Matrix.fromBlocks_transpose]
  simp

/-- `splitMetric` viewed as an element of `OrthogonalGroup55`. -/
def splitMetricO55 : OrthogonalGroup55 :=
  let M : O55Matrix := mat55EquivO55Matrix splitMetric
  have hsq : M * M = 1 := by
    dsimp [M]
    rw [← map_mul, splitMetric_sq, map_one]
  let g : GL10 := ⟨M, M, hsq, hsq⟩
  ⟨g, (mem_OrthogonalGroup55_iff_splitMetric g).mpr (by
    have hg : gl10ToSplitMat g = splitMetric := by
      change mat55EquivO55Matrix.symm (mat55EquivO55Matrix splitMetric) = splitMetric
      simp
    rw [hg, splitMetric_transpose, splitMetric_sq, Matrix.one_mul])⟩

theorem splitMetricO55_sq : splitMetricO55 * splitMetricO55 = 1 := by
  apply Subtype.ext
  apply Units.ext
  change mat55EquivO55Matrix splitMetric * mat55EquivO55Matrix splitMetric = 1
  rw [← map_mul, splitMetric_sq, map_one]

theorem gl10ToSplitMat_splitMetricO55 :
    gl10ToSplitMat splitMetricO55.1 = splitMetric := by
  change mat55EquivO55Matrix.symm (mat55EquivO55Matrix splitMetric) = splitMetric
  simp

/-- Involutive conjugation by `splitMetric` on `OrthogonalGroup55`. -/
def splitMetricConjAut : MulAut OrthogonalGroup55 :=
  MulAut.conj splitMetricO55

theorem splitMetricConjAut_involutive : Function.Involutive splitMetricConjAut := by
  intro g
  change splitMetricO55 * (splitMetricO55 * g * splitMetricO55⁻¹) * splitMetricO55⁻¹ = g
  have hinv : splitMetricO55⁻¹ = splitMetricO55 :=
    inv_eq_of_mul_eq_one_right splitMetricO55_sq
  rw [hinv]
  calc
    splitMetricO55 * (splitMetricO55 * g * splitMetricO55) * splitMetricO55
        = (splitMetricO55 * splitMetricO55) * g * (splitMetricO55 * splitMetricO55) := by group
    _ = g := by rw [splitMetricO55_sq, one_mul, mul_one]

theorem gl10ToSplitMat_splitMetricConjAut (g : OrthogonalGroup55) :
    gl10ToSplitMat (splitMetricConjAut g).1 = splitMetric * gl10ToSplitMat g.1 * splitMetric := by
  have hinv : splitMetricO55⁻¹ = splitMetricO55 :=
    inv_eq_of_mul_eq_one_right splitMetricO55_sq
  change gl10ToSplitMat (splitMetricO55 * g * splitMetricO55⁻¹).1 = _
  rw [hinv]
  change gl10ToSplitMat (splitMetricO55.1 * g.1 * splitMetricO55.1) = _
  rw [gl10ToSplitMat_mul, gl10ToSplitMat_mul, gl10ToSplitMat_splitMetricO55]

theorem mem_K_O5xO5_iff_fixed_splitMetricConjAut (g : OrthogonalGroup55) :
    g ∈ K_O5xO5 ↔ splitMetricConjAut g = g := by
  rw [mem_K_O5xO5_iff_commutes_splitMetric]
  constructor
  · intro hcomm
    apply Subtype.ext
    apply Units.ext
    apply mat55EquivO55Matrix.symm.injective
    change gl10ToSplitMat (splitMetricConjAut g).1 = gl10ToSplitMat g.1
    rw [gl10ToSplitMat_splitMetricConjAut, ← hcomm, mul_assoc, splitMetric_sq, mul_one]
  · intro hfix
    have h := congrArg (fun x : OrthogonalGroup55 => gl10ToSplitMat x.1) hfix
    rw [gl10ToSplitMat_splitMetricConjAut] at h
    calc
      gl10ToSplitMat g.1 * splitMetric
          = splitMetric * (splitMetric * gl10ToSplitMat g.1 * splitMetric) := by
            rw [← mul_assoc, ← mul_assoc, splitMetric_sq, one_mul]
      _ = splitMetric * gl10ToSplitMat g.1 := by rw [h]

theorem K_O5xO5_eq_fixedSubgroup :
    K_O5xO5 = InfoGeometry.Core.fixedSubgroup splitMetricConjAut := by
  ext g
  rw [mem_K_O5xO5_iff_fixed_splitMetricConjAut, InfoGeometry.Core.mem_fixedSubgroup_iff]

/-- Klein pair `(O(5,5), K_O5xO5, conj splitMetric)`. -/
def o55CompactKleinPair : KleinPairObj.{0} where
  G := OrthogonalGroup55
  H := K_O5xO5
  θ := splitMetricConjAut
  θ_inv := splitMetricConjAut_involutive
  H_le_fix := fun g hg => (mem_K_O5xO5_iff_fixed_splitMetricConjAut g).mp hg

instance : Inhabited KleinPairObj := ⟨o55CompactKleinPair⟩

/-- Constructive inhabitant witness for `KleinPairObj`. -/
def witnessKleinPairObj : KleinPairObj := o55CompactKleinPair

/-- Constructive inhabitant witness for `KleinPairHom`. -/
def witnessKleinPairHom : KleinPairHom witnessKleinPairObj witnessKleinPairObj :=
  KleinPairHom.id witnessKleinPairObj

instance (K : KleinPairObj.{u}) : Inhabited (KleinPairHom K K) := ⟨KleinPairHom.id K⟩

/-! ### 2.2 Para-Kähler Levi Pair `(O(5,5), GL5_paraKahler_Levi, outer conj wittMetric)` -/

theorem wittMetric_transpose : (wittMetric : Mat55)ᵀ = wittMetric := by
  rw [wittMetric, Matrix.fromBlocks_transpose]
  simp

/-- `wittMetric` is an anti-isometry of `splitMetric`: `wittMetricᵀ * splitMetric * wittMetric = -splitMetric`. -/
theorem wittMetric_anti_splitMetric :
    (wittMetric : Mat55)ᵀ * splitMetric * wittMetric = -splitMetric := by
  rw [wittMetric_transpose, wittMetric, splitMetric, Matrix.fromBlocks_multiply,
    Matrix.fromBlocks_multiply]
  ext s t
  rcases s with i | i <;> rcases t with j | j <;>
    simp [Matrix.fromBlocks, Matrix.one_apply]

/-- `wittMetric` does not lie in `O(5,5)`, so conjugation by `wittMetric` is an outer
automorphism of `O(5,5)` generated by an anti-isometry rather than an inner element. -/
theorem wittMetric_not_mem_OrthogonalGroup55 :
    ¬ ∃ k : OrthogonalGroup55, gl10ToSplitMat k.1 = wittMetric := by
  rintro ⟨k, hk⟩
  have hmem := (mem_OrthogonalGroup55_iff_splitMetric k.1).mp k.2
  rw [hk, wittMetric_anti_splitMetric] at hmem
  have h00 := congrFun (congrFun hmem (Sum.inl 0)) (Sum.inl 0)
  simp [splitMetric, Matrix.fromBlocks] at h00
  norm_num at h00

/-- Explicit cancellation of the two `-1` sign flips from `wittMetric_anti_splitMetric`:
conjugating a `splitMetric`-orthogonal matrix by `wittMetric` preserves `splitMetric`. -/
theorem wittMetric_conj_preserves_splitMetric {G : Mat55}
    (hG : Gᵀ * splitMetric * G = splitMetric) :
    (wittMetric * G * wittMetric)ᵀ * splitMetric * (wittMetric * G * wittMetric) =
      splitMetric := by
  calc
    (wittMetric * G * wittMetric)ᵀ * splitMetric * (wittMetric * G * wittMetric)
        = wittMetric * Gᵀ * (wittMetricᵀ * splitMetric * wittMetric) * G * wittMetric := by
          rw [Matrix.transpose_mul, Matrix.transpose_mul, wittMetric_transpose]
          noncomm_ring
    _ = wittMetric * Gᵀ * (-splitMetric) * G * wittMetric := by
          rw [wittMetric_anti_splitMetric]
    _ = -(wittMetric * (Gᵀ * splitMetric * G) * wittMetric) := by
          noncomm_ring
    _ = -(wittMetric * splitMetric * wittMetric) := by rw [hG]
    _ = -((wittMetric : Mat55)ᵀ * splitMetric * wittMetric) := by
          rw [wittMetric_transpose]
    _ = -(-splitMetric) := by rw [wittMetric_anti_splitMetric]
    _ = splitMetric := neg_neg splitMetric

/-- Explicit `Q55`-invariance proof on `V55`: conjugating any `Q55`-isometry `g ∈ O(5,5)`
by `paraKahlerK` cancels the two `-1` sign flips from `paraKahlerK_anti_isometry` and
preserves `Q55`. -/
theorem paraKahlerK_conj_preserves_Q55 (g : OrthogonalGroup55) (v : V55) :
    Q55 (paraKahlerK (gl10ToLinearEquiv55 g.1 (paraKahlerK v))) = Q55 v := by
  rw [paraKahlerK_anti_isometry, gl10ToLinearEquiv55_preserves_Q55 g.2,
    paraKahlerK_anti_isometry, neg_neg]

private def wittConjOrth (g : OrthogonalGroup55) : OrthogonalGroup55 :=
  let M : Mat55 := wittMetric * gl10ToSplitMat g.1 * wittMetric
  let Minv : Mat55 := wittMetric * gl10ToSplitMat g⁻¹.1 * wittMetric
  have hmul : M * Minv = 1 := by
    dsimp [M, Minv]
    calc
      (wittMetric * gl10ToSplitMat g.1 * wittMetric) *
          (wittMetric * gl10ToSplitMat g⁻¹.1 * wittMetric)
          = wittMetric * gl10ToSplitMat g.1 * (wittMetric * wittMetric) *
              gl10ToSplitMat g⁻¹.1 * wittMetric := by noncomm_ring
      _ = wittMetric * (gl10ToSplitMat g.1 * gl10ToSplitMat g⁻¹.1) * wittMetric := by
            rw [wittMetric_sq, mul_one]; noncomm_ring
      _ = wittMetric * wittMetric := by
            change wittMetric * (gl10ToSplitMat g.1 * gl10ToSplitMat (g.1)⁻¹) * wittMetric = _
            rw [gl10ToSplitMat_mul_inv, mul_one]
      _ = 1 := wittMetric_sq
  have hinvMul : Minv * M = 1 := by
    dsimp [M, Minv]
    calc
      (wittMetric * gl10ToSplitMat g⁻¹.1 * wittMetric) *
          (wittMetric * gl10ToSplitMat g.1 * wittMetric)
          = wittMetric * gl10ToSplitMat g⁻¹.1 * (wittMetric * wittMetric) *
              gl10ToSplitMat g.1 * wittMetric := by noncomm_ring
      _ = wittMetric * (gl10ToSplitMat g⁻¹.1 * gl10ToSplitMat g.1) * wittMetric := by
            rw [wittMetric_sq, mul_one]; noncomm_ring
      _ = wittMetric * wittMetric := by
            change wittMetric * (gl10ToSplitMat (g.1)⁻¹ * gl10ToSplitMat g.1) * wittMetric = _
            rw [gl10ToSplitMat_inv_mul, mul_one]
      _ = 1 := wittMetric_sq
  let gl : GL10 := ⟨mat55EquivO55Matrix M, mat55EquivO55Matrix Minv,
    by rw [← map_mul, hmul, map_one], by rw [← map_mul, hinvMul, map_one]⟩
  ⟨gl, (mem_OrthogonalGroup55_iff_splitMetric gl).mpr (by
    have hgl : gl10ToSplitMat gl = M := by
      change mat55EquivO55Matrix.symm (mat55EquivO55Matrix M) = M
      simp
    rw [hgl]
    exact wittMetric_conj_preserves_splitMetric ((mem_OrthogonalGroup55_iff_splitMetric g.1).mp g.2))⟩

private theorem gl10ToSplitMat_wittConjOrth (g : OrthogonalGroup55) :
    gl10ToSplitMat (wittConjOrth g).1 = wittMetric * gl10ToSplitMat g.1 * wittMetric := by
  change mat55EquivO55Matrix.symm
    (mat55EquivO55Matrix (wittMetric * gl10ToSplitMat g.1 * wittMetric)) = _
  simp

/-- Outer involutive automorphism of `OrthogonalGroup55` given by conjugation by `wittMetric`
(`paraKahlerK` in the Witt frame). -/
def paraKahlerConjAut : MulAut OrthogonalGroup55 where
  toFun := wittConjOrth
  invFun := wittConjOrth
  left_inv g := by
    apply Subtype.ext
    apply Units.ext
    apply mat55EquivO55Matrix.symm.injective
    change gl10ToSplitMat (wittConjOrth (wittConjOrth g)).1 = gl10ToSplitMat g.1
    rw [gl10ToSplitMat_wittConjOrth, gl10ToSplitMat_wittConjOrth]
    calc
      wittMetric * (wittMetric * gl10ToSplitMat g.1 * wittMetric) * wittMetric
          = (wittMetric * wittMetric) * gl10ToSplitMat g.1 * (wittMetric * wittMetric) := by
            noncomm_ring
      _ = gl10ToSplitMat g.1 := by rw [wittMetric_sq, one_mul, mul_one]
  right_inv g := by
    apply Subtype.ext
    apply Units.ext
    apply mat55EquivO55Matrix.symm.injective
    change gl10ToSplitMat (wittConjOrth (wittConjOrth g)).1 = gl10ToSplitMat g.1
    rw [gl10ToSplitMat_wittConjOrth, gl10ToSplitMat_wittConjOrth]
    calc
      wittMetric * (wittMetric * gl10ToSplitMat g.1 * wittMetric) * wittMetric
          = (wittMetric * wittMetric) * gl10ToSplitMat g.1 * (wittMetric * wittMetric) := by
            noncomm_ring
      _ = gl10ToSplitMat g.1 := by rw [wittMetric_sq, one_mul, mul_one]
  map_mul' g h := by
    apply Subtype.ext
    apply Units.ext
    apply mat55EquivO55Matrix.symm.injective
    change gl10ToSplitMat (wittConjOrth (g * h)).1 =
      gl10ToSplitMat (wittConjOrth g * wittConjOrth h).1
    rw [gl10ToSplitMat_wittConjOrth, show (wittConjOrth g * wittConjOrth h).1 =
        (wittConjOrth g).1 * (wittConjOrth h).1 from rfl,
      gl10ToSplitMat_mul, gl10ToSplitMat_wittConjOrth, gl10ToSplitMat_wittConjOrth,
      show (g * h).1 = g.1 * h.1 from rfl, gl10ToSplitMat_mul]
    calc
      wittMetric * (gl10ToSplitMat g.1 * gl10ToSplitMat h.1) * wittMetric
          = wittMetric * gl10ToSplitMat g.1 * (wittMetric * wittMetric) *
              gl10ToSplitMat h.1 * wittMetric := by rw [wittMetric_sq, mul_one]; noncomm_ring
      _ = (wittMetric * gl10ToSplitMat g.1 * wittMetric) *
            (wittMetric * gl10ToSplitMat h.1 * wittMetric) := by noncomm_ring

theorem paraKahlerConjAut_involutive : Function.Involutive paraKahlerConjAut :=
  fun g => paraKahlerConjAut.left_inv g

private theorem v55EquivSplitVec_paraKahlerK_local (v : V55) :
    v55EquivSplitVec (paraKahlerK v) = wittMetric *ᵥ v55EquivSplitVec v := by
  ext s
  rcases s with i | i <;>
    simp [v55EquivSplitVec, paraKahlerK, wittMetric, Matrix.mulVec, dotProduct,
      Fintype.sum_sum_type, Matrix.fromBlocks, Matrix.one_apply]

private theorem v55EquivSplitVec_gl10ToLinearEquiv55_local (h : GL10) (v : V55) :
    v55EquivSplitVec (gl10ToLinearEquiv55 h v) = gl10ToSplitMat h *ᵥ v55EquivSplitVec v := by
  have h10 : v55EquivFin10 (gl10ToLinearEquiv55 h v) = (h : O55Matrix) *ᵥ v55EquivFin10 v := by
    simp [gl10ToLinearEquiv55, LinearMap.GeneralLinearGroup.generalLinearEquiv]
  have hv_eq : v55EquivFin10 v = splitVecEquivFin10 (v55EquivSplitVec v) := rfl
  have hsplit : splitVecEquivFin10 (v55EquivSplitVec (gl10ToLinearEquiv55 h v)) =
      splitVecEquivFin10 (gl10ToSplitMat h *ᵥ v55EquivSplitVec v) := by
    calc
      splitVecEquivFin10 (v55EquivSplitVec (gl10ToLinearEquiv55 h v))
          = v55EquivFin10 (gl10ToLinearEquiv55 h v) := rfl
      _ = (h : O55Matrix) *ᵥ v55EquivFin10 v := h10
      _ = mat55EquivO55Matrix (gl10ToSplitMat h) *ᵥ splitVecEquivFin10 (v55EquivSplitVec v) := by
            rw [hv_eq]
            simp [gl10ToSplitMat]
      _ = splitVecEquivFin10 (gl10ToSplitMat h *ᵥ v55EquivSplitVec v) :=
            mat55EquivO55Matrix_mulVec (gl10ToSplitMat h) (v55EquivSplitVec v)
  exact splitVecEquivFin10.injective hsplit

theorem mem_GL5_paraKahler_Levi_iff_fixed (g : OrthogonalGroup55) :
    g ∈ GL5_paraKahler_Levi ↔ paraKahlerConjAut g = g := by
  rw [mem_GL5_paraKahler_Levi_iff]
  have hcomm_iff :
      (∀ v : V55, gl10ToLinearEquiv55 g.1 (paraKahlerK v) =
        paraKahlerK (gl10ToLinearEquiv55 g.1 v)) ↔
      gl10ToSplitMat g.1 * wittMetric = wittMetric * gl10ToSplitMat g.1 := by
    constructor
    · intro hcomm
      ext s t
      have hv := congrFun (congrArg v55EquivSplitVec
        (hcomm (v55EquivSplitVec.symm (Pi.single t (1 : ℝ))))) s
      rw [v55EquivSplitVec_gl10ToLinearEquiv55_local, v55EquivSplitVec_paraKahlerK_local,
        v55EquivSplitVec_paraKahlerK_local, v55EquivSplitVec_gl10ToLinearEquiv55_local,
        v55EquivSplitVec.apply_symm_apply, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec] at hv
      simpa [Matrix.mulVec_single] using hv
    · intro hsplit v
      apply v55EquivSplitVec.injective
      rw [v55EquivSplitVec_gl10ToLinearEquiv55_local, v55EquivSplitVec_paraKahlerK_local,
        v55EquivSplitVec_paraKahlerK_local, v55EquivSplitVec_gl10ToLinearEquiv55_local,
        Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, hsplit]
  rw [hcomm_iff]
  constructor
  · intro hcomm
    apply Subtype.ext
    apply Units.ext
    apply mat55EquivO55Matrix.symm.injective
    change gl10ToSplitMat (wittConjOrth g).1 = gl10ToSplitMat g.1
    rw [gl10ToSplitMat_wittConjOrth, ← hcomm, mul_assoc, wittMetric_sq, mul_one]
  · intro hfix
    have h := congrArg (fun x : OrthogonalGroup55 => gl10ToSplitMat x.1) hfix
    change gl10ToSplitMat (wittConjOrth g).1 = gl10ToSplitMat g.1 at h
    rw [gl10ToSplitMat_wittConjOrth] at h
    calc
      gl10ToSplitMat g.1 * wittMetric
          = wittMetric * (wittMetric * gl10ToSplitMat g.1 * wittMetric) := by
            rw [← mul_assoc, ← mul_assoc, wittMetric_sq, one_mul]
      _ = wittMetric * gl10ToSplitMat g.1 := by rw [h]

theorem GL5_paraKahler_Levi_eq_fixedSubgroup :
    GL5_paraKahler_Levi = InfoGeometry.Core.fixedSubgroup paraKahlerConjAut := by
  ext g
  rw [mem_GL5_paraKahler_Levi_iff_fixed, InfoGeometry.Core.mem_fixedSubgroup_iff]

/-- Klein pair `(O(5,5), GL5_paraKahler_Levi, outer conj wittMetric)` for the
para-Kähler symmetric space `O(5,5) / GL(5, ℝ)`. -/
def o55LeviKleinPair : KleinPairObj.{0} where
  G := OrthogonalGroup55
  H := GL5_paraKahler_Levi
  θ := paraKahlerConjAut
  θ_inv := paraKahlerConjAut_involutive
  H_le_fix := fun g hg => (mem_GL5_paraKahler_Levi_iff_fixed g).mp hg

/-- Compatibility with `O55SubgroupsAndComplexObstruction`:
1. Neither `o55LeviKleinPair.G = O(5,5)` nor `o55LeviKleinPair.H = GL5_paraKahler_Levi`
   admits an orthogonal complex structure `J² = -1` (since `sigPos(splitBilin) = 5` is odd).
2. Every element of `o55LeviKleinPair.H` is fixed by the outer paracomplex involution
   `paraKahlerConjAut` generated by `wittMetric` / `paraKahlerK` (`wittMetric² = 1`,
   `Q55 (paraKahlerK v) = -Q55 v`). -/
theorem o55_levi_no_complex_obstruction_compat :
    (¬ ∃ J : o55LeviKleinPair.G,
      (J.val : O55Matrix) * (J.val : O55Matrix) = -1) ∧
    (¬ ∃ J : o55LeviKleinPair.H,
      (J.val.val : O55Matrix) * (J.val.val : O55Matrix) = -1) ∧
    (∀ h ∈ o55LeviKleinPair.H, o55LeviKleinPair.θ h = h) ∧
    (wittMetric * wittMetric = (1 : Mat55) ∧
      ∀ v : V55, Q55 (paraKahlerK v) = -Q55 v) := by
  refine ⟨no_orthogonal_complex_structure_orthogonalGroup55, ?_, o55LeviKleinPair.H_le_fix,
    wittMetric_sq, paraKahlerK_anti_isometry⟩
  rintro ⟨⟨J, _⟩, hJ⟩
  exact no_orthogonal_complex_structure_orthogonalGroup55 ⟨J, hJ⟩

/-! ### 2.3 Unified Cartan Klein Pair `(Aˣ, fixedSubgroup θ, θ)` -/

/-- `MulAut Aˣ` induced by `U.toCartanInvolution.θ` for any `UnifiedCartanStructure A`. -/
def unifiedCartanMulAut {A : Type u} [Ring A] [Algebra ℝ A]
    (U : UnifiedCartanStructure A) : MulAut Aˣ where
  toFun := Units.map U.toCartanInvolution.θ.toMonoidHom
  invFun := Units.map U.toCartanInvolution.θ.toMonoidHom
  left_inv g := Units.ext (U.theta_involutive (g : A))
  right_inv g := Units.ext (U.theta_involutive (g : A))
  map_mul' g h := map_mul (Units.map U.toCartanInvolution.θ.toMonoidHom) g h

theorem unifiedCartanMulAut_involutive {A : Type u} [Ring A] [Algebra ℝ A]
    (U : UnifiedCartanStructure A) : Function.Involutive (unifiedCartanMulAut U) :=
  fun g => (unifiedCartanMulAut U).left_inv g

theorem unifiedCartanMulAut_apply_val {A : Type u} [Ring A] [Algebra ℝ A]
    (U : UnifiedCartanStructure A) (g : Aˣ) :
    ((unifiedCartanMulAut U g : Aˣ) : A) = U.ε • (U.I₀ * (g : A) * U.I₀) :=
  rfl

/-- `UnifiedCartanStructure` Klein pair `(Aˣ, fixedSubgroup θ, θ)` with no redundant `hε` binder. -/
def unifiedCartanKleinPair {A : Type u} [Ring A] [Algebra ℝ A]
    (U : UnifiedCartanStructure A) : KleinPairObj.{u} where
  G := Aˣ
  H := InfoGeometry.Core.fixedSubgroup (unifiedCartanMulAut U)
  θ := unifiedCartanMulAut U
  θ_inv := unifiedCartanMulAut_involutive U
  H_le_fix := fun _ hg => hg

/-! ### 2.4 Tripotent Frame Stabilizer Klein Pair `(Aˣ, Stab(F), conj Γ₅)` -/

section TripotentKlein

local instance localFrameAction {A : Type u} [Ring A] : MulAction Aˣ (TripotentFrame A) :=
  conjugationAction

/-- Chiral `ℤ₂` parity involution `Γ₅ = P₊ - P₀ + P₋` of a `TripotentFrame A`. -/
def tripotentGamma5 {A : Type u} [Ring A] (F : TripotentFrame A) : A :=
  (ofTripotentFrame F).Gamma5

@[simp]
theorem tripotentGamma5_sq {A : Type u} [Ring A] (F : TripotentFrame A) :
    tripotentGamma5 F * tripotentGamma5 F = 1 :=
  (ofTripotentFrame F).Gamma5_sq

/-- `Γ₅` packaged as an element of `Aˣ` with `Γ₅⁻¹ = Γ₅`. -/
def tripotentGamma5Unit {A : Type u} [Ring A] (F : TripotentFrame A) : Aˣ :=
  ⟨tripotentGamma5 F, tripotentGamma5 F, tripotentGamma5_sq F, tripotentGamma5_sq F⟩

theorem tripotentGamma5Unit_sq {A : Type u} [Ring A] (F : TripotentFrame A) :
    tripotentGamma5Unit F * tripotentGamma5Unit F = 1 :=
  Units.ext (tripotentGamma5_sq F)

/-- Involutive conjugation `g ↦ Γ₅ g Γ₅` on `Aˣ`. -/
def tripotentGamma5Aut {A : Type u} [Ring A] (F : TripotentFrame A) : MulAut Aˣ :=
  MulAut.conj (tripotentGamma5Unit F)

theorem tripotentGamma5Aut_involutive {A : Type u} [Ring A] (F : TripotentFrame A) :
    Function.Involutive (tripotentGamma5Aut F) := by
  intro g
  change tripotentGamma5Unit F * (tripotentGamma5Unit F * g * (tripotentGamma5Unit F)⁻¹) *
      (tripotentGamma5Unit F)⁻¹ = g
  have hinv : (tripotentGamma5Unit F)⁻¹ = tripotentGamma5Unit F :=
    inv_eq_of_mul_eq_one_right (tripotentGamma5Unit_sq F)
  rw [hinv]
  calc
    tripotentGamma5Unit F * (tripotentGamma5Unit F * g * tripotentGamma5Unit F) *
        tripotentGamma5Unit F
        = (tripotentGamma5Unit F * tripotentGamma5Unit F) * g *
            (tripotentGamma5Unit F * tripotentGamma5Unit F) := by group
    _ = g := by rw [tripotentGamma5Unit_sq, one_mul, mul_one]

theorem tripotentGamma5Aut_apply_val {A : Type u} [Ring A] (F : TripotentFrame A) (g : Aˣ) :
    ((tripotentGamma5Aut F g : Aˣ) : A) =
      tripotentGamma5 F * (g : A) * tripotentGamma5 F := by
  have hinv : (tripotentGamma5Unit F)⁻¹ = tripotentGamma5Unit F :=
    inv_eq_of_mul_eq_one_right (tripotentGamma5Unit_sq F)
  change ((tripotentGamma5Unit F * g * (tripotentGamma5Unit F)⁻¹ : Aˣ) : A) = _
  rw [hinv]
  rfl

/-- Klein pair `(Aˣ, MulAction.stabilizer Aˣ F, conj Γ₅)` attached to a `TripotentFrame A`. -/
@[reducible] def tripotentKleinPair {A : Type u} [Ring A] (F : TripotentFrame A) :
    KleinPairObj.{u} where
  G := Aˣ
  H := @MulAction.stabilizer Aˣ (TripotentFrame A) _ conjugationAction F
  θ := tripotentGamma5Aut F
  θ_inv := tripotentGamma5Aut_involutive F
  H_le_fix := fun g hg => by
    have hcomm :=
      (@stabilizer_iff_commutes_with_projectors A _ F g).mp hg
    have hPp : (g : A) * F.Pp = F.Pp * (g : A) := hcomm.1
    have hPm : (g : A) * F.Pm = F.Pm * (g : A) := hcomm.2
    have hP0 : (g : A) * F.P0 = F.P0 * (g : A) := by
      unfold TripotentFrame.P0
      calc
        (g : A) * (1 - F.Pp - F.Pm) = (g : A) - (g : A) * F.Pp - (g : A) * F.Pm := by noncomm_ring
        _ = (g : A) - F.Pp * (g : A) - F.Pm * (g : A) := by rw [hPp, hPm]
        _ = (1 - F.Pp - F.Pm) * (g : A) := by noncomm_ring
    have hG : (g : A) * tripotentGamma5 F = tripotentGamma5 F * (g : A) := by
      change (g : A) * (F.Pp - (ofTripotentFrame F).P0 + F.Pm) =
        (F.Pp - (ofTripotentFrame F).P0 + F.Pm) * (g : A)
      have hP0' : (g : A) * (ofTripotentFrame F).P0 = (ofTripotentFrame F).P0 * (g : A) := hP0
      calc
        (g : A) * (F.Pp - (ofTripotentFrame F).P0 + F.Pm)
            = (g : A) * F.Pp - (g : A) * (ofTripotentFrame F).P0 + (g : A) * F.Pm := by
              noncomm_ring
        _ = F.Pp * (g : A) - (ofTripotentFrame F).P0 * (g : A) + F.Pm * (g : A) := by
              rw [hPp, hP0', hPm]
        _ = (F.Pp - (ofTripotentFrame F).P0 + F.Pm) * (g : A) := by noncomm_ring
    apply Units.ext
    rw [tripotentGamma5Aut_apply_val, ← hG, mul_assoc, tripotentGamma5_sq, mul_one]

theorem mem_tripotentKleinPair_H_iff {A : Type u} [Ring A] (F : TripotentFrame A) (g : Aˣ) :
    g ∈ (tripotentKleinPair F).H ↔
      (g : A) * F.Pp = F.Pp * (g : A) ∧ (g : A) * F.Pm = F.Pm * (g : A) :=
  @stabilizer_iff_commutes_with_projectors A _ F g

end TripotentKlein

end ConcreteKleinPairs

/-! ## Section 3: `KleinFiveGradedObj R`, `kleinToFiveGraded`, and `complementFunctor` Factorization -/

/-- A 5-graded superalgebra coupled to a compatible Klein-Cartan pair `(G, H, θ)`:
`rep : G →* Aˣ` is `θ`-`Γ₅`-equivariant and `rep(H)` commutes with `(P₊, P₋)`. -/
structure KleinFiveGradedObj (R : Type uR) [CommRing R] where
  klein : KleinPairObj.{uR}
  graded : FiveGradedObj.{uR, uR} R
  rep : klein.G →* (graded.A)ˣ
  rep_equivariant_Gamma5 : ∀ g : klein.G,
    (rep (klein.θ g) : graded.A) =
      graded.frame.Gamma5 * (rep g : graded.A) * graded.frame.Gamma5
  rep_H_comm_frame : ∀ h ∈ klein.H,
    (rep h : graded.A) * graded.frame.Pp = graded.frame.Pp * (rep h : graded.A) ∧
    (rep h : graded.A) * graded.frame.Pm = graded.frame.Pm * (rep h : graded.A)

/-- Morphism in `KleinFiveGradedObj R`: a `KleinPairHom` paired with a `FiveGradedHom`
intertwining the left and right `rep`-actions on `S₁.graded.sub`. -/
structure KleinFiveGradedHom {R : Type uR} [CommRing R]
    (S₁ S₂ : KleinFiveGradedObj R) where
  pairHom : KleinPairHom S₁.klein S₂.klein
  gradedHom : FiveGradedHom S₁.graded S₂.graded
  intertwine_left : ∀ (g : S₁.klein.G) {X : S₁.graded.A}, X ∈ S₁.graded.sub →
    gradedHom.toNonUnitalAlgHom ((S₁.rep g : S₁.graded.A) * X) =
      (S₂.rep (pairHom.toMonoidHom g) : S₂.graded.A) * gradedHom.toNonUnitalAlgHom X
  intertwine_right : ∀ (g : S₁.klein.G) {X : S₁.graded.A}, X ∈ S₁.graded.sub →
    gradedHom.toNonUnitalAlgHom (X * (S₁.rep g : S₁.graded.A)) =
      gradedHom.toNonUnitalAlgHom X * (S₂.rep (pairHom.toMonoidHom g) : S₂.graded.A)

namespace KleinFiveGradedHom

variable {R : Type uR} [CommRing R]

@[ext]
theorem ext {S₁ S₂ : KleinFiveGradedObj R} {f g : KleinFiveGradedHom S₁ S₂}
    (hp : f.pairHom = g.pairHom) (hg : f.gradedHom = g.gradedHom) : f = g := by
  cases f
  cases g
  simp only at hp hg
  subst hp hg
  rfl

/-- Identity morphism in `KleinFiveGradedObj R`. -/
def id (S : KleinFiveGradedObj R) : KleinFiveGradedHom S S where
  pairHom := KleinPairHom.id S.klein
  gradedHom := FiveGradedHom.id S.graded
  intertwine_left := fun _ {_} _ => rfl
  intertwine_right := fun _ {_} _ => rfl

/-- Composition of morphisms in `KleinFiveGradedObj R`. -/
def comp {S₁ S₂ S₃ : KleinFiveGradedObj R}
    (f : KleinFiveGradedHom S₁ S₂) (g : KleinFiveGradedHom S₂ S₃) :
    KleinFiveGradedHom S₁ S₃ where
  pairHom := KleinPairHom.comp f.pairHom g.pairHom
  gradedHom := FiveGradedHom.comp f.gradedHom g.gradedHom
  intertwine_left := fun x {X} hX => by
    change g.gradedHom.toNonUnitalAlgHom
        (f.gradedHom.toNonUnitalAlgHom ((S₁.rep x : S₁.graded.A) * X)) =
      (S₃.rep (g.pairHom.toMonoidHom (f.pairHom.toMonoidHom x)) : S₃.graded.A) *
        g.gradedHom.toNonUnitalAlgHom (f.gradedHom.toNonUnitalAlgHom X)
    rw [f.intertwine_left x hX, g.intertwine_left (f.pairHom.toMonoidHom x) (f.gradedHom.map_sub hX)]
  intertwine_right := fun x {X} hX => by
    change g.gradedHom.toNonUnitalAlgHom
        (f.gradedHom.toNonUnitalAlgHom (X * (S₁.rep x : S₁.graded.A))) =
      g.gradedHom.toNonUnitalAlgHom (f.gradedHom.toNonUnitalAlgHom X) *
        (S₃.rep (g.pairHom.toMonoidHom (f.pairHom.toMonoidHom x)) : S₃.graded.A)
    rw [f.intertwine_right x hX,
      g.intertwine_right (f.pairHom.toMonoidHom x) (f.gradedHom.map_sub hX)]

end KleinFiveGradedHom

/-- Native Mathlib `CategoryTheory.Category` instance on `KleinFiveGradedObj R`. -/
instance instCategoryKleinFiveGradedObj (R : Type uR) [CommRing R] :
    CategoryTheory.Category.{uR, uR + 1} (KleinFiveGradedObj R) where
  Hom S₁ S₂ := KleinFiveGradedHom S₁ S₂
  id S := KleinFiveGradedHom.id S
  comp f g := KleinFiveGradedHom.comp f g
  id_comp _ := by
    apply KleinFiveGradedHom.ext
    · apply KleinPairHom.ext; ext x; rfl
    · apply FiveGradedHom.ext; ext x; rfl
  comp_id _ := by
    apply KleinFiveGradedHom.ext
    · apply KleinPairHom.ext; ext x; rfl
    · apply FiveGradedHom.ext; ext x; rfl
  assoc _ _ _ := by
    apply KleinFiveGradedHom.ext
    · apply KleinPairHom.ext; ext x; rfl
    · apply FiveGradedHom.ext; ext x; rfl

/-- Exact projection functor `KleinFiveGradedObj R ⥤ FiveGradedObj R`. -/
def kleinToFiveGraded (R : Type uR) [CommRing R] :
    KleinFiveGradedObj R ⥤ FiveGradedObj.{uR, uR} R where
  obj S := S.graded
  map f := f.gradedHom
  map_id _ := rfl
  map_comp _ _ := rfl

/-! ### Non-Unital `CoreSplitHom` Boundary (`n < m`) vs. Square/Unital `CoreSplitIsoCat` -/

/-- Non-unital boundary theorem: over `ℝ` (or any characteristic-zero ring), for any
`CoreSplitHom n m` with `n.dim < m.dim`, `complementLiftAlgHom pPlus pMinus f` is strictly
non-unital (`φ(1) ≠ 1`), so it cannot restrict directly to `(GLThreeSector)ˣ →* (GLThreeSector)ˣ`
via `Units.map` without either restricting to square `CoreSplitIsoCat` or unit-completing. -/
theorem complementLiftAlgHom_nonunital_of_lt {pPlus pMinus : ℕ}
    {n m : CoreSplitCat ℝ} (hnm : n.dim < m.dim) (f : CoreSplitHom n m) :
    complementLiftAlgHom pPlus pMinus f 1 ≠ 1 := by
  intro h1
  have hVU : liftV pPlus pMinus f.v * liftU pPlus pMinus f.u = 1 :=
    liftV_mul_liftU pPlus pMinus f.u f.v f.split
  have htr1 : Matrix.trace (complementLiftAlgHom pPlus pMinus f 1) =
      Matrix.trace (1 : GLThreeSector pPlus m.dim pMinus ℝ) := congrArg Matrix.trace h1
  have htr_lhs : Matrix.trace (complementLiftAlgHom pPlus pMinus f 1) =
      ((pPlus : ℝ) + (n.dim : ℝ) + (pMinus : ℝ)) := by
    change Matrix.trace
      (liftU pPlus pMinus f.u * (1 : GLThreeSector pPlus n.dim pMinus ℝ) *
        liftV pPlus pMinus f.v) = _
    rw [Matrix.mul_one, Matrix.trace_mul_comm, hVU, Matrix.trace_one, Fintype.card_sum,
      Fintype.card_sum, Fintype.card_fin, Fintype.card_fin, Fintype.card_fin]
    push_cast
    ring
  have htr_rhs : Matrix.trace (1 : GLThreeSector pPlus m.dim pMinus ℝ) =
      ((pPlus : ℝ) + (m.dim : ℝ) + (pMinus : ℝ)) := by
    rw [Matrix.trace_one, Fintype.card_sum, Fintype.card_sum,
      Fintype.card_fin, Fintype.card_fin, Fintype.card_fin]
    push_cast
    ring
  rw [htr_lhs, htr_rhs] at htr1
  have hdim : (n.dim : ℝ) = (m.dim : ℝ) := by linarith
  have hdim_nat : n.dim = m.dim := Nat.cast_injective hdim
  exact Nat.ne_of_lt hnm hdim_nat

/-- Concrete non-unital `CoreSplitHom` witness `⟨1⟩ ⟶ ⟨2⟩` over any nontrivial `CommRing R`. -/
def nonunitalCoreSplitWitness (R : Type uR) [CommRing R] :
    CoreSplitHom (⟨1⟩ : CoreSplitCat R) ⟨2⟩ where
  u := Matrix.of fun i _ => if i = 0 then 1 else 0
  v := Matrix.of fun _ j => if j = 0 then 1 else 0
  split := by
    ext i j
    fin_cases i; fin_cases j
    simp [Matrix.mul_apply]

theorem complementLiftAlgHom_nonunital_witness (R : Type uR) [CommRing R] [Nontrivial R]
    (pPlus pMinus : ℕ) :
    complementLiftAlgHom pPlus pMinus (nonunitalCoreSplitWitness R) 1 ≠ 1 := by
  intro h1
  have hentry := congrFun (congrFun h1 (Sum.inr (Sum.inl 1))) (Sum.inr (Sum.inl 1))
  have hlhs : complementLiftAlgHom pPlus pMinus (nonunitalCoreSplitWitness R) 1
      (Sum.inr (Sum.inl 1)) (Sum.inr (Sum.inl 1)) = 0 := by
    simp [complementLiftAlgHom, liftU, liftV, nonunitalCoreSplitWitness,
      Matrix.mul_apply, Fintype.sum_sum_type]
  have hrhs : (1 : GLThreeSector pPlus 2 pMinus R)
      (Sum.inr (Sum.inl 1)) (Sum.inr (Sum.inl 1)) = 1 := by
    simp
  rw [hlhs, hrhs] at hentry
  exact zero_ne_one hentry

/-! ### Square/Unital Core Subcategory `CoreSplitIsoCat R` -/

/-- Object of the square/unital core subcategory `CoreSplitIsoCat R`. -/
structure CoreSplitIsoCat (R : Type uR) [CommRing R] where
  core : CoreSplitCat R

/-- Unital split morphism `(u, v)` with `v * u = 1` and `u * v = 1`. -/
structure CoreSplitIsoHom {R : Type uR} [CommRing R] (n m : CoreSplitIsoCat R) where
  toCoreSplitHom : CoreSplitHom n.core m.core
  right_split : toCoreSplitHom.u * toCoreSplitHom.v = 1

namespace CoreSplitIsoHom

variable {R : Type uR} [CommRing R]

@[ext]
theorem ext {n m : CoreSplitIsoCat R} {f g : CoreSplitIsoHom n m}
    (h : f.toCoreSplitHom = g.toCoreSplitHom) : f = g := by
  cases f
  cases g
  simp only at h
  subst h
  rfl

/-- Identity morphism in `CoreSplitIsoCat R`. -/
def id (n : CoreSplitIsoCat R) : CoreSplitIsoHom n n where
  toCoreSplitHom :=
    { u := 1
      v := 1
      split := Matrix.one_mul 1 }
  right_split := Matrix.one_mul 1

/-- Composition of morphisms in `CoreSplitIsoCat R`. -/
def comp {n m k : CoreSplitIsoCat R}
    (f : CoreSplitIsoHom n m) (g : CoreSplitIsoHom m k) : CoreSplitIsoHom n k where
  toCoreSplitHom :=
    { u := g.toCoreSplitHom.u * f.toCoreSplitHom.u
      v := f.toCoreSplitHom.v * g.toCoreSplitHom.v
      split := by
        rw [Matrix.mul_assoc f.toCoreSplitHom.v g.toCoreSplitHom.v
            (g.toCoreSplitHom.u * f.toCoreSplitHom.u),
          ← Matrix.mul_assoc g.toCoreSplitHom.v g.toCoreSplitHom.u f.toCoreSplitHom.u,
          g.toCoreSplitHom.split, Matrix.one_mul, f.toCoreSplitHom.split] }
  right_split := by
    change (g.toCoreSplitHom.u * f.toCoreSplitHom.u) *
        (f.toCoreSplitHom.v * g.toCoreSplitHom.v) = 1
    rw [Matrix.mul_assoc g.toCoreSplitHom.u f.toCoreSplitHom.u
        (f.toCoreSplitHom.v * g.toCoreSplitHom.v),
      ← Matrix.mul_assoc f.toCoreSplitHom.u f.toCoreSplitHom.v g.toCoreSplitHom.v,
      f.right_split, Matrix.one_mul, g.right_split]

end CoreSplitIsoHom

instance instCategoryCoreSplitIsoCat (R : Type uR) [CommRing R] :
    CategoryTheory.Category.{uR, 0} (CoreSplitIsoCat R) where
  Hom n m := CoreSplitIsoHom n m
  id n := CoreSplitIsoHom.id n
  comp f g := CoreSplitIsoHom.comp f g
  id_comp f := by
    apply CoreSplitIsoHom.ext
    apply CoreSplitHom.ext <;> simp [CoreSplitIsoHom.comp, CoreSplitIsoHom.id]
  comp_id f := by
    apply CoreSplitIsoHom.ext
    apply CoreSplitHom.ext <;> simp [CoreSplitIsoHom.comp, CoreSplitIsoHom.id]
  assoc f g h := by
    apply CoreSplitIsoHom.ext
    apply CoreSplitHom.ext
    · simp [CoreSplitIsoHom.comp, Matrix.mul_assoc]
    · simp [CoreSplitIsoHom.comp, Matrix.mul_assoc]

instance (R : Type uR) [CommRing R] : Inhabited (CoreSplitIsoCat R) := ⟨⟨⟨1⟩⟩⟩

/-- Constructive inhabitant witness for `CoreSplitIsoCat`. -/
def witnessCoreSplitIsoCat : CoreSplitIsoCat ℤ := ⟨⟨1⟩⟩

/-- Constructive inhabitant witness for `CoreSplitIsoHom`. -/
def witnessCoreSplitIsoHom : CoreSplitIsoHom witnessCoreSplitIsoCat witnessCoreSplitIsoCat :=
  CoreSplitIsoHom.id witnessCoreSplitIsoCat

instance (R : Type uR) [CommRing R] (n : CoreSplitIsoCat R) :
    Inhabited (CoreSplitIsoHom n n) := ⟨CoreSplitIsoHom.id n⟩

/-- Faithful inclusion `CoreSplitIsoCat R ⥤ CoreSplitCat R`. -/
def coreSplitIsoInclusion (R : Type uR) [CommRing R] :
    CoreSplitIsoCat R ⥤ CoreSplitCat R where
  obj n := n.core
  map {n m} f := (f : CoreSplitIsoHom n m).toCoreSplitHom
  map_id _ := rfl
  map_comp _ _ := rfl

lemma liftU_mul_liftV {R : Type uR} [CommRing R] (pPlus pMinus : ℕ)
    {n m : ℕ} (u : Matrix (Fin m) (Fin n) R) (v : Matrix (Fin n) (Fin m) R)
    (hright : u * v = 1) :
    liftU pPlus pMinus u * liftV pPlus pMinus v = 1 := by
  ext i j
  rcases i with i | (i | i) <;> rcases j with j | (j | j)
  · simp [liftU, liftV, Matrix.mul_apply, Fintype.sum_sum_type, Matrix.one_apply]
  · simp [liftU, liftV, Matrix.mul_apply, Fintype.sum_sum_type]
  · simp [liftU, liftV, Matrix.mul_apply, Fintype.sum_sum_type]
  · simp [liftU, liftV, Matrix.mul_apply, Fintype.sum_sum_type]
  · have hij := congrFun (congrFun hright i) j
    simpa [liftU, liftV, Matrix.mul_apply, Fintype.sum_sum_type, Matrix.one_apply] using hij
  · simp [liftU, liftV, Matrix.mul_apply, Fintype.sum_sum_type]
  · simp [liftU, liftV, Matrix.mul_apply, Fintype.sum_sum_type]
  · simp [liftU, liftV, Matrix.mul_apply, Fintype.sum_sum_type]
  · simp [liftU, liftV, Matrix.mul_apply, Fintype.sum_sum_type, Matrix.one_apply]

lemma liftU_mul_Gamma5 {R : Type uR} [CommRing R] (pPlus pMinus : ℕ)
    {n m : ℕ} (u : Matrix (Fin m) (Fin n) R) :
    liftU pPlus pMinus u * Gamma5 pPlus n pMinus R =
      Gamma5 pPlus m pMinus R * liftU pPlus pMinus u := by
  unfold Gamma5 SplitPeirceFrame.Gamma5
  rw [threeSectorFrame_P0, threeSectorFrame_P0]
  change liftU pPlus pMinus u *
      ((sectorPp pPlus n pMinus R - sectorP0 pPlus n pMinus R) + sectorPm pPlus n pMinus R) =
    ((sectorPp pPlus m pMinus R - sectorP0 pPlus m pMinus R) + sectorPm pPlus m pMinus R) *
      liftU pPlus pMinus u
  rw [Matrix.mul_add, Matrix.mul_sub, Matrix.add_mul, Matrix.sub_mul,
    liftU_mul_sectorPp, liftU_mul_sectorP0, liftU_mul_sectorPm]

lemma Gamma5_mul_liftV {R : Type uR} [CommRing R] (pPlus pMinus : ℕ)
    {n m : ℕ} (v : Matrix (Fin n) (Fin m) R) :
    Gamma5 pPlus n pMinus R * liftV pPlus pMinus v =
      liftV pPlus pMinus v * Gamma5 pPlus m pMinus R := by
  unfold Gamma5 SplitPeirceFrame.Gamma5
  rw [threeSectorFrame_P0, threeSectorFrame_P0]
  change ((sectorPp pPlus n pMinus R - sectorP0 pPlus n pMinus R) + sectorPm pPlus n pMinus R) *
      liftV pPlus pMinus v =
    liftV pPlus pMinus v *
      ((sectorPp pPlus m pMinus R - sectorP0 pPlus m pMinus R) + sectorPm pPlus m pMinus R)
  rw [Matrix.add_mul, Matrix.sub_mul, Matrix.mul_add, Matrix.mul_sub,
    sectorPp_mul_liftV, sectorP0_mul_liftV, sectorPm_mul_liftV]

/-- On `CoreSplitIsoCat R`, `complementLiftAlgHom` preserves `1` and therefore restricts
directly to a group homomorphism on unit groups without unit completion. -/
theorem complementLiftAlgHom_map_one_of_iso {R : Type uR} [CommRing R] (pPlus pMinus : ℕ)
    {n m : CoreSplitIsoCat R} (f : CoreSplitIsoHom n m) :
    complementLiftAlgHom pPlus pMinus f.toCoreSplitHom 1 = 1 := by
  change liftU pPlus pMinus f.toCoreSplitHom.u *
      (1 : GLThreeSector pPlus n.core.dim pMinus R) *
      liftV pPlus pMinus f.toCoreSplitHom.v = 1
  rw [Matrix.mul_one]
  exact liftU_mul_liftV pPlus pMinus f.toCoreSplitHom.u f.toCoreSplitHom.v f.right_split

/-- Direct unital `AlgHom` lift on `CoreSplitIsoCat R`. -/
def complementIsoAlgHom {R : Type uR} [CommRing R] (pPlus pMinus : ℕ)
    {n m : CoreSplitIsoCat R} (f : CoreSplitIsoHom n m) :
    GLThreeSector pPlus n.core.dim pMinus R →ₐ[R]
      GLThreeSector pPlus m.core.dim pMinus R where
  __ := complementLiftAlgHom pPlus pMinus f.toCoreSplitHom
  map_one' := complementLiftAlgHom_map_one_of_iso pPlus pMinus f
  commutes' r := by
    change liftU pPlus pMinus f.toCoreSplitHom.u *
        algebraMap R (GLThreeSector pPlus n.core.dim pMinus R) r *
        liftV pPlus pMinus f.toCoreSplitHom.v = algebraMap R _ r
    rw [Algebra.algebraMap_eq_smul_one, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one,
      liftU_mul_liftV pPlus pMinus f.toCoreSplitHom.u f.toCoreSplitHom.v f.right_split]
    exact (Algebra.algebraMap_eq_smul_one r).symm

/-- Direct `KleinPairHom` on unit groups induced by a square/unital `CoreSplitIsoHom`. -/
def complementIsoKleinHom {R : Type uR} [CommRing R] (pPlus pMinus : ℕ)
    {n m : CoreSplitIsoCat R} (f : CoreSplitIsoHom n m) :
    KleinPairHom
      (tripotentKleinPair (toTripotentFrame (threeSectorFrame pPlus n.core.dim pMinus R)))
      (tripotentKleinPair (toTripotentFrame (threeSectorFrame pPlus m.core.dim pMinus R))) where
  toMonoidHom := Units.map (complementIsoAlgHom pPlus pMinus f).toMonoidHom
  map_H := by
    rintro y ⟨x, hx, rfl⟩
    let xU : (GLThreeSector pPlus n.core.dim pMinus R)ˣ := x
    have hx' : xU ∈ (tripotentKleinPair
        (toTripotentFrame (threeSectorFrame pPlus n.core.dim pMinus R))).H := hx
    rw [mem_tripotentKleinPair_H_iff] at hx' ⊢
    let xM : GLThreeSector pPlus n.core.dim pMinus R := xU
    change (complementIsoAlgHom pPlus pMinus f xM) *
        (threeSectorFrame pPlus m.core.dim pMinus R).Pp =
      (threeSectorFrame pPlus m.core.dim pMinus R).Pp *
        (complementIsoAlgHom pPlus pMinus f xM) ∧
      (complementIsoAlgHom pPlus pMinus f xM) *
        (threeSectorFrame pPlus m.core.dim pMinus R).Pm =
      (threeSectorFrame pPlus m.core.dim pMinus R).Pm *
        (complementIsoAlgHom pPlus pMinus f xM)
    change (liftU pPlus pMinus f.toCoreSplitHom.u * xM *
        liftV pPlus pMinus f.toCoreSplitHom.v) * sectorPp pPlus m.core.dim pMinus R = _ ∧
      (liftU pPlus pMinus f.toCoreSplitHom.u * xM *
        liftV pPlus pMinus f.toCoreSplitHom.v) * sectorPm pPlus m.core.dim pMinus R = _
    have hxPp : xM * sectorPp pPlus n.core.dim pMinus R =
        sectorPp pPlus n.core.dim pMinus R * xM := hx'.1
    have hxPm : xM * sectorPm pPlus n.core.dim pMinus R =
        sectorPm pPlus n.core.dim pMinus R * xM := hx'.2
    constructor
    · calc
        (liftU pPlus pMinus f.toCoreSplitHom.u * xM *
            liftV pPlus pMinus f.toCoreSplitHom.v) * sectorPp pPlus m.core.dim pMinus R
            = liftU pPlus pMinus f.toCoreSplitHom.u * xM *
                (liftV pPlus pMinus f.toCoreSplitHom.v * sectorPp pPlus m.core.dim pMinus R) := by
              simp only [Matrix.mul_assoc]
        _ = liftU pPlus pMinus f.toCoreSplitHom.u * (xM * sectorPp pPlus n.core.dim pMinus R) *
              liftV pPlus pMinus f.toCoreSplitHom.v := by
              rw [← sectorPp_mul_liftV]; simp only [Matrix.mul_assoc]
        _ = liftU pPlus pMinus f.toCoreSplitHom.u * (sectorPp pPlus n.core.dim pMinus R * xM) *
              liftV pPlus pMinus f.toCoreSplitHom.v := by
              rw [hxPp]
        _ = (liftU pPlus pMinus f.toCoreSplitHom.u * sectorPp pPlus n.core.dim pMinus R) *
              xM * liftV pPlus pMinus f.toCoreSplitHom.v := by
              simp only [Matrix.mul_assoc]
        _ = sectorPp pPlus m.core.dim pMinus R *
              (liftU pPlus pMinus f.toCoreSplitHom.u * xM *
                liftV pPlus pMinus f.toCoreSplitHom.v) := by
              rw [liftU_mul_sectorPp]; simp only [Matrix.mul_assoc]
    · calc
        (liftU pPlus pMinus f.toCoreSplitHom.u * xM *
            liftV pPlus pMinus f.toCoreSplitHom.v) * sectorPm pPlus m.core.dim pMinus R
            = liftU pPlus pMinus f.toCoreSplitHom.u * xM *
                (liftV pPlus pMinus f.toCoreSplitHom.v * sectorPm pPlus m.core.dim pMinus R) := by
              simp only [Matrix.mul_assoc]
        _ = liftU pPlus pMinus f.toCoreSplitHom.u * (xM * sectorPm pPlus n.core.dim pMinus R) *
              liftV pPlus pMinus f.toCoreSplitHom.v := by
              rw [← sectorPm_mul_liftV]; simp only [Matrix.mul_assoc]
        _ = liftU pPlus pMinus f.toCoreSplitHom.u * (sectorPm pPlus n.core.dim pMinus R * xM) *
              liftV pPlus pMinus f.toCoreSplitHom.v := by
              rw [hxPm]
        _ = (liftU pPlus pMinus f.toCoreSplitHom.u * sectorPm pPlus n.core.dim pMinus R) *
              xM * liftV pPlus pMinus f.toCoreSplitHom.v := by
              simp only [Matrix.mul_assoc]
        _ = sectorPm pPlus m.core.dim pMinus R *
              (liftU pPlus pMinus f.toCoreSplitHom.u * xM *
                liftV pPlus pMinus f.toCoreSplitHom.v) := by
              rw [liftU_mul_sectorPm]; simp only [Matrix.mul_assoc]
  equivariant_θ := fun x => by
    apply Units.ext
    let xU : (GLThreeSector pPlus n.core.dim pMinus R)ˣ := x
    change complementIsoAlgHom pPlus pMinus f
        (((tripotentGamma5Aut (toTripotentFrame (threeSectorFrame pPlus n.core.dim pMinus R)) xU :
          _) : GLThreeSector pPlus n.core.dim pMinus R)) =
      ((tripotentGamma5Aut (toTripotentFrame (threeSectorFrame pPlus m.core.dim pMinus R))
        (Units.map (complementIsoAlgHom pPlus pMinus f).toMonoidHom xU) : _) :
          GLThreeSector pPlus m.core.dim pMinus R)
    rw [tripotentGamma5Aut_apply_val, tripotentGamma5Aut_apply_val]
    change liftU pPlus pMinus f.toCoreSplitHom.u *
        (Gamma5 pPlus n.core.dim pMinus R *
          (xU : GLThreeSector pPlus n.core.dim pMinus R) *
          Gamma5 pPlus n.core.dim pMinus R) *
        liftV pPlus pMinus f.toCoreSplitHom.v =
      Gamma5 pPlus m.core.dim pMinus R *
        (liftU pPlus pMinus f.toCoreSplitHom.u *
          (xU : GLThreeSector pPlus n.core.dim pMinus R) *
          liftV pPlus pMinus f.toCoreSplitHom.v) *
        Gamma5 pPlus m.core.dim pMinus R
    calc
      liftU pPlus pMinus f.toCoreSplitHom.u *
          (Gamma5 pPlus n.core.dim pMinus R *
            (xU : GLThreeSector pPlus n.core.dim pMinus R) *
            Gamma5 pPlus n.core.dim pMinus R) *
          liftV pPlus pMinus f.toCoreSplitHom.v
          = (liftU pPlus pMinus f.toCoreSplitHom.u * Gamma5 pPlus n.core.dim pMinus R) *
              (xU : GLThreeSector pPlus n.core.dim pMinus R) *
              (Gamma5 pPlus n.core.dim pMinus R * liftV pPlus pMinus f.toCoreSplitHom.v) := by
            simp only [Matrix.mul_assoc]
      _ = (Gamma5 pPlus m.core.dim pMinus R * liftU pPlus pMinus f.toCoreSplitHom.u) *
            (xU : GLThreeSector pPlus n.core.dim pMinus R) *
            (liftV pPlus pMinus f.toCoreSplitHom.v * Gamma5 pPlus m.core.dim pMinus R) := by
            rw [liftU_mul_Gamma5, Gamma5_mul_liftV]
      _ = Gamma5 pPlus m.core.dim pMinus R *
            (liftU pPlus pMinus f.toCoreSplitHom.u *
              (xU : GLThreeSector pPlus n.core.dim pMinus R) *
              liftV pPlus pMinus f.toCoreSplitHom.v) *
            Gamma5 pPlus m.core.dim pMinus R := by
            simp only [Matrix.mul_assoc]

/-! ### Stage-Wise `CoreSplitKleinObj` & Canonical Unit-Completed Lift on `CoreSplitCat R` -/

/-- Stage-wise `CoreSplitKleinObj` bundling the `CoreSplitCat R` dimension, the
ambient 5-graded `glThreeSectorObj`, and its stabilizer Klein pair `(Aˣ, Stab(F), conj Γ₅)`. -/
@[reducible] def CoreSplitKleinObj (R : Type uR) [CommRing R] (pPlus pMinus : ℕ)
    (isSuper : Bool := true) (n : CoreSplitCat R) : KleinFiveGradedObj R where
  klein := tripotentKleinPair (toTripotentFrame (threeSectorFrame pPlus n.dim pMinus R))
  graded := glThreeSectorObj pPlus n.dim pMinus R isSuper
  rep := MonoidHom.id _
  rep_equivariant_Gamma5 := fun g => tripotentGamma5Aut_apply_val _ g
  rep_H_comm_frame := fun h hh => (mem_tripotentKleinPair_H_iff _ h).mp hh

instance (R : Type uR) [CommRing R] : Inhabited (KleinFiveGradedObj R) :=
  ⟨CoreSplitKleinObj R 1 1 true ⟨1⟩⟩

instance (R : Type uR) [CommRing R] (S : KleinFiveGradedObj R) :
    Inhabited (KleinFiveGradedHom S S) :=
  ⟨KleinFiveGradedHom.id S⟩

/-- Constructive inhabitant witness for `KleinFiveGradedHom`. -/
def witnessKleinFiveGradedHom (R : Type uR) [CommRing R] :
    KleinFiveGradedHom (CoreSplitKleinObj R 1 1 true ⟨1⟩) (CoreSplitKleinObj R 1 1 true ⟨1⟩) :=
  KleinFiveGradedHom.id _

/-- On any `CoreSplitHom n m` (even when `n.dim < m.dim` and `complementLiftAlgHom` is
non-unital), the canonical unit completion `g ↦ U g V + (1 - U V)` defines a genuine
group homomorphism `(GLThreeSector pPlus n pMinus R)ˣ →* (GLThreeSector pPlus m pMinus R)ˣ`
which agrees with `Units.map` whenever `u * v = 1`. -/
def complementUnitCompletionFun {R : Type uR} [CommRing R] (pPlus pMinus : ℕ)
    {n m : CoreSplitCat R} (f : CoreSplitHom n m)
    (g : GLThreeSector pPlus n.dim pMinus R) :
    GLThreeSector pPlus m.dim pMinus R :=
  liftU pPlus pMinus f.u * g * liftV pPlus pMinus f.v +
    (1 - liftU pPlus pMinus f.u * liftV pPlus pMinus f.v)

lemma complementUnitCompletionFun_one {R : Type uR} [CommRing R] (pPlus pMinus : ℕ)
    {n m : CoreSplitCat R} (f : CoreSplitHom n m) :
    complementUnitCompletionFun pPlus pMinus f 1 = 1 := by
  unfold complementUnitCompletionFun
  rw [Matrix.mul_one]
  abel

lemma complementUnitCompletionFun_mul {R : Type uR} [CommRing R] (pPlus pMinus : ℕ)
    {n m : CoreSplitCat R} (f : CoreSplitHom n m)
    (a b : GLThreeSector pPlus n.dim pMinus R) :
    complementUnitCompletionFun pPlus pMinus f (a * b) =
      complementUnitCompletionFun pPlus pMinus f a *
        complementUnitCompletionFun pPlus pMinus f b := by
  unfold complementUnitCompletionFun
  have hVU : liftV pPlus pMinus f.v * liftU pPlus pMinus f.u = 1 :=
    liftV_mul_liftU pPlus pMinus f.u f.v f.split
  set U := liftU pPlus pMinus f.u
  set V := liftV pPlus pMinus f.v
  have h1 : (U * a * V) * (U * b * V) = U * (a * b) * V := by
    calc
      (U * a * V) * (U * b * V) = U * a * (V * U) * b * V := by simp only [Matrix.mul_assoc]
      _ = U * (a * b) * V := by rw [hVU, Matrix.mul_one]; simp only [Matrix.mul_assoc]
  have h2 : (U * a * V) * (1 - U * V) = 0 := by
    calc
      (U * a * V) * (1 - U * V) = U * a * V - U * a * (V * U) * V := by
          rw [mul_sub, Matrix.mul_one]; simp only [Matrix.mul_assoc]
      _ = U * a * V - U * a * V := by rw [hVU, Matrix.mul_one]
      _ = 0 := sub_self _
  have h3 : (1 - U * V) * (U * b * V) = 0 := by
    calc
      (1 - U * V) * (U * b * V) = U * b * V - U * (V * U) * b * V := by
          rw [sub_mul, Matrix.one_mul]; simp only [Matrix.mul_assoc]
      _ = U * b * V - U * b * V := by rw [hVU, Matrix.mul_one]
      _ = 0 := sub_self _
  have h4 : (1 - U * V) * (1 - U * V) = 1 - U * V := by
    calc
      (1 - U * V) * (1 - U * V) = 1 - U * V - U * V + U * (V * U) * V := by
          rw [sub_mul, mul_sub, mul_sub]
          simp only [Matrix.one_mul, Matrix.mul_one, Matrix.mul_assoc]
          abel
      _ = 1 - U * V := by rw [hVU, Matrix.mul_one]; abel
  rw [add_mul, mul_add, mul_add, h1, h2, h3, h4]
  abel

lemma complementUnitCompletionFun_comp {R : Type uR} [CommRing R] (pPlus pMinus : ℕ)
    {n m k : CoreSplitCat R} (f : n ⟶ m) (g : m ⟶ k)
    (a : GLThreeSector pPlus n.dim pMinus R) :
    complementUnitCompletionFun pPlus pMinus (f ≫ g) a =
      complementUnitCompletionFun pPlus pMinus g
        (complementUnitCompletionFun pPlus pMinus f a) := by
  let f' : CoreSplitHom n m := f
  let g' : CoreSplitHom m k := g
  let fg : CoreSplitHom n k := f ≫ g
  change complementUnitCompletionFun pPlus pMinus fg a =
    complementUnitCompletionFun pPlus pMinus g'
      (complementUnitCompletionFun pPlus pMinus f' a)
  unfold complementUnitCompletionFun
  set U₁ := liftU pPlus pMinus f'.u
  set V₁ := liftV pPlus pMinus f'.v
  set U₂ := liftU pPlus pMinus g'.u
  set V₂ := liftV pPlus pMinus g'.v
  have hU : liftU pPlus pMinus fg.u = U₂ * U₁ := liftU_mul pPlus pMinus g'.u f'.u
  have hV : liftV pPlus pMinus fg.v = V₁ * V₂ := liftV_mul pPlus pMinus f'.v g'.v
  rw [hU, hV]
  have h1 : U₂ * (U₁ * a * V₁ + (1 - U₁ * V₁)) * V₂ =
      (U₂ * U₁) * a * (V₁ * V₂) + (U₂ * V₂ - (U₂ * U₁) * (V₁ * V₂)) := by
    rw [Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one]
    simp only [Matrix.mul_assoc]
  rw [h1]
  abel

/-- Unit-completed group homomorphism `(GLThreeSector n)ˣ →* (GLThreeSector m)ˣ`
for any split core morphism `f : CoreSplitHom n m`. -/
def complementUnitCompletionMonoidHom {R : Type uR} [CommRing R] (pPlus pMinus : ℕ)
    {n m : CoreSplitCat R} (f : CoreSplitHom n m) :
    (GLThreeSector pPlus n.dim pMinus R)ˣ →* (GLThreeSector pPlus m.dim pMinus R)ˣ where
  toFun g :=
    ⟨complementUnitCompletionFun pPlus pMinus f (g : _),
     complementUnitCompletionFun pPlus pMinus f (g⁻¹ : _),
     by
       rw [← complementUnitCompletionFun_mul, Units.mul_inv,
         complementUnitCompletionFun_one],
     by
       rw [← complementUnitCompletionFun_mul, Units.inv_mul,
         complementUnitCompletionFun_one]⟩
  map_one' := by
    apply Units.ext
    exact complementUnitCompletionFun_one pPlus pMinus f
  map_mul' a b := by
    apply Units.ext
    exact complementUnitCompletionFun_mul pPlus pMinus f (a : _) (b : _)

/-- `KleinPairHom` induced by `complementUnitCompletionMonoidHom` for any `CoreSplitHom`. -/
def complementUnitCompletionKleinHom {R : Type uR} [CommRing R] (pPlus pMinus : ℕ)
    {n m : CoreSplitCat R} (f : CoreSplitHom n m) :
    KleinPairHom
      (tripotentKleinPair (toTripotentFrame (threeSectorFrame pPlus n.dim pMinus R)))
      (tripotentKleinPair (toTripotentFrame (threeSectorFrame pPlus m.dim pMinus R))) where
  toMonoidHom := complementUnitCompletionMonoidHom pPlus pMinus f
  map_H := by
    rintro y ⟨x, hx, rfl⟩
    let xU : (GLThreeSector pPlus n.dim pMinus R)ˣ := x
    have hx' : xU ∈ (tripotentKleinPair
        (toTripotentFrame (threeSectorFrame pPlus n.dim pMinus R))).H := hx
    rw [mem_tripotentKleinPair_H_iff] at hx' ⊢
    let xM : GLThreeSector pPlus n.dim pMinus R := xU
    change complementUnitCompletionFun pPlus pMinus f xM *
        sectorPp pPlus m.dim pMinus R =
      sectorPp pPlus m.dim pMinus R *
        complementUnitCompletionFun pPlus pMinus f xM ∧
      complementUnitCompletionFun pPlus pMinus f xM *
        sectorPm pPlus m.dim pMinus R =
      sectorPm pPlus m.dim pMinus R *
        complementUnitCompletionFun pPlus pMinus f xM
    unfold complementUnitCompletionFun
    have hUV_Pp : liftU pPlus pMinus f.u * liftV pPlus pMinus f.v *
        sectorPp pPlus m.dim pMinus R =
        sectorPp pPlus m.dim pMinus R * (liftU pPlus pMinus f.u * liftV pPlus pMinus f.v) := by
      calc
        liftU pPlus pMinus f.u * liftV pPlus pMinus f.v * sectorPp pPlus m.dim pMinus R
            = liftU pPlus pMinus f.u * (liftV pPlus pMinus f.v * sectorPp pPlus m.dim pMinus R) :=
              Matrix.mul_assoc _ _ _
        _ = liftU pPlus pMinus f.u * (sectorPp pPlus n.dim pMinus R * liftV pPlus pMinus f.v) := by
              rw [sectorPp_mul_liftV]
        _ = (liftU pPlus pMinus f.u * sectorPp pPlus n.dim pMinus R) * liftV pPlus pMinus f.v := by
              simp only [Matrix.mul_assoc]
        _ = sectorPp pPlus m.dim pMinus R * (liftU pPlus pMinus f.u * liftV pPlus pMinus f.v) := by
              rw [liftU_mul_sectorPp]; simp only [Matrix.mul_assoc]
    have hUV_Pm : liftU pPlus pMinus f.u * liftV pPlus pMinus f.v *
        sectorPm pPlus m.dim pMinus R =
        sectorPm pPlus m.dim pMinus R * (liftU pPlus pMinus f.u * liftV pPlus pMinus f.v) := by
      calc
        liftU pPlus pMinus f.u * liftV pPlus pMinus f.v * sectorPm pPlus m.dim pMinus R
            = liftU pPlus pMinus f.u * (liftV pPlus pMinus f.v * sectorPm pPlus m.dim pMinus R) :=
              Matrix.mul_assoc _ _ _
        _ = liftU pPlus pMinus f.u * (sectorPm pPlus n.dim pMinus R * liftV pPlus pMinus f.v) := by
              rw [sectorPm_mul_liftV]
        _ = (liftU pPlus pMinus f.u * sectorPm pPlus n.dim pMinus R) * liftV pPlus pMinus f.v := by
              simp only [Matrix.mul_assoc]
        _ = sectorPm pPlus m.dim pMinus R * (liftU pPlus pMinus f.u * liftV pPlus pMinus f.v) := by
              rw [liftU_mul_sectorPm]; simp only [Matrix.mul_assoc]
    constructor
    · have hxPp : xM * sectorPp pPlus n.dim pMinus R =
          sectorPp pPlus n.dim pMinus R * xM := hx'.1
      have h1 : (liftU pPlus pMinus f.u * xM * liftV pPlus pMinus f.v) *
          sectorPp pPlus m.dim pMinus R =
          sectorPp pPlus m.dim pMinus R *
            (liftU pPlus pMinus f.u * xM * liftV pPlus pMinus f.v) := by
        calc
          (liftU pPlus pMinus f.u * xM * liftV pPlus pMinus f.v) *
              sectorPp pPlus m.dim pMinus R
              = liftU pPlus pMinus f.u * xM *
                  (liftV pPlus pMinus f.v * sectorPp pPlus m.dim pMinus R) := by
                simp only [Matrix.mul_assoc]
          _ = liftU pPlus pMinus f.u * (xM * sectorPp pPlus n.dim pMinus R) *
                liftV pPlus pMinus f.v := by rw [← sectorPp_mul_liftV]; simp only [Matrix.mul_assoc]
          _ = liftU pPlus pMinus f.u * (sectorPp pPlus n.dim pMinus R * xM) *
                liftV pPlus pMinus f.v := by rw [hxPp]
          _ = (liftU pPlus pMinus f.u * sectorPp pPlus n.dim pMinus R) * xM *
                liftV pPlus pMinus f.v := by simp only [Matrix.mul_assoc]
          _ = sectorPp pPlus m.dim pMinus R *
                (liftU pPlus pMinus f.u * xM * liftV pPlus pMinus f.v) := by
                rw [liftU_mul_sectorPp]; simp only [Matrix.mul_assoc]
      rw [add_mul, mul_add, h1, sub_mul, mul_sub, Matrix.one_mul, Matrix.mul_one, hUV_Pp]
    · have hxPm : xM * sectorPm pPlus n.dim pMinus R =
          sectorPm pPlus n.dim pMinus R * xM := hx'.2
      have h1 : (liftU pPlus pMinus f.u * xM * liftV pPlus pMinus f.v) *
          sectorPm pPlus m.dim pMinus R =
          sectorPm pPlus m.dim pMinus R *
            (liftU pPlus pMinus f.u * xM * liftV pPlus pMinus f.v) := by
        calc
          (liftU pPlus pMinus f.u * xM * liftV pPlus pMinus f.v) *
              sectorPm pPlus m.dim pMinus R
              = liftU pPlus pMinus f.u * xM *
                  (liftV pPlus pMinus f.v * sectorPm pPlus m.dim pMinus R) := by
                simp only [Matrix.mul_assoc]
          _ = liftU pPlus pMinus f.u * (xM * sectorPm pPlus n.dim pMinus R) *
                liftV pPlus pMinus f.v := by rw [← sectorPm_mul_liftV]; simp only [Matrix.mul_assoc]
          _ = liftU pPlus pMinus f.u * (sectorPm pPlus n.dim pMinus R * xM) *
                liftV pPlus pMinus f.v := by rw [hxPm]
          _ = (liftU pPlus pMinus f.u * sectorPm pPlus n.dim pMinus R) * xM *
                liftV pPlus pMinus f.v := by simp only [Matrix.mul_assoc]
          _ = sectorPm pPlus m.dim pMinus R *
                (liftU pPlus pMinus f.u * xM * liftV pPlus pMinus f.v) := by
                rw [liftU_mul_sectorPm]; simp only [Matrix.mul_assoc]
      rw [add_mul, mul_add, h1, sub_mul, mul_sub, Matrix.one_mul, Matrix.mul_one, hUV_Pm]
  equivariant_θ := fun x => by
    apply Units.ext
    let xU : (GLThreeSector pPlus n.dim pMinus R)ˣ := x
    change complementUnitCompletionFun pPlus pMinus f
        (((tripotentGamma5Aut (toTripotentFrame (threeSectorFrame pPlus n.dim pMinus R)) xU : _) :
          GLThreeSector pPlus n.dim pMinus R)) =
      ((tripotentGamma5Aut (toTripotentFrame (threeSectorFrame pPlus m.dim pMinus R))
        (complementUnitCompletionMonoidHom pPlus pMinus f xU) : _) :
          GLThreeSector pPlus m.dim pMinus R)
    rw [tripotentGamma5Aut_apply_val, tripotentGamma5Aut_apply_val]
    change complementUnitCompletionFun pPlus pMinus f
        (Gamma5 pPlus n.dim pMinus R *
          (xU : GLThreeSector pPlus n.dim pMinus R) *
          Gamma5 pPlus n.dim pMinus R) =
      Gamma5 pPlus m.dim pMinus R *
        complementUnitCompletionFun pPlus pMinus f
          (xU : GLThreeSector pPlus n.dim pMinus R) *
        Gamma5 pPlus m.dim pMinus R
    unfold complementUnitCompletionFun
    have hUV_G : liftU pPlus pMinus f.u * liftV pPlus pMinus f.v * Gamma5 pPlus m.dim pMinus R =
        Gamma5 pPlus m.dim pMinus R * (liftU pPlus pMinus f.u * liftV pPlus pMinus f.v) := by
      calc
        liftU pPlus pMinus f.u * liftV pPlus pMinus f.v * Gamma5 pPlus m.dim pMinus R
            = liftU pPlus pMinus f.u * (liftV pPlus pMinus f.v * Gamma5 pPlus m.dim pMinus R) :=
              Matrix.mul_assoc _ _ _
        _ = liftU pPlus pMinus f.u * (Gamma5 pPlus n.dim pMinus R * liftV pPlus pMinus f.v) := by
              rw [Gamma5_mul_liftV]
        _ = (liftU pPlus pMinus f.u * Gamma5 pPlus n.dim pMinus R) * liftV pPlus pMinus f.v := by
              simp only [Matrix.mul_assoc]
        _ = Gamma5 pPlus m.dim pMinus R * (liftU pPlus pMinus f.u * liftV pPlus pMinus f.v) := by
              rw [liftU_mul_Gamma5]; simp only [Matrix.mul_assoc]
    have hG_sq : Gamma5 pPlus m.dim pMinus R * Gamma5 pPlus m.dim pMinus R = 1 :=
      (threeSectorFrame pPlus m.dim pMinus R).Gamma5_sq
    have h1 : liftU pPlus pMinus f.u *
        (Gamma5 pPlus n.dim pMinus R *
          (xU : GLThreeSector pPlus n.dim pMinus R) *
          Gamma5 pPlus n.dim pMinus R) *
        liftV pPlus pMinus f.v =
        Gamma5 pPlus m.dim pMinus R *
          (liftU pPlus pMinus f.u *
            (xU : GLThreeSector pPlus n.dim pMinus R) *
            liftV pPlus pMinus f.v) *
          Gamma5 pPlus m.dim pMinus R := by
      calc
        liftU pPlus pMinus f.u *
            (Gamma5 pPlus n.dim pMinus R *
              (xU : GLThreeSector pPlus n.dim pMinus R) *
              Gamma5 pPlus n.dim pMinus R) *
            liftV pPlus pMinus f.v
            = (liftU pPlus pMinus f.u * Gamma5 pPlus n.dim pMinus R) *
                (xU : GLThreeSector pPlus n.dim pMinus R) *
                (Gamma5 pPlus n.dim pMinus R * liftV pPlus pMinus f.v) := by
              simp only [Matrix.mul_assoc]
        _ = (Gamma5 pPlus m.dim pMinus R * liftU pPlus pMinus f.u) *
              (xU : GLThreeSector pPlus n.dim pMinus R) *
              (liftV pPlus pMinus f.v * Gamma5 pPlus m.dim pMinus R) := by
              rw [liftU_mul_Gamma5, Gamma5_mul_liftV]
        _ = Gamma5 pPlus m.dim pMinus R *
              (liftU pPlus pMinus f.u *
                (xU : GLThreeSector pPlus n.dim pMinus R) *
                liftV pPlus pMinus f.v) *
              Gamma5 pPlus m.dim pMinus R := by
              simp only [Matrix.mul_assoc]
    have h2 : Gamma5 pPlus m.dim pMinus R *
          (1 - liftU pPlus pMinus f.u * liftV pPlus pMinus f.v) *
          Gamma5 pPlus m.dim pMinus R =
        1 - liftU pPlus pMinus f.u * liftV pPlus pMinus f.v := by
      calc
        Gamma5 pPlus m.dim pMinus R *
            (1 - liftU pPlus pMinus f.u * liftV pPlus pMinus f.v) *
            Gamma5 pPlus m.dim pMinus R
            = Gamma5 pPlus m.dim pMinus R * Gamma5 pPlus m.dim pMinus R -
                Gamma5 pPlus m.dim pMinus R *
                  (liftU pPlus pMinus f.u * liftV pPlus pMinus f.v) *
                  Gamma5 pPlus m.dim pMinus R := by
                rw [mul_sub, sub_mul, Matrix.mul_one]
        _ = 1 - (liftU pPlus pMinus f.u * liftV pPlus pMinus f.v * Gamma5 pPlus m.dim pMinus R) *
              Gamma5 pPlus m.dim pMinus R := by rw [hG_sq, ← hUV_G]
        _ = 1 - liftU pPlus pMinus f.u * liftV pPlus pMinus f.v := by
              rw [mul_assoc, hG_sq, Matrix.mul_one]
    rw [mul_add, add_mul, h1, h2]

theorem complementIsoKleinHom_eq_unitCompletion {R : Type uR} [CommRing R] (pPlus pMinus : ℕ)
    {n m : CoreSplitIsoCat R} (f : CoreSplitIsoHom n m) :
    complementIsoKleinHom pPlus pMinus f =
      complementUnitCompletionKleinHom pPlus pMinus f.toCoreSplitHom := by
  apply KleinPairHom.ext
  ext g : 2
  let gU : (GLThreeSector pPlus n.core.dim pMinus R)ˣ := g
  change (complementIsoAlgHom pPlus pMinus f (gU : _)) =
    complementUnitCompletionFun pPlus pMinus f.toCoreSplitHom (gU : _)
  unfold complementIsoAlgHom complementLiftAlgHom complementUnitCompletionFun
  rw [liftU_mul_liftV pPlus pMinus f.toCoreSplitHom.u f.toCoreSplitHom.v f.right_split, sub_self,
    add_zero]
  rfl

/-- Lift of a `CoreSplitHom` to a `KleinFiveGradedHom` between `CoreSplitKleinObj`s. -/
def complementKleinFiveGradedHom (R : Type uR) [CommRing R] (pPlus pMinus : ℕ)
    (isSuper : Bool := true) {n m : CoreSplitCat R} (f : CoreSplitHom n m) :
    CoreSplitKleinObj R pPlus pMinus isSuper n ⟶
      CoreSplitKleinObj R pPlus pMinus isSuper m where
  pairHom := complementUnitCompletionKleinHom pPlus pMinus f
  gradedHom := complementLiftHom pPlus pMinus isSuper f
  intertwine_left := fun g {X} _ => by
    let gU : (GLThreeSector pPlus n.dim pMinus R)ˣ := g
    change liftU pPlus pMinus f.u * ((gU : GLThreeSector pPlus n.dim pMinus R) * X) *
        liftV pPlus pMinus f.v =
      complementUnitCompletionFun pPlus pMinus f (gU : GLThreeSector pPlus n.dim pMinus R) *
        (liftU pPlus pMinus f.u * X * liftV pPlus pMinus f.v)
    unfold complementUnitCompletionFun
    have hVU : liftV pPlus pMinus f.v * liftU pPlus pMinus f.u = 1 :=
      liftV_mul_liftU pPlus pMinus f.u f.v f.split
    set U := liftU pPlus pMinus f.u
    set V := liftV pPlus pMinus f.v
    have h0 : (1 - U * V) * (U * X * V) = 0 := by
      calc
        (1 - U * V) * (U * X * V) = U * X * V - U * (V * U) * X * V := by
            rw [sub_mul, Matrix.one_mul]; simp only [Matrix.mul_assoc]
        _ = U * X * V - U * X * V := by rw [hVU, Matrix.mul_one]
        _ = 0 := sub_self _
    rw [add_mul, h0, add_zero]
    calc
      U * ((gU : GLThreeSector pPlus n.dim pMinus R) * X) * V
          = U * (gU : GLThreeSector pPlus n.dim pMinus R) * (V * U) * X * V := by
          rw [hVU, Matrix.mul_one]; simp only [Matrix.mul_assoc]
      _ = (U * (gU : GLThreeSector pPlus n.dim pMinus R) * V) * (U * X * V) := by
          simp only [Matrix.mul_assoc]
  intertwine_right := fun g {X} _ => by
    let gU : (GLThreeSector pPlus n.dim pMinus R)ˣ := g
    change liftU pPlus pMinus f.u * (X * (gU : GLThreeSector pPlus n.dim pMinus R)) *
        liftV pPlus pMinus f.v =
      (liftU pPlus pMinus f.u * X * liftV pPlus pMinus f.v) *
        complementUnitCompletionFun pPlus pMinus f (gU : GLThreeSector pPlus n.dim pMinus R)
    unfold complementUnitCompletionFun
    have hVU : liftV pPlus pMinus f.v * liftU pPlus pMinus f.u = 1 :=
      liftV_mul_liftU pPlus pMinus f.u f.v f.split
    set U := liftU pPlus pMinus f.u
    set V := liftV pPlus pMinus f.v
    have h0 : (U * X * V) * (1 - U * V) = 0 := by
      calc
        (U * X * V) * (1 - U * V) = U * X * V - U * X * (V * U) * V := by
            rw [mul_sub, Matrix.mul_one]; simp only [Matrix.mul_assoc]
        _ = U * X * V - U * X * V := by rw [hVU, Matrix.mul_one]
        _ = 0 := sub_self _
    rw [mul_add, h0, add_zero]
    calc
      U * (X * (gU : GLThreeSector pPlus n.dim pMinus R)) * V
          = U * X * (V * U) * (gU : GLThreeSector pPlus n.dim pMinus R) * V := by
          rw [hVU, Matrix.mul_one]; simp only [Matrix.mul_assoc]
      _ = (U * X * V) * (U * (gU : GLThreeSector pPlus n.dim pMinus R) * V) := by
          simp only [Matrix.mul_assoc]

/-- Direct `KleinFiveGradedHom` on the square/unital subcategory `CoreSplitIsoCat R`,
using `complementIsoKleinHom` (`Units.map`) without unit completion. -/
def complementIsoKleinFiveGradedHom (R : Type uR) [CommRing R] (pPlus pMinus : ℕ)
    (isSuper : Bool := true) {n m : CoreSplitIsoCat R} (f : CoreSplitIsoHom n m) :
    CoreSplitKleinObj R pPlus pMinus isSuper n.core ⟶
      CoreSplitKleinObj R pPlus pMinus isSuper m.core where
  pairHom := complementIsoKleinHom pPlus pMinus f
  gradedHom := complementLiftHom pPlus pMinus isSuper f.toCoreSplitHom
  intertwine_left := fun g {X} _ => by
    let gU : (GLThreeSector pPlus n.core.dim pMinus R)ˣ := g
    change liftU pPlus pMinus f.toCoreSplitHom.u *
          ((gU : GLThreeSector pPlus n.core.dim pMinus R) * X) *
        liftV pPlus pMinus f.toCoreSplitHom.v =
      (liftU pPlus pMinus f.toCoreSplitHom.u *
          (gU : GLThreeSector pPlus n.core.dim pMinus R) *
        liftV pPlus pMinus f.toCoreSplitHom.v) *
        (liftU pPlus pMinus f.toCoreSplitHom.u * X *
          liftV pPlus pMinus f.toCoreSplitHom.v)
    have hVU : liftV pPlus pMinus f.toCoreSplitHom.v *
        liftU pPlus pMinus f.toCoreSplitHom.u = 1 :=
      liftV_mul_liftU pPlus pMinus f.toCoreSplitHom.u f.toCoreSplitHom.v f.toCoreSplitHom.split
    calc
      liftU pPlus pMinus f.toCoreSplitHom.u *
            ((gU : GLThreeSector pPlus n.core.dim pMinus R) * X) *
          liftV pPlus pMinus f.toCoreSplitHom.v
          = liftU pPlus pMinus f.toCoreSplitHom.u *
              (gU : GLThreeSector pPlus n.core.dim pMinus R) *
              (liftV pPlus pMinus f.toCoreSplitHom.v *
                liftU pPlus pMinus f.toCoreSplitHom.u) *
              X * liftV pPlus pMinus f.toCoreSplitHom.v := by
            rw [hVU, Matrix.mul_one]; simp only [Matrix.mul_assoc]
      _ = (liftU pPlus pMinus f.toCoreSplitHom.u *
            (gU : GLThreeSector pPlus n.core.dim pMinus R) *
            liftV pPlus pMinus f.toCoreSplitHom.v) *
          (liftU pPlus pMinus f.toCoreSplitHom.u * X *
            liftV pPlus pMinus f.toCoreSplitHom.v) := by simp only [Matrix.mul_assoc]
  intertwine_right := fun g {X} _ => by
    let gU : (GLThreeSector pPlus n.core.dim pMinus R)ˣ := g
    change liftU pPlus pMinus f.toCoreSplitHom.u *
          (X * (gU : GLThreeSector pPlus n.core.dim pMinus R)) *
        liftV pPlus pMinus f.toCoreSplitHom.v =
      (liftU pPlus pMinus f.toCoreSplitHom.u * X *
        liftV pPlus pMinus f.toCoreSplitHom.v) *
        (liftU pPlus pMinus f.toCoreSplitHom.u *
          (gU : GLThreeSector pPlus n.core.dim pMinus R) *
          liftV pPlus pMinus f.toCoreSplitHom.v)
    have hVU : liftV pPlus pMinus f.toCoreSplitHom.v *
        liftU pPlus pMinus f.toCoreSplitHom.u = 1 :=
      liftV_mul_liftU pPlus pMinus f.toCoreSplitHom.u f.toCoreSplitHom.v f.toCoreSplitHom.split
    calc
      liftU pPlus pMinus f.toCoreSplitHom.u *
            (X * (gU : GLThreeSector pPlus n.core.dim pMinus R)) *
          liftV pPlus pMinus f.toCoreSplitHom.v
          = liftU pPlus pMinus f.toCoreSplitHom.u * X *
              (liftV pPlus pMinus f.toCoreSplitHom.v *
                liftU pPlus pMinus f.toCoreSplitHom.u) *
              (gU : GLThreeSector pPlus n.core.dim pMinus R) *
              liftV pPlus pMinus f.toCoreSplitHom.v := by
            rw [hVU, Matrix.mul_one]; simp only [Matrix.mul_assoc]
      _ = (liftU pPlus pMinus f.toCoreSplitHom.u * X *
            liftV pPlus pMinus f.toCoreSplitHom.v) *
          (liftU pPlus pMinus f.toCoreSplitHom.u *
            (gU : GLThreeSector pPlus n.core.dim pMinus R) *
            liftV pPlus pMinus f.toCoreSplitHom.v) := by simp only [Matrix.mul_assoc]

/-- Factoring functor `CoreSplitCat R ⥤ KleinFiveGradedObj R` lifting split core
morphisms through `KleinPairHom` (via canonical unit completion) and `FiveGradedHom`. -/
def coreSplitToFiveGradedPair (R : Type uR) [CommRing R] (pPlus pMinus : ℕ)
    (isSuper : Bool := true) : CoreSplitCat R ⥤ KleinFiveGradedObj R where
  obj n := CoreSplitKleinObj R pPlus pMinus isSuper n
  map f := complementKleinFiveGradedHom R pPlus pMinus isSuper f
  map_id n := by
    apply KleinFiveGradedHom.ext
    · apply KleinPairHom.ext
      apply MonoidHom.ext
      intro g
      apply Units.ext
      change complementUnitCompletionFun pPlus pMinus (𝟙 n)
          (g : GLThreeSector pPlus n.dim pMinus R) =
        (g : GLThreeSector pPlus n.dim pMinus R)
      unfold complementUnitCompletionFun
      change liftU pPlus pMinus (1 : Matrix (Fin n.dim) (Fin n.dim) R) *
            (g : GLThreeSector pPlus n.dim pMinus R) *
            liftV pPlus pMinus (1 : Matrix (Fin n.dim) (Fin n.dim) R) +
          (1 - liftU pPlus pMinus (1 : Matrix (Fin n.dim) (Fin n.dim) R) *
            liftV pPlus pMinus (1 : Matrix (Fin n.dim) (Fin n.dim) R)) =
        (g : GLThreeSector pPlus n.dim pMinus R)
      rw [liftU_one, liftV_one, Matrix.one_mul, Matrix.mul_one, mul_one, sub_self, add_zero]
    · exact (complementFunctor R pPlus pMinus isSuper).map_id n
  map_comp {n m k} f g := by
    apply KleinFiveGradedHom.ext
    · apply KleinPairHom.ext
      apply MonoidHom.ext
      intro x
      apply Units.ext
      exact complementUnitCompletionFun_comp pPlus pMinus f g
        (x : GLThreeSector pPlus n.dim pMinus R)
    · exact (complementFunctor R pPlus pMinus isSuper).map_comp f g

/-- Direct functor `CoreSplitIsoCat R ⥤ KleinFiveGradedObj R` on the square/unital
subcategory using `Units.map` (`complementIsoKleinHom`). -/
def coreSplitIsoToFiveGradedPair (R : Type uR) [CommRing R] (pPlus pMinus : ℕ)
    (isSuper : Bool := true) : CoreSplitIsoCat R ⥤ KleinFiveGradedObj R where
  obj n := CoreSplitKleinObj R pPlus pMinus isSuper n.core
  map f := complementIsoKleinFiveGradedHom R pPlus pMinus isSuper f
  map_id n := by
    apply KleinFiveGradedHom.ext
    · apply KleinPairHom.ext
      apply MonoidHom.ext
      intro g
      apply Units.ext
      change liftU pPlus pMinus (1 : Matrix (Fin n.core.dim) (Fin n.core.dim) R) *
            (g : GLThreeSector pPlus n.core.dim pMinus R) *
          liftV pPlus pMinus (1 : Matrix (Fin n.core.dim) (Fin n.core.dim) R) =
        (g : GLThreeSector pPlus n.core.dim pMinus R)
      rw [liftU_one, liftV_one, Matrix.one_mul, Matrix.mul_one]
    · exact (complementFunctor R pPlus pMinus isSuper).map_id n.core
  map_comp {n m k} f g := by
    let f' : CoreSplitIsoHom n m := f
    let g' : CoreSplitIsoHom m k := g
    apply KleinFiveGradedHom.ext
    · apply KleinPairHom.ext
      apply MonoidHom.ext
      intro x
      apply Units.ext
      change liftU pPlus pMinus (g'.toCoreSplitHom.u * f'.toCoreSplitHom.u) *
            (x : GLThreeSector pPlus n.core.dim pMinus R) *
          liftV pPlus pMinus (f'.toCoreSplitHom.v * g'.toCoreSplitHom.v) =
        liftU pPlus pMinus g'.toCoreSplitHom.u *
          (liftU pPlus pMinus f'.toCoreSplitHom.u *
            (x : GLThreeSector pPlus n.core.dim pMinus R) *
            liftV pPlus pMinus f'.toCoreSplitHom.v) *
          liftV pPlus pMinus g'.toCoreSplitHom.v
      rw [liftU_mul, liftV_mul]
      simp only [Matrix.mul_assoc]
    · apply FiveGradedHom.ext
      apply NonUnitalAlgHom.ext
      intro M
      change liftU pPlus pMinus (g'.toCoreSplitHom.u * f'.toCoreSplitHom.u) * M *
          liftV pPlus pMinus (f'.toCoreSplitHom.v * g'.toCoreSplitHom.v) =
        liftU pPlus pMinus g'.toCoreSplitHom.u *
          (liftU pPlus pMinus f'.toCoreSplitHom.u * M *
            liftV pPlus pMinus f'.toCoreSplitHom.v) *
          liftV pPlus pMinus g'.toCoreSplitHom.v
      rw [liftU_mul, liftV_mul]
      simp only [Matrix.mul_assoc]

theorem coreSplitIsoToFiveGradedPair_map_eq (R : Type uR) [CommRing R] (pPlus pMinus : ℕ)
    (isSuper : Bool) {n m : CoreSplitIsoCat R} (f : CoreSplitIsoHom n m) :
    (coreSplitIsoToFiveGradedPair R pPlus pMinus isSuper).map f =
      (coreSplitToFiveGradedPair R pPlus pMinus isSuper).map
        ((coreSplitIsoInclusion R).map f) := by
  change complementIsoKleinFiveGradedHom R pPlus pMinus isSuper f =
    complementKleinFiveGradedHom R pPlus pMinus isSuper f.toCoreSplitHom
  apply KleinFiveGradedHom.ext
  · exact complementIsoKleinHom_eq_unitCompletion pPlus pMinus f
  · rfl

/-- Exact `CategoryTheory.NatIso` showing `coreSplitToFiveGradedPair` followed by
`kleinToFiveGraded` commutes with `complementFunctor`. -/
def kleinToFiveGraded_comp_coreSplit_iso (R : Type uR) [CommRing R]
    (pPlus pMinus : ℕ) (isSuper : Bool := true) :
    coreSplitToFiveGradedPair R pPlus pMinus isSuper ⋙ kleinToFiveGraded R ≅
      complementFunctor R pPlus pMinus isSuper :=
  NatIso.ofComponents (fun n => Iso.refl (glThreeSectorObj pPlus n.dim pMinus R isSuper))
    (fun _ => by simp; rfl)

/-- Exact `CategoryTheory.NatIso` on the square/unital core subcategory `CoreSplitIsoCat R`. -/
def kleinToFiveGraded_comp_coreSplitIso_iso (R : Type uR) [CommRing R]
    (pPlus pMinus : ℕ) (isSuper : Bool := true) :
    coreSplitIsoToFiveGradedPair R pPlus pMinus isSuper ⋙ kleinToFiveGraded R ≅
      coreSplitIsoInclusion R ⋙ complementFunctor R pPlus pMinus isSuper :=
  NatIso.ofComponents (fun n => Iso.refl (glThreeSectorObj pPlus n.core.dim pMinus R isSuper))
    (fun _ => by simp; rfl)

/-! ## Section 4: Non-Commutativity Witnesses (Trap T16) & Axiom Audits -/

section NonCommWitness

/-- Explicit `Matrix (Fin 2) (Fin 2) ℝ` non-commutativity witness (Trap T16). -/
theorem matrix_fin2_real_noncomm_witness :
    ∃ A B : Matrix (Fin 2) (Fin 2) ℝ, A * B ≠ B * A :=
  ⟨matE2, matF2, matE2_mul_matF2_ne⟩

/-- Explicit `Matrix (Fin 5) (Fin 5) ℝ` non-commutativity witness (Trap T16). -/
theorem matrix_fin5_real_noncomm_witness :
    ∃ A B : Matrix (Fin 5) (Fin 5) ℝ, A * B ≠ B * A := by
  let A : Matrix (Fin 5) (Fin 5) ℝ := Matrix.of fun i j => if i = 0 ∧ j = 0 then 1 else 0
  let B : Matrix (Fin 5) (Fin 5) ℝ := Matrix.of fun i j => if i = 0 ∧ j = 1 then 1 else 0
  refine ⟨A, B, ?_⟩
  intro h
  have h01 := congrFun (congrFun h 0) 1
  simp [A, B, Matrix.mul_apply] at h01

/-- Explicit `Mat55` (`Matrix SplitIndex SplitIndex ℝ`) non-commutativity witness. -/
theorem mat55_noncomm_witness :
    let E12 : Mat55 := Matrix.fromBlocks 0 1 0 0
    let E21 : Mat55 := Matrix.fromBlocks 0 0 1 0
    E12 * E21 ≠ E21 * E12 := by
  intro E12 E21 h
  have h00 := congrFun (congrFun h (Sum.inl 0)) (Sum.inl 0)
  simp [E12, E21, Matrix.fromBlocks_multiply] at h00

/-- Explicit `GLThreeSector 1 1 1 ℝ` non-commutativity witness. -/
theorem glThreeSector_real_noncomm_witness :
    ∃ A B : GLThreeSector 1 1 1 ℝ, A * B ≠ B * A :=
  glThreeSector_noncommutative ℝ

end NonCommWitness

#print axioms o55CompactKleinPair
#print axioms o55LeviKleinPair
#print axioms unifiedCartanKleinPair
#print axioms tripotentKleinPair
#print axioms o55_levi_no_complex_obstruction_compat
#print axioms kleinToFiveGraded
#print axioms coreSplitToFiveGradedPair
#print axioms kleinToFiveGraded_comp_coreSplit_iso
#print axioms coreSplitIsoToFiveGradedPair
#print axioms kleinToFiveGraded_comp_coreSplitIso_iso
#print axioms complementLiftAlgHom_nonunital_of_lt
#print axioms matrix_fin2_real_noncomm_witness

end InfoGeometry.Categorical.KleinPairFiveGradedBridge

end
