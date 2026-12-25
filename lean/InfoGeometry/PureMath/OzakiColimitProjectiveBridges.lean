/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import InfoGeometry.PureMath.OrthogonalGrassmannianNarainCRT
import InfoGeometry.PureMath.ProfiniteDyadicNarainCantorBridge
import InfoGeometry.PureMath.DyadicColimitProfiniteLimit
import InfoGeometry.PureMath.OzakiColimitLatticeBridge
import InfoGeometry.PureMath.OzakiLimitDuality
import InfoGeometry.PureMath.ColimitLimitLatticeBridge
import Mathlib.Algebra.Category.Grp.Limits

/-!
# Ozaki Colimit–Projective Bridges: Functorial Descent and Synthesis

Pure-mathematics formalization establishing the categorical projective-limit realization
of `ProfiniteSplitOrthogonal d` over `DivIndexᵒᵖ ⥤ GrpCat`, functorial descent along
`m ∣ n` for split orthogonal groups, modular isotropic involutions, modular Witt quadratic
forms, and index-2 nilpotent operators, and the unified colimit–projective–duality synthesis:

1. **Categorical Functorial Descent (`DivIndexᵒᵖ ⥤ GrpCat`):**
   * `splitOrthogonalProfiniteDiagram d : DivIndexᵒᵖ ⥤ GrpCat` sending `M` to
     `SplitOrthogonalZMod d M.unop.val` and divisibility morphisms to `projSplitOrthogonalZMod`.
   * Limit cone `splitOrthogonalProfiniteCone d` with point `ProfiniteSplitOrthogonal d`,
     universal property `splitOrthogonalProfiniteConeIsLimit d`, and isomorphism
     `profiniteSplitOrthogonalIsoLimit d : GrpCat.of (ProfiniteSplitOrthogonal d) ≅ limit ...`.
   * Stage factorization `split_orthogonal_descent_factors_through_profinite` and divisibility
     triangle `split_orthogonal_descent_triangle`.

2. **Isotropic Involution, Witt Form, and Nilpotent Descent along `m ∣ n`:**
   * `proj_isotropic_involution_zmod_refl` and `proj_isotropic_involution_zmod_comp`.
   * `proj_witt_quad_zmod_compat` and `proj_nilpotent_zmod_compat`.

3. **Ozaki Colimit–Projective–Duality Synthesis:**
   * `ozaki_colimit_projective_synthesis` uniting the dyadic colimit tower, profinite
     inverse-limit descent for `O(d, d; ℤ)`, index-2 nilpotent invariance, Pontryagin duality,
     and Construction A descent.
-/

set_option autoImplicit false

noncomputable section

namespace InfoGeometry.PureMath.OzakiColimitProjectiveBridges

open scoped BigOperators
open CategoryTheory CategoryTheory.Limits
open InfoGeometry.PureMath.DyadicColimitProfiniteLimit
open InfoGeometry.PureMath.FilteredColimitProjectiveLimit
open InfoGeometry.PureMath.InvolutiveDescentUnimodularLattice
open InfoGeometry.PureMath.OrthogonalGrassmannianNarainCRT
open InfoGeometry.PureMath.OzakiColimitLatticeBridge
open InfoGeometry.PureMath.OzakiLimitDuality
open InfoGeometry.PureMath.OzakiNarainLeechCRT
open InfoGeometry.PureMath.ProfiniteDyadicNarainCantorBridge

/-! ## 1. Categorical Functorial Descent along `m ∣ n` (`DivIndexᵒᵖ ⥤ GrpCat`) -/

section FunctorialDescentGrpCat

/-- Cofiltered diagram `DivIndexᵒᵖ ⥤ GrpCat` sending `M` to `O(d, d; ZMod M.val)`
with transition morphisms `projSplitOrthogonalZMod`. -/
def splitOrthogonalProfiniteDiagram (d : ℕ) : DivIndexᵒᵖ ⥤ GrpCat where
  obj M := GrpCat.of (SplitOrthogonalZMod d (M.unop.val : ℕ))
  map f := GrpCat.ofHom
    (projSplitOrthogonalZMod (div_index_le_iff.mp (leOfHom f.unop)))
  map_id M := by
    apply GrpCat.hom_ext
    apply MonoidHom.ext
    intro g
    exact proj_split_orthogonal_zmod_refl d _ g
  map_comp {X Y Z} f g := by
    apply GrpCat.hom_ext
    apply MonoidHom.ext
    intro x
    have hf : (Y.unop.val : ℕ) ∣ (X.unop.val : ℕ) :=
      div_index_le_iff.mp (leOfHom f.unop)
    have hg : (Z.unop.val : ℕ) ∣ (Y.unop.val : ℕ) :=
      div_index_le_iff.mp (leOfHom g.unop)
    change projSplitOrthogonalZMod (dvd_trans hg hf) x =
      projSplitOrthogonalZMod hg (projSplitOrthogonalZMod hf x)
    exact (proj_split_orthogonal_zmod_comp hg hf x).symm

/-- Canonical projective cone from `ProfiniteSplitOrthogonal d` over
`splitOrthogonalProfiniteDiagram d`. -/
def splitOrthogonalProfiniteCone (d : ℕ) :
    Cone (splitOrthogonalProfiniteDiagram d) where
  pt := GrpCat.of (ProfiniteSplitOrthogonal d)
  π :=
    { app := fun M => GrpCat.ofHom
        { toFun := fun x => x.comp (M.unop.val : ℕ) M.unop.val.pos
          map_one' := rfl
          map_mul' := fun _ _ => rfl }
      naturality := by
        intro X Y f
        apply GrpCat.hom_ext
        ext x
        have hf : (Y.unop.val : ℕ) ∣ (X.unop.val : ℕ) :=
          div_index_le_iff.mp (leOfHom f.unop)
        exact (x.compat Y.unop.val.pos X.unop.val.pos hf).symm }

/-- Lift of an arbitrary cone over `splitOrthogonalProfiniteDiagram d` into
`ProfiniteSplitOrthogonal d`. -/
def splitOrthogonalProfiniteConeLift (d : ℕ)
    (s : Cone (splitOrthogonalProfiniteDiagram d)) :
    s.pt ⟶ (splitOrthogonalProfiniteCone d).pt :=
  GrpCat.ofHom
    { toFun := fun x =>
        { comp := fun m hm => (s.π.app (Opposite.op ⟨⟨m, hm⟩⟩)).hom x
          compat := fun hm hn h => by
            have hle : (⟨⟨_, hm⟩⟩ : DivIndex) ≤ ⟨⟨_, hn⟩⟩ :=
              div_index_le_iff.mpr h
            have hnat := s.π.naturality (homOfLE hle).op
            have hx := congrArg
              (fun φ : s.pt ⟶
                  (splitOrthogonalProfiniteDiagram d).obj (Opposite.op ⟨⟨_, hm⟩⟩) =>
                φ.hom x)
              hnat
            exact hx.symm }
      map_one' := by
        apply profinite_split_orthogonal_ext
        intro m hm
        exact map_one (s.π.app (Opposite.op ⟨⟨m, hm⟩⟩)).hom
      map_mul' := fun x y => by
        apply profinite_split_orthogonal_ext
        intro m hm
        exact map_mul (s.π.app (Opposite.op ⟨⟨m, hm⟩⟩)).hom x y }

/-- Universal `IsLimit` characterization of `splitOrthogonalProfiniteCone d`. -/
def splitOrthogonalProfiniteConeIsLimit (d : ℕ) :
    IsLimit (splitOrthogonalProfiniteCone d) where
  lift := splitOrthogonalProfiniteConeLift d
  fac s j := by
    apply GrpCat.hom_ext
    ext x
    rfl
  uniq s m hm := by
    apply GrpCat.hom_ext
    apply MonoidHom.ext
    intro x
    apply profinite_split_orthogonal_ext
    intro k hk
    have hk_eq := congrArg
      (fun φ : s.pt ⟶
          (splitOrthogonalProfiniteDiagram d).obj (Opposite.op ⟨⟨k, hk⟩⟩) =>
        φ.hom x)
      (hm (Opposite.op ⟨⟨k, hk⟩⟩))
    exact hk_eq

/-- Categorical isomorphism identifying `ProfiniteSplitOrthogonal d` with the `GrpCat`
projective limit `limit (splitOrthogonalProfiniteDiagram d)`. -/
def profiniteSplitOrthogonalIsoLimit (d : ℕ) :
    GrpCat.of (ProfiniteSplitOrthogonal d) ≅
      limit (splitOrthogonalProfiniteDiagram d) :=
  (splitOrthogonalProfiniteConeIsLimit d).conePointUniqueUpToIso
    (limit.isLimit (splitOrthogonalProfiniteDiagram d))

/-- Stage-`m` factorization of `SplitOrthogonalZ d →* SplitOrthogonalZMod d m`
through `toProfiniteSplitOrthogonal d`. -/
theorem split_orthogonal_descent_factors_through_profinite (d m : ℕ) (hm : 0 < m)
    (g : SplitOrthogonalZ d) :
    (toProfiniteSplitOrthogonal d g).comp m hm = reduceSplitOrthogonalZMod d m g :=
  rfl

/-- Commuting descent triangle along `k ∣ m ∣ n` for `SplitOrthogonalZ d`. -/
theorem split_orthogonal_descent_triangle {d k m n : ℕ} (h₁ : k ∣ m) (h₂ : m ∣ n)
    (g : SplitOrthogonalZ d) :
    projSplitOrthogonalZMod h₁ (projSplitOrthogonalZMod h₂ (reduceSplitOrthogonalZMod d n g)) =
      reduceSplitOrthogonalZMod d k g := by
  rw [proj_split_orthogonal_zmod_comp h₁ h₂, proj_comp_reduce_split_orthogonal_zmod]

end FunctorialDescentGrpCat

/-! ## 2. Isotropic Involution, Witt Form, and Nilpotent Descent along `m ∣ n` -/

section ModularDescentCompatibility

/-- Identity functoriality of `projIsotropicInvolutionZMod`. -/
theorem proj_isotropic_involution_zmod_refl (d m : ℕ) (K : IsotropicInvolutionZMod d m) :
    projIsotropicInvolutionZMod (dvd_refl m) K = K := by
  apply isotropic_involution_zmod_ext
  ext i j
  change (ZMod.castHom (dvd_refl m) (ZMod m)) (K.mat i j) = K.mat i j
  simp [ZMod.castHom_self]

/-- Composition functoriality of `projIsotropicInvolutionZMod` along `k ∣ m ∣ n`. -/
theorem proj_isotropic_involution_zmod_comp {d k m n : ℕ} (h₁ : k ∣ m) (h₂ : m ∣ n)
    (K : IsotropicInvolutionZMod d n) :
    projIsotropicInvolutionZMod h₁ (projIsotropicInvolutionZMod h₂ K) =
      projIsotropicInvolutionZMod (dvd_trans h₁ h₂) K := by
  apply isotropic_involution_zmod_ext
  ext i j
  change (ZMod.castHom h₁ (ZMod k)) ((ZMod.castHom h₂ (ZMod m)) (K.mat i j)) =
    (ZMod.castHom (dvd_trans h₁ h₂) (ZMod k)) (K.mat i j)
  rw [← RingHom.comp_apply, ZMod.castHom_comp]

/-- Functorial compatibility of `wittQuadZMod` along `m ∣ n`. -/
theorem proj_witt_quad_zmod_compat {d m n : ℕ} (h : m ∣ n) (u v : Fin d → ZMod n) :
    wittQuadZMod m (fun i => ZMod.castHom h (ZMod m) (u i))
        (fun i => ZMod.castHom h (ZMod m) (v i)) =
      ZMod.castHom h (ZMod m) (wittQuadZMod n u v) := by
  unfold wittQuadZMod
  rw [map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_mul]

/-- Functorial descent of square-zero nilpotency (`N² = 0`) along `m ∣ n`. -/
theorem proj_nilpotent_zmod_compat {D m n : ℕ} (h : m ∣ n)
    (N : Matrix (Fin D) (Fin D) (ZMod n)) (hN : N * N = 0) :
    N.map (ZMod.castHom h (ZMod m)) * N.map (ZMod.castHom h (ZMod m)) = 0 := by
  rw [← Matrix.map_mul, hN]
  ext i j
  simp

end ModularDescentCompatibility

/-! ## 3. Ozaki Colimit–Projective–Duality Synthesis -/

section SynthesisTheorem

open scoped InfoGeometry.PureMath.OzakiLimitDuality.DiscreteQuotientTopology

/-- Consolidated synthesis uniting the dyadic inductive colimit tower, profinite inverse-limit
descent for `O(d, d; ℤ)`, Drazin index-2 nilpotent invariance, topological Pontryagin duality,
and Construction A modular descent. -/
theorem ozaki_colimit_projective_synthesis (d B m : ℕ) (hm : 0 < m) (hB : 0 < B)
    (g : SplitOrthogonalZ d) :
    (embedDyadicToR d B (embedZToDyadic d B g) = embedSplitOrthogonalZ d g) ∧
      ((dyadicRationals : Set ℚ) = ⋃ k : ℕ, (dyadicStage B k : Set ℚ)) ∧
      (∀ (k₁ k₂ : ℕ) (hk : k₁ ≤ k₂) (n w : DyadicStage d k₁),
        dyadicWittQuad B k₂ (dyadicInclusion B hk n) (dyadicInclusion B hk w) =
          dyadicWittQuad B k₁ n w) ∧
      ((toProfiniteSplitOrthogonal d g).comp m hm = reduceSplitOrthogonalZMod d m g) ∧
      Function.Injective (toProfiniteSplitOrthogonal d) ∧
      (∀ {D : ℕ} (N : Matrix (Fin D) (Fin D) ℤ), N * N = 0 →
        (N.map intToProfinite) * (N.map intToProfinite) = 0 ∧
          crtMatrixProjection ⟨m, hm⟩ (N.map intToProfinite) *
            crtMatrixProjection ⟨m, hm⟩ (N.map intToProfinite) = 0) ∧
      Nonempty (PontryaginDual (Multiplicative DyadicModInt) ≃ₜ PadicInt 2) ∧
      Nonempty (PontryaginDual (Multiplicative RatModInt) ≃ₜ ProfiniteIntegers) ∧
      (∀ {D : ℕ} (C : Set (Fin D → ZMod 2)) (v : Fin D → ℤ),
        isConstructionALattice C v ↔
          isConstructionAProfinite C (fun r => intToProfinite (v r)) ∧
            isConstructionATwoAdic C (fun r => profiniteToTwoAdic (intToProfinite (v r)))) := by
  refine ⟨embed_split_orthogonal_factors_through_dyadic d B g,
    dyadic_rationals_eq_iunion hB,
    fun k₁ k₂ hk n w => dyadic_witt_quad_inclusion_invariant B hk n w,
    split_orthogonal_descent_factors_through_profinite d m hm g,
    to_profinite_split_orthogonal_injective d,
    fun N hN => ⟨(drazin_nilpotent_in_inverse_limit N hN).1,
      (drazin_nilpotent_in_inverse_limit N hN).2 ⟨m, hm⟩⟩,
    ⟨dyadicModIntDualHomeoPadic2⟩,
    ⟨ratModIntDualHomeoProfinite⟩,
    fun C v => construction_a_descends_to_inverse_limit C v⟩

end SynthesisTheorem

/-! ## 4. Non-Commutativity Witnesses -/

section NoncommutativityWitnesses

/-- Non-commutativity witness for `Matrix (Fin 2) (Fin 2) ℤ`. -/
theorem mat2_int_noncomm_witness_local :
    ∃ A B : Matrix (Fin 2) (Fin 2) ℤ, A * B ≠ B * A :=
  ProfiniteDyadicNarainCantorBridge.mat2_int_noncomm_witness

/-- Non-commutativity witness for `Matrix (Fin 2) (Fin 2) ProfiniteIntegers`. -/
theorem mat2_profinite_noncomm_witness_local :
    ∃ A B : Matrix (Fin 2) (Fin 2) ProfiniteIntegers, A * B ≠ B * A :=
  OzakiColimitLatticeBridge.mat2_profinite_noncomm_witness

/-- Non-commutativity witness for `Matrix (Fin 2) (Fin 2) (ZMod m)` (`1 < m`). -/
theorem mat2_zmod_noncomm_witness_local (m : ℕ) [Fact (1 < m)] :
    ∃ A B : Matrix (Fin 2) (Fin 2) (ZMod m), A * B ≠ B * A :=
  ProfiniteDyadicNarainCantorBridge.mat2_zmod_noncomm_witness m

/-- Non-commutativity witness for `Matrix (Fin D) (Fin D) (ZMod m)` (`2 ≤ D`, `1 < m`). -/
theorem mat_dim_zmod_noncomm_witness_local (D m : ℕ) (hD : 2 ≤ D) [Fact (1 < m)] :
    ∃ A B : Matrix (Fin D) (Fin D) (ZMod m), A * B ≠ B * A :=
  OzakiColimitLatticeBridge.mat_dim_zmod_noncomm_witness D m hD

end NoncommutativityWitnesses

end InfoGeometry.PureMath.OzakiColimitProjectiveBridges

/-! ## Axiom Verification -/

#print axioms InfoGeometry.PureMath.OzakiColimitProjectiveBridges.splitOrthogonalProfiniteDiagram
#print axioms InfoGeometry.PureMath.OzakiColimitProjectiveBridges.splitOrthogonalProfiniteCone
#print axioms InfoGeometry.PureMath.OzakiColimitProjectiveBridges.splitOrthogonalProfiniteConeIsLimit
#print axioms InfoGeometry.PureMath.OzakiColimitProjectiveBridges.profiniteSplitOrthogonalIsoLimit
#print axioms InfoGeometry.PureMath.OzakiColimitProjectiveBridges.split_orthogonal_descent_factors_through_profinite
#print axioms InfoGeometry.PureMath.OzakiColimitProjectiveBridges.split_orthogonal_descent_triangle
#print axioms InfoGeometry.PureMath.OzakiColimitProjectiveBridges.proj_isotropic_involution_zmod_refl
#print axioms InfoGeometry.PureMath.OzakiColimitProjectiveBridges.proj_isotropic_involution_zmod_comp
#print axioms InfoGeometry.PureMath.OzakiColimitProjectiveBridges.proj_witt_quad_zmod_compat
#print axioms InfoGeometry.PureMath.OzakiColimitProjectiveBridges.proj_nilpotent_zmod_compat
#print axioms InfoGeometry.PureMath.OzakiColimitProjectiveBridges.ozaki_colimit_projective_synthesis
