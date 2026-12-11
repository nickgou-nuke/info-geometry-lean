/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import SelfReference.AgentMemoryTopology
import Mathlib.AlgebraicTopology.SimplicialSet.Homotopy
import Mathlib.AlgebraicTopology.SimplicialSet.Homology.HomotopyInvariance
import Mathlib.AlgebraicTopology.SimplicialSet.Homology.Nondegenerate
import Mathlib.Algebra.Category.Grp.Zero

set_option autoImplicit false

/-!
# Contractibility and higher homology of the Rips face-poset nerve above diameter

For any small category `C` with a terminal object `top`, the nerve `nerve C`
simplicially deformation retracts onto the 0-simplex `Δ[0]` via the unique map
to `Δ[0]` and the constant inclusion at `top`. By homotopy invariance of
simplicial homology and the 0-dimensionality of `Δ[0]`, the simplicial homology
of `nerve C` is isomorphic to that of `Δ[0]` in every degree and vanishes in all
degrees `k ≥ 1`.

Specializing to `memoryRipsFacePoset vertices encode scale` for a nonempty
finite point cloud at any scale at least `memoryRipsDiameter vertices encode`
yields explicit contraction homotopies and vanishing of all higher homology
groups `H_k` (`0 < k`) for `memoryRipsFaceNerveHomology`.
-/

namespace SelfReference.AgentMemoryTopology.PointCloud

local notation "memoryRipsFacePoset" vertices:arg encode:arg scale:arg =>
  {σ : Finset _ // σ ∈ memoryRipsComplex vertices encode scale}

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory Opposite
open scoped Simplicial NNReal

universe u v

section GenericNerveContraction

/-- The canonical terminal morphism from the nerve of a small category `C` to `Δ[0]`. -/
def nerveTerminalFrom (C : Type u) [SmallCategory C] :
    nerve C ⟶ (Δ[0] : SSet.{u}) :=
  SSet.stdSimplex.isTerminalObj₀.from (nerve C)

/-- The constant map from `Δ[0]` into the nerve of `C` picking out a chosen object `top`. -/
def nerveConstTop (C : Type u) [SmallCategory C] (top : C) :
    (Δ[0] : SSet.{u}) ⟶ nerve C :=
  SSet.const (CategoryTheory.nerveEquiv.symm top)

/-- Including `top` and projecting to `Δ[0]` is the identity on `Δ[0]`. -/
theorem nerveConstTop_comp_nerveTerminalFrom (C : Type u) [SmallCategory C] (top : C) :
    nerveConstTop C top ≫ nerveTerminalFrom C = 𝟙 (Δ[0] : SSet.{u}) :=
  SSet.stdSimplex.ext₀

private noncomputable def nerveTerminalHomotopyApp (C : Type u) [SmallCategory C]
    (top : C) (hterm : Limits.IsTerminal top) (Δ : SimplexCategoryᵒᵖ)
    (x : ComposableArrows C Δ.unop.len) (y : (Δ[1] : SSet.{u}).obj Δ) :
    ComposableArrows C Δ.unop.len :=
  let m : Δ.unop ⟶ ⦋1⦌ := SSet.stdSimplex.objEquiv y
  { obj := fun k => if m k = 0 then x.obj k else top
    map := fun {k l} f =>
      if hl : m l = 0 then
        have hk : m k = 0 :=
          Fin.le_zero_iff.mp
            ((m.toOrderHom.monotone (leOfHom f)).trans (Fin.le_zero_iff.mpr hl))
        eqToHom (by simp [hk]) ≫ x.map f ≫ eqToHom (by simp [hl])
      else
        hterm.from _ ≫ eqToHom (by simp [hl])
    map_id := fun k => by
      dsimp
      split
      · next hk => simp [hk, x.map_id]
      · next hk =>
        have hobj : (if m k = 0 then x.obj k else top) = top := by simp [hk]
        rw [← cancel_mono (eqToHom hobj), Category.assoc, eqToHom_trans,
          eqToHom_refl, Category.comp_id, Category.id_comp]
        exact hterm.hom_ext _ _
    map_comp := fun {k l r} f g => by
      dsimp
      split
      · next hr =>
        have hl : m l = 0 :=
          Fin.le_zero_iff.mp
            ((m.toOrderHom.monotone (leOfHom g)).trans (Fin.le_zero_iff.mpr hr))
        have hk : m k = 0 :=
          Fin.le_zero_iff.mp
            ((m.toOrderHom.monotone (leOfHom f)).trans (Fin.le_zero_iff.mpr hl))
        simp [hr, hl, hk, x.map_comp]
      · next hr =>
        have hobj : (if m r = 0 then x.obj r else top) = top := by simp [hr]
        rw [← cancel_mono (eqToHom hobj)]
        simp only [Category.assoc, eqToHom_trans, eqToHom_refl, Category.comp_id]
        exact hterm.hom_ext _ _ }

/-- For any small category `C` with a terminal object `top`, the identity on `nerve C`
is simplicially homotopic to the constant map at `top`. -/
noncomputable def nerveTerminalHomotopy (C : Type u) [SmallCategory C]
    (top : C) (hterm : Limits.IsTerminal top) :
    SSet.Homotopy (𝟙 (nerve C)) (nerveTerminalFrom C ≫ nerveConstTop C top) where
  h :=
    { app := fun Δ => ↾fun p => nerveTerminalHomotopyApp C top hterm Δ p.1 p.2
      naturality := fun Δ Δ' g => by
        ext ⟨x, y⟩
        change nerveTerminalHomotopyApp C top hterm Δ'
            ((nerve C).map g x) ((Δ[1] : SSet.{u}).map g y) =
          (nerve C).map g (nerveTerminalHomotopyApp C top hterm Δ x y)
        refine ComposableArrows.ext ?_ ?_
        · intro k
          rfl
        · intro i hi
          let fL : (⟨i, by omega⟩ : Fin (Δ'.unop.len + 1)) ⟶ ⟨i + 1, by omega⟩ :=
            homOfLE (by simp)
          let fR : g.unop ⟨i, by omega⟩ ⟶ g.unop ⟨i + 1, by omega⟩ :=
            homOfLE (g.unop.toOrderHom.monotone (leOfHom fL))
          let x₀ : ComposableArrows C Δ.unop.len := x
          let x' : ComposableArrows C Δ'.unop.len := (nerve C).map g x
          let y' : (Δ[1] : SSet.{u}).obj Δ' := (Δ[1] : SSet.{u}).map g y
          change (nerveTerminalHomotopyApp C top hterm Δ' x' y').map fL =
            eqToHom rfl ≫ (nerveTerminalHomotopyApp C top hterm Δ x₀ y).map fR ≫ eqToHom rfl
          simp only [eqToHom_refl, Category.id_comp, Category.comp_id]
          dsimp [nerveTerminalHomotopyApp]
          by_cases h1 :
              (SSet.stdSimplex.objEquiv y) (g.unop ⟨i + 1, by omega⟩) = 0
          · have h1L :
                (SSet.stdSimplex.objEquiv y') ⟨i + 1, by omega⟩ = 0 :=
              h1
            rw [dite_eq_left_of_eq_true (eq_true h1L), dite_eq_left_of_eq_true (eq_true h1)]
            rfl
          · have h1L :
                (SSet.stdSimplex.objEquiv y') ⟨i + 1, by omega⟩ ≠ 0 :=
              h1
            rw [dite_eq_right_of_eq_false (eq_false h1L),
              dite_eq_right_of_eq_false (eq_false h1)]
            have hobj :
                (if (SSet.stdSimplex.objEquiv y') ⟨i + 1, by omega⟩ = 0
                  then x'.obj ⟨i + 1, by omega⟩ else top) = top :=
              ite_eq_right_iff.mpr (fun h => absurd h h1L)
            apply (cancel_mono (eqToHom hobj)).mp
            simp only [Category.assoc, eqToHom_trans, eqToHom_refl, Category.comp_id]
            exact hterm.hom_ext _ _ }
  h₀ := by
    ext ⟨⟨n⟩⟩ x
    change nerveTerminalHomotopyApp C top hterm (op ⦋n⦌) x
        (SSet.ι₀.app (op ⦋n⦌) x).2 = x
    refine ComposableArrows.ext ?_ ?_
    · intro k
      change (if (0 : Fin 2) = 0 then x.obj k else top) = x.obj k
      rfl
    · intro i hi
      dsimp [ComposableArrows.map', nerveTerminalHomotopyApp]
      split
      · simp
      · next hne =>
        change (0 : Fin 2) ≠ 0 at hne
        exact False.elim (hne rfl)
  h₁ := by
    ext ⟨⟨n⟩⟩ x
    change nerveTerminalHomotopyApp C top hterm (op ⦋n⦌) x
        (SSet.ι₁.app (op ⦋n⦌) x).2 =
      (nerveTerminalFrom C ≫ nerveConstTop C top).app (op ⦋n⦌) x
    refine ComposableArrows.ext ?_ ?_
    · intro k
      change (if (1 : Fin 2) = 0 then x.obj k else top) = top
      rfl
    · intro i hi
      dsimp [ComposableArrows.map', nerveTerminalHomotopyApp]
      split
      · next heq =>
        change (1 : Fin 2) = 0 at heq
        exact False.elim (by cases heq)
      · next hne =>
        have hobj :
            (if (SSet.stdSimplex.objEquiv (SSet.ι₁.app (op ⦋n⦌) x).2)
                ⟨i + 1, Nat.succ_lt_succ hi⟩ = 0
              then x.obj ⟨i + 1, Nat.succ_lt_succ hi⟩ else top) = top :=
          ite_eq_right_iff.mpr (fun h => absurd h hne)
        rw [← cancel_mono (eqToHom hobj)]
        simp only [Category.assoc, eqToHom_trans, eqToHom_refl, Category.comp_id]
        exact hterm.hom_ext _ _
  rel := by
    ext Δ p
    exact p.1.2.elim

/-- The terminal morphism `nerveTerminalFrom C : nerve C ⟶ Δ[0]` induces an isomorphism
on simplicial homology in every degree `k` whenever `C` has a terminal object. -/
theorem nerve_homologyMap_terminalFrom_isIso (C : Type u) [SmallCategory C]
    (top : C) (hterm : Limits.IsTerminal top) (R : AddCommGrpCat.{u}) (k : ℕ) :
    IsIso (SSet.homologyMap (nerveTerminalFrom C) R k) := by
  refine ⟨⟨SSet.homologyMap (nerveConstTop C top) R k, ?_, ?_⟩⟩
  · have hhom := (nerveTerminalHomotopy C top hterm).congr_homologyMap R k
    rw [SSet.homologyMap_id, SSet.homologyMap_comp] at hhom
    exact hhom.symm
  · rw [← SSet.homologyMap_comp, nerveConstTop_comp_nerveTerminalFrom, SSet.homologyMap_id]

/-- Simplicial homology of `nerve C` is isomorphic to that of `Δ[0]` in every degree `k`
when `C` has a terminal object. -/
noncomputable def nerve_homology_iso_stdSimplexZero (C : Type u) [SmallCategory C]
    (top : C) (hterm : Limits.IsTerminal top) (R : AddCommGrpCat.{u}) (k : ℕ) :
    (nerve C).homology R k ≅ (Δ[0] : SSet.{u}).homology R k :=
  @asIso _ _ _ _ (SSet.homologyMap (nerveTerminalFrom C) R k)
    (nerve_homologyMap_terminalFrom_isIso C top hterm R k)

/-- The 0-simplex `Δ[0]` has simplicial dimension `< 1`. -/
theorem stdSimplexZero_hasDimensionLT_one :
    SSet.HasDimensionLT (Δ[0] : SSet.{u}) 1 := by
  have e : (Δ[0] : SSet.{u}) ≅ 𝟙_ SSet.{u} :=
    SSet.stdSimplex.isTerminalObj₀.{u}.uniqueUpToIso
      CartesianMonoidalCategory.isTerminalTensorUnit
  exact (SSet.hasDimensionLT_iff_of_iso e 1).mpr
    (inferInstanceAs (SSet.HasDimensionLE (𝟙_ SSet.{u}) 0))

/-- All higher simplicial homology groups (`1 ≤ k`) of `nerve C` vanish when `C` has a
terminal object. -/
theorem nerve_higher_homology_isZero (C : Type u) [SmallCategory C]
    (top : C) (hterm : Limits.IsTerminal top) (R : AddCommGrpCat.{u})
    {k : ℕ} (hk : 1 ≤ k) :
    Limits.IsZero ((nerve C).homology R k) := by
  have : SSet.HasDimensionLT (Δ[0] : SSet.{u}) 1 := stdSimplexZero_hasDimensionLT_one
  have hz : Limits.IsZero ((Δ[0] : SSet.{u}).homology R k) :=
    SSet.isZero_homology_of_hasDimensionLT (Δ[0] : SSet.{u}) R k 1 hk
  exact hz.of_iso (nerve_homology_iso_stdSimplexZero C top hterm R k)

end GenericNerveContraction

section RipsFaceNerveHomotopy

/-- Above the point-cloud diameter (for a nonempty vertex set), the face-poset nerve
at `scale` contracts simplicially to its canonical full-vertex face `memoryRipsFacePosetTop`. -/
noncomputable def memoryRipsFaceNerve_contractionHomotopy_of_diameter_le
    {V : Type u} {X : Type v} [DecidableEq V] [PseudoMetricSpace X]
    (vertices : Finset V) (encode : V → X) {scale : ℝ≥0}
    (hvertices : vertices.Nonempty)
    (hscale : memoryRipsDiameter vertices encode ≤ scale) :
    SSet.Homotopy
      (𝟙 ((memoryRipsFaceNerveFiltration vertices encode).obj scale))
      (nerveTerminalFrom (memoryRipsFacePoset vertices encode scale) ≫
        nerveConstTop (memoryRipsFacePoset vertices encode scale)
          (memoryRipsFacePosetTop vertices encode hvertices hscale)) :=
  nerveTerminalHomotopy (memoryRipsFacePoset vertices encode scale)
    (memoryRipsFacePosetTop vertices encode hvertices hscale)
    (Limits.IsTerminal.ofUniqueHom
      (fun σ => homOfLE (memoryRipsFacePoset_le_top vertices encode hvertices hscale σ))
      (fun _ _ => Subsingleton.elim _ _))

/-- The constant inclusion at `memoryRipsFacePosetTop` is a section of the terminal
projection to `Δ[0]`. -/
theorem memoryRipsFaceNerve_retraction_section_of_diameter_le
    {V : Type u} {X : Type v} [DecidableEq V] [PseudoMetricSpace X]
    (vertices : Finset V) (encode : V → X) {scale : ℝ≥0}
    (hvertices : vertices.Nonempty)
    (hscale : memoryRipsDiameter vertices encode ≤ scale) :
    nerveConstTop (memoryRipsFacePoset vertices encode scale)
        (memoryRipsFacePosetTop vertices encode hvertices hscale) ≫
      nerveTerminalFrom (memoryRipsFacePoset vertices encode scale) =
        𝟙 (Δ[0] : SSet.{u}) :=
  nerveConstTop_comp_nerveTerminalFrom (memoryRipsFacePoset vertices encode scale)
    (memoryRipsFacePosetTop vertices encode hvertices hscale)

/-- Above the point-cloud diameter, the simplicial homology of the Rips face-poset nerve
is isomorphic in every degree `k` to that of the 0-simplex `Δ[0]`. -/
noncomputable def memoryRipsFaceNerve_homology_iso_point_of_diameter_le
    {V : Type u} {X : Type v} [DecidableEq V] [PseudoMetricSpace X]
    (vertices : Finset V) (encode : V → X) {scale : ℝ≥0}
    (hvertices : vertices.Nonempty)
    (hscale : memoryRipsDiameter vertices encode ≤ scale) (k : ℕ) :
    (memoryRipsFaceNerveHomology vertices encode k).obj scale ≅
      (Δ[0] : SSet.{u}).homology (AddCommGrpCat.of (ULift.{u} ℤ)) k :=
  nerve_homology_iso_stdSimplexZero (memoryRipsFacePoset vertices encode scale)
    (memoryRipsFacePosetTop vertices encode hvertices hscale)
    (Limits.IsTerminal.ofUniqueHom
      (fun σ => homOfLE (memoryRipsFacePoset_le_top vertices encode hvertices hscale σ))
      (fun _ _ => Subsingleton.elim _ _))
    (AddCommGrpCat.of (ULift.{u} ℤ)) k

/-- The full subcategory of nonnegative scales at or above the finite
point-cloud diameter. -/
def memoryRipsDiameterTail {V : Type u} {X : Type v}
    [DecidableEq V] [PseudoMetricSpace X]
    (vertices : Finset V) (encode : V → X) : ObjectProperty ℝ≥0 :=
  fun scale => memoryRipsDiameter vertices encode ≤ scale

/-- The homology persistence module restricted to scales at or above the
diameter bound. -/
noncomputable def memoryRipsFaceNerveHomologyDiameterTail
    {V : Type u} {X : Type v} [DecidableEq V] [PseudoMetricSpace X]
    (vertices : Finset V) (encode : V → X) (k : ℕ) :
    (memoryRipsDiameterTail vertices encode).FullSubcategory ⥤ AddCommGrpCat.{u} :=
  (memoryRipsDiameterTail vertices encode).ι ⋙
    memoryRipsFaceNerveHomology vertices encode k

/-- On the diameter tail, the face-poset nerve diagram has a natural terminal
projection to the constant point nerve. Naturality holds because every map
into the terminal simplicial set `Δ[0]` is unique. -/
def memoryRipsFaceNerveDiameterTail_terminalMap
    {V : Type u} {X : Type v} [DecidableEq V] [PseudoMetricSpace X]
    (vertices : Finset V) (encode : V → X) :
    ((memoryRipsDiameterTail vertices encode).ι ⋙
      memoryRipsFaceNerveFiltration vertices encode) ⟶
      (Functor.const (memoryRipsDiameterTail vertices encode).FullSubcategory).obj
        (Δ[0] : SSet.{u}) where
  app scale := nerveTerminalFrom (memoryRipsFacePoset vertices encode scale.1)
  naturality := by
    intro r s f
    exact SSet.stdSimplex.isTerminalObj₀.hom_ext _ _

/-- Applying simplicial homology to the terminal projections gives a natural
transformation from the tail homology module to the constant point homology
module. -/
noncomputable def memoryRipsFaceNerveHomologyDiameterTail_terminalMap
    {V : Type u} {X : Type v} [DecidableEq V] [PseudoMetricSpace X]
    (vertices : Finset V) (encode : V → X) (k : ℕ) :
    memoryRipsFaceNerveHomologyDiameterTail vertices encode k ⟶
      ((Functor.const (memoryRipsDiameterTail vertices encode).FullSubcategory).obj
        (Δ[0] : SSet.{u})) ⋙
        SSet.homologyFunctor (AddCommGrpCat.of (ULift.{u} ℤ)) k :=
  Functor.whiskerRight
    (memoryRipsFaceNerveDiameterTail_terminalMap vertices encode)
    (SSet.homologyFunctor (AddCommGrpCat.of (ULift.{u} ℤ)) k)

/-- Every component of the diameter-tail terminal homology map is an
isomorphism, since the nonempty Rips face poset has a terminal full face. -/
theorem memoryRipsFaceNerveHomologyDiameterTail_terminalMap_app_isIso
    {V : Type u} {X : Type v} [DecidableEq V] [PseudoMetricSpace X]
    (vertices : Finset V) (encode : V → X) (k : ℕ)
    (hvertices : vertices.Nonempty)
    (scale : (memoryRipsDiameterTail vertices encode).FullSubcategory) :
    IsIso ((memoryRipsFaceNerveHomologyDiameterTail_terminalMap
      vertices encode k).app scale) := by
  change IsIso (SSet.homologyMap
    (nerveTerminalFrom (memoryRipsFacePoset vertices encode scale.1))
    (AddCommGrpCat.of (ULift.{u} ℤ)) k)
  exact nerve_homologyMap_terminalFrom_isIso
    (memoryRipsFacePoset vertices encode scale.1)
    (memoryRipsFacePosetTop vertices encode hvertices scale.2)
    (Limits.IsTerminal.ofUniqueHom
      (fun σ => homOfLE (memoryRipsFacePoset_le_top vertices encode
        hvertices scale.2 σ))
      (fun _ _ => Subsingleton.elim _ _))
    (AddCommGrpCat.of (ULift.{u} ℤ)) k

/-- The entire simplicial-homology persistence module stabilizes on the
diameter tail: it is naturally isomorphic to the constant module whose value
is the homology of `Δ[0]`. This strengthens pointwise tail isomorphisms to a
diagram-level statement. -/
noncomputable def memoryRipsFaceNerveHomologyDiameterTail_iso_constant
    {V : Type u} {X : Type v} [DecidableEq V] [PseudoMetricSpace X]
    (vertices : Finset V) (encode : V → X) (k : ℕ)
    (hvertices : vertices.Nonempty) :
    memoryRipsFaceNerveHomologyDiameterTail vertices encode k ≅
      ((Functor.const (memoryRipsDiameterTail vertices encode).FullSubcategory).obj
        (Δ[0] : SSet.{u})) ⋙
        SSet.homologyFunctor (AddCommGrpCat.of (ULift.{u} ℤ)) k := by
  let α := memoryRipsFaceNerveHomologyDiameterTail_terminalMap vertices encode k
  letI : ∀ scale, IsIso (α.app scale) := fun scale =>
    memoryRipsFaceNerveHomologyDiameterTail_terminalMap_app_isIso
      vertices encode k hvertices scale
  exact NatIso.ofComponents (fun scale => asIso (α.app scale)) (by
    intro r s f
    exact α.naturality f)

/-- Above the point-cloud diameter, all higher simplicial homology groups (`0 < k`)
of the Rips face-poset nerve are zero objects in `AddCommGrpCat`. -/
theorem memoryRipsFaceNerve_higher_homology_isZero_of_diameter_le
    {V : Type u} {X : Type v} [DecidableEq V] [PseudoMetricSpace X]
    (vertices : Finset V) (encode : V → X) {scale : ℝ≥0}
    (hvertices : vertices.Nonempty)
    (hscale : memoryRipsDiameter vertices encode ≤ scale) {k : ℕ} (hk : 0 < k) :
    Limits.IsZero ((memoryRipsFaceNerveHomology vertices encode k).obj scale) := by
  obtain ⟨top', ⟨hterm'⟩⟩ :=
    memoryRipsFacePoset_terminal_of_diameter_le vertices encode hvertices hscale
  exact nerve_higher_homology_isZero (memoryRipsFacePoset vertices encode scale)
    top' hterm' (AddCommGrpCat.of (ULift.{u} ℤ)) hk

/-- Above the point-cloud diameter, all higher simplicial homology groups (`0 < k`)
of the Rips face-poset nerve are subsingletons. -/
theorem memoryRipsFaceNerve_higher_homology_subsingleton_of_diameter_le
    {V : Type u} {X : Type v} [DecidableEq V] [PseudoMetricSpace X]
    (vertices : Finset V) (encode : V → X) {scale : ℝ≥0}
    (hvertices : vertices.Nonempty)
    (hscale : memoryRipsDiameter vertices encode ≤ scale) {k : ℕ} (hk : 0 < k) :
    Subsingleton ((memoryRipsFaceNerveHomology vertices encode k).obj scale) :=
  AddCommGrpCat.isZero_iff_subsingleton.mp
    (memoryRipsFaceNerve_higher_homology_isZero_of_diameter_le
      vertices encode hvertices hscale hk)

/-- Above the point-cloud diameter, every element of a higher simplicial homology group
(`0 < k`) of the Rips face-poset nerve equals zero. -/
theorem memoryRipsFaceNerve_higher_homology_eq_zero_of_diameter_le
    {V : Type u} {X : Type v} [DecidableEq V] [PseudoMetricSpace X]
    (vertices : Finset V) (encode : V → X) {scale : ℝ≥0}
    (hvertices : vertices.Nonempty)
    (hscale : memoryRipsDiameter vertices encode ≤ scale) {k : ℕ} (hk : 0 < k)
    (x : (memoryRipsFaceNerveHomology vertices encode k).obj scale) :
    x = 0 := by
  have : Subsingleton ((memoryRipsFaceNerveHomology vertices encode k).obj scale) :=
    memoryRipsFaceNerve_higher_homology_subsingleton_of_diameter_le
      vertices encode hvertices hscale hk
  exact Subsingleton.elim x 0

end RipsFaceNerveHomotopy

end SelfReference.AgentMemoryTopology.PointCloud
