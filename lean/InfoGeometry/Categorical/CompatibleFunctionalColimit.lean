/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/

import Mathlib.Algebra.Category.ModuleCat.FilteredColimits
import InfoGeometry.Canonical.Cl11TensorInductiveLimitTopologicalTrace
set_option autoImplicit false

/-!
# Linear functionals on sequential module colimits

This file constructs a Mathlib cocone from a compatible family of linear maps
and uses the colimit universal property to obtain its unique extension.  The
carrier and stage maps are the categorical colimit and its canonical maps.
-/

namespace InfoGeometry.Categorical.CompatibleFunctionalColimit

open CategoryTheory CategoryTheory.Limits

universe u

variable {R : Type u} [Ring R]

/-- A compatible family of linear maps on a sequential module diagram defines
an actual cocone with target the regular module. -/
def functionalCocone (F : ℕ ⥤ ModuleCat.{u} R)
    (ω : ∀ n, F.obj n →ₗ[R] R)
    (hω : ∀ i j (f : i ⟶ j),
      ω j ∘ₗ ModuleCat.Hom.hom (F.map f) = ω i) : Cocone F := by
  refine Cocone.mk (ModuleCat.of R R) ?_
  refine { app := fun n => ModuleCat.ofHom (ω n)
           naturality := ?_ }
  intro i j f
  ext x
  exact congrArg (fun ℓ : F.obj i →ₗ[R] R => ℓ x) (hω i j f)

/-- The unique linear map from the Mathlib colimit whose restrictions are a
given compatible family of stage maps. -/
noncomputable def extendFunctional (F : ℕ ⥤ ModuleCat.{u} R)
    (ω : ∀ n, F.obj n →ₗ[R] R)
    (hω : ∀ i j (f : i ⟶ j),
      ω j ∘ₗ ModuleCat.Hom.hom (F.map f) = ω i) :
    colimit F ⟶ ModuleCat.of R R :=
  colimit.desc F (functionalCocone F ω hω)

/-- The extension agrees with the prescribed functional on each stage. -/
@[simp] theorem extendFunctional_fac (F : ℕ ⥤ ModuleCat.{u} R)
    (ω : ∀ n, F.obj n →ₗ[R] R)
    (hω : ∀ i j (f : i ⟶ j),
      ω j ∘ₗ ModuleCat.Hom.hom (F.map f) = ω i) (n : ℕ) :
    colimit.ι F n ≫ extendFunctional F ω hω =
      ModuleCat.ofHom (ω n) := by
  exact colimit.ι_desc (functionalCocone F ω hω) n

/-- Any other linear map with the same restrictions is equal to the
constructed extension. -/
theorem extendFunctional_unique (F : ℕ ⥤ ModuleCat.{u} R)
    (ω : ∀ n, F.obj n →ₗ[R] R)
    (hω : ∀ i j (f : i ⟶ j),
      ω j ∘ₗ ModuleCat.Hom.hom (F.map f) = ω i)
    (g : colimit F ⟶ ModuleCat.of R R)
    (hg : ∀ n, colimit.ι F n ≫ g = ModuleCat.ofHom (ω n)) :
    g = extendFunctional F ω hω := by
  apply colimit.hom_ext
  intro n
  exact (hg n).trans (extendFunctional_fac F ω hω n).symm

/-! ## The concrete binary matrix tower -/

open InfoGeometry.Canonical.Cl11TensorInductiveLimitTopologicalTrace
open InfoGeometry.Canonical.CliffordCARTopologicalColimit
open InfoGeometry.Clifford.Cl11TensorTower
open InfoGeometry.Clifford.Cl11MarkovJonesEngine

/-- The finite real matrix stages and their algebra embeddings, regarded as a
diagram in Mathlib's category of real modules. -/
noncomputable def cl11ModuleDiagram : ℕ ⥤ ModuleCat.{0} ℝ where
  obj n := ModuleCat.of ℝ (MatStage n)
  map f := ModuleCat.ofHom (bondAlgHom _ _ (leOfHom f)).toLinearMap
  map_id n := by
    apply ModuleCat.hom_ext
    simp [bondAlgHom_refl]
  map_comp f g := by
    apply ModuleCat.hom_ext
    simpa using congrArg
      (fun e : MatStage _ →ₐ[ℝ] MatStage _ => e.toLinearMap)
      (bondAlgHom_trans _ _ _ (leOfHom f) (leOfHom g))

/-- The normalized trace is compatible with every arrow of the matrix
tower, by the finite trace-stability theorem. -/
theorem cl11NormalizedTrace_compatible (i j : ℕ) (f : i ⟶ j) :
    normalizedTraceLinear j ∘ₗ
      ModuleCat.Hom.hom ((cl11ModuleDiagram).map f) = normalizedTraceLinear i := by
  ext A
  change normalizedTrace j (bondAlgHom i j (leOfHom f) A) = normalizedTrace i A
  exact normalizedTrace_bondAlgHom i j (leOfHom f) A

/-- The normalized finite Markov traces extend to a linear map on the actual
Mathlib colimit of the real module diagram. -/
noncomputable def cl11NormalizedTraceOnModuleColimit :
    colimit cl11ModuleDiagram ⟶ ModuleCat.of ℝ ℝ :=
  extendFunctional cl11ModuleDiagram normalizedTraceLinear
    cl11NormalizedTrace_compatible

/-- Restriction of the colimit trace to stage `n` is the concrete normalized
matrix trace. -/
theorem cl11NormalizedTraceOnModuleColimit_stage (n : ℕ) :
    colimit.ι cl11ModuleDiagram n ≫ cl11NormalizedTraceOnModuleColimit =
      ModuleCat.ofHom (normalizedTraceLinear n) := by
  exact extendFunctional_fac cl11ModuleDiagram normalizedTraceLinear
    cl11NormalizedTrace_compatible n

/-- The concrete trace extension is the only module map with these stage
restrictions. -/
theorem cl11NormalizedTraceOnModuleColimit_unique
    (g : colimit cl11ModuleDiagram ⟶ ModuleCat.of ℝ ℝ)
    (hg : ∀ n, colimit.ι cl11ModuleDiagram n ≫ g =
      ModuleCat.ofHom (normalizedTraceLinear n)) :
    g = cl11NormalizedTraceOnModuleColimit := by
  exact extendFunctional_unique cl11ModuleDiagram normalizedTraceLinear
    cl11NormalizedTrace_compatible g hg

end InfoGeometry.Categorical.CompatibleFunctionalColimit
