/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import InfoGeometry.Modular.ColimitGNS
import InfoGeometry.OperatorAlgebra.GNSMathlibBridge
import InfoGeometry.OperatorAlgebra.PositiveLinearMapGNSVacuum
import InfoGeometry.Canonical.CStarAlgebraStateColimit
import InfoGeometry.Canonical.FilteredGNSRepresentation
import InfoGeometry.Canonical.FilteredGNSTomitaModularForm
import InfoGeometry.Canonical.FilteredGNSHilbertColimit
import InfoGeometry.Canonical.FilteredGNSHilbertNontrivial
import InfoGeometry.Canonical.FilteredGNSGlobalStageRepresentation
import InfoGeometry.Canonical.FilteredGNSAlgebraicColimitRepresentation
import InfoGeometry.Canonical.FilteredGNSColimitRepresentation
import InfoGeometry.Canonical.FilteredGNSVacuumReadback
import InfoGeometry.Canonical.GNSModuleConcreteColimitEquivWave13
import Mathlib.Analysis.Normed.Operator.Extend
import Mathlib.Analysis.CStarAlgebra.Hom

/-!
# GNS Directed Systems and Hilbert-Space Colimit Representation

This module realizes all three layers of the `E1` GNS inductive-limit archetype:

1. **Single-stage `ColimitGNS` ↔ Mathlib `PreGNS` / `GNS` bridge**: equips
   `InfoGeometry.Modular.ColimitGNS.GNSCarrier` with a positive-definite inner product
   matching Mathlib's `PositiveLinearMap.PreGNS` slot convention `ω (star x * y)`,
   identifies `gnsNullSubmodule` with the kernel of `gnsOrbitMap`, constructs the
   dense-range linear isometry `colimitGNSToGNS` intertwining `gnsRepOp` and
   `gnsStarAlgHom` and preserving cyclic vectors, and establishes the unitary
   equivalences `GNSCarrier ≃ₗᵢ[ℂ] SeparationQuotient PreGNS`,
   `GNSCarrier ≃ₗ[ℂ] LinearMap.range gnsOrbitMap`, and
   `UniformSpace.Completion GNSCarrier ≃ₗᵢ[ℂ] s.functional.GNS`.
2. **Directed systems & state-preserving stage isometries**: constructs
   `stageGNSIsometry` from any `hcompat : ∀ a, ωB.functional (f a) = ωA.functional a`,
   connects it to `FilteredGNSTomitaModularForm.filteredGNSLinearIsometry`, proves
   cyclic-vector preservation, `LinearIsometry` intertwining, identity/composition
   functoriality, and defines the cocone stage isometries `coconeStageGNSIsometry`.
3. **Global limit `Ainf` cocone & `GNSHilbertColimit` unitary equivalence**: constructs
   the unconditional isometric Hilbert-colimit descent `coconeGNSHilbertDescent`,
   states the explicit density predicates `DenseAlgebraCoconeData` and
   `DenseCoconeGNSData`, proves `denseCoconeGNSData_of_denseAlgebraCocone`, derives
   the unitary equivalence `gnsHilbertColimitEquivCoconeGNS` and global limit
   representation `coconeLimitGNSRepresentation` (`π_∞`), and provides the general
   `LinearMap.extendOfNorm` extension `denseCoconeAlgebraicExtension` and limit
   state `denseCoconeLimitState` for dense injective cocones.
-/

noncomputable section

set_option autoImplicit false
set_option synthInstance.maxHeartbeats 80000

namespace InfoGeometry.Canonical.GNSColimitRepresentation

open CStarStateColimit.Native
open CStarStateColimit.Native.FilteredGNS
open CStarStateColimit.Native.FilteredGNSTomitaModularForm
open CStarStateColimit.Native.FilteredGNSHilbertColimit
open CStarStateColimit.Native.FilteredGNSHilbertNontrivial
open CStarStateColimit.Native.FilteredGNSTailRepresentation
open CStarStateColimit.Native.FilteredGNSGlobalStageRepresentation
open CStarStateColimit.Native.FilteredGNSAlgebraicColimitRepresentation
open CStarStateColimit.Native.FilteredGNSColimit
open CStarStateColimit.Native.FilteredGNSVacuumReadback
open CStarStateColimit.Native.FilteredGNSModuleConcreteColimitEquiv
open CStarStateColimit.Native.FilteredStarAlgebraDirectLimit
open InfoGeometry.Canonical.FilteredIsometricInnerProductColimit
open InfoGeometry.Canonical.FilteredIsometricHilbertCompletion
open InfoGeometry.Modular
open InfoGeometry.OperatorAlgebra
open scoped InnerProductSpace ComplexOrder

/-! =========================================================================
    Section 1 (E1.1): Single-Stage ColimitGNS ↔ Mathlib PreGNS / GNS Bridge
    ========================================================================= -/

section SingleStageBridge

variable {A : Type*} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]

/-- Package a normalized positive linear functional on a unital `CStarAlgebra`
as a `ColimitGNS.GNSState`. -/
def toColimitGNSState (f : A →ₚ[ℂ] ℂ) (hf : f 1 = 1) : ColimitGNS.GNSState A where
  toLinearMap := f.toLinearMap
  normalized := hf
  star_inv := fun x => map_star f x
  left_ideal_null := fun a x hx y => by
    simpa [star_mul, mul_assoc] using hx (star a * y)

/-- Convert a native `State A` into a `ColimitGNS.GNSState A`. -/
def stateToColimitGNSState (s : State A) : ColimitGNS.GNSState A :=
  toColimitGNSState s.functional s.normalized

@[simp] theorem toColimitGNSState_apply (f : A →ₚ[ℂ] ℂ) (hf : f 1 = 1) (x : A) :
    (toColimitGNSState f hf) x = f x :=
  rfl

@[simp] theorem stateToColimitGNSState_apply (s : State A) (x : A) :
    (stateToColimitGNSState s) x = s.functional x :=
  rfl

/-- On a `CStarAlgebra`, membership in `ColimitGNS.gnsNullSubmodule` reduces via
Cauchy–Schwarz to vanishing of the quadratic form `s.functional (star x * x)`. -/
theorem mem_gnsNullSubmodule_iff (s : State A) (x : A) :
    x ∈ ColimitGNS.gnsNullSubmodule (stateToColimitGNSState s) ↔
      s.functional (star x * x) = 0 := by
  constructor
  · intro hx
    exact hx x
  · intro hx y
    have hcs := PositiveLinearMap.norm_map_star_mul_le s.functional y x
    rw [hx, norm_zero, Real.sqrt_zero, mul_zero] at hcs
    exact norm_le_zero_iff.mp hcs

/-- The `ColimitGNS` null submodule coincides with the kernel of the completed GNS
orbit map `a ↦ (s.functional.toPreGNS a : s.functional.GNS)`. -/
theorem gnsNullSubmodule_eq_ker_orbitMap (s : State A) :
    ColimitGNS.gnsNullSubmodule (stateToColimitGNSState s) =
      LinearMap.ker (PositiveLinearMapGNSVacuum.gnsOrbitMap s.functional) := by
  ext x
  rw [mem_gnsNullSubmodule_iff, LinearMap.mem_ker,
    PositiveLinearMapGNSVacuum.gnsOrbitMap_eq_completionEmbedding]
  constructor
  · intro hx
    have hsq : ‖s.functional.toPreGNS x‖ ^ 2 = (0 : ℝ) := by
      have hc : (‖s.functional.toPreGNS x‖ ^ 2 : ℂ) = 0 := by
        rw [PositiveLinearMap.preGNS_norm_sq s.functional (s.functional.toPreGNS x)]
        simpa [PositiveLinearMap.ofPreGNS_toPreGNS] using hx
      exact_mod_cast hc
    have hnorm : ‖(s.functional.toPreGNS x : s.functional.GNS)‖ = 0 := by
      rw [UniformSpace.Completion.norm_coe]
      exact sq_eq_zero_iff.mp hsq
    exact norm_eq_zero.mp hnorm
  · intro hx
    have hnorm : ‖s.functional.toPreGNS x‖ = 0 := by
      have hc : ‖(s.functional.toPreGNS x : s.functional.GNS)‖ = 0 := by
        rw [hx, norm_zero]
      simpa [UniformSpace.Completion.norm_coe] using hc
    have hsq : (‖s.functional.toPreGNS x‖ ^ 2 : ℂ) = 0 := by
      rw [hnorm]
      norm_num
    rw [PositiveLinearMap.preGNS_norm_sq s.functional (s.functional.toPreGNS x)] at hsq
    simpa [PositiveLinearMap.ofPreGNS_toPreGNS] using hsq

/-- Positive-definite inner-product core on `ColimitGNS.GNSCarrier (stateToColimitGNSState s)`
using the identical slot orientation `s.functional (star x * y)`. -/
@[instance_reducible]
def colimitGNSInnerCore (s : State A) :
    InnerProductSpace.Core ℂ (ColimitGNS.GNSCarrier (stateToColimitGNSState s)) where
  inner := ColimitGNS.gnsInner (stateToColimitGNSState s)
  conj_inner_symm := by
    intro v w
    obtain ⟨x, rfl⟩ :=
      Submodule.Quotient.mk_surjective (ColimitGNS.gnsNullSubmodule (stateToColimitGNSState s)) v
    obtain ⟨y, rfl⟩ :=
      Submodule.Quotient.mk_surjective (ColimitGNS.gnsNullSubmodule (stateToColimitGNSState s)) w
    change star (ColimitGNS.gnsInner (stateToColimitGNSState s)
        (ColimitGNS.gnsProj (stateToColimitGNSState s) y)
        (ColimitGNS.gnsProj (stateToColimitGNSState s) x)) =
      ColimitGNS.gnsInner (stateToColimitGNSState s)
        (ColimitGNS.gnsProj (stateToColimitGNSState s) x)
        (ColimitGNS.gnsProj (stateToColimitGNSState s) y)
    rw [ColimitGNS.gnsInner_proj, ColimitGNS.gnsInner_proj]
    change star (s.functional (star y * x)) = s.functional (star x * y)
    rw [← map_star s.functional, star_mul, star_star]
  re_inner_nonneg := by
    intro v
    obtain ⟨x, rfl⟩ :=
      Submodule.Quotient.mk_surjective (ColimitGNS.gnsNullSubmodule (stateToColimitGNSState s)) v
    change 0 ≤ (ColimitGNS.gnsInner (stateToColimitGNSState s)
      (ColimitGNS.gnsProj (stateToColimitGNSState s) x)
      (ColimitGNS.gnsProj (stateToColimitGNSState s) x)).re
    rw [ColimitGNS.gnsInner_proj]
    have hnonneg : (0 : ℂ) ≤ s.functional (star x * x) :=
      map_nonneg s.functional (star_mul_self_nonneg x)
    exact (Complex.nonneg_iff.mp hnonneg).1
  add_left := by
    intro u v w
    obtain ⟨x, rfl⟩ :=
      Submodule.Quotient.mk_surjective (ColimitGNS.gnsNullSubmodule (stateToColimitGNSState s)) u
    obtain ⟨y, rfl⟩ :=
      Submodule.Quotient.mk_surjective (ColimitGNS.gnsNullSubmodule (stateToColimitGNSState s)) v
    obtain ⟨z, rfl⟩ :=
      Submodule.Quotient.mk_surjective (ColimitGNS.gnsNullSubmodule (stateToColimitGNSState s)) w
    change ColimitGNS.gnsInner (stateToColimitGNSState s)
        (ColimitGNS.gnsProj (stateToColimitGNSState s) x +
          ColimitGNS.gnsProj (stateToColimitGNSState s) y)
        (ColimitGNS.gnsProj (stateToColimitGNSState s) z) =
      ColimitGNS.gnsInner (stateToColimitGNSState s)
        (ColimitGNS.gnsProj (stateToColimitGNSState s) x)
        (ColimitGNS.gnsProj (stateToColimitGNSState s) z) +
      ColimitGNS.gnsInner (stateToColimitGNSState s)
        (ColimitGNS.gnsProj (stateToColimitGNSState s) y)
        (ColimitGNS.gnsProj (stateToColimitGNSState s) z)
    rw [← (ColimitGNS.gnsProj (stateToColimitGNSState s)).map_add,
      ColimitGNS.gnsInner_proj, ColimitGNS.gnsInner_proj, ColimitGNS.gnsInner_proj]
    simp [star_add, add_mul, map_add]
  smul_left := by
    intro v w c
    obtain ⟨x, rfl⟩ :=
      Submodule.Quotient.mk_surjective (ColimitGNS.gnsNullSubmodule (stateToColimitGNSState s)) v
    obtain ⟨y, rfl⟩ :=
      Submodule.Quotient.mk_surjective (ColimitGNS.gnsNullSubmodule (stateToColimitGNSState s)) w
    change ColimitGNS.gnsInner (stateToColimitGNSState s)
        (c • ColimitGNS.gnsProj (stateToColimitGNSState s) x)
        (ColimitGNS.gnsProj (stateToColimitGNSState s) y) =
      star c * ColimitGNS.gnsInner (stateToColimitGNSState s)
        (ColimitGNS.gnsProj (stateToColimitGNSState s) x)
        (ColimitGNS.gnsProj (stateToColimitGNSState s) y)
    rw [← (ColimitGNS.gnsProj (stateToColimitGNSState s)).map_smul,
      ColimitGNS.gnsInner_proj, ColimitGNS.gnsInner_proj]
    simp [star_smul]
  definite := by
    intro v hv
    obtain ⟨x, rfl⟩ :=
      Submodule.Quotient.mk_surjective (ColimitGNS.gnsNullSubmodule (stateToColimitGNSState s)) v
    have hv' : ColimitGNS.gnsInner (stateToColimitGNSState s)
        (ColimitGNS.gnsProj (stateToColimitGNSState s) x)
        (ColimitGNS.gnsProj (stateToColimitGNSState s) x) = 0 := hv
    rw [ColimitGNS.gnsInner_proj] at hv'
    have hx : s.functional (star x * x) = 0 := hv'
    have hxmem : x ∈ ColimitGNS.gnsNullSubmodule (stateToColimitGNSState s) :=
      (mem_gnsNullSubmodule_iff s x).mpr hx
    exact (Submodule.Quotient.mk_eq_zero _).mpr hxmem

scoped instance (priority := high) colimitGNSNormedAddCommGroup (s : State A) :
    NormedAddCommGroup (ColimitGNS.GNSCarrier (stateToColimitGNSState s)) :=
  InnerProductSpace.Core.toNormedAddCommGroup (𝕜 := ℂ)
    (F := ColimitGNS.GNSCarrier (stateToColimitGNSState s))
    (cd := colimitGNSInnerCore s)

scoped instance (priority := high) colimitGNSSeminormedAddCommGroup (s : State A) :
    SeminormedAddCommGroup (ColimitGNS.GNSCarrier (stateToColimitGNSState s)) :=
  (colimitGNSNormedAddCommGroup s).toSeminormedAddCommGroup

scoped instance (priority := high) colimitGNSUniformSpace (s : State A) :
    UniformSpace (ColimitGNS.GNSCarrier (stateToColimitGNSState s)) :=
  (colimitGNSSeminormedAddCommGroup s).toPseudoMetricSpace.toUniformSpace

scoped instance (priority := high) colimitGNSTopologicalSpace (s : State A) :
    TopologicalSpace (ColimitGNS.GNSCarrier (stateToColimitGNSState s)) :=
  (colimitGNSUniformSpace s).toTopologicalSpace

scoped instance (priority := high) colimitGNSInnerProductSpace (s : State A) :
    InnerProductSpace ℂ (ColimitGNS.GNSCarrier (stateToColimitGNSState s)) :=
  InnerProductSpace.ofCore (colimitGNSInnerCore s).toCore

@[simp] theorem colimitGNS_inner_eq_gnsInner (s : State A)
    (v w : ColimitGNS.GNSCarrier (stateToColimitGNSState s)) :
    ⟪v, w⟫_ℂ = ColimitGNS.gnsInner (stateToColimitGNSState s) v w :=
  rfl

/-- Explicit verification that `ColimitGNS.gnsInner` and Mathlib's `PreGNS` inner
product share the identical slot orientation `ω (star a * b)`. -/
theorem colimitGNS_inner_eq_preGNS (s : State A) (a b : A) :
    ColimitGNS.gnsInner (stateToColimitGNSState s)
        (ColimitGNS.gnsProj (stateToColimitGNSState s) a)
        (ColimitGNS.gnsProj (stateToColimitGNSState s) b) =
      ⟪s.functional.toPreGNS a, s.functional.toPreGNS b⟫_ℂ := by
  rw [ColimitGNS.gnsInner_proj, PositiveLinearMap.preGNS_inner_def]
  simp [PositiveLinearMap.ofPreGNS_toPreGNS]
  rfl

/-- Linear map embedding the algebraic GNS quotient `ColimitGNS.GNSCarrier` into
Mathlib's completed GNS Hilbert space `s.functional.GNS`. -/
def colimitGNSToGNSLinear (s : State A) :
    ColimitGNS.GNSCarrier (stateToColimitGNSState s) →ₗ[ℂ] s.functional.GNS :=
  Submodule.liftQ (ColimitGNS.gnsNullSubmodule (stateToColimitGNSState s))
    (PositiveLinearMapGNSVacuum.gnsOrbitMap s.functional)
    (by
      intro x hx
      rw [← gnsNullSubmodule_eq_ker_orbitMap s]
      exact hx)

@[simp] theorem colimitGNSToGNSLinear_proj (s : State A) (a : A) :
    colimitGNSToGNSLinear s (ColimitGNS.gnsProj (stateToColimitGNSState s) a) =
      (s.functional.toPreGNS a : s.functional.GNS) :=
  rfl

/-- The canonical complex linear isometry from `ColimitGNS.GNSCarrier` into
Mathlib's completed GNS Hilbert space `s.functional.GNS`. -/
def colimitGNSToGNS (s : State A) :
    ColimitGNS.GNSCarrier (stateToColimitGNSState s) →ₗᵢ[ℂ] s.functional.GNS :=
  (colimitGNSToGNSLinear s).isometryOfInner (by
    intro v w
    obtain ⟨x, rfl⟩ :=
      Submodule.Quotient.mk_surjective (ColimitGNS.gnsNullSubmodule (stateToColimitGNSState s)) v
    obtain ⟨y, rfl⟩ :=
      Submodule.Quotient.mk_surjective (ColimitGNS.gnsNullSubmodule (stateToColimitGNSState s)) w
    rw [colimitGNS_inner_eq_gnsInner]
    change ⟪colimitGNSToGNSLinear s (ColimitGNS.gnsProj (stateToColimitGNSState s) x),
        colimitGNSToGNSLinear s (ColimitGNS.gnsProj (stateToColimitGNSState s) y)⟫_ℂ =
      ColimitGNS.gnsInner (stateToColimitGNSState s)
        (ColimitGNS.gnsProj (stateToColimitGNSState s) x)
        (ColimitGNS.gnsProj (stateToColimitGNSState s) y)
    rw [colimitGNSToGNSLinear_proj, colimitGNSToGNSLinear_proj,
      UniformSpace.Completion.inner_coe, colimitGNS_inner_eq_preGNS])

@[simp] theorem colimitGNSToGNS_proj (s : State A) (a : A) :
    colimitGNSToGNS s (ColimitGNS.gnsProj (stateToColimitGNSState s) a) =
      (s.functional.toPreGNS a : s.functional.GNS) :=
  rfl

theorem colimitGNSToGNS_inner (s : State A)
    (v w : ColimitGNS.GNSCarrier (stateToColimitGNSState s)) :
    ⟪colimitGNSToGNS s v, colimitGNSToGNS s w⟫_ℂ =
      ColimitGNS.gnsInner (stateToColimitGNSState s) v w := by
  rw [(colimitGNSToGNS s).inner_map_map, colimitGNS_inner_eq_gnsInner]

/-- `colimitGNSToGNS` sends the `ColimitGNS` cyclic vector `[1]` to
`GNSMathlibBridge.cyclicVector`. -/
theorem colimitGNSToGNS_cyclicVector (s : State A) :
    colimitGNSToGNS s (ColimitGNS.gnsCyclicVector (stateToColimitGNSState s)) =
      GNSMathlibBridge.cyclicVector s.functional :=
  rfl

/-- `colimitGNSToGNS` intertwines the algebraic GNS representation `gnsRepOp`
with Mathlib's bounded GNS representation `gnsStarAlgHom`. -/
theorem colimitGNSToGNS_rep (s : State A) (a : A)
    (v : ColimitGNS.GNSCarrier (stateToColimitGNSState s)) :
    colimitGNSToGNS s (ColimitGNS.gnsRepOp (stateToColimitGNSState s) a v) =
      s.functional.gnsStarAlgHom a (colimitGNSToGNS s v) := by
  obtain ⟨x, rfl⟩ :=
    Submodule.Quotient.mk_surjective (ColimitGNS.gnsNullSubmodule (stateToColimitGNSState s)) v
  change colimitGNSToGNS s
      (ColimitGNS.gnsRepOp (stateToColimitGNSState s) a
        (ColimitGNS.gnsProj (stateToColimitGNSState s) x)) =
    s.functional.gnsStarAlgHom a
      (colimitGNSToGNS s (ColimitGNS.gnsProj (stateToColimitGNSState s) x))
  rw [ColimitGNS.gnsRep_apply, colimitGNSToGNS_proj, colimitGNSToGNS_proj]
  simp [PositiveLinearMap.gnsStarAlgHom,
    PositiveLinearMap.gnsNonUnitalStarAlgHom_apply_coe,
    PositiveLinearMap.leftMulMapPreGNS]

/-- `colimitGNSToGNS` has dense range in `s.functional.GNS`. -/
theorem colimitGNSToGNS_denseRange (s : State A) :
    DenseRange (colimitGNSToGNS s) := by
  apply (PositiveLinearMapGNSVacuum.gnsOrbitMap_denseRange s.functional).mono
  rintro y ⟨a, rfl⟩
  exact ⟨ColimitGNS.gnsProj (stateToColimitGNSState s) a, colimitGNSToGNS_proj s a⟩

/-- `ColimitGNS.GNSCarrier` is complex-linearly equivalent to the image of the GNS
orbit map `gnsOrbitMap` inside `s.functional.GNS`. -/
def colimitGNS_equiv_preGNS (s : State A) :
    ColimitGNS.GNSCarrier (stateToColimitGNSState s) ≃ₗ[ℂ]
      LinearMap.range (PositiveLinearMapGNSVacuum.gnsOrbitMap s.functional) :=
  let T : ColimitGNS.GNSCarrier (stateToColimitGNSState s) →ₗ[ℂ] s.functional.GNS :=
    (colimitGNSToGNS s).toLinearMap
  have hTinj : Function.Injective T := (colimitGNSToGNS s).injective
  let e₁ := LinearEquiv.ofInjective T hTinj
  have hrange :
      LinearMap.range T =
        LinearMap.range (PositiveLinearMapGNSVacuum.gnsOrbitMap s.functional) := by
    ext y
    constructor
    · rintro ⟨v, rfl⟩
      obtain ⟨a, rfl⟩ :=
        Submodule.Quotient.mk_surjective (ColimitGNS.gnsNullSubmodule (stateToColimitGNSState s)) v
      exact ⟨a, (colimitGNSToGNS_proj s a).symm⟩
    · rintro ⟨a, rfl⟩
      exact ⟨ColimitGNS.gnsProj (stateToColimitGNSState s) a, colimitGNSToGNS_proj s a⟩
  e₁.trans (LinearEquiv.ofEq _ _ hrange)

/-- Pre-completion unitary equivalence between `ColimitGNS.GNSCarrier` and the
separation quotient `SeparationQuotient s.functional.PreGNS`. -/
def colimitGNS_equiv_separationQuotient (s : State A) :
    ColimitGNS.GNSCarrier (stateToColimitGNSState s) ≃ₗᵢ[ℂ]
      SeparationQuotient s.functional.PreGNS :=
  let fwd : ColimitGNS.GNSCarrier (stateToColimitGNSState s) →ₗ[ℂ]
      SeparationQuotient s.functional.PreGNS :=
    Submodule.liftQ (ColimitGNS.gnsNullSubmodule (stateToColimitGNSState s))
      ((SeparationQuotient.mkCLM ℂ s.functional.PreGNS).toLinearMap.comp
        s.functional.toPreGNS.toLinearMap)
      (by
        intro x hx
        rw [LinearMap.mem_ker, LinearMap.comp_apply, ContinuousLinearMap.coe_coe,
          SeparationQuotient.mkCLM_apply]
        rw [← norm_eq_zero, SeparationQuotient.norm_mk]
        have hfx : s.functional (star x * x) = 0 := (mem_gnsNullSubmodule_iff s x).mp hx
        have hsq : (‖s.functional.toPreGNS x‖ ^ 2 : ℂ) = 0 := by
          rw [PositiveLinearMap.preGNS_norm_sq s.functional (s.functional.toPreGNS x)]
          simpa [PositiveLinearMap.ofPreGNS_toPreGNS] using hfx
        have hsqR : ‖s.functional.toPreGNS x‖ ^ 2 = (0 : ℝ) := by exact_mod_cast hsq
        exact sq_eq_zero_iff.mp hsqR)
  have hinner :
      ∀ v w : ColimitGNS.GNSCarrier (stateToColimitGNSState s),
        ⟪fwd v, fwd w⟫_ℂ = ⟪v, w⟫_ℂ := by
    intro v w
    obtain ⟨x, rfl⟩ :=
      Submodule.Quotient.mk_surjective (ColimitGNS.gnsNullSubmodule (stateToColimitGNSState s)) v
    obtain ⟨y, rfl⟩ :=
      Submodule.Quotient.mk_surjective (ColimitGNS.gnsNullSubmodule (stateToColimitGNSState s)) w
    rw [colimitGNS_inner_eq_gnsInner]
    change ⟪SeparationQuotient.mk (s.functional.toPreGNS x),
        SeparationQuotient.mk (s.functional.toPreGNS y)⟫_ℂ =
      ColimitGNS.gnsInner (stateToColimitGNSState s)
        (ColimitGNS.gnsProj (stateToColimitGNSState s) x)
        (ColimitGNS.gnsProj (stateToColimitGNSState s) y)
    rw [SeparationQuotient.inner_mk_mk, colimitGNS_inner_eq_preGNS]
  let fwdIso : ColimitGNS.GNSCarrier (stateToColimitGNSState s) →ₗᵢ[ℂ]
      SeparationQuotient s.functional.PreGNS :=
    fwd.isometryOfInner hinner
  have hsurj : Function.Surjective fwdIso := by
    intro q
    obtain ⟨y, rfl⟩ := SeparationQuotient.surjective_mk q
    obtain ⟨a, rfl⟩ := s.functional.toPreGNS.surjective y
    refine ⟨ColimitGNS.gnsProj (stateToColimitGNSState s) a, ?_⟩
    rfl
  LinearIsometryEquiv.ofSurjective fwdIso hsurj

/-- Completed unitary equivalence `UniformSpace.Completion GNSCarrier ≃ₗᵢ[ℂ] s.functional.GNS`. -/
def colimitGNSCompletionEquivGNS (s : State A) :
    UniformSpace.Completion (ColimitGNS.GNSCarrier (stateToColimitGNSState s)) ≃ₗᵢ[ℂ]
      s.functional.GNS :=
  let f : UniformSpace.Completion (ColimitGNS.GNSCarrier (stateToColimitGNSState s)) →ₗᵢ[ℂ]
      s.functional.GNS :=
    (colimitGNSToGNS s).fromCompletion
  have hdense : DenseRange f := by
    apply (colimitGNSToGNS_denseRange s).mono
    rintro y ⟨v, rfl⟩
    exact ⟨(v : UniformSpace.Completion (ColimitGNS.GNSCarrier (stateToColimitGNSState s))),
      LinearIsometry.fromCompletion_apply_coe (colimitGNSToGNS s) v⟩
  have hclosed : IsClosed (Set.range f) :=
    f.isometry.antilipschitzWith.isClosed_range f.isometry.lipschitzWith.uniformContinuous
  have hsurj : Function.Surjective f := fun y => hdense.induction (fun _ hx => hx) hclosed y
  LinearIsometryEquiv.ofSurjective f hsurj

@[simp] theorem colimitGNSCompletionEquivGNS_coe (s : State A)
    (v : ColimitGNS.GNSCarrier (stateToColimitGNSState s)) :
    colimitGNSCompletionEquivGNS s
        (v : UniformSpace.Completion (ColimitGNS.GNSCarrier (stateToColimitGNSState s))) =
      colimitGNSToGNS s v :=
  LinearIsometry.fromCompletion_apply_coe (colimitGNSToGNS s) v

theorem colimitGNSCompletionEquivGNS_cyclicVector (s : State A) :
    colimitGNSCompletionEquivGNS s
        ((ColimitGNS.gnsCyclicVector (stateToColimitGNSState s) :
          ColimitGNS.GNSCarrier (stateToColimitGNSState s)) :
          UniformSpace.Completion (ColimitGNS.GNSCarrier (stateToColimitGNSState s))) =
      GNSMathlibBridge.cyclicVector s.functional := by
  rw [colimitGNSCompletionEquivGNS_coe, colimitGNSToGNS_cyclicVector]

end SingleStageBridge

/-! =========================================================================
    Section 2 (E1.2): Directed Systems & State-Preserving Stage Isometries
    ========================================================================= -/

section DirectedStageIsometries

universe u

/-- A state-preserving unital `*-homomorphism` `f : A →⋆ₐ[ℂ] B` with
`∀ a, ωB.functional (f a) = ωA.functional a` induces a canonical complex linear
isometry `ωA.functional.GNS →ₗᵢ[ℂ] ωB.functional.GNS`. -/
def stageGNSIsometry {A B : Type u}
    [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
    [CStarAlgebra B] [PartialOrder B] [StarOrderedRing B]
    (f : A →⋆ₐ[ℂ] B) (ωA : State A) (ωB : State B)
    (hcompat : ∀ a : A, ωB.functional (f a) = ωA.functional a) :
    ωA.functional.GNS →ₗᵢ[ℂ] ωB.functional.GNS :=
  have hstate : ωA = ωB.restrict f :=
    State.ext (PositiveLinearMap.ext (fun a => (hcompat a).symm))
  LinearIsometry.mk
    ((gnsMapCLM f ωB).toLinearMap.comp (stateGNSLinearIsometry hstate).toLinearMap)
    (fun x => by
      have hdist := (gnsMap_isometry f ωB).dist_eq (stateGNSLinearIsometry hstate x) 0
      have hzero : gnsMap f ωB 0 = 0 := by
        simpa only [gnsMapCLM_apply] using (gnsMapCLM f ωB).map_zero
      calc
        ‖((gnsMapCLM f ωB).toLinearMap.comp (stateGNSLinearIsometry hstate).toLinearMap) x‖ =
            ‖gnsMap f ωB (stateGNSLinearIsometry hstate x)‖ :=
          congrArg norm (gnsMapCLM_apply f ωB (stateGNSLinearIsometry hstate x))
        _ = dist (gnsMap f ωB (stateGNSLinearIsometry hstate x)) (gnsMap f ωB 0) := by
            rw [hzero, dist_zero_right]
        _ = dist (stateGNSLinearIsometry hstate x) 0 := hdist
        _ = ‖stateGNSLinearIsometry hstate x‖ := dist_zero_right _
        _ = ‖x‖ := (stateGNSLinearIsometry hstate).norm_map x)

theorem gnsStageIsometry_norm_eq {A B : Type u}
    [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
    [CStarAlgebra B] [PartialOrder B] [StarOrderedRing B]
    (f : A →⋆ₐ[ℂ] B) (ωA : State A) (ωB : State B)
    (hcompat : ∀ a : A, ωB.functional (f a) = ωA.functional a)
    (x : ωA.functional.GNS) :
    ‖stageGNSIsometry f ωA ωB hcompat x‖ = ‖x‖ :=
  (stageGNSIsometry f ωA ωB hcompat).norm_map x

theorem stageGNSIsometry_inner_eq {A B : Type u}
    [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
    [CStarAlgebra B] [PartialOrder B] [StarOrderedRing B]
    (f : A →⋆ₐ[ℂ] B) (ωA : State A) (ωB : State B)
    (hcompat : ∀ a : A, ωB.functional (f a) = ωA.functional a)
    (x y : ωA.functional.GNS) :
    ⟪stageGNSIsometry f ωA ωB hcompat x, stageGNSIsometry f ωA ωB hcompat y⟫_ℂ = ⟪x, y⟫_ℂ :=
  (stageGNSIsometry f ωA ωB hcompat).inner_map_map x y

@[simp] theorem stageGNSIsometry_toPreGNS {A B : Type u}
    [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
    [CStarAlgebra B] [PartialOrder B] [StarOrderedRing B]
    (f : A →⋆ₐ[ℂ] B) (ωA : State A) (ωB : State B)
    (hcompat : ∀ a : A, ωB.functional (f a) = ωA.functional a)
    (a : A) :
    stageGNSIsometry f ωA ωB hcompat (ωA.functional.toPreGNS a : ωA.functional.GNS) =
      (ωB.functional.toPreGNS (f a) : ωB.functional.GNS) := by
  change gnsMapCLM f ωB
      (stateGNSLinearIsometry _ (ωA.functional.toPreGNS a : ωA.functional.GNS)) =
    (ωB.functional.toPreGNS (f a) : ωB.functional.GNS)
  rw [gnsMapCLM_apply, stateGNSLinearIsometry_apply, stateGNSCast_toPreGNS, gnsMap_toPreGNS]

theorem stageGNSIsometry_cyclicVector {A B : Type u}
    [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
    [CStarAlgebra B] [PartialOrder B] [StarOrderedRing B]
    (f : A →⋆ₐ[ℂ] B) (ωA : State A) (ωB : State B)
    (hcompat : ∀ a : A, ωB.functional (f a) = ωA.functional a) :
    stageGNSIsometry f ωA ωB hcompat (GNSMathlibBridge.cyclicVector ωA.functional) =
      GNSMathlibBridge.cyclicVector ωB.functional := by
  change stageGNSIsometry f ωA ωB hcompat (ωA.functional.toPreGNS 1 : ωA.functional.GNS) =
    (ωB.functional.toPreGNS 1 : ωB.functional.GNS)
  rw [stageGNSIsometry_toPreGNS, map_one]

theorem stageGNSIsometry_intertwines {A B : Type u}
    [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
    [CStarAlgebra B] [PartialOrder B] [StarOrderedRing B]
    (f : A →⋆ₐ[ℂ] B) (ωA : State A) (ωB : State B)
    (hcompat : ∀ a : A, ωB.functional (f a) = ωA.functional a)
    (a : A) (x : ωA.functional.GNS) :
    stageGNSIsometry f ωA ωB hcompat (ωA.functional.gnsStarAlgHom a x) =
      ωB.functional.gnsStarAlgHom (f a) (stageGNSIsometry f ωA ωB hcompat x) := by
  have hstate : ωA = ωB.restrict f :=
    State.ext (PositiveLinearMap.ext (fun b => (hcompat b).symm))
  change gnsMapCLM f ωB
      (stateGNSLinearIsometry hstate (ωA.functional.gnsStarAlgHom a x)) =
    ωB.functional.gnsStarAlgHom (f a) (gnsMapCLM f ωB (stateGNSLinearIsometry hstate x))
  rw [gnsMapCLM_apply, gnsMapCLM_apply, stateGNSLinearIsometry_apply, stateGNSLinearIsometry_apply]
  cases hstate
  exact congrFun (gnsMap_intertwines f ωB a) x

theorem stageGNSIsometry_state_recovery {A B : Type u}
    [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
    [CStarAlgebra B] [PartialOrder B] [StarOrderedRing B]
    (f : A →⋆ₐ[ℂ] B) (ωA : State A) (ωB : State B)
    (hcompat : ∀ a : A, ωB.functional (f a) = ωA.functional a)
    (a : A) :
    ⟪stageGNSIsometry f ωA ωB hcompat (GNSMathlibBridge.cyclicVector ωA.functional),
      ωB.functional.gnsStarAlgHom (f a)
        (stageGNSIsometry f ωA ωB hcompat (GNSMathlibBridge.cyclicVector ωA.functional))⟫_ℂ =
      ωA.functional a := by
  rw [stageGNSIsometry_cyclicVector]
  rw [GNSMathlibBridge.cyclicVector_inner_gnsStarAlgHom]
  exact hcompat a

section FilteredSystem

variable {I : Type u} [Preorder I]
variable (Stage : I → Type u)
variable [∀ i, CStarAlgebra (Stage i)]
variable [∀ i, PartialOrder (Stage i)]
variable [∀ i, StarOrderedRing (Stage i)]
variable (sys : ContinuousStarInductiveSystem Stage)
variable (ω : ContinuousStarInductiveSystem.CompatibleStateFamily Stage sys)

/-- Directed-system stage isometry `V_{ij} : H_{ω_i} →ₗᵢ[ℂ] H_{ω_j}` reusing
`FilteredGNSTomitaModularForm.filteredGNSLinearIsometry`. -/
def filteredStageGNSIsometry {i j : I} (hij : i ≤ j) :
    (ω.state i).functional.GNS →ₗᵢ[ℂ] (ω.state j).functional.GNS :=
  filteredGNSLinearIsometry Stage sys ω hij

/-- `filteredStageGNSIsometry` agrees strictly with `stageGNSIsometry` constructed
from the explicit transition compatibility `ω.eval_transition hij`. -/
theorem filteredStageGNSIsometry_eq_stageGNSIsometry {i j : I} (hij : i ≤ j) :
    filteredStageGNSIsometry Stage sys ω hij =
      stageGNSIsometry (sys.map hij) (ω.state i) (ω.state j)
        (fun a => ω.eval_transition Stage sys hij a) := by
  ext x
  have hfun :
      (filteredStageGNSIsometry Stage sys ω hij :
          (ω.state i).functional.GNS → (ω.state j).functional.GNS) =
        stageGNSIsometry (sys.map hij) (ω.state i) (ω.state j)
          (fun a => ω.eval_transition Stage sys hij a) := by
    apply UniformSpace.Completion.denseRange_coe.equalizer
    · exact (filteredStageGNSIsometry Stage sys ω hij).continuous
    · exact (stageGNSIsometry (sys.map hij) (ω.state i) (ω.state j)
        (fun a => ω.eval_transition Stage sys hij a)).continuous
    · funext y
      obtain ⟨a, rfl⟩ := (ω.state i).functional.toPreGNS.surjective y
      change filteredGNSLinearIsometry Stage sys ω hij
          ((ω.state i).functional.toPreGNS a : (ω.state i).functional.GNS) =
        stageGNSIsometry (sys.map hij) (ω.state i) (ω.state j)
          (fun a => ω.eval_transition Stage sys hij a)
          ((ω.state i).functional.toPreGNS a : (ω.state i).functional.GNS)
      rw [filteredGNSLinearIsometry_apply, filteredGNSMap_toPreGNS, stageGNSIsometry_toPreGNS]
  exact congrFun hfun x

theorem filteredGNSLinearIsometry_cyclicVector {i j : I} (hij : i ≤ j) :
    filteredGNSLinearIsometry Stage sys ω hij
        (GNSMathlibBridge.cyclicVector (ω.state i).functional) =
      GNSMathlibBridge.cyclicVector (ω.state j).functional := by
  change filteredGNSLinearIsometry Stage sys ω hij
      ((ω.state i).functional.toPreGNS 1 : (ω.state i).functional.GNS) =
    ((ω.state j).functional.toPreGNS 1 : (ω.state j).functional.GNS)
  rw [filteredGNSLinearIsometry_apply, filteredGNSMap_toPreGNS, map_one]

theorem filteredGNSLinearIsometry_intertwines {i j : I} (hij : i ≤ j)
    (a : Stage i) (x : (ω.state i).functional.GNS) :
    filteredGNSLinearIsometry Stage sys ω hij ((ω.state i).functional.gnsStarAlgHom a x) =
      (ω.state j).functional.gnsStarAlgHom (sys.map hij a)
        (filteredGNSLinearIsometry Stage sys ω hij x) := by
  rw [filteredGNSLinearIsometry_apply, filteredGNSLinearIsometry_apply]
  exact congrFun (filteredGNSMap_intertwines Stage sys ω hij a) x

theorem filteredGNSLinearIsometry_id (i : I) :
    filteredGNSLinearIsometry Stage sys ω (le_refl i) = LinearIsometry.id := by
  ext x
  rw [filteredGNSLinearIsometry_apply]
  exact congrFun (filteredGNSMap_id Stage sys ω i) x

theorem filteredGNSLinearIsometry_comp {i j k : I} (hij : i ≤ j) (hjk : j ≤ k) :
    (filteredGNSLinearIsometry Stage sys ω hjk).comp
        (filteredGNSLinearIsometry Stage sys ω hij) =
      filteredGNSLinearIsometry Stage sys ω (le_trans hij hjk) := by
  ext x
  change filteredGNSLinearIsometry Stage sys ω hjk
      (filteredGNSLinearIsometry Stage sys ω hij x) =
    filteredGNSLinearIsometry Stage sys ω (le_trans hij hjk) x
  rw [filteredGNSLinearIsometry_apply, filteredGNSLinearIsometry_apply,
    filteredGNSLinearIsometry_apply]
  exact congrFun (filteredGNSMap_comp Stage sys ω hij hjk) x

/-- Cocone stage isometry `V_{i∞} : H_{ω_i} →ₗᵢ[ℂ] H_{Ω}` induced by a cocone leg
`cocone.ι i : Stage i →⋆ₐ[ℂ] Ainf`. -/
def coconeStageGNSIsometry {Ainf : Type u}
    [CStarAlgebra Ainf] [PartialOrder Ainf] [StarOrderedRing Ainf]
    (cocone : ContinuousStarInductiveSystem.StarInductiveCocone (Ainf := Ainf) Stage sys)
    (Ω : State Ainf) (i : I) :
    ((restrictedStateFamily Stage sys cocone Ω).state i).functional.GNS →ₗᵢ[ℂ]
      Ω.functional.GNS :=
  LinearIsometry.mk
    (gnsMapCLM (cocone.ι i) Ω).toLinearMap
    (fun x => by
      have hdist := (gnsMap_isometry (cocone.ι i) Ω).dist_eq x 0
      have hzero : gnsMap (cocone.ι i) Ω 0 = 0 := by
        simpa only [gnsMapCLM_apply] using (gnsMapCLM (cocone.ι i) Ω).map_zero
      calc
        ‖(gnsMapCLM (cocone.ι i) Ω).toLinearMap x‖ = ‖gnsMap (cocone.ι i) Ω x‖ :=
          congrArg norm (gnsMapCLM_apply (cocone.ι i) Ω x)
        _ = dist (gnsMap (cocone.ι i) Ω x) (gnsMap (cocone.ι i) Ω 0) := by
            rw [hzero, dist_zero_right]
        _ = dist x 0 := hdist
        _ = ‖x‖ := dist_zero_right x)

@[simp] theorem coconeStageGNSIsometry_apply {Ainf : Type u}
    [CStarAlgebra Ainf] [PartialOrder Ainf] [StarOrderedRing Ainf]
    (cocone : ContinuousStarInductiveSystem.StarInductiveCocone (Ainf := Ainf) Stage sys)
    (Ω : State Ainf) (i : I)
    (x : ((restrictedStateFamily Stage sys cocone Ω).state i).functional.GNS) :
    coconeStageGNSIsometry Stage sys cocone Ω i x =
      stageTargetGNSMap Stage sys cocone Ω i x :=
  rfl

end FilteredSystem

end DirectedStageIsometries

/-! =========================================================================
    Section 3 (E1.3): Global Limit `Ainf` Cocone, `GNSHilbertColimit`,
    Density Hypotheses, Unitary Equivalence, and Limit `*`-Representation `π_∞`
    ========================================================================= -/

section GlobalLimitColimit

universe u

variable {I : Type u} [Preorder I] [Nonempty I] [IsDirectedOrder I] [DecidableEq I]
variable (Stage : I → Type u)
variable [∀ i, CStarAlgebra (Stage i)]
variable [∀ i, PartialOrder (Stage i)]
variable [∀ i, StarOrderedRing (Stage i)]
variable (sys : ContinuousStarInductiveSystem Stage)
variable {Ainf : Type u}
variable [CStarAlgebra Ainf] [PartialOrder Ainf] [StarOrderedRing Ainf]

section CoconeDescent

variable (cocone : ContinuousStarInductiveSystem.StarInductiveCocone (Ainf := Ainf) Stage sys)
variable (Ω : State Ainf)

/-- Universal unital `*-homomorphism` descending from the algebraic star direct
limit to the cocone target algebra `Ainf`. -/
def coconeAlgebraicDescent :
    AlgebraicStarDirectLimit Stage sys →⋆ₐ[ℂ] Ainf :=
  liftStarAlgHom Stage sys cocone.ι
    (fun hij x => congrArg (fun f : Stage _ →⋆ₐ[ℂ] Ainf => f x) (cocone.ι_comm hij))

omit [DecidableEq I] [∀ i, PartialOrder (Stage i)] [∀ i, StarOrderedRing (Stage i)]
  [PartialOrder Ainf] [StarOrderedRing Ainf] in
@[simp] theorem coconeAlgebraicDescent_of (i : I) (a : Stage i) :
    coconeAlgebraicDescent Stage sys cocone (algebraicStarDirectLimitOf Stage sys i a) =
      cocone.ι i a :=
  liftStarAlgHom_of Stage sys cocone.ι
    (fun hij x => congrArg (fun f : Stage _ →⋆ₐ[ℂ] Ainf => f x) (cocone.ι_comm hij)) i a

/-- Algebraic linear map descending from `AlgebraicGNSHilbertColimit` to `Ω.functional.GNS`. -/
def coconeGNSHilbertDescentAlgLinear :
    AlgebraicGNSHilbertColimit Stage sys (restrictedStateFamily Stage sys cocone Ω) →ₗ[ℂ]
      Ω.functional.GNS :=
  (descendGNSColimit Stage sys cocone Ω).comp
    (nativeConcreteEquiv Stage sys (restrictedStateFamily Stage sys cocone Ω)).symm.toLinearMap

theorem coconeGNSHilbertDescentAlgLinear_norm
    (z : AlgebraicGNSHilbertColimit Stage sys (restrictedStateFamily Stage sys cocone Ω)) :
    ‖coconeGNSHilbertDescentAlgLinear Stage sys cocone Ω z‖ = ‖z‖ := by
  induction z using Module.DirectLimit.induction_on with
  | ih i x =>
      change ‖descendGNSColimit Stage sys cocone Ω
          ((nativeConcreteEquiv Stage sys (restrictedStateFamily Stage sys cocone Ω)).symm
            (stageToDirectLimitLinearMap
              (GNSStage Stage sys (restrictedStateFamily Stage sys cocone Ω))
              (filteredGNSIsometricDirectSystem Stage sys
                (restrictedStateFamily Stage sys cocone Ω))
              i x))‖ =
        ‖stageToDirectLimitLinearMap
          (GNSStage Stage sys (restrictedStateFamily Stage sys cocone Ω))
          (filteredGNSIsometricDirectSystem Stage sys
            (restrictedStateFamily Stage sys cocone Ω))
          i x‖
      rw [nativeConcreteEquiv_symm_apply_stage, descendGNSColimit_stage]
      have htarget : ‖stageTargetGNSMap Stage sys cocone Ω i x‖ = ‖x‖ := by
        have h := (gnsMap_isometry (cocone.ι i) Ω).dist_eq x 0
        have hz : gnsMap (cocone.ι i) Ω 0 = 0 := by
          simpa only [gnsMapCLM_apply] using (gnsMapCLM (cocone.ι i) Ω).map_zero
        calc
          ‖stageTargetGNSMap Stage sys cocone Ω i x‖ =
              dist (gnsMap (cocone.ι i) Ω x) (gnsMap (cocone.ι i) Ω 0) := by
                change ‖gnsMap (cocone.ι i) Ω x‖ = _
                rw [hz, dist_zero_right]
          _ = dist x 0 := h
          _ = ‖x‖ := dist_zero_right x
      have hsrc :
          ‖stageToDirectLimitLinearMap
              (GNSStage Stage sys (restrictedStateFamily Stage sys cocone Ω))
              (filteredGNSIsometricDirectSystem Stage sys
                (restrictedStateFamily Stage sys cocone Ω))
              i x‖ = ‖x‖ :=
        (stageToDirectLimitLinearIsometry
          (GNSStage Stage sys (restrictedStateFamily Stage sys cocone Ω))
          (filteredGNSIsometricDirectSystem Stage sys
            (restrictedStateFamily Stage sys cocone Ω))
          i).norm_map x
      rw [htarget, hsrc]

/-- Unconditional complex linear isometry descending from the completed GNS Hilbert
colimit `GNSHilbertColimit` into the target GNS space `Ω.functional.GNS`. -/
def coconeGNSHilbertDescent :
    GNSHilbertColimit Stage sys (restrictedStateFamily Stage sys cocone Ω) →ₗᵢ[ℂ]
      Ω.functional.GNS :=
  (LinearIsometry.mk
    (coconeGNSHilbertDescentAlgLinear Stage sys cocone Ω)
    (coconeGNSHilbertDescentAlgLinear_norm Stage sys cocone Ω)).fromCompletion

@[simp] theorem coconeGNSHilbertDescent_stage (i : I)
    (x : GNSStage Stage sys (restrictedStateFamily Stage sys cocone Ω) i) :
    coconeGNSHilbertDescent Stage sys cocone Ω
        (gnsStageToHilbertColimit Stage sys (restrictedStateFamily Stage sys cocone Ω) i x) =
      stageTargetGNSMap Stage sys cocone Ω i x := by
  change (LinearIsometry.mk
      (coconeGNSHilbertDescentAlgLinear Stage sys cocone Ω)
      (coconeGNSHilbertDescentAlgLinear_norm Stage sys cocone Ω)).fromCompletion
      ((stageToDirectLimitLinearMap
        (GNSStage Stage sys (restrictedStateFamily Stage sys cocone Ω))
        (filteredGNSIsometricDirectSystem Stage sys
          (restrictedStateFamily Stage sys cocone Ω))
        i x :
        AlgebraicGNSHilbertColimit Stage sys (restrictedStateFamily Stage sys cocone Ω)) :
        GNSHilbertColimit Stage sys (restrictedStateFamily Stage sys cocone Ω)) =
      stageTargetGNSMap Stage sys cocone Ω i x
  rw [LinearIsometry.fromCompletion_apply_coe]
  change descendGNSColimit Stage sys cocone Ω
      ((nativeConcreteEquiv Stage sys (restrictedStateFamily Stage sys cocone Ω)).symm
        (stageToDirectLimitLinearMap
          (GNSStage Stage sys (restrictedStateFamily Stage sys cocone Ω))
          (filteredGNSIsometricDirectSystem Stage sys
            (restrictedStateFamily Stage sys cocone Ω))
          i x)) = _
  rw [nativeConcreteEquiv_symm_apply_stage, descendGNSColimit_stage]

theorem coconeGNSHilbertDescent_intertwines_algebraicColimit
    (a : AlgebraicStarDirectLimit Stage sys)
    (ξ : GNSHilbertColimit Stage sys (restrictedStateFamily Stage sys cocone Ω)) :
    coconeGNSHilbertDescent Stage sys cocone Ω
        (algebraicColimitGNSRepresentation Stage sys
          (restrictedStateFamily Stage sys cocone Ω) a ξ) =
      Ω.functional.gnsStarAlgHom (coconeAlgebraicDescent Stage sys cocone a)
        (coconeGNSHilbertDescent Stage sys cocone Ω ξ) := by
  induction a using DirectLimit.induction with
  | _ i b =>
      have halg : (⟦⟨i, b⟩⟧ : AlgebraicStarDirectLimit Stage sys) =
          algebraicStarDirectLimitOf Stage sys i b :=
        rfl
      rw [halg]
      have hfun :
          (fun z : GNSHilbertColimit Stage sys (restrictedStateFamily Stage sys cocone Ω) =>
            coconeGNSHilbertDescent Stage sys cocone Ω
              (algebraicColimitGNSRepresentation Stage sys
                (restrictedStateFamily Stage sys cocone Ω)
                (algebraicStarDirectLimitOf Stage sys i b) z)) =
            (fun z : GNSHilbertColimit Stage sys (restrictedStateFamily Stage sys cocone Ω) =>
              Ω.functional.gnsStarAlgHom
                (coconeAlgebraicDescent Stage sys cocone
                  (algebraicStarDirectLimitOf Stage sys i b))
                (coconeGNSHilbertDescent Stage sys cocone Ω z)) := by
        apply UniformSpace.Completion.denseRange_coe.equalizer
        · exact (coconeGNSHilbertDescent Stage sys cocone Ω).continuous.comp
            (algebraicColimitGNSRepresentation Stage sys
              (restrictedStateFamily Stage sys cocone Ω)
              (algebraicStarDirectLimitOf Stage sys i b)).continuous
        · exact (Ω.functional.gnsStarAlgHom
              (coconeAlgebraicDescent Stage sys cocone
                (algebraicStarDirectLimitOf Stage sys i b))).continuous.comp
            (coconeGNSHilbertDescent Stage sys cocone Ω).continuous
        · funext z
          induction z using Module.DirectLimit.induction_on with
          | ih j x =>
              obtain ⟨k, hik, hjk⟩ := exists_ge_ge i j
              have hstage :
                  (stageToDirectLimitLinearMap
                      (GNSStage Stage sys (restrictedStateFamily Stage sys cocone Ω))
                      (filteredGNSIsometricDirectSystem Stage sys
                        (restrictedStateFamily Stage sys cocone Ω))
                      j x :
                      GNSHilbertColimit Stage sys (restrictedStateFamily Stage sys cocone Ω)) =
                    gnsStageToHilbertColimit Stage sys
                      (restrictedStateFamily Stage sys cocone Ω) k
                      (filteredGNSMap Stage sys
                        (restrictedStateFamily Stage sys cocone Ω) hjk x) := by
                change gnsStageToHilbertColimit Stage sys
                    (restrictedStateFamily Stage sys cocone Ω) j x =
                  gnsStageToHilbertColimit Stage sys
                    (restrictedStateFamily Stage sys cocone Ω) k
                    (filteredGNSMap Stage sys
                      (restrictedStateFamily Stage sys cocone Ω) hjk x)
                exact (gnsStageToHilbertColimit_transition Stage sys
                  (restrictedStateFamily Stage sys cocone Ω) hjk x).symm
              change coconeGNSHilbertDescent Stage sys cocone Ω
                  (algebraicColimitGNSRepresentation Stage sys
                    (restrictedStateFamily Stage sys cocone Ω)
                    (algebraicStarDirectLimitOf Stage sys i b)
                    ((stageToDirectLimitLinearMap
                      (GNSStage Stage sys (restrictedStateFamily Stage sys cocone Ω))
                      (filteredGNSIsometricDirectSystem Stage sys
                        (restrictedStateFamily Stage sys cocone Ω))
                      j x :
                      AlgebraicGNSHilbertColimit Stage sys
                        (restrictedStateFamily Stage sys cocone Ω)) :
                      GNSHilbertColimit Stage sys
                        (restrictedStateFamily Stage sys cocone Ω))) =
                Ω.functional.gnsStarAlgHom
                  (coconeAlgebraicDescent Stage sys cocone
                    (algebraicStarDirectLimitOf Stage sys i b))
                  (coconeGNSHilbertDescent Stage sys cocone Ω
                    ((stageToDirectLimitLinearMap
                      (GNSStage Stage sys (restrictedStateFamily Stage sys cocone Ω))
                      (filteredGNSIsometricDirectSystem Stage sys
                        (restrictedStateFamily Stage sys cocone Ω))
                      j x :
                      AlgebraicGNSHilbertColimit Stage sys
                        (restrictedStateFamily Stage sys cocone Ω)) :
                      GNSHilbertColimit Stage sys
                        (restrictedStateFamily Stage sys cocone Ω)))
              rw [hstage]
              rw [algebraicColimitGNSRepresentation_stage Stage sys
                (restrictedStateFamily Stage sys cocone Ω) b ⟨k, hik⟩]
              rw [coconeGNSHilbertDescent_stage, coconeGNSHilbertDescent_stage]
              rw [coconeAlgebraicDescent_of]
              change gnsMap (cocone.ι k) Ω
                  (((restrictedStateFamily Stage sys cocone Ω).state k).functional.gnsStarAlgHom
                    (sys.map hik b)
                    (filteredGNSMap Stage sys
                      (restrictedStateFamily Stage sys cocone Ω) hjk x)) =
                Ω.functional.gnsStarAlgHom (cocone.ι i b)
                  (gnsMap (cocone.ι k) Ω
                    (filteredGNSMap Stage sys
                      (restrictedStateFamily Stage sys cocone Ω) hjk x))
              have hcomm : cocone.ι k (sys.map hik b) = cocone.ι i b :=
                congrArg (fun f : Stage i →⋆ₐ[ℂ] Ainf => f b) (cocone.ι_comm hik)
              rw [← hcomm]
              exact congrFun (gnsMap_intertwines (cocone.ι k) Ω (sys.map hik b))
                (filteredGNSMap Stage sys (restrictedStateFamily Stage sys cocone Ω) hjk x)
      exact congrFun hfun ξ

theorem coconeGNSHilbertDescent_cyclicVector (i : I) :
    coconeGNSHilbertDescent Stage sys cocone Ω
        (globalGNSVacuum Stage sys (restrictedStateFamily Stage sys cocone Ω) i) =
      GNSMathlibBridge.cyclicVector Ω.functional := by
  unfold globalGNSVacuum
  rw [coconeGNSHilbertDescent_stage, stageTargetGNSMap_toPreGNS, map_one]
  rfl

/-- Explicit norm-density hypothesis for an algebraic cocone into `Ainf`. -/
def DenseAlgebraCoconeData : Prop :=
  Dense (⋃ i : I, Set.range (cocone.ι i))

/-- Explicit Hilbert-space stage-union density hypothesis in `Ω.functional.GNS`. -/
def DenseCoconeGNSData : Prop :=
  Dense (⋃ i : I, Set.range (stageTargetGNSMap Stage sys cocone Ω i))

omit [Nonempty I] [IsDirectedOrder I] [DecidableEq I] in
/-- Norm-density of the cocone stage union in `Ainf` implies Hilbert-space stage
density in `Ω.functional.GNS`. -/
theorem denseCoconeGNSData_of_denseAlgebraCocone
    (hdense : DenseAlgebraCoconeData Stage sys cocone) :
    DenseCoconeGNSData Stage sys cocone Ω := by
  let orbitCLM : Ainf →L[ℂ] Ω.functional.GNS :=
    LinearMap.mkContinuous
      (PositiveLinearMapGNSVacuum.gnsOrbitMap Ω.functional)
      (Real.sqrt ‖Ω.toContinuousLinearMap‖)
      (fun a => by
        have hsq : ‖PositiveLinearMapGNSVacuum.gnsOrbitMap Ω.functional a‖ ^ 2 ≤
            ‖Ω.toContinuousLinearMap‖ * ‖a‖ ^ 2 := by
          have hc : (‖PositiveLinearMapGNSVacuum.gnsOrbitMap Ω.functional a‖ ^ 2 : ℂ) =
              Ω.functional (star a * a) := by
            rw [PositiveLinearMapGNSVacuum.gnsOrbitMap_eq_completionEmbedding,
              UniformSpace.Completion.norm_coe,
              PositiveLinearMap.preGNS_norm_sq Ω.functional (Ω.functional.toPreGNS a)]
            simp [PositiveLinearMap.ofPreGNS_toPreGNS]
          have hnorm_sq : ‖PositiveLinearMapGNSVacuum.gnsOrbitMap Ω.functional a‖ ^ 2 =
              ‖Ω.functional (star a * a)‖ := by
            have h := congrArg norm hc
            rw [norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _)] at h
            exact h
          calc
            ‖PositiveLinearMapGNSVacuum.gnsOrbitMap Ω.functional a‖ ^ 2 =
                ‖Ω.functional (star a * a)‖ := hnorm_sq
            _ = ‖Ω.toContinuousLinearMap (star a * a)‖ := rfl
            _ ≤ ‖Ω.toContinuousLinearMap‖ * ‖star a * a‖ :=
              Ω.toContinuousLinearMap.le_opNorm (star a * a)
            _ ≤ ‖Ω.toContinuousLinearMap‖ * (‖star a‖ * ‖a‖) :=
              mul_le_mul_of_nonneg_left (norm_mul_le (star a) a) (norm_nonneg _)
            _ = ‖Ω.toContinuousLinearMap‖ * ‖a‖ ^ 2 := by
              rw [norm_star, sq]
        have hsqrt :
            ‖PositiveLinearMapGNSVacuum.gnsOrbitMap Ω.functional a‖ ≤
              Real.sqrt (‖Ω.toContinuousLinearMap‖ * ‖a‖ ^ 2) :=
          Real.le_sqrt_of_sq_le hsq
        rw [Real.sqrt_mul (norm_nonneg _), Real.sqrt_sq (norm_nonneg _)] at hsqrt
        exact hsqrt)
  have hcont : Continuous (PositiveLinearMapGNSVacuum.gnsOrbitMap Ω.functional) :=
    orbitCLM.continuous
  have himage :
      Dense (PositiveLinearMapGNSVacuum.gnsOrbitMap Ω.functional ''
        (⋃ i : I, Set.range (cocone.ι i))) := by
    have hcl :
        closure (PositiveLinearMapGNSVacuum.gnsOrbitMap Ω.functional ''
          (⋃ i : I, Set.range (cocone.ι i))) = Set.univ := by
      rw [Set.eq_univ_iff_forall]
      intro y
      have hy_closure : y ∈ closure (Set.range (PositiveLinearMapGNSVacuum.gnsOrbitMap Ω.functional)) :=
        (PositiveLinearMapGNSVacuum.gnsOrbitMap_denseRange Ω.functional) y
      refine closure_minimal ?_ isClosed_closure hy_closure
      rintro z ⟨a, rfl⟩
      have ha : a ∈ closure (⋃ i : I, Set.range (cocone.ι i)) := hdense a
      exact image_closure_subset_closure_image hcont ⟨a, ha, rfl⟩
    exact dense_iff_closure_eq.mpr hcl
  refine himage.mono ?_
  rintro y ⟨a, ha, rfl⟩
  rcases Set.mem_iUnion.mp ha with ⟨i, b, rfl⟩
  refine Set.mem_iUnion.mpr ⟨i,
    ((restrictedStateFamily Stage sys cocone Ω).state i).functional.toPreGNS b, ?_⟩
  rw [stageTargetGNSMap_toPreGNS]
  rfl

/-- Canonical unitary equivalence `GNSHilbertColimit ≃ₗᵢ[ℂ] Ω.functional.GNS` under
explicit density `DenseCoconeGNSData` (and `CompleteSpace` of `GNSHilbertColimit`). -/
def gnsHilbertColimitEquivCoconeGNS
    (hdense : DenseCoconeGNSData Stage sys cocone Ω) :
    GNSHilbertColimit Stage sys (restrictedStateFamily Stage sys cocone Ω) ≃ₗᵢ[ℂ]
      Ω.functional.GNS :=
  let V : GNSHilbertColimit Stage sys (restrictedStateFamily Stage sys cocone Ω) →ₗᵢ[ℂ]
      Ω.functional.GNS :=
    coconeGNSHilbertDescent Stage sys cocone Ω
  have hrangeDense : DenseRange V := by
    apply hdense.mono
    intro y hy
    rcases Set.mem_iUnion.mp hy with ⟨i, x, rfl⟩
    exact ⟨gnsStageToHilbertColimit Stage sys (restrictedStateFamily Stage sys cocone Ω) i x,
      coconeGNSHilbertDescent_stage Stage sys cocone Ω i x⟩
  have hclosed : IsClosed (Set.range V) :=
    V.isometry.antilipschitzWith.isClosed_range V.isometry.lipschitzWith.uniformContinuous
  have hsurj : Function.Surjective V := fun y => hrangeDense.induction (fun _ hx => hx) hclosed y
  LinearIsometryEquiv.ofSurjective V hsurj

@[simp] theorem gnsHilbertColimitEquivCoconeGNS_apply_stage
    (hdense : DenseCoconeGNSData Stage sys cocone Ω) (i : I)
    (x : GNSStage Stage sys (restrictedStateFamily Stage sys cocone Ω) i) :
    gnsHilbertColimitEquivCoconeGNS Stage sys cocone Ω hdense
        (gnsStageToHilbertColimit Stage sys (restrictedStateFamily Stage sys cocone Ω) i x) =
      stageTargetGNSMap Stage sys cocone Ω i x :=
  coconeGNSHilbertDescent_stage Stage sys cocone Ω i x

theorem gnsHilbertColimitEquivCoconeGNS_cyclicVector
    (hdense : DenseCoconeGNSData Stage sys cocone Ω) (i : I) :
    gnsHilbertColimitEquivCoconeGNS Stage sys cocone Ω hdense
        (globalGNSVacuum Stage sys (restrictedStateFamily Stage sys cocone Ω) i) =
      GNSMathlibBridge.cyclicVector Ω.functional :=
  coconeGNSHilbertDescent_cyclicVector Stage sys cocone Ω i

theorem gnsHilbertColimitEquivCoconeGNS_intertwines_algebraicColimit
    (hdense : DenseCoconeGNSData Stage sys cocone Ω)
    (a : AlgebraicStarDirectLimit Stage sys)
    (ξ : GNSHilbertColimit Stage sys (restrictedStateFamily Stage sys cocone Ω)) :
    gnsHilbertColimitEquivCoconeGNS Stage sys cocone Ω hdense
        (algebraicColimitGNSRepresentation Stage sys
          (restrictedStateFamily Stage sys cocone Ω) a ξ) =
      Ω.functional.gnsStarAlgHom (coconeAlgebraicDescent Stage sys cocone a)
        (gnsHilbertColimitEquivCoconeGNS Stage sys cocone Ω hdense ξ) :=
  coconeGNSHilbertDescent_intertwines_algebraicColimit Stage sys cocone Ω a ξ

theorem gnsHilbertColimitEquivCoconeGNS_intertwines_rep
    (hdense : DenseCoconeGNSData Stage sys cocone Ω) (i : I) (a : Stage i)
    (ξ : GNSHilbertColimit Stage sys (restrictedStateFamily Stage sys cocone Ω)) :
    gnsHilbertColimitEquivCoconeGNS Stage sys cocone Ω hdense
        (globalStageRepresentationStarAlgHom Stage sys
          (restrictedStateFamily Stage sys cocone Ω) i a ξ) =
      Ω.functional.gnsStarAlgHom (cocone.ι i a)
        (gnsHilbertColimitEquivCoconeGNS Stage sys cocone Ω hdense ξ) := by
  have h := gnsHilbertColimitEquivCoconeGNS_intertwines_algebraicColimit Stage sys cocone Ω hdense
    (algebraicStarDirectLimitOf Stage sys i a) ξ
  simpa only [algebraicColimitGNSRepresentation_of, coconeAlgebraicDescent_of] using h

theorem gnsHilbertColimitEquivCoconeGNS_state_recovery
    (hdense : DenseCoconeGNSData Stage sys cocone Ω) (i : I)
    (a : AlgebraicStarDirectLimit Stage sys) :
    ⟪gnsHilbertColimitEquivCoconeGNS Stage sys cocone Ω hdense
          (globalGNSVacuum Stage sys (restrictedStateFamily Stage sys cocone Ω) i),
        Ω.functional.gnsStarAlgHom (coconeAlgebraicDescent Stage sys cocone a)
          (gnsHilbertColimitEquivCoconeGNS Stage sys cocone Ω hdense
            (globalGNSVacuum Stage sys (restrictedStateFamily Stage sys cocone Ω) i))⟫_ℂ =
      Ω.functional (coconeAlgebraicDescent Stage sys cocone a) := by
  rw [gnsHilbertColimitEquivCoconeGNS_cyclicVector]
  exact GNSMathlibBridge.cyclicVector_inner_gnsStarAlgHom Ω.functional
    (coconeAlgebraicDescent Stage sys cocone a)

theorem gnsHilbertColimitEquivCoconeGNS_unique
    (hdense : DenseCoconeGNSData Stage sys cocone Ω)
    (U : GNSHilbertColimit Stage sys (restrictedStateFamily Stage sys cocone Ω) ≃ₗᵢ[ℂ]
      Ω.functional.GNS)
    (hU : ∀ i x,
      U (gnsStageToHilbertColimit Stage sys (restrictedStateFamily Stage sys cocone Ω) i x) =
        stageTargetGNSMap Stage sys cocone Ω i x) :
    U = gnsHilbertColimitEquivCoconeGNS Stage sys cocone Ω hdense := by
  ext z
  have hfun :
      (U : GNSHilbertColimit Stage sys (restrictedStateFamily Stage sys cocone Ω) →
          Ω.functional.GNS) =
        gnsHilbertColimitEquivCoconeGNS Stage sys cocone Ω hdense := by
    apply UniformSpace.Completion.denseRange_coe.equalizer
    · exact U.continuous
    · exact (gnsHilbertColimitEquivCoconeGNS Stage sys cocone Ω hdense).continuous
    · funext y
      induction y using Module.DirectLimit.induction_on with
      | ih i x =>
          change U (gnsStageToHilbertColimit Stage sys
              (restrictedStateFamily Stage sys cocone Ω) i x) =
            gnsHilbertColimitEquivCoconeGNS Stage sys cocone Ω hdense
              (gnsStageToHilbertColimit Stage sys
                (restrictedStateFamily Stage sys cocone Ω) i x)
          rw [hU i x, gnsHilbertColimitEquivCoconeGNS_apply_stage]
  exact congrFun hfun z

/-- Limit-algebra unital `*-representation` `π_∞ : Ainf →⋆ₐ[ℂ] B(GNSHilbertColimit)`
induced by unitary conjugation of `Ω.functional.gnsStarAlgHom`. -/
def coconeLimitGNSRepresentation
    (hdense : DenseCoconeGNSData Stage sys cocone Ω) :
    Ainf →⋆ₐ[ℂ]
      (GNSHilbertColimit Stage sys (restrictedStateFamily Stage sys cocone Ω) →L[ℂ]
        GNSHilbertColimit Stage sys (restrictedStateFamily Stage sys cocone Ω)) :=
  ((gnsHilbertColimitEquivCoconeGNS Stage sys cocone Ω hdense).symm.conjStarAlgEquiv.toStarAlgHom).comp
    Ω.functional.gnsStarAlgHom

theorem coconeLimitGNSRepresentation_stage
    (hdense : DenseCoconeGNSData Stage sys cocone Ω) (i : I) (a : Stage i) :
    coconeLimitGNSRepresentation Stage sys cocone Ω hdense (cocone.ι i a) =
      globalStageRepresentationStarAlgHom Stage sys
        (restrictedStateFamily Stage sys cocone Ω) i a := by
  apply continuousLinearMap_eq_of_gnsStage_eq
  intro j x
  apply (gnsHilbertColimitEquivCoconeGNS Stage sys cocone Ω hdense).injective
  have hlhs :
      gnsHilbertColimitEquivCoconeGNS Stage sys cocone Ω hdense
          (coconeLimitGNSRepresentation Stage sys cocone Ω hdense (cocone.ι i a)
            (gnsStageToHilbertColimit Stage sys
              (restrictedStateFamily Stage sys cocone Ω) j x)) =
        Ω.functional.gnsStarAlgHom (cocone.ι i a)
          (gnsHilbertColimitEquivCoconeGNS Stage sys cocone Ω hdense
            (gnsStageToHilbertColimit Stage sys
              (restrictedStateFamily Stage sys cocone Ω) j x)) := by
    change (gnsHilbertColimitEquivCoconeGNS Stage sys cocone Ω hdense)
        ((gnsHilbertColimitEquivCoconeGNS Stage sys cocone Ω hdense).symm
          (Ω.functional.gnsStarAlgHom (cocone.ι i a)
            (gnsHilbertColimitEquivCoconeGNS Stage sys cocone Ω hdense
              (gnsStageToHilbertColimit Stage sys
                (restrictedStateFamily Stage sys cocone Ω) j x)))) = _
    rw [LinearIsometryEquiv.apply_symm_apply]
  rw [hlhs, gnsHilbertColimitEquivCoconeGNS_intertwines_rep]

theorem coconeLimitGNSRepresentation_intertwines_stage
    (hdense : DenseCoconeGNSData Stage sys cocone Ω) (i : I) (a : Stage i)
    (x : GNSStage Stage sys (restrictedStateFamily Stage sys cocone Ω) i) :
    coconeLimitGNSRepresentation Stage sys cocone Ω hdense (cocone.ι i a)
        (gnsStageToHilbertColimit Stage sys (restrictedStateFamily Stage sys cocone Ω) i x) =
      gnsStageToHilbertColimit Stage sys (restrictedStateFamily Stage sys cocone Ω) i
        (((restrictedStateFamily Stage sys cocone Ω).state i).functional.gnsStarAlgHom a x) := by
  rw [coconeLimitGNSRepresentation_stage]
  rw [globalStageRepresentation_stage Stage sys (restrictedStateFamily Stage sys cocone Ω)
    a ⟨i, le_refl i⟩ x]
  simp [tailGNSOperator, tailObservable, sys.map_id]

theorem coconeLimitGNSRepresentation_state_recovery
    (hdense : DenseCoconeGNSData Stage sys cocone Ω) (i : I) (a : Ainf) :
    ⟪globalGNSVacuum Stage sys (restrictedStateFamily Stage sys cocone Ω) i,
      coconeLimitGNSRepresentation Stage sys cocone Ω hdense a
        (globalGNSVacuum Stage sys (restrictedStateFamily Stage sys cocone Ω) i)⟫_ℂ =
      Ω.functional a := by
  let U := gnsHilbertColimitEquivCoconeGNS Stage sys cocone Ω hdense
  rw [← U.inner_map_map]
  have happly :
      U (coconeLimitGNSRepresentation Stage sys cocone Ω hdense a
          (globalGNSVacuum Stage sys (restrictedStateFamily Stage sys cocone Ω) i)) =
        Ω.functional.gnsStarAlgHom a
          (U (globalGNSVacuum Stage sys (restrictedStateFamily Stage sys cocone Ω) i)) := by
    change U (U.symm (Ω.functional.gnsStarAlgHom a
        (U (globalGNSVacuum Stage sys (restrictedStateFamily Stage sys cocone Ω) i)))) = _
    rw [LinearIsometryEquiv.apply_symm_apply]
  rw [happly, gnsHilbertColimitEquivCoconeGNS_cyclicVector]
  exact GNSMathlibBridge.cyclicVector_inner_gnsStarAlgHom Ω.functional a

theorem coconeLimitGNSRepresentation_cyclic
    (hdense : DenseCoconeGNSData Stage sys cocone Ω) (i : I) :
    DenseRange (fun a : Ainf =>
      coconeLimitGNSRepresentation Stage sys cocone Ω hdense a
        (globalGNSVacuum Stage sys (restrictedStateFamily Stage sys cocone Ω) i)) := by
  let U := gnsHilbertColimitEquivCoconeGNS Stage sys cocone Ω hdense
  have hfn :
      (fun a : Ainf =>
          coconeLimitGNSRepresentation Stage sys cocone Ω hdense a
            (globalGNSVacuum Stage sys (restrictedStateFamily Stage sys cocone Ω) i)) =
        fun a : Ainf => U.symm (PositiveLinearMapGNSVacuum.gnsOrbitMap Ω.functional a) := by
    funext a
    change U.symm (Ω.functional.gnsStarAlgHom a
        (U (globalGNSVacuum Stage sys (restrictedStateFamily Stage sys cocone Ω) i))) =
      U.symm (PositiveLinearMapGNSVacuum.gnsOrbitMap Ω.functional a)
    rw [gnsHilbertColimitEquivCoconeGNS_cyclicVector]
    rw [GNSMathlibBridge.gnsStarAlgHom_apply_cyclicVector]
    rfl
  rw [hfn]
  exact U.symm.surjective.denseRange.comp
    (PositiveLinearMapGNSVacuum.gnsOrbitMap_denseRange Ω.functional) U.symm.continuous

end CoconeDescent

section GeneralDenseInjectiveCocone

variable (ω : ContinuousStarInductiveSystem.CompatibleStateFamily Stage sys)
variable (cocone : ContinuousStarInductiveSystem.StarInductiveCocone (Ainf := Ainf) Stage sys)

/-- Continuous linear extension of `algebraicColimitGNSRepresentation` along a cocone
`cocone.ι : Stage i →⋆ₐ[ℂ] Ainf`. -/
def denseCoconeAlgebraicExtensionCLM :
    Ainf →L[ℂ] (GNSHilbertColimit Stage sys ω →L[ℂ] GNSHilbertColimit Stage sys ω) :=
  (algebraicColimitGNSRepresentation Stage sys ω).toLinearMap.extendOfNorm
    (coconeAlgebraicDescent Stage sys cocone).toLinearMap

omit [DecidableEq I] [∀ i, PartialOrder (Stage i)] [∀ i, StarOrderedRing (Stage i)]
  [PartialOrder Ainf] [StarOrderedRing Ainf] in
theorem denseCoconeAlgebraicExtensionCLM_denseRange
    (hdense : DenseAlgebraCoconeData Stage sys cocone) :
    DenseRange (coconeAlgebraicDescent Stage sys cocone).toLinearMap := by
  apply hdense.mono
  intro y hy
  rcases Set.mem_iUnion.mp hy with ⟨i, a, rfl⟩
  exact ⟨algebraicStarDirectLimitOf Stage sys i a,
    coconeAlgebraicDescent_of Stage sys cocone i a⟩

omit [PartialOrder Ainf] [StarOrderedRing Ainf] in
theorem denseCoconeAlgebraicExtensionCLM_norm_bound
    (hinj : ∀ i, Function.Injective (cocone.ι i))
    (x : AlgebraicStarDirectLimit Stage sys) :
    ‖(algebraicColimitGNSRepresentation Stage sys ω).toLinearMap x‖ ≤
      1 * ‖(coconeAlgebraicDescent Stage sys cocone).toLinearMap x‖ := by
  induction x using DirectLimit.induction with
  | _ i a =>
      have halg : (⟦⟨i, a⟩⟧ : AlgebraicStarDirectLimit Stage sys) =
          algebraicStarDirectLimitOf Stage sys i a :=
        rfl
      rw [halg]
      change ‖algebraicColimitGNSRepresentation Stage sys ω
          (algebraicStarDirectLimitOf Stage sys i a)‖ ≤
        1 * ‖coconeAlgebraicDescent Stage sys cocone
          (algebraicStarDirectLimitOf Stage sys i a)‖
      rw [algebraicColimitGNSRepresentation_of, coconeAlgebraicDescent_of, one_mul]
      rw [NonUnitalStarAlgHom.norm_map (cocone.ι i) (hinj i) a]
      exact NonUnitalStarAlgHom.norm_apply_le
        (globalStageRepresentationStarAlgHom Stage sys ω i) a

omit [PartialOrder Ainf] [StarOrderedRing Ainf] in
theorem denseCoconeAlgebraicExtensionCLM_eq
    (hdense : DenseAlgebraCoconeData Stage sys cocone)
    (hinj : ∀ i, Function.Injective (cocone.ι i))
    (x : AlgebraicStarDirectLimit Stage sys) :
    denseCoconeAlgebraicExtensionCLM Stage sys ω cocone
        ((coconeAlgebraicDescent Stage sys cocone).toLinearMap x) =
      (algebraicColimitGNSRepresentation Stage sys ω).toLinearMap x :=
  LinearMap.extendOfNorm_eq
    (denseCoconeAlgebraicExtensionCLM_denseRange Stage sys cocone hdense)
    ⟨1, denseCoconeAlgebraicExtensionCLM_norm_bound Stage sys ω cocone hinj⟩ x

omit [PartialOrder Ainf] [StarOrderedRing Ainf] in
theorem denseCoconeAlgebraicExtensionCLM_one
    (hdense : DenseAlgebraCoconeData Stage sys cocone)
    (hinj : ∀ i, Function.Injective (cocone.ι i)) :
    denseCoconeAlgebraicExtensionCLM Stage sys ω cocone 1 = 1 := by
  have h1 : (1 : Ainf) = (coconeAlgebraicDescent Stage sys cocone).toLinearMap 1 :=
    (map_one (coconeAlgebraicDescent Stage sys cocone)).symm
  rw [h1, denseCoconeAlgebraicExtensionCLM_eq Stage sys ω cocone hdense hinj]
  change algebraicColimitGNSRepresentation Stage sys ω 1 = 1
  exact map_one (algebraicColimitGNSRepresentation Stage sys ω)

omit [PartialOrder Ainf] [StarOrderedRing Ainf] in
theorem denseCoconeAlgebraicExtensionCLM_algebraMap
    (hdense : DenseAlgebraCoconeData Stage sys cocone)
    (hinj : ∀ i, Function.Injective (cocone.ι i))
    (c : ℂ) :
    denseCoconeAlgebraicExtensionCLM Stage sys ω cocone (algebraMap ℂ Ainf c) =
      algebraMap ℂ (GNSHilbertColimit Stage sys ω →L[ℂ] GNSHilbertColimit Stage sys ω) c := by
  have hc : algebraMap ℂ Ainf c =
      (coconeAlgebraicDescent Stage sys cocone).toLinearMap
        (algebraMap ℂ (AlgebraicStarDirectLimit Stage sys) c) :=
    (AlgHomClass.commutes (coconeAlgebraicDescent Stage sys cocone) c).symm
  rw [hc, denseCoconeAlgebraicExtensionCLM_eq Stage sys ω cocone hdense hinj]
  change algebraicColimitGNSRepresentation Stage sys ω
      (algebraMap ℂ (AlgebraicStarDirectLimit Stage sys) c) =
    algebraMap ℂ (GNSHilbertColimit Stage sys ω →L[ℂ] GNSHilbertColimit Stage sys ω) c
  exact AlgHomClass.commutes (algebraicColimitGNSRepresentation Stage sys ω) c

omit [PartialOrder Ainf] [StarOrderedRing Ainf] in
theorem denseCoconeAlgebraicExtensionCLM_mul
    (hdense : DenseAlgebraCoconeData Stage sys cocone)
    (hinj : ∀ i, Function.Injective (cocone.ι i))
    (x y : Ainf) :
    denseCoconeAlgebraicExtensionCLM Stage sys ω cocone (x * y) =
      denseCoconeAlgebraicExtensionCLM Stage sys ω cocone x *
        denseCoconeAlgebraicExtensionCLM Stage sys ω cocone y := by
  have hde : DenseRange (coconeAlgebraicDescent Stage sys cocone).toLinearMap :=
    denseCoconeAlgebraicExtensionCLM_denseRange Stage sys cocone hdense
  have hcontT : Continuous (denseCoconeAlgebraicExtensionCLM Stage sys ω cocone) :=
    (denseCoconeAlgebraicExtensionCLM Stage sys ω cocone).continuous
  have hleft : ∀ u : Ainf,
      denseCoconeAlgebraicExtensionCLM Stage sys ω cocone (u * y) =
        denseCoconeAlgebraicExtensionCLM Stage sys ω cocone u *
          denseCoconeAlgebraicExtensionCLM Stage sys ω cocone y := by
    refine hde.induction ?_ (isClosed_eq
      (hcontT.comp (continuous_mul_const y))
      ((continuous_mul_const (denseCoconeAlgebraicExtensionCLM Stage sys ω cocone y)).comp hcontT))
    rintro _ ⟨a, rfl⟩
    have hright : ∀ v : Ainf,
        denseCoconeAlgebraicExtensionCLM Stage sys ω cocone
            ((coconeAlgebraicDescent Stage sys cocone).toLinearMap a * v) =
          denseCoconeAlgebraicExtensionCLM Stage sys ω cocone
              ((coconeAlgebraicDescent Stage sys cocone).toLinearMap a) *
            denseCoconeAlgebraicExtensionCLM Stage sys ω cocone v := by
      refine hde.induction ?_ (isClosed_eq
        (hcontT.comp (continuous_const_mul ((coconeAlgebraicDescent Stage sys cocone).toLinearMap a)))
        ((continuous_const_mul (denseCoconeAlgebraicExtensionCLM Stage sys ω cocone
          ((coconeAlgebraicDescent Stage sys cocone).toLinearMap a))).comp hcontT))
      rintro _ ⟨b, rfl⟩
      have hmul :
          (coconeAlgebraicDescent Stage sys cocone).toLinearMap a *
            (coconeAlgebraicDescent Stage sys cocone).toLinearMap b =
          (coconeAlgebraicDescent Stage sys cocone).toLinearMap (a * b) :=
        ((coconeAlgebraicDescent Stage sys cocone).map_mul a b).symm
      rw [hmul, denseCoconeAlgebraicExtensionCLM_eq Stage sys ω cocone hdense hinj,
        denseCoconeAlgebraicExtensionCLM_eq Stage sys ω cocone hdense hinj,
        denseCoconeAlgebraicExtensionCLM_eq Stage sys ω cocone hdense hinj]
      exact (algebraicColimitGNSRepresentation Stage sys ω).map_mul a b
    exact hright y
  exact hleft x

omit [PartialOrder Ainf] [StarOrderedRing Ainf] in
theorem denseCoconeAlgebraicExtensionCLM_star
    (hdense : DenseAlgebraCoconeData Stage sys cocone)
    (hinj : ∀ i, Function.Injective (cocone.ι i))
    (x : Ainf) :
    denseCoconeAlgebraicExtensionCLM Stage sys ω cocone (star x) =
      star (denseCoconeAlgebraicExtensionCLM Stage sys ω cocone x) := by
  have hde : DenseRange (coconeAlgebraicDescent Stage sys cocone).toLinearMap :=
    denseCoconeAlgebraicExtensionCLM_denseRange Stage sys cocone hdense
  have hcontT : Continuous (denseCoconeAlgebraicExtensionCLM Stage sys ω cocone) :=
    (denseCoconeAlgebraicExtensionCLM Stage sys ω cocone).continuous
  refine hde.induction ?_ (isClosed_eq (hcontT.comp continuous_star) (continuous_star.comp hcontT)) x
  rintro _ ⟨a, rfl⟩
  have hstar :
      star ((coconeAlgebraicDescent Stage sys cocone).toLinearMap a) =
        (coconeAlgebraicDescent Stage sys cocone).toLinearMap (star a) :=
    (map_star (coconeAlgebraicDescent Stage sys cocone) a).symm
  rw [hstar, denseCoconeAlgebraicExtensionCLM_eq Stage sys ω cocone hdense hinj,
    denseCoconeAlgebraicExtensionCLM_eq Stage sys ω cocone hdense hinj]
  exact map_star (algebraicColimitGNSRepresentation Stage sys ω) a

/-- Unital `*-representation` `Ainf →⋆ₐ[ℂ] B(GNSHilbertColimit Stage sys ω)` extending
`algebraicColimitGNSRepresentation` from a dense injective cocone via
`LinearMap.extendOfNorm` and `NonUnitalStarAlgHom.norm_map`. -/
def denseCoconeAlgebraicExtension
    (hdense : DenseAlgebraCoconeData Stage sys cocone)
    (hinj : ∀ i, Function.Injective (cocone.ι i)) :
    Ainf →⋆ₐ[ℂ] (GNSHilbertColimit Stage sys ω →L[ℂ] GNSHilbertColimit Stage sys ω) where
  toFun := denseCoconeAlgebraicExtensionCLM Stage sys ω cocone
  map_one' := denseCoconeAlgebraicExtensionCLM_one Stage sys ω cocone hdense hinj
  map_mul' := denseCoconeAlgebraicExtensionCLM_mul Stage sys ω cocone hdense hinj
  map_zero' := (denseCoconeAlgebraicExtensionCLM Stage sys ω cocone).map_zero
  map_add' := (denseCoconeAlgebraicExtensionCLM Stage sys ω cocone).map_add
  commutes' := denseCoconeAlgebraicExtensionCLM_algebraMap Stage sys ω cocone hdense hinj
  map_star' := denseCoconeAlgebraicExtensionCLM_star Stage sys ω cocone hdense hinj

omit [PartialOrder Ainf] [StarOrderedRing Ainf] in
@[simp] theorem denseCoconeAlgebraicExtension_stage
    (hdense : DenseAlgebraCoconeData Stage sys cocone)
    (hinj : ∀ i, Function.Injective (cocone.ι i))
    (i : I) (a : Stage i) :
    denseCoconeAlgebraicExtension Stage sys ω cocone hdense hinj (cocone.ι i a) =
      globalStageRepresentationStarAlgHom Stage sys ω i a := by
  change denseCoconeAlgebraicExtensionCLM Stage sys ω cocone (cocone.ι i a) =
    globalStageRepresentationStarAlgHom Stage sys ω i a
  have harg : cocone.ι i a =
      (coconeAlgebraicDescent Stage sys cocone).toLinearMap
        (algebraicStarDirectLimitOf Stage sys i a) :=
    (coconeAlgebraicDescent_of Stage sys cocone i a).symm
  rw [harg, denseCoconeAlgebraicExtensionCLM_eq Stage sys ω cocone hdense hinj]
  exact algebraicColimitGNSRepresentation_of Stage sys ω i a

theorem denseCoconeLimitState_monotone
    (hdense : DenseAlgebraCoconeData Stage sys cocone)
    (hinj : ∀ i, Function.Injective (cocone.ι i))
    (a b : Ainf) (hab : a ≤ b) :
    ⟪globalGNSVacuum Stage sys ω (Classical.choice inferInstance),
        denseCoconeAlgebraicExtension Stage sys ω cocone hdense hinj a
          (globalGNSVacuum Stage sys ω (Classical.choice inferInstance))⟫_ℂ ≤
      ⟪globalGNSVacuum Stage sys ω (Classical.choice inferInstance),
        denseCoconeAlgebraicExtension Stage sys ω cocone hdense hinj b
          (globalGNSVacuum Stage sys ω (Classical.choice inferInstance))⟫_ℂ := by
  let Ω₀ := globalGNSVacuum Stage sys ω (Classical.choice inferInstance)
  let π := denseCoconeAlgebraicExtension Stage sys ω cocone hdense hinj
  have hsub : 0 ≤ b - a := sub_nonneg.mpr hab
  have hpos : (0 : ℂ) ≤ ⟪Ω₀, π (b - a) Ω₀⟫_ℂ := by
    obtain ⟨c, hc⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hsub
    rw [hc, map_mul, map_star]
    change (0 : ℂ) ≤ ⟪Ω₀, (star (π c)) ((π c) Ω₀)⟫_ℂ
    rw [ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_inner_right]
    exact RCLike.nonneg_iff.mpr
      ⟨inner_self_nonneg (𝕜 := ℂ) (x := (π c) Ω₀), inner_self_im (𝕜 := ℂ) _⟩
  have hdiff : ⟪Ω₀, π b Ω₀⟫_ℂ - ⟪Ω₀, π a Ω₀⟫_ℂ = ⟪Ω₀, π (b - a) Ω₀⟫_ℂ := by
    rw [map_sub]
    change ⟪Ω₀, π b Ω₀⟫_ℂ - ⟪Ω₀, π a Ω₀⟫_ℂ = ⟪Ω₀, π b Ω₀ - π a Ω₀⟫_ℂ
    rw [inner_sub_right]
  exact sub_nonneg.mp (by rw [hdiff]; exact hpos)

/-- Global normalized limit state `Ω_∞ : State Ainf` induced on `Ainf` by the
vacuum expectation of `denseCoconeAlgebraicExtension`. -/
def denseCoconeLimitState
    (hdense : DenseAlgebraCoconeData Stage sys cocone)
    (hinj : ∀ i, Function.Injective (cocone.ι i)) :
    State Ainf where
  functional :=
    { toFun := fun a =>
        ⟪globalGNSVacuum Stage sys ω (Classical.choice inferInstance),
          denseCoconeAlgebraicExtension Stage sys ω cocone hdense hinj a
            (globalGNSVacuum Stage sys ω (Classical.choice inferInstance))⟫_ℂ
      map_add' := fun a b => by
        rw [map_add]
        change ⟪globalGNSVacuum Stage sys ω (Classical.choice inferInstance),
            denseCoconeAlgebraicExtension Stage sys ω cocone hdense hinj a
              (globalGNSVacuum Stage sys ω (Classical.choice inferInstance)) +
            denseCoconeAlgebraicExtension Stage sys ω cocone hdense hinj b
              (globalGNSVacuum Stage sys ω (Classical.choice inferInstance))⟫_ℂ = _
        rw [inner_add_right]
      map_smul' := fun c a => by
        rw [map_smul]
        change ⟪globalGNSVacuum Stage sys ω (Classical.choice inferInstance),
            c • denseCoconeAlgebraicExtension Stage sys ω cocone hdense hinj a
              (globalGNSVacuum Stage sys ω (Classical.choice inferInstance))⟫_ℂ = _
        rw [inner_smul_right]
        rfl
      monotone' := fun a b hab =>
        denseCoconeLimitState_monotone Stage sys ω cocone hdense hinj a b hab }
  normalized := by
    change ⟪globalGNSVacuum Stage sys ω (Classical.choice inferInstance),
        denseCoconeAlgebraicExtension Stage sys ω cocone hdense hinj 1
          (globalGNSVacuum Stage sys ω (Classical.choice inferInstance))⟫_ℂ = 1
    rw [map_one]
    change ⟪globalGNSVacuum Stage sys ω (Classical.choice inferInstance),
        globalGNSVacuum Stage sys ω (Classical.choice inferInstance)⟫_ℂ = 1
    rw [inner_self_eq_norm_sq_to_K, globalGNSVacuum_norm]
    norm_num

/-- The limit state `denseCoconeLimitState` restricts along each cocone leg `cocone.ι i`
to the original stage state `ω.state i`. -/
theorem denseCoconeLimitState_restrict
    (hdense : DenseAlgebraCoconeData Stage sys cocone)
    (hinj : ∀ i, Function.Injective (cocone.ι i)) (i : I) :
    (denseCoconeLimitState Stage sys ω cocone hdense hinj).restrict (cocone.ι i) = ω.state i := by
  ext a
  let i₀ : I := Classical.choice inferInstance
  change ⟪globalGNSVacuum Stage sys ω i₀,
      denseCoconeAlgebraicExtension Stage sys ω cocone hdense hinj (cocone.ι i a)
        (globalGNSVacuum Stage sys ω i₀)⟫_ℂ =
    (ω.state i).functional a
  rw [denseCoconeAlgebraicExtension_stage, globalGNSVacuum_eq Stage sys ω i₀ i]
  exact globalGNSVacuum_stage_expectation Stage sys ω i a

end GeneralDenseInjectiveCocone

end GlobalLimitColimit

end InfoGeometry.Canonical.GNSColimitRepresentation
