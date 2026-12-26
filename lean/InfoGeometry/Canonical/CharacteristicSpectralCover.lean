/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import InfoGeometry.Canonical.EquivariantSpectralCover
import Mathlib.Data.Complex.Basic
import Mathlib.Data.Matrix.Basic
import Mathlib.RingTheory.Polynomial.Basic
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic

set_option autoImplicit false
noncomputable section
namespace InfoGeometry.Canonical.CharacteristicSpectralCover
open EquivariantSpectralCover

/-- Complex scalars occur only as coordinates of roots of real
characteristic polynomials, not as the operator carrier. -/
def root (p : Polynomial ℝ) (z : ℝ × ℝ) : Prop :=
  p.eval₂ (algebraMap ℝ ℂ) ⟨z.1,z.2⟩=0

/-- A continuous configuration of all DISTINCT roots of the matrix
family. Existence and continuity of this root map on a chosen simple
spectrum stratum are explicit analytic input; repeated roots are
not identified with exceptional (defective) points. -/
structure RootFamily (M I n : Type*) [TopologicalSpace M]
    [Fintype n] [DecidableEq n] where
  D : M → Matrix n n ℝ
  spectrum : C(M, Unordered I (ℝ × ℝ))
  exactRoots : ∀ x (a : Ordered I (ℝ × ℝ)), forget a=spectrum x →
    ∀ z, root (D x).charpoly z ↔ z ∈ Set.range a.val

/-- The empty-label model is a concrete base point of the root-family interface. -/
def emptyRootFamily : RootFamily PUnit (Fin 0) (Fin 0) where
  D := fun _ => 0
  spectrum := ContinuousMap.const PUnit (forget ⟨Fin.elim0, by intro i; exact Fin.elim0 i⟩)
  exactRoots := by
    intro x a h z
    simp [root]

variable {M I n : Type*} [TopologicalSpace M] [Finite I]
    [Fintype n] [DecidableEq n]

/-- Pull back the labeling cover along a thermodynamic path. Native
path lifting gives continuous individual characteristic roots. -/
def liftedRoots (F : RootFamily M I n) (gamma : C(unitInterval,M))
    (a : Ordered I (ℝ × ℝ)) (h : F.spectrum (gamma 0)=forget a) :
    C(unitInterval, Ordered I (ℝ × ℝ)) :=
  liftConfigurationPath (F.spectrum.comp gamma) a h

theorem liftedRoots_exact (F : RootFamily M I n) (gamma : C(unitInterval,M))
    (a : Ordered I (ℝ × ℝ)) (h : F.spectrum (gamma 0)=forget a)
    (t : unitInterval) (z : ℝ × ℝ) :
    root (F.D (gamma t)).charpoly z ↔ z ∈ Set.range (liftedRoots F gamma a h t).val :=
  F.exactRoots _ _ (liftConfigurationPath_projects (F.spectrum.comp gamma) a h t) z

theorem liftedRoots_endpoint_permutation (F : RootFamily M I n)
    (gamma : C(unitInterval,M)) (a : Ordered I (ℝ × ℝ))
    (h : F.spectrum (gamma 0)=forget a)
    (hloop : gamma 1=gamma 0) :
    ∃! p : Equiv.Perm I, ∀ i,
      (liftedRoots F gamma a h 1).val i=a.val (p i) := by
  apply exists_unique_matching
  change forget (liftConfigurationPath (F.spectrum.comp gamma) a h 1)=forget a
  rw [liftConfigurationPath_projects]
  change F.spectrum (gamma 1)=forget a
  rw [hloop,h]

end InfoGeometry.Canonical.CharacteristicSpectralCover
