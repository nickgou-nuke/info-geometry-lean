/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import InfoGeometry.Meta.ArchetypePipeline
import InfoGeometry.Algebra.CliffordBivectorAction
import InfoGeometry.Algebra.MajoranaSignatureObstruction
import InfoGeometry.Geometry.BlochBallMetricComparison
import InfoGeometry.Modular.KMSOrientationCounterexample

/-!
# Proof-bearing archetypes extracted from the Majorana prose

This module populates the existing `TypedArchetype` registry with exact claims
proved in focused mathematical owners. It is an auditable semantic index, not
an automated natural-language parser, a model of unconscious cognition, or a
proof of the source's physical interpretations. No new status system is added.

`phase` is a presentation label. Actual dependencies are the constants used in
the evidence terms; a phase number or registry entry does not prove a causal
implication. Full source provenance, rejected claims, and unproved physical
arrows are recorded in `docs/prose-archetypes/README.md` and `claims.json`.
-/

noncomputable section

namespace InfoGeometry.Epistemology.MajoranaProseArchetypes

open InfoGeometry.MetaCompiler
open InfoGeometry.Algebra.CliffordBivectorAction
open InfoGeometry.Algebra.MajoranaSignatureObstruction
open InfoGeometry.Geometry.BlochBallMetricComparison
open InfoGeometry.Modular.KMSOrientationCounterexample
open CliffordAlgebra

attribute [local instance] LieRing.ofAssociativeRing

section Clifford

variable {M : Type*} [AddCommGroup M] [Module ℝ M]
variable (Q : QuadraticForm ℝ M)

/-- The quadratic presentation yields an infinitesimal action on its generators. -/
def quadraticPresentationToVectorAction : TypedArchetype (M × M × M) .proved where
  name := `quadraticPresentationToVectorAction
  phase := 1
  claim := fun (u, v, w) =>
    ⁅bivector Q u v, ι Q w⁆ =
      ((1 / 2 : ℝ) * QuadraticMap.polar Q v w) • ι Q u -
        ((1 / 2 : ℝ) * QuadraticMap.polar Q u w) • ι Q v
  evidence := fun (u, v, w) => bivector_commutator_vector Q u v w

/-- The constructed span is closed under the native noncommutative bracket. -/
def bivectorSpanToLieClosure :
    TypedArchetype (CliffordAlgebra Q × CliffordAlgebra Q) .proved where
  name := `bivectorSpanToLieClosure
  phase := 2
  claim := fun (x, y) =>
    x ∈ bivectorSpan Q → y ∈ bivectorSpan Q → ⁅x, y⁆ ∈ bivectorSpan Q
  evidence := fun (_, _) hx hy => bivectorSpan_lie_mem Q hx hy

end Clifford

section InnerProduct

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The source's two geometric motifs are related by a varying conformal factor. -/
def quantumHyperbolicMetricComparison : TypedArchetype (E × E × E) .proved where
  name := `quantumHyperbolicMetricComparison
  phase := 1
  claim := fun (r, u, v) => ‖r‖ < 1 →
    proseForm r u v = (2 / (1 - ‖r‖ ^ 2)) * buresForm r u v
  evidence := fun (_, u, v) hr => proseForm_apply_eq_conformal_bures hr u v

/-- Positive inner-product geometry constrains the permitted adjoint convention. -/
def signatureAdjointBoundary [Nontrivial E] :
    TypedArchetype (Module.End ℝ E) .proved where
  name := `signatureAdjointBoundary
  phase := 0
  claim := fun A => A.IsSymmetric → A * A ≠ -1
  evidence := fun A hA => symmetric_square_ne_neg_one A hA

end InnerProduct

/-- A concrete faithful density retains the existing cyclic modular boundary. -/
def densityToCyclicBoundary :
    TypedArchetype (Matrix (Fin 2) (Fin 2) ℝ × Matrix (Fin 2) (Fin 2) ℝ) .proved where
  name := `densityToCyclicBoundary
  phase := 1
  claim := fun (X, Y) =>
    InfoGeometry.NCG.KMS.stateOf density
      (X * InfoGeometry.NCG.KMS.innerModularShift density densityInverse Y) =
    InfoGeometry.NCG.KMS.stateOf density (Y * X)
  evidence := fun (X, Y) => correct_boundary X Y

#register_archetype quadraticPresentationToVectorAction
#register_archetype bivectorSpanToLieClosure
#register_archetype quantumHyperbolicMetricComparison
#register_archetype signatureAdjointBoundary
#register_archetype densityToCyclicBoundary

end InfoGeometry.Epistemology.MajoranaProseArchetypes
