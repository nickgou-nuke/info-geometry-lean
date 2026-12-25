/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import InfoGeometry.Categorical.FiveGradedSuperalgebraCategory
import InfoGeometry.Superalgebra.FiveGradedSuperalgebraFamilies
import InfoGeometry.Synthesis.ManyNucleonFockSymmetryBridge

/-!
# Verified Nuclear Symmetry Morphisms

This owner records only relations whose Lean types contain the mathematical map or theorem.
It deliberately makes no claim to be a complete taxonomy of the repository.

The five-graded subgraph consists of the two existing injective morphisms into `sl41Obj`.
The real-form statement is an equality of complex submodule spans, and the nuclear action
statements retain their actual matrix carriers. Relation kinds for which no typed map or
proof is currently available are not entered as edges.
-/

set_option autoImplicit false

namespace InfoGeometry.Nuclear.NuclearPhylogenyMatrix

open CategoryTheory
open InfoGeometry.Categorical.FiveGradedSuperalgebraCategory
open InfoGeometry.Superalgebra.FiveGradedSuperalgebraFamilies
open InfoGeometry.Synthesis.ManyNucleonFockSymmetryBridge

/-- A five-graded inclusion edge stores its source, target, graded morphism, and
injectivity proof. The endpoints cannot be detached from the carrier types of the map. -/
structure FiveGradedEmbeddingEdge where
  source : FiveGradedObj ℂ
  target : FiveGradedObj ℂ
  morphism : source ⟶ target
  injective : Function.Injective morphism.toNonUnitalAlgHom

/-- The established inclusion of the `{0,+1,+2}` super-Poincaré algebra into `sl(4|1)`. -/
def superPoincareIntoSl41 : FiveGradedEmbeddingEdge where
  source := superPoincareObj
  target := sl41Obj
  morphism := superPoincareToSl41
  injective := superPoincareToSl41_injective

/-- The established inclusion of `osp(1|4)` into `sl(4|1)`. -/
def osp14IntoSl41 : FiveGradedEmbeddingEdge where
  source := osp14Obj
  target := sl41Obj
  morphism := osp14ToSl41
  injective := osp14ToSl41_injective

/-- The verified five-graded inclusion subgraph. Every listed edge carries an actual
`FiveGradedObj` morphism and its injectivity proof. -/
def nuclearFiveGradedEmbeddingEdges : List FiveGradedEmbeddingEdge :=
  [superPoincareIntoSl41, osp14IntoSl41]

/-- The concrete super-Poincaré inclusion is the existing injective graded morphism. -/
theorem superPoincareIntoSl41_injective :
    Function.Injective superPoincareToSl41.toNonUnitalAlgHom :=
  superPoincareIntoSl41.injective

/-- The concrete orthosymplectic inclusion is the existing injective graded morphism. -/
theorem osp14IntoSl41_injective :
    Function.Injective osp14ToSl41.toNonUnitalAlgHom :=
  osp14IntoSl41.injective

/-- Complexifying the real `su(2,2|1)` submodule spans the full `sl(4|1)` submodule.
This records a complex-span equality, not a reverse real-form morphism. -/
theorem su221_complexification_eq_sl41 :
    Submodule.span ℂ (su221Submodule : Set (GLThreeSector 2 1 2 ℂ)) = sl41Submodule :=
  su221_span_complex

/-- Spin and isospin actions commute on the actual single-nucleon orbital-spin-isospin
carrier `Nucleon1Idx n_orb`. -/
theorem spin_isospin_actions_commute {n_orb : ℕ}
    (S T : Matrix (Fin 2) (Fin 2) ℝ) :
    liftSpin (n_orb := n_orb) S * liftIsospin (n_orb := n_orb) T =
      liftIsospin (n_orb := n_orb) T * liftSpin (n_orb := n_orb) S :=
  liftSpin_comm_liftIsospin S T

/-- A nonzero proton-neutron mass difference obstructs the isospin flip generator on the
single-nucleon isospin carrier. This is a symmetry-breaking statement, not an inclusion. -/
theorem mass_difference_breaks_isospin_flip {mp mn : ℝ} (hne : mp ≠ mn) :
    isospinMassDiag mp mn * isospinTau1 ≠ isospinTau1 * isospinMassDiag mp mn :=
  isospin_broken_of_mass_ne hne

#print axioms superPoincareIntoSl41_injective
#print axioms osp14IntoSl41_injective
#print axioms su221_complexification_eq_sl41
#print axioms spin_isospin_actions_commute
#print axioms mass_difference_breaks_isospin_flip

end InfoGeometry.Nuclear.NuclearPhylogenyMatrix
