/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import SelfReference.AgentMemoryTopology

set_option autoImplicit false

universe u

/-!
# Composition of agent-memory persistence scale shifts

Uniform perturbation maps use additive translations of the Rips scale. This
module proves that the scale-shift functors compose by addition, the index
coherence needed when composing persistence interleavings.
-/

namespace SelfReference.AgentPersistenceShift

open CategoryTheory
open SelfReference.AgentMemoryTopology.PointCloud

/-- Zero perturbation acts as the identity on the Rips scale category. -/
theorem memoryRipsScaleShift_zero :
    memoryRipsScaleShift 0 = 𝟭 NNReal := by
  let hobj : ∀ r, (memoryRipsScaleShift 0).obj r = (𝟭 NNReal).obj r :=
    fun r => by simp [memoryRipsScaleShift]
  refine CategoryTheory.Functor.hext hobj (fun r s f => ?_)
  exact Subsingleton.helim
    (congrArg₂ (fun x y : NNReal => x ⟶ y) (hobj r) (hobj s)) _ _

/-- Successive Rips scale translations compose as addition of their
perturbation radii. -/
theorem memoryRipsScaleShift_comp (ε δ : NNReal) :
    memoryRipsScaleShift ε ⋙ memoryRipsScaleShift δ =
      memoryRipsScaleShift (ε + δ) := by
  let hobj : ∀ r,
      (memoryRipsScaleShift ε ⋙ memoryRipsScaleShift δ).obj r =
        (memoryRipsScaleShift (ε + δ)).obj r :=
    fun r => by
      change (r + 2 * ε) + 2 * δ = r + 2 * (ε + δ)
      ring
  refine CategoryTheory.Functor.hext hobj (fun r s f => ?_)
  exact Subsingleton.helim
    (congrArg₂ (fun x y : NNReal => x ⟶ y) (hobj r) (hobj s)) _ _

/-- Persistence interleaving is symmetric: reversing the two modules and
exchanging the forward and backward transformations exchanges the two
round-trip laws without changing the interleaving radius. -/
def persistenceInterleaving_symm
    {F G : NNReal ⥤ AddCommGrpCat.{u}} {ε : NNReal}
    (interleaving : PersistenceInterleaving F G ε) :
    PersistenceInterleaving G F ε := by
  exact ⟨(interleaving.1.2, interleaving.1.1), interleaving.2.2, interleaving.2.1⟩

end SelfReference.AgentPersistenceShift
