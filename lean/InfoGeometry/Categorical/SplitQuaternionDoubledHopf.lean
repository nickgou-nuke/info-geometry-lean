/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import InfoGeometry.Projective.SplitQuaternionHopfBundle
import InfoGeometry.Categorical.ModularDoubledRealHopfFibration

/-!
# A concrete doubled split Hopf bundle

The two split quaternion entries form the doubled carrier. Their exchange
covers `(t,z) ↦ (-t,star z)` on the full real base quadric. This instantiates
the existing doubled-fibration interface with a nonconstant projection whose
topological bundle and exact gauge fibers are proved in the imported owner.

The exchange is a concrete bundle symmetry. Calling it a modular twist here
uses the name of the existing interface; it does not assert a Tomita operator,
a new bundle isomorphism class, or a classification of topological charges.
-/

noncomputable section

namespace InfoGeometry.Categorical.SplitQuaternionDoubledHopf

open InfoGeometry.Projective.SplitQuaternionHopf
open InfoGeometry.Canonical.SplitCayleyDicksonEquiv
open InfoGeometry.Categorical.ModularDoubledRealHopfFibration

/-- The native split Hopf bundle and component exchange fill the doubled interface. -/
def doubledHopf : ModularDoubledRealHopf where
  Total := Total
  Base := Base
  projection := hopf
  modularTwist := totalSwap
  baseTwist := baseSwap
  modularTwist_involutive := totalSwap_involutive
  baseTwist_involutive := baseSwap_involutive
  projection_twist := hopf_totalSwap

/-- Both poles have different readouts, so the instantiated base is nonconstant. -/
theorem projection_distinguishes_poles :
    doubledHopf.projection northPole ≠ doubledHopf.projection (totalSwap northPole) := by
  change hopf northPole ≠ hopf (totalSwap northPole)
  intro h
  have hr := congrArg (fun b : Base => b.val.1) h
  change reducedNorm (1 : Q) - reducedNorm (0 : Q) =
    reducedNorm (0 : Q) - reducedNorm (1 : Q) at hr
  norm_num at hr

/-- The induced base involution moves an explicitly inhabited base point. -/
theorem baseTwist_nontrivial :
    doubledHopf.baseTwist (hopf northPole) ≠ hopf northPole := by
  change baseSwap (hopf northPole) ≠ hopf northPole
  rw [← hopf_totalSwap]
  exact projection_distinguishes_poles.symm

/-- Ordinary fibers in the categorical interface are exactly unique right-gauge orbits. -/
theorem sameFiber_iff_unique_gauge (v w : Total) :
    doubledHopf.SameFiber v w ↔ ∃! u : Gauge, rightAction v u = w :=
  sameHopf_iff_existsUnique_gauge v w

/-- Twisted fibers are exactly the gauge orbits of the exchanged normalized column. -/
theorem twistedSameFiber_iff_unique_gauge (v w : Total) :
    doubledHopf.TwistedSameFiber v w ↔
      ∃! u : Gauge, rightAction (totalSwap v) u = w :=
  sameHopf_iff_existsUnique_gauge (totalSwap v) w

/-- The swap gives an actual homeomorphism between the two corresponding fibers. -/
def twistedFiberHomeomorph (b : Base) : Fiber b ≃ₜ Fiber (baseSwap b) where
  toFun v := ⟨totalSwap v.val, by rw [hopf_totalSwap, v.property]⟩
  invFun v := ⟨totalSwap v.val, by
    rw [hopf_totalSwap, v.property, baseSwap_involutive]⟩
  left_inv v := Subtype.ext (totalSwap_involutive v.val)
  right_inv v := Subtype.ext (totalSwap_involutive v.val)
  continuous_toFun := (continuous_totalSwap.comp continuous_subtype_val).subtype_mk _
  continuous_invFun := (continuous_totalSwap.comp continuous_subtype_val).subtype_mk _

/-- The topological fiber exchange has precisely the existing categorical twist as its map. -/
theorem twistedFiberHomeomorph_eq_twistFiber (b : Base) (v : Fiber b) :
    twistedFiberHomeomorph b v = doubledHopf.twistFiber b v := rfl

/-- Exchange transports the gauge action without changing its group element. -/
theorem twistedFiberHomeomorph_gauge (b : Base) (v : Fiber b) (u : Gauge) :
    (twistedFiberHomeomorph b
      ⟨rightAction v.val u, (hopf_rightAction v.val u).trans v.property⟩).val =
        rightAction (twistedFiberHomeomorph b v).val u :=
  totalSwap_rightAction v.val u

end InfoGeometry.Categorical.SplitQuaternionDoubledHopf
