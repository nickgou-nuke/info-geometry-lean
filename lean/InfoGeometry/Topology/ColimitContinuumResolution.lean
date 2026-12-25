/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/

import Mathlib.Algebra.Ring.Basic
import Mathlib.Algebra.Colimit.Ring
import Mathlib.Tactic

namespace InfoGeometry.Topology.ColimitContinuumResolution

/-!
# Algebraic Direct Limits of Directed Ring Systems

This file records the algebraic direct limit of a directed system of rings and
the canonical compatible maps from its finite stages. It does not equip the
limit with a topology, construct a metric completion, or identify it with a
conformal or fractal boundary.
-/

variable {ι : Type*} [Preorder ι] [IsDirected ι (· ≤ ·)]
variable (G : ι → Type*) [∀ i, CommRing (G i)]
variable (f : ∀ i j, i ≤ j → (G i →+* G j))
variable [DirectedSystem G (fun i j h => f i j h)]

/-!
# Algebraic Direct-Limit Carrier
-/

/-- The algebraic direct limit of the directed ring system. -/
abbrev ContinuumLimit := Ring.DirectLimit G (fun i j h => f i j h)

/-!
# Canonical Stage Maps
-/

/-- The canonical ring homomorphism from a finite stage into the algebraic
direct limit. Injectivity requires separate hypotheses on the bonding maps. -/
noncomputable def embed_stage (i : ι) : G i →+* ContinuumLimit G f :=
  Ring.DirectLimit.of G (fun i j h => f i j h) i

/-- The canonical stage maps respect the bonding maps, as required for the
algebraic direct-limit cocone. This compatibility alone asserts no topological
property. -/
theorem continuum_compatibility (i j : ι) (h : i ≤ j) (x : G i) :
    embed_stage G f j (f i j h x) = embed_stage G f i x := by
  simpa [embed_stage, ContinuumLimit] using (Ring.DirectLimit.of_f (G := G) (f := fun i j h => f i j h) h x).symm

end InfoGeometry.Topology.ColimitContinuumResolution
