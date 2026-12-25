/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import InfoGeometry.OperatorAlgebra.CStarBimoduleNorm
import Mathlib.Topology.Algebra.Module.ContinuousLinearMap.Basic

/-!
# Norm-ball stability from a continuous left representation

This adapter consumes the representation and adjointness interface used by
`ksgnsLeftRep` and `ksgnsLeftRep_adjoint`, without importing their construction.
The right action needs only the `SMul` instance underlying the native
`CStarModule`; a left module structure is induced locally by the representation.

The estimate is inherited from the positive-defect theorem. No representation
norm bound, second algebra-valued inner product, or fullness is assumed.
-/

set_option autoImplicit false

open scoped BigOperators ComplexOrder InnerProductSpace

namespace InfoGeometry.OperatorAlgebra

variable {A B E ι : Type*}
  [Ring A] [StarRing A] [Algebra ℂ A]
  [CStarAlgebra B] [PartialOrder B] [StarOrderedRing B]
  [NormedAddCommGroup E] [NormedSpace ℂ E]
  [SMul Bᵐᵒᵖ E] [CStarModule Bᵐᵒᵖ E]
  [Fintype ι]

/-- Normalized independent coefficient families preserve every fixed norm ball
for a unital left representation adjointable over the right C*-module.

The adjointness hypothesis is written in the same orientation as
`ksgnsLeftRep_adjoint`. The result applies directly to a representation without
requiring a globally registered `Module A E` instance.
-/
theorem cstarModule_bimodule_norm_le_of_representation
    (π : A →ₐ[ℂ] (E →L[ℂ] E))
    (hπ : ∀ (c : A) (u v : E),
      ⟪π (star c) u, v⟫_Bᵐᵒᵖ = ⟪u, π c v⟫_Bᵐᵒᵖ)
    (a : ι → A) (b : ι → B) (x : ι → E)
    (ha : ∑ i, a i * star (a i) = 1)
    (hb : ∑ i, star (b i) * b i = 1)
    {M : ℝ} (hM : 0 ≤ M) (hx : ∀ i, ‖x i‖ ≤ M) :
    ‖∑ i, π (a i) (MulOpposite.op (b i) • x i)‖ ≤ M := by
  letI : Module A E := Module.compHom E π.toRingHom
  have hAdj : ∀ (c : A) (u v : E),
      ⟪c • u, v⟫_Bᵐᵒᵖ = ⟪u, star c • v⟫_Bᵐᵒᵖ := by
    intro c u v
    change ⟪π c u, v⟫_Bᵐᵒᵖ = ⟪u, π (star c) v⟫_Bᵐᵒᵖ
    simpa only [star_star] using hπ (star c) u v
  change ‖∑ i, a i • (MulOpposite.op (b i) • x i)‖ ≤ M
  exact cstarModule_bimodule_norm_le hAdj a b x ha hb hM hx

end InfoGeometry.OperatorAlgebra
