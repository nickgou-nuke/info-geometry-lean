/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import Mathlib.LinearAlgebra.Projection
import Mathlib.Analysis.Normed.Operator.Banach
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith

set_option autoImplicit false

/-!
# Complementary graphs of angular operators

The algebraic theorem constructs the decomposition of a product module into
the graph of `d` and the reverse graph of `c`, using a certified inverse of
`1 - c.comp d`.  In Banach spaces the inverse is obtained from the native
Neumann-series theorem when `‖c‖ * ‖d‖ < 1`.

These are the graph-coordinate implications used in Appendix A of
Dereziński--Gaß, DOI 10.1007/s00023-025-01647-y.  The classification of maximal
uniformly definite subspaces by admissible fundamental symmetries is separate.
-/

namespace InfoGeometry.OperatorAlgebra.KreinGraphComplementarity

section Algebraic

variable {R E F : Type*} [Ring R] [AddCommGroup E] [AddCommGroup F]
  [Module R E] [Module R F]

/-- A unit of `1 - cd` gives complementary graph submodules, with no topology. -/
theorem isCompl_graph_reverseGraph_of_isUnit (c : F →ₗ[R] E) (d : E →ₗ[R] F)
    (hunit : IsUnit (1 - c.comp d)) :
    IsCompl d.graph (LinearMap.range (c.prod LinearMap.id)) := by
  have hbij := (Module.End.isUnit_iff (1 - c.comp d)).mp hunit
  constructor
  · rw [Submodule.disjoint_def]
    rintro w hw ⟨y, rfl⟩
    change y = d (c y) at hw
    have hcy : c y = 0 := by
      apply hbij.1
      change c y - c (d (c y)) = 0 - c (d 0)
      rw [← hw]
      simp
    have hy : y = 0 := by simpa [hcy] using hw
    simp [hy]
  · rw [codisjoint_iff_le_sup]
    intro w _
    obtain ⟨x, hx⟩ := hbij.2 (w.1 - c w.2)
    change x - c (d x) = w.1 - c w.2 at hx
    apply Submodule.mem_sup.mpr
    refine ⟨(x, d x), rfl, (c (w.2 - d x), w.2 - d x),
      ⟨w.2 - d x, rfl⟩, ?_⟩
    apply Prod.ext
    · change x + c (w.2 - d x) = w.1
      calc
        x + c (w.2 - d x) = (x - c (d x)) + c w.2 := by rw [map_sub]; abel
        _ = (w.1 - c w.2) + c w.2 := by rw [hx]
        _ = w.1 := sub_add_cancel _ _
    · change d x + (w.2 - d x) = w.2
      abel

end Algebraic

section Banach

variable {𝕜 E F : Type*} [NontriviallyNormedField 𝕜]
  [NormedAddCommGroup E] [NormedSpace 𝕜 E] [CompleteSpace E]
  [NormedAddCommGroup F] [NormedSpace 𝕜 F]

/-- A norm-product bound constructs the inverse needed for graph complementarity. -/
theorem isCompl_graph_reverseGraph_of_norm_mul_lt_one
    (c : F →L[𝕜] E) (d : E →L[𝕜] F) (hcd : ‖c‖ * ‖d‖ < 1) :
    IsCompl d.toLinearMap.graph
      (LinearMap.range (c.toLinearMap.prod LinearMap.id)) := by
  have hnorm : ‖c.comp d‖ < 1 := (c.opNorm_comp_le d).trans_lt hcd
  have hu : IsUnit (1 - c.comp d) := IsUnit.one_sub_of_norm_lt_one hnorm
  apply isCompl_graph_reverseGraph_of_isUnit
  exact hu.map ContinuousLinearMap.toLinearMapRingHom

/-- In particular, two strictly contractive angular operators have complementary graphs. -/
theorem isCompl_graph_reverseGraph_of_strict_contractions
    (c : F →L[𝕜] E) (d : E →L[𝕜] F) (hc : ‖c‖ < 1) (hd : ‖d‖ < 1) :
    IsCompl d.toLinearMap.graph
      (LinearMap.range (c.toLinearMap.prod LinearMap.id)) := by
  apply isCompl_graph_reverseGraph_of_norm_mul_lt_one c d
  nlinarith [norm_nonneg c, norm_nonneg d]

end Banach

section GraphEnergy

variable {𝕜 E F : Type*} [NontriviallyNormedField 𝕜]
  [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  [NormedAddCommGroup F] [NormedSpace 𝕜 F]

/-- The angular norm bounds the squared-norm difference on its graph. -/
theorem graph_energy_lower_bound (d : E →L[𝕜] F) (x : E) :
    (1 - ‖d‖ ^ 2) * ‖x‖ ^ 2 ≤ ‖x‖ ^ 2 - ‖d x‖ ^ 2 := by
  have h := d.le_opNorm x
  have hn := norm_nonneg (d x)
  have hp := mul_nonneg (norm_nonneg d) (norm_nonneg x)
  have hs : ‖d x‖ ^ 2 ≤ (‖d‖ * ‖x‖) ^ 2 := (sq_le_sq₀ hn hp).2 h
  nlinarith [hs]

/-- Strict angular contraction gives a positive uniform graph-energy constant. -/
theorem graph_energy_strict (d : E →L[𝕜] F) (hd : ‖d‖ < 1) :
    0 < 1 - ‖d‖ ^ 2 ∧
      ∀ x : E, (1 - ‖d‖ ^ 2) * ‖x‖ ^ 2 ≤ ‖x‖ ^ 2 - ‖d x‖ ^ 2 := by
  refine ⟨?_, graph_energy_lower_bound d⟩
  nlinarith [norm_nonneg d]

/-- A positive uniform bound relative to the sum of the two squared component norms. -/
theorem graph_energy_uniform_bound (d : E →L[𝕜] F) (hd : ‖d‖ < 1) :
    0 < (1 - ‖d‖ ^ 2) / (1 + ‖d‖ ^ 2) ∧
      ∀ x : E, (1 - ‖d‖ ^ 2) / (1 + ‖d‖ ^ 2) *
        (‖x‖ ^ 2 + ‖d x‖ ^ 2) ≤ ‖x‖ ^ 2 - ‖d x‖ ^ 2 := by
  have hden : 0 < 1 + ‖d‖ ^ 2 := by nlinarith [sq_nonneg ‖d‖]
  have hnum : 0 < 1 - ‖d‖ ^ 2 := (graph_energy_strict d hd).1
  refine ⟨div_pos hnum hden, ?_⟩
  intro x
  rw [div_mul_eq_mul_div]
  apply (div_le_iff₀ hden).2
  nlinarith [graph_energy_lower_bound d x]

end GraphEnergy

end InfoGeometry.OperatorAlgebra.KreinGraphComplementarity
