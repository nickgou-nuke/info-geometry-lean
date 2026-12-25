/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/

import InfoGeometry.Lie.CompactZornGeometry
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.MeanValue

/-!
# Spin norm conservation along differentiable trajectories

The ODE is an explicit hypothesis on the three real coordinate derivatives.
No existence or uniqueness of solutions is assumed to have been proved.
The conclusion is genuine constancy along such a trajectory, obtained with
native differentiation and the mean value theorem.
-/

noncomputable section

namespace InfoGeometry.Lie.CompactZorn

open InfoGeometry.Algebra

theorem spin_norm_hasDerivAt_zero (mu gradient : ℝ → Compact) (t : ℝ)
    (hode : ∀ i : Fin 3,
      HasDerivAt (fun s => mu s i) (spinVelocity (mu t) (gradient t) i) t) :
    HasDerivAt (fun s => metric (mu s) (mu s)) 0 t := by
  have h := (((hode 0).mul (hode 0)).add ((hode 1).mul (hode 1))).add
    ((hode 2).mul (hode 2))
  have hzero := spinVelocity_tangent (mu t) (gradient t)
  simp only [metric_apply, ZornVec3.dot, Fin.sum_univ_three] at hzero ⊢
  convert h using 1
  nlinarith

theorem spin_norm_constant (mu gradient : ℝ → Compact)
    (hode : ∀ t : ℝ, ∀ i : Fin 3,
      HasDerivAt (fun s => mu s i) (spinVelocity (mu t) (gradient t) i) t)
    (s t : ℝ) : metric (mu s) (mu s) = metric (mu t) (mu t) := by
  apply is_const_of_deriv_eq_zero
    (fun u => (spin_norm_hasDerivAt_zero mu gradient u (hode u)).differentiableAt)
    (fun u => (spin_norm_hasDerivAt_zero mu gradient u (hode u)).deriv)

end InfoGeometry.Lie.CompactZorn
