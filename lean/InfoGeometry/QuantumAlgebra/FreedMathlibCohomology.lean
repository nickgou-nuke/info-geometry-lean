/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import InfoGeometry.QuantumAlgebra.FreedFiniteTransgression
import Mathlib.RepresentationTheory.Homological.GroupCohomology.Basic

set_option autoImplicit false

/-!
# Comparison with Mathlib group cohomology

The inhomogeneous formula in the finite transgression calculation is the
trivial-action differential in Mathlib's bar cochain complex.
-/

namespace InfoGeometry.QuantumAlgebra.FreedFiniteTransgression

open groupCohomology

variable {G A : Type} [Group G] [AddCommGroup A]

def asMathlibThree (w : G → G → G → A) (v : Fin 3 → G) : A :=
  w (v 0) (v 1) (v 2)

def asMathlibTwo (b : G → G → A) (v : Fin 2 → G) : A := b (v 0) (v 1)

theorem mathlib_d_two (b : G → G → A) (v : Fin 3 → G) :
    ((inhomogeneousCochains.d (Rep.trivial ℤ G A) 2).hom (asMathlibTwo b)) v =
      d₂ b (v 0) (v 1) (v 2) := by
  simp [inhomogeneousCochains.d, Rep.trivial_ρ_apply, Fin.sum_univ_succ,
    Fin.contractNth, asMathlibTwo, d₂]
  abel

theorem mathlib_d_three (w : G → G → G → A) (v : Fin 4 → G) :
    ((inhomogeneousCochains.d (Rep.trivial ℤ G A) 3).hom (asMathlibThree w)) v =
      d₃ w (v 0) (v 1) (v 2) (v 3) := by
  simp [inhomogeneousCochains.d, Rep.trivial_ρ_apply, Fin.sum_univ_succ,
    Fin.contractNth, asMathlibThree, d₃]
  abel

theorem isThreeCocycle_iff_mathlib (w : G → G → G → A) :
    IsThreeCocycle w ↔
      (inhomogeneousCochains.d (Rep.trivial ℤ G A) 3).hom (asMathlibThree w) = 0 := by
  constructor
  · intro h
    funext v
    rw [mathlib_d_three]
    exact h _ _ _ _
  · intro h x y z t
    have hv := congrFun h ![x, y, z, t]
    rw [mathlib_d_three] at hv
    exact hv

end InfoGeometry.QuantumAlgebra.FreedFiniteTransgression
