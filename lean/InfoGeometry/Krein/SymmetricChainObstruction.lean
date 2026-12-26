/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import Mathlib.Analysis.InnerProductSpace.Symmetric
import Mathlib.Tactic

/-!
# Symmetric operators cannot have nontrivial Jordan chains

This statement applies to a linear operator on a common invariant domain
that is an inner product space. An unbounded operator needs such a domain
before this lemma can be applied.
-/
namespace InfoGeometry.Krein.SymmetricChainObstruction

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

theorem symmetric_chain_trivial (H : V →ₗ[ℝ] V) (hs : H.IsSymmetric)
    (E : ℝ) (v w : V) (hv : H v = E • v) (hw : H w = E • w + v) :
    v = 0 := by
  have h := hs w v
  rw [hw, hv, inner_add_left, real_inner_smul_left, real_inner_smul_right] at h
  have hz : inner ℝ v v = 0 := by linarith
  exact inner_self_eq_zero.mp hz

theorem complex_symmetric_chain_trivial {W : Type*}
    [NormedAddCommGroup W] [InnerProductSpace ℂ W]
    (H : W →ₗ[ℂ] W) (hs : H.IsSymmetric) (E : ℝ) (v w : W)
    (hv : H v = (E : ℂ) • v) (hw : H w = (E : ℂ) • w + v) : v = 0 := by
  have h := hs w v
  rw [hw, hv, inner_add_left, inner_smul_left, inner_smul_right] at h
  simpa using h

end InfoGeometry.Krein.SymmetricChainObstruction
