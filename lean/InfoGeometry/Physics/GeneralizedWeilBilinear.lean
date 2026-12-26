/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import Mathlib.Algebra.Module.LinearMap.Defs
import Mathlib.Basic.Real.Basic
import Mathlib.LinearAlgebra.BilinearForm.Properties
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

set_option autoImplicit false
noncomputable section
namespace InfoGeometry.Physics.GeneralizedWeilBilinear

variable {V : Type*} [AddCommGroup V] [Module ℝ V]

/-- Native real bilinear form. No chosen basis, spectrum or square root. -/
abbrev Form (V : Type*) [AddCommGroup V] [Module ℝ V] :=
  V →ₗ[ℝ] V →ₗ[ℝ] ℝ

def twistForm (B : Form V) (S : V →ₗ[ℝ] V) (v : V) : ℝ := B v (S v)

/-- An isotropic vector of a positive semidefinite symmetric form belongs
to its full radical, not merely its quadratic null cone. -/
theorem psd_null_in_radical (B : Form V)
    (hs : ∀ x y, B x y=B y x) (hp : ∀ x, 0 ≤ B x x)
    (w : V) (hw : B w w=0) (x : V) : B x w=0 := by
  by_contra hn
  let t : ℝ := -(B x x+1)/(2*B x w)
  have he : B (x+t • w) (x+t • w)=B x x+2*t*B x w := by
    simp only [map_add,map_smul,LinearMap.add_apply,LinearMap.smul_apply,smul_eq_mul,
      hs w x,hw,mul_zero,add_zero]
    ring
  have ht : 2*t*B x w= -(B x x+1) := by
    dsimp [t]
    field_simp [hn]
  have h := hp (x+t • w)
  rw [he,ht] at h
  linarith

/-- Sharp rank-deficient Weil criterion for any linear involution,
including ones which are not orthogonal or self-adjoint. -/
theorem twisted_psd_iff_radical (B : Form V)
    (hs : ∀ x y, B x y=B y x) (hp : ∀ x, 0 ≤ B x x)
    (S : V →ₗ[ℝ] V) (hS : ∀ x, S (S x)=x) :
    (∀ v, 0 ≤ twistForm B S v) ↔ ∀ x v, B x (v-S v)=0 := by
  constructor
  · intro h x v
    let a := v-S v
    have ha : S a= -a := by
      dsimp [a]
      rw [map_sub,hS,neg_sub]
    have hn := h a
    unfold twistForm at hn
    rw [ha,map_neg] at hn
    have hz : B a a=0 := le_antisymm (by linarith) (hp a)
    exact psd_null_in_radical B hs hp a hz x
  · intro h v
    have hh := h v v
    rw [map_sub] at hh
    unfold twistForm
    rw [← sub_eq_zero.mp hh]
    exact hp v

theorem twisted_psd_iff_pair_invariance (B : Form V)
    (hs : ∀ x y, B x y=B y x) (hp : ∀ x, 0 ≤ B x x)
    (S : V →ₗ[ℝ] V) (hS : ∀ x, S (S x)=x) :
    (∀ v, 0 ≤ twistForm B S v) ↔ ∀ x v, B x (S v)=B x v := by
  rw [twisted_psd_iff_radical B hs hp S hS]
  constructor
  · intro h x v
    have hh := h x v
    rw [map_sub] at hh
    exact (sub_eq_zero.mp hh).symm
  · intro h x v
    rw [map_sub,h,sub_self]

theorem twisted_pd_iff_identity (B : Form V)
    (hs : ∀ x y, B x y=B y x) (hp : ∀ x, x≠0 → 0 < B x x)
    (S : V →ₗ[ℝ] V) (hS : ∀ x, S (S x)=x) :
    (∀ v, 0 ≤ twistForm B S v) ↔ ∀ v, S v=v := by
  have hn : ∀ x, 0 ≤ B x x := by
    intro x
    by_cases h : x=0
    · simp [h]
    · exact (hp x h).le
  rw [twisted_psd_iff_radical B hs hn S hS]
  constructor
  · intro h v
    have hz := h (v-S v) v
    by_contra hh
    exact (ne_of_gt (hp (v-S v) (sub_ne_zero.mpr (Ne.symm hh)))) hz
  · intro h x v
    simp [h v]

/-- For a signed symmetric pairing, the mixed terms cancel even without
commutation with S. Commutation is only needed to assert operator
self-adjointness, not quadratic-form positivity. -/
theorem signed_polarization (B : Form V) (hs : ∀ x y, B x y=B y x)
    (S : V →ₗ[ℝ] V) (v : V) :
    4*twistForm B S v =
      B (v+S v) (v+S v)-B (v-S v) (v-S v) := by
  unfold twistForm
  simp only [map_add,map_sub,LinearMap.add_apply,LinearMap.sub_apply,hs (S v) v]
  ring

theorem signed_twisted_criterion (B : Form V) (hs : ∀ x y, B x y=B y x)
    (S : V →ₗ[ℝ] V) (hS : ∀ x, S (S x)=x) :
    (∀ v, 0 ≤ twistForm B S v) ↔
      (∀ v, S v=v → 0 ≤ B v v) ∧ (∀ v, S v= -v → B v v ≤ 0) := by
  constructor
  · intro h
    constructor
    · intro v hv
      simpa [twistForm,hv] using h v
    · intro v hv
      have hh := h v
      rw [twistForm,hv,map_neg] at hh
      linarith
  · rintro ⟨hp,hn⟩ v
    have hplus : S (v+S v)=v+S v := by rw [map_add,hS,add_comm]
    have hminus : S (v-S v)= -(v-S v) := by rw [map_sub,hS,neg_sub]
    have hh := signed_polarization B hs S v
    have hpos := hp _ hplus
    have hneg := hn _ hminus
    linarith

end InfoGeometry.Physics.GeneralizedWeilBilinear
