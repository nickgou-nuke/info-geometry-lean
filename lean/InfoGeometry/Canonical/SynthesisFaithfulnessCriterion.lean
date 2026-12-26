/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.Module.LinearMap.Defs
import Mathlib.LinearAlgebra.Span.Basic
import Mathlib.Tactic.Linarith

set_option autoImplicit false
noncomputable section
namespace InfoGeometry.Canonical.SynthesisFaithfulnessCriterion

section Single
variable {R V W : Type*} [Ring R]
  [AddCommGroup V] [Module R V] [AddCommGroup W] [Module R W]

/-- Only the real part of a Hermitian response is needed; no completeness,
finite dimensionality or self-adjointness of the spectral reflection. -/
def twisted (B : W → W → ℝ) (S : V →ₗ[R] W) (T : V →ₗ[R] V)
    (v : V) : ℝ := B (S v) (S (T v))

theorem twisted_nonneg_iff_synthesis (B : W → W → ℝ)
    (hzero : B 0 0 = 0)
    (hneg : ∀ x y, B x (-y) = -B x y)
    (hpos : ∀ x, x ≠ 0 → 0 < B x x)
    (S : V →ₗ[R] W) (T : V →ₗ[R] V)
    (hT : ∀ v, T (T v) = v) :
    (∀ v, 0 ≤ twisted B S T v) ↔ ∀ v, S (T v) = S v := by
  constructor
  · intro h v
    let w := v - T v
    have hw : T w = -w := by
      dsimp [w]
      rw [map_sub, hT, neg_sub]
    have hn := h w
    unfold twisted at hn
    rw [hw, map_neg, hneg] at hn
    have hz : S w = 0 := by
      by_contra hne
      have hp := hpos (S w) hne
      linarith
    dsimp [w] at hz
    rw [map_sub, sub_eq_zero] at hz
    exact hz.symm
  · intro h v
    unfold twisted
    rw [h v]
    by_cases hz : S v = 0
    · simp [hz, hzero]
    · exact (hpos _ hz).le

theorem synthesis_invariant_iff_difference (S : V →ₗ[R] W)
    (T : V →ₗ[R] V) :
    (∀ v, S (T v) = S v) ↔ ∀ v, S (v - T v) = 0 := by
  constructor
  · intro h v
    rw [map_sub, h v, sub_self]
  · intro h v
    have hv := h v
    rw [map_sub, sub_eq_zero] at hv
    exact hv.symm

/-- Faithfulness is required only on the reflected differences, not on V. -/
def Transverse (S : V →ₗ[R] W) (T : V →ₗ[R] V) : Prop :=
  ∀ v, S (v - T v) = 0 → v - T v = 0

theorem transverse_iff_ker_range (S : V →ₗ[R] W) (T : V →ₗ[R] V) :
    Transverse S T ↔
      ∀ w : V, w ∈ LinearMap.ker S →
        w ∈ LinearMap.range (LinearMap.id - T) → w = 0 := by
  constructor
  · intro h w hw hr
    obtain ⟨v, hv⟩ := hr
    change v - T v = w at hv
    have hs : S w = 0 := hw
    rw [← hv] at hs
    rw [← hv]
    exact h v hs
  · intro h v hv
    apply h (v - T v)
    · exact hv
    · exact ⟨v, rfl⟩

theorem transverse_twisted_nonneg_iff (B : W → W → ℝ)
    (hzero : B 0 0 = 0) (hneg : ∀ x y, B x (-y) = -B x y)
    (hpos : ∀ x, x ≠ 0 → 0 < B x x)
    (S : V →ₗ[R] W) (T : V →ₗ[R] V) (hT : ∀ v, T (T v) = v)
    (ht : Transverse S T) :
    (∀ v, 0 ≤ twisted B S T v) ↔ T = LinearMap.id := by
  rw [twisted_nonneg_iff_synthesis B hzero hneg hpos S T hT,
    synthesis_invariant_iff_difference S T]
  constructor
  · intro h
    ext v
    exact (sub_eq_zero.mp (ht v (h v))).symm
  · intro h v
    simp [h]

end Single

section Family
variable {R V I : Type*} [Ring R] [AddCommGroup V] [Module R V]
variable {W : I → Type*} [∀ i, AddCommGroup (W i)] [∀ i, Module R (W i)]

/-- A separating family on reflected directions. No bonding maps, limits
or uniform bound on the finite stage dimensions are asserted. -/
def FamilyTransverse (S : ∀ i, V →ₗ[R] W i) (T : V →ₗ[R] V) : Prop :=
  ∀ v, (∀ i, S i (v - T v) = 0) → v - T v = 0

theorem family_twisted_nonneg_iff
    (B : ∀ i, W i → W i → ℝ)
    (hzero : ∀ i, B i 0 0 = 0)
    (hneg : ∀ i x y, B i x (-y) = - B i x y)
    (hpos : ∀ i x, x ≠ 0 → 0 < B i x x)
    (S : ∀ i, V →ₗ[R] W i) (T : V →ₗ[R] V)
    (hT : ∀ v, T (T v) = v) (ht : FamilyTransverse S T) :
    (∀ i v, 0 ≤ twisted (B i) (S i) T v) ↔ T = LinearMap.id := by
  constructor
  · intro h
    ext v
    have hz : ∀ i, S i (v - T v) = 0 := by
      intro i
      have he := (twisted_nonneg_iff_synthesis (B i) (hzero i)
        (hneg i) (hpos i) (S i) T hT).mp (h i)
      exact (synthesis_invariant_iff_difference (S i) T).mp he v
    exact (sub_eq_zero.mp (ht v hz)).symm
  · intro h i
    apply (twisted_nonneg_iff_synthesis (B i) (hzero i) (hneg i)
      (hpos i) (S i) T hT).mpr
    intro v
    simp [h]

end Family
end InfoGeometry.Canonical.SynthesisFaithfulnessCriterion
