/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
module

public import InfoGeometry.Noncommutative.JacobsonRadicalQuasiRegularity
public import Mathlib.Analysis.Normed.Ring.Units
public import Mathlib.Analysis.Normed.Algebra.Basic
public import Mathlib.Topology.Connected.PathConnected
import Mathlib.Topology.Algebra.Group.Units
import Mathlib.Tactic.NoncommRing

@[expose] public section

/-!
# Noncommutative Topology of Units, Connected Component of Identity `GL₀(A)`, and Unipotents

This module formalizes the topological `K₁` identity component `UnitIdComp A`
(analogous to `GL₀(A)`) over an **arbitrary noncommutative normed real algebra**
`[NormedRing A] [NormedAlgebra ℝ A] [HasSummableGeomSeries A]`:

1. **Path-Connectedness of Nearby Units (`joined_of_nearby`)**:
   If `‖(v : A) - (u : A)‖ < ‖(↑u⁻¹ : A)‖⁻¹`, then the linear segment
   `t ↦ u + t • (v - u)` lies entirely in `Aˣ`, giving `Joined u v`.
2. **Clopen Normal Subgroup `UnitIdComp A`**:
   `UnitIdComp A := { u : Aˣ | Joined (1 : Aˣ) u }` is closed under multiplication,
   inversion, and conjugation, and is both open and closed (`IsClopen`) in `Aˣ`.
3. **Unipotents Lie in `GL₀(A)`**:
   For any nilpotent element `a : A` (`a^n = 0`), every unit `u : Aˣ` with
   `(u : A) = 1 - a` connects continuously to `1` via `t ↦ 1 - t • a`, hence
   `u ∈ UnitIdComp A`.
-/

namespace InfoGeometry.Noncommutative.NoncommutativeTopologyUnitsHomotopy

open InfoGeometry.Noncommutative.JacobsonRadicalQuasiRegularity

section UnitsIdentityComponent

variable {A : Type*} [NormedRing A] [HasSummableGeomSeries A]

/-- The path-connected component of the identity `1` in the unit group `Aˣ` (topological `GL₀(A)`). -/
def UnitIdComp (A : Type*) [NormedRing A] [HasSummableGeomSeries A] : Set Aˣ :=
  { u : Aˣ | Joined (1 : Aˣ) u }

theorem one_mem_unitIdComp : (1 : Aˣ) ∈ UnitIdComp A :=
  Joined.refl 1

theorem mul_mem_unitIdComp {u v : Aˣ}
    (hu : u ∈ UnitIdComp A) (hv : v ∈ UnitIdComp A) :
    u * v ∈ UnitIdComp A := by
  simpa [UnitIdComp, one_mul] using hu.mul hv

theorem inv_mem_unitIdComp {u : Aˣ} (hu : u ∈ UnitIdComp A) :
    u⁻¹ ∈ UnitIdComp A := by
  simpa [UnitIdComp, inv_one] using hu.inv

theorem conj_mem_unitIdComp (g : Aˣ) {u : Aˣ} (hu : u ∈ UnitIdComp A) :
    g * u * g⁻¹ ∈ UnitIdComp A := by
  have h1 : Joined (g * (1 : Aˣ)) (g * u) := (Joined.refl g).mul hu
  have h2 : Joined (g * (1 : Aˣ) * g⁻¹) (g * u * g⁻¹) := h1.mul (Joined.refl g⁻¹)
  simpa [UnitIdComp, mul_one, mul_inv_cancel] using h2

end UnitsIdentityComponent

section NearbyAndUnipotents

variable {A : Type*} [NormedRing A] [NormedAlgebra ℝ A] [HasSummableGeomSeries A]

/-- **Linear Perturbation Path in `Aˣ`**:
any two units `u, v : Aˣ` satisfying `‖(v : A) - (u : A)‖ < ‖(↑u⁻¹ : A)‖⁻¹` are joined
by the straight-line path `t ↦ u + t • (v - u)` inside `Aˣ`. -/
theorem joined_of_nearby {u v : Aˣ} (h : ‖(v : A) - (u : A)‖ < ‖(↑u⁻¹ : A)‖⁻¹) :
    Joined u v := by
  have hbound : ∀ t : unitInterval, ‖(t : ℝ) • ((v : A) - (u : A))‖ < ‖(↑u⁻¹ : A)‖⁻¹ := by
    intro t
    have ht0 : 0 ≤ (t : ℝ) := t.2.1
    have ht1 : (t : ℝ) ≤ 1 := t.2.2
    have hle : ‖(t : ℝ) • ((v : A) - (u : A))‖ ≤ |(t : ℝ)| * ‖(v : A) - (u : A)‖ := by
      simpa [Real.norm_eq_abs] using norm_smul_le (t : ℝ) ((v : A) - (u : A))
    have hle2 : |(t : ℝ)| * ‖(v : A) - (u : A)‖ ≤ 1 * ‖(v : A) - (u : A)‖ := by
      rw [abs_of_nonneg ht0]
      exact mul_le_mul_of_nonneg_right ht1 (norm_nonneg _)
    exact lt_of_le_of_lt (hle.trans (by simpa using hle2)) h
  let γfun : unitInterval → Aˣ := fun t =>
    u.add ((t : ℝ) • ((v : A) - (u : A))) (hbound t)
  have hγ_cont : Continuous γfun := by
    rw [Units.isOpenEmbedding_val.continuous_iff]
    change Continuous (fun t : unitInterval => (u : A) + (t : ℝ) • ((v : A) - (u : A)))
    exact continuous_const.add (continuous_subtype_val.smul continuous_const)
  have hγ0 : γfun 0 = u := by
    ext
    simp [γfun]
  have hγ1 : γfun 1 = v := by
    ext
    simp [γfun]
  exact ⟨⟨⟨γfun, hγ_cont⟩, hγ0, hγ1⟩⟩

/-- `UnitIdComp A` is open in the unit group `Aˣ`. -/
theorem isOpen_unitIdComp : IsOpen (UnitIdComp A) := by
  rw [isOpen_iff_forall_mem_open]
  intro u hu
  rcases subsingleton_or_nontrivial A with hsub | hnt
  · refine ⟨Set.univ, fun v _ => ?_, isOpen_univ, trivial⟩
    have hvu : v = u := Units.ext (Subsingleton.elim _ _)
    subst hvu
    exact hu
  · refine ⟨Units.val ⁻¹' Metric.ball (u : A) ‖(↑u⁻¹ : A)‖⁻¹, ?_, ?_, ?_⟩
    · intro v hv
      rw [Set.mem_preimage, Metric.mem_ball, dist_eq_norm] at hv
      exact hu.trans (joined_of_nearby hv)
    · exact Metric.isOpen_ball.preimage Units.continuous_val
    · rw [Set.mem_preimage, Metric.mem_ball, dist_self, inv_pos]
      exact Units.norm_pos u⁻¹

/-- `UnitIdComp A` is closed in the unit group `Aˣ`. -/
theorem isClosed_unitIdComp : IsClosed (UnitIdComp A) := by
  rw [← isOpen_compl_iff, isOpen_iff_forall_mem_open]
  intro u hu
  rcases subsingleton_or_nontrivial A with hsub | hnt
  · exfalso
    have hu1 : u = 1 := Units.ext (Subsingleton.elim _ _)
    subst hu1
    exact hu one_mem_unitIdComp
  · refine ⟨Units.val ⁻¹' Metric.ball (u : A) ‖(↑u⁻¹ : A)‖⁻¹, ?_, ?_, ?_⟩
    · intro v hv hvin
      rw [Set.mem_preimage, Metric.mem_ball, dist_eq_norm] at hv
      exact hu (hvin.trans (joined_of_nearby hv).symm)
    · exact Metric.isOpen_ball.preimage Units.continuous_val
    · rw [Set.mem_preimage, Metric.mem_ball, dist_self, inv_pos]
      exact Units.norm_pos u⁻¹

/-- The identity component `UnitIdComp A` (`GL₀(A)`) is clopen in `Aˣ`. -/
theorem isClopen_unitIdComp : IsClopen (UnitIdComp A) :=
  ⟨isClosed_unitIdComp, isOpen_unitIdComp⟩

/-- **Unipotents Lie in `GL₀(A)`**:
for any nilpotent element `a : A` (`a^n = 0`), every unit `u : Aˣ` with `(u : A) = 1 - a`
lies in the identity path component `UnitIdComp A`. -/
theorem unipotent_mem_unitIdComp {a : A} {n : ℕ} (hn : a ^ n = 0)
    {u : Aˣ} (hu : (u : A) = 1 - a) :
    u ∈ UnitIdComp A := by
  have hnil : ∀ t : unitInterval, ((t : ℝ) • a) ^ n = 0 := by
    intro t
    rw [smul_pow, hn, smul_zero]
  let γfun : unitInterval → Aˣ := fun t =>
    (isUnit_one_sub_of_nilpotent (hnil t)).unit
  have hγ_val : ∀ t : unitInterval, (γfun t : A) = 1 - (t : ℝ) • a := fun t =>
    IsUnit.unit_spec (isUnit_one_sub_of_nilpotent (hnil t))
  have hγ_cont : Continuous γfun := by
    rw [Units.isOpenEmbedding_val.continuous_iff]
    change Continuous (fun t : unitInterval => (γfun t : A))
    have hfun : (fun t : unitInterval => (γfun t : A)) =
        fun t : unitInterval => 1 - (t : ℝ) • a := funext hγ_val
    rw [hfun]
    exact continuous_const.sub (continuous_subtype_val.smul continuous_const)
  have hγ0 : γfun 0 = 1 := by
    ext
    rw [hγ_val 0]
    simp
  have hγ1 : γfun 1 = u := by
    ext
    rw [hγ_val 1, hu]
    simp
  exact ⟨⟨⟨γfun, hγ_cont⟩, hγ0, hγ1⟩⟩

end NearbyAndUnipotents

end InfoGeometry.Noncommutative.NoncommutativeTopologyUnitsHomotopy
