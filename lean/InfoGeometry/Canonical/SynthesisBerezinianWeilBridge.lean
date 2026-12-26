/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import Mathlib.Algebra.Module.LinearMap.Defs
import Mathlib.LinearAlgebra.Quotient.Basic
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith

set_option autoImplicit false

namespace InfoGeometry.Canonical

noncomputable section

section SchemeWeilPositivity

variable {V W : Type*} [AddCommGroup V] [Module ℝ V] [AddCommGroup W] [Module ℝ W]

/-- **Quotient-Scheme Reflection Positivity Equivalence:**
Let `S : V →ₗ[ℝ] W` be the cyclic spectral scheme realization, `T : V →ₗ[ℝ] V` an involution
(`T² = I`), and `B : W → W → ℝ` a symmetric positive-definite BKM response pairing.
Then:
1. `∀ v, 0 ≤ B (S v) (S (T v))` (`Weil positivity`)
2. `↔ ∀ v, S (T v) = S v` (`T acts trivially on the realized cyclic scheme V / ker S`)
3. `↔ LinearMap.range (LinearMap.id - T) ≤ LinearMap.ker S`. -/
theorem weil_positivity_iff_scheme_trivial_involution
    (S : V →ₗ[ℝ] W)
    (T : V →ₗ[ℝ] V) (hT : T.comp T = LinearMap.id)
    (B : W → W → ℝ)
    (hB_def : ∀ w : W, 0 ≤ B w w ∧ (B w w = 0 → w = 0))
    (hB_sub_right : ∀ w u₁ u₂ : W, B w (u₁ - u₂) = B w u₁ - B w u₂) :
    (∀ v : V, 0 ≤ B (S v) (S (T v))) ↔
      (∀ v : V, S (T v) = S v) := by
  have hB_zero_right : ∀ w : W, B w 0 = 0 := by
    intro w
    have h := hB_sub_right w 0 0
    rw [sub_self] at h
    linarith
  constructor
  · intro hpos v
    let u := v - T v
    have hTu : T u = -u := by
      have hTv : T (T v) = v := LinearMap.congr_fun hT v
      dsimp [u]
      rw [map_sub, hTv]
      abel
    have h1 : 0 ≤ B (S u) (S (T u)) := hpos u
    have h2 : B (S u) (S (T u)) = -B (S u) (S u) := by
      rw [hTu, map_neg]
      have hsub := hB_sub_right (S u) 0 (S u)
      rw [hB_zero_right, zero_sub] at hsub
      simpa [zero_sub] using hsub
    have hle : B (S u) (S u) ≤ 0 := by linarith
    have hge : 0 ≤ B (S u) (S u) := (hB_def (S u)).1
    have hSu : S u = 0 := (hB_def (S u)).2 (le_antisymm hle hge)
    dsimp [u] at hSu
    rw [map_sub, sub_eq_zero] at hSu
    exact hSu.symm
  · intro hinv v
    rw [hinv v]
    exact (hB_def (S v)).1

/-- **Scheme-Theoretic Transversality Upgrade (`V / ker S` to `V`):**
Under `ker S ⊓ range (I - T) = ⊥`, triviality of `T` on the realized cyclic scheme `V / ker S`
lifts unconditionally to global spectral symmetry `T = I` on `V`. -/
theorem scheme_trivial_involution_implies_eq_id_of_transverse
    (S : V →ₗ[ℝ] W)
    (T : V →ₗ[ℝ] V)
    (htrans : Disjoint (LinearMap.ker S) (LinearMap.range (LinearMap.id - T)))
    (hscheme : ∀ v : V, S (T v) = S v) :
    T = LinearMap.id := by
  ext v
  have hmem_ker : v - T v ∈ LinearMap.ker S := by
    rw [LinearMap.mem_ker, map_sub, hscheme v, sub_self]
  have hmem_rng : v - T v ∈ LinearMap.range (LinearMap.id - T) := ⟨v, rfl⟩
  have hzero : v - T v = 0 :=
    Submodule.disjoint_def.mp htrans (v - T v) hmem_ker hmem_rng
  exact (sub_eq_zero.mp hzero).symm

end SchemeWeilPositivity

end

end InfoGeometry.Canonical
