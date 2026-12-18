/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Basic.Real.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

@[expose] public section

/-!
# General-N Orbital Pauli–Lagrange Identity, Multi-Orbital Gauge Invariance, and Timelike 4-Currents

Zero-structure, arbitrary finite-orbital (`s : Finset ι`) generalizations of the Kohn–Sham
kinetic defect and relativistic Dirac 4-current bounds:

1. `finset_pauli_lagrange_identity`: Exact arbitrary-`N` Lagrange identity
   `2 * ((∑ rᵢ²) (∑ drᵢ²) - (∑ rᵢ drᵢ)²) = ∑ᵢ ∑ⱼ (rᵢ drⱼ - rⱼ drᵢ)²`.
2. `finset_pauli_defect_nonneg`: Real non-negativity of the `N`-orbital Pauli defect.
3. `finset_relativistic_spinor_current_identity` & `finset_relativistic_spinor_current_nonneg`:
   Exact arbitrary-`N` timelike Minkowski norm identity `ρ² - j₁² - j₃² ≥ 0`.
4. `finset_skyrme_gauge_invariance`: Arbitrary-`N` Dobaczewski–Dudek local `U(1)` gauge
   invariance of the Skyrme kinetic-current combination `τ ρ - j²`.
-/

namespace InfoGeometry.Nuclear.GeneralNOrbitalPauliLagrange

open scoped BigOperators

section ArbitraryOrbitalLagrange

/-- **General `N`-Orbital Pauli–Lagrange Identity**:
For any finite orbital index set `s : Finset ι` and amplitudes/gradients `r, dr : ι → R`,
`2 * ((∑ rᵢ²) (∑ drᵢ²) - (∑ rᵢ drᵢ)²) = ∑ᵢ ∑ⱼ (rᵢ drⱼ - rⱼ drᵢ)²`. -/
theorem finset_pauli_lagrange_identity {ι R : Type*} [CommRing R]
    (s : Finset ι) (r dr : ι → R) :
    2 * ((∑ i ∈ s, r i ^ 2) * (∑ i ∈ s, dr i ^ 2) - (∑ i ∈ s, r i * dr i) ^ 2) =
      ∑ i ∈ s, ∑ j ∈ s, (r i * dr j - r j * dr i) ^ 2 := by
  have h1 :
      ∑ i ∈ s, ∑ j ∈ s, (r i * dr j - r j * dr i) ^ 2 =
        (∑ i ∈ s, ∑ j ∈ s, (r i ^ 2 * dr j ^ 2 + r j ^ 2 * dr i ^ 2)) -
          ∑ i ∈ s, ∑ j ∈ s, 2 * ((r i * dr i) * (r j * dr j)) := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    ring
  have h2 :
      ∑ i ∈ s, ∑ j ∈ s, (r i ^ 2 * dr j ^ 2 + r j ^ 2 * dr i ^ 2) =
        2 * ((∑ i ∈ s, r i ^ 2) * (∑ i ∈ s, dr i ^ 2)) := by
    have hsplit :
        ∑ i ∈ s, ∑ j ∈ s, (r i ^ 2 * dr j ^ 2 + r j ^ 2 * dr i ^ 2) =
          (∑ i ∈ s, ∑ j ∈ s, r i ^ 2 * dr j ^ 2) +
            ∑ i ∈ s, ∑ j ∈ s, r j ^ 2 * dr i ^ 2 := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_add_distrib
    have hp1 :
        ∑ i ∈ s, ∑ j ∈ s, r i ^ 2 * dr j ^ 2 =
          (∑ i ∈ s, r i ^ 2) * (∑ i ∈ s, dr i ^ 2) :=
      (Finset.sum_mul_sum s s (fun i => r i ^ 2) (fun j => dr j ^ 2)).symm
    have hp2 :
        ∑ i ∈ s, ∑ j ∈ s, r j ^ 2 * dr i ^ 2 =
          (∑ i ∈ s, r i ^ 2) * (∑ i ∈ s, dr i ^ 2) := by
      rw [Finset.sum_comm]
      exact (Finset.sum_mul_sum s s (fun j => r j ^ 2) (fun i => dr i ^ 2)).symm
    rw [hsplit, hp1, hp2]
    ring
  have h3 :
      ∑ i ∈ s, ∑ j ∈ s, 2 * ((r i * dr i) * (r j * dr j)) =
        2 * (∑ i ∈ s, r i * dr i) ^ 2 := by
    have hpull :
        ∑ i ∈ s, ∑ j ∈ s, 2 * ((r i * dr i) * (r j * dr j)) =
          2 * ∑ i ∈ s, ∑ j ∈ s, (r i * dr i) * (r j * dr j) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => (Finset.mul_sum _ _ _).symm
    rw [hpull, ← Finset.sum_mul_sum s s (fun i => r i * dr i) (fun j => r j * dr j), sq]
  rw [h1, h2, h3]
  ring

/-- **Unconditional `N`-Orbital Pauli Kinetic Defect Positivity** over `ℝ`. -/
theorem finset_pauli_defect_nonneg {ι : Type*} (s : Finset ι) (r dr : ι → ℝ) :
    0 ≤ (∑ i ∈ s, r i ^ 2) * (∑ i ∈ s, dr i ^ 2) - (∑ i ∈ s, r i * dr i) ^ 2 := by
  have h := finset_pauli_lagrange_identity s r dr
  have hnn : 0 ≤ ∑ i ∈ s, ∑ j ∈ s, (r i * dr j - r j * dr i) ^ 2 :=
    Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
  linarith

/-- **General `N`-Spinor Timelike Relativistic 4-Current Identity**:
For any finite orbital ensemble `s : Finset ι` of real Dirac spinors `(uᵢ, vᵢ)`,
`ρ² - j₁² - j₃² = 2 * ∑ᵢ ∑ⱼ (uᵢ vⱼ - uⱼ vᵢ)²`. -/
theorem finset_relativistic_spinor_current_identity {ι R : Type*} [CommRing R]
    (s : Finset ι) (u v : ι → R) :
    (∑ i ∈ s, (u i ^ 2 + v i ^ 2)) ^ 2 -
        (∑ i ∈ s, 2 * u i * v i) ^ 2 -
        (∑ i ∈ s, (u i ^ 2 - v i ^ 2)) ^ 2 =
      2 * ∑ i ∈ s, ∑ j ∈ s, (u i * v j - u j * v i) ^ 2 := by
  have hadd :
      (∑ i ∈ s, (u i ^ 2 + v i ^ 2)) =
        (∑ i ∈ s, u i ^ 2) + (∑ i ∈ s, v i ^ 2) :=
    Finset.sum_add_distrib
  have hsub :
      (∑ i ∈ s, (u i ^ 2 - v i ^ 2)) =
        (∑ i ∈ s, u i ^ 2) - (∑ i ∈ s, v i ^ 2) :=
    Finset.sum_sub_distrib _ _
  have hj :
      (∑ i ∈ s, 2 * u i * v i) = 2 * (∑ i ∈ s, u i * v i) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => by ring
  rw [hadd, hsub, hj]
  have hred :
      ((∑ i ∈ s, u i ^ 2) + ∑ i ∈ s, v i ^ 2) ^ 2 -
          (2 * ∑ i ∈ s, u i * v i) ^ 2 -
          ((∑ i ∈ s, u i ^ 2) - ∑ i ∈ s, v i ^ 2) ^ 2 =
        2 * (2 * ((∑ i ∈ s, u i ^ 2) * (∑ i ∈ s, v i ^ 2) - (∑ i ∈ s, u i * v i) ^ 2)) := by
    ring
  rw [hred, finset_pauli_lagrange_identity s u v]

/-- **Multi-Spinor Timelike 4-Current Positivity** over `ℝ`. -/
theorem finset_relativistic_spinor_current_nonneg {ι : Type*} (s : Finset ι) (u v : ι → ℝ) :
    0 ≤ (∑ i ∈ s, (u i ^ 2 + v i ^ 2)) ^ 2 -
      (∑ i ∈ s, 2 * u i * v i) ^ 2 -
      (∑ i ∈ s, (u i ^ 2 - v i ^ 2)) ^ 2 := by
  rw [finset_relativistic_spinor_current_identity]
  refine mul_nonneg (by positivity) ?_
  exact Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _

/-- **Multi-Orbital Dobaczewski–Dudek Local `U(1)` Gauge Invariance**:
Under a uniform phase-gradient shift `dSᵢ ↦ dSᵢ + θ` across all `N` occupied orbitals,
the total Skyrme kinetic-current combination `τ ρ - j²` is strictly invariant. -/
theorem finset_skyrme_gauge_invariance {ι R : Type*} [CommRing R]
    (s : Finset ι) (r dr dS : ι → R) (θ : R) :
    (∑ i ∈ s, (dr i ^ 2 + r i ^ 2 * (dS i + θ) ^ 2)) * (∑ i ∈ s, r i ^ 2) -
        (∑ i ∈ s, r i ^ 2 * (dS i + θ)) ^ 2 =
      (∑ i ∈ s, (dr i ^ 2 + r i ^ 2 * dS i ^ 2)) * (∑ i ∈ s, r i ^ 2) -
        (∑ i ∈ s, r i ^ 2 * dS i) ^ 2 := by
  have hτ :
      ∑ i ∈ s, (dr i ^ 2 + r i ^ 2 * (dS i + θ) ^ 2) =
        (∑ i ∈ s, (dr i ^ 2 + r i ^ 2 * dS i ^ 2)) +
          2 * θ * (∑ i ∈ s, r i ^ 2 * dS i) +
          θ ^ 2 * (∑ i ∈ s, r i ^ 2) := by
    have hexp :
        ∑ i ∈ s, (dr i ^ 2 + r i ^ 2 * (dS i + θ) ^ 2) =
          ∑ i ∈ s, ((dr i ^ 2 + r i ^ 2 * dS i ^ 2) +
            (2 * θ * (r i ^ 2 * dS i) + θ ^ 2 * r i ^ 2)) := by
      refine Finset.sum_congr rfl fun i _ => by ring
    rw [hexp]
    simp only [Finset.sum_add_distrib, ← Finset.mul_sum]
    ring
  have hj :
      ∑ i ∈ s, r i ^ 2 * (dS i + θ) =
        (∑ i ∈ s, r i ^ 2 * dS i) + θ * (∑ i ∈ s, r i ^ 2) := by
    have hexp :
        ∑ i ∈ s, r i ^ 2 * (dS i + θ) =
          ∑ i ∈ s, (r i ^ 2 * dS i + θ * r i ^ 2) := by
      refine Finset.sum_congr rfl fun i _ => by ring
    rw [hexp, Finset.sum_add_distrib, ← Finset.mul_sum]
  rw [hτ, hj]
  ring

end ArbitraryOrbitalLagrange

end InfoGeometry.Nuclear.GeneralNOrbitalPauliLagrange
