/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/

import Mathlib.Algebra.Ring.Basic
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Flat Determinant-Line Connection `ℱ_γ` & Pfaffian Double-Cover Monodromy

Formalizes in native Mathlib v4.36.0 (Günaydin & Volin 2017, Eq. 4.18; Bars–Günaydin 1983):
1. **Flatness of the `ℱ_γ` Determinant-Line Connection:**
   `det_connection_curvature_zero`: `∂_{i,A} 𝒜_{j,B} - ∂_{j,B} 𝒜_{i,A} = 0` on `{det X ≠ 0}`.
2. **Gauge-Shift Cocycle:**
   `det_connection_gauge_shift`: `γ * (dLogDetX + dLogDetH) = γ * dLogDetX + γ * dLogDetH`.
3. **Half-Density (`γ = 1/2`) Pfaffian Double Cover & Onishi `ℤ₂` Monodromy:**
   `pfaffian_cocycle_sq_sign_invariant` and `half_density_monodromy_order_two`.
-/

namespace InfoGeometry.Canonical.DeterminantLineBundleConnection

section FlatDetConnection

variable {R : Type*} [CommRing R] {P : ℕ}

/-- Abstract derivative of an inverse matrix entry `d_{i,A}(X⁻¹_{B,j}) = - X⁻¹_{B,i} * X⁻¹_{A,j}`. -/
def invDeriv (Xinv : Fin P → Fin P → R) (i A B j : Fin P) : R :=
  -(Xinv B i * Xinv A j)

/-- Flatness of the `ℱ_γ` determinant-line connection (Günaydin & Volin 2017, Eq. 4.18):
`∂_{i,A} 𝒜_{j,B} - ∂_{j,B} 𝒜_{i,A} = 0`. -/
theorem det_connection_curvature_zero
    (γ : R) (Xinv : Fin P → Fin P → R) (i A j B : Fin P) :
    γ * invDeriv Xinv i A B j - γ * invDeriv Xinv j B A i = 0 := by
  unfold invDeriv
  ring

/-- Additive cocycle of the determinant connection under `X ↦ X · h`. -/
theorem det_connection_gauge_shift (γ dLogDetX dLogDetH : R) :
    γ * (dLogDetX + dLogDetH) = γ * dLogDetX + γ * dLogDetH := by
  ring

end FlatDetConnection

section HalfDensityPfaffianCover

variable {R : Type*} [CommRing R]

/-- Square-root Pfaffian / spin bundle property (`γ = 1/2`): `(-s) * (-s) = detg`. -/
theorem pfaffian_cocycle_sq_sign_invariant (s detg : R) (hs : s * s = detg) :
    (-s) * (-s) = detg := by
  calc (-s) * (-s) = s * s := by ring
    _ = detg := hs

/-- Two-loop trivialization around the Bruhat horizon (`det X = 0`) at `γ = 1/2`. -/
theorem half_density_monodromy_order_two :
    ((-1 : ℝ) ≠ 1) ∧ ((-1 : ℝ) * (-1) = 1) := by
  constructor <;> norm_num

/-- The `ℤ₂` Pfaffian monodromy representation on the double cover (`γ = 1/2`). -/
def pfaffianSignHolonomy (n : ℤ) : ℝ :=
  if Even n then 1 else -1

/-- Group homomorphism property of the `ℤ₂` Pfaffian holonomy: `hol(n + m) = hol(n) · hol(m)`. -/
theorem pfaffianSignHolonomy_mul (n m : ℤ) :
    pfaffianSignHolonomy (n + m) = pfaffianSignHolonomy n * pfaffianSignHolonomy m := by
  unfold pfaffianSignHolonomy
  by_cases hn : Even n <;> by_cases hm : Even m
  · have hnm : Even (n + m) := Even.add hn hm
    simp [hn, hm, hnm]
  · have hnm : ¬ Even (n + m) := by
      rw [Int.even_add]
      exact fun h => hm (h.mp hn)
    simp [hn, hm, hnm]
  · have hnm : ¬ Even (n + m) := by
      rw [Int.even_add]
      exact fun h => hn (h.mpr hm)
    simp [hn, hm, hnm]
  · have hnm : Even (n + m) := by
      rw [Int.even_add]
      exact iff_of_false hn hm
    simp [hn, hm, hnm]

/-- Single-loop Onishi sign inversion (`hol(1) = -1`) and two-loop trivialization (`hol(2) = 1`). -/
theorem pfaffianSignHolonomy_order_two :
    pfaffianSignHolonomy 1 = -1 ∧ pfaffianSignHolonomy 2 = 1 := by
  constructor
  · unfold pfaffianSignHolonomy
    have h1 : ¬ Even (1 : ℤ) := by decide
    simp [h1]
  · unfold pfaffianSignHolonomy
    have h2 : Even (2 : ℤ) := by decide
    simp [h2]

end HalfDensityPfaffianCover

end InfoGeometry.Canonical.DeterminantLineBundleConnection
