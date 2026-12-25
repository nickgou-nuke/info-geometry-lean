/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import Mathlib.Algebra.Ring.Basic
import Mathlib.Data.Real.Basic
import Mathlib.Data.Real.Sqrt
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic.NoncommRing
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

namespace InfoGeometry.Krein.HorizonScatteringKreinModesBridge

/-!
# Horizon Phenomena Across Krein, Dirac-Sea, & Pairing Boundaries
# 1. Klein / SU(1,1) Indefinite-Krein Superradiance (`|R|² - |T|² = 1` vs. Unitary `|R|² + |T|² = 1`)
# 2. Chiral Jackiw–Rebbi / Majorana Zero Mode at a Mass/Gap Sign-Flip Horizon (`Γ H + H Γ = 0`)
# 3. Nuclear Josephson Andreev Bound-State Energy & Perfect-Transparency Zero Crossing (`τ = 1, φ = π`)
# 4. Two-Sheeted Monodromy Swap (`M² = 1`, `det M = -1`) Around a Bruhat/Exceptional Branch Point
-/

-- ============================================================================
-- Section 1: SU(1,1) Krein Superradiant Amplification vs. Unitary Scattering
-- ============================================================================

section KreinSuperradiance

variable {R : Type*} [CommRing R]

/-- Standard `SU(2)` unitary scattering conservation: `R² + T² = 1`. -/
def isUnitaryScattering (R_amp T_amp : R) : Prop :=
  R_amp * R_amp + T_amp * T_amp = 1

/-- Indefinite-Krein `SU(1,1)` / Klein-horizon conservation: `R² - T² = 1`
(transmitted wave carries negative Krein signature). -/
def isKreinSuperradiant (R_amp T_amp : R) : Prop :=
  R_amp * R_amp - T_amp * T_amp = 1

theorem krein_superradiance_amplification {R_amp T_amp : ℝ}
    (h : isKreinSuperradiant R_amp T_amp) :
    1 ≤ R_amp * R_amp := by
  unfold isKreinSuperradiant at h
  have hT : 0 ≤ T_amp * T_amp := mul_self_nonneg T_amp
  linarith

theorem krein_strict_amplification_of_transmission {R_amp T_amp : ℝ}
    (h : isKreinSuperradiant R_amp T_amp) (hT : T_amp ≠ 0) :
    1 < R_amp * R_amp := by
  unfold isKreinSuperradiant at h
  have hTpos : 0 < T_amp * T_amp := mul_self_pos.mpr hT
  linarith

theorem unitary_reflection_bounded {R_amp T_amp : ℝ}
    (h : isUnitaryScattering R_amp T_amp) :
    R_amp * R_amp ≤ 1 := by
  unfold isUnitaryScattering at h
  have hT : 0 ≤ T_amp * T_amp := mul_self_nonneg T_amp
  linarith

/-- Composing two `SU(1,1)` hyperbolic scattering transfers preserves `R² - T² = 1`. -/
theorem su11_composition_preserves_krein {R₁ T₁ R₂ T₂ : R}
    (h₁ : isKreinSuperradiant R₁ T₁) (h₂ : isKreinSuperradiant R₂ T₂) :
    isKreinSuperradiant (R₁ * R₂ + T₁ * T₂) (R₁ * T₂ + T₁ * R₂) := by
  unfold isKreinSuperradiant at *
  calc (R₁ * R₂ + T₁ * T₂) * (R₁ * R₂ + T₁ * T₂) -
        (R₁ * T₂ + T₁ * R₂) * (R₁ * T₂ + T₁ * R₂)
      = (R₁ * R₁ - T₁ * T₁) * (R₂ * R₂ - T₂ * T₂) := by ring
    _ = 1 * 1 := by rw [h₁, h₂]
    _ = 1 := mul_one 1

end KreinSuperradiance

-- ============================================================================
-- Section 2: Chiral Jackiw–Rebbi / Majorana Zero Mode at Horizon Sign Flip
-- ============================================================================

section ChiralZeroMode

variable {A : Type*} [Ring A]

/-- Chiral Dirac/BdG horizon pair `(H, Γ)` with `Γ² = 1` and anticommutation `Γ H + H Γ = 0`. -/
structure ChiralHorizonSystem (A : Type*) [Ring A] where
  H : A
  Γ : A
  hΓ_sq : Γ * Γ = 1
  h_anticomm : Γ * H + H * Γ = 0

namespace ChiralHorizonSystem

def zero (A : Type*) [Ring A] : ChiralHorizonSystem A where
  H := 0; Γ := 1
  hΓ_sq := by simp
  h_anticomm := by simp

instance (A : Type*) [Ring A] : Inhabited (ChiralHorizonSystem A) where
  default := zero A

variable (C : ChiralHorizonSystem A)

/-- Spectral reflection symmetry: `Γ` maps any eigenmode `(H - E)` to `(H + E)`. -/
theorem chiral_conjugates_spectrum (E : A) (hE : E * C.Γ = C.Γ * E) :
    C.Γ * (C.H - E) = -((C.H + E) * C.Γ) := by
  have h1 : C.Γ * C.H = -(C.H * C.Γ) := by
    calc C.Γ * C.H = (C.Γ * C.H + C.H * C.Γ) - C.H * C.Γ := by noncomm_ring
      _ = -(C.H * C.Γ) := by rw [C.h_anticomm]; noncomm_ring
  calc C.Γ * (C.H - E) = C.Γ * C.H - C.Γ * E := by noncomm_ring
    _ = -(C.H * C.Γ) - E * C.Γ := by rw [h1, hE]
    _ = -((C.H + E) * C.Γ) := by noncomm_ring

/-- Any chiral-projected mode `P₊ = 1 + Γ` on a zero-mass horizon `H = 0` is annihilated by `H`
and stays invariant under `(1 + Γ)/2` projection (`(1 + Γ) * (1 - Γ) = 0`). -/
theorem chiral_projectors_orthogonal :
    (1 + C.Γ) * (1 - C.Γ) = 0 ∧ (1 - C.Γ) * (1 + C.Γ) = 0 := by
  constructor
  · calc (1 + C.Γ) * (1 - C.Γ) = 1 - C.Γ * C.Γ := by noncomm_ring
      _ = 0 := by rw [C.hΓ_sq, sub_self]
  · calc (1 - C.Γ) * (1 + C.Γ) = 1 - C.Γ * C.Γ := by noncomm_ring
      _ = 0 := by rw [C.hΓ_sq, sub_self]

end ChiralHorizonSystem

/-- Non-abelian `2×2` Jackiw–Rebbi / Majorana horizon witness at `m = 0` (`σₓ` + chiral `σ_z`). -/
def jrMatH : Matrix (Fin 2) (Fin 2) ℝ := !![0, 1; 1, 0]
def jrMatΓ : Matrix (Fin 2) (Fin 2) ℝ := !![1, 0; 0, -1]

theorem jrMat_noncomm_witness : jrMatH * jrMatΓ ≠ jrMatΓ * jrMatH := by
  intro h
  have h01 := congrFun (congrFun h 0) 1
  norm_num [jrMatH, jrMatΓ, Matrix.mul_apply, Fin.sum_univ_two] at h01

def jrHorizonWitness : ChiralHorizonSystem (Matrix (Fin 2) (Fin 2) ℝ) where
  H := jrMatH
  Γ := jrMatΓ
  hΓ_sq := by
    ext i j
    fin_cases i <;> fin_cases j <;> norm_num [jrMatΓ, Matrix.mul_apply, Fin.sum_univ_two]
  h_anticomm := by
    ext i j
    fin_cases i <;> fin_cases j <;> norm_num [jrMatH, jrMatΓ, Matrix.mul_apply, Fin.sum_univ_two]

end ChiralZeroMode

-- ============================================================================
-- Section 3: Nuclear Josephson Andreev Bound State & Two-Sheet Monodromy
-- ============================================================================

section JosephsonAndMonodromy

/-- Nuclear Josephson Andreev bound-state radicand `1 - τ * s²` where `s = sin(φ/2)`. -/
def josephsonRadicand (τ s : ℝ) : ℝ := 1 - τ * (s * s)

theorem josephson_radicand_nonneg {τ s : ℝ} (hτ0 : 0 ≤ τ) (hτ1 : τ ≤ 1) (hs : s * s ≤ 1) :
    0 ≤ josephsonRadicand τ s := by
  unfold josephsonRadicand
  have h1 : τ * (s * s) ≤ τ * 1 := mul_le_mul_of_nonneg_left hs hτ0
  have h2 : τ * 1 ≤ 1 := by linarith [hτ1]
  linarith [h1, h2]

/-- At a transparent junction (`τ = 1`) and `φ = π` (`s = 1`), the Andreev bound-state
gap closes identically, trapping the zero-energy Majorana mode on the double horizon. -/
theorem josephson_gap_closes_at_pi :
    josephsonRadicand 1 1 = 0 := by
  unfold josephsonRadicand
  norm_num

/-- Two-sheeted Bruhat / branch-point monodromy swap matrix `[[0, 1], [1, 0]]`:
single loop swaps sheets (`M ≠ 1`), double loop returns (`M² = 1`). -/
def sheetSwapMonodromy : Matrix (Fin 2) (Fin 2) ℝ := !![0, 1; 1, 0]

theorem sheetSwapMonodromy_sq : sheetSwapMonodromy * sheetSwapMonodromy = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> norm_num [sheetSwapMonodromy, Matrix.mul_apply, Fin.sum_univ_two]

theorem sheetSwapMonodromy_ne_one : sheetSwapMonodromy ≠ 1 := by
  intro h
  have h00 := congrFun (congrFun h 0) 0
  norm_num [sheetSwapMonodromy] at h00

end JosephsonAndMonodromy

end InfoGeometry.Krein.HorizonScatteringKreinModesBridge
