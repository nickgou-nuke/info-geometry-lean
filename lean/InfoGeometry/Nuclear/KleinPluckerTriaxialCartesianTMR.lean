/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import Mathlib.Algebra.Ring.Basic
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NoncommRing
import Mathlib.Tactic.Ring

namespace InfoGeometry.Nuclear.KleinPluckerTriaxialCartesianTMR

/-!
# Klein–Plücker Quadric Chart-Switching & 3D Cartesian 1D×1D×1D TMR Factorization

Exact algebraic and real-analytic foundation for singularity-free triaxial
nuclear deformation and Bruhat-horizon chart switching:

1. **Klein–Plücker Quadric & Bruhat Chart-Switching**:
   Exact Plücker relation `p₁₂ p₃₄ - p₁₃ p₂₄ + p₁₄ p₂₃ = 0` on `Λ² R⁴`,
   top/bottom block-swap chart switching through `p₁₂ = 0`, and split-(3,3)
   isotropic `α`-plane nullity.
2. **Smooth Volume-Preserving Triaxial Quadrupole Invariants**:
   Polynomial invariant `Q₀² + 3 Q₂² = 4(x² + y² + z² - xy - yz - zx)` vanishing
   smoothly at `x = y = z` with no `(β, γ)` coordinate pole.
3. **3D Cartesian 1D×1D×1D TMR Gaussian Factorization & `D₂ₕ` Commutation**:
   Exact `exp` splitting along `(x, y, z)` and preservation of all three
   Cartesian reflection/signature symmetries under commutators and Cayley steps.
-/

section KleinPluckerQuadric

variable {R : Type*} [CommRing R]

def p12 (u v : Fin 4 → R) : R := u 0 * v 1 - u 1 * v 0
def p13 (u v : Fin 4 → R) : R := u 0 * v 2 - u 2 * v 0
def p14 (u v : Fin 4 → R) : R := u 0 * v 3 - u 3 * v 0
def p23 (u v : Fin 4 → R) : R := u 1 * v 2 - u 2 * v 1
def p24 (u v : Fin 4 → R) : R := u 1 * v 3 - u 3 * v 1
def p34 (u v : Fin 4 → R) : R := u 2 * v 3 - u 3 * v 2

def pluckerVec (u v : Fin 4 → R) : Fin 6 → R :=
  ![p12 u v, p13 u v, p14 u v, p23 u v, p24 u v, p34 u v]

def swapTopBottom (u : Fin 4 → R) : Fin 4 → R :=
  ![u 2, u 3, u 0, u 1]

def pluckerBilin (x y : Fin 6 → R) : R :=
  x 0 * y 5 - x 1 * y 4 + x 2 * y 3 + x 3 * y 2 - x 4 * y 1 + x 5 * y 0

/-- Exact Klein–Plücker quadric relation `p₁₂ p₃₄ - p₁₃ p₂₄ + p₁₄ p₂₃ = 0`. -/
theorem plucker_quadric_identity (u v : Fin 4 → R) :
    p12 u v * p34 u v - p13 u v * p24 u v + p14 u v * p23 u v = 0 := by
  unfold p12 p13 p14 p23 p24 p34
  ring

/-- Swapping top and bottom 2-blocks `(u₀, u₁) ↔ (u₂, u₃)` maps the affine
Bruhat minor `p₁₂ = det A` to `p₃₄ = det B` while preserving the Plücker quadric. -/
theorem plucker_bruhat_chart_switch (u v : Fin 4 → R) :
    p12 (swapTopBottom u) (swapTopBottom v) = p34 u v ∧
    p34 (swapTopBottom u) (swapTopBottom v) = p12 u v ∧
    p12 (swapTopBottom u) (swapTopBottom v) * p34 (swapTopBottom u) (swapTopBottom v) -
      p13 (swapTopBottom u) (swapTopBottom v) * p24 (swapTopBottom u) (swapTopBottom v) +
      p14 (swapTopBottom u) (swapTopBottom v) * p23 (swapTopBottom u) (swapTopBottom v) = 0 := by
  refine ⟨?_, ?_, plucker_quadric_identity (swapTopBottom u) (swapTopBottom v)⟩
  · unfold p12 p34 swapTopBottom
    simp
  · unfold p12 p34 swapTopBottom
    simp

/-- At the Bruhat horizon `p₁₂ = 0`, the off-diagonal Plücker minors satisfy
`p₁₄ p₂₃ = p₁₃ p₂₄` without any affine inversion singularity. -/
theorem plucker_horizon_rank_relation {u v : Fin 4 → R} (h0 : p12 u v = 0) :
    p14 u v * p23 u v = p13 u v * p24 u v := by
  have hq := plucker_quadric_identity u v
  rw [h0, zero_mul, zero_sub] at hq
  exact eq_of_sub_eq_zero (by
    calc p14 u v * p23 u v - p13 u v * p24 u v
        = -(p13 u v * p24 u v) + p14 u v * p23 u v := by ring
      _ = 0 := hq)

/-- Any vector solving the Plücker quadric is null for the split-`(3,3)` bilinear form. -/
theorem pluckerBilin_self_eq_zero_of_quadric {x : Fin 6 → R}
    (hq : x 0 * x 5 - x 1 * x 4 + x 2 * x 3 = 0) :
    pluckerBilin x x = 0 := by
  calc pluckerBilin x x
      = 2 * (x 0 * x 5 - x 1 * x 4 + x 2 * x 3) := by
          unfold pluckerBilin
          ring
    _ = 2 * 0 := by rw [hq]
    _ = 0 := mul_zero 2

/-- Every pair of bivectors `u ∧ v` and `u ∧ w` sharing a base point `u` lies in
a totally isotropic `α`-plane sheet of the Klein–Plücker quadric. -/
theorem alpha_sheet_isotropic (u v w : Fin 4 → R) :
    pluckerBilin (pluckerVec u v) (pluckerVec u w) = 0 := by
  unfold pluckerBilin pluckerVec p12 p13 p14 p23 p24 p34
  simp
  ring

end KleinPluckerQuadric

section TriaxialQuadrupoleSmoothness

variable {R : Type*} [CommRing R]

def hillWheelerQ0 (x y z : R) : R := 2 * z - x - y
def hillWheelerQ2 (x y : R) : R := x - y

/-- Exact `(Q₀, Q₂)` polynomial invariant eliminating the `(β, γ)` polar singularity. -/
theorem triaxial_quadrupole_poly_invariant (x y z : R) :
    (hillWheelerQ0 x y z) ^ 2 + 3 * (hillWheelerQ2 x y) ^ 2 =
      4 * (x ^ 2 + y ^ 2 + z ^ 2 - x * y - y * z - z * x) := by
  unfold hillWheelerQ0 hillWheelerQ2
  ring

/-- Smooth vanishing of both quadrupole components at spherical symmetry `x = y = z`. -/
theorem triaxial_spherical_vanish (w : R) :
    hillWheelerQ0 w w w = 0 ∧ hillWheelerQ2 w w = 0 := by
  unfold hillWheelerQ0 hillWheelerQ2
  constructor <;> ring

end TriaxialQuadrupoleSmoothness

section CartesianTMRAndD2h

/-- Exact 1D×1D×1D Cartesian factorization of the finite-range Tian–Ma–Ring
Gaussian pairing kernel along the principal triaxial axes. -/
theorem tmr_gaussian_cartesian_factorization (x₁₂ y₁₂ z₁₂ a : ℝ) :
    Real.exp (-(x₁₂ ^ 2 + y₁₂ ^ 2 + z₁₂ ^ 2) / (4 * a ^ 2)) =
      Real.exp (-(x₁₂ ^ 2) / (4 * a ^ 2)) *
      Real.exp (-(y₁₂ ^ 2) / (4 * a ^ 2)) *
      Real.exp (-(z₁₂ ^ 2) / (4 * a ^ 2)) := by
  have hsplit :
      -(x₁₂ ^ 2 + y₁₂ ^ 2 + z₁₂ ^ 2) / (4 * a ^ 2) =
        -(x₁₂ ^ 2) / (4 * a ^ 2) + -(y₁₂ ^ 2) / (4 * a ^ 2) + -(z₁₂ ^ 2) / (4 * a ^ 2) := by
    ring
  rw [hsplit, Real.exp_add, Real.exp_add]

variable {A : Type*} [Ring A]

/-- If `R` and `H` preserve all three `D₂ₕ` reflection symmetries `Sx, Sy, Sz`,
then so does their commutator `[R, H]`. -/
theorem d2h_comm_preserves {Sx Sy Sz R H : A}
    (hxR : Sx * R = R * Sx) (hyR : Sy * R = R * Sy) (hzR : Sz * R = R * Sz)
    (hxH : Sx * H = H * Sx) (hyH : Sy * H = H * Sy) (hzH : Sz * H = H * Sz) :
    Sx * (R * H - H * R) = (R * H - H * R) * Sx ∧
    Sy * (R * H - H * R) = (R * H - H * R) * Sy ∧
    Sz * (R * H - H * R) = (R * H - H * R) * Sz := by
  refine ⟨?_, ?_, ?_⟩
  · calc Sx * (R * H - H * R) = (Sx * R) * H - (Sx * H) * R := by noncomm_ring
      _ = (R * Sx) * H - (H * Sx) * R := by rw [hxR, hxH]
      _ = R * (Sx * H) - H * (Sx * R) := by noncomm_ring
      _ = R * (H * Sx) - H * (R * Sx) := by rw [hxH, hxR]
      _ = (R * H - H * R) * Sx := by noncomm_ring
  · calc Sy * (R * H - H * R) = (Sy * R) * H - (Sy * H) * R := by noncomm_ring
      _ = (R * Sy) * H - (H * Sy) * R := by rw [hyR, hyH]
      _ = R * (Sy * H) - H * (Sy * R) := by noncomm_ring
      _ = R * (H * Sy) - H * (R * Sy) := by rw [hyH, hyR]
      _ = (R * H - H * R) * Sy := by noncomm_ring
  · calc Sz * (R * H - H * R) = (Sz * R) * H - (Sz * H) * R := by noncomm_ring
      _ = (R * Sz) * H - (H * Sz) * R := by rw [hzR, hzH]
      _ = R * (Sz * H) - H * (Sz * R) := by noncomm_ring
      _ = R * (H * Sz) - H * (R * Sz) := by rw [hzH, hzR]
      _ = (R * H - H * R) * Sz := by noncomm_ring

private lemma comm_cayley_single {S Ω inv1pΩ : A}
    (hS : S * Ω = Ω * S)
    (hL : inv1pΩ * (1 + Ω) = 1) (hR : (1 + Ω) * inv1pΩ = 1) :
    S * ((1 - Ω) * inv1pΩ) = ((1 - Ω) * inv1pΩ) * S := by
  have hSinv : inv1pΩ * S = S * inv1pΩ := by
    calc inv1pΩ * S = inv1pΩ * S * ((1 + Ω) * inv1pΩ) := by rw [hR, mul_one]
      _ = inv1pΩ * (S + S * Ω) * inv1pΩ := by noncomm_ring
      _ = inv1pΩ * (S + Ω * S) * inv1pΩ := by rw [hS]
      _ = (inv1pΩ * (1 + Ω)) * S * inv1pΩ := by noncomm_ring
      _ = S * inv1pΩ := by rw [hL, one_mul]
  calc S * ((1 - Ω) * inv1pΩ) = (S - S * Ω) * inv1pΩ := by noncomm_ring
    _ = (S - Ω * S) * inv1pΩ := by rw [hS]
    _ = (1 - Ω) * (S * inv1pΩ) := by noncomm_ring
    _ = (1 - Ω) * (inv1pΩ * S) := by rw [← hSinv]
    _ = ((1 - Ω) * inv1pΩ) * S := by noncomm_ring

/-- Every `D₂ₕ` symmetry commuting with the generator `Ω` is exactly preserved by
the rational Cayley retraction `(1 - Ω) * inv1pΩ`. -/
theorem d2h_cayley_preserves {Sx Sy Sz Ω inv1pΩ : A}
    (hx : Sx * Ω = Ω * Sx) (hy : Sy * Ω = Ω * Sy) (hz : Sz * Ω = Ω * Sz)
    (hL : inv1pΩ * (1 + Ω) = 1) (hR : (1 + Ω) * inv1pΩ = 1) :
    Sx * ((1 - Ω) * inv1pΩ) = ((1 - Ω) * inv1pΩ) * Sx ∧
    Sy * ((1 - Ω) * inv1pΩ) = ((1 - Ω) * inv1pΩ) * Sy ∧
    Sz * ((1 - Ω) * inv1pΩ) = ((1 - Ω) * inv1pΩ) * Sz :=
  ⟨comm_cayley_single hx hL hR, comm_cayley_single hy hL hR, comm_cayley_single hz hL hR⟩

end CartesianTMRAndD2h

end InfoGeometry.Nuclear.KleinPluckerTriaxialCartesianTMR
