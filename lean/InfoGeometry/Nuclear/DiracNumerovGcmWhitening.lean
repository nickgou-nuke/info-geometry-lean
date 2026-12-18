/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import Mathlib.Algebra.Ring.Basic
import Mathlib.Algebra.Star.Basic
import Mathlib.Algebra.Order.Ring.Defs
import Mathlib.Algebra.Order.Ring.Basic
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NoncommRing
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

namespace InfoGeometry.Nuclear.DiracNumerovGcmWhitening

/-!
### 1. Dirac Scalar vs. Baryon Density Inequality (`∫ ρ_s < A`)
-/

section DiracScalarVectorDensity

variable {R : Type*} [CommRing R] [LinearOrder R] [IsStrictOrderedRing R]

/--
Pointwise Dirac densities from upper (`u`) and lower (`l`) spinor components:
- Vector/baryon density: `ρ_v = u² + l²`
- Scalar density (Krein `γ⁰` form): `ρ_s = u² - l²`
-/
def diracVectorDensity (u l : R) : R := u * u + l * l
def diracScalarDensity (u l : R) : R := u * u - l * l

theorem dirac_vector_sub_scalar_eq (u l : R) :
    diracVectorDensity u l - diracScalarDensity u l = 2 * (l * l) := by
  unfold diracVectorDensity diracScalarDensity
  ring

theorem dirac_scalar_le_vector (u l : R) :
    diracScalarDensity u l ≤ diracVectorDensity u l := by
  have h : 0 ≤ 2 * (l * l) := mul_nonneg (by norm_num) (mul_self_nonneg l)
  linarith [dirac_vector_sub_scalar_eq u l]

theorem dirac_scalar_strict_lt_vector_of_lower_ne_zero {u l : R} (hl : l ≠ 0) :
    diracScalarDensity u l < diracVectorDensity u l := by
  have h : 0 < 2 * (l * l) := mul_pos (by norm_num) (mul_self_pos.mpr hl)
  linarith [dirac_vector_sub_scalar_eq u l]

theorem dirac_abs_scalar_le_vector (u l : R) :
    -diracVectorDensity u l ≤ diracScalarDensity u l ∧
    diracScalarDensity u l ≤ diracVectorDensity u l := by
  constructor
  · have h : 0 ≤ 2 * (u * u) := mul_nonneg (by norm_num) (mul_self_nonneg u)
    unfold diracVectorDensity diracScalarDensity
    linarith
  · exact dirac_scalar_le_vector u l

end DiracScalarVectorDensity

/-!
### 2. Fourth-Order Numerov Radial Discretization Exact Cancellation (Through `O(h⁵)`)
-/

section NumerovFourthOrder

variable {R : Type*} [CommRing R]

/--
Exact denominator-free 5th-order Taylor jet cancellation for the Numerov radial scheme:
`y(±h)` scaled by `120` and `y''(±h)` scaled by `6` satisfy
`(y₊ - 240 y₀ + y₋) = 5 h² (y''₊ + 60 y₂ + y''₋)` identically through `O(h⁵)`,
leaving `O(h⁶)` local truncation error.
-/
theorem numerov_stencil_exact_through_h5 (y₀ y₁ y₂ y₃ y₄ y₅ h : R) :
    let yPlus120 :=
      120 * y₀ + 120 * h * y₁ + 60 * h^2 * y₂ + 20 * h^3 * y₃ + 5 * h^4 * y₄ + h^5 * y₅
    let yMinus120 :=
      120 * y₀ - 120 * h * y₁ + 60 * h^2 * y₂ - 20 * h^3 * y₃ + 5 * h^4 * y₄ - h^5 * y₅
    let y2Plus6 :=
      6 * y₂ + 6 * h * y₃ + 3 * h^2 * y₄ + h^3 * y₅
    let y2Minus6 :=
      6 * y₂ - 6 * h * y₃ + 3 * h^2 * y₄ - h^3 * y₅
    3 * (yPlus120 - 240 * y₀ + yMinus120) - 5 * h^2 * (y2Plus6 + 60 * y₂ + y2Minus6) = 0 := by
  ring

/--
Numerov radial ODE step (`y'' = f`) specialization:
substituting `y''_± = f_±` and `y''₀ = f₀` into the 4th-order Numerov stencil.
-/
theorem numerov_ode_step_exact (y₀ y₁ f₀ y₃ y₄ y₅ h : R) :
    let yPlus120 :=
      120 * y₀ + 120 * h * y₁ + 60 * h^2 * f₀ + 20 * h^3 * y₃ + 5 * h^4 * y₄ + h^5 * y₅
    let yMinus120 :=
      120 * y₀ - 120 * h * y₁ + 60 * h^2 * f₀ - 20 * h^3 * y₃ + 5 * h^4 * y₄ - h^5 * y₅
    let fPlus6 :=
      6 * f₀ + 6 * h * y₃ + 3 * h^2 * y₄ + h^3 * y₅
    let fMinus6 :=
      6 * f₀ - 6 * h * y₃ + 3 * h^2 * y₄ - h^3 * y₅
    3 * (yPlus120 - 240 * y₀ + yMinus120) = 5 * h^2 * (fPlus6 + 60 * f₀ + fMinus6) := by
  have h0 := numerov_stencil_exact_through_h5 y₀ y₁ f₀ y₃ y₄ y₅ h
  exact sub_eq_zero.mp h0

end NumerovFourthOrder

/-!
### 3. Projected Hill–Wheeler Whitening (`W N W = P`) & SVD ↔ CRT Gauge Invariance
-/

section ProjectedHillWheelerWhitening

variable {A : Type*} [Ring A] [StarRing A]

/--
Exact projected Hill–Wheeler residual identity on the kept subspace (`P y = y`):
`W (H (W y) - E N (W y)) = (W H W) y - E y`.
-/
theorem projected_hill_wheeler_residual_exact
    {N H P W y E : A}
    (hWNW : W * N * W = P)
    (hy : P * y = y)
    (hE_comm : E * W = W * E) :
    W * (H * (W * y) - E * (N * (W * y))) = (W * H * W) * y - E * y := by
  calc W * (H * (W * y) - E * (N * (W * y)))
      = (W * H * W) * y - (W * E) * (N * (W * y)) := by noncomm_ring
    _ = (W * H * W) * y - (E * W) * (N * (W * y)) := by rw [hE_comm]
    _ = (W * H * W) * y - E * ((W * N * W) * y) := by noncomm_ring
    _ = (W * H * W) * y - E * (P * y) := by rw [hWNW]
    _ = (W * H * W) * y - E * y := by rw [hy]

/--
**SVD ↔ Ozaki-II CRT Whitening Gauge Invariance Theorem:**
If `W_CRT = W_SVD * O` for a kept-subspace unitary `O` (`O⋆ O = P`, `O O⋆ = P`, `P O = O`),
then transforming kept-subspace vectors by `y_CRT = O⋆ y_SVD` leaves:
1. the projected whitening norm `W_CRT⋆ N W_CRT = P` exact,
2. the physical GCM state `W_CRT y_CRT = W_SVD y_SVD` identical,
3. the whitened eigensystem `(W_CRT⋆ H W_CRT) y_CRT = O⋆ (W_SVD H W_SVD) y_SVD` unitarily equivalent,
4. every multipole transition matrix element `B(E2) / B(E3)` strictly invariant:
   `y_{f,CRT}⋆ (W_{f,CRT}⋆ Q W_{i,CRT}) y_{i,CRT} = y_{f,SVD}⋆ (W_{f,SVD}⋆ Q W_{i,SVD}) y_{i,SVD}`.
-/
theorem svd_crt_whitening_gauge_invariance
    {N H Q P_i P_f W_i_svd W_f_svd O_i O_f y_i y_f : A}
    (hWi_star : star W_i_svd = W_i_svd)
    (hWf_star : star W_f_svd = W_f_svd)
    (hPf_star : star P_f = P_f)
    (hWi_WNW : W_i_svd * N * W_i_svd = P_i)
    (hOi_L : star O_i * O_i = P_i) (hOi_R : O_i * star O_i = P_i)
    (hOi_P : P_i * O_i = O_i)
    (hOf_R : O_f * star O_f = P_f)
    (hy_i : P_i * y_i = y_i) (hy_f : P_f * y_f = y_f) :
    let W_i_crt := W_i_svd * O_i
    let W_f_crt := W_f_svd * O_f
    let y_i_crt := star O_i * y_i
    let y_f_crt := star O_f * y_f
    star W_i_crt * N * W_i_crt = P_i ∧
    W_i_crt * y_i_crt = W_i_svd * y_i ∧
    (star W_i_crt * H * W_i_crt) * y_i_crt = star O_i * ((W_i_svd * H * W_i_svd) * y_i) ∧
    star y_f_crt * (star W_f_crt * Q * W_i_crt) * y_i_crt =
      star y_f * (star W_f_svd * Q * W_i_svd) * y_i := by
  intro W_i_crt W_f_crt y_i_crt y_f_crt
  have hWi_star_crt : star W_i_crt = star O_i * W_i_svd := by
    change star (W_i_svd * O_i) = star O_i * W_i_svd
    rw [star_mul, hWi_star]
  have hWf_star_crt : star W_f_crt = star O_f * W_f_svd := by
    change star (W_f_svd * O_f) = star O_f * W_f_svd
    rw [star_mul, hWf_star]
  have hyf_star : star y_f_crt = star y_f * O_f := by
    change star (star O_f * y_f) = star y_f * O_f
    rw [star_mul, star_star]
  have hPf_star_vec : star y_f * P_f = star y_f := by
    have h := congrArg star hy_f
    simpa [star_mul, hPf_star] using h
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [hWi_star_crt]
    calc (star O_i * W_i_svd) * N * (W_i_svd * O_i)
        = star O_i * (W_i_svd * N * W_i_svd) * O_i := by noncomm_ring
      _ = star O_i * P_i * O_i := by rw [hWi_WNW]
      _ = star O_i * O_i := by rw [mul_assoc, hOi_P]
      _ = P_i := hOi_L
  · calc (W_i_svd * O_i) * (star O_i * y_i)
        = W_i_svd * (O_i * star O_i) * y_i := by noncomm_ring
      _ = W_i_svd * (P_i * y_i) := by rw [hOi_R, mul_assoc]
      _ = W_i_svd * y_i := by rw [hy_i]
  · rw [hWi_star_crt]
    calc (star O_i * W_i_svd * H * (W_i_svd * O_i)) * (star O_i * y_i)
        = star O_i * (W_i_svd * H * W_i_svd) * (O_i * star O_i) * y_i := by noncomm_ring
      _ = star O_i * (W_i_svd * H * W_i_svd) * (P_i * y_i) := by rw [hOi_R]; noncomm_ring
      _ = star O_i * ((W_i_svd * H * W_i_svd) * y_i) := by rw [hy_i]; noncomm_ring
  · rw [hyf_star, hWf_star_crt]
    calc (star y_f * O_f) * (star O_f * W_f_svd * Q * (W_i_svd * O_i)) * (star O_i * y_i)
        = (star y_f * (O_f * star O_f)) * W_f_svd * Q * W_i_svd * ((O_i * star O_i) * y_i) := by
            noncomm_ring
      _ = (star y_f * P_f) * W_f_svd * Q * W_i_svd * (P_i * y_i) := by rw [hOf_R, hOi_R]
      _ = star y_f * W_f_svd * Q * W_i_svd * y_i := by rw [hPf_star_vec, hy_i]
      _ = star y_f * (star W_f_svd * Q * W_i_svd) * y_i := by rw [hWf_star]; noncomm_ring

end ProjectedHillWheelerWhitening

end InfoGeometry.Nuclear.DiracNumerovGcmWhitening
