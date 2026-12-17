/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Contributors
-/
import InfoGeometry.Physics.GeodesicVsLinearMixingHfb
import Mathlib.Algebra.Star.Basic
import Mathlib.Basic.Real.Basic
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Tactic.NoncommRing
import Mathlib.Tactic.Ring

/-!
# Cayley Geodesic Retraction & Topological Number-Parity Lock

Formalizes the algebraic geometry underlying chart-free HFB evolution on `O(2N)/U(N)`:

1. **Bucket 1 (Universal `*`-Ring `[Ring A] [StarRing A]`):**
   - For any skew-adjoint generator `G` (`star G = -G`) and two-sided inverse `V` of `1 + G`,
     the Cayley transform `cayley V G := V * (1 - G)` is unitary:
     `star (cayley V G) * cayley V G = 1` and `cayley V G * star (cayley V G) = 1`.
   - Conjugation by `cayley V G` preserves idempotency (`R^2 = R`) and self-adjointness (`star R = R`),
     keeping generalized Bogoliubov density operators strictly on the Grassmannian manifold without
     re-orthonormalization.
2. **Bucket 2 (Real Matrices `Matrix n n ℝ`):**
   - For skew-symmetric `G` (`Gᵀ = -G`), `det (1 - G) = det (1 + G)`, forcing `det (cayley V G) = 1`.
   - Consequently, continuous Cayley updates preserve `det O` (`det (cayley V G * O) = det O`),
     topologically locking odd-number-parity trajectories initialized in `O⁻(2N)` (`det O = -1`)
     against leaking into the even-parity `SO(2N)` component (`det = +1`).
-/

set_option autoImplicit false

namespace InfoGeometry.OperatorAlgebra.CayleyGeodesicParityProtection

section UniversalStarCayley

variable {A : Type*} [Ring A] [StarRing A]

/-- Cayley orthogonal/unitary retraction `(1 + G)⁻¹ (1 - G)` parameterized by a two-sided
inverse `V` of `1 + G`. -/
def cayley (V G : A) : A := V * (1 - G)

omit [StarRing A] in
theorem V_comm_G {V G : A} (hL : V * (1 + G) = 1) (hR : (1 + G) * V = 1) :
    V * G = G * V := by
  calc
    V * G = V * (1 + G) - V := by noncomm_ring
    _ = (1 + G) * V - V := by rw [hL, hR]
    _ = G * V := by noncomm_ring

omit [StarRing A] in
theorem V_comm_one_sub {V G : A} (hL : V * (1 + G) = 1) (hR : (1 + G) * V = 1) :
    V * (1 - G) = (1 - G) * V := by
  have hVG := V_comm_G hL hR
  calc
    V * (1 - G) = V - V * G := by noncomm_ring
    _ = V - G * V := by rw [hVG]
    _ = (1 - G) * V := by noncomm_ring

theorem star_one_add_skew {G : A} (hG : star G = -G) : star (1 + G) = 1 - G := by
  rw [star_add, star_one, hG]
  noncomm_ring

theorem star_one_sub_skew {G : A} (hG : star G = -G) : star (1 - G) = 1 + G := by
  rw [star_sub, star_one, hG]
  noncomm_ring

theorem star_V_mul_one_sub {V G : A} (hG : star G = -G) (hR : (1 + G) * V = 1) :
    star V * (1 - G) = 1 := by
  have h := congrArg star hR
  rw [star_mul, star_one, star_one_add_skew hG] at h
  exact h

theorem one_sub_mul_star_V {V G : A} (hG : star G = -G) (hL : V * (1 + G) = 1) :
    (1 - G) * star V = 1 := by
  have h := congrArg star hL
  rw [star_mul, star_one, star_one_add_skew hG] at h
  exact h

/-- **Cayley Left Unitarity**: `star (cayley V G) * cayley V G = 1`. -/
theorem cayley_unitary_left {V G : A} (hG : star G = -G)
    (hL : V * (1 + G) = 1) (hR : (1 + G) * V = 1) :
    star (cayley V G) * cayley V G = 1 := by
  have hstar : star (cayley V G) = (1 + G) * star V := by
    dsimp only [cayley]
    rw [star_mul, star_one_sub_skew hG]
  calc
    star (cayley V G) * cayley V G
        = ((1 + G) * star V) * ((1 - G) * V) := by
            rw [hstar]; dsimp only [cayley]; rw [V_comm_one_sub hL hR]
    _ = (1 + G) * (star V * (1 - G)) * V := by noncomm_ring
    _ = (1 + G) * V := by rw [star_V_mul_one_sub hG hR, mul_one]
    _ = 1 := hR

/-- **Cayley Right Unitarity**: `cayley V G * star (cayley V G) = 1`. -/
theorem cayley_unitary_right {V G : A} (hG : star G = -G)
    (hL : V * (1 + G) = 1) (hR : (1 + G) * V = 1) :
    cayley V G * star (cayley V G) = 1 := by
  have hstar : star (cayley V G) = (1 + G) * star V := by
    dsimp only [cayley]
    rw [star_mul, star_one_sub_skew hG]
  calc
    cayley V G * star (cayley V G)
        = ((1 - G) * V) * ((1 + G) * star V) := by
            rw [hstar]; dsimp only [cayley]; rw [V_comm_one_sub hL hR]
    _ = (1 - G) * (V * (1 + G)) * star V := by noncomm_ring
    _ = (1 - G) * star V := by rw [hL, mul_one]
    _ = 1 := one_sub_mul_star_V hG hL

/-- **Exact Bogoliubov Idempotency Preservation**: Cayley retraction preserves `R^2 = R`
(delegated to `GeodesicVsLinearMixingHfb.cayley_retraction_idempotent`). -/
theorem cayley_preserves_idempotent {V G R : A} (hG : star G = -G)
    (hL : V * (1 + G) = 1) (hR : (1 + G) * V = 1) (hIdem : R * R = R) :
    (cayley V G * R * star (cayley V G)) * (cayley V G * R * star (cayley V G)) =
      cayley V G * R * star (cayley V G) :=
  _root_.InfoGeometry.Physics.GeodesicVsLinearMixingHfb.cayley_retraction_idempotent
    (cayley V G) (star (cayley V G)) R
    (cayley_unitary_right hG hL hR) (cayley_unitary_left hG hL hR) hIdem

/-- **Self-Adjointness Preservation**: Cayley retraction preserves `star R = R`. -/
theorem cayley_preserves_hermitian (V G : A) {R : A} (hH : star R = R) :
    star (cayley V G * R * star (cayley V G)) = cayley V G * R * star (cayley V G) := by
  simp only [star_mul, star_star, hH, mul_assoc]

end UniversalStarCayley

section RealMatrixParityLock

open Matrix

/-- For any real skew-symmetric matrix `Gᵀ = -G`, `det (1 - G) = det (1 + G)`. -/
theorem det_one_sub_eq_det_one_add {n : Type*} [Fintype n] [DecidableEq n]
    {G : Matrix n n ℝ} (hG : Gᵀ = -G) :
    Matrix.det (1 - G) = Matrix.det (1 + G) := by
  have hT : (1 - G)ᵀ = 1 + G := by
    rw [Matrix.transpose_sub, Matrix.transpose_one, hG, sub_neg_eq_add]
  calc
    Matrix.det (1 - G) = Matrix.det ((1 - G)ᵀ) := (Matrix.det_transpose (1 - G)).symm
    _ = Matrix.det (1 + G) := by rw [hT]

/-- Every Cayley orthogonal step lies strictly in `SO(n)` (`det = 1`). -/
theorem cayley_det_eq_one {n : Type*} [Fintype n] [DecidableEq n]
    {V G : Matrix n n ℝ} (hG : Gᵀ = -G) (hL : V * (1 + G) = 1) :
    Matrix.det (cayley V G) = 1 := by
  dsimp only [cayley]
  rw [Matrix.det_mul, det_one_sub_eq_det_one_add hG, ← Matrix.det_mul, hL, Matrix.det_one]

/-- **Topological Number-Parity Lock**: multiplying any orthogonal state `O` by a Cayley step
preserves `det O` (`det = -1` in `O⁻(2N)` cannot leak into `SO(2N)`), delegated to
`GeodesicVsLinearMixingHfb.det_preserved_under_special_transport`. -/
theorem cayley_preserves_orthogonal_component {n : Type*} [Fintype n] [DecidableEq n]
    {V G : Matrix n n ℝ} (hG : Gᵀ = -G) (hL : V * (1 + G) = 1) (O : Matrix n n ℝ) :
    Matrix.det (cayley V G * O) = Matrix.det O :=
  _root_.InfoGeometry.Physics.GeodesicVsLinearMixingHfb.det_preserved_under_special_transport
    (cayley V G) O (cayley_det_eq_one hG hL)

end RealMatrixParityLock

end InfoGeometry.OperatorAlgebra.CayleyGeodesicParityProtection
