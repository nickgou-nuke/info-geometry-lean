/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Contributors
-/
module

public import Mathlib.Algebra.Algebra.Basic
public import Mathlib.Algebra.Star.Basic
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Tactic.Abel
import Mathlib.Tactic.NoncommRing
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Geodesic Evolution vs. Linear Mixing in Hartree–Fock–Bogoliubov (HFB)

This module formalizes the four structural contrasts between chart-free geodesic/unitary
retraction on the orthogonal Grassmannian and legacy linear-mixing / fixed-chart Thouless
HFB updates:

1. **Linear Mixing Idempotency Obstruction (`linearMix_idempotent_defect`)**:
   For any noncommutative unital algebra `A` over a commutative ring `K` and two idempotent
   generalized density projectors `R₀² = R₀`, `R₁² = R₁`, their linear mixture
   `linearMix α R₀ R₁ = (1 - α) • R₀ + α • R₁` fails idempotency by
   `-(α * (1 - α)) • (R₁ - R₀)² = -(α * (1 - α)) • (1 - upsilon R₀ R₁)`.
2. **Chart-Free Geodesic / Cayley Retraction Exact Idempotency**:
   Conjugating `R` by an invertible / unitary / Cayley-orthogonal transport operator `U`
   preserves `R² = R` (and `star R = R`) identically with zero manifold drift.
3. **Topological Parity Locking (`det_preserved_under_special_transport`)**:
   Special transport `det U = 1` preserves `det W`, blocking parity-sector leakage between
   `SO(2N)` (`det = +1`) and `O⁻(2N)` (`det = -1`).
4. **Fixed-Chart Thouless Horizon (`thouless_overlap_not_unit_of_det_zero`)**:
   At a singular Bogoliubov overlap (`det U_r = 0`), `U_r` is non-invertible, whereas geodesic
   transport needs no reference-chart inversion.
-/

set_option autoImplicit false

namespace InfoGeometry.Physics.GeodesicVsLinearMixingHfb

section LinearMixingVsGeodesic

variable {K A : Type*} [CommRing K] [Ring A] [Algebra K A]

/-- Legacy linear SCF density mixing `R_mix = (1 - α) R₀ + α R₁`. -/
def linearMix (α : K) (R₀ R₁ : A) : A :=
  (1 - α) • R₀ + α • R₁

/-- Kato two-projection overlap operator `Υ = 1 - (R₁ - R₀)²`. -/
def katoUpsilon (R₀ R₁ : A) : A :=
  1 - (R₁ - R₀) * (R₁ - R₀)

/-- **Linear Mixing Idempotency Obstruction**:
    For two idempotents `R₀² = R₀` and `R₁² = R₁`, linear SCF mixing deviates from
    the projector manifold `R² = R` by `-(α * (1 - α)) • (R₁ - R₀)²`. -/
theorem linearMix_idempotent_defect (α : K) (R₀ R₁ : A)
    (h₀ : R₀ * R₀ = R₀) (h₁ : R₁ * R₁ = R₁) :
    linearMix α R₀ R₁ * linearMix α R₀ R₁ - linearMix α R₀ R₁ =
      -(α * (1 - α)) • ((R₁ - R₀) * (R₁ - R₀)) := by
  unfold linearMix
  set a : A := algebraMap K A α
  have hm : ∀ (k : K) (x : A), k • x = algebraMap K A k * x := Algebra.smul_def
  have h1a : algebraMap K A (1 - α) = 1 - a := by rw [map_sub, map_one]
  have hprod : algebraMap K A (-(α * (1 - α))) = -(a * (1 - a)) := by
    rw [map_neg, map_mul, map_sub, map_one]
  have hc0 : R₀ * a = a * R₀ := (Algebra.commutes α R₀).symm
  have hc1 : R₁ * a = a * R₁ := (Algebra.commutes α R₁).symm
  have hc0m : R₀ * (1 - a) = (1 - a) * R₀ := by
    rw [mul_sub, mul_one, hc0, sub_mul, one_mul]
  have hc1m : R₁ * (1 - a) = (1 - a) * R₁ := by
    rw [mul_sub, mul_one, hc1, sub_mul, one_mul]
  rw [hm (1 - α) R₀, hm α R₁, hm (-(α * (1 - α))), h1a, hprod]
  calc
    ((1 - a) * R₀ + a * R₁) * ((1 - a) * R₀ + a * R₁) - ((1 - a) * R₀ + a * R₁)
        = (1 - a) * (R₀ * (1 - a)) * R₀ + (1 - a) * (R₀ * a) * R₁ +
            a * (R₁ * (1 - a)) * R₀ + a * (R₁ * a) * R₁ - ((1 - a) * R₀ + a * R₁) := by
          noncomm_ring
    _ = (1 - a) * (1 - a) * (R₀ * R₀) + (1 - a) * a * (R₀ * R₁) +
          a * (1 - a) * (R₁ * R₀) + a * a * (R₁ * R₁) - ((1 - a) * R₀ + a * R₁) := by
          rw [hc0m, hc0, hc1m, hc1]
          noncomm_ring
    _ = (1 - a) * (1 - a) * R₀ + (1 - a) * a * (R₀ * R₁) +
          a * (1 - a) * (R₁ * R₀) + a * a * R₁ - ((1 - a) * R₀ + a * R₁) := by
          rw [h₀, h₁]
    _ = -(a * (1 - a)) * ((R₁ * R₁ - R₁ * R₀) - (R₀ * R₁ - R₀ * R₀)) := by
          rw [h₁, h₀]
          noncomm_ring
    _ = -(a * (1 - a)) * ((R₁ - R₀) * (R₁ - R₀)) := by
          congr 1
          noncomm_ring

/-- Linear mixing defect vanishes when the two endpoints coincide (`R₁ = R₀`). -/
theorem linearMix_defect_eq_zero_of_eq (α : K) (R₀ : A) (h₀ : R₀ * R₀ = R₀) :
    linearMix α R₀ R₀ * linearMix α R₀ R₀ - linearMix α R₀ R₀ = 0 := by
  rw [linearMix_idempotent_defect α R₀ R₀ h₀ h₀, sub_self, zero_mul, smul_zero]

/-- Exact link between linear-mixing idempotency defect and Kato's `Υ = 1 - (R₁ - R₀)²`. -/
theorem linearMix_defect_eq_kato_complement (α : K) (R₀ R₁ : A)
    (h₀ : R₀ * R₀ = R₀) (h₁ : R₁ * R₁ = R₁) :
    linearMix α R₀ R₁ * linearMix α R₀ R₁ - linearMix α R₀ R₁ =
      -(α * (1 - α)) • (1 - katoUpsilon R₀ R₁) := by
  rw [linearMix_idempotent_defect α R₀ R₁ h₀ h₁]
  congr 1
  unfold katoUpsilon
  rw [sub_sub_cancel]

end LinearMixingVsGeodesic

section GeodesicPreservation

variable {A : Type*} [Ring A]

/-- Conjugation by any invertible transport `U : Aˣ` preserves idempotency exactly. -/
theorem conj_idempotent_of_unit (U : Aˣ) (R : A) (hR : R * R = R) :
    ((U : A) * R * (↑U⁻¹ : A)) * ((U : A) * R * (↑U⁻¹ : A)) = (U : A) * R * (↑U⁻¹ : A) := by
  calc
    ((U : A) * R * (↑U⁻¹ : A)) * ((U : A) * R * (↑U⁻¹ : A))
        = (U : A) * (R * ((↑U⁻¹ : A) * (U : A)) * R) * (↑U⁻¹ : A) := by noncomm_ring
    _ = (U : A) * (R * R) * (↑U⁻¹ : A) := by rw [Units.inv_mul, mul_one]
    _ = (U : A) * R * (↑U⁻¹ : A) := by rw [hR]

/-- Two-sided inverse retraction (`U * V = 1`, `V * U = 1`, e.g., Cayley updates)
    preserves idempotency identically. -/
theorem cayley_retraction_idempotent (U V R : A)
    (_hUV : U * V = 1) (hVU : V * U = 1) (hR : R * R = R) :
    (U * R * V) * (U * R * V) = U * R * V := by
  calc
    (U * R * V) * (U * R * V)
        = U * (R * (V * U) * R) * V := by noncomm_ring
    _ = U * (R * R) * V := by rw [hVU, mul_one]
    _ = U * R * V := by rw [hR]

/-- Isometric/unitary geodesic transport preserves both idempotency and self-adjointness. -/
theorem unitary_conj_idempotent_and_selfAdjoint [StarRing A] (U R : A)
    (hU : star U * U = 1) (hR : R * R = R) (hRs : star R = R) :
    (U * R * star U) * (U * R * star U) = U * R * star U ∧
      star (U * R * star U) = U * R * star U := by
  refine ⟨?_, ?_⟩
  · calc
      (U * R * star U) * (U * R * star U)
          = U * (R * (star U * U) * R) * star U := by noncomm_ring
      _ = U * (R * R) * star U := by rw [hU, mul_one]
      _ = U * R * star U := by rw [hR]
  · simp [star_mul, hRs, mul_assoc]

end GeodesicPreservation

section MatrixTopologyAndThouless

variable {n : Type*} [Fintype n] [DecidableEq n] {R : Type*} [CommRing R]

/-- **Topological Parity Protection**: Special transport `det U = 1` preserves `det W`,
    preventing continuous drift between `SO(2N)` (`det = +1`) and `O⁻(2N)` (`det = -1`). -/
theorem det_preserved_under_special_transport (U W : Matrix n n R) (hU : U.det = 1) :
    (U * W).det = W.det := by
  rw [Matrix.det_mul, hU, one_mul]

/-- **Fixed-Chart Thouless Horizon Obstruction**: When the Bogoliubov overlap matrix `U_r`
    reaches `det U_r = 0`, `U_r` is non-invertible, breaking affine `Z = V_r U_r⁻¹`. -/
theorem thouless_overlap_not_unit_of_det_zero [Nontrivial R] (U_r : Matrix n n R)
    (hdet : U_r.det = 0) : ¬ IsUnit U_r := by
  intro hunit
  rw [Matrix.isUnit_iff_isUnit_det, hdet] at hunit
  exact not_isUnit_zero hunit

end MatrixTopologyAndThouless

end InfoGeometry.Physics.GeodesicVsLinearMixingHfb
