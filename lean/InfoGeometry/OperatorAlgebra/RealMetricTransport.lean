/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import InfoGeometry.OperatorAlgebra.RealMetricAdjoint
import InfoGeometry.CliffordWeyl.DiracMetricCovariance
import Mathlib.Tactic.NoncommRing

/-!
# Metric congruence and the existing real weighted-adjoint interface

The moving weight is the actual unit `star g⁻¹ * w * g⁻¹`. The matrix
covariance theorem is reused from `DiracMetricCovariance`; the new bridges
identify its adjoint with the existing weighted adjoint and its preserved
pairing with native `Matrix.toBilin'`.

The relative moving weight is the inverse of `g * adjoint w g`, with this
order essential. It is not identified with `adjoint w g * g`. Orthogonality
is sufficient to preserve an involutive metric under inverse congruence;
an arbitrary invertible change of basis need not do so.

Direct congruence `hᵀ * η * h` has precisely the left-isometry fibers:
two invertible frames give the same metric exactly when their relative frame
preserves `η`. The determinant of a metric isometry is only constrained to
`+1` or `-1`; orientation preservation is a separate condition.
-/

namespace InfoGeometry.OperatorAlgebra.RealMetricTransport

open Matrix WeightedAdjointCompatibility
open InfoGeometry.CliffordWeyl.SpinorBilinearSoldering

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- The native weighted adjoint is covariant when both the operator and the
metric are transported. No symmetry or positivity premise is needed. -/
theorem weightedAdjoint_inverse_congruence
    (w g : (Matrix n n ℝ)ˣ) (A : Matrix n n ℝ) :
    adjoint (star g⁻¹ * w * g⁻¹)
        ((g : Matrix n n ℝ) * A * (↑(g⁻¹) : Matrix n n ℝ)) =
      (g : Matrix n n ℝ) * adjoint w A * (↑(g⁻¹) : Matrix n n ℝ) := by
  simpa only [adjoint, _root_.mul_inv_rev, inv_inv, Units.val_mul,
    Units.coe_star_inv, Units.coe_star, star_eq_conjTranspose,
    conjTranspose_eq_transpose_of_trivial, mul_assoc] using
    (metric_adjoint_change_basis (g : Matrix n n ℝ) (↑(g⁻¹) : Matrix n n ℝ)
      (w : Matrix n n ℝ) (↑(w⁻¹) : Matrix n n ℝ) A (Units.inv_mul g))

/-- Simultaneous transport of the two vectors and inverse congruence of the
metric preserves the native real bilinear pairing. -/
theorem inverse_congruence_pullback
    (g : (Matrix n n ℝ)ˣ) (η : Matrix n n ℝ) (x y : n → ℝ) :
    ((↑(g⁻¹) : Matrix n n ℝ)ᵀ * η * (↑(g⁻¹) : Matrix n n ℝ)).toBilin'
        ((g : Matrix n n ℝ) *ᵥ x) ((g : Matrix n n ℝ) *ᵥ y) =
      η.toBilin' x y := by
  have hmetric :
      (g : Matrix n n ℝ)ᵀ *
          ((↑(g⁻¹) : Matrix n n ℝ)ᵀ * η * (↑(g⁻¹) : Matrix n n ℝ)) *
            (g : Matrix n n ℝ) = η := by
    calc
      _ = ((↑(g⁻¹) : Matrix n n ℝ) * (g : Matrix n n ℝ))ᵀ * η *
          ((↑(g⁻¹) : Matrix n n ℝ) * (g : Matrix n n ℝ)) := by
        rw [transpose_mul]
        noncomm_ring
      _ = η := by rw [Units.inv_mul g]; simp
  have hform := congrArg
    (fun B : LinearMap.BilinForm ℝ (n → ℝ) => B x y)
    (Matrix.toBilin'_comp
      ((↑(g⁻¹) : Matrix n n ℝ)ᵀ * η * (↑(g⁻¹) : Matrix n n ℝ))
      (g : Matrix n n ℝ) (g : Matrix n n ℝ))
  rw [hmetric] at hform
  exact hform

/-- The relative moving metric has an ordered two-sided inverse. In general
that inverse is `g * adjoint w g`, not `adjoint w g * g`. -/
theorem relative_inverse_congruence_inverse
    (w g : (Matrix n n ℝ)ˣ) :
    ((g : Matrix n n ℝ) * adjoint w (g : Matrix n n ℝ)) *
        ((↑(w⁻¹) : Matrix n n ℝ) *
          (↑(star g⁻¹ * w * g⁻¹) : Matrix n n ℝ)) = 1 ∧
      ((↑(w⁻¹) : Matrix n n ℝ) *
          (↑(star g⁻¹ * w * g⁻¹) : Matrix n n ℝ)) *
        ((g : Matrix n n ℝ) * adjoint w (g : Matrix n n ℝ)) = 1 := by
  have hright :
      (g * (w⁻¹ * star g * w)) * (w⁻¹ * (star g⁻¹ * w * g⁻¹)) = 1 := by
    simp [star_inv, mul_assoc]
  have hleft :
      (w⁻¹ * (star g⁻¹ * w * g⁻¹)) * (g * (w⁻¹ * star g * w)) = 1 := by
    simp [star_inv, mul_assoc]
  constructor
  · simpa only [adjoint, Units.val_mul, Units.val_one, Units.coe_star] using
      congrArg (fun u : (Matrix n n ℝ)ˣ => (u : Matrix n n ℝ)) hright
  · simpa only [adjoint, Units.val_mul, Units.val_one, Units.coe_star] using
      congrArg (fun u : (Matrix n n ℝ)ˣ => (u : Matrix n n ℝ)) hleft

/-- Orthogonality turns inverse congruence into ordinary orthogonal
conjugation and preserves the square-one normalization of a metric. -/
theorem orthogonal_inverse_congruence_involutive
    (g : (Matrix n n ℝ)ˣ) (η : Matrix n n ℝ)
    (hg : (g : Matrix n n ℝ)ᵀ * (g : Matrix n n ℝ) = 1)
    (hη : η * η = 1) :
    ((↑(g⁻¹) : Matrix n n ℝ)ᵀ * η * (↑(g⁻¹) : Matrix n n ℝ)) =
        (g : Matrix n n ℝ) * η * (g : Matrix n n ℝ)ᵀ ∧
      ((↑(g⁻¹) : Matrix n n ℝ)ᵀ * η * (↑(g⁻¹) : Matrix n n ℝ)) *
        ((↑(g⁻¹) : Matrix n n ℝ)ᵀ * η * (↑(g⁻¹) : Matrix n n ℝ)) = 1 := by
  have ht : (g : Matrix n n ℝ)ᵀ = (↑(g⁻¹) : Matrix n n ℝ) := by
    calc
      _ = ((g : Matrix n n ℝ)ᵀ * (g : Matrix n n ℝ)) *
          (↑(g⁻¹) : Matrix n n ℝ) := by simp [mul_assoc]
      _ = (↑(g⁻¹) : Matrix n n ℝ) := by rw [hg, one_mul]
  have hit : (↑(g⁻¹) : Matrix n n ℝ)ᵀ = (g : Matrix n n ℝ) := by
    rw [← ht, transpose_transpose]
  rw [hit, ht]
  constructor
  · rfl
  · calc
      _ = (g : Matrix n n ℝ) * η *
          ((↑(g⁻¹) : Matrix n n ℝ) * (g : Matrix n n ℝ)) * η *
            (↑(g⁻¹) : Matrix n n ℝ) := by noncomm_ring
      _ = (g : Matrix n n ℝ) * (η * η) * (↑(g⁻¹) : Matrix n n ℝ) := by
        rw [Units.inv_mul g]
        noncomm_ring
      _ = 1 := by rw [hη]; simp


/-- Direct congruence composes by left multiplication of frames. The matrix
products retain their order; no commutation or symmetry is assumed. -/
theorem direct_congruence_mul (η Λ h : Matrix n n ℝ) :
    (Λ * h)ᵀ * η * (Λ * h) = hᵀ * (Λᵀ * η * Λ) * h := by
  rw [transpose_mul]
  noncomm_ring

/-- A left isometry of the reference form preserves the metric produced by
any frame, including a singular frame. -/
theorem direct_congruence_gauge_invariant (η Λ h : Matrix n n ℝ)
    (hΛ : Λᵀ * η * Λ = η) :
    (Λ * h)ᵀ * η * (Λ * h) = hᵀ * η * h := by
  rw [direct_congruence_mul, hΛ]

/-- Undoing a direct metric congruence by its inverse frame recovers the
reference form. No nondegeneracy assumption on the form is needed. -/
theorem direct_congruence_inverse_cancel
    (h : (Matrix n n ℝ)ˣ) (η : Matrix n n ℝ) :
    (↑(h⁻¹) : Matrix n n ℝ)ᵀ *
        ((h : Matrix n n ℝ)ᵀ * η * (h : Matrix n n ℝ)) *
          (↑(h⁻¹) : Matrix n n ℝ) = η := by
  rw [← direct_congruence_mul]
  simp

/-- Two invertible frames induce the same direct metric congruence exactly
when their relative frame is an isometry of the reference form. This is the
fiber classification before imposing any orientation condition. -/
theorem direct_congruence_eq_iff_relative_isometry
    (η : Matrix n n ℝ) (h₁ h₂ : (Matrix n n ℝ)ˣ) :
    ((h₁ : Matrix n n ℝ)ᵀ * η * (h₁ : Matrix n n ℝ) =
        (h₂ : Matrix n n ℝ)ᵀ * η * (h₂ : Matrix n n ℝ)) ↔
      ((h₂ : Matrix n n ℝ) * (↑(h₁⁻¹) : Matrix n n ℝ))ᵀ * η *
        ((h₂ : Matrix n n ℝ) * (↑(h₁⁻¹) : Matrix n n ℝ)) = η := by
  constructor
  · intro heq
    rw [direct_congruence_mul, ← heq]
    exact direct_congruence_inverse_cancel h₁ η
  · intro hisometry
    calc
      (h₁ : Matrix n n ℝ)ᵀ * η * (h₁ : Matrix n n ℝ) =
          (h₁ : Matrix n n ℝ)ᵀ *
            (((h₂ : Matrix n n ℝ) * (↑(h₁⁻¹) : Matrix n n ℝ))ᵀ * η *
              ((h₂ : Matrix n n ℝ) * (↑(h₁⁻¹) : Matrix n n ℝ))) *
                (h₁ : Matrix n n ℝ) := by rw [hisometry]
      _ = (((h₂ : Matrix n n ℝ) * (↑(h₁⁻¹) : Matrix n n ℝ)) *
              (h₁ : Matrix n n ℝ))ᵀ * η *
            (((h₂ : Matrix n n ℝ) * (↑(h₁⁻¹) : Matrix n n ℝ)) *
              (h₁ : Matrix n n ℝ)) :=
        (direct_congruence_mul η
          ((h₂ : Matrix n n ℝ) * (↑(h₁⁻¹) : Matrix n n ℝ))
          (h₁ : Matrix n n ℝ)).symm
      _ = (h₂ : Matrix n n ℝ)ᵀ * η * (h₂ : Matrix n n ℝ) := by
        simp [mul_assoc]

/-- The isometry relating two frames in one metric fiber exists uniquely.
Its value is the ordered relative frame `h₂ * h₁⁻¹`. -/
theorem direct_congruence_eq_iff_existsUnique_gauge
    (η : Matrix n n ℝ) (h₁ h₂ : (Matrix n n ℝ)ˣ) :
    ((h₁ : Matrix n n ℝ)ᵀ * η * (h₁ : Matrix n n ℝ) =
        (h₂ : Matrix n n ℝ)ᵀ * η * (h₂ : Matrix n n ℝ)) ↔
      ∃! Λ : (Matrix n n ℝ)ˣ,
        (Λ : Matrix n n ℝ)ᵀ * η * (Λ : Matrix n n ℝ) = η ∧
          h₂ = Λ * h₁ := by
  constructor
  · intro heq
    refine ⟨h₂ * h₁⁻¹, ⟨?_, by simp [mul_assoc]⟩, ?_⟩
    · simpa only [Units.val_mul] using
        (direct_congruence_eq_iff_relative_isometry η h₁ h₂).mp heq
    · intro Λ hΛ
      calc
        Λ = (Λ * h₁) * h₁⁻¹ := by simp [mul_assoc]
        _ = h₂ * h₁⁻¹ := by rw [← hΛ.2]
  · rintro ⟨Λ, ⟨hΛ, heq⟩, _⟩
    rw [heq, Units.val_mul]
    exact (direct_congruence_gauge_invariant η Λ h₁ hΛ).symm

/-- Native bilinear-form evaluation identifies direct congruence with
pullback along the frame's linear map. -/
theorem direct_congruence_toBilin'
    (η h : Matrix n n ℝ) (x y : n → ℝ) :
    (hᵀ * η * h).toBilin' x y = η.toBilin' (h *ᵥ x) (h *ᵥ y) := by
  exact (congrArg (fun B : LinearMap.BilinForm ℝ (n → ℝ) => B x y)
    (Matrix.toBilin'_comp η h h)).symm

/-- The determinant of a direct metric congruence has the squared frame
factor. This does not require invertibility or symmetry. -/
theorem direct_congruence_det (η h : Matrix n n ℝ) :
    (hᵀ * η * h).det = h.det ^ 2 * η.det := by
  simp only [det_mul, det_transpose, pow_two]
  ring

/-- Isometries of a nondegenerate real form can have either determinant
sign. Metric invariance alone does not impose special orthogonality. -/
theorem det_eq_one_or_neg_one_of_metric_isometry
    (η : (Matrix n n ℝ)ˣ) (Λ : Matrix n n ℝ)
    (hΛ : Λᵀ * (η : Matrix n n ℝ) * Λ = (η : Matrix n n ℝ)) :
    Λ.det = 1 ∨ Λ.det = -1 := by
  have hdetη : (η : Matrix n n ℝ).det ≠ 0 :=
    (Matrix.isUnits_det_units η).ne_zero
  have hdet : (Λ.det * Λ.det) * (η : Matrix n n ℝ).det =
      1 * (η : Matrix n n ℝ).det := by
    calc
      _ = (Λᵀ * (η : Matrix n n ℝ) * Λ).det := by
        rw [direct_congruence_det, pow_two]
      _ = (η : Matrix n n ℝ).det := congrArg Matrix.det hΛ
      _ = _ := (one_mul _).symm
  exact mul_self_eq_one_iff.mp (mul_right_cancel₀ hdetη hdet)

end InfoGeometry.OperatorAlgebra.RealMetricTransport
