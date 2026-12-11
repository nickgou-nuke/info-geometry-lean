/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import InfoGeometry.Canonical.LoxodromicHorizonThreeProjectorFlow
import Mathlib.LinearAlgebra.Matrix.ToLin

/-!
# Real breathing boost and its fixed screen

The requested `B(s)` is the existing real Lorentz flow at `(κ, ω) = (2π, 0)`.
Its two longitudinal null eigenvectors acquire reciprocal factors. The common
fixed vectors are exactly the transverse screen, equivalently the kernel of
the boost generator. This is a boost; a fixed-radius celestial sphere need not
be preserved. No entropy, winding, discrete time, or scalar dilation is inferred.
-/

set_option autoImplicit false

noncomputable section

open Matrix

namespace InfoGeometry.Canonical.RealBreathingCone

open InfoGeometry.Canonical.LoxodromicHorizonThreeProjectorFlow

/-- The real one-parameter boost selected by the intake. -/
def breathing (s : ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  loxodromicFlow s (2 * Real.pi) 0

theorem breathing_projectors (s : ℝ) :
    breathing s = Real.exp (2 * Real.pi * s) • P1 +
      Real.exp (-(2 * Real.pi) * s) • P2 + P0 := by
  simp [breathing, loxodromicFlow]

@[simp] theorem breathing_zero : breathing 0 = 1 :=
  loxodromicFlow_zero _ _

theorem breathing_add (s t : ℝ) : breathing (s + t) = breathing s * breathing t :=
  loxodromicFlow_add s t _ _

@[simp] theorem breathing_mul_neg (s : ℝ) : breathing s * breathing (-s) = 1 := by
  rw [← breathing_add, add_neg_cancel, breathing_zero]

@[simp] theorem breathing_neg_mul (s : ℝ) : breathing (-s) * breathing s = 1 := by
  rw [← breathing_add, neg_add_cancel, breathing_zero]

theorem breathing_preserves_eta (s : ℝ) :
    (breathing s)ᵀ * eta4 * breathing s = eta4 :=
  loxodromicFlow_preserves_eta s _ _

@[simp] theorem breathing_det (s : ℝ) : (breathing s).det = 1 :=
  loxodromicFlow_det s _ _

/-- Coordinate form used to identify the fixed space, without a scalar surrogate. -/
theorem breathing_mulVec (s : ℝ) (v : Fin 4 → ℝ) :
    breathing s *ᵥ v =
      ![(Real.exp (2 * Real.pi * s) * (v 0 + v 3) +
          Real.exp (-(2 * Real.pi) * s) * (v 0 - v 3)) / 2,
        v 1, v 2,
        (Real.exp (2 * Real.pi * s) * (v 0 + v 3) -
          Real.exp (-(2 * Real.pi) * s) * (v 0 - v 3)) / 2] := by
  ext i
  fin_cases i <;>
    simp [breathing, loxodromicFlow, P1, P2, P0, J3,
      Matrix.mulVec, dotProduct, Fin.sum_univ_four] <;> ring

theorem breathing_null_outgoing (s : ℝ) :
    breathing s *ᵥ ![1, 0, 0, 1] = Real.exp (2 * Real.pi * s) • ![1, 0, 0, 1] := by
  rw [breathing_mulVec]
  ext i
  fin_cases i <;> simp <;> ring

theorem breathing_null_ingoing (s : ℝ) :
    breathing s *ᵥ ![1, 0, 0, -1] = Real.exp (-(2 * Real.pi) * s) • ![1, 0, 0, -1] := by
  rw [breathing_mulVec]
  ext i
  fin_cases i <;> simp <;> ring

theorem screen_coordinates (v : Fin 4 → ℝ) :
    P0 *ᵥ v = v ↔ v 0 = 0 ∧ v 3 = 0 := by
  constructor
  · intro h
    constructor
    · have h0 := congrFun h 0
      simpa [P0, Matrix.mulVec, dotProduct, Fin.sum_univ_four] using h0.symm
    · have h3 := congrFun h 3
      simpa [P0, Matrix.mulVec, dotProduct, Fin.sum_univ_four] using h3.symm
  · rintro ⟨h0, h3⟩
    ext i
    fin_cases i <;> simp [P0, Matrix.mulVec, dotProduct, Fin.sum_univ_four, h0, h3]

theorem generator_kernel_coordinates (v : Fin 4 → ℝ) :
    K3 *ᵥ v = 0 ↔ v 0 = 0 ∧ v 3 = 0 := by
  constructor
  · intro h
    constructor
    · have h3 := congrFun h 3
      simpa [K3, Matrix.mulVec, dotProduct, Fin.sum_univ_four] using h3
    · have h0 := congrFun h 0
      simpa [K3, Matrix.mulVec, dotProduct, Fin.sum_univ_four] using h0
  · rintro ⟨h0, h3⟩
    ext i
    fin_cases i <;> simp [K3, Matrix.mulVec, dotProduct, Fin.sum_univ_four, h0, h3]

theorem fixed_at_one_iff_screen (v : Fin 4 → ℝ) :
    breathing 1 *ᵥ v = v ↔ P0 *ᵥ v = v := by
  rw [screen_coordinates]
  constructor
  · intro h
    rw [breathing_mulVec] at h
    have h0 := congrFun h 0
    have h3 := congrFun h 3
    simp only [Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val, mul_one] at h0 h3
    have ep : Real.exp (2 * Real.pi) - 1 ≠ 0 := by
      simp only [sub_ne_zero, ne_eq, Real.exp_eq_one_iff]
      exact mul_ne_zero (by norm_num) Real.pi_ne_zero
    have em : Real.exp (-(2 * Real.pi)) - 1 ≠ 0 := by
      simp only [sub_ne_zero, ne_eq, Real.exp_eq_one_iff]
      exact neg_ne_zero.mpr (mul_ne_zero (by norm_num) Real.pi_ne_zero)
    have hsum : Real.exp (2 * Real.pi) * (v 0 + v 3) = v 0 + v 3 := by linarith
    have hdiff : Real.exp (-(2 * Real.pi)) * (v 0 - v 3) = v 0 - v 3 := by linarith
    have hp : (Real.exp (2 * Real.pi) - 1) * (v 0 + v 3) = 0 := by
      calc (Real.exp (2 * Real.pi) - 1) * (v 0 + v 3)
          = Real.exp (2 * Real.pi) * (v 0 + v 3) - (v 0 + v 3) := by ring
        _ = 0 := sub_eq_zero.mpr hsum
    have hm : (Real.exp (-(2 * Real.pi)) - 1) * (v 0 - v 3) = 0 := by
      calc (Real.exp (-(2 * Real.pi)) - 1) * (v 0 - v 3)
          = Real.exp (-(2 * Real.pi)) * (v 0 - v 3) - (v 0 - v 3) := by ring
        _ = 0 := sub_eq_zero.mpr hdiff
    have hp0 := (mul_eq_zero.mp hp).resolve_left ep
    have hm0 := (mul_eq_zero.mp hm).resolve_left em
    constructor <;> linarith
  · rintro ⟨h0, h3⟩
    rw [breathing_mulVec]
    ext i
    fin_cases i <;> simp [h0, h3]

/-- The fixed-vector space of the entire real boost group is its transverse screen. -/
theorem common_fixed_iff_screen (v : Fin 4 → ℝ) :
    (∀ s : ℝ, breathing s *ᵥ v = v) ↔ P0 *ᵥ v = v := by
  constructor
  · intro h
    exact (fixed_at_one_iff_screen v).mp (h 1)
  · intro h s
    obtain ⟨h0, h3⟩ := (screen_coordinates v).mp h
    rw [breathing_mulVec]
    ext i
    fin_cases i <;> simp [h0, h3]

theorem common_fixed_iff_generator_kernel (v : Fin 4 → ℝ) :
    (∀ s : ℝ, breathing s *ᵥ v = v) ↔ K3 *ᵥ v = 0 := by
  rw [common_fixed_iff_screen, screen_coordinates, generator_kernel_coordinates]

/-- Equality of native submodules: the projector range is the generator kernel. -/
theorem screen_range_eq_generator_ker :
    LinearMap.range (Matrix.toLin' P0) = LinearMap.ker (Matrix.toLin' K3) := by
  ext v
  change (∃ w, P0 *ᵥ w = v) ↔ K3 *ᵥ v = 0
  rw [generator_kernel_coordinates]
  constructor
  · rintro ⟨w, rfl⟩
    simp [P0, Matrix.mulVec, dotProduct, Fin.sum_univ_four]
  · intro h
    exact ⟨v, (screen_coordinates v).mpr h⟩

/-- There is no nonzero real period of this boost. -/
theorem breathing_eq_one_iff (s : ℝ) : breathing s = 1 ↔ s = 0 := by
  constructor
  · intro h
    have hv := breathing_null_outgoing s
    rw [h, Matrix.one_mulVec] at hv
    have h0 := congrFun hv 0
    have he : Real.exp (2 * Real.pi * s) = 1 := by simpa using h0.symm
    have hz : 2 * Real.pi * s = 0 := by simpa [Real.exp_eq_one_iff] using he
    exact (mul_eq_zero.mp hz).resolve_left (mul_ne_zero (by norm_num) Real.pi_ne_zero)
  · rintro rfl
    exact breathing_zero

theorem breathing_hasDerivAt (s : ℝ) (i j : Fin 4) :
    HasDerivAt (fun t => breathing t i j)
      (((2 * Real.pi) • K3 * breathing s) i j) s := by
  simpa [breathing, loxodromicGen] using
    loxodromicFlow_hasDerivAt (2 * Real.pi) 0 s i j

end InfoGeometry.Canonical.RealBreathingCone
