/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/

import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import InfoGeometry.Physics.ArithmeticLengthSpectrum

set_option autoImplicit false

noncomputable section

namespace WeilConvolutionPositivity

open scoped BigOperators

/-- Spectral cosine kernel `K(u) = ∑ r, w_r * cos(γ_r * u)`. -/
def spectralCosineKernel {R : ℕ} (w γ : Fin R → ℝ) (u : ℝ) : ℝ :=
  ∑ r : Fin R, w r * Real.cos (γ r * u)

/-- Weil quadratic form `∑_{i,j} c_i * c_j * K(u_i - u_j)` for real test coefficients `c`. -/
def weilQuadraticForm {M R : ℕ} (w γ : Fin R → ℝ) (u c : Fin M → ℝ) : ℝ :=
  ∑ i : Fin M, ∑ j : Fin M, c i * c j * spectralCosineKernel w γ (u i - u j)

/-- **Bochner / Weil Cosine Positivity Theorem**:
    `∑_{i,j} c_i c_j cos(γ(u_i - u_j)) = (∑_i c_i cos(γ u_i))² + (∑_i c_i sin(γ u_i))² ≥ 0`. -/
theorem cosine_kernel_sum_nonneg {M : ℕ} (γ : ℝ) (u c : Fin M → ℝ) :
    ∑ i : Fin M, ∑ j : Fin M, c i * c j * Real.cos (γ * (u i - u j)) =
      (∑ i : Fin M, c i * Real.cos (γ * u i)) ^ 2 +
        (∑ i : Fin M, c i * Real.sin (γ * u i)) ^ 2 := by
  have hcos : ∀ i j : Fin M,
      c i * c j * Real.cos (γ * (u i - u j)) =
        (c i * Real.cos (γ * u i)) * (c j * Real.cos (γ * u j)) +
          (c i * Real.sin (γ * u i)) * (c j * Real.sin (γ * u j)) := fun i j => by
    have hsub : γ * (u i - u j) = γ * u i - γ * u j := by ring
    rw [hsub, Real.cos_sub]
    ring
  simp_rw [hcos, Finset.sum_add_distrib, ← Finset.sum_mul_sum, sq]

theorem weilQuadraticForm_eq_sum_squares {M R : ℕ} (w γ : Fin R → ℝ) (u c : Fin M → ℝ) :
    weilQuadraticForm w γ u c =
      ∑ r : Fin R, w r *
        ((∑ i : Fin M, c i * Real.cos (γ r * u i)) ^ 2 +
          (∑ i : Fin M, c i * Real.sin (γ r * u i)) ^ 2) := by
  unfold weilQuadraticForm spectralCosineKernel
  simp_rw [Finset.mul_sum]
  simp_rw [Finset.sum_comm (s := (Finset.univ : Finset (Fin M))) (t := (Finset.univ : Finset (Fin R)))]
  refine Finset.sum_congr rfl fun r _ => ?_
  calc ∑ i : Fin M, ∑ j : Fin M, c i * c j * (w r * Real.cos (γ r * (u i - u j)))
      = ∑ i : Fin M, w r * ∑ j : Fin M, (c i * c j * Real.cos (γ r * (u i - u j))) := by
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ => by ring
    _ = w r * ∑ i : Fin M, ∑ j : Fin M, (c i * c j * Real.cos (γ r * (u i - u j))) := by
          rw [Finset.mul_sum]
    _ = w r * ((∑ i : Fin M, c i * Real.cos (γ r * u i)) ^ 2 +
          (∑ i : Fin M, c i * Real.sin (γ r * u i)) ^ 2) := by
          rw [cosine_kernel_sum_nonneg]

/-- **Weil Spectral Positivity Criterion (Finite-Rank)**:
    If all spectral weights `w_r ≥ 0`, then the Weil quadratic form is nonnegative for all
    test vectors `c` and evaluation points `u` (in particular, prime-power lengths `ℓ_{p,m}`). -/
theorem weilQuadraticForm_nonneg {M R : ℕ} {w γ : Fin R → ℝ}
    (hw : ∀ r, 0 ≤ w r) (u c : Fin M → ℝ) :
    0 ≤ weilQuadraticForm w γ u c := by
  rw [weilQuadraticForm_eq_sum_squares]
  exact Finset.sum_nonneg fun r _ => mul_nonneg (hw r) (by positivity)

/-- Specialization to prime-power length nodes `u i = ℓ_{p_i, m_i}`. -/
theorem weilQuadraticForm_primeLength_nonneg {M R : ℕ} {w γ : Fin R → ℝ}
    (hw : ∀ r, 0 ≤ w r) (pm : Fin M → ℕ × ℕ) (c : Fin M → ℝ) :
    0 ≤ weilQuadraticForm w γ
      (fun i => ArithmeticLengthSpectrum.primePowerLength (pm i).1 (pm i).2) c :=
  weilQuadraticForm_nonneg hw _ c

end WeilConvolutionPositivity
