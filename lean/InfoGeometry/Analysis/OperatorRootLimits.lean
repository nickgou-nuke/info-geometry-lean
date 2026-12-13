/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Tactic.NoncommRing
import Mathlib.Tactic.Module

/-!
# Recovering a logarithm from a coherent choice of roots

We use slopes and products of convergent sequences. Exponentials are
Mathlib's standard ones. No elementwise logarithm on an arbitrary ring is
assumed. For a non-injective exponential the chosen path is essential.
-/

namespace InfoGeometry.Analysis.OperatorRootLimits

open Filter Topology NormedSpace

section Algebra
variable {A : Type*} [NormedRing A] [NormedAlgebra ℝ A] [CompleteSpace A]

theorem coherent_root_pow (x : A) {n : ℕ} (hn : n ≠ 0) :
    exp ((n : ℝ)⁻¹ • x) ^ n = exp x := by
  let : NormedAlgebra ℚ A := .restrictScalars ℚ ℝ A
  rw [← exp_nsmul, ← Nat.cast_smul_eq_nsmul ℝ, smul_smul,
    mul_inv_cancel₀ (Nat.cast_ne_zero.mpr hn), one_smul]

/-- Infinitesimal information survives even when the endpoint is the identity. -/
theorem tendsto_scaled_root (x : A) :
    Tendsto (fun n : ℕ => (n : ℝ) • (exp ((n : ℝ)⁻¹ • x) - 1)) atTop (𝓝 x) := by
  have h : HasDerivAt (fun t : ℝ => exp (t • x)) x 0 := by
    simpa using hasDerivAt_exp_smul_const x (0 : ℝ)
  have hi : Tendsto (fun n : ℕ => (n : ℝ)⁻¹) atTop (𝓝[>] (0 : ℝ)) :=
    tendsto_inv_atTop_nhdsGT_zero.comp tendsto_natCast_atTop_atTop
  simpa [Function.comp_def] using h.tendsto_slope_zero_right.comp hi

/-- First order terms cancel when the order is reversed. The second
order limit detects the commutator in the ambient noncommutative algebra. -/
theorem tendsto_order_difference (x y : A) :
    Tendsto (fun n : ℕ => (n : ℝ)^2 •
      (exp ((n : ℝ)⁻¹ • x) * exp ((n : ℝ)⁻¹ • y) -
       exp ((n : ℝ)⁻¹ • y) * exp ((n : ℝ)⁻¹ • x))) atTop (𝓝 (x*y - y*x)) := by
  have hx := tendsto_scaled_root x
  have hy := tendsto_scaled_root y
  refine ((hx.mul hy).sub (hy.mul hx)).congr (fun n => ?_)
  rw [smul_mul_assoc, mul_smul_comm, smul_mul_assoc, mul_smul_comm,
    smul_smul, smul_smul, ← smul_sub, pow_two]
  congr 1
  noncomm_ring

end Algebra

/-- Positive reals have a canonical choice of real roots. -/
theorem tendsto_log_from_roots {x : ℝ} (hx : 0 < x) :
    Tendsto (fun n : ℕ => (n : ℝ) * (x ^ ((n : ℝ)⁻¹) - 1)) atTop (𝓝 (Real.log x)) := by
  have h := tendsto_scaled_root (Real.log x)
  refine h.congr (fun n => ?_)
  simp only [smul_eq_mul, ← Real.exp_eq_exp_ℝ, Real.rpow_def_of_pos hx]
  rw [mul_comm (n : ℝ)⁻¹]

end InfoGeometry.Analysis.OperatorRootLimits
