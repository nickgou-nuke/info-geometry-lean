/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic

/-!
# Spinor brackets and Parke–Taylor scaling

The algebra uses two-component complex spinors and a cyclic ordering of
external legs. The amplitude is the rational MHV expression with its
usual fourfold numerator; no scattering dynamics are assumed.
-/
noncomputable section
namespace InfoGeometry.Physics.SpinorBracketScaling

def bracket (u v : Fin 2 → ℂ) : ℂ := u 0 * v 1 - u 1 * v 0

theorem schouten (a b c d : Fin 2 → ℂ) :
    bracket a b * bracket c d - bracket a c * bracket b d +
      bracket a d * bracket b c = 0 := by
  unfold bracket
  ring

/-- The diagonal exchange follows from the Schouten identity on spinors. -/
theorem bracket_exchange (a b c d : Fin 2 → ℂ) (h : bracket a c ≠ 0) :
    (bracket a b * bracket c d + bracket a d * bracket b c) / bracket a c =
      bracket b d := by
  apply (div_eq_iff h).mpr
  have hs := schouten a b c d
  linear_combination hs

theorem bracket_scale (s t : ℂ) (u v : Fin 2 → ℂ) :
    bracket (s • u) (t • v) = (s*t) * bracket u v := by
  simp [bracket, Pi.smul_apply, smul_eq_mul]
  ring

def cyclicDenom {n : ℕ} [NeZero n] (spinors : Fin n → Fin 2 → ℂ) : ℂ :=
  ∏ i : Fin n, bracket (spinors i) (spinors (i+1))

def parkeTaylor {n : ℕ} [NeZero n] (spinors : Fin n → Fin 2 → ℂ) (r s : Fin n) : ℂ :=
  bracket (spinors r) (spinors s) ^ 4 / cyclicDenom spinors

def rescale {n : ℕ} (t : Fin n → ℂ) (spinors : Fin n → Fin 2 → ℂ) :
    Fin n → Fin 2 → ℂ := fun i => t i • spinors i

theorem cyclicDenom_scale {n : ℕ} [NeZero n] (t : Fin n → ℂ)
    (spinors : Fin n → Fin 2 → ℂ) :
    cyclicDenom (rescale t spinors) = (∏ i, t i)^2 * cyclicDenom spinors := by
  have ht : (∏ i : Fin n, t (i+1)) = ∏ i : Fin n, t i := by
    exact Equiv.prod_comp (Equiv.addRight (1 : Fin n)) t
  unfold cyclicDenom rescale
  simp only [bracket_scale, Finset.prod_mul_distrib]
  rw [ht]
  ring

theorem parkeTaylor_scale {n : ℕ} [NeZero n] (t : Fin n → ℂ)
    (spinors : Fin n → Fin 2 → ℂ) (r s : Fin n) :
    parkeTaylor (rescale t spinors) r s =
      ((t r * t s)^4 / (∏ i, t i)^2) * parkeTaylor spinors r s := by
  unfold parkeTaylor
  rw [cyclicDenom_scale]
  change bracket (t r • spinors r) (t s • spinors s) ^ 4 /
    ((∏ i, t i)^2 * cyclicDenom spinors) = _
  rw [bracket_scale, mul_pow]
  simp only [div_eq_mul_inv, mul_inv_rev]
  ring

/-- The half-angle phase models the spinorial lift of planar rotations. -/
def spinPhase (θ : ℝ) : ℂ := Complex.exp (((θ / 2 : ℝ) : ℂ) * Complex.I)

theorem spinPhase_add (θ φ : ℝ) :
    spinPhase (θ + φ) = spinPhase θ * spinPhase φ := by
  unfold spinPhase
  rw [← Complex.exp_add]
  congr 1
  push_cast
  ring

theorem spinPhase_two_pi : spinPhase (2 * Real.pi) = -1 := by
  unfold spinPhase
  have h : (2 * Real.pi) / 2 = Real.pi := by ring
  rw [h, Complex.exp_pi_mul_I]

theorem spinPhase_four_pi : spinPhase (4 * Real.pi) = 1 := by
  have h : 4 * Real.pi = 2 * Real.pi + 2 * Real.pi := by ring
  rw [h, spinPhase_add, spinPhase_two_pi]
  norm_num

end InfoGeometry.Physics.SpinorBracketScaling
