/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic

/-!
# Two-site ferromagnetic bond

The normalized two-variable Ising polynomial is
(1+t(z+w)+zw), with real (0\le t\le1).
The diagonal specialization has its zeros on the unit circle.
-/
noncomputable section
namespace InfoGeometry.Physics.FerromagneticBond

def bond (t : ℝ) (z w : ℂ) : ℂ := 1 + (t : ℂ)*z + (t : ℂ)*w + z*w

theorem normSq_bond_difference (t : ℝ) (z : ℂ) :
    Complex.normSq (z + (t : ℂ)) - Complex.normSq (1 + (t : ℂ)*z) =
      (1-t^2) * (Complex.normSq z - 1) := by
  simp [Complex.normSq_apply, Complex.add_re, Complex.add_im, Complex.mul_re,
    Complex.mul_im]
  ring

theorem bond_exterior_zeroFree {t : ℝ} (ht : t^2 ≤ 1) {z w : ℂ}
    (hz : 1 < Complex.normSq z) (hw : 1 < Complex.normSq w) :
    bond t z w ≠ 0 := by
  intro h
  have he : (z + (t : ℂ))*w = -(1 + (t : ℂ)*z) := by
    unfold bond at h
    linear_combination h
  have hn := congrArg Complex.normSq he
  rw [Complex.normSq_mul, Complex.normSq_neg] at hn
  have hd := normSq_bond_difference t z
  have hpos : 0 < Complex.normSq (z + (t : ℂ)) := by
    have hne : z + (t : ℂ) ≠ 0 := by
      intro heq
      have heq' : z = -(t : ℂ) := eq_neg_of_add_eq_zero_left heq
      rw [heq'] at hz
      simp [Complex.normSq_apply] at hz
      nlinarith
    exact Complex.normSq_pos.mpr hne
  have hcoef : 0 ≤ 1 - t^2 := by linarith [ht]
  have hnon : 0 ≤ (1-t^2) * (Complex.normSq z - 1) :=
    mul_nonneg hcoef (by linarith)
  have hwmargin : 0 < Complex.normSq w - 1 := by linarith [hw]
  have hstrict : 0 < Complex.normSq (z + (t : ℂ)) * (Complex.normSq w - 1) :=
    mul_pos hpos hwmargin
  nlinarith only [hn, hd, hnon, hstrict]

theorem bond_diagonal (t : ℝ) (z : ℂ) :
    bond t z z = z^2 + 2*(t : ℂ)*z + 1 := by
  unfold bond
  ring

theorem diagonal_root_on_circle {t : ℝ} (ht : t^2 ≤ 1) {z : ℂ}
    (hz : bond t z z = 0) : Complex.normSq z = 1 := by
  rw [bond_diagonal] at hz
  have hre := congrArg Complex.re hz
  have him := congrArg Complex.im hz
  simp [pow_two, Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im] at hre him
  have hi : z.im = 0 ∨ z.re = -t := by
    rcases mul_eq_zero.mp (show (z.re + t) * z.im = 0 by nlinarith [him]) with h | h
    · exact Or.inr (by linarith)
    · exact Or.inl h
  rcases hi with hi | hr
  · rw [hi] at hre
    have hr : z.re = -t := by nlinarith [sq_nonneg (z.re + t)]
    rw [Complex.normSq_apply, hi, hr]
    nlinarith [sq_nonneg (z.re + t)]
  · rw [Complex.normSq_apply, hr]
    rw [hr] at hre
    nlinarith [ht]

/-- The inverse Cayley coordinate is defined away from its pole. -/
theorem circle_to_critical_line {z : ℂ} (hz : Complex.normSq z = 1)
    (hp : 1 + z ≠ 0) : (z / (1 + z)).re = 1 / 2 := by
  have hn : Complex.normSq (1 + z) ≠ 0 := (Complex.normSq_pos.mpr hp).ne'
  rw [Complex.div_re]
  field_simp [hn]
  simp [Complex.normSq_apply, Complex.add_re, Complex.add_im] at *
  nlinarith [hz]

end InfoGeometry.Physics.FerromagneticBond
