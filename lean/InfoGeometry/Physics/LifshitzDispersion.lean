/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/

import InfoGeometry.Algebra.FiniteSpinAlgebra
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

/-!
# Real local dispersions for symmetry-constrained Lifshitz calculations

The functions here are exact polynomials, corresponding to the local forms in
arXiv:2612.09012v1, §§III–VI. Partial derivatives are native Mathlib derivatives.
The file does not classify analytic germs or the topology of their sublevel sets.
The displayed dispersions are aligned polynomial subfamilies; no general
phase-alignment theorem or complete invariant-jet classification is asserted.
-/

noncomputable section

namespace InfoGeometry.Physics.Lifshitz

open InfoGeometry.Algebra.FiniteSpin

def cubicHarmonic (x y : ℝ) : ℝ := x ^ 3 - 3 * x * y ^ 2

def cubicSineHarmonic (x y : ℝ) : ℝ := 3 * x ^ 2 * y - y ^ 3

def quarticHarmonic (x y : ℝ) : ℝ := x ^ 4 - 6 * x ^ 2 * y ^ 2 + y ^ 4

def sexticHarmonic (x y : ℝ) : ℝ :=
  x ^ 6 - 15 * x ^ 4 * y ^ 2 + 15 * x ^ 2 * y ^ 4 - y ^ 6

/-- A real polynomial double-angle identity; no complex scalar is introduced. -/
theorem sexticHarmonic_eq_cubic (x y : ℝ) :
    sexticHarmonic x y = 2 * cubicHarmonic x y ^ 2 - (x ^ 2 + y ^ 2) ^ 3 := by
  unfold sexticHarmonic cubicHarmonic
  ring

def cubicDispersion (α b x y : ℝ) : ℝ :=
  α * (x ^ 2 + y ^ 2) + b * (x ^ 3 - 3 * x * y ^ 2)

def cubicDx (α b x y : ℝ) : ℝ := 2 * α * x + 3 * b * (x ^ 2 - y ^ 2)

def cubicDy (α b x y : ℝ) : ℝ := 2 * y * (α - 3 * b * x)

def cubicHessian (α b x y : ℝ) : Mat2R :=
  !![2 * α + 6 * b * x, -6 * b * y; -6 * b * y, 2 * α - 6 * b * x]

def cubicHessianDet (α b x y : ℝ) : ℝ :=
  4 * α ^ 2 - 36 * b ^ 2 * (x ^ 2 + y ^ 2)

theorem hasDerivAt_cubic_left (α b x y : ℝ) :
    HasDerivAt (fun u => cubicDispersion α b u y) (cubicDx α b x y) x := by
  unfold cubicDispersion cubicDx
  convert ((((hasDerivAt_id x).pow 2).add_const (y ^ 2)).const_mul α).add
    ((((hasDerivAt_id x).pow 3).sub
      (((hasDerivAt_id x).mul_const (y ^ 2)).const_mul 3)).const_mul b) using 1
  all_goals (try funext u); (try dsimp); (try ring)

theorem hasDerivAt_cubic_right (α b x y : ℝ) :
    HasDerivAt (fun v => cubicDispersion α b x v) (cubicDy α b x y) y := by
  unfold cubicDispersion cubicDy
  convert ((((hasDerivAt_id y).pow 2).const_add (x ^ 2)).const_mul α).add
    (((hasDerivAt_const y (x ^ 3)).sub
      (((hasDerivAt_id y).pow 2).const_mul (3 * x))).const_mul b) using 1
  all_goals (try funext u); (try dsimp); (try ring)

@[simp] theorem deriv_cubic_left (α b x y : ℝ) :
    deriv (fun u => cubicDispersion α b u y) x = cubicDx α b x y :=
  (hasDerivAt_cubic_left α b x y).deriv

@[simp] theorem deriv_cubic_right (α b x y : ℝ) :
    deriv (fun v => cubicDispersion α b x v) y = cubicDy α b x y :=
  (hasDerivAt_cubic_right α b x y).deriv

theorem deriv_cubicDx_left (α b x y : ℝ) :
    deriv (fun u => cubicDx α b u y) x = 2 * α + 6 * b * x := by
  apply HasDerivAt.deriv
  unfold cubicDx
  convert ((hasDerivAt_id x).const_mul (2 * α)).add
    ((((hasDerivAt_id x).pow 2).sub_const (y ^ 2)).const_mul (3 * b)) using 1
  all_goals (try funext u); (try dsimp); (try ring)

theorem deriv_cubicDx_right (α b x y : ℝ) :
    deriv (fun v => cubicDx α b x v) y = -6 * b * y := by
  apply HasDerivAt.deriv
  unfold cubicDx
  convert ((((hasDerivAt_const y (x ^ 2)).sub ((hasDerivAt_id y).pow 2)).const_mul
    (3 * b)).const_add (2 * α * x)) using 1
  all_goals (try funext u); (try dsimp); (try ring)

theorem deriv_cubicDy_left (α b x y : ℝ) :
    deriv (fun u => cubicDy α b u y) x = -6 * b * y := by
  apply HasDerivAt.deriv
  unfold cubicDy
  convert (((hasDerivAt_const x α).sub ((hasDerivAt_id x).const_mul (3 * b))).const_mul
    (2 * y)) using 1
  all_goals (try funext u); (try dsimp); (try ring)

theorem deriv_cubicDy_right (α b x y : ℝ) :
    deriv (fun v => cubicDy α b x v) y = 2 * α - 6 * b * x := by
  apply HasDerivAt.deriv
  unfold cubicDy
  convert ((hasDerivAt_id y).const_mul 2).mul_const (α - 3 * b * x) using 1
  all_goals (try funext u); (try dsimp); (try ring)

/-- The displayed Hessian is the matrix of actual second partial derivatives. -/
theorem cubicHessian_eq_iterated_deriv (α b x y : ℝ) :
    cubicHessian α b x y =
      !![deriv (fun u => deriv (fun v => cubicDispersion α b v y) u) x,
          deriv (fun v => deriv (fun u => cubicDispersion α b u v) x) y;
        deriv (fun u => deriv (fun v => cubicDispersion α b u v) y) x,
          deriv (fun v => deriv (fun u => cubicDispersion α b x u) v) y] := by
  simp [cubicHessian, deriv_cubicDx_left, deriv_cubicDx_right,
    deriv_cubicDy_left, deriv_cubicDy_right]

theorem det_cubicHessian (α b x y : ℝ) :
    (cubicHessian α b x y).det = cubicHessianDet α b x y := by
  simp [cubicHessian, cubicHessianDet, Matrix.det_fin_two]
  ring

theorem cubicHarmonic_neg (x y : ℝ) :
    cubicHarmonic (-x) (-y) = -cubicHarmonic x y := by
  unfold cubicHarmonic
  ring

theorem cubicSineHarmonic_neg (x y : ℝ) :
    cubicSineHarmonic (-x) (-y) = -cubicSineHarmonic x y := by
  unfold cubicSineHarmonic
  ring

/-- Inversion at a fixed momentum excludes both real cubic harmonics. -/
theorem cubic_jet_inversion_even_iff (α b c : ℝ) :
    (∀ x y : ℝ,
      α * ((-x) ^ 2 + (-y) ^ 2) + b * cubicHarmonic (-x) (-y) +
        c * cubicSineHarmonic (-x) (-y) =
      α * (x ^ 2 + y ^ 2) + b * cubicHarmonic x y + c * cubicSineHarmonic x y) ↔
      b = 0 ∧ c = 0 := by
  constructor
  · intro h
    have hx := h 1 0
    have hy := h 0 1
    norm_num [cubicHarmonic, cubicSineHarmonic] at hx hy
    constructor <;> linarith
  · rintro ⟨rfl, rfl⟩ x y
    ring

def quarticDispersion (α A B x y : ℝ) : ℝ :=
  α * (x ^ 2 + y ^ 2) + A * (x ^ 2 + y ^ 2) ^ 2 + B * quarticHarmonic x y

def quarticDx (α A B x y : ℝ) : ℝ :=
  2 * x * (α + 2 * (A + B) * x ^ 2 + 2 * (A - 3 * B) * y ^ 2)

def quarticDy (α A B x y : ℝ) : ℝ :=
  2 * y * (α + 2 * (A - 3 * B) * x ^ 2 + 2 * (A + B) * y ^ 2)

theorem hasDerivAt_quartic_left (α A B x y : ℝ) :
    HasDerivAt (fun u => quarticDispersion α A B u y) (quarticDx α A B x y) x := by
  unfold quarticDispersion quarticHarmonic quarticDx
  convert (((((hasDerivAt_id x).pow 2).add_const (y ^ 2)).const_mul α).add
    (((((hasDerivAt_id x).pow 2).add_const (y ^ 2)).pow 2).const_mul A)).add
    (((((hasDerivAt_id x).pow 4).sub
      ((((hasDerivAt_id x).pow 2).const_mul 6).mul_const (y ^ 2))).add_const
      (y ^ 4)).const_mul B) using 1
  all_goals (try funext u); (try dsimp); (try ring)

theorem quarticDispersion_swap (α A B x y : ℝ) :
    quarticDispersion α A B y x = quarticDispersion α A B x y := by
  unfold quarticDispersion quarticHarmonic
  ring

theorem hasDerivAt_quartic_right (α A B x y : ℝ) :
    HasDerivAt (fun v => quarticDispersion α A B x v) (quarticDy α A B x y) y := by
  have h := hasDerivAt_quartic_left α A B y x
  simpa only [quarticDispersion_swap, quarticDx, quarticDy, add_comm, add_left_comm,
    add_assoc] using h

@[simp] theorem deriv_quartic_left (α A B x y : ℝ) :
    deriv (fun u => quarticDispersion α A B u y) x = quarticDx α A B x y :=
  (hasDerivAt_quartic_left α A B x y).deriv

@[simp] theorem deriv_quartic_right (α A B x y : ℝ) :
    deriv (fun v => quarticDispersion α A B x v) y = quarticDy α A B x y :=
  (hasDerivAt_quartic_right α A B x y).deriv

/-- The quartic normal form is asserted only with a certified nonzero denominator. -/
theorem quartic_normalization (A B x y : ℝ) (h : A + B ≠ 0) :
    A * (x ^ 2 + y ^ 2) ^ 2 + B * quarticHarmonic x y =
      (A + B) * (x ^ 4 + 2 * ((A - 3 * B) / (A + B)) * x ^ 2 * y ^ 2 + y ^ 4) := by
  unfold quarticHarmonic
  field_simp [h]
  ring

theorem quartic_modulus_boundary (A B : ℝ) (h : A + B ≠ 0) :
    (((A - 3 * B) / (A + B)) - 1) * (A + B) = -4 * B ∧
    (((A - 3 * B) / (A + B)) + 1) * (A + B) = 2 * (A - B) := by
  constructor <;> field_simp [h] <;> ring

/-- Any non-axis stationary point of an anisotropic quartic lies on a diagonal. -/
theorem quartic_critical_off_axes (α A B x y : ℝ) (hB : B ≠ 0)
    (hx : x ≠ 0) (hy : y ≠ 0)
    (hDx : quarticDx α A B x y = 0) (hDy : quarticDy α A B x y = 0) :
    x ^ 2 = y ^ 2 := by
  have h1 : α + 2 * (A + B) * x ^ 2 + 2 * (A - 3 * B) * y ^ 2 = 0 :=
    (mul_eq_zero.mp hDx).resolve_left (mul_ne_zero (by norm_num) hx)
  have h2 : α + 2 * (A - 3 * B) * x ^ 2 + 2 * (A + B) * y ^ 2 = 0 :=
    (mul_eq_zero.mp hDy).resolve_left (mul_ne_zero (by norm_num) hy)
  have hprod : B * (x ^ 2 - y ^ 2) = 0 := by nlinarith [h1, h2]
  exact sub_eq_zero.mp ((mul_eq_zero.mp hprod).resolve_left hB)

def sexticDispersion (α A B C x y : ℝ) : ℝ :=
  α * (x ^ 2 + y ^ 2) + A * (x ^ 2 + y ^ 2) ^ 2 +
    B * (x ^ 2 + y ^ 2) ^ 3 + C * sexticHarmonic x y

/-- On a fixed anisotropy direction, `s` is squared Cartesian radius and `d = B ± C`. -/
def sexticRadialBranch (α A d s : ℝ) : ℝ := α * s + A * s ^ 2 + d * s ^ 3

theorem sexticDispersion_x_axis (α A B C x : ℝ) :
    sexticDispersion α A B C x 0 = sexticRadialBranch α A (B + C) (x ^ 2) := by
  unfold sexticDispersion sexticHarmonic sexticRadialBranch
  ring

theorem sexticDispersion_y_axis (α A B C y : ℝ) :
    sexticDispersion α A B C 0 y = sexticRadialBranch α A (B - C) (y ^ 2) := by
  unfold sexticDispersion sexticHarmonic sexticRadialBranch
  ring

theorem hasDerivAt_sexticRadialBranch (α A d s : ℝ) :
    HasDerivAt (sexticRadialBranch α A d) (α + 2 * A * s + 3 * d * s ^ 2) s := by
  unfold sexticRadialBranch
  convert (((hasDerivAt_id s).const_mul α).add
    (((hasDerivAt_id s).pow 2).const_mul A)).add
    (((hasDerivAt_id s).pow 3).const_mul d) using 1
  all_goals (try funext u); (try dsimp); (try ring)

theorem sexticRadialBranch_stationary_iff (α A d s : ℝ) :
    deriv (sexticRadialBranch α A d) s = 0 ↔ α + 2 * A * s + 3 * d * s ^ 2 = 0 := by
  rw [(hasDerivAt_sexticRadialBranch α A d s).deriv]

/-- Stationarity on a nonzero x-axis radius gives the exact `B+C` equation. -/
theorem sextic_x_axis_stationary_iff (α A B C x : ℝ) (hx : x ≠ 0) :
    deriv (fun u => sexticDispersion α A B C u 0) x = 0 ↔
      α + 2 * A * x ^ 2 + 3 * (B + C) * x ^ 4 = 0 := by
  have hd : HasDerivAt (fun u => sexticDispersion α A B C u 0)
      ((α + 2 * A * x ^ 2 + 3 * (B + C) * x ^ 4) * (2 * x)) x := by
    have heq : (fun u => sexticDispersion α A B C u 0) =
        (fun u => sexticRadialBranch α A (B + C) (u ^ 2)) :=
      funext (sexticDispersion_x_axis α A B C)
    have hpow : HasDerivAt (fun u : ℝ => u ^ 2) (2 * x) x := by
      simpa using hasDerivAt_pow 2 x
    have hcomp := (hasDerivAt_sexticRadialBranch α A (B + C) (x ^ 2)).comp x hpow
    rw [heq, show (α + 2 * A * x ^ 2 + 3 * (B + C) * x ^ 4) * (2 * x) =
        (α + 2 * A * x ^ 2 + 3 * (B + C) * (x ^ 2) ^ 2) * (2 * x) by ring]
    exact hcomp
  rw [hd.deriv, mul_eq_zero]
  simp [mul_ne_zero (by norm_num : (2 : ℝ) ≠ 0) hx]

/-- The leading-order ring radius has this exact residual in the sextic equation. -/
theorem sextic_leading_radius_residual (α A d : ℝ) (hA : A ≠ 0) :
    deriv (sexticRadialBranch α A d) (-α / (2 * A)) = 3 * d * α ^ 2 / (4 * A ^ 2) := by
  rw [(hasDerivAt_sexticRadialBranch α A d _).deriv]
  field_simp [hA]
  ring

def mirrorDispersion (c t x y : ℝ) : ℝ := x ^ 3 - 3 * x * y ^ 2 + c * y ^ 2 + t * x

def mirrorDx (_c t x y : ℝ) : ℝ := 3 * x ^ 2 - 3 * y ^ 2 + t

def mirrorDy (c _t x y : ℝ) : ℝ := 2 * y * (c - 3 * x)

def mirrorHessianDet (c _t x y : ℝ) : ℝ := 12 * x * (c - 3 * x) - 36 * y ^ 2

theorem mirrorDispersion_reflect (c t x y : ℝ) :
    mirrorDispersion c t x (-y) = mirrorDispersion c t x y := by
  unfold mirrorDispersion
  ring

theorem hasDerivAt_mirror_left (c t x y : ℝ) :
    HasDerivAt (fun u => mirrorDispersion c t u y) (mirrorDx c t x y) x := by
  unfold mirrorDispersion mirrorDx
  convert (((((hasDerivAt_id x).pow 3).sub
    (((hasDerivAt_id x).const_mul 3).mul_const (y ^ 2))).add_const
    (c * y ^ 2)).add ((hasDerivAt_id x).const_mul t)) using 1
  all_goals (try funext u); (try dsimp); (try ring)

theorem hasDerivAt_mirror_right (c t x y : ℝ) :
    HasDerivAt (fun v => mirrorDispersion c t x v) (mirrorDy c t x y) y := by
  unfold mirrorDispersion mirrorDy
  convert ((((hasDerivAt_const y (x ^ 3)).sub
    (((hasDerivAt_id y).pow 2).const_mul (3 * x))).add
    (((hasDerivAt_id y).pow 2).const_mul c)).add_const (t * x)) using 1
  all_goals (try funext u); (try dsimp); (try ring)

@[simp] theorem deriv_mirror_left (c t x y : ℝ) :
    deriv (fun u => mirrorDispersion c t u y) x = mirrorDx c t x y :=
  (hasDerivAt_mirror_left c t x y).deriv

@[simp] theorem deriv_mirror_right (c t x y : ℝ) :
    deriv (fun v => mirrorDispersion c t x v) y = mirrorDy c t x y :=
  (hasDerivAt_mirror_right c t x y).deriv

/-- A mirror kills the normal velocity but allows a nonzero tangential one. -/
theorem mirror_origin_derivatives (c t : ℝ) :
    deriv (fun u => mirrorDispersion c t u 0) 0 = t ∧
    deriv (fun v => mirrorDispersion c t 0 v) 0 = 0 := by
  simp [mirrorDx, mirrorDy]

theorem deriv_mirrorDx_left (c t x y : ℝ) :
    deriv (fun u => mirrorDx c t u y) x = 6 * x := by
  apply HasDerivAt.deriv
  unfold mirrorDx
  convert (((((hasDerivAt_id x).pow 2).const_mul 3).sub_const
    (3 * y ^ 2)).add_const t) using 1
  all_goals (try funext u); (try dsimp); (try ring)

theorem deriv_mirrorDx_right (c t x y : ℝ) :
    deriv (fun v => mirrorDx c t x v) y = -6 * y := by
  apply HasDerivAt.deriv
  unfold mirrorDx
  convert (((hasDerivAt_const y (3 * x ^ 2)).sub
    (((hasDerivAt_id y).pow 2).const_mul 3)).add_const t) using 1
  all_goals (try funext u); (try dsimp); (try ring)

theorem deriv_mirrorDy_left (c t x y : ℝ) :
    deriv (fun u => mirrorDy c t u y) x = -6 * y := by
  apply HasDerivAt.deriv
  unfold mirrorDy
  convert (((hasDerivAt_const x c).sub ((hasDerivAt_id x).const_mul 3)).const_mul
    (2 * y)) using 1
  all_goals (try funext u); (try dsimp); (try ring)

theorem deriv_mirrorDy_right (c t x y : ℝ) :
    deriv (fun v => mirrorDy c t x v) y = 2 * (c - 3 * x) := by
  apply HasDerivAt.deriv
  unfold mirrorDy
  convert ((hasDerivAt_id y).const_mul 2).mul_const (c - 3 * x) using 1
  all_goals (try funext u); (try dsimp); (try ring)

/-- The mirror determinant is computed from actual second partial derivatives. -/
theorem mirrorHessianDet_eq_iterated_deriv (c t x y : ℝ) :
    mirrorHessianDet c t x y =
      (deriv (fun u => deriv (fun v => mirrorDispersion c t v y) u) x) *
        (deriv (fun v => deriv (fun u => mirrorDispersion c t x u) v) y) -
      (deriv (fun v => deriv (fun u => mirrorDispersion c t u v) x) y) *
        (deriv (fun u => deriv (fun v => mirrorDispersion c t u v) y) x) := by
  simp [mirrorHessianDet, deriv_mirrorDx_left, deriv_mirrorDx_right,
    deriv_mirrorDy_left, deriv_mirrorDy_right]
  ring

end InfoGeometry.Physics.Lifshitz
